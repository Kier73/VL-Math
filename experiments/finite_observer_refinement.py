"""Finite deterministic observer refinement and distinguishing witnesses.

This is an executable reference implementation for finite, total,
deterministic labelled transition systems. It is intentionally independent
of Lean definitions so tests can compare two implementations.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Hashable, Iterable, Sequence


@dataclass(frozen=True)
class FiniteObserverSystem:
    """A finite deterministic system with vector-valued state observations."""

    observations: tuple[tuple[Hashable, ...], ...]
    transitions: tuple[tuple[int, ...], ...]
    action_count: int

    def __post_init__(self) -> None:
        size = len(self.observations)
        if size == 0:
            raise ValueError("state space must be nonempty")
        if self.action_count < 0:
            raise ValueError("action_count must be nonnegative")
        if len(self.transitions) != size:
            raise ValueError("one transition row is required per state")
        width = len(self.observations[0])
        if any(len(row) != width for row in self.observations):
            raise ValueError("all states must expose the same observer coordinates")
        if any(len(row) != self.action_count for row in self.transitions):
            raise ValueError("each state needs one successor per action")
        if any(
            successor < 0 or successor >= size
            for row in self.transitions
            for successor in row
        ):
            raise ValueError("transition target outside finite state space")

    @property
    def state_count(self) -> int:
        return len(self.observations)


@dataclass(frozen=True)
class RefinementResult:
    """Stable partition and exact number of strict refinement rounds."""

    classes: tuple[int, ...]
    rounds: int
    class_count: int


@dataclass(frozen=True)
class DistinguishingWitness:
    """Shortest action word and observer coordinate separating two states."""

    word: tuple[int, ...]
    observer: int
    left_output: Hashable
    right_output: Hashable


def _canonical_classes(signatures: Sequence[Hashable]) -> tuple[int, ...]:
    """Assign deterministic class IDs by first occurrence of each signature."""
    ids: dict[Hashable, int] = {}
    result: list[int] = []
    for signature in signatures:
        if signature not in ids:
            ids[signature] = len(ids)
        result.append(ids[signature])
    return tuple(result)


def refine(system: FiniteObserverSystem) -> RefinementResult:
    """Compute the greatest future-observation equivalence by partition refinement.

    Initial classes are determined by current observer vectors. Each round
    splits states whose corresponding action successors lie in different
    previous classes. The process is monotone and terminates after at most
    state_count - 1 strict splits.
    """
    classes = _canonical_classes(system.observations)
    rounds = 0
    while True:
        signatures = tuple(
            (
                system.observations[state],
                tuple(classes[system.transitions[state][action]]
                      for action in range(system.action_count)),
            )
            for state in range(system.state_count)
        )
        refined = _canonical_classes(signatures)
        if refined == classes:
            return RefinementResult(
                classes=classes,
                rounds=rounds,
                class_count=len(set(classes)),
            )
        rounds += 1
        if rounds > system.state_count - 1:
            raise AssertionError("finite partition refinement exceeded strict-split bound")
        classes = refined


def distinguish(
    system: FiniteObserverSystem, left: int, right: int
) -> DistinguishingWitness | None:
    """Return a shortest distinguishing word, or None if states are equivalent.

    Breadth-first search explores the finite product graph of state pairs.
    A witness is checked at each reached pair before extending it.
    """
    if not (0 <= left < system.state_count and 0 <= right < system.state_count):
        raise IndexError("state index outside finite state space")

    queue = deque([(left, right, ())])
    visited = {(left, right)}
    while queue:
        x, y, word = queue.popleft()
        for observer, (out_x, out_y) in enumerate(
            zip(system.observations[x], system.observations[y])
        ):
            if out_x != out_y:
                return DistinguishingWitness(word, observer, out_x, out_y)
        for action in range(system.action_count):
            pair = (
                system.transitions[x][action],
                system.transitions[y][action],
            )
            if pair not in visited:
                visited.add(pair)
                queue.append((pair[0], pair[1], word + (action,)))
    return None


def run_word(
    system: FiniteObserverSystem, state: int, word: Iterable[int]
) -> int:
    """Execute a finite action word from left to right."""
    current = state
    for action in word:
        if not 0 <= action < system.action_count:
            raise IndexError("action index outside finite action alphabet")
        current = system.transitions[current][action]
    return current


def verify_witness(
    system: FiniteObserverSystem,
    left: int,
    right: int,
    witness: DistinguishingWitness,
) -> bool:
    """Independently replay a witness against both source states."""
    left_state = run_word(system, left, witness.word)
    right_state = run_word(system, right, witness.word)
    if not 0 <= witness.observer < len(system.observations[left_state]):
        return False
    return (
        system.observations[left_state][witness.observer] == witness.left_output
        and system.observations[right_state][witness.observer] == witness.right_output
        and witness.left_output != witness.right_output
    )
