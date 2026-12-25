"""Tests for finite observer refinement and replayable witnesses."""

import random
import unittest

from finite_observer_refinement import (
    FiniteObserverSystem,
    distinguish,
    refine,
    verify_witness,
)


class FiniteObserverRefinementTests(unittest.TestCase):
    def test_immediate_observation_witness(self):
        system = FiniteObserverSystem(
            observations=((0,), (1,)),
            transitions=((0,), (1,)),
            action_count=1,
        )
        witness = distinguish(system, 0, 1)
        self.assertIsNotNone(witness)
        self.assertEqual(witness.word, ())
        self.assertTrue(verify_witness(system, 0, 1, witness))

    def test_delayed_witness(self):
        # States 0 and 1 look identical now; action 0 reveals a difference.
        system = FiniteObserverSystem(
            observations=((0,), (0,), (1,), (2,)),
            transitions=((2,), (3,), (2,), (3,)),
            action_count=1,
        )
        witness = distinguish(system, 0, 1)
        self.assertIsNotNone(witness)
        self.assertEqual(witness.word, (0,))
        self.assertTrue(verify_witness(system, 0, 1, witness))

    def test_equivalent_states_have_no_witness(self):
        system = FiniteObserverSystem(
            observations=((0,), (0,), (1,)),
            transitions=((1,), (1,), (2,)),
            action_count=1,
        )
        self.assertIsNone(distinguish(system, 0, 1))
        result = refine(system)
        self.assertEqual(result.classes[0], result.classes[1])

    def test_refinement_round_bound(self):
        # A chain of increasingly delayed observations.
        size = 12
        observations = tuple((int(i == size - 1),) for i in range(size))
        transitions = tuple((min(i + 1, size - 1),) for i in range(size))
        result = refine(FiniteObserverSystem(observations, transitions, 1))
        self.assertLessEqual(result.rounds, size - 1)
        self.assertEqual(result.class_count, size)

    def test_witness_length_within_refinement_round_bound(self):
        rng = random.Random(20261225)
        for size in range(2, 10):
            for _ in range(80):
                action_count = rng.randint(1, 3)
                observer_count = rng.randint(1, 3)
                observations = tuple(
                    tuple(rng.randrange(3) for _ in range(observer_count))
                    for _ in range(size)
                )
                transitions = tuple(
                    tuple(rng.randrange(size) for _ in range(action_count))
                    for _ in range(size)
                )
                system = FiniteObserverSystem(
                    observations, transitions, action_count
                )
                result = refine(system)
                self.assertLessEqual(result.rounds, size - 1)
                for left in range(size):
                    for right in range(left + 1, size):
                        witness = distinguish(system, left, right)
                        same_class = result.classes[left] == result.classes[right]
                        self.assertEqual(witness is None, same_class)
                        if witness is not None:
                            self.assertTrue(
                                verify_witness(system, left, right, witness)
                            )
                            self.assertLessEqual(len(witness.word), size - 1)

    def test_invalid_transition_rejected(self):
        with self.assertRaises(ValueError):
            FiniteObserverSystem(((0,),), ((1,),), 1)

    def test_inconsistent_observer_width_rejected(self):
        with self.assertRaises(ValueError):
            FiniteObserverSystem(((0,), (0, 1)), ((), ()), 0)


if __name__ == "__main__":
    unittest.main()
