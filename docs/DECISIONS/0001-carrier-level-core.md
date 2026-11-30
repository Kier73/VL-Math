# Decision 0001: Begin with a carrier-level core

- **Status:** Accepted for the initial formal kernel
- **Date:** 2026-11-30
- **Scope:** Initial definitions of structures, representations, and observers

## Context

VL-Math needs a common domain on which it can reason about representations and observers without prematurely choosing a mathematical setting such as topology, algebra, geometry, probability, or model theory.

## Decision

The initial `VLMath.Structure` contains only a carrier type. A `Representation` maps that carrier into a code type. An `Observer` maps representation codes into an observer-specific view.

This creates an explicit compositional path:

~~~text
object in carrier → representation code → observer view
~~~

Representation and observation maps are not assumed to be injective.

## Rationale

- It makes information loss explicit at each map.
- It gives a simple setting in which faithfulness can be characterized by property expressibility.
- It avoids silently importing assumptions specific to a particular mathematical discipline.
- It leaves room for several representations and observers over one source domain.

## Consequences

- The initial `Structure` is not a full algebraic or model-theoretic structure.
- All-predicate expressibility is extensional and does not imply computability or decidability.
- Richer structures must be introduced explicitly when required by a theorem.
- The distinction between representational loss and observer-level loss is represented by different maps and different kernels.

## Rejected alternatives

### Begin with a first-order signature

A signature with operation and relation symbols may ultimately be valuable, but it would force early design choices about arities, sorts, semantics, and morphisms before the first representation results require them.

### Treat an observer as a representation

This would collapse two distinct maps and make it impossible to state whether a distinction was lost during encoding or during observation.

## Revisit when

The core cannot express a theorem about a concrete mathematical structure without repeatedly passing its operations or relations as ad hoc parameters. At that point, introduce a signature-based structure layer while preserving the carrier-level abstraction where useful.
