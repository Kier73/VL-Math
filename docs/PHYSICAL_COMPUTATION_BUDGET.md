# Physical Computation Budget: Energy, Information, Time, and Decidability

**Status:** mathematical research note and quantitative model. The physical bounds below are established principles or explicitly labeled estimates. The proposed VL-Math integration is a research programme, not a theorem about all physical computers.

## 1. The question

Can Earth supply enough energy to solve every computational problem that can be described?

No, if "every problem" includes arbitrary descriptions, arbitrary input sizes, nonterminating computations, and uncomputable functions. There are independent barriers:

1. **Computability:** some well-defined problems have no algorithm that solves all instances (for example, the general halting problem).
2. **Finite resources:** Earth has finite usable energy, power, time, memory, and material resources over any finite interval.
3. **Complexity:** computable problems can require resources that grow faster than any practical planetary budget as input size increases.
4. **Physical implementation:** communication, heat rejection, error correction, precision, and fault tolerance impose costs beyond ideal logical operation counts.

For a fixed instance of a computable problem whose algorithm halts, the required computation is finite in the abstract machine model. That does not imply that it fits within Earth's physical budget. Conversely, a problem may be computable but have no known efficient algorithm.

## 2. Distinguish energy stock, energy flow, and usable work

Let:
- E_stock be an energy stock available for conversion;
- P_in(t) be the power flow that can be captured;
- eta(t) be the fraction converted into usable computational work;
- E_compute be the energy allocated to computation.

Then:

    E_compute <= integral_0^T eta(t) P_in(t) dt + E_stock,usable

The distinction matters. A large energy flow is not automatically a usable power supply. Capture infrastructure, storage, conversion losses, geography, ecological constraints, and heat rejection all matter.

A useful planetary reference point is the Energy Institute's estimate of 592 EJ global total energy demand in 2024. Averaged over a 365.25-day year, this is about 18.8 TW. This is human energy use, not an estimate of all energy available on Earth.

Earth intercepts approximately 174 PW of solar power at the top of the atmosphere. NASA describes the global-average incoming solar flux and the balance between absorbed and outgoing energy; roughly 29% of incoming solar energy is reflected in its cited energy-budget estimate. The incident solar flow is about 9,300 times the 18.8 TW human primary-energy average, but it is not a realistically capturable computing budget.

## 3. Landauer: a bound on erasure, not on every operation

For a logically irreversible erasure of one unbiased bit into a thermal bath at temperature T:

    E_erase >= k_B T ln(2)

At T = 300 K:

    E_L = 2.871e-21 joules per erased bit.

Using the entire 2024 human primary-energy flow as if it were available to a computer, converted with perfect efficiency and dissipated at 300 K, gives the illustrative ceiling:

    erasures_per_second <= 18.8e12 / E_L
                         ~= 6.53e33 erasures/second.

Over the full year:

    erasures_per_year <= 592e18 / E_L
                       ~= 2.06e41 erasures/year.

This is an idealized energy-to-erasure ratio, not a forecast, engineering estimate, or bound on all logical gates. Landauer's principle applies to logically irreversible information loss. Reversible logical operations can in principle avoid this per-operation erasure cost, although real finite-time, noisy, fault-tolerant systems still incur energetic and physical costs.

If the full incident solar power at the top of the atmosphere (174 PW) could be captured and converted with impossible 100% efficiency, the same formal ratio would be about 6.06e37 300-K bit erasures per second. This is a deliberately extreme upper illustration, not a feasible deployment scenario.

## 4. Time and dynamical speed

Energy alone does not specify how fast a computer can evolve. Quantum speed limits constrain the rate of distinguishable state transitions in terms of the system's energy above its ground state (Margolus-Levitin) and/or energy spread (Mandelstam-Tamm).

A commonly quoted Margolus-Levitin form is:

    rate_orthogonal_transitions <= 2 E / (pi hbar)

where E is the mean energy above the ground state under the relevant assumptions. This is not a direct conversion factor from annual energy consumption to useful algorithmic operations. It is a speed bound for a physical system with a specified energy budget. Parallelism, communication, memory access, and the mapping between physical transitions and algorithmic steps must be modeled separately.

## 5. A resource vector for a computational problem

Represent a problem instance I and algorithm A by a resource-demand vector:

    R(A,I) = (W, E, M, B, T, Q, H)

where:
- W: logical work / transition count;
- E: dissipated or supplied energy;
- M: peak working memory;
- B: communication volume or bandwidth-time demand;
- T: elapsed time / critical-path depth;
- Q: precision and error-correction overhead;
- H: heat that must be rejected.

A physical implementation is feasible only if all resource constraints are met:

    E <= E_budget(T)
    P(t) <= P_max(t)
    M <= M_max
    B <= B_max(T)
    T <= T_deadline
    H <= H_rejection(T)
    error_probability <= epsilon_target

The resource dimensions are coupled. More parallelism may reduce depth but increase peak power, memory, communication, and heat. Lower operating temperature may reduce the Landauer energy per erased bit but increases refrigeration and can slow thermalization; finite-time operation generally costs more than the quasistatic ideal.

## 6. Complexity growth versus a finite planetary budget

Let input size be n and let a selected algorithm require W(n) irreversible bit erasures. Under a simplified 300-K Landauer model:

    E_min(n) >= W(n) k_B T ln(2).

If instead the algorithm is implemented reversibly, this particular lower bound does not apply to every gate. One must account for the amount of information ultimately discarded, workspace cleanup, error correction, and finite-time dissipation.

For a finite energy budget E_max, the irreversible-work condition gives:

    W(n) <= E_max / (k_B T ln(2)).

For any fixed finite E_max, there are input sizes beyond this threshold whenever W(n) is unbounded. Thus no fixed finite terrestrial energy budget can handle every input size for an unbounded-work problem under this irreversible implementation model.

Even if energy per operation could be made arbitrarily small through reversible computation, finite time, finite memory, finite matter, finite communication speed, and undecidability remain independent constraints.

## 7. Computability is a harder boundary than energy

Energy can make a computation expensive; it cannot turn a non-computable function into a computable one.

The halting problem gives a canonical example: there is no general algorithm that correctly decides, for every program and input, whether that program eventually halts. No finite or infinite energy allowance within the ordinary algorithmic model removes this impossibility.

This gives a hierarchy of questions:

1. Is the problem mathematically well-defined?
2. Is it computable?
3. Is there a terminating algorithm for this instance?
4. What are its work, depth, memory, communication, and precision demands?
5. Can a physical system realize those demands within the available energy, power, time, and heat budgets?

The hierarchy prevents a common category error: confusing "not enough energy to finish" with "no algorithm exists."

## 8. A planetary feasibility frontier

For each problem instance I, define the feasible set:

    F(I) = { (E,M,B,T,Q,H) :
             there exists a physically admissible implementation
             of I within those resource bounds }.

The boundary of F(I) is a Pareto frontier. A design is dominated if another design uses no more of any resource and strictly less of at least one.

For a family of instances indexed by n, define a planetary budget vector:

    P_budget = (E_max, M_max, B_max, T_max, Q_max, H_max).

The central question is not whether a single scalar "Earth energy" exceeds a scalar "computation cost." It is whether the resource-demand trajectory intersects the physically admissible budget region at every stage.

This naturally suggests a VL-style observer: each observer measures one resource coordinate or invariant, while a joint observer determines whether the execution remains inside the feasible region.

## 9. Proposed VL-Math connection

The observer quotient and inverse-limit work can represent a computation's resource trajectory at increasing resolution.

Candidate construction:
- State: a machine configuration augmented with resource counters and physical-environment state.
- Observers: logical work, irreversible information discarded, memory, communication, energy, power, elapsed time, temperature, and error probability.
- Finite-horizon quotient: configurations indistinguishable under the chosen resource observers for all action sequences up to horizon n.
- Observer refinement: increase horizon to reveal delayed costs and hidden resource dependencies.
- Completion: coherent limiting resource profiles, if finite observer layers satisfy the required compactness hypotheses.

The key research question is whether a resource-observer quotient can preserve enough information to certify feasibility and detect impending budget violation without retaining the entire microscopic machine state.

This must be proven for explicit machine classes; it is not true automatically for arbitrary systems.

## 10. Proposed theorems and experiments

1. **Irreversible-work budget theorem:** formalize the Landauer-derived upper bound on erased bits for fixed bath temperature and energy budget.
2. **Resource monotonicity:** show which resource counters are monotone under a specified operational semantics and identify reset/reclamation exceptions.
3. **Parallelism trade-off:** compare work, depth, peak power, memory, communication, and heat for serial versus parallel execution.
4. **Observer sufficiency:** prove that a chosen finite resource observer family is sufficient to decide budget feasibility for a bounded machine class.
5. **No universal finite-budget solver:** formalize the distinction between unbounded instance families and a fixed finite physical budget, without claiming Landauer applies to reversible gates.
6. **Reversible/irreversible accounting:** track garbage bits, uncomputation, and final discarded information separately.
7. **Thermal model:** include finite-time dissipation and heat-rejection capacity rather than assuming a perfect 300-K bath.
8. **Robustness:** include error-correction overhead and a target probability of correct output.

## 11. Sources and assumptions

- Energy Institute, *Statistical Review of World Energy 2025*: 2024 global energy demand reported as 592 EJ.
- NASA Earth Observatory, *Climate and Earth's Energy Budget*: global-average solar flux and Earth energy balance.
- Landauer principle: minimum heat for logically irreversible erasure, k_B T ln 2, under the stated thermal assumptions.
- Margolus and Levitin, *The maximum speed of dynamical evolution* (1998): quantum speed limit based on mean energy above the ground state.
- *Fundamental energy cost of finite-time parallelizable computing*, Nature Communications (2023): finite-time irreversible computation incurs dissipation beyond the quasistatic Landauer term.

All numerical planetary comparisons are order-of-magnitude illustrations. They assume ideal conversion only where explicitly stated and do not account for the climate, ecology, infrastructure, or political constraints required to capture energy at planetary scale.

## 12. Research conclusion

There is no single answer to "how much computation can Earth do?" without specifying the algorithm, input, machine model, time horizon, operating temperature, reversibility, memory, communication, error target, and heat-rejection system.

The strongest conclusion is:

> Earth has an immense energy flow, but no finite energy budget can solve every describable problem. Some problems are undecidable; others require unbounded resources across their input families; and physically realizable computation is constrained by a coupled frontier of energy, time, matter, communication, precision, and heat.

The useful research objective is to map this frontier and discover representations that preserve essential computational behaviour while reducing the resources needed to reach a correct result.


## 13. Dynamic energy and heat-rejection model

A planetary computer is not constrained only by the amount of energy it can collect. It must also dispose of entropy and waste heat while maintaining its physical state.

A minimal storage-and-power model is:

    dE_store/dt = eta_capture(t) P_capture(t)
                  - P_compute(t)
                  - P_aux(t)

subject to:

    0 <= E_store(t) <= E_store_max
    0 <= P_capture(t) <= P_capture_max(t)
    0 <= P_compute(t) <= P_compute_max(t)

Here P_aux includes conversion, control, communication, and cooling-system power. The model is deliberately coarse; a real design must avoid double-counting cooling power and account for where each energy flow is measured.

For a radiator of area A, emissivity epsilon, radiator temperature T_r, and effective background temperature T_bg, the ideal net radiative heat-rejection rate is:

    Qdot_rad = epsilon sigma A (T_r^4 - T_bg^4)

where sigma is the Stefan-Boltzmann constant. The steady-state requirement is:

    Qdot_waste <= Qdot_rad

This is an idealized radiative model. Real systems need geometry, view factors, conductive paths, radiator mass, temperature limits, and environmental coupling. It nevertheless exposes an important bottleneck: increasing computational power without increasing heat-rejection capacity causes the operating temperature to rise or forces throttling.

## 14. Resource dynamics as a VL state-space model

Define a resource state:

    z(t) = (E_store, T_chip, M_live, S_garbage,
            B_queue, p_error, A_radiator)

and controls:

    u(t) = (P_capture, P_compute, reversible_fraction,
            parallelism, cooling_control, checkpoint_rate).

A physical execution becomes a constrained dynamical system:

    dz/dt = f(z,u,I)

with admissible states:

    z(t) in Omega_budget.

The set Omega_budget is defined by energy conservation, maximum component temperature, memory capacity, communication capacity, error tolerance, and heat-rejection constraints.

A computation is physically feasible over [0,T] only if there exists a control trajectory u(t) that:
1. starts from an admissible initial state;
2. follows the execution semantics and produces the required output;
3. remains inside Omega_budget for the entire trajectory;
4. reaches an accepting terminal state by the deadline.

This is stronger than checking whether the total energy integral is large enough. A system can have sufficient total energy but fail because instantaneous power, memory, temperature, or communication constraints are violated.

## 15. New theorem targets: feasibility certificates

The resource-observer connection suggests certificates that are useful during execution, not just after it.

- **Energy viability:** prove that remaining stored energy plus guaranteed future supply is sufficient for a lower bound on remaining work and auxiliaries.
- **Thermal viability:** prove that the projected waste-heat rate can be rejected without crossing the maximum operating temperature.
- **Memory viability:** prove that live state plus required checkpoints fits the memory budget.
- **Communication viability:** prove that pending data movement can complete before its deadline under bandwidth and latency constraints.
- **Joint viability:** establish that all resource constraints can be satisfied simultaneously, rather than checking each coordinate independently.

A key caution: separate per-resource feasibility certificates do not necessarily imply joint feasibility because resources are coupled. The joint certificate must account for shared power, heat, and time budgets.

This yields a more ambitious VL-Math objective: construct a sound, observer-based viability monitor that can certify a computation's remaining feasible region and identify which resource constraint will become active first.


## 16. Layered translation: do not assume a closed or bounded energy model

The preceding resource model is intentionally not the final ontology. It is a conventional baseline for a specified physical implementation. It must not be used to impose an a priori ceiling on energy preservation, transfer, storage, or recoverability across material layers of translation.

A translation between layers can mean at least two different things, and they must not be conflated:

1. **Representational translation:** the same physical process or state is described in another language, coordinate system, encoding, or observer basis. A change of description is not, by itself, a physical energy expenditure or transfer.
2. **Physical inter-layer process:** one material subsystem acts on another, exchanges work or heat, changes internal state, or couples to a reservoir. This is a physical process and requires an explicit dynamical and accounting model.

A model that treats every representational translation as a physical operation will overcount costs. A model that treats every physical translation as a free change of coordinates will undercount them.

### 16.1 Layer graph and state spaces

Let a system have a directed layer graph G = (V, E). Each vertex i in V has a state space X_i. Each directed edge e : i -> j has:

- a translation or coupling map tau_e : X_i × C_e -> X_j × C'_e;
- an interface state C_e, which may include fields, carriers, control signals, or shared degrees of freedom;
- an optional ledger of exchanged work, heat, matter, and information;
- a declared domain of validity and observer access.

Do not assume that X_i is finite, compact, bounded, or even represented in the same mathematical category as X_j. A translation may be partial, many-to-one, one-to-many, stochastic, history-dependent, or state-augmenting. Those are separate model choices, not defects to erase by definition.

A path through G composes the declared translations only where their interfaces are compatible. A cycle can be especially informative: it tests whether a round trip is identity, merely observationally equivalent, dissipative, hysteretic, or capable of returning hidden state to a reservoir.

### 16.2 Energy is a family of typed quantities before it is a scalar total

For each layer i, begin with an energy-accounting map E_i : X_i -> A_i, where A_i is the appropriate quantity space for that model. Do not force all A_i to be the same scalar field until a physically justified conversion or comparison map has been specified.

A cross-layer accounting model may include:

- energy stored in each material layer;
- energy carried by fields or propagating modes;
- work transferred across interfaces;
- heat and entropy production;
- chemical, elastic, gravitational, electromagnetic, nuclear, or other relevant internal reservoirs;
- energy temporarily inaccessible to a selected observer;
- energy exchanged with the environment;
- uncertainty or calibration bounds in the measurements.

Where a common accounting system is justified, introduce maps into a shared ledger space A and define a total only after stating the assumptions that make the sum meaningful. A residual in one observer's ledger is not automatically destruction, dissipation, or an upper bound. It may be an unmeasured channel, a changed reference frame, a conversion into another reservoir, or a failure of the chosen accounting map.

### 16.3 Conditional conservation law, not an axiom imposed on every edge

For a physically closed composite system with a valid common energy ledger, the familiar balance has the form:

    E_total(after) = E_total(before).

For an open subsystem, a ledger may instead read:

    E_observed(after) - E_observed(before)
      = E_in - E_out + E_exchange_with_unmodeled_layers.

The last term must remain explicit until it is measured, derived, or bounded. Setting it to zero is an additional closure assumption. Likewise, declaring it nonnegative, bounded, or negligible requires evidence or a theorem under stated hypotheses.

Conservation laws are powerful constraints, but their applicability depends on the system boundary, dynamics, symmetries, reference frame, and definition of the energy observable. This research must state those conditions. It must not generalize a local or model-specific conservation result into an unsupported universal bound on all possible layer translations.

### 16.4 Translation maps need not preserve a chosen energy coordinate

For an edge e : i -> j, define a discrepancy observable only after choosing a comparison map c_e : A_i -> A_j:

    delta_e(x) = E_j(project_j(tau_e(x))) - c_e(E_i(x)).

The value delta_e is not automatically energy lost or gained. It is a coordinate discrepancy relative to c_e. To interpret it physically, the model must include interface work, field flux, reservoirs, and the relevant measurement convention.

A translation can preserve one invariant while changing another observable. It can also appear nonconservative under one projection while the enlarged system—including its environment or latent degrees of freedom—obeys a conservation law. Conversely, an apparently balanced scalar ledger can conceal a change in entropy, accessibility, coherence, or usable work.

### 16.5 No fixed upper bound from present representational capacity

The state spaces, number of layers, number of channels, and magnitude of admissible exchange are not to be capped merely because current devices or observers cannot instantiate or measure them. This is not a claim that arbitrary energy amplification is physically possible. It is a methodological rule: do not insert a bound without deriving it from an explicit physical theory, a declared model class, or an empirical measurement with a stated domain.

Every proposed bound must be tagged as one of:
- **theorem:** follows from stated mathematical assumptions;
- **physical law application:** follows when the relevant physical theory and boundary conditions apply;
- **empirical bound:** measured over a stated range and uncertainty;
- **engineering bound:** imposed by a particular implementation;
- **conjecture:** plausible but not established;
- **unknown:** no justified bound is currently available.

The absence of a known bound is not evidence of unbounded physical capacity. Equally, the absence of a known mechanism is not evidence that a broader model is impossible.

### 16.6 Observer-relative accounting and latent reservoirs

Let O_i be an observer on layer i. Its reading is a projection:

    o_i : X_i -> Y_i.

Two states can be indistinguishable under o_i while differing in energy-relevant degrees of freedom outside that observer's access. Therefore, an observer quotient is safe for energy feasibility only if the energy and exchange predicates factor through that quotient, or if a sound interval/bound can be proved for every represented equivalence class.

A practical next step is to attach to each quotient class:
- a certified interval for each measured energy coordinate;
- a list of unresolved exchange channels;
- the assumptions under which the interval is sound;
- a refinement action that can split the class when new observations arrive.

This gives an observer a way to say "not yet accounted for" without prematurely saying "lost", "zero", or "bounded".

### 16.7 Research targets

1. **Layered ledger composition:** prove that compatible edge ledgers compose along paths, and identify exactly which boundary terms survive.
2. **Round-trip classification:** characterize identity, observational identity, hysteresis, dissipation, and latent-state return for translation cycles.
3. **Observer-safe quotient:** prove when energy and feasibility predicates descend to a quotient; otherwise construct sound bounds or counterexamples.
4. **Reservoir refinement:** show how adding an omitted layer or exchange channel changes a previous apparent imbalance.
5. **Typed energy dimensions:** keep energy, power, heat flux, stored work, entropy, and information measures dimensionally distinct until a valid conversion is supplied.
6. **No-premature-bound theorem discipline:** require every finite cap to identify its axioms, system boundary, and domain of validity.
7. **Cross-layer viability:** extend the viability monitor to a network of coupled layers with shared reservoirs and delayed exchanges.
8. **Representation/physics separation:** prove that a pure recoding of a fixed physical state does not itself imply physical energy transfer, while physical realization of that recoding may have a separate cost.

The immediate objective is not to assert a novel energy source or evade known physics. It is to build an accounting language broad enough to represent known conservation laws, open-system exchange, observer ignorance, and genuinely unknown coupling mechanisms without confusing them.

## 17. Updated modelling commitment

The original resource vector remains useful for a specified computer:

    R = (work, energy, memory, communication, time, precision, heat).

For layered systems, replace the single energy coordinate with a structured state:

    R_layered = (
      {X_i, E_i, O_i}_{i in V},
      {tau_e, interface_e, ledger_e}_{e in E},
      reservoirs,
      unresolved_channels,
      global_constraints
    ).

Only after the layer graph, interfaces, and common accounting assumptions are explicit should a scalar planetary budget be computed. The conventional Earth-energy estimates in this note remain valid illustrations of present-day aggregate energy flows; they are not a ceiling on the mathematical state space or a proof that every possible cross-layer translation has been enumerated.


## 18. Formal bridge now present in VL-Math

The existing VLMath.Core.RepresentationFamily development already contains the general quotient criterion RepresentationFamily.predicate_factors_iff_compatible: a source predicate descends to the observer quotient exactly when it is invariant on every pair of states that the observer family identifies. This is the right starting point for proving that a resource-feasibility predicate can safely be evaluated on an observer quotient.

A new module, VLMath/Core/LayerEnergyTranslation.lean, adds a first algebraic ledger result and an observer-safety theorem:

- a fixed energy-budget predicate factors through the observer quotient if and only if the observer never merges states on opposite sides of that budget (the theorem energy_budget_factors_iff_observer_invariant);

- each translation declares its before/after energy coordinates and a signed exchange function;
- adjacent translations compose when their interface energy coordinates agree;
- the composite discrepancy is exactly the sum of the declared exchange terms along the path;
- no positivity or finite upper bound is assumed for those exchange terms.

This formal result is deliberately conditional. It assumes a common real-valued energy ledger at the interface. It does not prove that arbitrary physical layers admit such a scalar ledger, nor does it assert that energy can be amplified without limit. Its purpose is to make the interface assumptions visible and prevent an unmodeled residual from being silently set to zero.

**Verification status:** the new Lean source and root import were committed, and the repository file was fetched back to confirm the committed contents. No GitHub Actions run or status check was returned for the new source commit, so compilation and CI remain unverified. The prior inverse-limit commit's successful Lean and Python checks do not verify this new module.


## 14. Typed ledgers and cross-layer translation

A common scalar ledger is a useful special case, not a universal premise. Different material layers may expose different coordinate systems, units, state variables, or experimentally accessible observables. The formal module `VLMath/Core/LayerEnergyTranslation.lean` now includes a typed translation structure:

- each source layer has an additive energy-coordinate type;
- each target layer has its own additive coordinate type;
- a declared additive map transports the source coordinate into the target coordinate;
- a signed exchange term accounts for the declared interface contribution.

For two adjacent translations, the composed balance transports the first interface exchange through the second coordinate map before adding the second exchange. The formal identity is conditional on intermediate-coordinate agreement. It does **not** assert that every physical interface admits such a map, that the map is unique, or that all relevant interactions are additive.

The coordinate map is not assumed to be bounded, norm-preserving, order-preserving, positive, or surjective. This is intentional: those are possible properties to investigate in particular models, not universal axioms to impose on the research space.

### 14.1 Reservoirs and hidden state

A layer's state may be enlarged to include reservoirs, modes, internal degrees of freedom, and interface memory. If a balance appears not to close, the residual is initially an *unresolved accounting term*. It is not automatically energy destruction, creation, or a violation of conservation.

A useful modeling progression is:

1. write the observed-layer balance;
2. retain the residual as an explicit unknown;
3. introduce candidate reservoir coordinates only when justified;
4. test whether an augmented balance closes;
5. state the physical assumptions under which the augmented balance is conserved.

This keeps observer incompleteness distinct from physical nonconservation.

### 14.2 Path dependence and translation holonomy

If a state can travel between two layers by multiple translation paths, compare the resulting target coordinates and states. A discrepancy between paths may indicate:
- genuine path-dependent interaction;
- an omitted reservoir or memory variable;
- a coordinate calibration mismatch;
- noncommuting transformations;
- measurement error or finite-resolution effects.

Do not force path independence. Instead define a path-comparison observable and investigate its invariants. In a suitable model, a closed translation loop may induce a nontrivial transformation of the internal state or ledger; this is a useful analogue of holonomy, not evidence of a new physical effect by itself.

### 14.3 Open formal questions

1. **Typed path composition:** generalize the two-edge theorem to arbitrary finite paths with dependent layer-specific coordinate types.
2. **Reservoir closure:** characterize when adding a reservoir state turns an observed balance into an exact conserved quantity.
3. **Path comparison:** formalize conditions for path independence and quantify the obstruction when two paths disagree.
4. **Nonlinear interfaces:** replace additive coordinate maps with explicitly specified nonlinear coupling laws, without assuming a universal linearization.
5. **Observer adequacy:** determine which finite family of layer observers can detect a budget violation or distinguish path-dependent outcomes.
6. **Physical interpretation:** connect any formal coordinate map to calibrated operational quantities before treating it as a physical energy conversion.

The current Lean theorem proves only the algebraic composition identity under its stated additive-map and interface-agreement assumptions. It does not prove reservoir closure, conservation across arbitrary matter, or any unbounded energy-preservation claim.


## 15. Translation networks, path dependence, and holonomy

A material-layer system is more naturally represented as a directed graph or category than as one linear chain. Let objects be layer/state domains and arrows be admissible translations. Composition is defined only when source and target types match. A path is a composable sequence of arrows; a closed path begins and ends at the same layer.

### 15.1 Path transport and exchange cocycles

For a path
`gamma = (f_1, ..., f_n)`
with compatible typed energy maps `phi_i` and interface exchanges `delta_i`, the final-coordinate exchange is the ordered transported sum

`Delta_gamma = phi_n ... phi_2(delta_1) + phi_n ... phi_3(delta_2) + ... + phi_n(delta_{n-1}) + delta_n.`

For a one-edge path, this is simply `delta_1`. For two edges it is the composition theorem already formalized in `LayerEnergyTranslation.lean`. This expression is not an untyped sum: every term is transported into the final coordinate space before addition.

The composition law has the structure of a cocycle over path concatenation. If `gamma: A -> B` and `rho: B -> C`, then

`Delta_(rho after gamma) = Phi_rho(Delta_gamma) + Delta_rho.`

Here `Phi_rho` is the composite coordinate map of the second path. This identity is the natural induction invariant for a future arbitrary-finite-path Lean development.

### 15.2 Path independence is a theorem to earn

Suppose `gamma_1` and `gamma_2` have the same source and target. There are at least three distinct comparisons:

1. **State path independence:** the resulting target states are equal.
2. **Coordinate path independence:** the transported source energy coordinates agree.
3. **Exchange path independence:** the final-coordinate exchange terms agree.

None implies the others without additional assumptions. Two paths may reach observationally equivalent states but differ in hidden reservoir state; their measured energy coordinates may agree while their internal configurations differ; or their state maps may agree while their declared exchange ledgers differ.

For a closed path `gamma: A -> A`, the composite state map is an endomorphism of the layer state space. Its action is a candidate holonomy. It can have nontrivial fixed points, cycles, or invariant subsets. If the state space has extra algebraic structure, further invariants may be available. In a linear model, for example, similarity-invariant data may characterize the conjugacy class of the loop map. Such mathematical structure does not by itself imply a physical holonomy effect.

### 15.3 Coordinate changes and gauge covariance

A coordinate description should not create a physical effect merely because a different basis or calibration is chosen. If each layer's coordinate system is changed by an invertible map, edge maps and exchange terms must transform coherently. Closed-loop maps then transform by conjugation at the base layer. Consequently, properties invariant under conjugation are candidates for coordinate-independent descriptions.

This gives a stringent test for proposed discoveries: distinguish a genuine path invariant from an artifact of coordinate choice. The appropriate equivalence group depends on the actual admissible coordinate transformations; do not assume every invertible map is physically admissible.

### 15.4 Hidden reservoirs as state augmentation

An observed layer state `x` may fail to determine its own next state. The same observed `x` can evolve differently depending on an unobserved reservoir or interface-memory state `r`. The observed dynamics are then not Markovian:

`x_next = F(x, r).`

An augmented state may restore closure:

`(x_next, r_next) = G(x, r).`

The useful question is not whether a residual should be declared lost or created, but whether there exists a reservoir state space and transition law that makes the augmented dynamics closed and compositionally consistent.

A practical hierarchy:
- observed closure: next observations depend only on current observations;
- finite-memory closure: a bounded history suffices;
- reservoir closure: an explicit latent state suffices;
- observer-tower closure: increasing observer resolution converges to a state description adequate for the questions being asked.

A successful closure is relative to a specified observer family and model class. It is not proof that all physically relevant degrees of freedom have been found.

### 15.5 Observer-relative path equivalence

For observer family `F`, define two paths to be equivalent at resolution `n` when every observer/action probe of depth at most `n` gives the same result after either path. This yields a nested family of path-equivalence relations. Their inverse-limit quotient can represent distinctions that persist at every finite observational resolution.

This creates a bridge to the existing finite-horizon observer and inverse-limit work. It also raises a subtle issue: path equivalence at every finite depth need not imply equality of microscopic states. It implies equality only with respect to the chosen observer/action language. The limiting object is therefore an observer-completion, not automatically a complete physical ontology.

### 15.6 Formalization milestones

1. Define typed paths as composable arrows and prove the transported-exchange cocycle by induction on path length.
2. Define parallel-path equivalence separately for state maps, coordinate maps, and exchange ledgers.
3. Define loop endomorphisms and prove coordinate covariance under admissible changes of coordinates.
4. Add a reservoir-state extension and prove a sufficient condition for observed dynamics to become Markovian after augmentation.
5. Define finite-horizon observer equivalence on paths and prove refinement with increasing horizon.
6. Relate the inverse-limit path quotient to the state observer quotient, stating exactly which observation language is retained.

The first formal theorem should be algebraic and assumption-transparent. Physical interpretation and empirical validation remain separate obligations.


## 16. Computational capability is not identical to an energy coordinate

A central conceptual separation is necessary. A translation can preserve computational capability without preserving a particular scalar energy coordinate, and equality of energy coordinates does not guarantee preservation of computational capability.

For a layer state (s), define its finite-horizon observable behavior language (L(s)) as the set of traces that can be produced by admissible action sequences and the declared observer family. The language depends on the action alphabet, observer set, horizon, and acceptance criterion; those choices must be recorded.

A translation (T:A\to B) is behavior-preserving relative to an observation map when every source trace can be matched by a target trace:

`L_A(s) subseteq L_B(T(s)).`

Equality gives observational equivalence. Reverse inclusion is a separate condition, not implied by forward preservation. This is a relational, task-facing notion of capacity; it is not a thermodynamic energy measurement.

For stateful systems, the stronger approach is a simulation relation (R) between source and target states. A forward simulation requires:
- related initial states;
- preservation or matching of observable outputs;
- every source transition to be matched by an admissible target transition;
- the successor states to remain related.

A bisimulation requires matching in both directions. Bisimulation is often stronger than necessary for preserving a one-way computational capability, but it is useful when claiming full behavioral equivalence.

### 16.1 Why this matters for layered preservation

A material translation might:
- preserve all task-relevant traces while changing internal representation;
- expose additional behaviors in the target;
- preserve a selected observer family while changing unobserved degrees of freedom;
- preserve the energy ledger while losing a computationally relevant distinction;
- change the measured ledger while preserving the task language;
- require an augmented reservoir state to preserve future behavior.

These cases must not be collapsed into one scalar notion of efficiency. Track at least three independent questions: ledger balance, behavioral capability, and observer adequacy.

### 16.2 Predictive state and minimal sufficient augmentation

Given a transition system and observer language, define two states to be predictively equivalent when every future admissible action sequence yields the same observations. The quotient by this equivalence is a minimal state description for predicting the declared observations, under the chosen transition semantics.

This is the natural bridge to the finite-horizon observer tower:
- finite horizon (n): states agree on all probes up to depth (n);
- increasing horizons: the equivalence relations refine;
- limiting equivalence: states agree on every finite probe in the chosen language;
- quotient: retain exactly the distinctions needed for future-observation prediction.

This quotient need not identify microscopic states. It is minimal only relative to the declared probes and observations. Adding new observers or actions can refine it.

The reservoir question can now be made sharper: does adding a candidate reservoir coordinate refine the state until the observed transition becomes Markovian? A sufficient exact condition is that the augmented transition is a well-defined function of the augmented current state. A quotient is predictive only if its equivalence relation is a transition congruence for the chosen actions.

### 16.3 No premature capacity ceiling

No fixed numerical upper bound on cross-layer preservation is introduced here. The formal model allows arbitrary carrier sets, arbitrary additive coordinate groups, and unrestricted exchange functions. The behavioral model compares trace languages and simulation relations rather than assigning a universal scalar capacity.

This openness is not a claim that physical resources are unlimited. It means that any finite bound must be derived from explicit assumptions about a specified physical model, admissible controls, environment, observers, and time horizon. A bound for one model is not silently promoted to a theorem about all possible material translations.


## 17. Predictive-state minimality and the memory boundary

The observer and translation programmes meet at a useful theorem about state
compression. Let a deterministic abstraction be a map

`q : X \to Q`

and let `step_a : X \to X` be the source transition for each admissible
action `a`. Define its kernel by

`x R_q y  iff  q(x) = q(y).`

Assume:

1. **Present-observation adequacy:** if `q(x) = q(y)`, then every current
   observer in the declared family gives the same result on `x` and `y`.
2. **Transition congruence:** if `q(x) = q(y)`, then
   `q(step_a(x)) = q(step_a(y))` for every declared action `a`.

Then equality under `q` implies equality under every finite future action
word and every observer coordinate. In symbols,

`R_q subseteq ~_future.`

The proof is induction over action words: the base case is present-observation
adequacy; the inductive step uses transition congruence to keep the abstract
states equal after the first action, then applies the induction hypothesis to
the remaining suffix.

This gives a precise minimality statement. The all-future observer relation is
the **coarsest transition-congruent refinement of the present observer
kernel**. Any other deterministic abstraction that preserves current
observations and has well-defined abstract transitions may keep additional
distinctions, but it cannot merge states that the all-future observer can
separate. Conversely, the future-observer quotient itself admits the induced
action transitions, as established in `FutureObserver.lean`.

The new theorem
`RepresentationFamily.predictive_abstraction_refines_future` packages this
criterion for an arbitrary abstract-state map. The general relation theorem
and quotient transition construction remain in `FutureObserver.lean` and
`FiniteHorizonObserver.lean`. The existing finite example in
`Examples/FutureObserver.lean` is a witness: `(false, false)` and
`(false, true)` agree under an observer of the first coordinate, but a
transition that copies the second coordinate into the first distinguishes
them. This is an exact finite counterexample, not a physical reservoir
experiment.

### 17.1 The memory boundary

This result suggests a disciplined rule for computational memory:

> A distinction may be discarded from predictive state only when no
> admissible future action and no declared future observer can expose it.

That rule is always relative to a declared action alphabet and observer
family. A finite-horizon test establishes only horizon-relative safety. New
actions, observers, external inputs, or mutable dependencies may refine the
future kernel and make an earlier compression inadequate.

This is directly relevant to several system architectures:

- **Intelligent Emulation:** the emulator's compact state should preserve
  every distinction that can affect future instruction execution, I/O,
  control flow, or observable failure. The theorem gives a target for state
  minimization; it does not prescribe a particular bytecode or emulator.
- **E-CPU:** a checkpoint is sufficient only if resuming from it preserves
  future execution and evidence behavior under the declared continuation
  actions. Execution state alone may be insufficient when external
  dependencies or source versions can change.
- **FileVisor:** a resumable observation should retain the interpreter state,
  verified observations, source identity/version evidence, and dependency
  information needed for future reads. It need not silently materialize the
  entire remote source, but it must revalidate when the source's identity or
  mutability invalidates the checkpoint assumptions.
- **In-Formation-Space:** a rolling cache can discard transient data when its
  predictive contribution is represented elsewhere. Structural memory should
  retain distinctions that still change future classification, action, or
  measurement. This is a criterion for safe forgetting, not a claim that
  current models can compute the exact quotient at scale.

### 17.2 Three levels of compression claim

Keep these claims separate:

1. **Finite-horizon compression:** no distinction is exposed by the tested
   action words up to depth `n`.
2. **All-finite-future compression:** no finite word in the declared action
   language exposes a distinction.
3. **Physical-state completeness:** every physically relevant distinction is
   represented.

The first is a bounded certificate. The second is a mathematical statement
relative to a fixed model and observer language. Neither implies the third.
A future observer quotient is therefore a minimal predictive state for the
specified task, not an assertion that the quotient exhausts physical reality.
