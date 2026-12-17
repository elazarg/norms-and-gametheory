# 3. Standards, incentives and authority

A club can prohibit a particular action, physically prevent it, or attach a cost to it. Each changes a different part of a game. A prohibition gives a test of compliance. Prevention changes which deviations are available. A cost may change how a player ranks two outcomes.

## Screening incumbents and restricting moves

Let $C(M)$ be the equilibrium set of an abstract problem on menu $M$, and let $P$ be the permitted set. Suppose a prohibition leaves the original moves and payoffs intact. Screening the equilibria for compliance gives $C(M)\cap P$. If instead prohibited moves are blocked as well, the result is $C(M\cap P)$. Contraction gives

$$
C(M)\cap P\subseteq C(M\cap P).
$$

In the [first courier game](../README.md) suppose the club now requires $10$. The first courier would gain by switching to gate 0, so no full-menu equilibrium complies. If the club physically enforces both assignments, $10$ is the only feasible profile and is stable.

**Equality test.** The [general screening theorem](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/research/models.md#screening-and-restricting-a-menu) applies because each deviation can be tested separately. The two interventions agree on every menu exactly when each valid, permitted incumbent survives against every prohibited rival. Necessity follows by offering just that pair. Conversely, a permitted incumbent that survives within $P$ then passes the tests against all the removed rivals as well. See [`refine_eq_restrict_iff`](../NormsAndGameTheory/Deviations.lean) and [`blocking_changes_equilibrium`](../NormsAndGameTheory/Examples.lean).

For a real-payoff game the test says that no unilateral departure from permission is profitable. Indifference at the boundary is allowed.

## One set of standards for value and permission

The [normative scheme](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) ranks actions by the standards they violate. Violating a subset of the standards violated by another action counts as at least as good. A designated mandatory subset determines permission. Some standards may also confer authority to change what is in force.

To compare such a system with a game, take a profile $x$ as the situation. Hold the other players fixed. Player $i$ may choose $a$ exactly when $x[i\gets a]\in P$. This is a conditional permission. The model makes no assumption that the player can observe the others' choices.

Fix an arbitrary classification of possible events as recognized or rejected. Allow the standards, their contents and the grants of authority to be chosen freely, as in the scheme's representation theorem. In particular, contents may vary with the situation. A specified family of rankings can be generated together with these permissions exactly when permission passes to every action ranked at least as high as a permitted action on the same line.

**Unobserved normative value.** This condition imposes no restriction on $P$ or on recognition. For example, take the ranking that compares each action only with itself. This works alongside any game on the same profiles. Even knowing all unilateral incentives leaves the classification of events open under these assumptions.

**Normative value identified with private payoff.** The condition becomes

$$
x\in P,\quad y=x[i\gets a]\notin P
\quad\Longrightarrow\quad u_i(y)<u_i(x).
$$

Indeed, if $y$ tied or improved upon $x$, the scheme would permit it. Conversely, the strict inequality rules out every failure of upward closure. This criterion is stronger than the equality test for screening and blocking. It also leaves players free to prefer one permitted action to another.

The two payment schemes in the [opening example](../README.md) illustrate how much the full equilibrium set conceals. In the first game the second courier can take the permitted profile $11$ to the prohibited profile $10$ without losing anything. In the second game every departure from permission costs the mover 1. The schemes have the same equilibria. Only the second admits a common set of standards generating both the private rankings and the specified permissions. This holds for every choice of recognized events. See [`same_equilibria_different_generation`](../NormsAndGameTheory/Examples.lean).

See [`generated_iff`, `exists_generated` and `generated_incentives_iff`](../NormsAndGameTheory/Standards.lean). These statements use the freedom to construct a scheme. A fixed catalogue of standards or an independent rule determining which events count would require additional tests.

## The special role of a unique permitted profile

Suppose $P=\lbrace x\rbrace$. Every genuine unilateral deviation from $x$ leaves permission. The criterion above says precisely that $x$ is a **strict Nash equilibrium**. Other equilibria may exist. If the couriers both prefer to meet, a club can require $00$ even though $11$ remains a strict equilibrium too.

For several permitted profiles, suppose additionally that each permitted profile is Nash. A move between two such profiles must be a tie for the mover, since they can also reverse it. A move out of permission must be a strict loss under the scheme. The strict equilibria among the permitted profiles are therefore exactly the isolated members. Nothing in this argument tests a deviation starting at a prohibited profile unless it reverses one of the moves just considered.

See [`generated_singleton_iff` and `strict_iff_isolated_of_generated`](../NormsAndGameTheory/Standards.lean).

## Limits of the comparison

These results concern full sets of pure equilibria at specified menus. An observed practice, beliefs about compliance, a claim of authority and a recognized institutional change are separate data. In particular, a unique permitted profile need not be selected in play. Connecting equilibrium to the persistence of a convention would require a model of information and behavior.

[Previous chapter](representation.md) · [Project home](../README.md)
