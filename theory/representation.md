# 2. Recovering a game from choices

Suppose we know a rule $C$ that assigns a set $C(M)\subseteq M$ to each menu of profiles. For example, a rule might report all the equilibria of each restricted game. One recorded play gives much less information. A profile absent from a record of play may still have been an equilibrium.

Write $xRy$ when $x\in C(\lbrace x,y\rbrace)$. We say that $x$ **survives** comparison with $y$. On the diagonal $xRx$ records whether $x$ survives alone. Survival may have several explanations. The players might be indifferent between two profiles, or the move from one to the other might require cooperation.

## The information in pairs

Two conditions let us reconstruct every menu from pairs.

- **Contraction.** An option selected on a menu remains selected on any smaller menu containing it.
- **Expansion.** An option selected on every menu in a nonempty family is selected on their union. The family may be infinite.

Together they are equivalent to

$$
C(M)=\lbrace x\in M\mid \forall y\in M,\ xRy\rbrace.
$$

Contraction gives the pair tests. For the converse, take the union of the pairs containing $x$ and each rival, including $x$ itself. This is the [pair theorem for guidance](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/Normative/Guidance.lean).

**Abstract equilibrium problems.** MathEconLib allows an arbitrary set of states, a validity condition for incumbents and, for each possible deviator, a relation describing possible moves. On a menu restrict both incumbents and targets to that menu. An equilibrium must be valid and every deviator must weakly prefer the incumbent to every available target of their own moves.

Such problems give exactly the rules above. Each rival can be tested separately. Conversely, given $R$, declare $x$ valid when $xRx$. Introduce one deviator per target $y$ who receives 1 at $y$ and 0 elsewhere. The Lean construction uses truth values ordered by implication for these two rewards. Let this deviator move from $x$ to $y$ exactly when $xRy$ fails. An invalid state already fails alone. A valid state fails precisely when one of these moves is available.

Thus a singleton reveals validity. A pair reveals whether a particular rival defeats a valid incumbent. Several deviators may be able to make the same move, so their individual motives can remain unidentified. See [`equilibrium_representation_iff` and `survives_equilibria`](../NormsAndGameTheory/Deviations.lean).

## The restrictions imposed by individual control

Now fix the players and their action spaces. A **line** consists of profiles in which all players except one have fixed actions. A player controls the changes along their own line.

| Representation of the whole choice rule | Additional conditions beyond contraction and expansion |
|---|---|
| Abstract equilibrium problem | None |
| Strategic game with preordered payoffs | Every singleton survives. Both members survive a pair differing in two or more coordinates. On each line $R$ is transitive. |
| Strategic game with real payoffs and finite individual action sets | The same tests, with completeness on each line. For every pair on the line at least one member survives. |

**Necessity.** No unilateral change connects two profiles differing in several coordinates. For distinct profiles on a line exactly one player can make the change. With $y=x[i\gets a]$ the pair test therefore reads

$$
xRy \quad\Longleftrightarrow\quad u_i(y)\le u_i(x).
$$

The order on values supplies transitivity. Real values supply completeness.

**Sufficiency for preorders.** For player $i$ at $x$, use as payoff the set of profiles $z$ on the same line for which $xRz$. Order these sets by inclusion. If $xRy$ along this line, transitivity makes the set at $y$ a subset of that at $x$. Conversely, the set at $y$ contains $y$, so inclusion implies $xRy$. Each rival can be read as a standard met by the actions that survive against it. These constructed standards have no independently established authority.

**Sufficiency for real payoffs.** When a line is finite and its comparison complete, count the alternatives weakly below each action. Better actions have strictly larger counts and tied actions have equal counts. Each player can use a different scale for every fixed profile of the others. The Lean proof applies MathEconLib's finite preference theorem separately on each line. The number of players may be infinite. On infinite lines a real representation needs its own justification.

Both constructions reproduce the pair tests. Contraction and expansion then give equality on every menu. See [`ordinal_representation_iff` and `nash_representation_iff`](../NormsAndGameTheory/Representation.lean).

## Incomparability

With a partial ranking, two options can meet different standards. Suppose each courier meets exactly the standard bearing the number of the gate they use. Order the sets of met standards by inclusion. Switching gates exchanges two incomparable singletons.

At every profile each courier has a change whose payoff is incomparable with the current one. No profile satisfies the weak comparisons required for Nash. But no change is strictly better either. A test that only excludes strict gains accepts every profile. See [`incomparable`](../NormsAndGameTheory/Examples.lean).

The two tests agree on all menus exactly when all unilateral comparisons are complete. An incomparable pair alone witnesses failure, and with comparability the weak inequality is equivalent to the absence of a strict gain. See [`nash_eq_undominated_iff`](../NormsAndGameTheory/Menus.lean).

## Identification and common incentives

Once we know that a rule comes from a strategic game, observing every two-action menu with all other players fixed identifies every unilateral comparison. Those comparisons decide every joint menu, including ones with coupled restrictions. Thus two games agree on all product menus exactly when they agree on **all** menus. In [chapter 1](permissions.md) the comparator was a fixed permission rule, which need not be a game. That is why product and joint tests could differ there.

The observations leave payoff magnitudes and comparisons across different opponents' actions open. For real payoffs, a single shared score $p$ reproduces all the choices exactly when it is an **ordinal potential**. For each unilateral change $x$ to $y$ by $i$,

$$
u_i(x)<u_i(y) \quad\Longleftrightarrow\quad p(x)<p(y).
$$

This equivalence preserves ties as well. With only the full menu observed, even games without such a potential can have the same pure equilibria as a common-payoff game. See [`eq_iff_products`](../NormsAndGameTheory/Permission.lean) and [`nashChoice_eq_iff` and `common_payoff_iff_potential`](../NormsAndGameTheory/Menus.lean).

## A ranking of the whole group

A common payoff still leaves each player able to change only one action. The group, in contrast, can compare a profile with every member of a menu. Two [general tests for choice by a ranking](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/research/models.md#canonical-representatives) describe the difference for real payoffs.

- A single preorder selects the equilibria as its **greatest** elements on every menu exactly when $R$ is transitive on the entire profile space. The pair choices force that preorder to be $R$.
- A single preorder selects them as its **maximal** elements exactly when the profitable unilateral move relation is transitive. A move $x\to y$ in this relation is precisely a failure of $xRy$. Such failures must be the strict improvements of the group preorder. Conversely, a transitive improvement relation is irreflexive here, so adding equality gives the required preorder with better profiles ranked higher.

In particular, two successive profitable changes by different players preclude maximal choice. No unilateral move can achieve their combined result. Conversely, successive gains by the same player always admit a direct gain. See [`greatest_iff` and `maximal_iff`](../NormsAndGameTheory/JointRanking.lean).

**The two directions of failure.** In the [first courier game](../README.md) the only profitable change is $10\to00$. This relation is transitive, so maximal choice works. Greatest choice fails because $10$ survives against $11$ and $11$ against $00$, while $10$ loses to $00$. A shared payoff also fails. The three remaining sides of the square are ties for the player who can move. A common score would tie all four corners.

Conversely, pay everyone the number of couriers at gate 0. The common score gives the gains $11\to10\to00$ without a direct move $11\to00$. No group preorder selects the equilibria by maximality on every menu. The [courier proofs](../NormsAndGameTheory/Examples.lean) establish both separations.

[Previous chapter](permissions.md) · [Next chapter](standards.md)
