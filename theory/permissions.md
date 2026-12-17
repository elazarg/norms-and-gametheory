# 1. Permissions and incentives

A **profile** $x$ gives one action $x_i$ for each player $i$. Let $X$ be the set of profiles. A **menu** $M\subseteq X$ lists the profiles that are physically available. A fixed set $P\subseteq X$ lists the profiles the code permits. On menu $M$, compliance selects $M\cap P$.

Write $x[i\gets a]$ for the profile obtained by changing only player $i$'s action to $a$. Given real payoffs $u_i$, define

$$
N_u(M)=\lbrace x\in M\mid
\forall i,a,\quad x[i\gets a]\in M\ \Longrightarrow\
u_i(x[i\gets a])\le u_i(x)\rbrace.
$$

When $M=\prod_i B_i$ is a **product menu**, each player independently chooses an action from $B_i$. The formula gives the pure Nash equilibria of this smaller game. For an arbitrary joint menu, a deviation is feasible only when the resulting profile belongs to $M$. This convention matters when a restriction links the players' actions.

The formula agrees with GameTheory on $X$ and with MathEconLib's restriction of action types on products. See [`univ_iff_nash` and `product_iff_nash`](../NormsAndGameTheory/Menus.lean).

## One observation and freely chosen incentives

Suppose there are finitely many players and $P$ is nonempty. Give every player the same payoff

$$
u(x)=-\min_{y\in P}\big|\lbrace i\mid x_i\ne y_i\rbrace\big|.
$$

The count is a natural number, so a minimum exists even for infinite action sets. Every permitted profile attains zero. Outside $P$, take a nearest permitted profile. A player whose action differs can copy that coordinate and reduce the distance by at least one. Thus both the global maximizers and the pure Nash equilibria are exactly $P$.

A **strict equilibrium** requires a loss from every genuine unilateral change. In this construction the strict equilibria are the isolated members of $P$, those that have no other member one unilateral change away. In any game a strict equilibrium cannot be one move away from even a weak Nash equilibrium. The same player can reverse the move and strictly gain.

Consequently a nonempty set is exactly the set of strict equilibria of some game on these actions if and only if all its members are isolated. This develops the [joint guidance argument](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/research/comparison.md#the-strict-equilibrium-test). See [`exists_common_payoff` and `strict_implementation_iff`](../NormsAndGameTheory/JointGuidance.lean).

## A fixed game under changing restrictions

Keep $u$ and $P$ fixed. The following tests are necessary and sufficient for $N_u(M)=M\cap P$ on the indicated menus. A menu admits compliance when $M\cap P$ is nonempty.

| Menus tested | Exact condition |
|---|---|
| The full menu alone | Every permitted profile is Nash. Every prohibited profile has a profitable unilateral change. |
| Every product menu admitting compliance | Every permitted profile is Nash. For each prohibited $x$ and permitted $y$, some player gains at $x$ by copying their own coordinate of $y$. |
| Every joint menu admitting compliance | Every permitted profile is Nash. For each prohibited $x$ and permitted $y$, a single player can move directly from $x$ to $y$ and gain. |
| Every joint menu, including those where compliance is impossible | All profiles are permitted. Every player is indifferent to every unilateral change of their own action. |

The first row means Nash on $X$, as do the incumbent tests in the next two rows. Comparing the first three rows as increasingly demanding tests presumes $P\ne\varnothing$. For $P=\varnothing$ both tests conditional on compliance are vacuous.

**Proof.** Removing options cannot remove an equilibrium that remains available. It suffices to check each permitted profile on the largest menu. To rule out $x$ when $y$ is available, check the smallest relevant menu containing both. If $x$ has a profitable move there, it has one in every larger menu.

For product menus the smallest such menu is $\prod_i\lbrace x_i,y_i\rbrace$. A player can switch to their own coordinate of $y$. The result may still be prohibited. For joint menus the smallest menu is $\lbrace x,y\rbrace$, so the move must reach $y$ itself. In the last row every singleton supports its only profile. Universal permission follows. Testing each unilateral pair in both directions forces a tie. These conditions plainly suffice.

This argument applies the [smallest-menu test](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/research/models.md#agreement-when-compliance-is-possible) for any rule satisfying contraction. The [general proof in Lean](https://github.com/elazarg/normative-metatheory/blob/da6aba97cf33ceda7b2f09f0e73ff53efbb42f95/Normative/Guidance.lean) is `Guidance.agrees_iff_smallest`. The game-specific results are [`feasible_products_iff`, `feasible_menus_iff` and `all_menus_iff`](../NormsAndGameTheory/Permission.lean).

**Free payoffs on all joint menus admitting compliance.** A game exists exactly when every prohibited profile is one unilateral change away from every permitted profile. Necessity follows from the third row. For sufficiency give everyone 1 on $P$ and 0 elsewhere. See [`feasible_implementation_iff`](../NormsAndGameTheory/Permission.lean).

## Strict differences between the tests

The [opening example](../README.md) separates the first two rows. For the next distinction, require both couriers at gate 0 and pay each the number of couriers there. On every product menu where $00$ is feasible, each courier away from gate 0 can switch to it and gain. On the joint menu $\lbrace00,11\rbrace$ neither can move alone, so both profiles are stable. No choice of payoffs can remove $11$ from that menu's equilibria.

Finally, let a rule permit both meeting places $00$ and $11$. Pay each courier 1 for meeting and 0 for missing the other. Each mismatch can be corrected unilaterally to either meeting place. The rule and the equilibrium test agree on every menu admitting compliance. On the singleton $\lbrace01\rbrace$ the rule permits nothing and the game has one equilibrium.

[Examples in Lean](../NormsAndGameTheory/Examples.lean) · [Next chapter](representation.md)
