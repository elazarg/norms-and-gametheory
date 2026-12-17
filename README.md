# Norms and game theory

Two couriers have to meet at one of two gates. The rule permits either meeting place. It rules out the two profiles in which the couriers go to different gates. Each courier may therefore use either gate, yet these individual permissions alone fail to express the joint requirement.

This project compares joint permissions with the incentives of the people whose actions make up a joint choice. It uses [Normative metatheory](https://github.com/elazarg/normative-metatheory), [GameTheory](https://github.com/elazarg/GameTheory) and [MathEconLib](https://github.com/matheconlib/matheconlib). The first result develops the [strict equilibrium test](https://github.com/elazarg/normative-metatheory/blob/059644cc59c865079386fc1057a643f61a4a33cb/research/comparison.md#the-strict-equilibrium-test).

## Joint permissions and unilateral deviations

Fix finitely many players. Each has a set of actions, possibly infinite. A **profile** assigns one action to each player. Let $P$ be a nonempty set of permitted profiles. All profiles remain available in the game, including those outside $P$.

Give every player the same payoff. For a profile $x$, count how many players would have to change actions to reach the nearest permitted profile, and take the negative of that number.

$$
u(x) = -\min_{y\in P}\left|\lbrace i \mid x_i \ne y_i\rbrace\right|.
$$

The minimum exists because the possible counts form a nonempty set of natural numbers. Every permitted profile attains the greatest payoff, zero. At any other profile, choose a nearest permitted profile. One of the players whose actions differ can switch to the corresponding action in that profile. This strictly reduces the distance.

It follows that the **pure Nash equilibria** are exactly $P$. A **strict equilibrium** requires every genuine unilateral change to lower the player's payoff. In this game the strict equilibria are precisely the isolated members of $P$, those from which no single player can move to another permitted profile.

For the couriers both meeting places are strict equilibria. Suppose the first courier may instead use either gate while the second must use gate 0. The two permitted profiles now differ only in the first courier's action. No payoffs can make both equilibria strict. The first courier would have to prefer gate 0 to gate 1 and gate 1 to gate 0 against the same action of the second courier.

This obstruction holds even when the players have different preferences. Hence **a nonempty set is exactly the set of strict equilibria of some game on these actions if and only if every member is isolated**.

The construction chooses incentives freely and observes the entire profile. It shows how to reproduce one set of joint permissions. It leaves open which incentives are present in an actual institution and how its rules apply when the available actions change.

## Formal results

[JointGuidance.lean](NormsAndGameTheory/JointGuidance.lean) proves the construction in `exists_common_payoff` and the characterization in `strict_implementation_iff`. The theorem `nash_iff_greatest` expresses Nash equilibrium as a choice from each player's menu of unilateral changes.

[MathEcon.lean](NormsAndGameTheory/MathEcon.lean) establishes the following correspondences in Lean.

| Normative metatheory or GameTheory | MathEconLib | Scope |
|---|---|---|
| Guidance | Choice function | The selected set can be empty on any menu. |
| Ranking | Preference | The two libraries put the preferred argument in opposite positions. |
| Greatest elements | Maximizers | A candidate must compare favorably with every rival, including when the ranking is incomplete. |
| Contraction | Substitutability | An act chosen on a menu stays chosen on any smaller menu containing it. |
| Pure Nash and strict Nash | The corresponding predicates on strategic games | Outcomes record the profile and each player's payoff is real. |

## Checking the proofs

With Lean installed through Elan, run the following from this directory.

```sh
lake exe cache get
lake build
```

The [manifest](lake-manifest.json) pins all three libraries. The project uses Lean and Mathlib 4.37.0. The pinned MathEconLib revision targets 4.36.0 upstream. Only the imported modules and their dependencies have been checked here against 4.37.0.
