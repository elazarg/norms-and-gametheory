# Norms and game theory

Two couriers choose between gates 0 and 1. A rule permits them to use different gates only if the first courier goes to gate 0. Write $10$ for the first courier at gate 1 and the second at gate 0. This is the only prohibited outcome.

Consider two ways the couriers might be paid. A pair of numbers gives the first and second couriers' payoffs. Each prefers a higher payment.

| Profile | Permitted | First courier bears the cost | Both bear the cost |
|---|---|---|---|
| 00 | Yes | (1, 1) | (1, 1) |
| 01 | Yes | (1, 1) | (1, 1) |
| 10 | No | (0, 1) | (0, 0) |
| 11 | Yes | (1, 1) | (1, 1) |

In either game the pure Nash equilibria are exactly the permitted profiles. At $10$ the first courier can gain by switching gates. At every other profile both already get the highest payment.

Now close gate 0 to the first courier. Only $10$ and $11$ remain available. In the first game the second courier gets 1 at either gate, so both profiles are equilibria. In the second game the second courier will gain by leaving $10$. Only $11$ remains an equilibrium. The rule still permits exactly $11$.

**Even a complete list of equilibria can leave open whether incentives will continue to support a rule after one action becomes unavailable.** The games also differ in [whether one set of standards can explain both the permissions and the private rankings](theory/standards.md#one-set-of-standards-for-value-and-permission). The [example and its variations](NormsAndGameTheory/Examples.lean) are checked in Lean.

## Three comparisons

The project studies [normative systems](https://github.com/elazarg/normative-metatheory) alongside two Lean libraries for economics, [GameTheory](https://github.com/elazarg/GameTheory) and [MathEconLib](https://github.com/matheconlib/matheconlib).

| Comparison | Result |
|---|---|
| [Permissions and incentives](theory/permissions.md) | With finitely many players, any nonempty set of profiles can be the pure equilibria of a game with a common payoff. Requiring agreement under changes in the menu imposes further conditions. |
| [Recovering a game from choices](theory/representation.md) | Offering two actions to one player at a time recovers all unilateral comparisons, provided the observations are equilibrium sets. The same tests determine when a common payoff or a ranking of whole profiles suffices. |
| [Standards, incentives and authority](theory/standards.md) | If the code ranks a player's actions by private payoff, every unilateral departure from permission must strictly hurt that player under the scheme studied here. With one permitted profile this condition is strict Nash. |

Each comparison fixes a different part of the description. Constructing payoffs for a given rule establishes a possibility. Learning the actual incentives, the source of a duty or the effect of an official act requires further evidence.

## The Lean libraries

[The translations](NormsAndGameTheory/MathEcon.lean) identify normative guidance with MathEconLib choice functions and rankings with its preferences after reversing the argument order. Both allow empty choices and incomplete comparisons. Contraction agrees with substitutability. MathEconLib's maximizers are greatest elements.

For real payoffs on profiles, the two game libraries agree on pure Nash and strict Nash. More generally, [agreement on the comparisons that deviations can reach](NormsAndGameTheory/Menus.lean) suffices to transfer pure Nash between the two descriptions. No comparison of mixed or Bayesian equilibria is assumed here.

## Checking the proofs

With Lean installed through Elan, run the following from this directory.

```sh
lake exe cache get
lake build
```

The [manifest](lake-manifest.json) pins all three libraries. This project uses Lean and Mathlib 4.37.0. The pinned MathEconLib revision targets 4.36.0 upstream. The build checks the imported modules and their dependencies against 4.37.0.

The [library entry point](NormsAndGameTheory.lean) imports the entire development. Each chapter links the relevant Lean modules and names the main theorems.
