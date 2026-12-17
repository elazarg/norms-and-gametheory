module

public import NormsAndGameTheory.Menus

/-!
# Local stability and a ranking of whole profiles

A shared payoff compares unilateral deviations. Applying a ranking directly
to a whole menu compares every pair in it, including pairs that no one player
can traverse. The difference is observable.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory Normative
open Normative.Guidance (survives)

variable {ι : Type*} {sig : GameSignature ι} [DecidableEq ι]
variable (u : Profile sig → ι → ℝ)

/-- A rival excludes the incumbent from their pair exactly when it can be
reached in one profitable deviation. -/
theorem improving_iff (x y : Profile sig) :
    ImprovingStep (profileForm sig) (euPreference u) x y ↔
      ¬ survives (nashChoice u) x y := by
  have gain : ImprovingStep (profileForm sig) (euPreference u) x y ↔
      ∃ i a, y = Profile.update x i a ∧ u x i < u y i := by
    simp only [ImprovingStep, profileForm, id_eq, Preference.strict, Rank.strict,
      euPreference_pure_iff, ← lt_iff_le_not_ge]
    rfl
  rw [gain]
  constructor
  · rintro ⟨i, a, rfl, h⟩
    rwa [survives_update, not_le]
  · intro h
    by_cases hm : ∃ i a, Profile.update x i a = y
    · obtain ⟨i, a, rfl⟩ := hm
      rw [survives_update, not_le] at h
      exact ⟨i, a, rfl, h⟩
    · exact (h (survives_of_no_move u fun i a e => hm ⟨i, a, e⟩)).elim

private theorem self_survives (x : Profile sig) : survives (nashChoice u) x x := by
  simp only [survives, Set.pair_eq_singleton]
  exact (singleton_iff_valid (strategicGame u).nashProblem x).mpr trivial

/-- A single preorder selects the equilibria as its greatest elements exactly
when survival against one rival is transitive. -/
theorem greatest_iff :
    (∃ R : Normative.Ranking (Profile sig), R.greatest = nashChoice u) ↔
      Rank.Transitive (survives (nashChoice u)) := by
  exact Guidance.greatest_iff (nash_pairwise u).1 (nash_pairwise u).2 (self_survives u)

/-- A single preorder selects the equilibria as its maximal elements exactly
when two successive profitable moves always admit a direct profitable move. -/
theorem maximal_iff :
    (∃ R : Normative.Ranking (Profile sig), R.maximal = nashChoice u) ↔
      Rank.Transitive (ImprovingStep (profileForm sig) (euPreference u)) := by
  rw [Guidance.maximal_iff (nash_pairwise u).1 (nash_pairwise u).2 (self_survives u)]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  rw [improving_iff u x y, improving_iff u y z, improving_iff u x z]

end NormsAndGameTheory
