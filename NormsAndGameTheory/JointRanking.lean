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

variable {S : Type*}

/-- Pair menus recover a reflexive comparison used for greatest choice. -/
private theorem survives_pairwise {r : S → S → Prop} (hr : Rank.Reflexive r) (x y : S) :
    survives (Guidance.pairwise r) x y ↔ r x y := by
  change (_ ∈ _ ∧ ∀ z ∈ ({x, y} : Set S), r x z) ↔ _
  simp [hr x]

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
  constructor
  · rintro ⟨R, h⟩ x y z
    rw [← h]
    simp only [Normative.Ranking.greatest, survives_pairwise (r := R.ge) R.refl]
    exact R.trans
  · intro ht
    exact ⟨⟨_, self_survives u, fun {x y z} => ht x y z⟩,
      (Guidance.eq_pairwise (nash_pairwise u).1 (nash_pairwise u).2).symm⟩

private theorem maximal_pair (R : Normative.Ranking S) (x y : S) :
    ¬ survives R.maximal x y ↔ R.ge y x ∧ ¬ R.ge x y := by
  rw [Normative.Ranking.maximal, survives_pairwise (fun _ => id)]
  exact not_imp

/-- A single preorder selects the equilibria as its maximal elements exactly
when two successive profitable moves always admit a direct profitable move. -/
theorem maximal_iff :
    (∃ R : Normative.Ranking (Profile sig), R.maximal = nashChoice u) ↔
      Rank.Transitive (ImprovingStep (profileForm sig) (euPreference u)) := by
  constructor
  · rintro ⟨R, h⟩ x y z
    rw [improving_iff, improving_iff, improving_iff, ← h,
      maximal_pair, maximal_pair, maximal_pair]
    rintro ⟨hyx, bad⟩ ⟨hzy, _⟩
    exact ⟨R.trans hzy hyx, fun hxz => bad (R.trans hxz hzy)⟩
  · intro ht
    let r := survives (nashChoice u)
    have tr (x y z) (h : ¬ r x y) (k : ¬ r y z) : ¬ r x z :=
      (improving_iff u x z).mp
        (ht x y z ((improving_iff u x y).mpr h) ((improving_iff u y z).mpr k))
    let R : Normative.Ranking (Profile sig) :=
      { ge := fun x y => x = y ∨ ¬ r y x
        refl := fun _ => .inl rfl
        trans := by
          rintro x y z (rfl | h) k
          · exact k
          rcases k with rfl | k
          · exact .inr h
          · exact .inr (tr _ _ _ k h) }
    have comp (x y) : (R.ge y x → R.ge x y) ↔ r x y := by
      constructor
      · intro h
        by_contra bad
        rcases h (.inr bad) with e | k
        · subst y; exact bad (self_survives u x)
        · exact tr x y x bad k (self_survives u x)
      · rintro h (e | k)
        · exact .inl e.symm
        · exact (k h).elim
    refine ⟨R, ?_⟩
    calc
      R.maximal = Guidance.pairwise r :=
        congrArg Guidance.pairwise (funext fun x => funext fun y => propext (comp x y))
      _ = nashChoice u :=
        (Guidance.eq_pairwise (nash_pairwise u).1 (nash_pairwise u).2).symm

end NormsAndGameTheory
