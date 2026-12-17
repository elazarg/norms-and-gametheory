module

public import NormsAndGameTheory.JointGuidance
public import MathEconLib.Choice.Conditions
public import MathEconLib.Choice.Maximizers
public import MathEconLib.GameTheory.Strategic.Basic

/-!
# Choice and equilibrium in MathEconLib

Choice and preference translate in both directions. For real payoffs on
profiles we compare the two libraries' equilibrium tests on the same game.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory MathEconLib.Choice MathEconLib.Preferences

variable {X : Type*}

/-- Both structures select a subset of every menu, possibly empty. -/
def choiceEquiv (X : Type*) : Normative.Guidance X ≃ ChoiceFunction X where
  toFun C := ⟨C.choose, C.subset⟩
  invFun C := ⟨C.toFun, C.choose_subset⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The contraction axiom used in the pairwise representation theorem is
the substitutability condition used in matching theory. -/
theorem contracts_iff_substitutable (C : Normative.Guidance X) :
    C.Contracts ↔ (choiceEquiv X C).Substitutable := by
  rw [ChoiceFunction.substitutable_iff_chernoff]
  exact ⟨fun h _ _ hsub _ hx => h hsub hx.2 hx.1,
    fun h _ _ _ hsub hx hchosen => h hsub ⟨hchosen, hx⟩⟩

/-- Normative puts the better option first, MathEconLib puts it second. -/
def preferenceEquiv (X : Type*) : Normative.Ranking X ≃ Preference X where
  toFun R := ⟨fun x y => R.ge y x,
    { refl := R.refl, trans := fun _ _ _ h k => R.trans k h }⟩
  invFun R := ⟨fun x y => R.le y x, R.le_refl, fun h k => R.le_trans k h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- MathEconLib's maximizers are greatest elements even for partial rankings. -/
theorem greatest_eq_maximizers (R : Normative.Ranking X) (M : Set X) :
    R.greatest.choose M = maximizers (preferenceEquiv X R) M := rfl

variable {ι : Type*} {sig : GameSignature ι}

/-- Use the same actions and payoffs, exchanging the two payoff arguments. -/
def strategicGame {V : Type*} (u : Profile sig → ι → V) :
    MathEconLib.GameTheory.StrategicGame ι sig.Strategy V :=
  ⟨fun i x => u x i⟩

variable [DecidableEq ι]

theorem nash_iff_mathEcon (u : Profile sig → ι → ℝ) (x : Profile sig) :
    IsNash (profileForm sig) (euPreference u) x ↔ (strategicGame u).IsNash x := by
  rw [isNash_iff, MathEconLib.GameTheory.StrategicGame.isNash_iff]
  simp only [profileForm, id_eq, euPreference_pure_iff]
  rfl

theorem strictNash_iff_mathEcon (u : Profile sig → ι → ℝ) (x : Profile sig) :
    IsStrictNash (profileForm sig) (euPreference u) x ↔
      (strategicGame u).IsStrictNash x := by
  simp only [IsStrictNash, profileForm, id_eq, GameTheory.Preference.strict, Rank.strict,
    euPreference_pure_iff, le_refl, true_and, ← lt_iff_le_not_ge]
  rfl

end NormsAndGameTheory
