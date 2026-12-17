module

public import NormsAndGameTheory.JointRanking
public import NormsAndGameTheory.Permission
public import NormsAndGameTheory.Standards

/-! # Two couriers, each choosing between two gates -/

@[expose] public section
noncomputable section

namespace NormsAndGameTheory.Couriers
open GameTheory
open Normative.Guidance (survives AgreesWhereFeasible)

abbrev gates : GameSignature Bool := ⟨fun _ => Bool, Unit⟩
abbrev point (a b : Bool) : Profile gates := fun i => if i then b else a

private theorem cases_point (x : Profile gates) : ∃ a b, x = point a b :=
  ⟨x false, x true, by funext i; cases i <;> rfl⟩

@[simp] theorem row (a b c : Bool) :
    Profile.update (point a b) false c = point c b := by
  funext i; cases i <;> rfl

@[simp] theorem column (a b c : Bool) :
    Profile.update (point a b) true c = point a c := by
  funext i; cases i <;> rfl

/-- Only the first courier is penalized at 10. -/
def privateCost (x : Profile gates) (i : Bool) : ℝ :=
  if x false && !x true && !i then 0 else 1

/-- Both couriers are penalized at 10. -/
def sharedCost (x : Profile gates) : ℝ := if x false && !x true then 0 else 1

/-- Both games have exactly the same full-menu equilibria. -/
theorem same_full_menu :
    (nashChoice privateCost).choose Set.univ =
      (nashChoice (fun x _ => sharedCost x)).choose Set.univ := by
  ext x
  obtain ⟨a, b, rfl⟩ := cases_point x
  cases a <;> cases b <;>
    simp [mem_nashChoice, Bool.forall_bool, privateCost, sharedCost,
      Profile.update, point]

/-- Holding the first courier at gate 1 reveals the difference. -/
theorem different_pair :
    survives (nashChoice privateCost) (point true false) (point true true) ∧
    ¬ survives (nashChoice (fun x _ => sharedCost x)) (point true false) (point true true) := by
  rw [← column true false true, survives_update, survives_update, column]
  simp [privateCost, sharedCost, point]

/-- The full-menu observation would suggest the same permission set in
either game. A product restriction refutes it in the private-cost game. -/
theorem full_not_product :
    ¬ AgreesWhereFeasible (nashChoice privateCost)
      ((nashChoice privateCost).choose Set.univ) (products gates) := by
  intro h
  have excluded : point true false ∉ (nashChoice privateCost).choose Set.univ := by
    intro hx
    have bad := ((mem_nashChoice privateCost _ _).mp hx).2 false false (Set.mem_univ _)
    rw [row] at bad
    exact one_pos.not_ge bad
  have allowed : point true true ∈ (nashChoice privateCost).choose Set.univ := by
    simp [mem_nashChoice, privateCost, Profile.update, point, Bool.forall_bool]
  obtain ⟨i, gain⟩ := ((feasible_products_iff _ _).mp h).2 _ excluded _ allowed
  cases i <;> simp [privateCost, Profile.update, point] at gain

/-- Full-menu data leave open whether the same standards could give both
the private rankings and the permissions in the opening example. -/
theorem same_equilibria_different_generation {E : Type*}
    (D : Normative.Dynamics (Profile gates) E) :
    let P := {x : Profile gates | (x false && !x true) = false}
    (nashChoice privateCost).choose Set.univ = P ∧
    (nashChoice (fun x _ => sharedCost x)).choose Set.univ = P ∧
    Generated D P (incentives (fun x _ => sharedCost x)) ∧
    ¬ Generated D P (incentives privateCost) := by
  intro P
  have eq : (nashChoice privateCost).choose Set.univ = P := by
    ext x
    obtain ⟨a, b, rfl⟩ := cases_point x
    cases a <;> cases b <;> simp [P, mem_nashChoice, Bool.forall_bool,
      privateCost, Profile.update, point]
  refine ⟨eq, same_full_menu.symm.trans eq, ?_, ?_⟩
  · rw [generated_incentives_iff]
    intro x hx i a ha
    change (x false && !x true) = false at hx
    have bad := Bool.eq_true_of_not_eq_false ha
    simp [sharedCost, hx, bad]
  · rw [generated_incentives_iff]
    intro h
    have bad := h (point true true) rfl true false (by simp [P, point, Profile.update])
    simp [privateCost] at bad

/-- The first game has no shared payoff preserving all menu choices.
The three ties would force a tie across the one strict comparison. -/
theorem no_common_payoff :
    ¬ ∃ p : Profile gates → ℝ, nashChoice privateCost = nashChoice (fun x _ => p x) := by
  rintro ⟨p, h⟩
  have e := (nashChoice_eq_iff _ _).mp h
  have h₁ := e (point true false) true true
  have h₂ := e (point true true) false false
  have h₃ := e (point false true) true false
  have h₄ := e (point true false) false false
  simp only [row, column] at h₁ h₂ h₃ h₄
  have chain : p (point false false) ≤ p (point true false) :=
    le_trans (h₃.mp (by simp [privateCost, point]))
      (le_trans (h₂.mp (by simp [privateCost, point])) (h₁.mp (by simp [privateCost, point])))
  have := h₄.mpr chain
  exact one_pos.not_ge this

/-- The single strict improvement suffices for maximal choice on every menu. -/
theorem private_maximal :
    ∃ R : Normative.Ranking (Profile gates), R.maximal = nashChoice privateCost := by
  have step (x y : Profile gates)
      (h : ImprovingStep (profileForm gates) (euPreference privateCost) x y) :
      x false = true ∧ y false = false := by
    obtain ⟨i, a, rfl, hs⟩ := h
    have better : privateCost x i < privateCost (Profile.update x i a) i := by
      exact lt_of_not_ge fun he => hs.2 ((euPreference_pure_iff _ _ _ _).mpr he)
    obtain ⟨c, d, rfl⟩ := cases_point x
    change (point c d) false = true ∧ Profile.update (point c d) i a false = false
    cases i <;> cases a <;> cases c <;> cases d <;>
      simp [privateCost, point, Profile.update] at better ⊢
    exact (not_lt.mpr zero_le_one) better
  apply (maximal_iff _).mpr
  intro x y z h k
  exact (Bool.false_ne_true ((step x y h).2.symm.trans (step y z k).1)).elim

/-- A greatest-element rule would also require the revealed weak
comparison to be transitive. The third point 11 breaks transitivity. -/
theorem private_not_greatest :
    ¬ ∃ R : Normative.Ranking (Profile gates), R.greatest = nashChoice privateCost := by
  intro h
  have ht := (greatest_iff _).mp h (point true false) (point true true) (point false false)
    different_pair.1
  have last : survives (nashChoice privateCost) (point true true) (point false false) := by
    apply survives_of_no_move
    intro i a e
    cases i
    · exact (Ne.symm Bool.false_ne_true) (congrFun e true)
    · exact (Ne.symm Bool.false_ne_true) (congrFun e false)
  have bad := ht last
  rw [← row true false false, survives_update, row] at bad
  exact one_pos.not_ge bad

/-- If only 10 is permitted, blocking noncompliance makes 10 stable.
Checking the original equilibria for compliance instead rules it out. -/
theorem blocking_changes_equilibrium :
    let P : Set (Profile gates) := {point true false}
    point true false ∈ (nashChoice privateCost).choose P ∧
    point true false ∉ (equilibria ((strategicGame privateCost).nashProblem.refine
      (· ∈ P))).choose Set.univ := by
  dsimp only
  rw [refine_choose]
  refine ⟨(singleton_iff_valid _ _).mpr trivial, ?_⟩
  intro h
  have bad := ((mem_nashChoice privateCost _ _).mp h.1).2 false false (Set.mem_univ _)
  rw [row] at bad
  exact one_pos.not_ge bad

/-- A reward of one for each courier at gate zero. -/
def reward (x : Profile gates) : ℝ :=
  (if x false then 0 else 1) + (if x true then 0 else 1)

/-- Even a shared score need not admit a joint preorder whose maximal
elements give the equilibria. The gains 11 → 10 → 00 have no direct shortcut. -/
theorem shared_not_maximal :
    ¬ ∃ R : Normative.Ranking (Profile gates),
      R.maximal = nashChoice (fun x _ => reward x) := by
  intro h
  have ht := (maximal_iff _).mp h (point true true) (point true false) (point false false)
  rw [improving_iff, improving_iff, improving_iff] at ht
  apply ht
  · rw [← column true true false, survives_update, column]
    simp [reward, point]
  · rw [← row true false false, survives_update, row]
    simp [reward, point]
  · apply survives_of_no_move
    intro i a e
    cases i
    · exact (Ne.symm Bool.false_ne_true) (congrFun e true)
    · exact (Ne.symm Bool.false_ne_true) (congrFun e false)

/-- For the rule requiring 00 the common reward works whenever the available
actions are independently restricted and compliance is possible. -/
theorem product_agreement :
    AgreesWhereFeasible (nashChoice (fun x _ => reward x)) {point false false}
      (products gates) := by
  rw [feasible_products_iff]
  constructor
  · rintro _ (rfl : _ = point false false)
    simp [mem_nashChoice, Bool.forall_bool, reward, Profile.update, point]
  · intro x hx
    rintro _ (rfl : _ = point false false)
    obtain ⟨a, b, rfl⟩ := cases_point x
    cases a <;> cases b
    · exact (hx rfl).elim
    · exact ⟨true, by simp [reward, Profile.update, point]⟩
    · exact ⟨false, by simp [reward, Profile.update, point]⟩
    · exact ⟨false, by simp [reward, Profile.update, point]⟩

/-- No payoffs can do the same for arbitrary joint menus, including {00, 11}. -/
theorem no_joint_agreement :
    ¬ ∃ u : Profile gates → Bool → ℝ, AgreesWhereFeasible (nashChoice u) {point false false} Set.univ := by
  rw [feasible_implementation_iff]
  intro h
  obtain ⟨i, e⟩ := h (point true true) (fun he => (Ne.symm Bool.false_ne_true)
    (congrFun (Set.mem_singleton_iff.mp he) false)) _ rfl
  cases i
  · exact (Ne.symm Bool.false_ne_true) (congrFun e true)
  · exact (Ne.symm Bool.false_ne_true) (congrFun e false)

/-- Both diagonals are permitted. Every mismatch can reach either meeting
place in one move. The prohibited singleton 01 still defeats agreement on
all menus. -/
theorem feasible_not_all :
    let P := {x : Profile gates | x false = x true}
    (∃ u : Profile gates → Bool → ℝ, AgreesWhereFeasible (nashChoice u) P Set.univ) ∧
    ¬ ∃ u : Profile gates → Bool → ℝ, ∀ M, (nashChoice u).choose M = M ∩ P := by
  intro P
  constructor
  · rw [feasible_implementation_iff]
    intro x hx y hy
    obtain ⟨a,b,rfl⟩ := cases_point x
    obtain ⟨c,d,rfl⟩ := cases_point y
    change a ≠ b at hx
    change c = d at hy
    subst d
    cases a <;> cases b <;> cases c <;> simp_all [Bool.exists_bool, point, Profile.update, funext_iff]
  · rintro ⟨u, h⟩
    have bad : point false true ∈ P := (all_menus_iff u P).mp h |>.1 ▸ Set.mem_univ _
    exact Bool.false_ne_true bad

/-- Each gate satisfies its own standard. The two singleton payoffs are
incomparable by inclusion, so every move avoids a strict loss but no player
can weakly prefer either gate to both. -/
def gateStandard (x : Profile gates) (i : Bool) : Set Bool := {x i}

theorem incomparable :
    (nashChoice gateStandard).choose Set.univ = ∅ ∧
    (undominated gateStandard).choose Set.univ = Set.univ := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have sub := ((mem_nashChoice gateStandard _ _).mp hx).2 false (!(x false)) (Set.mem_univ _)
    have e : Profile.update x false (!(x false)) false = x false := sub rfl
    simp at e
  · apply Set.eq_univ_of_forall
    intro x
    refine ⟨Set.mem_univ _, ?_⟩
    intro i a _ gain
    have e : x i = Profile.update x i a i := gain.le rfl
    apply gain.not_ge
    change ({Profile.update x i a i} : Set Bool) ⊆ {x i}
    rw [← e]

end NormsAndGameTheory.Couriers
