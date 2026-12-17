module

public import NormsAndGameTheory.Menus

/-!
# Fixed permissions under changes in the available actions

A fixed code selects the permitted profiles on each menu. An equilibrium
test also responds to which competitors are available. Menus with at least
one permissible profile admit a more informative comparison than all menus.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory Normative
open Normative.Guidance (survives AgreesWhereFeasible)

variable {ι : Type*} {sig : GameSignature ι} [DecidableEq ι]
variable (u : Profile sig → ι → ℝ) (P : Set (Profile sig))

/-- Agreement on every menu including infeasible ones forces universal
permission and indifference to all unilateral moves. -/
theorem all_menus_iff :
    (∀ M, (nashChoice u).choose M = M ∩ P) ↔
      P = Set.univ ∧ ∀ x i a, u (Profile.update x i a) i = u x i := by
  constructor
  · intro h
    have all : ∀ x, x ∈ P := by
      intro x
      have hx : x ∈ (nashChoice u).choose {x} :=
        (singleton_iff_valid (strategicGame u).nashProblem x).mpr trivial
      rw [h] at hx
      exact hx.2
    have weak (x : Profile sig) (i : ι) (a : sig.Strategy i) :
        u (Profile.update x i a) i ≤ u x i :=
      ((mem_nashChoice u Set.univ x).mp (by rw [h]; exact ⟨Set.mem_univ _, all x⟩)).2 i a
        (Set.mem_univ _)
    refine ⟨Set.eq_univ_of_forall all, ?_⟩
    intro x i a
    exact le_antisymm (weak x i a) (by
      simpa only [Profile.update_idem, Profile.update_eq_self] using weak (Profile.update x i a) i (x i))
  · rintro ⟨rfl, h⟩ M
    ext x
    simp [mem_nashChoice, h]

/-- Specialization to a fixed stock of mandatory standards. -/
theorem nash_eq_compliance_iff {N : Type*} (F : Set N) (meets : N → Set (Profile sig)) :
    nashChoice u = Guidance.compliance F meets ↔
      (∀ x, ∀ n ∈ F, x ∈ meets n) ∧ ∀ x i a, u (Profile.update x i a) i = u x i := by
  let Q := {x | ∀ n ∈ F, x ∈ meets n}
  have h (M) : (Guidance.compliance F meets).choose M = M ∩ Q :=
    Set.ext fun _ => Guidance.mem_compliance_iff
  change _ ↔ (∀ x, x ∈ Q) ∧ ∀ x i a, u (Profile.update x i a) i = u x i
  rw [← Set.eq_univ_iff_forall (s := Q), ← all_menus_iff]
  simp only [← h]
  exact ⟨fun e _ => by rw [e], fun e => Guidance.ext (funext e)⟩

/-- On arbitrary feasible menus the move to each permitted target must
itself constitute a profitable unilateral deviation. -/
theorem feasible_menus_iff :
    AgreesWhereFeasible (nashChoice u) P Set.univ ↔
      P ⊆ (nashChoice u).choose Set.univ ∧
        ∀ x ∉ P, ∀ y ∈ P, ∃ i, Profile.update x i (y i) = y ∧ u x i < u y i := by
  rw [Guidance.agrees_iff_pairs (nash_pairwise u).1 P]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun x => imp_congr_right fun _ =>
    forall_congr' fun y => imp_congr_right fun _ => ?_
  constructor
  · intro no
    by_cases reach : ∃ i a, Profile.update x i a = y
    · obtain ⟨i, a, rfl⟩ := reach
      rw [survives_update, not_le] at no
      exact ⟨i, by simp, no⟩
    · exact (no (survives_of_no_move u fun i a e => reach ⟨i, a, e⟩)).elim
  · rintro ⟨i, he, gain⟩ h
    have hh := (survives_update u x i (y i)).mp (by rwa [he])
    rw [he] at hh
    exact gain.not_ge hh

/-- When the payoffs are free, only adjacency across the boundary of
permission matters. A binary common payoff then works. -/
theorem feasible_implementation_iff :
    (∃ v : Profile sig → ι → ℝ, AgreesWhereFeasible (nashChoice v) P Set.univ) ↔
      ∀ x ∉ P, ∀ y ∈ P, ∃ i, Profile.update x i (y i) = y := by
  classical
  constructor
  · rintro ⟨v, h⟩ x hx y hy
    obtain ⟨i, hi, _⟩ := ((feasible_menus_iff v P).mp h).2 x hx y hy
    exact ⟨i, hi⟩
  · intro h
    let v := fun (x : Profile sig) (_ : ι) => if x ∈ P then (1 : ℝ) else 0
    refine ⟨v, (feasible_menus_iff v P).mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [mem_nashChoice]
      refine ⟨Set.mem_univ _, fun i a _ => ?_⟩
      simp only [v, ite_eq_left hx]
      split <;> simp
    · intro x hx y hy
      obtain ⟨i, hi⟩ := h x hx y hy
      exact ⟨i, hi, by simp [v, hx, hy]⟩

/-- Independent restrictions on each player's actions. -/
def products (sig : GameSignature ι) : Set (Set (Profile sig)) :=
  {M | ∃ B : ∀ i, Set (sig.Strategy i), M = {x | ∀ i, x i ∈ B i}}

/-- Holding all but one coordinate fixed and offering two choices to the
remaining player is a product restriction. -/
theorem pair_product (x : Profile sig) (i : ι) (a : sig.Strategy i) :
    {x, Profile.update x i a} ∈ products sig := by
  let y := Profile.update x i a
  refine ⟨fun j => {x j, y j}, ?_⟩
  ext z
  change z ∈ ({x, y} : Set (Profile sig)) ↔ ∀ j, z j ∈ ({x j, y j} : Set (sig.Strategy j))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) j <;> simp
  · intro h
    have eq (j) (hj : j ≠ i) : z j = x j := by simpa [y, hj] using h j
    rcases h i with h | h
    · left; funext j; by_cases hj : j = i
      · exact hj.symm ▸ h
      · exact eq j hj
    · right; funext j; by_cases hj : j = i
      · exact hj.symm ▸ h
      · exact (eq j hj).trans (Profile.update_of_ne _ _ hj).symm

/-- Product menus already identify the response to every joint restriction. -/
theorem eq_iff_products {V W : Type*} [Preorder V] [Preorder W]
    (f : Profile sig → ι → V) (g : Profile sig → ι → W) :
    nashChoice f = nashChoice g ↔
      ∀ M ∈ products sig, (nashChoice f).choose M = (nashChoice g).choose M := by
  refine ⟨fun e M _ => by rw [e], fun h => (nashChoice_eq_iff f g).mpr ?_⟩
  intro x i a
  rw [← survives_update, ← survives_update, survives, survives, h _ (pair_product x i a)]

/-- The smallest product containing two profiles allows each player to use
either of the two specified actions. -/
def box (x y : Profile sig) : Set (Profile sig) :=
  {z | ∀ i, z i = x i ∨ z i = y i}

/-- For product menus it suffices to gain by copying one coordinate of each
permitted profile. The profile after this move may still be prohibited. -/
theorem feasible_products_iff :
    AgreesWhereFeasible (nashChoice u) P (products sig) ↔
      P ⊆ (nashChoice u).choose Set.univ ∧
        ∀ x ∉ P, ∀ y ∈ P, ∃ i, u x i < u (Profile.update x i (y i)) i := by
  have top : Set.univ ∈ products sig :=
    ⟨fun _ => Set.univ, by ext; simp⟩
  have mem : ∀ x y : Profile sig, box x y ∈ products sig :=
    fun x y => ⟨fun i => {x i, y i}, by ext; simp [box]⟩
  have least : ∀ M ∈ products sig, ∀ x ∈ M, ∀ y ∈ M, box x y ⊆ M := by
    rintro _ ⟨B, rfl⟩ x hx y hy z hz i
    rcases hz i with h | h
    · rw [h]; exact hx i
    · rw [h]; exact hy i
  rw [Guidance.agrees_iff_smallest (nash_pairwise u).1 P _ top box mem (by simp [box]) least]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun x => imp_congr_right fun _ =>
    forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [mem_nashChoice]
  constructor
  · intro no
    by_contra h
    apply no
    refine ⟨fun _ => .inl rfl, ?_⟩
    intro i a ha
    have ha' : a = x i ∨ a = y i := by simpa only [Profile.update_same] using ha i
    rcases ha' with rfl | rfl
    · simp
    · exact le_of_not_gt fun hgain => h ⟨i, hgain⟩
  · rintro ⟨i, hi⟩ h
    apply hi.not_ge (h.2 i (y i) ?_)
    intro j
    by_cases hj : j = i
    · subst j; simp
    · exact .inl (Profile.update_of_ne _ _ hj)

end NormsAndGameTheory
