import Mathlib.Order.BooleanAlgebra.Defs

import Analysis.MeasureTheory.Section_1_3_5

/-!
# Introduction to Measure Theory, Section 1.4.1: Boolean algebras

A companion to (the introduction to) Section 1.4.1 of the book "An introduction to Measure Theory".

-/

/-- Definition 1.4.1 -/
class ConcreteBooleanAlgebra (X:Type*) where
  measurable : Set X → Prop
  empty_mem : measurable (∅ : Set X)
  compl_mem : ∀ E, measurable E → measurable Eᶜ
  union_mem : ∀ E F, measurable E → measurable F → measurable (E ∪ F)

instance ConcreteBooleanAlgebra.instLE (X:Type*) : LE (ConcreteBooleanAlgebra X) :=
  ⟨fun B1 B2 => ∀ E, B1.measurable E → B2.measurable E⟩

instance ConcreteBooleanAlgebra.instPartialOrder (X:Type*) : PartialOrder (ConcreteBooleanAlgebra X) :=
  {
    le_refl := fun B E hE => hE
    le_trans := fun A B C hAB hBC E hE => hBC E (hAB E hE)
    le_antisymm := by
      intro A B hAB hBA
      have : A.measurable = B.measurable := by
        ext E
        exact ⟨hAB E, hBA E⟩
      cases A
      cases B
      congr
  }

def ConcreteBooleanAlgebra.measurableSets {X:Type*} (B: ConcreteBooleanAlgebra X) : Set (Set X) :=
  { E | B.measurable E }

/-- Example 1.4.3 (the largest algebra) -/
instance ConcreteBooleanAlgebra.instOrderTop {X:Type*} : OrderTop (ConcreteBooleanAlgebra X) :=
  {
    top := {
      measurable := fun _ => True
      empty_mem := trivial
      compl_mem := fun _ _ => trivial
      union_mem := fun _ _ _ _ => trivial
    }
    le_top := fun _ _ _ => trivial
  }

/-- Example 1.4.3 (the smallest algebra) -/
instance ConcreteBooleanAlgebra.instOrderBot {X:Type*} : OrderBot (ConcreteBooleanAlgebra X) :=
  {
    bot := {
      measurable := fun E => E = ∅ ∨ E = Set.univ
      empty_mem := by grind
      compl_mem := fun E hE => by grind
      union_mem := fun E F hE hF => by grind
    }
    bot_le := fun B E hE => by
      rcases hE with h | h
      · simpa [h] using B.empty_mem
      · simpa [h, Set.compl_empty] using B.compl_mem ∅ B.empty_mem
  }

/-- Exercise 1.4.1 (Elementary algebra) -/
@[instance_reducible]
def EuclideanSpace'.elementary_boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsElementary E ∨ IsElementary Eᶜ
    empty_mem := Or.inl (IsElementary.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := by sorry
  }

/-- Example 1.4.4 (Jordan algebra) -/
@[instance_reducible]
def JordanMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => JordanMeasurable E ∨ JordanMeasurable Eᶜ
    empty_mem := Or.inl (JordanMeasurable.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := by sorry
  }

theorem JordanMeasurable.gt_elementary_boolean_algebra (d:ℕ) :
  JordanMeasurable.boolean_algebra d ≥ EuclideanSpace'.elementary_boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Or.inl h.jordanMeasurable
  · exact Or.inr h.jordanMeasurable

/-- Example 1.4.5 (Lebesgue algebra) -/
@[instance_reducible]
def LebesgueMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => LebesgueMeasurable E
    empty_mem := LebesgueMeasurable.empty
    compl_mem := fun _ hE => hE.complement
    union_mem := fun _ _ hE hF => hE.union hF
  }

theorem LebesgueMeasurable.gt_jordan_boolean_algebra (d:ℕ) :
  LebesgueMeasurable.boolean_algebra d ≥ JordanMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Jordan_measurable.lebesgue h
  · show LebesgueMeasurable E; simpa using (Jordan_measurable.lebesgue h).complement

/-- Example 1.4.6 (Null algebra) -/
@[instance_reducible]
def IsNull.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsNull E ∨ IsNull Eᶜ
    empty_mem := Or.inl Lebesgue_measure.empty
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · refine Or.inl ?_
        have hle : Lebesgue_outer_measure (E ∪ F) ≤
            Lebesgue_outer_measure E + Lebesgue_outer_measure F := by
          have h_union : (⋃ i : Fin 2, if i = 0 then E else F) = E ∪ F := by
            ext x
            simp [Fin.exists_fin_two]
          simpa [h_union, Fin.sum_univ_two] using
            Lebesgue_outer_measure.finite_union_le (fun i : Fin 2 => if i = 0 then E else F)
        simp [hE, hF] at hle
        exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
      · refine Or.inr (IsNull.subset hF ?_)
        intro x hx
        exact fun h => hx (Or.inr h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
  }

theorem IsNull.lt_lebesgue_boolean_algebra (d:ℕ) :
  IsNull.boolean_algebra d ≤ LebesgueMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact IsNull.measurable h
  · show LebesgueMeasurable E; simpa using (IsNull.measurable h).complement

/-- Exercise 1.4.2 (Restriction) -/
@[instance_reducible]
def ConcreteBooleanAlgebra.restrict {X:Type*} (B: ConcreteBooleanAlgebra X) (A:Set X) : ConcreteBooleanAlgebra A :=
  {
    measurable := fun E => ∃ E' : Set X, B.measurable E' ∧ E = Subtype.val ⁻¹' E'
    empty_mem := ⟨∅, B.empty_mem, by simp⟩
    compl_mem := fun E ⟨E', hE', hE⟩ =>
      ⟨E'ᶜ, B.compl_mem E' hE', by simp [hE]⟩
    union_mem := fun E F ⟨E', hE', hE⟩ ⟨F', hF', hF⟩ =>
      ⟨E' ∪ F', B.union_mem E' F' hE' hF', by simp [hE, hF]⟩
  }

theorem ConcreteBooleanAlgebra.restrict_iff {X:Type*} {B: ConcreteBooleanAlgebra X} {A:Set X} (h: B.measurable A) (E: Set A) :
  (B.restrict A).measurable E ↔ B.measurable (Subtype.val '' E) :=
  by sorry

/-- Remark 1.4.2: {name}`ConcreteBooleanAlgebra`s are {name}`BooleanAlgebra`s -/
@[instance_reducible]
def ConcreteBooleanAlgebra.toBooleanAlgebra {X:Type*} (B: ConcreteBooleanAlgebra X) : BooleanAlgebra (B.measurableSets) :=
{
   sup := sorry
   le_sup_left := sorry
   le_sup_right := sorry
   sup_le := sorry
   inf := sorry
   inf_le_left := sorry
   inf_le_right := sorry
   le_inf := sorry
   le_sup_inf := sorry
   compl := sorry
   top := sorry
   bot := sorry
   inf_compl_le_bot := sorry
   top_le_sup_compl := sorry
   le_top := sorry
   bot_le := sorry
}

def IsPartition {I X:Type*} (parts: I → Set X) : Prop := (Set.PairwiseDisjoint Set.univ parts) ∧ (⋃ i, parts i = Set.univ)

/-- Example 1.4.7 (Atomic algebra) -/
@[instance_reducible]
def IsPartition.to_ConcreteBooleanAlgebra {I X: Type*} {atoms: I → Set X} (h_part: IsPartition atoms) : ConcreteBooleanAlgebra X :=
  {
    measurable := fun E => ∃ J: Set I, E = ⋃ i ∈ J, atoms i
    empty_mem := ⟨∅, by simp⟩
    compl_mem := by
      intro E hE
      obtain ⟨J, rfl⟩ := hE
      refine ⟨Jᶜ, ?_⟩
      ext x
      constructor
      · intro hx
        have hx_univ : x ∈ ⋃ i, atoms i := by
          rw [h_part.2]
          exact Set.mem_univ x
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨?_, hxi⟩⟩
        intro hiJ
        exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiJ, hxi⟩⟩)
      · intro hx hxE
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hiJ, hxi⟩ := Set.mem_iUnion.mp hi
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxE
        obtain ⟨hjJ, hxj⟩ := Set.mem_iUnion.mp hj
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (h_part.1 (Set.mem_univ i) (Set.mem_univ j) hne) hxi hxj
        exact hiJ (hij ▸ hjJ)
    union_mem := by
      intro E F hE hF
      obtain ⟨J, rfl⟩ := hE
      obtain ⟨K, rfl⟩ := hF
      refine ⟨J ∪ K, ?_⟩
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hiJ, hxi⟩ | ⟨i, hiK, hxi⟩)
        · exact ⟨i, Or.inl hiJ, hxi⟩
        · exact ⟨i, Or.inr hiK, hxi⟩
      · rintro ⟨i, hi | hi, hxi⟩
        · exact Or.inl ⟨i, hi, hxi⟩
        · exact Or.inr ⟨i, hi, hxi⟩
  }

theorem IsPartition.discrete (X:Type*) : IsPartition (fun x:X ↦ {x}) := by
  refine ⟨?_, ?_⟩
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · ext x
    simp [Set.mem_iUnion]

theorem ConcreteBooleanAlgebra.top_atomic (X:Type*) : (IsPartition.discrete X).to_ConcreteBooleanAlgebra = ⊤ := by sorry

theorem IsPartition.trivial (X:Type*) : IsPartition (fun (x:Unit) ↦ (Set.univ: Set X)) := by
  refine ⟨?_, ?_⟩
  · intro a _ b _ hne
    exact (hne (Subsingleton.elim a b)).elim
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      exact Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩

theorem ConcreteBooleanAlgebra.bot_atomic (X:Type*) : (IsPartition.trivial X).to_ConcreteBooleanAlgebra = ⊥ := by sorry

def IsPartition.finer_than {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (_: IsPartition parts_I) (_: IsPartition parts_J) : Prop :=
  ∀ i:I, ∃ j:J, parts_I i ⊆ parts_J j

theorem IsPartition.mono {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J)
  (h_finer: hI.finer_than hJ) :
  hI.to_ConcreteBooleanAlgebra ≥ hJ.to_ConcreteBooleanAlgebra :=
  by sorry

theorem IsPartition.remove_empty {I X:Type*} {parts: I → Set X} (h_part: IsPartition parts) : IsPartition (fun (i:{i:I // parts i ≠ ∅}) ↦ parts i.val) :=
  by sorry

theorem IsPartition.remove_empty_to_ConcreteBooleanAlgebra {I X:Type*} {parts: I → Set X} (h_part: IsPartition parts) :
  h_part.to_ConcreteBooleanAlgebra =
  h_part.remove_empty.to_ConcreteBooleanAlgebra :=
  by sorry

/-- A variant of {name}`DyadicCube` with {name}`BoundedInterval.Ico` intervals -/
noncomputable def DyadicCube' {d:ℕ} (n:ℤ) (a: Fin d → ℤ) : Box d := { side := fun i ↦ BoundedInterval.Ico (a i/2^n) ((a i + 1)/2^n) }

/-- Example 1.4.8 -/
theorem DyadicCube'.partition (d n:ℕ) : IsPartition (fun (a: Fin d → ℤ) ↦ (DyadicCube' n a).toSet) :=
  by sorry

@[instance_reducible]
noncomputable def DyadicCube'.boolean_algebra (d n:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  (DyadicCube'.partition d n).to_ConcreteBooleanAlgebra

theorem DyadicCube'.boolean_algebra_mono (d:ℕ) {m n:ℕ} (h: m ≤ n) :
  DyadicCube'.boolean_algebra d m ≤ DyadicCube'.boolean_algebra d n := by sorry

def IsPartition.relabels {I J X:Type*} {parts_I: I → Set X} (_: IsPartition parts_I) {parts_J : J → Set X} (_: IsPartition parts_J) : Prop := ∃ e : I ≃ J, ∀ i:I, parts_I i = parts_J (e i)

/-- Exercise 1.4.3 (Non-empty atoms of an atomic algebra determined up to relabeling) -/
theorem IsPartition.boolean_algebra_eq_iff {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J) : hI.to_ConcreteBooleanAlgebra = hJ.to_ConcreteBooleanAlgebra ↔ hI.remove_empty.relabels hJ.remove_empty := by sorry

def IsPartition.no_empty {I X:Type*} {parts: I → Set X} (_: IsPartition parts) : Prop := ∀ i:I, parts i ≠ ∅

theorem IsPartition.boolean_algebra_eq_iff' {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J) (hIn: hI.no_empty) (hJn: hJ.no_empty) : hI.to_ConcreteBooleanAlgebra = hJ.to_ConcreteBooleanAlgebra ↔ hI.relabels hJ := by sorry

def ConcreteBooleanAlgebra.isAtomic {X:Type*} (B: ConcreteBooleanAlgebra X) : Prop :=
  ∃ (I:Type*) (parts: I → Set X) (hI:IsPartition parts), B = hI.to_ConcreteBooleanAlgebra

/-- Exercise 1.4.4 (Finite boolean algebras are atomic) -/
theorem ConcreteBooleanAlgebra.atomic_of_finite {X:Type*} (B: ConcreteBooleanAlgebra X) (h_fin: (B.measurableSets).Finite) : B.isAtomic :=
  by sorry

theorem ConcreteBooleanAlgebra.card_of_finite {X:Type*} (B: ConcreteBooleanAlgebra X) (h_fin: (B.measurableSets).Finite) : ∃ n:ℕ, (B.measurableSets).ncard = 2^n := by sorry

/-- Exercise 1.4.5 (elementary algebra not atomic) -/
theorem EuclideanSpace'.elementary_boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (EuclideanSpace'.elementary_boolean_algebra d).isAtomic :=
  by sorry

/-- Exercise 1.4.5 (Jordan algebra not atomic) -/
theorem JordanMeasurable.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (JordanMeasurable.boolean_algebra d).isAtomic :=
  by sorry

/-- Exercise 1.4.5 (Lebesgue algebra not atomic) -/
theorem LebesgueMeasurable.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (LebesgueMeasurable.boolean_algebra d).isAtomic :=
  by sorry

/-- Exercise 1.4.5 (Null algebra not atomic) -/
theorem IsNull.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (IsNull.boolean_algebra d).isAtomic :=
  by sorry

/-- Exercise 1.4.6 (Intersection of algebras) -/
instance ConcreteBooleanAlgebra.instInfSet {X:Type*} : InfSet (ConcreteBooleanAlgebra X) :=
  {
      sInf S :=
        {
          measurable := fun E => ∀ B ∈ S, B.measurable E
          empty_mem := fun B _ => B.empty_mem
          compl_mem := fun E hE B hB => B.compl_mem E (hE B hB)
          union_mem := fun E F hE hF B hB => B.union_mem E F (hE B hB) (hF B hB)
        }
  }

@[instance_reducible]
def ConcreteBooleanAlgebra.generated_by {X:Type*} (F: Set (Set X)) : ConcreteBooleanAlgebra X :=
  sInf { B | ∀ E ∈ F, B.measurable E }

/-- Definition 1.4.10 (Generation of algebras) -/
instance ConcreteBooleanAlgebra.instSupSet {X:Type*} : SupSet (ConcreteBooleanAlgebra X) :=
  {
      sSup S := ConcreteBooleanAlgebra.generated_by (⋃ B ∈ S, B.measurableSets)
  }

instance ConcreteBooleanAlgebra.instCompleteLattice {X:Type*} : CompleteLattice (ConcreteBooleanAlgebra X) :=
  {
    sup := sorry
    le_sup_left := sorry
    le_sup_right := sorry
    sup_le := sorry
    inf := sorry
    inf_le_left := sorry
    inf_le_right := sorry
    le_inf := sorry
    le_top := sorry
    bot_le := sorry
    isLUB_sSup := sorry
    isGLB_sInf := sorry
  }

/-- Example 1.4.11 -/
theorem ConcreteBooleanAlgebra.eq_generated_by_iff {X:Type*} (F: Set (Set X)) : (∃ (B : ConcreteBooleanAlgebra X), B.measurableSets = F) ↔ (ConcreteBooleanAlgebra.generated_by F).measurableSets = F := by sorry

/-- Exercise 1.4.7 (Generation by boxes) -/
theorem EuclideanSpace'.elementary_boolean_algebra_generated_by_boxes (d:ℕ) : EuclideanSpace'.elementary_boolean_algebra d =
  ConcreteBooleanAlgebra.generated_by (Box.toSet '' Set.univ) := by sorry

/-- Exercise 1.4.9 (Recursive definition of generated Boolean algebra). -/
theorem ConcreteBooleanAlgebra.generated_by_eq {X:Type*} (F: Set (Set X)) :
  (ConcreteBooleanAlgebra.generated_by F).measurableSets =
  ⋃ n, Nat.rec (motive := fun _ ↦ Set (Set X)) F (fun n G ↦ { E: Set X | (∃ S: Finset G, E = ⋃ (H:S), H) ∨ (∃ S: Finset G, E = (⋃ (H:S), H)ᶜ) }) n := by sorry

  
