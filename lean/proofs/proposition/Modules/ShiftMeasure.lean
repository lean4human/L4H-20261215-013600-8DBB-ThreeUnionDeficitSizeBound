import ShiftPreservation

open Finset
open scoped BigOperators

variable {n : ℕ}

noncomputable def moveFamilySet (G : Family n) (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  let B := UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A
  exact if B∈G then A else B

private theorem moveFamilySet_injective (G : Family n) (i j : Fin n) :
    Set.InjOn (moveFamilySet G i j) (↑G : Set (Finset (Fin n))) := by
  classical
  intro A hA B hB eq
  change A∈G at hA
  change B∈G at hB
  let f := UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n))
  change (if f A∈G then A else f A)=(if f B∈G then B else f B) at eq
  by_cases hfa : f A∈G <;> by_cases hfb : f B∈G
  · simpa [hfa,hfb] using eq
  · simp only [hfa,hfb,ite_true,ite_false] at eq
    exact (hfb (eq ▸ hA)).elim
  · simp only [hfa,hfb,ite_true,ite_false] at eq
    exact (hfa (eq.symm ▸ hB)).elim
  · simp only [hfa,hfb,ite_false] at eq
    exact UV.compress_injOn (show A∈ {a ∈ G | f a∉G} by simp [hA,hfa])
      (show B∈ {a ∈ G | f a∉G} by simp [hB,hfb]) eq

private theorem moveFamilySet_image (G : Family n) (i j : Fin n) :
    G.image (moveFamilySet G i j) = shiftFamily G i j := by
  classical
  ext A
  let f := UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n))
  change A∈G.image (moveFamilySet G i j) ↔ A∈UV.compression ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) G
  rw [Finset.mem_image,UV.mem_compression]
  constructor
  · rintro ⟨B,hB,eq⟩
    change (if f B∈G then B else f B)=A at eq
    by_cases hf : f B∈G
    · simp only [hf,ite_true] at eq
      subst A; exact Or.inl ⟨hB,hf⟩
    · simp only [hf,ite_false] at eq
      exact Or.inr ⟨eq ▸ hf,B,hB,eq⟩
  · rintro (⟨hA,hf⟩|⟨hA,B,hB,eq⟩)
    · refine ⟨A,hA,?_⟩
      change (if f A∈G then A else f A)=A
      change f A ∈ G at hf
      rw [ite_eq_left hf]
    · refine ⟨B,hB,?_⟩
      change (if f B∈G then B else f B)=A
      have hf : f B∉G := fun h => hA (eq ▸ h)
      rw [ite_eq_right hf]
      exact eq

def setWeight (A : Finset (Fin n)) : ℕ := ∑ x ∈ A, x.val

def familyWeight (G : Family n) : ℕ := ∑ A ∈ G, setWeight A

private theorem setWeight_shift_lt (G : Family n) (i j : Fin n) (hij : i<j) (A : Finset (Fin n))
    (hA : A∈G) (changed : moveFamilySet G i j A≠A) :
    setWeight (moveFamilySet G i j A) < setWeight A := by
  classical
  let f := UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n))
  have hf : f A∉G := by
    intro h; apply changed; change (if f A∈G then A else f A)=A; simp [h]
  have actual : moveFamilySet G i j A=f A := by
    change (if f A∈G then A else f A)=f A; simp [hf]
  have condition : Disjoint ({i}:Finset (Fin n)) A ∧ ({j}:Finset (Fin n))⊆A := by
    by_contra h
    change ¬(Disjoint ({i}:Finset (Fin n)) A ∧ ({j}:Finset (Fin n))⊆A) at h
    have same : f A=A := by
      change UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A=A
      rw [UV.compress,ite_eq_right h]
    exact hf (same.symm ▸ hA)
  have hi : i∉A := Finset.disjoint_singleton_left.mp condition.1
  have hj : j∈A := Finset.singleton_subset_iff.mp condition.2
  have neq : i≠j := ne_of_lt hij
  have equals : f A=insert i (A.erase j) := by
    change UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A = _
    rw [UV.compress_of_disjoint_of_le condition.1 condition.2]
    ext x
    simp only [Finset.sup_eq_union,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨hx|hx,hnj⟩
      · exact Or.inr ⟨hnj,hx⟩
      · exact Or.inl hx
    · rintro (rfl|⟨hnj,hx⟩)
      · exact ⟨Or.inr rfl,neq⟩
      · exact ⟨Or.inl hx,hnj⟩
  rw [actual,equals,setWeight,Finset.sum_insert (fun h => hi (Finset.mem_erase.mp h).2)]
  have hs := Finset.sum_erase_add (s:=A) (f:=fun x : Fin n => x.val) hj
  change i.val < j.val at hij
  unfold setWeight
  omega

theorem shiftFamily_weight_lt (G : Family n) (i j : Fin n) (hij : i<j)
    (hchange : shiftFamily G i j≠G) : familyWeight (shiftFamily G i j)<familyWeight G := by
  classical
  rw [familyWeight,← moveFamilySet_image,Finset.sum_image (moveFamilySet_injective G i j)]
  unfold familyWeight
  have le (A : Finset (Fin n)) (ha : A∈G) : setWeight (moveFamilySet G i j A) ≤ setWeight A := by
    by_cases h : moveFamilySet G i j A=A
    · rw [h]
    · exact (setWeight_shift_lt G i j hij A ha h).le
  have existsChange : ∃ A∈G, moveFamilySet G i j A≠A := by
    by_contra noChange
    push Not at noChange
    apply hchange
    rw [← moveFamilySet_image]
    ext A
    constructor
    · intro h; obtain ⟨B,hB,eq⟩:=Finset.mem_image.mp h
      rw [noChange B hB] at eq
      simpa [eq] using hB
    · intro h; exact Finset.mem_image.mpr ⟨A,h,noChange A h⟩
  exact Finset.sum_lt_sum le (by obtain ⟨A,ha,hn⟩:=existsChange; exact ⟨A,ha,setWeight_shift_lt G i j hij A ha hn⟩)
