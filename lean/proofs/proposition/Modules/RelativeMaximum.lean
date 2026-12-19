import SingletonSections

open Finset

variable {n : ℕ}

private theorem shift_within (S : Finset (Fin n)) (G : Family n)
    (hG : familyWithin S G) (i j : Fin n) (hi : i∈S) (_hj : j∈S) :
    familyWithin S (shiftFamily G i j) := by
  intro A hA x hx
  by_cases old : A ∈ G
  · exact hG A old hx
  · have prev : shiftedSet j i A ∈ G := UV.sup_sdiff_mem_of_mem_compression_of_notMem hA old
    by_cases eq : x=i
    · exact eq.symm ▸ hi
    · apply hG (shiftedSet j i A) prev
      simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
      exact ⟨Or.inl hx,eq⟩

theorem exists_relative_shifted (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (hG : tripleIntersecting G t) (hWithin : familyWithin S G) :
    ∃ H : Family n, H.card=G.card ∧ familyWithin S H ∧ tripleIntersecting H t ∧ relativeShifted S H := by
  classical
  let Q : ℕ → Prop := fun m => ∃ H : Family n,
    H.card=G.card ∧ familyWithin S H ∧ tripleIntersecting H t ∧ familyWeight H=m
  have ex : ∃ m, Q m := ⟨familyWeight G,G,rfl,hWithin,hG,rfl⟩
  obtain ⟨H,hCard,hWithinH,hTri,hWeight⟩ := Nat.find_spec ex
  refine ⟨H,hCard,hWithinH,hTri,?_⟩
  intro i hiS j hjS hij A hA hi hj
  have stable : shiftFamily H i j = H := by
    by_contra changed
    have lt := shiftFamily_weight_lt H i j hij changed
    have witness : Q (familyWeight (shiftFamily H i j)) :=
      ⟨shiftFamily H i j,(shiftFamily_card H i j).trans hCard,
        shift_within S H hWithinH i j hiS hjS,shiftFamily_triple H i j t hTri,rfl⟩
    have hMin := Nat.find_min' ex witness
    change familyWeight H=Nat.find ex at hWeight
    omega
  have hc : UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A∈shiftFamily H i j :=
    UV.compress_mem_compression hA
  rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hi)
    (Finset.singleton_subset_iff.mpr hj),stable] at hc
  exact hc

/-- All three-wise t-intersecting subfamilies of the powerset of S. -/
noncomputable def admissibleFamilies (S : Finset (Fin n)) (t : ℕ) : Finset (Family n) := by
  classical
  exact S.powerset.powerset.filter fun G => tripleIntersecting G t

theorem admissible_mem (S : Finset (Fin n)) (t : ℕ) (G : Family n) :
    G ∈ admissibleFamilies S t ↔ familyWithin S G ∧ tripleIntersecting G t := by
  classical
  simp only [admissibleFamilies,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hG,hT⟩
    exact ⟨fun A hA => Finset.mem_powerset.mp (hG hA),hT⟩
  · rintro ⟨hG,hT⟩
    exact ⟨fun A hA => Finset.mem_powerset.mpr (hG A hA),hT⟩

noncomputable def intersectionMax (S : Finset (Fin n)) (t : ℕ) : ℕ :=
  (admissibleFamilies S t).sup Finset.card

theorem card_le_intersectionMax (S : Finset (Fin n)) (t : ℕ) (G : Family n)
    (hG : tripleIntersecting G t) (hWithin : familyWithin S G) : G.card ≤ intersectionMax S t :=
  Finset.le_sup (f:=Finset.card) ((admissible_mem S t G).2 ⟨hWithin,hG⟩)

theorem exists_intersectionMax (S : Finset (Fin n)) (t : ℕ) : ∃ G : Family n,
    familyWithin S G ∧ tripleIntersecting G t ∧ G.card=intersectionMax S t := by
  classical
  have nonempty : (admissibleFamilies S t).Nonempty := by
    refine ⟨∅,(admissible_mem S t ∅).2 ⟨by simp [familyWithin],?_⟩⟩
    intro A hA
    exact (Finset.notMem_empty _ (hA 0)).elim
  obtain ⟨G,hG,hMax⟩ := Finset.exists_mem_eq_sup (admissibleFamilies S t) nonempty Finset.card
  obtain ⟨hWithin,hTri⟩ := (admissible_mem S t G).1 hG
  exact ⟨G,hWithin,hTri,hMax.symm⟩

theorem intersectionMax_split (S : Finset (Fin n)) (t : ℕ) (ht : 1≤t)
    (x : Fin n) (hx : x∈S) (hMin : ∀ y∈S, y≠x → x<y) :
    intersectionMax S t ≤ intersectionMax (S.erase x) (t-1) + intersectionMax (S.erase x) (t+2) := by
  obtain ⟨G,hWithin,hG,hCard⟩ := exists_intersectionMax S t
  obtain ⟨H,hSize,hWithinH,hTri,hShift⟩ := exists_relative_shifted S G t hG hWithin
  have hOmit := singleton_omit_triple S H t ht hTri hWithinH hShift hx hMin
  have inc : tripleIntersecting (tailFamily H {x} {x}) (t-1) := by
    have eq : t-1+1=t := by omega
    exact singleton_include_triple H (t-1) (eq.symm ▸ hTri) x
  have omitBound := card_le_intersectionMax (S.erase x) (t+2) _ hOmit (tail_singleton_within S H hWithinH x ∅)
  have incBound := card_le_intersectionMax (S.erase x) (t-1) _ inc (tail_singleton_within S H hWithinH x {x})
  have split := singleton_split_card H x
  omega
