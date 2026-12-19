import IntersectionDecay

open Finset

variable {n : ℕ}

def relativeNontrivial (S : Finset (Fin n)) (G : Family n) : Prop :=
  ∀ x∈S, ∃ A∈G, x∉A

def relativeCodim (S : Finset (Fin n)) (G : Family n) : Prop :=
  ∀ x∈S, S.erase x∈G

private theorem common_subset_of_tuples (A B : Fin 3 → Finset (Fin n)) (h : ∀ i, A i⊆B i) :
    commonIntersection A ⊆ commonIntersection B := by
  intro x hx
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun i => h i ((Finset.mem_filter.mp hx).2 i)⟩

private theorem add_codim (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (hWithin : familyWithin S G) (hG : tripleIntersecting G t) (hN : relativeNontrivial S G) :
    ∃ H : Family n, G.card≤H.card ∧ familyWithin S H ∧ tripleIntersecting H t ∧ relativeCodim S H := by
  classical
  let H := G ∪ S.image S.erase
  have hSource (A : Finset (Fin n)) (hA : A∈H) : ∃ B∈G, B⊆A := by
    rcases Finset.mem_union.mp hA with h | h
    · exact ⟨A,h,Finset.Subset.rfl⟩
    · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
      obtain ⟨B,hB,hxB⟩ := hN x hx
      refine ⟨B,hB,?_⟩
      rw [← eq]
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun he => hxB (he ▸ hy),hWithin B hB hy⟩
  refine ⟨H,Finset.card_le_card Finset.subset_union_left,?_,?_,?_⟩
  · intro A hA y hy
    rcases Finset.mem_union.mp hA with h | h
    · exact hWithin A h hy
    · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
      rw [← eq] at hy
      exact Finset.mem_of_mem_erase hy
  · intro A hA
    choose B hB sub using fun i => hSource (A i) (hA i)
    exact (hG B hB).trans (Finset.card_le_card (common_subset_of_tuples _ _ sub))
  · intro x hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem S.erase hx)

private theorem shift_preserves_within (S : Finset (Fin n)) (G : Family n) (hG : familyWithin S G)
    (i j : Fin n) (hi : i∈S) : familyWithin S (shiftFamily G i j) := by
  intro A hA x hx
  by_cases old : A ∈ G
  · exact hG A old hx
  · have prev : shiftedSet j i A ∈ G := UV.sup_sdiff_mem_of_mem_compression_of_notMem hA old
    by_cases eq : x=i
    · exact eq.symm ▸ hi
    · apply hG (shiftedSet j i A) prev
      simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
      exact ⟨Or.inl hx,eq⟩

private theorem shift_preserves_codim (S : Finset (Fin n)) (G : Family n)
    (hG : relativeCodim S G) (i j : Fin n) (hi : i∈S) (hj : j∈S) :
    relativeCodim S (shiftFamily G i j) := by
  classical
  intro x hx
  let A := S.erase x
  let B := UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) A
  have cardB : B.card=S.card-1 := by
    change (UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A).card=S.card-1
    rw [UV.card_compress (by simp)]
    exact Finset.card_erase_of_mem hx
  have hSub : B⊆S := by
    change UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A ⊆ S
    unfold UV.compress
    split_ifs
    · intro y hy
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with hy|hy
      · exact Finset.mem_of_mem_erase hy
      · exact (Finset.mem_singleton.mp hy).symm ▸ hi
    · exact Finset.erase_subset _ _
  have missing : ∃ y∈S, y∉B := by
    by_contra h
    push Not at h
    have equal := Finset.Subset.antisymm hSub (show S⊆B from h)
    rw [equal] at cardB
    have positive := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨y,hy,hn⟩ := missing
  have sub : B⊆S.erase y := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hz),hSub hz⟩
  have equal : B=S.erase y := Finset.eq_of_subset_of_card_le sub (by rw [cardB,Finset.card_erase_of_mem hy])
  have hb : B∈G := equal ▸ hG y hy
  change A∈UV.compression ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) G
  exact UV.mem_compression.mpr (Or.inl ⟨hG x hx,hb⟩)

theorem exists_relative_shifted_nontrivial (S : Finset (Fin n)) (G : Family n) (t : ℕ)
    (hWithin : familyWithin S G) (hG : tripleIntersecting G t) (hN : relativeNontrivial S G) :
    ∃ H : Family n, G.card≤H.card ∧ familyWithin S H ∧ tripleIntersecting H t ∧ relativeCodim S H ∧ relativeShifted S H := by
  classical
  obtain ⟨K,hK,hWithinK,hTriK,hCodK⟩ := add_codim S G t hWithin hG hN
  let Q : ℕ → Prop := fun m => ∃ H : Family n,
    H.card=K.card ∧ familyWithin S H ∧ tripleIntersecting H t ∧ relativeCodim S H ∧ familyWeight H=m
  have ex : ∃ m, Q m := ⟨familyWeight K,K,rfl,hWithinK,hTriK,hCodK,rfl⟩
  obtain ⟨H,hCard,hWithinH,hTri,hCod,hWeight⟩ := Nat.find_spec ex
  refine ⟨H,by omega,hWithinH,hTri,hCod,?_⟩
  intro i hiS j hjS hij A hA hi hj
  have stable : shiftFamily H i j = H := by
    by_contra changed
    have lt := shiftFamily_weight_lt H i j hij changed
    have witness : Q (familyWeight (shiftFamily H i j)) :=
      ⟨shiftFamily H i j,(shiftFamily_card H i j).trans hCard,
        shift_preserves_within S H hWithinH i j hiS,shiftFamily_triple H i j t hTri,
        shift_preserves_codim S H hCod i j hiS hjS,rfl⟩
    have hMin := Nat.find_min' ex witness
    change familyWeight H=Nat.find ex at hWeight
    omega
  have hc : UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A∈shiftFamily H i j :=
    UV.compress_mem_compression hA
  rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hi)
    (Finset.singleton_subset_iff.mpr hj),stable] at hc
  exact hc
