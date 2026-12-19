import ShiftMeasure

open Finset

variable {n : ℕ}

def allCodimOne (G : Family n) : Prop := ∀ x : Fin n, Finset.univ.erase x∈G

def shiftedFamily (G : Family n) : Prop :=
  ∀ i j : Fin n, i<j → ∀ A∈G, i∉A → j∈A → shiftedSet i j A∈G

def upwardFamily (G : Family n) : Prop := ∀ A∈G, ∀ B : Finset (Fin n), A⊆B → B∈G

theorem codimOne_nontrivial (G : Family n) (hG : allCodimOne G) : nontrivialFamily G := by
  intro x
  exact ⟨Finset.univ.erase x,hG x,Finset.notMem_erase _ _⟩

theorem shiftFamily_codimOne (G : Family n) (i j : Fin n) (hG : allCodimOne G) :
    allCodimOne (shiftFamily G i j) := by
  classical
  intro x
  let A : Finset (Fin n) := Finset.univ.erase x
  let B := UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A
  have cardA : A.card=n-1 := by simp [A]
  have cardB : B.card=n-1 := by
    change (UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A).card=n-1
    rw [UV.card_compress (by simp),cardA]
  have missing : ∃ y : Fin n, y∉B := by
    by_contra noMissing
    push Not at noMissing
    have h := Finset.eq_univ_of_forall noMissing
    rw [h,Finset.card_univ,Fintype.card_fin] at cardB
    have := x.isLt
    omega
  obtain ⟨y,hy⟩ := missing
  have sub : B⊆Finset.univ.erase y := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun eq => hy (eq ▸ hz),Finset.mem_univ _⟩
  have equal : B=Finset.univ.erase y := Finset.eq_of_subset_of_card_le sub (by simp [cardB])
  have hB : B∈G := equal ▸ hG y
  change A∈UV.compression ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) G
  exact UV.mem_compression.mpr (Or.inl ⟨hG x,hB⟩)

private theorem shifted_if_stable (G : Family n) (stable : ∀ i j : Fin n, i<j → shiftFamily G i j=G) :
    shiftedFamily G := by
  intro i j hij A ha hi hj
  have d : Disjoint ({i}:Finset (Fin n)) A := Finset.disjoint_singleton_left.mpr hi
  have s : ({j}:Finset (Fin n))⊆A := Finset.singleton_subset_iff.mpr hj
  have h : UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) A∈shiftFamily G i j :=
    UV.compress_mem_compression ha
  rw [UV.compress_of_disjoint_of_le d s,stable i j hij] at h
  exact h

theorem exists_shiftedFamily (G : Family n) (t : ℕ) (hG : tripleIntersecting G t)
    (hc : allCodimOne G) : ∃ H : Family n, H.card=G.card ∧ allCodimOne H ∧
      tripleIntersecting H t ∧ shiftedFamily H := by
  classical
  let Q : ℕ → Prop := fun m => ∃ H : Family n,
    H.card=G.card ∧ allCodimOne H ∧ tripleIntersecting H t ∧ familyWeight H=m
  have ex : ∃ m, Q m := ⟨familyWeight G,G,rfl,hc,hG,rfl⟩
  obtain ⟨H,hCard,hCod,hTri,hWeight⟩ := Nat.find_spec ex
  refine ⟨H,hCard,hCod,hTri,shifted_if_stable H ?_⟩
  intro i j hij
  by_contra changed
  have lt := shiftFamily_weight_lt H i j hij changed
  have witness : Q (familyWeight (shiftFamily H i j)) :=
    ⟨shiftFamily H i j,(shiftFamily_card H i j).trans hCard,
      shiftFamily_codimOne H i j hCod,shiftFamily_triple H i j t hTri,rfl⟩
  have hMin := Nat.find_min' ex witness
  change familyWeight H=Nat.find ex at hWeight
  omega

theorem closureUp_shifted (G : Family n) (hG : shiftedFamily G) : shiftedFamily (closureUp G) := by
  classical
  intro i j hij B hB hi hj
  obtain ⟨A,hA,sub⟩ := (closureUp_mem G B).1 hB
  by_cases hmem : j∈A
  · have hia : i∉A := fun hx => hi (sub hx)
    apply (closureUp_mem G _).2
    refine ⟨shiftedSet i j A,hG i j hij A hA hia hmem,?_⟩
    intro x hx
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton] at hx ⊢
    exact ⟨hx.1.imp (fun h => sub h) id,hx.2⟩
  · apply (closureUp_mem G _).2
    refine ⟨A,hA,?_⟩
    intro x hx
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    exact ⟨Or.inl (sub hx),fun eq => hmem (eq ▸ hx)⟩

theorem exists_shifted_upward_family (G : Family n) (t : ℕ) (hG : tripleIntersecting G t)
    (hN : nontrivialFamily G) : ∃ H : Family n, G.card≤H.card ∧ nontrivialFamily H ∧
      tripleIntersecting H t ∧ shiftedFamily H ∧ upwardFamily H := by
  obtain ⟨K,hCard,hCod,hTri,hShift⟩ := exists_shiftedFamily (closureUp G) t
    (closureUp_triple G t hG) (closureUp_codim_one G hN)
  refine ⟨closureUp K,?_,closureUp_nontrivial K (codimOne_nontrivial K hCod),
    closureUp_triple K t hTri,closureUp_shifted K hShift,?_⟩
  · have a := Finset.card_le_card (subset_closureUp G)
    have b := Finset.card_le_card (subset_closureUp K)
    omega
  · intro A hA B sub
    exact closureUp_upward K hA sub
