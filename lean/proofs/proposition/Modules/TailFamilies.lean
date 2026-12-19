import PrefixShift

open Finset
open scoped BigOperators

variable {n : ℕ}

noncomputable def tailFamily (G : Family n) (P K : Finset (Fin n)) : Family n := by
  classical
  exact (G.filter fun A => A∩P=K).image fun A => A\P

private theorem parts_union (A P : Finset (Fin n)) : (A\P)∪(A∩P)=A := by
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem tailFamily_card (G : Family n) (P K : Finset (Fin n)) :
    (tailFamily G P K).card=(G.filter fun A=>A∩P=K).card := by
  classical
  unfold tailFamily
  apply Finset.card_image_of_injOn
  intro A hA B hB eq
  change A\P=B\P at eq
  have a := (Finset.mem_filter.mp hA).2
  have b := (Finset.mem_filter.mp hB).2
  calc
    A=(A\P)∪(A∩P) := (parts_union A P).symm
    _=(B\P)∪(B∩P) := by rw [eq,a,b]
    _=B := parts_union B P

theorem tailFamily_sum (G : Family n) (P : Finset (Fin n)) :
    G.card=∑ K ∈ P.powerset, (tailFamily G P K).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun A : Finset (Fin n)=>A∩P) (t:=P.powerset)
    (fun A _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  apply Finset.sum_congr rfl
  intro K _
  exact (tailFamily_card G P K).symm

theorem tailFamily_mem (G : Family n) (P K T : Finset (Fin n)) :
    T ∈ tailFamily G P K ↔ ∃ A ∈ G, A∩P=K ∧ A\P=T := by
  classical
  simp only [tailFamily,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨A,⟨hA,ha⟩,ht⟩
    exact ⟨A,hA,ha,ht⟩
  · rintro ⟨A,hA,ha,ht⟩
    exact ⟨A,⟨hA,ha⟩,ht⟩

theorem tailFamily_subset_compl (G : Family n) (P K : Finset (Fin n)) {T : Finset (Fin n)}
    (hT : T ∈ tailFamily G P K) : T ⊆ Pᶜ := by
  obtain ⟨A,_,_,eq⟩ := (tailFamily_mem G P K T).1 hT
  intro x hx
  rw [← eq] at hx
  exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2

theorem tailFamily_cross_bound (G : Family n) (t : ℕ) (hShift : shiftedFamily G)
    (hG : tripleIntersecting G t) (P : Finset (Fin n)) (hP : t ≤ P.card) (hOrd : orderedPrefix P)
    (K T : Fin 3 → Finset (Fin n)) (hT : ∀ i, T i ∈ tailFamily G P (K i))
    (hSmall : (commonIntersection K).card<t) :
    t+2*P.card ≤ (K 0).card+(K 1).card+(K 2).card+(commonIntersection T).card := by
  classical
  have exist (i : Fin 3) : ∃ A ∈ G, A∩P=K i ∧ A\P=T i :=
    (tailFamily_mem G P (K i) (T i)).mp (hT i)
  choose A hA hParts using exist
  have prefEq : commonPrefix P A=commonIntersection K := by
    ext x
    simp only [commonPrefix,commonIntersection,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨ha,hp⟩ i
      rw [← (hParts i).1]
      exact Finset.mem_inter.mpr ⟨ha i,hp⟩
    · intro hk
      have hp : x ∈ P := by
        have h := hk 0
        rw [← (hParts 0).1] at h
        exact (Finset.mem_inter.mp h).2
      refine ⟨fun i=>?_,hp⟩
      have h := hk i
      rw [← (hParts i).1] at h
      exact (Finset.mem_inter.mp h).1
  have tailEq : commonTail P A=commonIntersection T := by
    ext x
    simp only [commonTail,commonIntersection,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨ha,hp⟩ i
      rw [← (hParts i).2]
      exact Finset.mem_sdiff.mpr ⟨ha i,hp⟩
    · intro ht
      have hp : x ∉ P := by
        have h := ht 0
        rw [← (hParts 0).2] at h
        exact (Finset.mem_sdiff.mp h).2
      refine ⟨fun i=>?_,hp⟩
      have h := ht i
      rw [← (hParts i).2] at h
      exact (Finset.mem_sdiff.mp h).1
  have hc : (commonPrefix P A).card<t := by rwa [prefEq]
  have bound := shifted_prefix_bound G t hShift hG P hP hOrd A hA hc
  unfold prefixWeight at bound
  rwa [tailEq,(hParts 0).1,(hParts 1).1,(hParts 2).1] at bound
