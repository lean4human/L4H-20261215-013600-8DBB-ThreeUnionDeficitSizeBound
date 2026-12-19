import RelabelGround
import Mathlib.Data.Finset.Powerset

open Finset
open scoped BigOperators

variable {n : ℕ}

def initialSegment (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => x.val<k

theorem prefix_mem (k : ℕ) (x : Fin n) : x∈initialSegment n k ↔ x.val<k := by simp [initialSegment]

theorem prefix_card (k : ℕ) (hk : k≤n) : (initialSegment n k).card=k := by
  have eq : initialSegment n k = Finset.univ.map (Fin.castLEEmb hk) := by
    ext x
    rw [prefix_mem,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨x.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · rintro ⟨j,_,eq⟩
      subst x
      exact j.isLt
  rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem prefix_ordered (k : ℕ) : orderedPrefix (initialSegment n k) := by
  intro y hy x hx
  have h := (prefix_mem k y).1 hy
  have h' : k≤x.val := Nat.le_of_not_gt fun h => hx ((prefix_mem k x).2 h)
  exact Fin.mk_lt_mk.mpr (h.trans_le h')

theorem prefix_subset (a b : ℕ) (hab : a≤b) : initialSegment n a⊆initialSegment n b := by
  intro x hx
  exact (prefix_mem b x).2 (((prefix_mem a x).1 hx).trans_le hab)

theorem prefix_compl_card (k : ℕ) (hk : k≤n) : ((initialSegment n k)ᶜ : Finset (Fin n)).card=n-k := by
  simp [Finset.card_compl,prefix_card k hk]

theorem tail_upward_relative (G : Family n) (hG : upwardFamily G) (P K : Finset (Fin n))
    (hK : K⊆P) : relativeUpward Pᶜ (tailFamily G P K) := by
  intro A hA B hab hb
  obtain ⟨F,hF,hPref,hTail⟩ := (tailFamily_mem G P K A).1 hA
  have hf : F⊆K∪B := by
    intro x hx
    by_cases hp : x∈P
    · exact Finset.mem_union_left _ (hPref ▸ Finset.mem_inter.mpr ⟨hx,hp⟩)
    · exact Finset.mem_union_right _ (hab (hTail ▸ Finset.mem_sdiff.mpr ⟨hx,hp⟩))
  apply (tailFamily_mem G P K B).2
  refine ⟨K∪B,hG F hF _ hf,?_,?_⟩
  · ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,hP⟩
      · exact h
      · exact ((Finset.mem_compl.mp (hb h)) hP).elim
    · intro hx
      exact ⟨Or.inl hx,hK hx⟩
  · ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨h|h,hn⟩
      · exact (hn (hK h)).elim
      · exact h
    · intro h; exact ⟨Or.inr h,Finset.mem_compl.mp (hb h)⟩

theorem tail_shifted_relative (G : Family n) (hG : shiftedFamily G) (P K : Finset (Fin n)) :
    relativeShifted Pᶜ (tailFamily G P K) := by
  intro i hi j hj hij A hA hni hjA
  obtain ⟨F,hF,hPref,hTail⟩ := (tailFamily_mem G P K A).1 hA
  have hniP := Finset.mem_compl.mp hi
  have hnjP := Finset.mem_compl.mp hj
  have hniF : i∉F := fun h => hni (hTail ▸ Finset.mem_sdiff.mpr ⟨h,hniP⟩)
  have hjF : j∈F := (Finset.mem_sdiff.mp (hTail.symm ▸ hjA)).1
  have moved := hG i j hij F hF hniF hjF
  apply (tailFamily_mem G P K _).2
  refine ⟨shiftedSet i j F,moved,?_,?_⟩
  · rw [← hPref]
    ext x
    simp only [shiftedSet,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hf|e,hn⟩,hp⟩
      · exact ⟨hf,hp⟩
      · exact (hniP (e ▸ hp)).elim
    · rintro ⟨hf,hp⟩
      exact ⟨⟨Or.inl hf,fun e=>hnjP (e ▸ hp)⟩,hp⟩
  · rw [← hTail]
    ext x
    simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hf|e,hnj⟩,hnP⟩
      · exact ⟨Or.inl ⟨hf,hnP⟩,hnj⟩
      · exact ⟨Or.inr e,hnj⟩
    · rintro ⟨⟨hf,hnP⟩|e,hnj⟩
      · exact ⟨⟨Or.inl hf,hnj⟩,hnP⟩
      · exact ⟨⟨Or.inr e,hnj⟩,fun hp=>hniP (e ▸ hp)⟩

theorem tail_up_prefix_mono (G : Family n) (hG : upwardFamily G) (P K L : Finset (Fin n))
    (hL : L⊆P) (hKL : K⊆L) : tailFamily G P K⊆tailFamily G P L := by
  intro A ha
  obtain ⟨F,hF,hPref,hTail⟩ := (tailFamily_mem G P K A).1 ha
  have hsub : F⊆F∪L := Finset.subset_union_left
  apply (tailFamily_mem G P L A).2
  refine ⟨F∪L,hG F hF _ hsub,?_,?_⟩
  · ext x
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro ⟨h|h,hp⟩
      · exact hKL (hPref ▸ Finset.mem_inter.mpr ⟨h,hp⟩)
      · exact h
    · intro h; exact ⟨Or.inr h,hL h⟩
  · rw [← hTail]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨h|h,hn⟩
      · exact ⟨h,hn⟩
      · exact (hn (hL h)).elim
    · rintro ⟨h,hn⟩; exact ⟨Or.inl h,hn⟩

theorem prefix_noninitial (k m : ℕ) (hk : k≤n) (hkm : k ≤ m)
    (K : Finset (Fin n)) (hK : K⊆initialSegment n m) (hCard : K.card=k)
    (hneq : K≠initialSegment n k) :
    ∃ i∈initialSegment n m, ∃ j∈initialSegment n m, i<j ∧ i∉K ∧ j∈K := by
  have h1 : ∃ i∈initialSegment n k,i∉K := by
    by_contra h
    push Not at h
    have equal : initialSegment n k=K := Finset.eq_of_subset_of_card_le h (by rw [hCard,prefix_card k hk])
    exact hneq equal.symm
  have h2 : ∃ j∈K,j∉initialSegment n k := by
    by_contra h
    push Not at h
    have equal : K=initialSegment n k := Finset.eq_of_subset_of_card_le h (by rw [hCard,prefix_card k hk])
    exact hneq equal
  obtain ⟨i,hi,hni⟩ := h1
  obtain ⟨j,hj,hnj⟩ := h2
  exact ⟨i,prefix_subset k m hkm hi,j,hK hj,prefix_ordered k i hi j hnj,hni,hj⟩

theorem prefix_tail_noninitial_bound (G : Family n) (hS : shiftedFamily G) (t m : ℕ)
    (hG : tripleIntersecting G t) (ht : 1≤t) (hm : m ≤ n) (htm : t ≤ m)
    (K : Finset (Fin n)) (hK : K⊆initialSegment n m) (hCard : K.card=t) (hneq : K≠initialSegment n t) :
    tripleIntersecting (tailFamily G (initialSegment n m) K) (2*(m-t)) := by
  classical
  obtain ⟨i,hi,j,hj,hij,hni,hmj⟩ := prefix_noninitial t m (htm.trans hm) htm K hK hCard hneq
  let L := shiftedSet i j K
  have hSub := tailFamily_shift_prefix_subset G hS (initialSegment n m) K hi hj hij hni hmj
  have hCL : L.card=K.card := by
    have eq : L=UV.compress ({i}:Finset (Fin n)) ({j}:Finset (Fin n)) K := by
      rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hni) (Finset.singleton_subset_iff.mpr hmj)]
      rfl
    rw [eq,UV.card_compress (by simp)]
  intro T hT
  have hSmall : (commonIntersection ![K,K,L]).card<t := by
    have sub : commonIntersection ![K,K,L]⊆K.erase j := by
      intro z hz
      have hh := (Finset.mem_filter.mp hz).2
      have hzL : z∈L := hh 2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_sdiff.mp hzL).2 ∘ Finset.mem_singleton.mpr,hh 0⟩
    have bd := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hmj,hCard] at bd
    omega
  have bound := tailFamily_cross_bound G t hS hG (initialSegment n m) (by rw [prefix_card m hm]; exact htm)
    (prefix_ordered m) ![K,K,L] T (by intro k; fin_cases k; exact hT 0; exact hT 1; exact hSub (hT 2)) hSmall
  change t+2*(initialSegment n m).card≤K.card+K.card+L.card+(commonIntersection T).card at bound
  rw [prefix_card m hm,hCL,hCard] at bound
  omega
