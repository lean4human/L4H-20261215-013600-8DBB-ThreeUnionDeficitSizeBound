import PrefixGround

open Finset

variable {n : ℕ}

theorem fixed_core_bound (S K : Finset (Fin n)) (G : Family n) (hWithin : familyWithin S G)
    (hK : K⊆S) (hCore : ∀ A∈G, K⊆A) : G.card≤2^(S.card-K.card) := by
  classical
  let H := G.image fun A=>A\K
  have hc : H.card=G.card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB eq
    ext x
    have ah := hCore A hA
    have bh := hCore B hB
    by_cases hk : x∈K
    · simp [ah hk,bh hk]
    · have h := Finset.ext_iff.mp eq x
      simpa [hk] using h
  have sub : H⊆(S\K).powerset := by
    intro A ha
    obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp ha
    apply Finset.mem_powerset.mpr
    rw [←eq]
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hWithin B hB (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  have bd := Finset.card_le_card sub
  rw [hc,Finset.card_powerset,Finset.card_sdiff_of_subset hK] at bd
  exact bd

/-- If the section missing the first element contains a member also missing one
of the next k elements, then the first erasure of the k-prefix gives a
nontrivial tail family. -/
theorem omit_prefix_nontriv_of_missing (G : Family n) (hSh : shiftedFamily G) (hUp : upwardFamily G)
    (k : ℕ) (hk : 1≤k) (hkn : k<n) (x : Fin n) (hx : x.val=0)
    {A : Finset (Fin n)} (hA : A∈G) (hnx : x∉A)
    (y : Fin n) (hy : y≠x) (hyK : y.val≤k) (hny : y∉A) :
    relativeNontrivial (initialSegment n k)ᶜ (tailFamily G (initialSegment n k) ((initialSegment n k).erase x)) := by
  classical
  let P := initialSegment n k
  let z : Fin n := ⟨k,hkn⟩
  have hxP : x∈P := (prefix_mem k x).2 (by omega)
  have hzP : z∉P := fun h => (Nat.lt_irrefl k) ((prefix_mem k z).1 h)
  have hzX : z≠x := by
    intro e
    have h := congrArg Fin.val e
    change k=x.val at h
    omega
  have b : (Finset.univ.erase x).erase y∈G := hUp A hA _ (by
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun e=>hny (e ▸ hw),Finset.mem_erase.mpr ⟨fun e=>hnx (e ▸ hw),Finset.mem_univ _⟩⟩)
  have bZ : (Finset.univ.erase x).erase z∈G := by
    by_cases e : y=z
    · simpa [e] using b
    · have hyl : y<z := by
        change y.val<k
        have hneq : y.val≠k := fun h=>e (Fin.ext h)
        omega
      have hm := hSh y z hyl _ b (Finset.notMem_erase _ _)
        (Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_erase.mpr ⟨hzX,Finset.mem_univ _⟩⟩)
      have eq : shiftedSet y z ((Finset.univ.erase x).erase y)=(Finset.univ.erase x).erase z := by
        ext w
        simp only [shiftedSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_erase,Finset.mem_univ,and_true]
        constructor
        · rintro ⟨⟨_,hwx⟩|e,hnz⟩
          · exact ⟨hnz,hwx⟩
          · exact ⟨hnz,fun h=>hy (e.symm.trans h)⟩
        · rintro ⟨hnz,hnx⟩
          by_cases e : w=y
          · exact ⟨Or.inr e,hnz⟩
          · exact ⟨Or.inl ⟨e,hnx⟩,hnz⟩
      rwa [eq] at hm
  have hzTail : Pᶜ.erase z∈tailFamily G P (P.erase x) := by
    apply (tailFamily_mem G P (P.erase x) _).2
    refine ⟨(Finset.univ.erase x).erase z,bZ,?_,?_⟩
    · ext w
      simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_univ,and_true]
      constructor
      · rintro ⟨⟨_,hnx⟩,hp⟩; exact ⟨hnx,hp⟩
      · rintro ⟨hnx,hp⟩; exact ⟨⟨fun e=>hzP (e ▸ hp),hnx⟩,hp⟩
    · ext w
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_compl]
      constructor
      · rintro ⟨⟨hnz,_⟩,hp⟩; exact ⟨hnz,hp⟩
      · rintro ⟨hnz,hp⟩; exact ⟨⟨hnz,fun e=>hp (e.symm ▸ hxP)⟩,hp⟩
  intro w hw
  by_cases eq : w=z
  · subst w; exact ⟨_,hzTail,Finset.notMem_erase _ _⟩
  · have hwv : k≤w.val := Nat.le_of_not_gt fun h=> (Finset.mem_compl.mp hw) ((prefix_mem k w).2 h)
    have hlt : z<w := by
      change k<w.val
      have hneq : w.val≠k := fun h=>eq (Fin.ext h)
      omega
    have hmove := tail_shifted_relative G hSh P (P.erase x) z (Finset.mem_compl.mpr hzP) w hw hlt _ hzTail
      (Finset.notMem_erase _ _) (Finset.mem_erase.mpr ⟨eq,hw⟩)
    exact ⟨_,hmove,by simp [shiftedSet]⟩

theorem trivial_omit_prefix_card (G : Family n) (hSh : shiftedFamily G) (hUp : upwardFamily G)
    (k : ℕ) (hk : 1≤k) (hkn : k<n) (x : Fin n) (hx : x.val=0)
    (hne : ¬relativeNontrivial (initialSegment n k)ᶜ (tailFamily G (initialSegment n k) ((initialSegment n k).erase x))) :
    (bitSection G x false).card ≤ 2^(n-(k+1)) := by
  have hxU : x∈(Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  let K := (initialSegment n (k+1)).erase x
  let S := Finset.univ.erase x
  have hK : K⊆S := Finset.erase_subset_erase _ (Finset.subset_univ _)
  have core : ∀ A∈bitSection G x false, K⊆A := by
    intro A ha y hy
    obtain ⟨hA,hnx⟩ := (bitSection_mem G x false A).1 ha
    by_contra hn
    have hyn := (Finset.mem_erase.mp hy).1
    have hyv := (prefix_mem (k+1) y).1 (Finset.mem_erase.mp hy).2
    exact hne (omit_prefix_nontriv_of_missing G hSh hUp k hk hkn x hx hA hnx y hyn (by omega) hn)
  have hs := bitSection_within Finset.univ G (fun _ _=>Finset.subset_univ _) x false
  have hB := fixed_core_bound S K (bitSection G x false) hs hK core
  have hxK : x∈initialSegment n (k+1) := (prefix_mem (k+1) x).2 (by omega)
  have cardS : S.card=n-1 := by simp [S]
  have cardK : K.card=k := by
    rw [Finset.card_erase_of_mem hxK,prefix_card (k+1) (by omega)]
    omega
  rw [cardS,cardK] at hB
  have heq : n-1-k=n-(k+1) := by omega
  simpa [heq] using hB
