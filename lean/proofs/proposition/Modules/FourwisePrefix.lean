import FourwiseTail

open Finset
open scoped BigOperators

variable {n : ℕ}

private theorem weak_lower_product (x z c a : ℝ) (hc : 0<c) (ha : 0≤a) (hx : a*c≤x) (hz : 0≤z)
    (hProduct : x^2*z≤c^3*((5:ℝ)/8)^12) : a^2*z≤c*((5:ℝ)/8)^12 := by
  have h0 : 0≤a*c := mul_nonneg ha hc.le
  have hx2 : (a*c)^2≤x^2 := by gcongr
  have h1 := (mul_le_mul_of_nonneg_right hx2 hz).trans hProduct
  have h2 : c^2*(a^2*z)≤c^2*(c*((5:ℝ)/8)^12) := by
    calc
      _ = (a*c)^2*z := by ring
      _ ≤ _ := h1.trans_eq (by ring)
  exact le_of_mul_le_mul_left h2 (by positivity)

private theorem product_small_bound (x z c : ℕ) (hc : 0<c) (hx : c≤4*x)
    (h : (x:ℝ)^2*z≤(c:ℝ)^3*((5:ℝ)/8)^12) : 1000*z≤57*c := by
  have hcx : (0:ℝ)<c := by exact_mod_cast hc
  have hxx : (1/4:ℝ)*c≤x := by
    have b : (c:ℝ)≤4*x := by exact_mod_cast hx
    linarith
  have h1 := weak_lower_product (x:ℝ) z c (1/4) hcx (by norm_num) hxx (by positivity) h
  norm_num at h1
  have b : (1000:ℝ)*z≤57*c := by linarith
  exact_mod_cast b

private theorem product_large_bound (x z c : ℕ) (hc : 0<c) (hx : 5*c≤16*x)
    (h : (x:ℝ)^2*z≤(c:ℝ)^3*((5:ℝ)/8)^12) : 1000*z≤37*c := by
  have hcx : (0:ℝ)<c := by exact_mod_cast hc
  have hxx : (5/16:ℝ)*c≤x := by
    have b : (5:ℝ)*c≤16*x := by exact_mod_cast hx
    linarith
  have h1 := weak_lower_product (x:ℝ) z c (5/16) hcx (by norm_num) hxx (by positivity) h
  norm_num at h1
  have b : (1000:ℝ)*z≤37*c := by linarith
  exact_mod_cast b

private theorem low_if_not_intersecting (G : Family n) (P : Finset (Fin n))
    (hG : tripleIntersecting G 4) (hNon : ¬crossPair (tailFamily G P P) (tailFamily G P P))
    (K : Finset (Fin n)) (hK : K.card<4) : tailFamily G P K=∅ := by
  classical
  unfold crossPair at hNon
  push Not at hNon
  obtain ⟨U,hU,V,hV,hDis⟩ := hNon
  obtain ⟨A,hA,hAP,hAT⟩ := (tailFamily_mem G P P U).1 hU
  obtain ⟨B,hB,hBP,hBT⟩ := (tailFamily_mem G P P V).1 hV
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  obtain ⟨C,hC,hCP,hCT⟩ := (tailFamily_mem G P K W).1 hW
  have bound := triple_to_cross G 4 hG A hA B hB C hC
  have sub : (A∩B)∩C⊆K := by
    intro x hx
    obtain ⟨hab,hxc⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hab
    by_cases hp : x∈P
    · rw [←hCP]; exact Finset.mem_inter.mpr ⟨hxc,hp⟩
    · have hu : x∈U := hAT ▸ Finset.mem_sdiff.mpr ⟨hxa,hp⟩
      have hv : x∈V := hBT ▸ Finset.mem_sdiff.mpr ⟨hxb,hp⟩
      have hm : x∈U∩V := Finset.mem_inter.mpr ⟨hu,hv⟩
      rw [hDis] at hm
      exact (Finset.notMem_empty _ hm).elim
  have le := Finset.card_le_card sub
  omega

/-- The six-element-prefix case of the three-wise four-intersecting bound. -/
theorem threewise_four_prefix_case (G : Family n) (hn : 6<n) (hG : tripleIntersecting G 4)
    (hN : nontrivialFamily G) (hSh : shiftedFamily G) (hUp : upwardFamily G)
    (hFirst : relativeNontrivial (initialSegment n 6)ᶜ (omitSection G 6 hn.le 0))
    (hFour : 16*intersectionMax (initialSegment n 6)ᶜ 4≤2^(n-6)) :
    16*G.card≤2^n := by
  classical
  let P := initialSegment n 6
  let Q := initialSegment n 4
  let c := 2^(n-6)
  have hc : 0<c := by dsimp [c]; positivity
  have hP : P.card=6 := prefix_card 6 hn.le
  have hQ : Q.card=4 := prefix_card 4 (by omega)
  have subQ : Q⊆P := prefix_subset 4 6 (by decide)
  have hQmem : Q∈P.powersetCard 4 := Finset.mem_powersetCard.mpr ⟨subQ,hQ⟩
  have hPow : 2^(Pᶜ : Finset (Fin n)).card=c := by rw [prefix_compl_card 6 hn.le]
  have hPowN : 2^n=64*c := by
    have e : n=(n-6)+6 := by omega
    calc
      2^n = 2^((n-6)+6) := congrArg (fun k : ℕ => 2^k) e
      _ = 64*c := by rw [pow_add]; simp [c,Nat.mul_comm]
  have pair := tail_pair_general_sum G 4 (by decide) hN hG P Q P (by rw [Finset.inter_eq_left.mpr subQ,hQ])
  rw [hPow] at pair
  have eachFour : ∀ K∈P.powersetCard 4, K≠Q → 16*(tailFamily G P K).card≤c := by
    intro K hK hneq
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hK
    have t4 : tripleIntersecting (tailFamily G P K) 4 := prefix_tail_noninitial_bound G hSh 4 6 hG (by decide) hn.le (by decide) K hsub hcard hneq
    have bd := card_le_intersectionMax Pᶜ 4 _ t4 (fun _ h=>tailFamily_subset_compl G P K h)
    change 16*intersectionMax Pᶜ 4≤c at hFour
    omega
  have s4 := sum_tail_except_bound G P Q 4 c 16 hQmem eachFour
  rw [hP] at s4
  have ch4 : Nat.choose 6 4-1=14 := by decide
  rw [ch4] at s4
  have s4eq := sum_tail_except_split G P Q 4 hQmem
  have d012 := omitSection_cross_sum G 4 hG hSh hUp 6 hn (by decide) 0 (by intro i; exact Fin.zero_le i)
    hFirst 0 1 2 (by decide) (by decide) (by decide)
  have d345 := omitSection_cross_sum G 4 hG hSh hUp 6 hn (by decide) 0 (by intro i; exact Fin.zero_le i)
    hFirst 3 4 5 (by decide) (by decide) (by decide)
  change (omitSection G 6 hn.le 0).card+(omitSection G 6 hn.le 1).card+(omitSection G 6 hn.le 2).card≤c at d012
  change (omitSection G 6 hn.le 3).card+(omitSection G 6 hn.le 4).card+(omitSection G 6 hn.le 5).card≤c at d345
  have eq5 := omitSection_sum G 6 hn.le (by decide)
  change (∑ K∈P.powersetCard 5,(tailFamily G P K).card)=_ at eq5
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at eq5
  change (∑ K∈P.powersetCard 5,(tailFamily G P K).card)=
    (omitSection G 6 hn.le 0).card+((omitSection G 6 hn.le 1).card+((omitSection G 6 hn.le 2).card+
    ((omitSection G 6 hn.le 3).card+((omitSection G 6 hn.le 4).card+((omitSection G 6 hn.le 5).card+0))))) at eq5
  have s5 : (∑ K∈P.powersetCard 5,(tailFamily G P K).card)≤2*c := by omega
  have eq6 := sum_tail_full G P
  rw [hP] at eq6
  have split := tail_sum_by_card G P
  rw [hP] at split
  have eq : 6+1=7 := by decide
  rw [eq] at split
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at split
  rw [hPowN]
  by_cases hPair : crossPair (tailFamily G P P) (tailFamily G P P)
  · have full := crossPair_sum_bound Pᶜ _ _ (fun _ h=>tailFamily_subset_compl G P P h) (fun _ h=>tailFamily_subset_compl G P P h) hPair
    rw [hPow] at full
    have low := four_small_prefix_sum G hn.le hG hSh hFour
    change 10000*((∑ K∈P.powersetCard 0,(tailFamily G P K).card)+
      (∑ K∈P.powersetCard 1,(tailFamily G P K).card)+
      (∑ K∈P.powersetCard 2,(tailFamily G P K).card)+
      (∑ K∈P.powersetCard 3,(tailFamily G P K).card))≤3693*c at low
    by_cases lowQ : 4*(tailFamily G P Q).card≤c
    · omega
    · by_cases midQ : 16*(tailFamily G P Q).card≤5*c
      · have hMid := sum_tail_except_bound G P Q 4 (57*c) 1000 hQmem (by
          intro K hK hneq
          exact product_small_bound (tailFamily G P Q).card (tailFamily G P K).card c hc (by omega) (by simpa [P,Q,c,Nat.cast_pow] using four_prefix_product G hn.le hG hSh K hK hneq))
        rw [hP,ch4] at hMid
        omega
      · have hHigh := sum_tail_except_bound G P Q 4 (37*c) 1000 hQmem (by
          intro K hK hneq
          exact product_large_bound (tailFamily G P Q).card (tailFamily G P K).card c hc (by omega) (by simpa [P,Q,c,Nat.cast_pow] using four_prefix_product G hn.le hG hSh K hK hneq))
        rw [hP,ch4] at hHigh
        omega
  · have z (k : ℕ) (hk : k<4) : (∑ K∈P.powersetCard k,(tailFamily G P K).card)=0 := by
      apply Finset.sum_eq_zero
      intro K hK
      rw [low_if_not_intersecting G P hG hPair K (by rw [(Finset.mem_powersetCard.mp hK).2]; exact hk),Finset.card_empty]
    have z0 := z 0 (by decide); have z1 := z 1 (by decide); have z2 := z 2 (by decide); have z3 := z 3 (by decide)
    omega
