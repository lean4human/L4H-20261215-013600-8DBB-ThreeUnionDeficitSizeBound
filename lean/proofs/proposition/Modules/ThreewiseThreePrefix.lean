import PrefixEstimates

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- The nontrivial five-element-prefix case of Frankl's three-intersection bound. -/
theorem threewise_three_prefix_case (G : Family n) (hn : 5<n) (hG : tripleIntersecting G 3)
    (hN : nontrivialFamily G) (hSh : shiftedFamily G) (hUp : upwardFamily G)
    (hFirst : relativeNontrivial (initialSegment n 5)ᶜ (omitSection G 5 hn.le 0))
    (hFour : 16*intersectionMax (initialSegment n 5)ᶜ 4≤2^(n-5)) :
    64*G.card≤7*2^n := by
  classical
  let P := initialSegment n 5
  let Q := initialSegment n 3
  let c := 2^(n-5)
  have hP : P.card=5 := prefix_card 5 hn.le
  have hQ : Q.card=3 := prefix_card 3 (by omega)
  have subQ : Q⊆P := prefix_subset 3 5 (by decide)
  have hQmem : Q∈P.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨subQ,hQ⟩
  have hPow : 2^(Pᶜ : Finset (Fin n)).card=c := by rw [prefix_compl_card 5 hn.le]
  have hPowN : 2^n=32*c := by
    have e : n=(n-5)+5 := by omega
    calc
      2^n = 2^((n-5)+5) := congrArg (fun k : ℕ => 2^k) e
      _ = 32*c := by rw [pow_add]; simp [c,Nat.mul_comm]
  have pair := tail_pair_general_sum G 3 (by decide) hN hG P Q P (by
    rw [Finset.inter_eq_left.mpr subQ,hQ])
  rw [hPow] at pair
  have fourSmall : ∀ K∈P.powersetCard 3, K≠Q → 16*(tailFamily G P K).card≤c := by
    intro K hK hneq
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hK
    have t4 : tripleIntersecting (tailFamily G P K) 4 := prefix_tail_noninitial_bound G hSh 3 5 hG (by decide) hn.le (by decide) K hsub hcard hneq
    have bd := card_le_intersectionMax Pᶜ 4 _ t4 (fun _ h=>tailFamily_subset_compl G P K h)
    change 16 * intersectionMax Pᶜ 4 ≤ c at hFour
    omega
  have s3 := sum_tail_except_bound G P Q 3 c 16 hQmem fourSmall
  rw [hP] at s3
  have ch3 : Nat.choose 5 3-1=9 := by decide
  rw [ch3] at s3
  have s3eq := sum_tail_except_split G P Q 3 hQmem
  have small (k : ℕ) (hk : k≤2) : 64*(∑ K∈P.powersetCard k, (tailFamily G P K).card)≤P.card.choose k*c := by
    apply sum_tail_size_bound
    intro K hK
    have hcard := (Finset.mem_powersetCard.mp hK).2
    have t7 := tail_small_two_triple_seven G hSh hG P K hP (prefix_ordered 5) (by omega)
    have hf : 16*intersectionMax Pᶜ 4≤2^(Pᶜ : Finset (Fin n)).card := by rw [hPow]; exact hFour
    have b := threewise_seven_from_four Pᶜ (tailFamily G P K) (fun _ h=>tailFamily_subset_compl G P K h) t7 hf
    rwa [hPow] at b
  have s0 := small 0 (by decide); have s1 := small 1 (by decide); have s2 := small 2 (by decide)
  rw [hP] at s0 s1 s2
  have ch0 : Nat.choose 5 0=1 := by decide
  have ch1 : Nat.choose 5 1=5 := by decide
  have ch2 : Nat.choose 5 2=10 := by decide
  rw [ch0] at s0
  rw [ch1] at s1
  rw [ch2] at s2
  have hOmitTriple := omitSection_cross_sum G 3 hG hSh hUp 5 hn (by decide) 0 (by intro i; exact Fin.zero_le i)
    hFirst 2 3 4 (by decide) (by decide) (by decide)
  have bd (i j l : Fin 5) (hij : i<j) (hjl : j<l) : 16*(omitSection G 5 hn.le i).card≤5*c := by
    have tri := omitSection_three_inner G 3 hG hSh 5 hn.le (by decide) i j l hij hjl
    have ntr := omitSection_nontriv G hSh 5 hn.le 0 (by intro i; exact Fin.zero_le i) hFirst i
    have h := brace_daykin_three Pᶜ (omitSection G 5 hn.le i) (fun _ h=>tailFamily_subset_compl G P _ h) tri ntr
    rwa [hPow] at h
  have d0 := bd 0 1 2 (by decide) (by decide)
  have d1 := bd 1 2 3 (by decide) (by decide)
  have eq4 := omitSection_sum G 5 hn.le (by decide)
  change (∑ K∈P.powersetCard 4,(tailFamily G P K).card)=_ at eq4
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at eq4
  change (∑ K∈P.powersetCard 4,(tailFamily G P K).card)=
    (omitSection G 5 hn.le 0).card+( (omitSection G 5 hn.le 1).card+((omitSection G 5 hn.le 2).card+((omitSection G 5 hn.le 3).card+((omitSection G 5 hn.le 4).card+0)))) at eq4
  have eq5 := sum_tail_full G P
  rw [hP] at eq5
  have split := tail_sum_by_card G P
  rw [hP] at split
  have eq : 5+1=6 := by decide
  rw [eq] at split
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at split
  rw [hPowN]
  change (omitSection G 5 hn.le 2).card+(omitSection G 5 hn.le 3).card+(omitSection G 5 hn.le 4).card≤c at hOmitTriple
  have hsum : 16*(∑ K∈P.powersetCard 4,(tailFamily G P K).card)≤26*c := by omega
  omega
