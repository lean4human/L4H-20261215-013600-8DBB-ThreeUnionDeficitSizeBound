import CrossShiftThreshold

open Finset

variable {n : ℕ}

private theorem threshold_sections (S : Finset (Fin n)) (A B C : Family n) (t : ℕ)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (sA : relativeShifted S A) (sB : relativeShifted S B) (sC : relativeShifted S C)
    (h : crossTriple A B C (t+1)) (x : Fin n) (hx : x∈S)
    (hMin : ∀ y∈S, y≠x → x<y) (p q r : Bool) :
    crossTriple (bitSection A x p) (bitSection B x q) (bitSection C x r)
      (t+(if p then 0 else 1)+(if q then 0 else 1)+(if r then 0 else 1)) := by
  cases p <;> cases q <;> cases r
  · simpa using cross_all_omit_gain S A B C (t+1) (by omega) hA hB sA sB h x hx hMin
  · have H := crossTriple_cycle B C A (t+1) (crossTriple_cycle A B C (t+1) h)
    have bd := cross_omit_omit_gain S C A B (t+1) (by omega) hA sA H x hx hMin true
    simpa using crossTriple_cycle _ _ _ (t+1+1) bd
  · have H := crossTriple_cycle A B C (t+1) h
    have bd := cross_omit_omit_gain S B C A (t+1) (by omega) hC sC H x hx hMin true
    have cyc := crossTriple_cycle _ _ _ (t+1+1) bd
    simpa using crossTriple_cycle _ _ _ (t+1+1) cyc
  · simpa using cross_mixed_sections A B C (t+1) h x false true true (Or.inl rfl)
  · simpa using cross_omit_omit_gain S A B C (t+1) (by omega) hB sB h x hx hMin true
  · simpa using cross_mixed_sections A B C (t+1) h x true false true (Or.inr (Or.inl rfl))
  · simpa using cross_mixed_sections A B C (t+1) h x true true false (Or.inr (Or.inr rfl))
  · simpa using cross_all_inc A B C t h x

private theorem card_le_powerset (S : Finset (Fin n)) (A : Family n) (hA : familyWithin S A) :
    (A.card:ℝ)≤(2:ℝ)^S.card := by
  have h : A⊆S.powerset := fun a ha=>Finset.mem_powerset.mpr (hA a ha)
  have bd := Finset.card_le_card h
  rw [Finset.card_powerset] at bd
  exact_mod_cast bd

/-- Geometric cross-intersection product estimate with a rational decay factor. -/
theorem cross_product_decay (S : Finset (Fin n)) (A B C : Family n) (t : ℕ)
    (hA : familyWithin S A) (hB : familyWithin S B) (hC : familyWithin S C)
    (sA : relativeShifted S A) (sB : relativeShifted S B) (sC : relativeShifted S C)
    (h : crossTriple A B C t) :
    (A.card:ℝ)*B.card*C.card ≤ ((2:ℝ)^S.card)^3 * ((5:ℝ)/8)^(3*t) := by
  classical
  induction S using Finset.strongInductionOn generalizing A B C t with
  | _ S ih =>
    cases t with
    | zero =>
      simp only [Nat.mul_zero,pow_zero,mul_one]
      calc
        (A.card:ℝ)*B.card*C.card ≤ (2:ℝ)^S.card*(2:ℝ)^S.card*(2:ℝ)^S.card := by
          gcongr <;> apply card_le_powerset <;> assumption
        _ = _ := by ring
    | succ t =>
      by_cases he : S=∅
      · subst S
        by_cases nA : A.Nonempty <;> by_cases nB : B.Nonempty <;> by_cases nC : C.Nonempty
        · obtain ⟨a,ha⟩ := nA; obtain ⟨b,hb⟩ := nB; obtain ⟨c,hc⟩ := nC
          have eq : a=∅ := Finset.subset_empty.mp (hA a ha)
          have bd := h a ha b hb c hc
          simp [eq] at bd
        all_goals
          first | rw [Finset.not_nonempty_iff_eq_empty.mp nA] | rw [Finset.not_nonempty_iff_eq_empty.mp nB] | rw [Finset.not_nonempty_iff_eq_empty.mp nC]
          simp only [Finset.card_empty,Nat.cast_zero,zero_mul,mul_zero]
          positivity
      · have hs := Finset.nonempty_iff_ne_empty.mpr he
        let x := S.min' hs
        have hx : x∈S := Finset.min'_mem S hs
        have hMin (y : Fin n) (hy : y∈S) (hne : y≠x) : x<y :=
          lt_of_le_of_ne (Finset.min'_le S y hy) hne.symm
        let T := S.erase x
        have ss : T⊂S := Finset.erase_ssubset hx
        let r : ℝ := 5/8
        let w : ℝ := ((2:ℝ)^T.card)^3*r^(3*t)
        let a0 : ℝ := (bitSection A x false).card
        let a1 : ℝ := (bitSection A x true).card
        let b0 : ℝ := (bitSection B x false).card
        let b1 : ℝ := (bitSection B x true).card
        let c0 : ℝ := (bitSection C x false).card
        let c1 : ℝ := (bitSection C x true).card
        have bound (p q z : Bool) :
            ((bitSection A x p).card:ℝ)*(bitSection B x q).card*(bitSection C x z).card ≤
            w*r^(3*((if p then 0 else 1)+(if q then 0 else 1)+(if z then 0 else 1))) := by
          have bd := ih T ss (bitSection A x p) (bitSection B x q) (bitSection C x z)
            (t+(if p then 0 else 1)+(if q then 0 else 1)+(if z then 0 else 1))
            (bitSection_within S A hA x p) (bitSection_within S B hB x q) (bitSection_within S C hC x z)
            (bitSection_shifted S A sA x p) (bitSection_shifted S B sB x q) (bitSection_shifted S C sC x z)
            (threshold_sections S A B C t hA hB hC sA sB sC h x hx hMin p q z)
          have eq : 3*(t+(if p then 0 else 1)+(if q then 0 else 1)+(if z then 0 else 1)) =
              3*t+3*((if p then 0 else 1)+(if q then 0 else 1)+(if z then 0 else 1)) := by omega
          rw [eq,pow_add] at bd
          simpa [w,r,mul_assoc] using bd
        have b000 : a0*b0*c0≤w*r^9 := by simpa [a0,b0,c0] using bound false false false
        have b001 : a0*b0*c1≤w*r^6 := by simpa [a0,b0,c1] using bound false false true
        have b010 : a0*b1*c0≤w*r^6 := by simpa [a0,b1,c0] using bound false true false
        have b011 : a0*b1*c1≤w*r^3 := by simpa [a0,b1,c1] using bound false true true
        have b100 : a1*b0*c0≤w*r^6 := by simpa [a1,b0,c0] using bound true false false
        have b101 : a1*b0*c1≤w*r^3 := by simpa [a1,b0,c1] using bound true false true
        have b110 : a1*b1*c0≤w*r^3 := by simpa [a1,b1,c0] using bound true true false
        have b111 : a1*b1*c1≤w := by simpa [a1,b1,c1] using bound true true true
        have aEq : (A.card:ℝ)=a0+a1 := by dsimp [a0,a1]; exact_mod_cast bitSection_sum A x
        have bEq : (B.card:ℝ)=b0+b1 := by dsimp [b0,b1]; exact_mod_cast bitSection_sum B x
        have cEq : (C.card:ℝ)=c0+c1 := by dsimp [c0,c1]; exact_mod_cast bitSection_sum C x
        have wnon : 0≤w := by dsimp [w,r]; positivity
        have hpow : (2:ℝ)^S.card=2*(2:ℝ)^T.card := by
          have eq : S.card=T.card+1 := (Finset.card_erase_add_one hx).symm
          rw [eq,pow_succ,mul_comm]
        calc
          (A.card:ℝ)*B.card*C.card = a0*b0*c0+a0*b0*c1+a0*b1*c0+a0*b1*c1+
              a1*b0*c0+a1*b0*c1+a1*b1*c0+a1*b1*c1 := by rw [aEq,bEq,cEq]; ring
          _ ≤ w*r^9+w*r^6+w*r^6+w*r^3+w*r^6+w*r^3+w*r^3+w := by linarith only [b000,b001,b010,b011,b100,b101,b110,b111]
          _ = w*(1+r^3)^3 := by ring
          _ ≤ w*(2*r)^3 := mul_le_mul_of_nonneg_left (by norm_num [r]) wnon
          _ = ((2:ℝ)^S.card)^3 * ((5:ℝ)/8)^(3*(t+1)) := by
            rw [hpow,Nat.mul_add,pow_add]
            change w*(2*r)^3 = (2*(2:ℝ)^T.card)^3*(r^(3*t)*r^(3*1))
            dsimp [w]; ring
