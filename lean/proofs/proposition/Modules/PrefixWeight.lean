import ShiftNormalization

open Finset
open scoped BigOperators

variable {n : ℕ}

def prefixWeight (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n)) : ℕ :=
  (B 0 ∩ P).card + (B 1 ∩ P).card + (B 2 ∩ P).card

def commonPrefix (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n)) : Finset (Fin n) :=
  commonIntersection B ∩ P

def commonTail (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n)) : Finset (Fin n) :=
  commonIntersection B \ P

def membershipCount (B : Fin 3 → Finset (Fin n)) (x : Fin n) : ℕ :=
  (if x ∈ B 0 then 1 else 0)+(if x ∈ B 1 then 1 else 0)+(if x ∈ B 2 then 1 else 0)

private theorem card_prefix_sum (A P : Finset (Fin n)) :
    (A∩P).card = ∑ x ∈ P, if x ∈ A then 1 else 0 := by
  classical
  have eq : A∩P=P.filter (fun x=>x ∈ A) := by ext x; simp [and_comm]
  rw [eq,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem prefixWeight_sum (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n)) :
    prefixWeight P B = ∑ x ∈ P, membershipCount B x := by
  unfold prefixWeight membershipCount
  rw [card_prefix_sum,card_prefix_sum,card_prefix_sum]
  simp only [Finset.sum_add_distrib]

private theorem count_common (B : Fin 3 → Finset (Fin n)) (x : Fin n)
    (hx : x ∈ commonIntersection B) : membershipCount B x=3 := by
  have h := (Finset.mem_filter.mp hx).2
  simp [membershipCount,h 0,h 1,h 2]

theorem prefixWeight_at_least_two (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n))
    (h : ∀ x ∈ P, 2 ≤ membershipCount B x) :
    2*P.card+(commonPrefix P B).card ≤ prefixWeight P B := by
  classical
  rw [prefixWeight_sum]
  have hle : (∑ x ∈ P, ((2 : ℕ)+(if x ∈ commonIntersection B then 1 else 0))) ≤ ∑ x ∈ P, membershipCount B x := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases hc : x ∈ commonIntersection B
    · rw [ite_eq_left hc,count_common B x hc]
    · rw [ite_eq_right hc]; simpa using h x hx
  rw [Finset.sum_add_distrib,Finset.sum_const, ← card_prefix_sum] at hle
  rw [commonPrefix]
  simpa [nsmul_eq_mul,Nat.mul_comm] using hle

private theorem count_le_one_two_misses (B : Fin 3 → Finset (Fin n)) (x : Fin n)
    (h : membershipCount B x ≤ 1) : ∃ k l : Fin 3, k ≠ l ∧ x ∉ B k ∧ x ∉ B l := by
  classical
  by_cases h0 : x ∈ B 0 <;> by_cases h1 : x ∈ B 1 <;> by_cases h2 : x ∈ B 2
  all_goals simp only [membershipCount,h0,h1,h2,ite_true,ite_false] at h
  all_goals try omega
  · exact ⟨1,2,by decide,h1,h2⟩
  · exact ⟨0,2,by decide,h0,h2⟩
  · exact ⟨0,1,by decide,h0,h1⟩
  · exact ⟨0,1,by decide,h0,h1⟩

theorem choose_prefix_move (P : Finset (Fin n)) (B : Fin 3 → Finset (Fin n)) (t : ℕ)
    (hP : t ≤ P.card) (hc : (commonPrefix P B).card<t) (htail : 0<(commonTail P B).card)
    (hbad : prefixWeight P B+(commonTail P B).card<t+2*P.card) :
    ∃ y ∈ P, ∃ k : Fin 3, y ∉ B k ∧
      ((commonPrefix P B).card+1<t ∨ ∃ l : Fin 3, l ≠ k ∧ y ∉ B l) := by
  classical
  by_cases hsmall : (commonPrefix P B).card+1<t
  · have missing : ∃ y ∈ P, y ∉ commonIntersection B := by
      by_contra h
      push Not at h
      have sub : P ⊆ commonPrefix P B := by
        intro y hy
        exact Finset.mem_inter.mpr ⟨h y hy,hy⟩
      have le := Finset.card_le_card sub
      omega
    obtain ⟨y,hy,hm⟩ := missing
    have existsK : ∃ k : Fin 3, y ∉ B k := by
      by_contra h
      push Not at h
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨k,hk⟩ := existsK
    exact ⟨y,hy,k,hk,Or.inl hsmall⟩
  · have missing : ∃ y ∈ P, membershipCount B y ≤ 1 := by
      by_contra h
      push Not at h
      have hTwo : ∀ x ∈ P, 2 ≤ membershipCount B x:= by intro x hx; have := h x hx; omega
      have hBound := prefixWeight_at_least_two P B hTwo
      omega
    obtain ⟨y,hy,hm⟩ := missing
    obtain ⟨k,l,hne,hk,hl⟩ := count_le_one_two_misses B y hm
    exact ⟨y,hy,k,hk,Or.inr ⟨l,hne.symm,hl⟩⟩
