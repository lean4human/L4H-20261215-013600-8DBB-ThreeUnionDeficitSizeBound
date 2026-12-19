import Target
import FranklFinal

-- Peter Frankl, Multiply-intersecting families of sets, 2019, Theorem 4(ii).
-- The proof uses the corresponding rational decay and finite prefix estimates.
theorem wishpool_solution : wishpool_target_prop := by
  intro n r hn hr F hcov _ hdef
  have h := (frankl_three_bounds n).2.1 (complementFamily F)
    (complementFamily_nontrivial F hcov) (complementFamily_triple F hdef)
  rwa [complementFamily_card] at h
