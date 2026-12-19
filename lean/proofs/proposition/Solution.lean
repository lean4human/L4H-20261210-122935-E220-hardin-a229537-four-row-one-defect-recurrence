-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229537Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229537StripData (horizontal between)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229537Strip (a result)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardin229537TailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Hardin229537Column q k) (rs : List (Hardin229537Column q k)) :
    hardin229537TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [hardin229537TailDefects, DefectTransfer.tailDefects,
        hardin229537BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardin229537Defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Hardin229537Column q k)) :
    hardin229537Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [hardin229537Defects, DefectTransfer.defects, hardin229537BondDefects,
        DefectTransfer.bondDefects, hardin229537TailDefects_eq]

private theorem hardin229537Count_eq_a (n : ℕ) : hardin229537Count n = a n := by
  unfold hardin229537Count a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229537Defects_eq,
    hardin229537Between, horizontal, HardinA229589StripData.horizontal, between,
    hardin229537Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardin229537Count_eq_a] using result t
