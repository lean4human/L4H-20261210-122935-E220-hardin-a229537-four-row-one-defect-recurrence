-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229537Strip

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  with_unfolding_all
    exact D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229537Strip.result t
