import RenewableSelfRevision.PeriodAudit.Survive
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

variable {m q h H β x : ℝ}

theorem successSet (hh : 0 < h) (hm : m < 0) (hH : 0 < H) (hq : 0 < q)
    (hg : 0 < growth m h q H) :
    let S := {r | 0 < r ∧ 0 < growth m h r H}
    S.Nonempty ∧ IsOpen S ∧ ∃ a b, 0 < a ∧ S ⊆ Ioo a b := by
  intro S
  refine ⟨⟨q,hq,hg⟩,isOpen_iff_mem_nhds.mpr ?_,?_⟩
  · intro r hr
    obtain ⟨hp,hp'⟩ := hr
    have hc : ContinuousAt (fun z => growth m h z H) r := by
      unfold growth R f
      fun_prop (disch := positivity)
    exact inter_mem (lt_mem_nhds hp) (hc.tendsto.eventually_const_lt hp')
  obtain ⟨a,ha,hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((slow hh m H).eventually_lt_const hm)
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((fast hh m hH).eventually_lt_const hm)
  refine ⟨a/2,b,half_pos ha,?_⟩
  rintro r ⟨hr,hu⟩
  refine ⟨?_,lt_of_not_ge (fun e => hu.not_ge (hb _ e).le)⟩
  by_contra! h
  exact hu.not_ge (show growth m _ _ _ < 0 from hl ⟨hr,by linarith⟩).le

theorem no_rescue (hh : 0 < h) (hq : 0 < q) (hH : 0 < H) (he : m+h ≤ 0) :
    large (symmetric m h q H hq hH).turn ≤ 1 :=
  le_of_not_gt fun h' => (upper_growth m hh hq hH).not_ge
    (he.trans ((transition m hh hq hH).mpr h').le)

theorem cancellation (m q h β a b : ℝ) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let eq := fun h =>
      (m-q+h)*a + q*b - β*(a+b)*a + (q*a+(m-q-h)*b - β*(a+b)*b)
    eq h ≤ (m+h)*(a+b) - β*(a+b)^2 ∧
    eq (-h) ≤ (m+h)*(a+b) - β*(a+b)^2 := by
  dsimp
  constructor <;> nlinarith

end RenewableSelfRevision.PeriodAudit
