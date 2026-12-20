import RenewableSelfRevision.PeriodAudit.Periodic
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

def index (U : M) (H : ℝ) := log (large U) / (2*H)
def symmetric (m h q H : ℝ) (hq : 0 < q) (hH : 0 < H) : Season where
  a := ⟨m-q,h,q,q⟩
  b := ⟨m-q,-h,q,q⟩
  H := H
  ha := ⟨hq,hq⟩
  hb := ⟨hq,hq⟩
  hh := hH

variable {m h q H : ℝ}

theorem symm_time (m h q H : ℝ) :
    (Driver.mk (m-q) h q q).time H =
      exp ((m-q)*H) • half (cosh (R h q*H)) (h/R h q*sinh (R h q*H))
        (q/R h q*sinh (R h q*H)) := by
  simp only [Driver.time,Driver.rad,half,R,pow_two]

theorem period_map (m h : ℝ) (hq : 0 < q) (hH : 0 < H) :
    (symmetric m h q H hq hH).turn =
      exp (2*(m-q)*H) • full (cosh (R h q*H)) (h/R h q*sinh (R h q*H))
        (q/R h q*sinh (R h q*H)) := by
  simp only [Season.turn,symmetric,symm_time,full,smul_mul_assoc,mul_smul_comm,
    smul_smul,←exp_add,show (m-q)*H + (m-q)*H=2*(m-q)*H by ring,
    show R (-h) q = R h q by simp [R],neg_div,neg_mul]

theorem coefficient (m : ℝ) (hh : 0 < h) (hq : 0 < q) (hH : 0 < H) :
    index (symmetric m h q H hq hH).turn H = growth m h q H := by
  have hp := hq.trans (radius hh hq).1
  have hx := mul_pos (div_pos hq hp) (sinh_pos_iff.mpr (mul_pos hp hH))
  obtain ⟨_,ho,he,hd⟩ := orderedRoots hx (hyperbolic hh _) (2*(m-q)*H)
  rw [index,period_map,(identify he hd ho.le).1]
  exact perUnit m hH

theorem positive_rate {U : M} (hs : PeriodAudit.strict U) (hH : 0 < H) :
    0 < index U H ↔ 1 < large U := by
  have hp := (roots hs).1.trans (roots hs).2.1
  rw [index,lt_div_iff₀ (by positivity : 0 < 2*H),zero_mul,Real.log_pos_iff hp.le]

theorem transition (m : ℝ) (hh : 0 < h) (hq : 0 < q) (hH : 0 < H) :
    0 < growth m h q H ↔ 1 < large (symmetric m h q H hq hH).turn := by
  rw [←coefficient m hh hq hH,positive_rate (Season.edge _) hH]

end RenewableSelfRevision.PeriodAudit
