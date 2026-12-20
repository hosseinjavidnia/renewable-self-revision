import RenewableSelfRevision.Size.Pricing

noncomputable section
namespace RenewableSelfRevision.Size
open Filter Topology Set Real Finset Entry
open scoped Classical
variable {X Y : Experiment} {a : ℝ → ℕ → ℝ} {D : ℝ → ℝ} {d B ε : ℝ}
variable {ι : Type*} [Fintype ι] {U : ι → Experiment} {g c : ι → ℝ}

def unionMass (U : ι → Experiment) : Experiment := fun B e n => ∑ i, U i B e n

theorem union_nn (h : ∀ i B e n, 0 ≤ U i B e n) (B e : ℝ) (n : ℕ) :
    0 ≤ unionMass U B e n := sum_nonneg fun i _ => h i B e n

theorem union_grows (h : ∀ i, Growing (U i)) : Growing (unionMass U) := by
  filter_upwards [eventually_all.mpr h] with B hb e t he ht n
  exact sum_le_sum fun i _ => hb i e t he ht n

theorem gamma_mono (h : ∀ e n, X B e n ≤ Y B e n) :
    gammaHi X B ≤ gammaHi Y B := by
  refine le_sInf ?_
  rintro _ ⟨e,he,rfl⟩
  apply le_trans (sInf_le (show higher X B e ∈ (higher X B '' Ioi 0) from ⟨e,he,rfl⟩))
  exact limsup_le_limsup (Eventually.of_forall fun n => Upper.rateOf_mono n (h e n))

theorem union_rate (h : ∀ i B e n, 0 ≤ U i B e n)
    (ht : ∀ i, Tendsto (higher (U i) B) (𝓝[>] 0) (𝓝 (gammaHi (U i) B))) :
    gammaHi (unionMass U) B = ⨆ i, gammaHi (U i) B := by
  apply le_antisymm
  · by_contra! h'
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h'
    obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real hr
    have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, higher (U i) B e < q :=
      eventually_all.mpr fun i => (ht i).eventually_lt_const
        ((le_iSup (fun j => gammaHi (U j) B) i).trans_lt hq)
    let L := (Fintype.card ι:ℝ)+1
    have hp : 0 < L := by unfold L; positivity
    obtain ⟨e,he,he',hh'⟩ := (hh.and (eventually_mem_nhdsWithin.and
      (Upper.remove_costs (EReal.coe_lt_coe_iff.mp hq') 0 (log L)))).exists
    apply hr'.not_ge
    apply le_trans (sInf_le (show higher (unionMass U) B e ∈ (higher (unionMass U) B '' Ioi 0) from ⟨e,he',rfl⟩))
    refine higher_bound ?_
    have hu : ∀ᶠ n in atTop, ∀ i, U i B e n ≤ exp (n*q) :=
      eventually_all.mpr fun i => eventual_bound (he i)
    filter_upwards [hu,hh'] with n hn hn'
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => hn i))
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (Fintype.card ι:ℝ) ≤ L by unfold L;linarith) (exp_pos _).le)
    rw [←exp_log hp,←exp_add,exp_le_exp]
    linarith
  refine iSup_le fun i => gamma_mono (fun e n => ?_)
  exact single_le_sum (f:=fun i => U i B e n) (fun j _ => h j B e n) (mem_univ i)

theorem union_exact (h : ∀ i B e n, 0 ≤ U i B e n) (hg : ∀ i, Growing (U i)) :
    ∀ᶠ B in atTop, gammaHi (unionMass U) B = ⨆ i, gammaHi (U i) B := by
  filter_upwards [eventually_all.mpr fun i => limits _ (hg i)] with B ht
  exact union_rate h fun i => (ht i).1

def Winner (g c : ι → ℝ) (i : ι) :=
  (∀ j, g j ≤ g i) ∧ (∀ j, g j = g i → c i ≤ c j)

theorem winner_exists [Nonempty ι] (g c : ι → ℝ) : ∃ i, Winner g c i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ g univ_nonempty
  have hn : (univ.filter (fun j => g j = g i)).Nonempty := ⟨i,by simp⟩
  obtain ⟨k,hk,hk'⟩ := exists_min_image _ c hn
  have he := (mem_filter.mp hk).2
  exact ⟨k,fun j => (hi j (mem_univ _)).trans_eq he.symm,fun j hj =>
    hk' j (mem_filter.mpr ⟨mem_univ _,hj.trans he⟩)⟩

theorem union_max [Nonempty ι] (h : ∀ i, Scored (U i) (g i) (c i)) :
    ∀ᶠ B in atTop, ∃ i, gammaHi (unionMass U) B = gammaHi (U i) B ∧
      ∀ j, gammaHi (U j) B ≤ gammaHi (U i) B := by
  filter_upwards [union_exact (fun i => (h i).nn) (fun i => (h i).grow)] with B he
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => gammaHi (U j) B) univ_nonempty
  rw [he]
  refine ⟨i,le_antisymm (iSup_le fun j => hi j (mem_univ _)) (le_iSup (fun j => gammaHi (U j) B) i),
    fun j => hi j (mem_univ _)⟩



theorem Scored.finer {g c d : ℝ} (h : Scored X g c) (h' : Scored Y g d)
    (hd : d < c) : ∀ᶠ B in atTop, gammaHi X B < gammaHi Y B := by
  filter_upwards [h.finite,h'.finite,h'.loss.eventually_lt h.loss hd,
    eventually_gt_atTop (0:ℝ)] with B hx hy hu hp
  have hh := (mul_lt_mul_iff_right₀ (pow_pos hp 2)).mp hu
  rw [←EReal.coe_toReal hx.1 hx.2,←EReal.coe_toReal hy.1 hy.2]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

theorem eventual_winner (h : ∀ i, Scored (U i) (g i) (c i)) {i : ι}
    (hi : Winner g c i) :
    ∀ᶠ B in atTop, ∀ j, gammaHi (U i) B ≤ gammaHi (U j) B →
      g j = g i ∧ c j = c i := by
  apply eventually_all.mpr
  intro j
  rcases (hi.1 j).eq_or_lt with he|hl
  · rcases (hi.2 j he).eq_or_lt with he'|hl'
    · exact Eventually.of_forall fun _ _ => ⟨he,he'.symm⟩
    have hh := h j
    rw [he] at hh
    filter_upwards [hh.finer (h i) hl'] with B hb hu
    exact (hb.not_ge hu).elim
  filter_upwards [(h j).lesser (h i) hl] with B hb hu
  exact (hb.not_ge hu).elim

theorem union_score (h : ∀ i, Scored (U i) (g i) (c i)) {i : ι}
    (hi : Winner g c i) :
    Scored (unionMass U) (g i) (c i) := by
  letI : Nonempty ι := ⟨i⟩
  refine ⟨union_nn (fun j => (h j).nn),union_grows (fun j => (h j).grow),?_,?_⟩
  · filter_upwards [union_max h,eventually_all.mpr (fun j => (h j).finite)] with B hm hf
    obtain ⟨j,hj,_⟩ := hm
    rw [hj]
    exact hf j
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [union_max h,eventual_winner h hi,
    eventually_all.mpr (fun j => Metric.tendsto_nhds.mp (h j).loss ε he)]
    with B hm hw hh
  obtain ⟨j,hj,hm'⟩ := hm
  obtain ⟨hg,hc⟩ := hw j (hm' i)
  rw [hj,←hg,←hc]
  exact hh j

variable {a : ι → ℝ → ℕ → ℝ} {D : ι → ℝ → ℝ} {d : ι → ℝ}

def joint (a : ι → ℝ → ℕ → ℝ) (U : ι → Experiment) :=
  unionMass (fun i => charged (a i) (U i))

theorem joint_exact (h : ∀ i, Scored (U i) (g i) (c i)) (hp : ∀ i, Price (a i) (D i) (d i)) :
    ∀ᶠ B in atTop, gammaHi (joint a U) B = ⨆ i, gammaHi (U i) B - (D i B : EReal) := by
  have hh := fun i => (h i).charged (hp i)
  filter_upwards [union_exact (fun i => (hh i).nn) (fun i => (hh i).grow),
    eventually_all.mpr (fun i => (hp i).pos),eventually_all.mpr (fun i => (hp i).time)]
    with B he ht hu
  exact he.trans (iSup_congr fun i => gamma_charged (ht i) (hu i))

theorem joint_score (h : ∀ i, Scored (U i) (g i) (c i)) (hp : ∀ i, Price (a i) (D i) (d i))
    {i : ι} (hi : Winner g (fun j => d j+c j) i) :
    Scored (joint a U) (g i) (d i+c i) :=
  union_score (fun j => (h j).charged (hp j)) hi

theorem joint_price [Nonempty ι] (h : ∀ i, Scored (U i) (g i) (c i))
    (hp : ∀ i, Price (a i) (D i) (d i)) :
    ∃ i, (∀ j, g j ≤ g i) ∧ (∀ j, g j = g i → d i+c i ≤ d j+c j) ∧
      (∀ᶠ B in atTop, Upper.finiteRate (gammaHi (joint a U) B) ∧
        Tendsto (higher (joint a U) B) (𝓝[>] 0) (𝓝 (gammaHi (joint a U) B)) ∧
        gammaHi (joint a U) B = ⨆ j, gammaHi (U j) B - (D j B : EReal)) ∧
      Tendsto (fun B => B^2 * (g i - (gammaHi (joint a U) B).toReal))
        atTop (𝓝 (d i+c i)) := by
  obtain ⟨i,hi⟩ := winner_exists g (fun j => d j+c j)
  have he := joint_score h hp hi
  refine ⟨i,hi.1,hi.2,?_,he.loss⟩
  filter_upwards [he.finite,limits _ he.grow,joint_exact h hp] with B hf hl hh
  exact ⟨hf,hl.1,hh⟩


end RenewableSelfRevision.Size
