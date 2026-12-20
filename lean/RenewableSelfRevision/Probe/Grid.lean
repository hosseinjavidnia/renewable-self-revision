import RenewableSelfRevision.Probe.Assay

/-! Conservative rounding on a physical integer deficit grid. The
finite optimal fill is evaluated on actual integer stocks. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Set Topology Upper Service
open scoped Classical
variable {S : Type*} {a θ : ℝ} {f : ℝ → ℝ → S → ℝ}

def grid (f : ℝ → ℝ → S → ℝ) (θ B : ℝ) (i : S) :=
  {x ∈ Icc (0:ℝ) 1 | (∃ n : ℕ, x = n/B) ∧ θ ≤ f B x i}

theorem grid_bound (ha : a ∈ Ioc (0:ℝ) 1) {B e : ℝ} (hB : 0 < B) (he : e ∈ Ioo (0:ℝ) 1)
    (h : squeeze (RobinPass.interval a) (passes f θ) B e) (j : S) :
    (grid f θ B j).Nonempty ∧
    sSup (grid f θ B j) ∈ Icc ((1-e)*a - 1/B) ((1+e)*a) := by
  let w := (1-e)*a
  have hw : 0 < w := mul_pos (sub_pos.mpr he.2) ha.1
  let n := ⌊w*B⌋₊
  let v : ℝ := n/B
  have hv : v ≤ w := (div_le_iff₀ hB).mpr (Nat.floor_le (mul_pos hw hB).le)
  have hl : w-1/B ≤ v := by
    rw [show v = (n:ℝ)/B from rfl,le_div_iff₀ hB,sub_mul,div_mul_cancel₀ _ hB.ne']
    linarith [show w*B < n+1 from Nat.lt_floor_add_one (w*B)]
  have vv : v ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hB.le,hv.trans (mul_le_one₀
      (sub_le_self 1 he.1.le) ha.1.le ha.2)⟩
  have hl' : v ∈ grid f θ B j := by
    refine ⟨vv,⟨n,rfl⟩,(h (fun _ => v) ⟨fun _ => vv.1,fun _ => vv.2⟩ j).1 ?_⟩
    rw [twice,interval_iff hw]
    exact ⟨vv.1,hv⟩
  have hu : ∀ x ∈ grid f θ B j, x ≤ (1+e)*a := by
    intro x hx
    have hh := (h (fun _ => x) ⟨fun _ => hx.1.1,fun _ => hx.1.2⟩ j).2 hx.2.2
    rw [twice,interval_iff (mul_pos (add_pos zero_lt_one he.1) ha.1)] at hh
    exact hh.2
  exact ⟨⟨_,hl'⟩,hl.trans (le_csSup ⟨_,hu⟩ hl'),csSup_le ⟨_,hl'⟩ hu⟩

theorem grid_limit (ha : a ∈ Ioc (0:ℝ) 1)
    (h : brackets (RobinPass.interval a) (passes f θ)) (j : ℝ → S) :
    Tendsto (fun B => 1-sSup (grid f θ B (j B))) atTop (𝓝 (1-a)) := by
  obtain ⟨d,hd,hd'⟩ := vanishing h
  have ht : ∀ᶠ B in atTop, sSup (grid f θ B (j B)) ∈
      Icc ((1-d B)*a-1/B) ((1+d B)*a) := by
    filter_upwards [hd',eventually_gt_atTop (0:ℝ)] with B hb hB
    exact (grid_bound ha hB hb.1 hb.2 (j B)).2
  apply tendsto_const_nhds.sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun B => (1-d B)*a-1/B)
    (h:=fun B => (1+d B)*a) ?_ ?_ (ht.mono fun _ h' => h'.1) (ht.mono fun _ h' => h'.2)
  · simpa [one_div] using (((tendsto_const_nhds (x:=(1:ℝ))).sub hd).mul_const a).sub
      tendsto_inv_atTop_zero
  · simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add hd).mul_const a
end RenewableSelfRevision.Probe
