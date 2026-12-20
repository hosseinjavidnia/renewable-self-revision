import RenewableSelfRevision.Supply.Project

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu Set
open scoped Classical
variable {E : Type} [Fintype E] {b v u q : ℝ} {a : Bool → ℝ}

theorem solo (D : Drive Unit E) :
    D.menu.zeroCost () 0 = D.R ↔ 0 ≤ ∑ e, D.p e * D.score e * D.drift e := by
  have hh := norm_price D.full D.irreducible ()
  rw [Fintype.sum_unique] at hh
  have hi : D.intensity () = (∑ e, D.p e * D.score e * D.drift e) / D.R := by
    rw [D.intensity_formula,sum_div]
    refine sum_congr rfl fun e _ => ?_
    have he : leftPrice D.full D.irreducible () (D.src e) *
        (D.full.block 0 D.irreducible).eigen.v (D.dst e) = 1 := hh
    rw [mul_right_comm _ (D.p e * D.score e),he]
    ring
  rw [criterion,hi,le_div_iff₀ (D.full.block 0 D.irreducible).eigen.pos,zero_mul]

def combined (hb : 0 < b) (hv : b < v) (hw : v ≤ 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1) : Drive Unit Flag where
  src := fun _ => ()
  dst := fun _ => ()
  p e := flag u (a e.1) e
  pos := by
    have hc {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (i : Bool) : 0 < coin r i := by
      cases i
      · exact sub_pos.mpr hr.2
      exact hr.1
    exact fun e => mul_pos (hc hu e.1) (hc (ha e.1) e.2)
  signal := id
  b := b
  v := v
  blind := hb
  useful := hv
  sub := hw
  total := by intro i; simp [out,Fintype.sum_prod_type,flag,coin]; ring
  irr := ⟨fun _ => ⟨(false,false),rfl⟩,fun _ _ => ⟨[],trivial,rfl⟩⟩

theorem conditional (hb : 0 < b) (hv : b < v) (hw : v ≤ 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1) :
    let D := combined hb hv hw hu ha
    D.menu.zeroCost () 0 = D.R ↔ u*v*(1-a true) ≤ (1-u)*b*a false := by
  dsimp only
  rw [solo]
  simp [combined,score,drift,add,debit,offer,flag,coin,Fintype.sum_prod_type]
  constructor <;> intro h <;> linarith

theorem half (hb : 0 < b) (hv : b < v) (hw : v ≤ 1) (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1) :
    let D := combined hb hv hw (show (0.5:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num) ha
    D.menu.zeroCost () 0 = D.R ↔ v*(1-a true) ≤ b*a false := by
  have hh := conditional hb hv hw (show (0.5:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num) ha
  dsimp only at hh ⊢
  rw [hh]
  constructor <;> intro h <;> linarith

theorem independent (hb : 0 < b) (hv : b < v) (hw : v ≤ 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) :
    let D := combined hb hv hw hu (a:=fun _ => q) (fun _ => hq)
    D.menu.zeroCost () 0 = D.R ↔ demand b u v ≤ q := by
  have hh : 0 < ideal b u v :=
    add_pos (mul_pos (sub_pos.mpr hu.2) hb) (mul_pos hu.1 (hb.trans hv))
  have he := conditional hb hv hw hu (a:=fun _ => q) (fun _ => hq)
  dsimp only at he ⊢
  rw [he,demand,div_le_iff₀ hh,ideal]
  constructor <;> intro h <;> linarith

end RenewableSelfRevision.Supply.Drive
