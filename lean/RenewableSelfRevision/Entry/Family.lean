import RenewableSelfRevision.Entry.Graph

/-! A family of histories of fixed length and endpoints. Inserting a
fixed-length loop at a common visit preserves decodability and multiplies
mass exactly. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*}

structure Family (G : Graph S E) (i j : S) where
  members : Finset (List E)
  nonempty : members.Nonempty
  n : ℕ
  length : ∀ w ∈ members, List.length w = n
  walks : ∀ w ∈ members, G.walk i j w

namespace Family
variable {G : Graph S E} {i j z : S}

def single {w : List E} (h : G.walk i j w) : G.Family i j where
  members := {w}
  nonempty := singleton_nonempty w
  n := w.length
  length := fun _ hv => by rw [mem_singleton.mp hv]
  walks := fun _ hv => (mem_singleton.mp hv).symm ▸ h

variable (A : G.Family i j)

def mass := ∑ w ∈ A.members, product G.p w
def common (k : ℕ) (u : S) :=
  k ≤ A.n ∧ ∀ w ∈ A.members, G.last i (w.take k) = u
def seen (u : S) := ∃ k, A.common k u
def includes (x : E → ℝ) := ∀ w ∈ A.members, ∀ e, x e ≤ count w e

theorem mass_pos : 0 < A.mass :=
  sum_pos (fun w _ => G.product_pos w) A.nonempty

theorem single_mass {w : List E} (h : G.walk i j w) : (single h).mass = product G.p w := by
  simp [single,mass]

theorem single_seen {w : List E} (h : G.walk i j w) {k : ℕ} (hk : k ≤ w.length) :
    (single h).seen (G.last i (w.take k)) :=
  ⟨k,hk,fun v hv => by rw [mem_singleton.mp hv]⟩

theorem start_seen : A.seen i := ⟨0,Nat.zero_le _,fun _ _ => by simp [last]⟩

theorem zero : A.includes 0 := fun _ _ e => count_nn _ e

def splice (k : ℕ) (w v : List E) := w.take k ++ (v ++ w.drop k)

theorem splice_length (k : ℕ) (w v : List E) : (splice k w v).length = w.length + v.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop]
  omega

theorem splice_sum (k : ℕ) (w v : List E) :
    count (splice k w v) = count w + count v := by
  rw [splice,count_append,count_append,add_comm (count v),←add_assoc,
    ←count_append,List.take_append_drop]

theorem splice_product (k : ℕ) (w v : List E) :
    product G.p (splice k w v) = product G.p w * product G.p v := by
  rw [splice,product_append,product_append,mul_comm (product G.p v),←mul_assoc,
    ←product_append,List.take_append_drop]

theorem erase (k : ℕ) (w v : List E) (hk : k ≤ w.length) :
    (splice k w v).take k ++ ((splice k w v).drop k).drop v.length = w ∧
    ((splice k w v).drop k).take v.length = v := by
  have he : (w.take k).length = k := by simp [hk]
  have h1 : (splice k w v).take k = w.take k := by
    simpa only [he] using List.take_left (l₁ := w.take k) (l₂ := v ++ w.drop k)
  have h2 : (splice k w v).drop k = v ++ w.drop k := by
    simpa only [he] using List.drop_left (l₁ := w.take k) (l₂ := v ++ w.drop k)
  rw [h1,h2,List.take_left,List.drop_left,List.take_append_drop]
  exact ⟨rfl,rfl⟩

variable (L : G.Family z z) {k : ℕ}

def insertAt (hk : A.common k z) : G.Family i j where
  members := (A.members ×ˢ L.members).image (fun t => splice k t.1 t.2)
  nonempty := (A.nonempty.product L.nonempty).image _
  n := A.n + L.n
  length := by
    intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    exact (splice_length k u v).trans (congrArg₂ Nat.add
      (A.length _ (mem_product.mp h).1) (L.length _ (mem_product.mp h).2))
  walks := by
    intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hh : G.walk i j (u.take k ++ u.drop k) := by
      rw [List.take_append_drop]
      exact A.walks _ hu
    have hx := hh.split
    rw [hk.2 u hu] at hx
    exact hx.1.join ((L.walks v hv).join hx.2)

theorem insert_log (hk : A.common k z) :
    log (A.insertAt L hk).mass = log A.mass + log L.mass := by
  have hi : Set.InjOn (fun t : List E × List E => splice k t.1 t.2)
      ↑(A.members ×ˢ L.members) := by
    rintro ⟨w,v⟩ h ⟨w',v'⟩ h' he
    obtain ⟨hw,hv⟩ := mem_product.mp h
    obtain ⟨hw',hv'⟩ := mem_product.mp h'
    have h1 := erase k w v ((A.length w hw).symm ▸ hk.1)
    have h2 := erase k w' v' ((A.length w' hw').symm ▸ hk.1)
    change splice k w v = splice k w' v' at he
    rw [he,L.length v hv,←L.length v' hv'] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hh : (A.insertAt L hk).mass = A.mass * L.mass := by
    simp only [mass,insertAt,sum_image hi,sum_product,splice_product,sum_mul,mul_sum]
    rw [sum_comm]
  rw [hh,log_mul A.mass_pos.ne' L.mass_pos.ne']

theorem insert_counts (hk : A.common k z) {x y : E → ℝ}
    (ha : A.includes x) (hb : L.includes y) :
    (A.insertAt L hk).includes (x+y) := by
  intro w hw e
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
  rw [splice_sum]
  exact add_le_add (ha u (mem_product.mp h).1 e) (hb v (mem_product.mp h).2 e)

theorem insert_seen (hk : A.common k z) (u : S) (hu : A.seen u) :
    (A.insertAt L hk).seen u := by
  obtain ⟨d,hd,hh⟩ := hu
  rcases le_total d k with h|h
  · refine ⟨d,hd.trans (Nat.le_add_right ..),?_⟩
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,_⟩ := mem_product.mp hab
    have hd' : d ≤ (a.take k).length := by
      rw [List.length_take,A.length a ha]
      exact le_min h hd
    rw [splice,List.take_append_of_le_length hd',List.take_take,min_eq_left h]
    exact hh a ha
  · refine ⟨d+L.n,Nat.add_le_add_right hd _,?_⟩
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hk' : (a.take k).length = k := by
      rw [List.length_take,A.length a ha,min_eq_left hk.1]
    have he : (splice k a b).take (d+L.n) =
        a.take k ++ (b ++ (a.drop k).take (d-k)) := by
      rw [splice,List.take_append,hk',List.take_of_length_le (hk'.trans_le
        (by omega)),List.take_append,L.length b hb,
        List.take_of_length_le ((L.length b hb).trans_le (by omega))]
      rw [show d+L.n-k-L.n=d-k by omega]
    change G.last i ((splice k a b).take (d+L.n)) = u
    rw [he,last_append,hk.2 a ha,last_append,(L.walks b hb).2,←hk.2 a ha,
      ←last_append,←List.take_add,Nat.add_sub_of_le h]
    exact hh a ha

end Family
end RenewableSelfRevision.Entry.Graph
