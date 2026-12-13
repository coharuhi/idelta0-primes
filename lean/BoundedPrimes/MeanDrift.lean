import BoundedPrimes.MeanMotion

/-! The accumulated drift is at most the length times n(n+3) times the one-step tree error. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma motion_cancel
    (close : ¬ Apart (4*fee n E (n*(n*(E+E)))+4*fee n E 0+n*(16*E+16*E)) (16*x) (16*y)) :
    ¬ Apart (n*(n+3)*E) x y := by
  let c := 4*fee n E (n*(n*(E+E)))+4*fee n E 0+n*(16*E+16*E)
  have lt : c ≤ 16*(n*(n+3)*E) :=
    le_self_add.trans_eq (show c+8*n*n*E = 16*(n*(n+3)*E) by unfold c fee; grind only)
  have one : (1 : V) ≤ 16 := le_self_add.trans_eq (show (1 : V)+15 = 16 by grind)
  have aux {a b : V} (h : 16*a ≤ 16*b+c) : a ≤ b+n*(n+3)*E := by
    apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
    rw [mul_add]
    exact h.trans (add_le_add_right lt _)
  have p := aux (a := x) (b := y) (le_of_not_gt (fun e => close (.inl e)))
  have q := aux (a := y) (b := x) (le_of_not_gt (fun e => close (.inr e)))
  exact fun bad => bad.elim p.not_gt q.not_gt

lemma MeanTree.left_scale (tree : MeanTree n N E (fun y => w*f y) P) (a : V) :
    MeanTree n N (a*E) (fun y => w*(a*f y)) (fun j y => a*P j y) := by
  have t := tree.scale a
  exact ⟨t.graph,fun y hy => (t.leaf y hy).trans (mul_left_comm _ _ _),t.upper,t.lower⟩

theorem mean_drift (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R d e) (short : Brief b) (space : b*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T)
    (dp : DefinableBoundedFunction₂ P) (cap : ∀ i < L+1, ∀ y < N, P i y ≤ b)
    (step : ∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1)))
    (tree : GridFamily P (L+1) (2*l) N b d e H) (hj : j ≤ L) :
    ¬ Apart (j*(2*l*(2*l+3)*(b*d))) (H 0 (2*l) 0) (H j (2*l) 0) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition hl)
  have room : b ≤ R := by rw [mul_add,mul_one] at space; exact le_add_self.trans space
  have shc (i : V) (_ : i < 4) := shear_cost fam hn short space
    (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
    inferInstance (sh.shear i)
  have flc (i : V) (hi : i < 4) := flip_cost fam hn short room (hi.trans_le k)
  apply apart_chain (k := j) (family_column tree.1 _ _)
  intro i hi
  have lt := hi.trans_le hj
  have t := lt_succ_iff_le.mpr lt.le
  have u := lt_succ_iff_le.mpr (succ_le_iff_lt.mpr lt)
  have law := step_mean shc flc (matrix_row dp i) (cap i t) (step i lt)
  exact motion_cancel (law.roots hn ((tree.2 i t).1.left_scale 16) ((tree.2 (i+1) u).1.left_scale 16))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
