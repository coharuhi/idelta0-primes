import BoundedPrimes.LK.Places
import BoundedPrimes.Relativized.Rules

/-!
One growth step. The h+1 base-B digits are cumulative totals for h
consecutive intervals. Only the existence proof needs induction with P.
For comparison we induct on digits of two already supplied tapes.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Relativized

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Facts (B A : V) (F : V → V → Prop) : Prop :=
  (∀ t, ∃ v < B, F t v) ∧ (∀ t, ∀ v < B, F t v → v ≤ A) ∧
  ∀ t, ∀ x < B, ∀ y < B, F t x → F t y → x = y

def Change (s L t u x y : V) : Prop :=
  (t < s ∨ s+L ≤ t ∨ y = x+u) ∧ ((t < s ∨ s+L ≤ t) → y = x)

structure Segment (W : V → V → Prop) (P : V → V → V → Prop) (B L A : V) : Prop where
  fact : ∀ s, Facts B A (P s)
  initial : ∀ s, ∀ x < B, P s 0 x → x = 0
  next : ∀ s t, ∀ x < B, ∀ y < B, ∀ u < B, P s t x → P s (t+1) y → W t u → Change s L t u x y

def AddRow (P : V → V → V → Prop) (B L s t i x y : V) : Prop :=
  ∀ u < B, (∃ a ≤ s+i*L, a = s+i*L ∧ P a t u) → y = x+u

def Tape (P : V → V → V → Prop) (h B U b L s t c : V) : Prop :=
  Read B U b c 0 0 ∧ ∀ i < h, ∃ x < B, ∃ y < B,
    Read B U b c i x ∧ Read B U b c (i+1) y ∧ AddRow P B L s t i x y

def Grow (P : V → V → V → Prop) (h B U b L s t v : V) : Prop :=
  (h < h+1 → ∃ c < B*U, Tape P h B U b L s t c ∧ Read B U b c h v) ∧
  (h < h+1 ∨ v = 0)

variable {h B U b L A s t t' x y z u c c' i : V}
variable {P : V → V → V → Prop} {W : V → V → Prop}

theorem read_unique (H : Room h B U b) (hi : i ≤ h)
    (hx : x < B) (hy : y < B) (rx : Read B U b c i x) (ry : Read B U b c i y) :
    x = y := by
  obtain ⟨_,_,e,_⟩ := places H hi
  exact ((read_iff H hi e hx).mp rx).symm.trans ((read_iff H hi e hy).mp ry)

instance read_def (B U b c : V) : 𝚺ᴬ₀.DefinableRel (Read B U b c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Read
  definability

lemma AddRow.get (p : AddRow P B L s t i x y) (hu : u < B) (f : P (s+i*L) t u) :
    y = x+u := p u hu ⟨_,le_rfl,rfl,f⟩

/-- Bounded propagation of a relation between two tapes. -/
theorem tape_compare (H : Room h B U b) (seg : Segment W P B L A)
    {Q : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ Q] (base : Q 0 0 0)
    (step : ∀ j < h, ∀ a d f g, Q j a d → f < B → g < B →
      P (s+j*L) t f → P (s+j*L) t' g → Q (j+1) (a+f) (d+g))
    (p : Grow P h B U b L s t x) (q : Grow P h B U b L s t' y)
    (hx : x < B) (hy : y < B) : Q h x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨c,_,r,rx⟩ := p.1 (lt_add_one _)
  obtain ⟨d,_,r',ry⟩ := q.1 (lt_add_one _)
  suffices ∀ i ≤ h, ∀ v < B, ∀ w < B, Read B U b c i v → Read B U b d i w → Q i v w from
    this h le_rfl x hx y hy rx ry
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro hi v hv w hw rv rw'
    rw [read_unique H hi hv H.dy.1 rv r.1,read_unique H hi hw H.dy.1 rw' r'.1]
    exact base
  case succ i ih =>
    intro hi v hv w hw rv rw'
    have lt := succ_le_iff_lt.mp hi
    obtain ⟨a,ha,a',ha',ra,ra',e⟩ := r.2 i lt
    obtain ⟨d₀,hd,d',hd',rd,rd',e'⟩ := r'.2 i lt
    obtain ⟨f,hf,pf⟩ := (seg.fact (s+i*L)).1 t
    obtain ⟨g,hg,pg⟩ := (seg.fact (s+i*L)).1 t'
    rw [read_unique H hi hv ha' rv ra',read_unique H hi hw hd' rw' rd',
        e.get hf pf,e'.get hg pg]
    exact step i lt a d₀ f g (ih lt.le a ha d₀ hd ra rd) hf hg pf pg

section
variable [Oracle V] [V↓[lang] ⊧* scheme] [level.DefinableRel₃ P]

/-- The selected tape is short enough for the given U, even when h is nonstandard. -/
theorem tape_exists (H : Room h B U b) (seg : Segment W P B L A) (fit : h*A < B)
    (s t : V) : ∃ v < B, Grow P h B U b L s t v ∧ v ≤ h*A := by
  let R := AddRow P B L s t
  let k := log B
  have hr : level.DefinableRel₃ R := by
    unfold R AddRow
    definability
  obtain ⟨Z,hZ,eZ,_⟩ := places H (le_refl h)
  have ex : ∀ j ≤ h, ∀ w ≤ Z, Exponential (k*j) w →
      ∃ c < w*B, BlockRun R k B Z 0 0 j c ∧ c/w%B ≤ j*A := by
    intro j
    induction j using Relativized.succ_induction
    · unfold BlockRun
      definability
    case zero =>
      intro _ w _ hw
      exact ⟨0,mul_pos hw.range_pos H.dy.1,⟨by simp,fun _ l =>
        False.elim (l.not_ge (Arithmetic.zero_le _))⟩,by simp⟩
    case succ i ih =>
      intro hi w _ hw
      have l := succ_le_iff_lt.mp hi
      obtain ⟨z,hz,ez⟩ := place_exists eZ l.le
      obtain ⟨c,hc,run,bd⟩ := ih l.le z hz ez
      obtain ⟨f,hf,pf⟩ := (seg.fact (s+i*L)).1 t
      let v := c/z%B+f
      have bound : v ≤ (i+1)*A := by
        rw [add_mul,one_mul]
        exact add_le_add bd ((seg.fact _).2.1 _ _ hf pf)
      have hv : v < B := bound.trans_lt ((Arithmetic.mul_le_mul_right hi).trans_lt fit)
      have step : R (0+i) (c/z%B) v := by
        rw [zero_add]
        rintro u hu ⟨_,_,rfl,pu⟩
        rw [(seg.fact _).2.2 _ u hu f hf pu pf]
      have en := next_place ez H.exp
      rw [hw.uniq en]
      refine ⟨_,pack_lt hc hv,run.append H.exp ez hc hv step,?_⟩
      rw [div_add_mul_self' _ _ en.range_pos,div_eq_zero_of_lt _ hc,zero_add,mod_eq_self_of_lt hv]
      exact bound
  obtain ⟨c,hc,run,bd⟩ := ex h le_rfl Z le_rfl eZ
  have vlt := mod_lt (c/Z) H.dy.1
  refine ⟨_,vlt,⟨fun _ => ⟨c,hc.trans_le ((mul_comm _ _).le.trans
    (Arithmetic.mul_le_mul_left hZ)),⟨?_,?_⟩,(read_iff H le_rfl eZ vlt).mpr rfl⟩,
    Or.inl (lt_add_one _)⟩,bd⟩
  · apply (read_iff H (Arithmetic.zero_le h) (z := 1) (by simp) H.dy.1).mpr
    simpa using run.1
  · intro j hj
    obtain ⟨w,hw,ew⟩ := place_exists eZ hj.le
    have e := run.2 j hj w hw ew
    rw [zero_add] at e
    exact ⟨_,mod_lt _ H.dy.1,_,mod_lt _ H.dy.1,(read_iff H hj.le ew (mod_lt (c/w) H.dy.1)).mpr rfl,
      (read_iff H (lt_iff_succ_le.mp hj) (next_place ew H.exp) (mod_lt (c/(w*B)) H.dy.1)).mpr rfl,e⟩

end
end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
