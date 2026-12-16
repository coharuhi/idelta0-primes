import BoundedPrimes.Block
import Foundation.FirstOrder.Arithmetic.Exponential.Log

/-!
The rank and digit predicates used in the five LK templates. All lengths,
including h, are elements of the model. In particular no total exponential
function is used. The rank hypothesis yields the powers needed to read a tape.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Dy (u : V) : Prop :=
  0 < u ∧ ∀ a ≤ u, ∀ c ≤ u, a*c = u → 1 < a → ∃ k ≤ a, k+k = a

def Rank (B b i z : V) : Prop :=
  Dy z ∧ ∃ w ≤ z, z+w = 1+B*w ∧ ∃ j ≤ z, w = b*j+i

def Place (B U b i z : V) : Prop :=
  z ≤ U ∧ Rank B b i z ∧ ∀ r < z, ¬ Rank B b i r

def Read (B U b c i v : V) : Prop :=
  ∃ z ≤ U, (Rank B b i z ∧ ∀ r < z, ¬ Rank B b i r) ∧
    ∃ q ≤ c, z*(B*q+v) ≤ c ∧ c < z*(B*q+v+1)

structure Room (h B U b : V) : Prop where
  small : h < b
  base : B = b+1
  dy : Dy B
  witness : ∃ z ≤ U, Rank B b h z
  big : 1 < B
  pos : 0 < h

variable {h B U b i j z r c v : V}

theorem dy_iff {u : V} : Dy u ↔ Pow2 u := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p, ?_⟩
    rintro a ha h1 ⟨c,e⟩
    obtain ⟨k,_,hk⟩ := h a ha c (le_of_dvd p ⟨a, e.trans (mul_comm _ _)⟩) e.symm h1
    exact ⟨k, by rw [two_mul,hk]⟩
  · rintro ⟨p,h⟩
    refine ⟨p, ?_⟩
    intro a ha c _ he h1
    obtain ⟨k,hk⟩ := h a ha h1 ⟨c,he.symm⟩
    exact ⟨k, le_of_dvd (zero_lt_one.trans h1) ⟨2,hk.trans (mul_comm _ _)⟩,
      by rw [← two_mul,hk]⟩

instance rank_definable (B b : V) : 𝚺ᴬ₀.DefinableRel (Rank B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Rank Dy
  simp only [le_antisymm_iff]
  definability

theorem Room.bp (H : Room h B U b) : 0 < b := H.pos.trans H.small

theorem Room.exp (H : Room h B U b) : Exponential (log B) B :=
  exponential_of_pow2 (dy_iff.mp H.dy)

lemma rank_eq (H : Room h B U b) {w : V} (e : z+w = 1+B*w) :
    z = 1+b*w := by
  rw [H.base,add_mul,one_mul,← add_assoc] at e
  exact add_right_cancel e

lemma rank_next (H : Room h B U b) (p : Rank B b i z) : Rank B b (i+1) (z*B) := by
  obtain ⟨dz,w,_,e,j,hj,f⟩ := p
  have ez := rank_eq H e
  have ne : z*B+(z+w) = 1+B*(z+w) := by
    rw [mul_add,mul_comm z B,← add_assoc 1,add_comm 1 (B*z), add_assoc, e]
  have low : z+w ≤ z*B := by
    have d := rank_eq H ne
    exact (le_mul_of_pos_left H.bp).trans (le_add_self.trans_eq d.symm)
  refine ⟨dy_iff.mpr ((dy_iff.mp dz).mul (dy_iff.mp H.dy)), z+w, low, ne, w+j, ?_, ?_⟩
  · exact (add_le_add le_rfl hj).trans ((add_comm _ _).le.trans low)
  · calc
      z+w = 1+b*w+(b*j+i) := by rw [← f,ez]
      _ = b*(w+j)+(i+1) := by rw [mul_add]; ac_rfl

/-- Two distinct coded powers are separated by a factor of at least B. -/
lemma rank_gap (H : Room h B U b) (p : Rank B b i z) (q : Rank B b j r)
    (hi : i < j) (hj : j ≤ h) (le : z ≤ r) : z*B ≤ r := by
  obtain ⟨dz,w,_,e,m,_,em⟩ := p
  obtain ⟨dr,u,_,f,n,_,en⟩ := q
  have ez := rank_eq H e
  have er := rank_eq H f
  have nz : z ≠ r := by
    intro eq
    have wu := mul_left_cancel₀ H.bp.ne' (add_left_cancel (ez.symm.trans (eq.trans er)))
    have e' := congrArg (fun x => x % b) (em.symm.trans (wu.trans en))
    rw [mod_mul_add' _ _ H.bp,mod_mul_add' _ _ H.bp,mod_eq_self_of_lt
        (hi.trans (hj.trans_lt H.small)),mod_eq_self_of_lt (hj.trans_lt H.small)] at e'
    exact hi.ne e'
  obtain ⟨a,ha⟩ := (dy_iff.mp dz).dvd_of_le (dy_iff.mp dr) le
  have a1 : 1 < a := by
    by_contra! hh
    exact nz (le_antisymm le (ha.le.trans ((Arithmetic.mul_le_mul_left hh).trans_eq (mul_one z))))
  have g : 1+b*u = a+b*(w*a) := by
    calc
      1+b*u = z*a := er.symm.trans ha
      _ = a+b*(w*a) := by rw [ez,add_mul,one_mul,mul_assoc]
  have lt : w*a < u := by
    by_contra! hh
    exact (add_lt_add_of_lt_of_le a1 (Arithmetic.mul_le_mul_left hh)).ne g
  have ge : b*(w*a)+b ≤ b*u := by
    simpa [mul_add] using Arithmetic.mul_le_mul_left (a := b) (lt_iff_succ_le.mp lt)
  have ba : B ≤ a := by
    suffices B + b*(w*a) ≤ a + b*(w*a) from le_of_add_le_add_right this
    rw [← g,H.base,add_comm b,add_assoc,add_comm b (b*(w*a))]
    exact add_le_add_right ge _
  exact (Arithmetic.mul_le_mul_left ba).trans_eq ha.symm

/-- Simultaneously construct the least place at i and bound it by
every rank with index in [i,h]. The last rank is supplied as a hypothesis. -/
theorem places (H : Room h B U b) (hi : i ≤ h) :
    ∃ z ≤ U, Exponential (log B * i) z ∧ Rank B b i z ∧
      ∀ j ≤ h, i ≤ j → ∀ r ≤ U, Rank B b j r → z ≤ r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    obtain ⟨r,hu,hr⟩ := H.witness
    refine ⟨1,(pos_iff_one_le.mp hr.1.1).trans hu,by simp,
      ⟨dy_iff.mpr pow2_one,0,by simp,by simp,0,by simp,by simp⟩,?_⟩
    exact fun _ _ _ _ _ p => pos_iff_one_le.mp p.1.1
  case succ i ih =>
    intro hi
    have ihh := succ_le_iff_lt.mp hi
    obtain ⟨z,_,he,hz,lo⟩ := ih ihh.le
    have lower : ∀ j ≤ h, i+1 ≤ j → ∀ r ≤ U, Rank B b j r → z*B ≤ r := by
      intro j hj ij r ru pr
      have l := succ_le_iff_lt.mp ij
      exact rank_gap H hz pr l hj (lo j hj l.le r ru pr)
    obtain ⟨r,hu,hr⟩ := H.witness
    exact ⟨_,(lower h le_rfl hi r hu hr).trans hu,next_place he H.exp,rank_next H hz,lower⟩

theorem read_iff (H : Room h B U b) (hi : i ≤ h) (he : Exponential (log B*i) z)
    (hv : v < B) : Read B U b c i v ↔ c / z % B = v := by
  obtain ⟨w,wu,we,wr,lo⟩ := places H hi
  obtain rfl := he.uniq we
  constructor
  · rintro ⟨r,ru,⟨rr,least⟩,q,_,low,high⟩
    have eq := le_antisymm (lo i hi le_rfl r ru rr)
      (le_of_not_gt (fun h => least _ h wr))
    rw [eq,div_eq_of low high,mod_mul_add' _ _ H.dy.1,mod_eq_self_of_lt hv]
  · intro eq
    refine ⟨_,wu,⟨wr,?_⟩,c/z/B,(div_le _ _).trans (div_le _ _),?_⟩
    · intro r hr hrank
      exact (lo i hi le_rfl r (hr.le.trans wu) hrank).not_gt hr
    · rw [← eq,div_add_mod]
      exact ⟨mul_div_le _ _,lt_mul_div_succ _ he.range_pos⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
