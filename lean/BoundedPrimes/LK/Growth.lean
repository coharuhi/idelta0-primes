import BoundedPrimes.LK.Tapes

/-! Composition of adjacent intervals and the growth invariant. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Relativized

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {h B U b L M A s t x y z u f g : V}
variable {P : V → V → V → Prop} {W : V → V → Prop}

theorem Change.join (p : Change s L t u x y) (q : Change (s+L) M t u f g) :
    Change s (L+M) t u (x+f) (y+g) := by
  have sm : s ≤ s+L := by simp
  have sn : s+L ≤ s+L+M := by simp
  unfold Change
  rw [← add_assoc]
  by_cases a : t < s
  · rw [p.2 (.inl a),q.2 (.inl (a.trans_le sm))]
    simp [a]
  by_cases d : t < s+L
  · rw [((p.1.resolve_left a).resolve_left d.not_ge),q.2 (.inl d),add_right_comm x u f]
    simp [a,(d.trans_le sn).not_ge]
  rw [p.2 (.inr (le_of_not_gt d))]
  by_cases e : t < s+L+M
  · rw [((q.1.resolve_left d).resolve_left e.not_ge),← add_assoc]
    simp [a,e.not_ge]
  rw [q.2 (.inr (le_of_not_gt e))]
  simp [le_of_not_gt e]

instance read_def₃ (B U b : V) : 𝚺ᴬ₀.DefinableRel₃ (Read B U b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Read
  definability

variable [Oracle V] [V↓[lang] ⊧* scheme]

instance grow_def (P : V → V → V → Prop) [level.DefinableRel₃ P] (h B U b L : V) :
    level.DefinableRel₃ (Grow P h B U b L) := by
  have : level.DefinableRel₃ (Read B U b) := inferInstance
  unfold Grow Tape AddRow
  definability

theorem grow [level.DefinableRel₃ P] (H : Room h B U b) (seg : Segment W P B L A)
    (fit : h*A < B) : Segment W (Grow P h B U b L) B (h*L) (h*A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have eqs (s t x y : V) (hx : x < B) (hy : y < B)
      (p : Grow P h B U b L s t x) (q : Grow P h B U b L s t y) : x = y := by
    have qdef : 𝚺ᴬ₀.DefinableRel₃ (fun _ a d : V => a = d) := by definability
    refine tape_compare (Q := fun _ a d => a = d) H seg rfl ?_ p q hx hy
    intro j _ a d f g e hf hg pf pg
    rw [e,(seg.fact _).2.2 _ _ hf _ hg pf pg]
  constructor
  · intro s
    refine ⟨fun t => ?_,?_,fun t x hx y hy => eqs s t x y hx hy⟩
    · obtain ⟨v,hv,p,_⟩ := tape_exists H seg fit s t
      exact ⟨v,hv,p⟩
    · intro t x hx p
      obtain ⟨v,hv,q,bd⟩ := tape_exists H seg fit s t
      rwa [eqs s t x v hx hv p q]
  · intro s x hx p
    have qdef : 𝚺ᴬ₀.DefinableRel₃ (fun _ a _ : V => a = 0) := by definability
    refine tape_compare (Q := fun _ a _ => a = 0) H seg rfl ?_ p p hx hx
    intro j _ a d f g e hf _ pf _
    rw [e,seg.initial _ _ hf pf,zero_add]
  · intro s t x hx y hy u hu p q w
    let Q := fun j a d => Change s (j*L) t u a d
    have qdef : 𝚺ᴬ₀.DefinableRel₃ Q := by
      unfold Q Change
      definability
    refine tape_compare (Q := Q) H seg ?_ ?_ p q hx hy
    · by_cases l : t < s
      · simp [Q,Change,l]
      · simp [Q,Change,le_of_not_gt l]
    · intro j _ a d f g ih hf hg pf pg
      unfold Q
      rw [add_mul,one_mul]
      exact Change.join ih (seg.next _ _ _ hf _ hg _ hu pf pg w)

end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
