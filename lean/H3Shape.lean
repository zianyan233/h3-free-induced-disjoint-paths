import H3Ports

/-! Ordinary, not induced, exclusion of H3 by the star-and-thread shape.
Each private four-edge thread has two near vertices and one middle vertex.
No assumptions are made about the length of cycles among the original sites. -/

namespace H3

variable {V : Type*}

def Branch (E : V → V → Prop) (v : V) := ∃ a b c, E v a ∧ E v b ∧ E v c ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c

structure Layered (E : V → V → Prop) where
  site : V → Prop
  near : V → Prop
  center : V → Prop
  symm : ∀ {x y}, E x y → E y x
  branch : ∀ {x}, Branch E x → site x
  first : ∀ {x y}, site x → E x y → ¬site y → near y
  one : ∀ {y x z}, near y → E y x → E y z → site x → site z → x = z
  skip : ∀ {y z}, near y → near z → ¬E y z
  leaves : ∀ {x y z}, site x → site y → site z → E x y → E y z → x ≠ z → center y
  stars : ∀ {x y}, center x → center y → ¬E x y

variable {E : V → V → Prop} {x y z w : V}

theorem Layered.inside (g : Layered E) (hx : g.site x) (hw : g.site w)
    (a : E x y) (b : E y z) (c : E z w) (n : x ≠ z) : g.site y := by
  by_contra nh
  have j := g.first hx a nh
  by_cases h : g.site z
  · exact n (g.one j (g.symm a) b hx h)
  · exact g.skip j (g.first hw (g.symm c) h) b

theorem Layered.no_three (g : Layered E) (hx : Branch E x) (hw : Branch E w)
    (a : E x y) (b : E y z) (c : E z w) (n : x ≠ z) (m : y ≠ w) : False := by
  have f := g.branch hx
  have h := g.branch hw
  have i := g.inside f h a b c n
  have j := g.inside h f (g.symm c) (g.symm b) (g.symm a) (Ne.symm m)
  exact g.stars (g.leaves f i j a b n) (g.leaves i j h b c m) b

/-- Seven required edges on eight distinct vertices. No nonedge constraints. -/
def HasH3 (E : V → V → Prop) := ∃ f : Fin 8 → V, Function.Injective f ∧
    E (f 0) (f 1) ∧ E (f 1) (f 2) ∧ E (f 2) (f 3) ∧ E (f 0) (f 4) ∧
    E (f 0) (f 5) ∧ E (f 3) (f 6) ∧ E (f 3) (f 7)

theorem Layered.no_H3 (g : Layered E) : ¬HasH3 E := by
  rintro ⟨f,inj,a,b,c,p,q,r,s⟩
  have n {i j : Fin 8} (h : i ≠ j) : f i ≠ f j := fun he => h (inj he)
  have h0 : Branch E (f 0) := ⟨_,_,_,a,p,q,n (by decide),n (by decide),n (by decide)⟩
  have h3 : Branch E (f 3) := ⟨_,_,_,g.symm c,r,s,n (by decide),n (by decide),n (by decide)⟩
  exact g.no_three h0 h3 a b c (n (by decide)) (n (by decide))


/-- At an interior vertex of a thread, if it is used it must use both
neighbors and they must have its color. Its non-use imposes no such condition. -/
def Inside (x y zc : C) : Prop := y ≠ C.z → x = y ∧ zc = y

theorem thread {a d i j k : C} (u : Inside a i j) (v : Inside i j k) (w : Inside j k d) :
    (i = C.z ∧ j = C.z ∧ k = C.z) ∨
    (i ≠ C.z ∧ a = i ∧ j = i ∧ k = i ∧ d = i) := by
  by_cases q : j = C.z
  · left
    exact ⟨by by_contra s; exact s ((u s).2.symm.trans q), q,
      by by_contra s; exact s ((w s).1.symm.trans q)⟩
  · right
    obtain ⟨a1,a2⟩ := v q
    have h : i ≠ C.z := by rwa [a1]
    have k' : k ≠ C.z := by rwa [a2]
    exact ⟨h,(u h).1,a1.symm,a2.trans a1.symm,((w k').2.trans a2).trans a1.symm⟩

end H3
