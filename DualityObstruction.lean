import Std

/-!
# A determinant obstruction to untwisted categorical p-adic Langlands

Lean 4.19.0. Only the standard library is required.
Main theorems (search by name):

* EGH.Spherical.no_untwisted_five -- the single-prime test.
* EGH.Spherical.no_untwisted -- direct proof by eventual component vanishing.
* EGH.Spherical.no_supported_diagram -- a pro-Hom and projector proof.
* EGH.Ambient.no_ambient_five -- the conditional theorem at p = 5.
* EGH.Ambient.no_ambient_functor -- the conditional comparison theorem.
* EGH.Control.fails_duality -- a fully faithful supported example without duality.

The formal result is the obstruction given the stated data. The identifications
with the actual p-adic derived categories, crystalline determinant theorem,
and the geometric interpretation of the clauses are external. See README.md.
No assertion is made against Tate-twisted duality.
-/

/- 1. Core ------------------------------------------------------ -/
/-!
# Categories and the pro-to-constant calculation

We use the ordinary category obtained by passing to homotopy classes on the
geometric side. Composition is in diagram order: `C.comp f g` means g after f.
Only zero morphisms are needed, not addition of morphisms.
-/
namespace EGH

universe u v w x

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id (A : Obj) : Hom A A
  comp {A B D : Obj} : Hom A B → Hom B D → Hom A D
  zero (A B : Obj) : Hom A B
  id_comp {A B : Obj} (f : Hom A B) : comp (id A) f = f
  comp_id {A B : Obj} (f : Hom A B) : comp f (id B) = f
  assoc {A B D E : Obj} (f : Hom A B) (g : Hom B D) (h : Hom D E) :
    comp (comp f g) h = comp f (comp g h)
  comp_zero {A B D : Obj} (f : Hom A B) : comp f (zero B D) = zero A D
  zero_comp {A B D : Obj} (f : Hom B D) : comp (zero A B) f = zero A D

structure Iso (C : Cat) (A B : C.Obj) where
  hom : C.Hom A B
  inv : C.Hom B A
  hom_inv : C.comp hom inv = C.id A
  inv_hom : C.comp inv hom = C.id B

def Iso.trans {C : Cat} {A B D : C.Obj} (f : Iso C A B) (g : Iso C B D) :
    Iso C A D where
  hom := C.comp f.hom g.hom
  inv := C.comp g.inv f.inv
  hom_inv := by rw [C.assoc, ← C.assoc g.hom, g.hom_inv, C.id_comp, f.hom_inv]
  inv_hom := by rw [C.assoc, ← C.assoc f.inv, f.inv_hom, C.id_comp, g.inv_hom]

structure Functor (B : Cat.{u,v}) (C : Cat.{w,x}) where
  obj : B.Obj → C.Obj
  map {A D : B.Obj} : B.Hom A D → C.Hom (obj A) (obj D)
  map_id (A : B.Obj) : map (B.id A) = C.id (obj A)
  map_comp {A D E : B.Obj} (f : B.Hom A D) (g : B.Hom D E) :
    map (B.comp f g) = C.comp (map f) (map g)

namespace Functor
variable {B C : Cat} (F : Functor B C)

def Full : Prop := ∀ {A D : B.Obj} (g : C.Hom (F.obj A) (F.obj D)),
    ∃ f : B.Hom A D, F.map f = g

def Faithful : Prop := ∀ {A D : B.Obj} {f g : B.Hom A D}, F.map f = F.map g → f = g

def mapIso {A D : B.Obj} (e : Iso B A D) : Iso C (F.obj A) (F.obj D) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

/-- No zero-preservation assumption on F is needed. -/
theorem nontrivial (faith : F.Faithful) {M : B.Obj}
    (h : B.id M ≠ B.zero M M) : C.id (F.obj M) ≠ C.zero (F.obj M) (F.obj M) := by
  intro hz
  apply h
  apply faith
  rw [F.map_id]
  have z := C.id_comp (F.map (B.zero M M))
  rw [hz, C.zero_comp] at z
  exact hz.trans z
end Functor

/-- A contravariant endofunctor. A fixed shift may be included in it. -/
structure Contra (C : Cat) where
  obj : C.Obj → C.Obj
  map {A B : C.Obj} : C.Hom A B → C.Hom (obj B) (obj A)
  map_id (A : C.Obj) : map (C.id A) = C.id (obj A)
  map_comp {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) :
    map (C.comp f g) = C.comp (map g) (map f)

/-- Inverse tower. Level zero corresponds to coefficients modulo p. -/
structure Tower (C : Cat) where
  obj : Nat → C.Obj
  down {i j : Nat} : i ≤ j → C.Hom (obj j) (obj i)
  refl (i : Nat) : down (Nat.le_refl i) = C.id (obj i)
  trans {i j k : Nat} (h : i ≤ j) (g : j ≤ k) :
    C.comp (down g) (down h) = down (Nat.le_trans h g)

namespace Tower
variable {B C : Cat}

def image (P : Tower B) (F : Functor B C) : Tower C where
  obj i := F.obj (P.obj i)
  down h := F.map (P.down h)
  refl i := by rw [P.refl, F.map_id]
  trans h g := by rw [← F.map_comp, P.trans]

/-- Representatives for the filtered colimit of Hom(Pᵢ,Y). -/
structure AtLevel (P : Tower C) (Y : C.Obj) where
  i : Nat
  f : C.Hom (P.obj i) Y

variable (P : Tower C) {Y Z W : C.Obj}

def agrees (a b : P.AtLevel Y) : Prop :=
  ∃ k, ∃ ha : a.i ≤ k, ∃ hb : b.i ≤ k, C.comp (P.down ha) a.f = C.comp (P.down hb) b.f

private theorem later (a b : P.AtLevel Y) {k m : Nat}
    (ha : a.i ≤ k) (hb : b.i ≤ k) (hk : k ≤ m)
    (h : C.comp (P.down ha) a.f = C.comp (P.down hb) b.f) :
    C.comp (P.down (Nat.le_trans ha hk)) a.f = C.comp (P.down (Nat.le_trans hb hk)) b.f := by
  rw [← P.trans ha hk, ← P.trans hb hk, C.assoc, C.assoc, h]

def homSetoid (Y : C.Obj) : Setoid (P.AtLevel Y) where
  r := P.agrees
  iseqv := {
    refl := fun a => ⟨a.i, Nat.le_refl _, Nat.le_refl _, rfl⟩
    symm := by
      rintro a b ⟨k, ha, hb, h⟩
      exact ⟨k, hb, ha, h.symm⟩
    trans := by
      rintro a b c ⟨k, ha, hb, h⟩ ⟨l, hb', hc, h'⟩
      have hk := Nat.le_max_left k l
      have hl := Nat.le_max_right k l
      exact ⟨max k l, Nat.le_trans ha hk, Nat.le_trans hc hl,
        (P.later a b ha hb hk h).trans (P.later b c hb' hc hl h')⟩
  }

/-- The actual set-level pro-Hom from this tower to a constant target. -/
def Germ (Y : C.Obj) := Quotient (P.homSetoid Y)

def atStage (i : Nat) (f : C.Hom (P.obj i) Y) : P.Germ Y :=
  Quotient.mk (P.homSetoid Y) ⟨i, f⟩

def post (g : C.Hom Y Z) : P.Germ Y → P.Germ Z :=
  Quotient.lift (s := P.homSetoid Y) (fun a => P.atStage a.i (C.comp a.f g)) (by
    rintro a b ⟨k, ha, hb, h⟩
    apply Quotient.sound
    refine ⟨k, ha, hb, ?_⟩
    change C.comp (P.down ha) (C.comp a.f g) = C.comp (P.down hb) (C.comp b.f g)
    rw [← C.assoc, ← C.assoc, h])

theorem post_comp (g : C.Hom Y Z) (h : C.Hom Z W) (u : P.Germ Y) :
    P.post h (P.post g u) = P.post (C.comp g h) u := by
  refine Quotient.inductionOn (s := P.homSetoid Y) u ?_
  intro a
  change P.atStage a.i (C.comp (C.comp a.f g) h) = P.atStage a.i (C.comp a.f (C.comp g h))
  rw [C.assoc]

/-- Only one object at a time needs to be tested. This is the factorization
property of a pro-object represented by objects in the indicated subcategory,
and is insensitive to reindexing. -/
def Through (S : C.Obj → Prop) : Prop :=
  ∀ (Z : C.Obj) (u : P.Germ Z), ∃ Y, S Y ∧
    ∃ (v : P.Germ Y) (f : C.Hom Y Z), P.post f v = u

/-- An equality of pro-maps to level zero is an equality after a transition. -/
theorem at_zero (f g : C.Hom (P.obj 0) Y)
    (eq : P.atStage 0 f = P.atStage 0 g) :
    ∃ n, C.comp (P.down (Nat.zero_le n)) f = C.comp (P.down (Nat.zero_le n)) g := by
  have h : P.agrees (Y := Y) ⟨0,f⟩ ⟨0,g⟩ := Quotient.exact eq
  obtain ⟨k, _, _, h'⟩ := h
  exact ⟨k,h'⟩

/-- Cancellation is required only against endomorphisms of level zero. -/
def Cancellable : Prop := ∀ n (f g : C.Hom (P.obj 0) (P.obj 0)),
  C.comp (P.down (Nat.zero_le n)) f = C.comp (P.down (Nat.zero_le n)) g → f = g

end Tower
end EGH

/- 2. Pontryagin ------------------------------------------------------ -/
/-!
# The finite character dual of the trivial inducing module

We use the additive group of `Fin p` as the cyclic group ℤ/pℤ. For prime p this
models the additive group of the prime field. The computation works for every
positive p, including p = 5.

The link to Pontryagin duality is the following external identification.
A character from ℤ/pℤ to ℝ/ℤ takes values in the subgroup killed by p, identified
with ℤ/pℤ by sending the class of j to j/p modulo ℤ. For prime p the same formula
works in ℚₚ/ℤₚ. All maps out of a finite discrete domain are continuous. Here Lean
computes the additive characters after that identification. The identification
itself, the topology, and the dual of any infinite representation are outside
this module.
-/

namespace EGH

/-- Characters with values in the cyclic group of order p. -/
structure AdditiveCharacter (p : Nat) [NeZero p] where
  toFun : Fin p → Fin p
  map_zero : toFun 0 = 0
  map_add : ∀ y z, toFun (y + z) = toFun y + toFun z

namespace AdditiveCharacter

variable {p : Nat} [NeZero p]

instance : CoeFun (AdditiveCharacter p) (fun _ => Fin p → Fin p) := ⟨toFun⟩

@[ext] theorem ext {χ ψ : AdditiveCharacter p} (h : ∀ x, χ x = ψ x) : χ = ψ := by
  cases χ
  cases ψ
  congr
  exact funext h

-- Modular arithmetic needed for the pointwise operations and the pairing.
omit [NeZero p] in
private theorem add_swap (a b c d : Fin p) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  rw [Nat.add_assoc a.val, ← Nat.add_assoc b.val, Nat.add_comm b.val c.val,
      Nat.add_assoc c.val, ← Nat.add_assoc a.val]

omit [NeZero p] in
private theorem mul_add (x y z : Fin p) :
    x * (y + z) = x * y + x * z := by
  apply Fin.ext
  simp only [Fin.val_mul, Fin.val_add, Nat.mul_mod_mod, Nat.mul_add,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem mul_zero (x : Fin p) : x * 0 = 0 := by
  simp [Fin.ext_iff, Fin.val_mul]

private theorem mul_one (x : Fin p) : x * 1 = x := by
  cases p with
  | zero => exact Fin.elim0 x
  | succ _ => exact Fin.mul_one x

instance : Zero (AdditiveCharacter p) where
  zero := ⟨fun _ => 0, rfl, fun _ _ => (Fin.add_zero _).symm⟩

instance : Add (AdditiveCharacter p) where
  add χ ψ := {
    toFun := fun x => χ x + ψ x
    map_zero := by rw [χ.map_zero, ψ.map_zero, Fin.add_zero]
    map_add := by
      intro y z
      rw [χ.map_add, ψ.map_add, add_swap]
  }

/-- Scalar multiplication on characters is pointwise. -/
instance : HMul (Fin p) (AdditiveCharacter p) (AdditiveCharacter p) where
  hMul a χ := {
    toFun := fun x => a * χ x
    map_zero := by rw [χ.map_zero, mul_zero]
    map_add := by
      intro y z
      rw [χ.map_add, mul_add]
  }

@[simp] theorem zero_apply (x : Fin p) : (0 : AdditiveCharacter p) x = 0 := rfl

@[simp] theorem add_apply (χ ψ : AdditiveCharacter p) (x : Fin p) :
    (χ + ψ) x = χ x + ψ x := rfl

@[simp] theorem mul_apply (a : Fin p) (χ : AdditiveCharacter p) (x : Fin p) :
    (a * χ) x = a * χ x := rfl

/-- Pair x with y by multiplication modulo p. -/
def pair (x : Fin p) : AdditiveCharacter p :=
  ⟨fun y => x * y, mul_zero x, mul_add x⟩

@[simp] theorem pair_apply (x y : Fin p) : pair x y = x * y := rfl

@[simp] theorem pair_one (x : Fin p) : pair x 1 = x := mul_one x

private theorem ofNat_succ (n : Nat) :
    Fin.ofNat' p (n + 1) = Fin.ofNat' p n + 1 := by
  apply Fin.ext
  change (n + 1) % p = (n % p + 1 % p) % p
  exact Nat.add_mod n 1 p

/-- The generator 1 determines every additive character. -/
theorem determined_by_one (χ : AdditiveCharacter p) (y : Fin p) :
    χ y = χ 1 * y := by
  have h (n : Nat) : χ (Fin.ofNat' p n) = χ 1 * Fin.ofNat' p n := by
    induction n with
    | zero => rw [Fin.ofNat'_zero, χ.map_zero, mul_zero]
    | succ n ih => rw [ofNat_succ, χ.map_add, ih, mul_add, mul_one]
  simpa only [Fin.ofNat'_val_eq_self] using h y.val

theorem pair_eval (χ : AdditiveCharacter p) : pair (χ 1) = χ :=
  ext fun y => (χ.determined_by_one y).symm

theorem pair_zero : pair (0 : Fin p) = 0 := by
  apply ext
  intro y
  rw [pair_apply, Fin.mul_comm, mul_zero, zero_apply]

theorem pair_add (x y : Fin p) : pair (x + y) = pair x + pair y := by
  apply ext
  intro z
  change (x + y) * z = x * z + y * z
  rw [Fin.mul_comm, mul_add, Fin.mul_comm z, Fin.mul_comm z]

theorem pair_mul (a x : Fin p) : pair (a * x) = a * pair x :=
  ext fun y => Fin.mul_assoc a x y

end AdditiveCharacter

/-- A two-sided additive and scalar-preserving equivalence with the character dual. -/
structure FiniteDuality (p : Nat) [NeZero p] where
  toFun : Fin p → AdditiveCharacter p
  invFun : AdditiveCharacter p → Fin p
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ χ, toFun (invFun χ) = χ
  map_zero : toFun 0 = 0
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ a x : Fin p, toFun (a * x) = a * toFun x

/-- The inverse is evaluation at the chosen generator 1. -/
def finitePontryagin (p : Nat) [NeZero p] : FiniteDuality p where
  toFun := AdditiveCharacter.pair
  invFun χ := χ 1
  left_inv := AdditiveCharacter.pair_one
  right_inv := AdditiveCharacter.pair_eval
  map_zero := AdditiveCharacter.pair_zero
  map_add := AdditiveCharacter.pair_add
  map_mul := AdditiveCharacter.pair_mul

theorem finitePontryagin_five : Nonempty (FiniteDuality 5) := ⟨finitePontryagin 5⟩

section TrivialAction

variable {p : Nat} [NeZero p] {K : Type u}

/-- Every element, including each inverse, acts by the identity on the source. -/
def trivialInducingAction (_k : K) (x : Fin p) : Fin p := x

/-- Pullback of characters along the trivial action. Since the action is
constant in k, pulling back by k or by its inverse has the same effect. -/
def trivialDualAction (k : K) (χ : AdditiveCharacter p) : AdditiveCharacter p where
  toFun y := χ (trivialInducingAction k y)
  map_zero := χ.map_zero
  map_add := χ.map_add

theorem finitePontryagin_equivariant (k : K) (x : Fin p) :
    (finitePontryagin p).toFun (trivialInducingAction k x) =
      trivialDualAction k ((finitePontryagin p).toFun x) := rfl

end TrivialAction
end EGH

/- 3. Spherical ------------------------------------------------------ -/
/-!
# Concrete degree-zero source

For compact open K, the compact induction of a trivial finite coefficient
module is a direct sum over the discrete cosets G/K. We work uniformly with
any nonempty coset set I and permutation operators indexed by G. Only the
underlying permutations are needed. We do not assume the reduction maps
are epimorphisms in a derived category.
-/

namespace EGH

universe u v

/-- Precomposition on functions uses the backward permutation. -/
structure Permutations (G : Type v) (I : Type u) where
  back : G → I → I
  fwd : G → I → I
  cancel (g : G) (x : I) : fwd g (back g x) = x
  cancel' (g : G) (x : I) : back g (fwd g x) = x

structure FS (I : Type u) (R : Type) [Zero R] where
  val : I → R
  finite : ∃ l : List I, ∀ x, x ∉ l → val x = 0

namespace FS
variable {I : Type u} {G : Type v} {R S : Type} [Zero R] [Zero S]

@[ext] theorem ext {a b : FS I R} (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

instance : Zero (FS I R) where
  zero := ⟨fun _ => 0, [], fun _ _ => rfl⟩

def translate (π : Permutations G I) (g : G) (a : FS I R) : FS I R where
  val i := a.val (π.back g i)
  finite := by
    obtain ⟨l,hl⟩ := a.finite
    refine ⟨l.map (π.fwd g), fun x hx => hl _ (fun h => hx ?_)⟩
    exact List.mem_map.mpr ⟨π.back g x, h, π.cancel g x⟩

def map (f : R → S) (hf : f 0 = 0) (a : FS I R) : FS I S where
  val i := f (a.val i)
  finite := by
    obtain ⟨l,hl⟩ := a.finite
    exact ⟨l, fun x hx => (congrArg f (hl x hx)).trans hf⟩

def plus [Add R] (h : (0 : R) + 0 = 0) (a b : FS I R) : FS I R where
  val i := a.val i + b.val i
  finite := by
    obtain ⟨l,hl⟩ := a.finite
    obtain ⟨m,hm⟩ := b.finite
    refine ⟨l ++ m, fun x hx => ?_⟩
    rw [hl x (fun h' => hx (List.mem_append.mpr (.inl h'))),
        hm x (fun h' => hx (List.mem_append.mpr (.inr h'))), h]

noncomputable def delta (i : I) (v : R) : FS I R := by
  classical
  exact ⟨fun x => if x = i then v else 0, [i], by intro x hx; simp [show x ≠ i from fun h => hx (List.mem_singleton.mpr h)]⟩

theorem delta_at (i : I) (v : R) : (delta i v).val i = v := by
  classical
  simp [delta]
end FS

namespace Spherical
variable {G : Type v} {I : Type u} (π : Permutations G I)

/-- The final extra object is induction of the *dual coefficient module*. -/
inductive Level where
  | red (n : Nat)
  | chars

def q (p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => q p n * p

theorem q_eq (p n : Nat) : q p n = p^(n+1) := by
  induction n with
  | zero => simp [q]
  | succ n ih => rw [q, ih, Nat.pow_succ p (n+1)]

instance (p n : Nat) [NeZero p] : NeZero (q p n) :=
  ⟨Nat.ne_of_gt (by rw [q_eq]; exact Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)))⟩

variable (p : Nat) [NeZero p]

def coeff : Level → Type
  | .red n => Fin (q p n)
  | .chars => AdditiveCharacter p

instance (j : Level) : Zero (coeff p j) := by
  cases j with
  | red n => exact (inferInstance : Zero (Fin (q p n)))
  | chars => exact (inferInstance : Zero (AdditiveCharacter p))

instance (j : Level) : Add (coeff p j) := by
  cases j with
  | red n => exact (inferInstance : Add (Fin (q p n)))
  | chars => exact (inferInstance : Add (AdditiveCharacter p))

theorem zz (j : Level) : (0 : coeff p j) + 0 = 0 := by
  cases j with
  | red n => exact Fin.add_zero (0 : Fin (q p n))
  | chars =>
    change (0 : AdditiveCharacter p) + 0 = 0
    exact AdditiveCharacter.ext fun _ => Fin.add_zero (0 : Fin p)

abbrev V (I : Type u) (j : Level) := FS I (coeff p j)

/-- Degree-zero arrows on the listed permutation modules. -/
structure Intertwiner (a b : Level) where
  act : V p I a → V p I b
  zero : act 0 = 0
  add (x y) : act (FS.plus (zz p a) x y) = FS.plus (zz p b) (act x) (act y)
  equiv (g : G) (x) : act (FS.translate π g x) = FS.translate π g (act x)

@[ext] theorem intertwiner_ext {a b : Level} {f g : Intertwiner π p a b}
    (h : ∀ x, f.act x = g.act x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def identity (a : Level) : Intertwiner π p a a :=
  ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def null (a b : Level) : Intertwiner π p a b :=
  ⟨fun _ => 0, rfl, fun _ _ => FS.ext fun _ => (zz p b).symm,
    fun _ _ => FS.ext fun _ => rfl⟩

def compose {a b c : Level} (f : Intertwiner π p a b) (g : Intertwiner π p b c) :
    Intertwiner π p a c where
  act x := g.act (f.act x)
  zero := by rw [f.zero, g.zero]
  add x y := by rw [f.add, g.add]
  equiv k x := by rw [f.equiv, g.equiv]

def category : Cat where
  Obj := Level
  Hom := Intertwiner π p
  id := identity π p
  zero := null π p
  comp := compose π p
  id_comp _ := intertwiner_ext π p fun _ => rfl
  comp_id _ := intertwiner_ext π p fun _ => rfl
  assoc _ _ _ := intertwiner_ext π p fun _ => rfl
  comp_zero _ := intertwiner_ext π p fun _ => rfl
  zero_comp f := intertwiner_ext π p fun _ => f.zero

def induced {a b : Level} (f : coeff p a → coeff p b) (h0 : f 0 = 0)
    (hadd : ∀ x y, f (x+y) = f x + f y) : Intertwiner π p a b where
  act := FS.map f h0
  zero := FS.ext fun _ => h0
  add x y := FS.ext fun i => hadd (x.val i) (y.val i)
  equiv _ _ := FS.ext fun _ => rfl

/-- The tower uses ordinary reduction modulo qᵢ = p^(i+1). -/
def reduce (i j : Nat) (x : Fin (q p j)) : Fin (q p i) := Fin.ofNat' _ x.val

omit [NeZero p] in
theorem q_dvd {i j : Nat} (h : i ≤ j) : q p i ∣ q p j := by
  rw [q_eq, q_eq]
  exact Nat.pow_dvd_pow p (Nat.succ_le_succ h)

def reduction {i j : Nat} (h : i ≤ j) : Intertwiner π p (.red j) (.red i) :=
  induced π p (a := .red j) (b := .red i) (reduce p i j)
    (Fin.ext (Nat.zero_mod _)) (by
      intro x y
      apply Fin.ext
      change (x.val + y.val) % q p j % q p i =
        (x.val % q p i + y.val % q p i) % q p i
      rw [Nat.mod_mod_of_dvd _ (q_dvd p h), ← Nat.add_mod])

def tower : Tower (category π p) where
  obj n := Level.red n
  down h := reduction π p h
  refl i := by
    apply intertwiner_ext π p
    intro x
    exact FS.ext fun t => Fin.ext (Nat.mod_eq_of_lt (x.val t).isLt)
  trans := by
    intro i j k h g
    apply intertwiner_ext π p
    intro x
    exact FS.ext fun t => Fin.ext (Nat.mod_mod_of_dvd (x.val t).val (q_dvd p h))

/-- The section here is only set-theoretic, which suffices for cancellation.
No splitting in the representation category is assumed. -/
def raiseRep {i j : Nat} (h : i ≤ j) (x : Fin (q p i)) : Fin (q p j) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
    (q_dvd p h))⟩

theorem onto {i j : Nat} (h : i ≤ j) (x : V p I (.red i)) :
    ∃ y, (reduction π p h).act y = x := by
  refine ⟨FS.map (raiseRep p h) (Fin.ext rfl) x, ?_⟩
  exact FS.ext fun t => Fin.ext (Nat.mod_eq_of_lt (x.val t).isLt)

theorem cancel : (tower π p).Cancellable := by
  intro n f g h
  apply intertwiner_ext π p
  intro x
  obtain ⟨y, hy⟩ := onto π p (Nat.zero_le n) x
  rw [← hy]
  exact congrArg (fun u : Intertwiner π p (.red n) (.red 0) => u.act y) h

theorem nonzero (i : I) (hp : 5 ≤ p) :
    (category π p).id ((tower π p).obj 0) ≠
      (category π p).zero ((tower π p).obj 0) ((tower π p).obj 0) := by
  let v : Fin p := ⟨1, by omega⟩
  let x : V p I (.red 0) := FS.delta i v
  intro e
  have h := congrArg (fun f : Intertwiner π p (.red 0) (.red 0) => (f.act x).val i) e
  change (FS.delta i v).val i = (0 : Fin p) at h
  rw [FS.delta_at] at h
  have bad : (1 : Nat) = 0 := congrArg Fin.val h
  contradiction

/-- A pointwise pairing and evaluation at 1, on compactly supported functions. -/
def dualIso : Iso (category π p) ((tower π p).obj 0) Level.chars where
  hom := induced π p (a := .red 0) (b := .chars)
    (finitePontryagin p).toFun (finitePontryagin p).map_zero (finitePontryagin p).map_add
  inv := induced π p (a := .chars) (b := .red 0)
    (finitePontryagin p).invFun rfl (fun _ _ => rfl)
  hom_inv := intertwiner_ext π p fun x =>
    FS.ext fun i => (finitePontryagin p).left_inv (x.val i)
  inv_hom := intertwiner_ext π p fun x =>
    FS.ext fun i => (finitePontryagin p).right_inv (x.val i)
end Spherical
end EGH

/- 4. Scalars ------------------------------------------------------ -/
/-!
# Linearity over the inverse limit

An additive intertwiner automatically respects scalar multiplication by
a compatible family of residues modulo the powers of p. We prove this
because an unqualified claim of fullness for additive maps would require
care for an extension of ℤₚ.
-/

namespace EGH

universe u v
open Spherical

structure Adic (p : Nat) [NeZero p] where
  coord : (n : Nat) → Fin (q p n)
  compat {i j : Nat} (h : i ≤ j) : reduce p i j (coord j) = coord i

namespace Spherical

variable {p : Nat} [NeZero p] {I : Type u} {G : Type v} {π : Permutations G I}

def degree : Level → Nat
  | .red n => n
  | .chars => 0

def natTimes {j : Level} : Nat → V p I j → V p I j
  | 0, _ => 0
  | n+1, x => FS.plus (zz p j) (natTimes n x) x

private theorem fin_add_step {m : Nat} [NeZero m] (n : Nat) (x : Fin m) :
    Fin.ofNat' m n * x + x = Fin.ofNat' m (n+1) * x := by
  apply Fin.ext
  change (n % m * x.val % m + x.val) % m = ((n+1) % m * x.val) % m
  rw [Nat.mod_mul_mod, Nat.mod_add_mod, Nat.mod_mul_mod, Nat.succ_mul]

theorem natTimes_red {j : Nat} (n : Nat) (f : V p I (.red j)) (i : I) :
    (natTimes n f).val i = Fin.ofNat' (q p j) n * (show Fin (q p j) from f.val i) := by
  induction n with
  | zero =>
    apply Fin.ext
    change 0 = (0 % q p j * (f.val i).val) % q p j
    simp
  | succ n ih =>
    change (natTimes n f).val i + f.val i = _
    rw [ih]
    exact fin_add_step _ _

theorem natTimes_chars (n : Nat) (f : V p I .chars) (i : I) (x : Fin p) :
    AdditiveCharacter.toFun ((natTimes n f).val i) x =
      Fin.ofNat' p n * AdditiveCharacter.toFun (f.val i) x := by
  induction n with
  | zero =>
    apply Fin.ext
    change 0 = (0 % p * (AdditiveCharacter.toFun (f.val i) x).val) % p
    simp
  | succ n ih =>
    change AdditiveCharacter.toFun ((natTimes n f).val i) x +
      AdditiveCharacter.toFun (f.val i) x = _
    rw [ih]
    exact fin_add_step _ _

def scalar {j : Level} (z : Adic p) (f : V p I j) : V p I j :=
  natTimes (z.coord (degree j)).val f

theorem scalar_red {j : Nat} (z : Adic p) (f : V p I (.red j)) (i : I) :
    (scalar z f).val i = z.coord j * (show Fin (q p j) from f.val i) := by
  rw [scalar,natTimes_red,degree,Fin.ofNat'_val_eq_self]

theorem scalar_chars (z : Adic p) (f : V p I .chars) (i : I) (x : Fin p) :
    AdditiveCharacter.toFun ((scalar z f).val i) x =
      (show Fin p from z.coord 0) * AdditiveCharacter.toFun (f.val i) x := by
  rw [scalar,natTimes_chars,degree]
  exact congrArg (fun a : Fin p => a * AdditiveCharacter.toFun (f.val i) x)
    (Fin.ofNat'_val_eq_self (show Fin p from z.coord 0))

theorem scalar_higher {j : Level} (z : Adic p) (f : V p I j) (n : Nat)
    (h : degree j ≤ n) : scalar z f = natTimes (z.coord n).val f := by
  have he := z.compat h
  cases j with
  | red k =>
    apply FS.ext
    intro i
    rw [scalar_red, natTimes_red]
    exact congrArg (fun a => a * (show Fin (q p k) from f.val i)) he.symm
  | chars =>
    apply FS.ext
    intro i
    apply AdditiveCharacter.ext
    intro x
    rw [scalar_chars, natTimes_chars]
    exact congrArg (fun a : Fin p => a * AdditiveCharacter.toFun (f.val i) x) he.symm

theorem Intertwiner.linear {a b : Level} (g : Intertwiner π p a b)
    (z : Adic p) (x : V p I a) : g.act (scalar z x) = scalar z (g.act x) := by
  have NatLin (n : Nat) : g.act (natTimes n x) = natTimes n (g.act x) := by
    induction n with
    | zero => exact g.zero
    | succ n ih => rw [natTimes, g.add, ih, natTimes]
  rw [scalar_higher z x _ (Nat.le_max_left (degree a) (degree b)),
    scalar_higher z (g.act x) _ (Nat.le_max_right (degree a) (degree b))]
  exact NatLin _
end Spherical
end EGH

/- 5. FourthRoot ------------------------------------------------------ -/
/-!
# A compatible tame unit at 5

Construct a fourth root of unity in the inverse-limit model of ℤ₅, with
residual value 2. If x is an approximation to a root of x²+1, use
x' = x + (x² + 1). Since 1 + 2x is divisible by 5, the precision increases.
No local reciprocity theorem is used here.
-/
namespace EGH.FourthRoot
open Spherical

def lift : Nat → Nat
  | 0 => 2
  | n+1 => lift n + (lift n * lift n + 1)

private theorem step (x : Nat) :
    (x + (x*x+1)) * (x + (x*x+1)) + 1 =
    (x*x+1) * (1 + (x+x) + (x*x+1)) := by
  let z := x*x+1
  change (x+z)*(x+z)+1 = z*(1+(x+x)+z)
  rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add z x, Nat.mul_comm x z,
    Nat.mul_add z (1+(x+x)), Nat.mul_add z 1, Nat.mul_add z x, Nat.mul_one]
  unfold z
  omega

theorem approximates (n : Nat) :
    lift n % 5 = 2 ∧ q 5 n ∣ (lift n * lift n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h,d⟩ := ih
    have d5 : 5 ∣ lift n * lift n + 1 :=
      Nat.dvd_trans (q_dvd 5 (Nat.zero_le n)) d
    have hz := Nat.mod_eq_zero_of_dvd d5
    constructor
    · rw [lift, Nat.add_mod, hz, h]
    · rw [lift, step, q]
      apply Nat.mul_dvd_mul d
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hz, Nat.add_mod 1, Nat.add_mod (lift n),h]

theorem coherent {i j : Nat} (h : i ≤ j) : lift j % q 5 i = lift i % q 5 i := by
  induction h with
  | refl => rfl
  | step h ih =>
    have hd := Nat.dvd_trans (q_dvd 5 h) (approximates _).2
    rw [lift, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, ih]

/-- The inverse-limit model over 5. -/
abbrev Z5 := Adic 5

@[ext] theorem Z5.ext {x y : Z5} (h : ∀ n, x.coord n = y.coord n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

def u : Z5 where
  coord n := Fin.ofNat' _ (lift n)
  compat := by
    intro i j h
    exact Fin.ext ((Nat.mod_mod_of_dvd (lift j) (q_dvd 5 h)).trans (coherent h))

def unit : Z5 where
  coord n := Fin.ofNat' _ 1
  compat := by
    intro i j h
    exact Fin.ext (Nat.mod_mod_of_dvd 1 (q_dvd 5 h))

def prod (x y : Z5) : Z5 where
  coord n := x.coord n * y.coord n
  compat := by
    intro i j h
    change reduce 5 i j (x.coord j * y.coord j) = x.coord i * y.coord i
    rw [← x.compat h, ← y.compat h]
    apply Fin.ext
    change ((x.coord j).val * (y.coord j).val) % q 5 j % q 5 i =
      ((x.coord j).val % q 5 i * ((y.coord j).val % q 5 i)) % q 5 i
    rw [Nat.mod_mod_of_dvd _ (q_dvd 5 h), ← Nat.mul_mod]

private theorem fourth_mod (x m : Nat) (hd : m ∣ x*x+1) :
    x*x * (x*x) % m = 1 % m := by
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hh : (x*x * (x*x) + (x*x+1)) % m = 1 % m := by
    rw [← Nat.add_assoc, ← Nat.mul_succ,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_left _ _))]
    simp
  rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod] at hh
  exact hh

def inverse : Z5 := prod (prod u u) u

theorem fourth : prod (prod u u) (prod u u) = unit := by
  apply Z5.ext
  intro n
  apply Fin.ext
  change (((lift n % q 5 n * (lift n % q 5 n)) % q 5 n) *
    ((lift n % q 5 n * (lift n % q 5 n)) % q 5 n)) % q 5 n = 1 % q 5 n
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  exact fourth_mod _ _ (approximates n).2

theorem inverse_spec : prod inverse u = unit ∧ prod u inverse = unit := by
  constructor
  · rw [← fourth]
    apply Z5.ext
    intro n
    change (u.coord n * u.coord n * u.coord n) * u.coord n =
      (u.coord n * u.coord n) * (u.coord n * u.coord n)
    rw [Fin.mul_assoc (u.coord n * u.coord n)]
  · rw [← fourth]
    apply Z5.ext
    intro n
    change u.coord n * (u.coord n * u.coord n * u.coord n) =
      (u.coord n * u.coord n) * (u.coord n * u.coord n)
    rw [Fin.mul_comm (u.coord n) (_ * _ * _), Fin.mul_assoc (u.coord n * u.coord n)]

theorem labels : (u.coord 0).val = 2 ∧ (inverse.coord 0).val = 3 := by
  exact ⟨rfl, rfl⟩

theorem exact_order_four : prod (prod u u) (prod u u) = unit ∧ u ≠ unit ∧
    prod u u ≠ unit ∧ inverse ≠ unit := by
  refine ⟨fourth, ?_, ?_, ?_⟩
  · intro h
    have bad : (2 : Nat) = 1 := congrArg (fun z => (Adic.coord z 0).val) h
    contradiction
  · intro h
    have bad : (4 : Nat) = 1 := congrArg (fun z => (Adic.coord z 0).val) h
    contradiction
  · intro h
    have bad : (3 : Nat) = 1 := congrArg (fun z => (Adic.coord z 0).val) h
    contradiction

end EGH.FourthRoot

/- 6. Tame ------------------------------------------------------ -/
/-!
# Residual determinant labels on a tame element

The input is one tame element with residual cyclotomic value 2. A label is
represented by a natural number modulo p. The equation 2a = 1 says that the
determinant times the cyclotomic character is trivial on this element.
The existence of the element and the character identity are external inputs.
-/

namespace EGH

variable {p a b : Nat}

/-- For odd p, the inverse label has a canonical representative. -/
theorem tame_half (hp : 5 ≤ p) (hodd : p % 2 = 1) :
    (p + 1) / 2 < p ∧ (2 * ((p + 1) / 2)) % p = 1 := by
  constructor
  · omega
  · have h : 2 * ((p + 1) / 2) = 1 + p := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The labels differ even if a is not the least representative. -/
theorem tame_mod_ne_two (hp : 5 ≤ p) (ha : (2 * a) % p = 1) : a % p ≠ 2 := by
  intro h
  rw [← Nat.mul_mod_mod, h, Nat.mod_eq_of_lt (by omega)] at ha
  contradiction

theorem tame_ne_two (hp : 5 ≤ p) (ha : (2 * a) % p = 1) : a ≠ 2 := by
  intro h
  apply tame_mod_ne_two hp ha
  rw [h, Nat.mod_eq_of_lt (by omega)]

/-- Uniqueness of a multiplicative inverse modulo p needs no primality. -/
theorem mod_inverse_unique {x y z p : Nat} (hy : (x * y) % p = 1)
    (hz : (x * z) % p = 1) : y % p = z % p := by
  calc
    y % p = ((x * z) % p * y) % p := by rw [hz, Nat.one_mul]
    _ = ((x * y) % p * z) % p := by
      rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_right_comm]
    _ = z % p := by rw [hy, Nat.one_mul]

/-- Inverting the determinant sends the label a to 2. -/
theorem tame_inverse (hp : 5 ≤ p) (ha : (2 * a) % p = 1)
    (hb : (a * b) % p = 1) : b % p = 2 := by
  rw [Nat.mul_comm] at ha
  exact (mod_inverse_unique hb ha).trans (Nat.mod_eq_of_lt (by omega))

/-- Inverting 2 returns the original label. -/
theorem tame_inverse_back (ha : (2 * a) % p = 1)
    (hb : (2 * b) % p = 1) : b % p = a % p :=
  mod_inverse_unique hb ha

/-- Twisting the dual by the inverse cyclotomic character contributes
two factors of a in rank two. -/
theorem tame_twist (ha : (2 * a) % p = 1) : (2 * a * a) % p = a % p := by
  rw [← Nat.mod_mul_mod, ha, Nat.one_mul]

theorem tame5 : (2 * 3) % 5 = 1 ∧ (3 * 2) % 5 = 1 ∧
    (2 * 3 * 3) % 5 = 3 ∧ (3 : Nat) ≠ 2 := by
  decide

/-!
## Matrix calculation

Here the modulus is written n + 1 to give Lean a positive modulus by
construction. The coefficient type is Fin (n + 1) with its usual modular
arithmetic. We verify both the explicit cofactor formula and the determinant
identity for an arbitrary right inverse of the transpose.
-/

/-- A two-by-two matrix with entries modulo p, in row order. -/
structure TameMatrix (p : Nat) where
  a : Fin p
  b : Fin p
  c : Fin p
  d : Fin p

namespace TameMatrix

variable {n : Nat}
local notation "R" => Fin (n + 1)
local notation "M" => TameMatrix (n + 1)

def det (A : M) : R := A.a * A.d - A.b * A.c
def transpose (A : M) : M := ⟨A.a, A.c, A.b, A.d⟩
def scale (s : R) (A : M) : M := ⟨s * A.a, s * A.b, s * A.c, s * A.d⟩
def mul (A B : M) : M :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def identity : M := ⟨1, 0, 0, 1⟩
def cofactor (A : M) : M := ⟨A.d, 0 - A.c, 0 - A.b, A.a⟩
/-- This is the inverse transpose when s is an inverse of the determinant. -/
def invTranspose (A : M) (s : R) : M := A.cofactor.scale s

private theorem addComm (x y : R) : x + y = y + x := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Nat.add_comm]

private theorem addAssoc (x y z : R) : x + y + z = x + (y + z) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem mulAdd (x y z : R) : x * (y + z) = x * y + x * z := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_mul, Nat.mul_mod_mod, Nat.mul_add,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem addMul (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [Fin.mul_comm, mulAdd, Fin.mul_comm z x, Fin.mul_comm z y]

private theorem subEq (x y : R) : x - y = x + (0 - y) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.coe_sub, Fin.coe_sub, Fin.val_zero, Nat.add_zero (_ - y.val),
    Nat.add_mod_mod, Nat.add_comm x.val]

private theorem addNeg (x : R) : x + (0 - x) = 0 := by
  rw [← subEq, Fin.sub_self]

private theorem negUnique (x y : R) (h : x + y = 0) : 0 - x = y := by
  calc
    0 - x = (0 - x) + (x + y) := by rw [h, Fin.add_zero]
    _ = y := by rw [← addAssoc, addComm _ x, addNeg, Fin.zero_add]

private theorem mulNeg (x y : R) : x * (0 - y) = 0 - x * y := by
  symm
  apply negUnique
  rw [← mulAdd, addNeg, Fin.mul_zero]

private theorem negMul (x y : R) : (0 - x) * y = 0 - x * y := by
  rw [Fin.mul_comm, mulNeg, Fin.mul_comm y x]

private theorem mulSub (x y z : R) : x * (y - z) = x * y - x * z := by
  rw [subEq, mulAdd, mulNeg, ← subEq]

private theorem mulSwitch (x y z : R) : x * (y * z) = y * (x * z) := by
  rw [← Fin.mul_assoc, Fin.mul_comm x y, Fin.mul_assoc]

theorem det_scale (s : R) (A : M) : (A.scale s).det = s * (s * A.det) := by
  simp only [scale, det, mulSub, Fin.mul_assoc, mulSwitch A.a s, mulSwitch A.b s]

theorem det_cofactor (A : M) : A.cofactor.det = A.det := by
  simp only [det, cofactor, mulNeg, negMul]
  rw [negUnique _ (A.c * A.b) (by rw [addComm, addNeg]),
    Fin.mul_comm A.d A.a, Fin.mul_comm A.c A.b]

theorem det_invTranspose (A : M) (s : R) (h : s * A.det = 1) :
    (A.invTranspose s).det = s := by
  rw [invTranspose, det_scale, det_cofactor, h, Fin.mul_one]

private theorem mul_scale (s : R) (A B : M) :
    A.mul (B.scale s) = (A.mul B).scale s := by
  simp only [mul, scale, mulAdd, mulSwitch A.a s, mulSwitch A.b s,
    mulSwitch A.c s, mulSwitch A.d s]

private theorem scale_mul (s : R) (A B : M) :
    (A.scale s).mul B = (A.mul B).scale s := by
  simp only [mul, scale, mulAdd, Fin.mul_assoc]

theorem transpose_mul_cofactor (A : M) :
    A.transpose.mul A.cofactor = identity.scale A.det := by
  simp only [transpose, mul, cofactor, identity, scale, det, Fin.mul_one,
    Fin.mul_zero, mulNeg, subEq (A.a * A.d) (A.b * A.c)]
  rw [Fin.mul_comm A.c A.b, Fin.mul_comm A.c A.a, Fin.mul_comm A.d A.b,
    Fin.mul_comm A.d A.a, addComm (0 - _), addComm (0 - _), addNeg, addNeg]

theorem cofactor_mul_transpose (A : M) :
    A.cofactor.mul A.transpose = identity.scale A.det := by
  simp only [transpose, mul, cofactor, identity, scale, det, Fin.mul_one,
    Fin.mul_zero, negMul, subEq (A.a * A.d) (A.b * A.c)]
  rw [Fin.mul_comm A.c A.b, Fin.mul_comm A.c A.d, Fin.mul_comm A.b A.a,
    Fin.mul_comm A.d A.a, addComm (0 - _), addComm (0 - _), addNeg, addNeg]

private theorem scale_det_id (A : M) (s : R) (h : s * A.det = 1) :
    (identity.scale A.det).scale s = identity := by
  simp only [identity, scale, Fin.mul_one, Fin.mul_zero, h]

theorem transpose_mul_invTranspose (A : M) (s : R) (h : s * A.det = 1) :
    A.transpose.mul (A.invTranspose s) = identity := by
  rw [invTranspose, mul_scale, transpose_mul_cofactor, scale_det_id _ _ h]

theorem invTranspose_mul_transpose (A : M) (s : R) (h : s * A.det = 1) :
    (A.invTranspose s).mul A.transpose = identity := by
  rw [invTranspose, scale_mul, cofactor_mul_transpose, scale_det_id _ _ h]

private theorem addMiddle (x y z w : R) : x + y + (z + w) = x + z + (y + w) := by
  rw [addAssoc, ← addAssoc y, addComm y z, addAssoc, addAssoc]

theorem mul_assoc (A B C : M) : (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [mul, addMul, mulAdd, Fin.mul_assoc]
  congr 1 <;> apply addMiddle

theorem mul_identity (A : M) : A.mul identity = A := by
  simp only [mul, identity, Fin.mul_zero, Fin.mul_one, Fin.zero_add, Fin.add_zero]

theorem identity_mul (A : M) : identity.mul A = A := by
  simp only [mul, identity, Fin.zero_mul, Fin.one_mul, Fin.zero_add, Fin.add_zero]

/-- A right inverse of the transpose agrees with the cofactor formula. -/
theorem eq_invTranspose (A B : M) (s : R) (h : s * A.det = 1)
    (hB : A.transpose.mul B = identity) : B = A.invTranspose s := by
  calc
    B = ((A.invTranspose s).mul A.transpose).mul B := by
      rw [invTranspose_mul_transpose _ _ h, identity_mul]
    _ = A.invTranspose s := by rw [mul_assoc, hB, mul_identity]

private theorem subPair (x y z w : R) : x + y - (z + w) = (x - z) + (y - w) := by
  have h : 0 - (z + w) = (0 - z) + (0 - w) := by
    apply negUnique
    rw [addMiddle, addNeg, addNeg, Fin.zero_add]
  rw [subEq (x + y) _, h, addMiddle, ← subEq, ← subEq]

private theorem detLinear (a b e f g h j k : R) :
    (a * e + b * g) * k - (a * f + b * h) * j =
    a * (e * k - f * j) + b * (g * k - h * j) := by
  rw [addMul, addMul, subPair]
  simp only [mulSub, Fin.mul_assoc]

private theorem minor (e f c d g h : R) :
    e * (c * f + d * h) - f * (c * e + d * g) = d * (e * h - f * g) := by
  rw [Fin.mul_comm e _, Fin.mul_comm f _, detLinear,
    Fin.mul_comm f e, Fin.sub_self, Fin.mul_zero, Fin.zero_add,
    Fin.mul_comm h e, Fin.mul_comm g f]

/-- Expand the determinant along the first row and simplify both minors. -/
theorem det_mul (A B : M) : (A.mul B).det = A.det * B.det := by
  have h : B.c * (A.c * B.b + A.d * B.d) - B.d * (A.c * B.a + A.d * B.c) =
      0 - A.c * B.det := by
    symm
    apply negUnique
    unfold det
    rw [Fin.mul_comm B.c _, Fin.mul_comm B.d _, detLinear, Fin.mul_comm B.d B.c,
      Fin.sub_self, Fin.mul_zero, Fin.add_zero, ← mulAdd, ← subPair,
      addComm (B.a * B.d), Fin.sub_self, Fin.mul_zero]
  simp only [mul, det]
  rw [detLinear, minor, h, mulNeg, ← subEq]
  change A.a * (A.d * B.det) - A.b * (A.c * B.det) = A.det * B.det
  rw [Fin.mul_comm A.det B.det]
  unfold det
  rw [mulSub _ (A.a * A.d), Fin.mul_comm _ (A.a * A.d), Fin.mul_comm _ (A.b * A.c),
    Fin.mul_assoc A.a, Fin.mul_assoc A.b]

theorem det_transpose (A : M) : A.transpose.det = A.det := by
  simp only [transpose, det, Fin.mul_comm A.b A.c]

theorem det_identity : (identity : M).det = 1 := by
  simp only [identity, det, Fin.mul_one, Fin.mul_zero, subEq 1 0,
    Fin.sub_self, Fin.add_zero]

/-- The inverse determinant rule follows from the matrix equation alone. -/
theorem det_of_transpose_mul_eq_identity (A B : M)
    (hB : A.transpose.mul B = identity) : A.det * B.det = 1 := by
  rw [← det_transpose A, ← det_mul, hB, det_identity]

theorem det_mod_inverse (hp : 5 ≤ n + 1) (A B : M)
    (hB : A.transpose.mul B = identity) : (A.det.val * B.det.val) % (n + 1) = 1 := by
  rw [← Fin.val_mul, det_of_transpose_mul_eq_identity _ _ hB]
  change 1 % (n + 1) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- The ordinary dual and the twist, for any matrix with the required
determinant label and any inverse transpose. -/
theorem tame_labels (hp : 5 ≤ n + 1) (A B : M)
    (ha : (2 * A.det.val) % (n + 1) = 1) (hB : A.transpose.mul B = identity) :
    B.det.val = 2 ∧ A.det.val ≠ B.det.val ∧ (B.scale A.det).det = A.det := by
  have hb := tame_inverse hp ha (det_mod_inverse hp A B hB)
  rw [Nat.mod_eq_of_lt B.det.isLt] at hb
  refine ⟨hb, ?_, ?_⟩
  · rw [hb]
    exact tame_ne_two hp ha
  · rw [det_scale, det_of_transpose_mul_eq_identity _ _ hB, Fin.mul_one]

theorem tame5_labels (A B : TameMatrix 5) (ha : A.det = 3)
    (hB : A.transpose.mul B = identity) :
    B.det = 2 ∧ (B.scale 3).det = 3 := by
  have h : (2 * A.det.val) % 5 = 1 := by
    rw [ha]
    decide
  obtain ⟨hb, _, ht⟩ := tame_labels (by decide) A B h hB
  rw [ha] at ht
  exact ⟨Fin.ext hb, ht⟩

end TameMatrix
end EGH

/- 7. Obstruction ------------------------------------------------------ -/
/-!
# Integral support and the obstruction

We give two interfaces. One uses a factorization property for maps from
the completed object to constants. The other obtains it by a retract from
a diagram of objects on the required determinant components. The diagram
may have any small index type, not necessarily the natural numbers.
-/

namespace EGH

universe u v w x y z

/-- A diagram with arrows `j ⟶ i` in its indexing graph. Relations among
composites need not be recorded to compute this set-level colimit. -/
structure Diagram (C : Cat.{u,v}) where
  Index : Type w
  Arrow : Index → Index → Type x
  obj : Index → C.Obj
  down {j i : Index} : Arrow j i → C.Hom (obj j) (obj i)

namespace Diagram
variable {C : Cat} (Q : Diagram C)

structure Rep (Z : C.Obj) where
  i : Q.Index
  f : C.Hom (Q.obj i) Z

def Step {Z : C.Obj} (a b : Q.Rep Z) : Prop :=
  ∃ e : Q.Arrow b.i a.i, C.comp (Q.down e) a.f = b.f

/-- The quotient by transition relations, with equivalence closure built into Quot. -/
def Germ (Z : C.Obj) := Quot (Q.Step (Z := Z))

def stage {Z : C.Obj} (i : Q.Index) (f : C.Hom (Q.obj i) Z) : Q.Germ Z :=
  Quot.mk Q.Step ⟨i,f⟩

def post {Y Z : C.Obj} (g : C.Hom Y Z) : Q.Germ Y → Q.Germ Z :=
  Quot.lift (fun a : Q.Rep Y => Q.stage a.i (C.comp a.f g)) (by
    rintro a b ⟨e,h⟩
    apply Quot.sound
    refine ⟨e,?_⟩
    change C.comp (Q.down e) (C.comp a.f g) = C.comp b.f g
    rw [← C.assoc,h])

/-- A split surjection Hom(Q,−) → Hom(P,−), as supplied by a pro-isomorphism.
Only naturality of the forward map is needed. -/
structure RetractsTo (P : Tower C) where
  forward (Z : C.Obj) : Q.Germ Z → P.Germ Z
  backward (Z : C.Obj) : P.Germ Z → Q.Germ Z
  section_ (Z : C.Obj) (a : P.Germ Z) : forward Z (backward Z a) = a
  natural {Y Z : C.Obj} (g : C.Hom Y Z) (a : Q.Germ Y) :
    forward Z (Q.post g a) = P.post g (forward Y a)

theorem through {P : Tower C} (r : Q.RetractsTo P) {S : C.Obj → Prop}
    (stages : ∀ i, S (Q.obj i)) : P.Through S := by
  intro Z u
  have factor (a : Q.Germ Z) : ∃ Y, S Y ∧
      ∃ (v : P.Germ Y) (f : C.Hom Y Z), P.post f v = r.forward Z a := by
    refine Quot.inductionOn a ?_
    rintro ⟨i,f⟩
    refine ⟨Q.obj i, stages i, r.forward _ (Q.stage i (C.id _)), f, ?_⟩
    rw [← r.natural]
    change r.forward Z (Q.stage i (C.comp (C.id _) f)) = r.forward Z (Q.stage i f)
    rw [C.id_comp]
  exact r.section_ Z u ▸ factor (r.backward Z u)
end Diagram

/-- The clopen projectors at the tame determinant labels.
`e i X` denotes projection onto the part of X with label i modulo p. -/
structure Blocks (C : Cat) (p : Nat) where
  e : Nat → (X : C.Obj) → C.Hom X X
  periodic (i j : Nat) (X : C.Obj) : i % p = j % p → e i X = e j X
  natural (i : Nat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (e i X) f = C.comp f (e i Y)
  idem (i : Nat) (X : C.Obj) : C.comp (e i X) (e i X) = e i X
  disjoint (i j : Nat) (X : C.Obj) : i % p ≠ j % p →
    C.comp (e i X) (e j X) = C.zero X X

namespace Blocks
variable {B C : Cat} {p : Nat} (E : Blocks C p)

def On (i : Nat) (X : C.Obj) : Prop := E.e i X = C.id X

/-- Geometric ordinary-dual rule. Any shift is included in D. -/
def Inverts (D : Contra C) : Prop :=
  ∀ (i j : Nat), (i * j) % p = 1 → ∀ X, D.map (E.e i X) = E.e j (D.obj X)

theorem transport {i : Nat} {X Y : C.Obj} (e : Iso C X Y) (hy : E.On i Y) :
    E.On i X := by
  unfold On at *
  calc
    E.e i X = C.comp (E.e i X) (C.comp e.hom e.inv) := by rw [e.hom_inv,C.comp_id]
    _ = C.id X := by rw [← C.assoc, E.natural, hy, C.comp_id, e.hom_inv]

theorem post_eq {i : Nat} (P : Tower C) (s : P.Through (E.On i))
    (Z : C.Obj) (u : P.Germ Z) : P.post (E.e i Z) u = u := by
  obtain ⟨Y, hY, v, f, rfl⟩ := s Z u
  unfold On at hY
  rw [P.post_comp, ← E.natural, hY, C.id_comp]

/-- The central step. Fullness lifts a projector at the residual object.
Faithfulness and surjectivity in the source heart cancel a reduction.
We never cancel a reduction in the derived category. -/
theorem residual {i : Nat} (P : Tower B) (red : P.Cancellable)
    (F : Functor B C) (full : F.Full) (faith : F.Faithful)
    (s : (P.image F).Through (E.On i)) : E.On i (F.obj (P.obj 0)) := by
  let X := F.obj (P.obj 0)
  have germ : (P.image F).atStage 0 (E.e i X) =
      (P.image F).atStage 0 (C.id X) := by
    have hg := E.post_eq (P.image F) s X ((P.image F).atStage 0 (C.id X))
    change (P.image F).atStage 0 (C.comp (C.id X) (E.e i X)) = _ at hg
    exact (congrArg (fun f : C.Hom X X => (P.image F).atStage 0 f) (C.id_comp (E.e i X))).symm.trans hg
  obtain ⟨n,h⟩ := (P.image F).at_zero _ _ germ
  obtain ⟨lift,hl⟩ := full (A := P.obj 0) (D := P.obj 0) (E.e i X)
  have eq : lift = B.id (P.obj 0) := by
    apply red n
    apply faith
    rw [F.map_comp, F.map_comp, hl, F.map_id]
    exact h
  unfold On
  exact hl.symm.trans ((congrArg (fun f => F.map f) eq).trans (F.map_id _))

/-- A nonzero object on one component cannot be isomorphic to its
untwisted dual when the two labels are distinct. -/
theorem clash {D : Contra C} (inv : E.Inverts D) {i j : Nat}
    (inverse : (i*j) % p = 1) (sep : i % p ≠ j % p)
    {X : C.Obj} (h : E.On i X) (sd : Iso C X (D.obj X)) :
    C.id X = C.zero X X := by
  have hd : E.On j (D.obj X) := by
    unfold On at *
    rw [← inv i j inverse X, h, D.map_id]
  have h' := E.transport sd hd
  have hz := E.disjoint i j X sep
  unfold On at h h'
  rwa [h, h', C.id_comp] at hz

/-- General categorical implication, independent of a particular source. -/
theorem no_embedding (hp : 5 ≤ p) {a : Nat} (ha : (2*a) % p = 1)
    (P : Tower B) (red : P.Cancellable)
    (nz : B.id (P.obj 0) ≠ B.zero (P.obj 0) (P.obj 0))
    (F : Functor B C) (full : F.Full) (faith : F.Faithful)
    (s : (P.image F).Through (E.On a)) (D : Contra C) (inv : E.Inverts D)
    (sd : Iso C (F.obj (P.obj 0)) (D.obj (F.obj (P.obj 0)))) : False := by
  have hs := E.residual P red F full faith s
  have h₂ : (a*2) % p = 1 := by rw [Nat.mul_comm, ha]
  have sep : a % p ≠ 2 % p := by
    rw [Nat.mod_eq_of_lt (show 2 < p by omega)]
    exact tame_mod_ne_two hp ha
  exact F.nontrivial faith nz (E.clash inv h₂ sep hs sd)
end Blocks

end EGH

/- 8. Split ------------------------------------------------------ -/
/-!
# Realizing the projectors

Model the clopen decomposition by a product of categories. Each factor may
be different, and several indices may have the same tame label. We prove
the projector laws and the duality permutation, instead of requiring them
as additional assumptions in the product version of the main theorem.
-/

namespace EGH

universe u v w

structure Pieces (p : Nat) where
  Idx : Type u
  label : Idx → Nat
  part : Idx → Cat.{v,w}

namespace Pieces
variable {p : Nat} (L : Pieces p)

/-- Objects and morphisms are families on the clopen pieces. -/
def total : Cat where
  Obj := ∀ i, (L.part i).Obj
  Hom X Y := ∀ i, (L.part i).Hom (X i) (Y i)
  id X i := (L.part i).id (X i)
  comp f g i := (L.part i).comp (f i) (g i)
  zero X Y i := (L.part i).zero (X i) (Y i)
  id_comp f := funext fun i => (L.part i).id_comp (f i)
  comp_id f := funext fun i => (L.part i).comp_id (f i)
  assoc f g h := funext fun i => (L.part i).assoc (f i) (g i) (h i)
  comp_zero f := funext fun i => (L.part i).comp_zero (f i)
  zero_comp f := funext fun i => (L.part i).zero_comp (f i)

def projector (a : Nat) (X : L.total.Obj) : L.total.Hom X X :=
  fun i => if a % p = L.label i % p then (L.part i).id (X i)
           else (L.part i).zero (X i) (X i)

def blocks : Blocks L.total p where
  e := L.projector
  periodic a b X h := by
    funext i
    change L.projector a X i = L.projector b X i
    unfold projector
    rw [h]
  natural := by
    intro a X Y f
    funext i
    change (L.part i).comp (L.projector a X i) (f i) =
      (L.part i).comp (f i) (L.projector a Y i)
    unfold projector
    by_cases h : a % p = L.label i % p
    · rw [if_pos h, if_pos h, (L.part i).id_comp, (L.part i).comp_id]
    · rw [if_neg h, if_neg h, (L.part i).zero_comp, (L.part i).comp_zero]
  idem := by
    intro a X
    funext i
    change (L.part i).comp (L.projector a X i) (L.projector a X i) = L.projector a X i
    unfold projector
    by_cases h : a % p = L.label i % p
    · rw [if_pos h, (L.part i).id_comp]
    · rw [if_neg h, (L.part i).zero_comp]
  disjoint := by
    intro a b X hab
    funext i
    change (L.part i).comp (L.projector a X i) (L.projector b X i) =
      (L.part i).zero (X i) (X i)
    unfold projector
    by_cases h : a % p = L.label i % p
    · have hn : b % p ≠ L.label i % p := fun h' => hab (h.trans h'.symm)
      rw [if_neg hn, (L.part i).comp_zero]
    · rw [if_neg h, (L.part i).zero_comp]

/-- Vanishing on pieces on which the product ε·det is ramified at the
selected element. At that element the cyclotomic value is 2 modulo p. -/
def IntegralPart (X : L.total.Obj) : Prop :=
  ∀ i, (2 * L.label i) % p ≠ 1 → (L.part i).id (X i) = (L.part i).zero (X i) (X i)

theorem on_label {a : Nat} (ha : (2*a) % p = 1) {X : L.total.Obj}
    (h : L.IntegralPart X) : L.blocks.On a X := by
  unfold Blocks.On
  funext i
  change L.projector a X i = (L.part i).id (X i)
  unfold projector
  split
  · rfl
  · rename_i hn
    exact (h i (fun hi => hn (mod_inverse_unique ha hi))).symm

/-- Component dualities (with their shifts) need only be zero-preserving
contravariant functors. No exactness or biduality assumption is used. -/
structure OrdinaryDual where
  other : L.Idx → L.Idx
  inverse (i : L.Idx) : (L.label (other i) * L.label i) % p = 1
  obj (i : L.Idx) : (L.part (other i)).Obj → (L.part i).Obj
  map (i : L.Idx) {X Y : (L.part (other i)).Obj} :
    (L.part (other i)).Hom X Y → (L.part i).Hom (obj i Y) (obj i X)
  map_id (i : L.Idx) (X : (L.part (other i)).Obj) :
    map i ((L.part (other i)).id X) = (L.part i).id (obj i X)
  map_zero (i : L.Idx) (X : (L.part (other i)).Obj) :
    map i ((L.part (other i)).zero X X) = (L.part i).zero (obj i X) (obj i X)
  map_comp (i : L.Idx) {X Y Z : (L.part (other i)).Obj}
    (f : (L.part (other i)).Hom X Y) (g : (L.part (other i)).Hom Y Z) :
    map i ((L.part (other i)).comp f g) = (L.part i).comp (map i g) (map i f)

namespace OrdinaryDual
variable {L} (D : L.OrdinaryDual)

def totalDual : Contra L.total where
  obj X i := D.obj i (X (D.other i))
  map f i := D.map i (f (D.other i))
  map_id X := funext fun i => D.map_id i (X (D.other i))
  map_comp f g := funext fun i => D.map_comp i (f (D.other i)) (g (D.other i))

private theorem label_match {a b : Nat} (hab : (a*b) % p = 1) (i : L.Idx) :
    a % p = L.label (D.other i) % p ↔ b % p = L.label i % p := by
  constructor
  · intro ha
    apply mod_inverse_unique hab
    rw [← Nat.mod_mul_mod, ha, Nat.mod_mul_mod, D.inverse]
  · intro hb
    rw [Nat.mul_comm] at hab
    apply mod_inverse_unique hab
    rw [← Nat.mod_mul_mod, hb, Nat.mod_mul_mod, Nat.mul_comm, D.inverse]

theorem inverts : L.blocks.Inverts D.totalDual := by
  intro a b hab X
  funext i
  change D.map i (L.projector a X (D.other i)) = L.projector b (D.totalDual.obj X) i
  unfold projector
  by_cases hb : b % p = L.label i % p
  · rw [if_pos ((D.label_match hab i).mpr hb), if_pos hb]
    exact D.map_id i _
  · rw [if_neg (mt (D.label_match hab i).mp hb), if_neg hb]
    exact D.map_zero i _
end OrdinaryDual
end Pieces
end EGH

/- 9. MainProof ------------------------------------------------------ -/
/-!
# Incompatibility on the spherical test subcategory

The objects in this file are concrete permutation modules and an arbitrary
product of ordinary categories with zeros, modeling the clopen decomposition.
The words "duality" and "integral support" below refer to the restrictions
explained in the accompanying mathematical note. They are not definitions
of the full derived Langlands conjecture.
-/
namespace EGH
universe u v w x y z t

/-- Highest weight in rank two, using the convention of EGH §2.3. -/
def highestWeight (a b : Int) : Int × Int := (-b, 1-a)

theorem trivial_weight : highestWeight 1 0 = (0,0) := by decide

def Iso.symm {C : Cat} {A B : C.Obj} (f : Iso C A B) : Iso C B A :=
  ⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩

namespace Functor
variable {B C : Cat} {F : Functor B C}

/-- For a map between objects in the full image, equality after
precomposition with a transition can be tested in the source heart. -/
theorem cancel_in_image (full : F.Full) (faith : F.Faithful)
    (P : Tower B) (red : P.Cancellable) (n : Nat)
    (a b : C.Hom (F.obj (P.obj 0)) (F.obj (P.obj 0)))
    (eq : C.comp (F.map (P.down (Nat.zero_le n))) a =
          C.comp (F.map (P.down (Nat.zero_le n))) b) : a = b := by
  obtain ⟨f,rfl⟩ := full (A := P.obj 0) (D := P.obj 0) a
  obtain ⟨g,rfl⟩ := full (A := P.obj 0) (D := P.obj 0) b
  have h : f = g := by
    apply red n
    apply faith
    rw [F.map_comp, F.map_comp]
    exact eq
  rw [h]
end Functor

namespace Pieces
variable {p : Nat} (L : Pieces p)

/-- The restriction to each disallowed clopen is zero as a pro-object.
This asks for eventual zero transitions, not zero at every finite level. -/
def Integral (S : Tower L.total) : Prop :=
  ∀ i, (2 * L.label i) % p ≠ 1 → ∀ n, ∃ m, ∃ h : n ≤ m,
    S.down h i = (L.part i).zero (S.obj m i) (S.obj n i)

/-- A pro-object coming from a diagram of supported objects satisfies
the weaker integral vanishing condition. -/
theorem integral_of_diagram {S : Tower L.total} (Q : Diagram L.total)
    (r : Q.RetractsTo S) (ok : ∀ j, L.IntegralPart (Q.obj j)) : L.Integral S := by
  intro i bad n
  obtain ⟨Y,hY,v,f,hf⟩ := Q.through r ok (S.obj n) (S.atStage n (L.total.id _))
  revert hf
  refine Quotient.inductionOn (s := S.homSetoid Y) v ?_
  rintro ⟨j,g⟩ eq
  have eq' : S.agrees (Y := S.obj n) ⟨j,L.total.comp g f⟩ ⟨n,L.total.id _⟩ :=
    Quotient.exact eq
  obtain ⟨m,hj,hn,h⟩ := eq'
  refine ⟨m, hn, ?_⟩
  have hy := hY i bad
  have gi : g i = (L.part i).zero (S.obj j i) (Y i) := by
    rw [← (L.part i).comp_id (g i), hy, (L.part i).comp_zero]
  have hh := congrFun h i
  change (L.part i).comp (S.down hj i) ((L.part i).comp (g i) (f i)) =
    (L.part i).comp (S.down hn i) ((L.part i).id _) at hh
  rw [gi, (L.part i).zero_comp, (L.part i).comp_zero, (L.part i).comp_id] at hh
  exact hh.symm

/-- Lift the single-piece projector through fullness, then cancel. -/
theorem integral_residual {B : Cat} (P : Tower B) (red : P.Cancellable)
    (F : Functor B L.total) (full : F.Full) (faith : F.Faithful)
    (hs : L.Integral (P.image F)) : L.IntegralPart (F.obj (P.obj 0)) := by
  intro i bad
  obtain ⟨m,h,hm⟩ := hs i bad 0
  let X := F.obj (P.obj 0)
  let R := F.map (P.down h)
  -- Repeated labels could have different vanishing stages. Instead use
  -- the projector to this single component, independent of its label.
  classical
  let c : L.total.Hom X X := fun j => if j = i then (L.part j).id (X j)
      else (L.part j).zero (X j) (X j)
  have he : L.total.comp R c = L.total.comp R (L.total.zero X X) := by
    funext j
    change (L.part j).comp (R j) (c j) =
      (L.part j).comp (R j) ((L.part j).zero _ _)
    by_cases hji : j = i
    · subst j
      have hz : R i = (L.part i).zero _ _ := hm
      rw [hz, (L.part i).zero_comp, (L.part i).zero_comp]
    · unfold c
      rw [if_neg hji]
  have hz := Functor.cancel_in_image full faith P red m c (L.total.zero X X) he
  have hh := congrFun hz i
  change c i = (L.part i).zero (X i) (X i) at hh
  unfold c at hh
  rwa [if_pos rfl] at hh

/-- If X and its ordinary dual are isomorphic and X is supported in the
crystalline pieces, then each component of X is zero. -/
theorem vanishing (hp : 5 ≤ p) (D : L.OrdinaryDual) (X : L.total.Obj)
    (ok : L.IntegralPart X) (s : Iso L.total X (D.totalDual.obj X)) :
    L.total.id X = L.total.zero X X := by
  funext i
  by_cases hi : (2 * L.label i) % p = 1
  · have bad : (2 * L.label (D.other i)) % p ≠ 1 := by
      intro h
      have inv := D.inverse i
      have hi' : L.label i % p = 2 := tame_inverse hp h inv
      exact tame_mod_ne_two hp hi hi'
    have hd := D.map_id i (X (D.other i))
    rw [ok _ bad, D.map_zero] at hd
    have hz : (L.part i).id ((D.totalDual.obj X) i) =
        (L.part i).zero ((D.totalDual.obj X) i) ((D.totalDual.obj X) i) := hd.symm
    have hs := congrFun s.hom_inv i
    change (L.part i).comp (s.hom i) (s.inv i) = (L.part i).id (X i) at hs
    change (L.part i).id (X i) = (L.part i).zero (X i) (X i)
    rw [← hs, ← (L.part i).comp_id (s.hom i), hz, (L.part i).comp_zero,
        (L.part i).zero_comp]
  · exact ok i hi
end Pieces

namespace Spherical
variable {G : Type u} {I : Type v} (π : Permutations G I) (p : Nat) [NeZero p]
  (L : Pieces p) (D : L.OrdinaryDual)

/-- The datum at the single source object that compatibility with duality
would supply, using (6.1.7) to identify its derived dual with induction
of the character dual. It does not assert that the two sides are zero. -/
def DualityAtM (F : Functor (category π p) L.total) : Prop :=
  Nonempty (Iso L.total (F.obj Level.chars)
    (D.totalDual.obj (F.obj (Level.red 0))))

/-- The restricted fragment to which the argument applies. -/
def Candidate : Prop :=
  ∃ F : Functor (category π p) L.total,
    F.Full ∧ F.Faithful ∧ DualityAtM π p L D F ∧ L.Integral ((tower π p).image F)

/-- The primary theorem. All source objects, morphisms and transitions in
this fragment have been constructed, including the residual duality pairing. -/
theorem no_untwisted (i : I) (hp : 5 ≤ p) : ¬ Candidate π p L D := by
  rintro ⟨F,full,faith,⟨d⟩,support⟩
  have self := (F.mapIso (dualIso π p)).trans d
  have ok := L.integral_residual (tower π p) (cancel π p) F full faith support
  exact F.nontrivial faith (nonzero π p i hp) (L.vanishing hp D _ ok self)

/-- Explicit prime and coefficient specialization used in the tribute. -/
theorem no_untwisted_five (pieces : Pieces 5) (dual : pieces.OrdinaryDual) (i : I) :
    ¬ Candidate π 5 pieces dual :=
  no_untwisted π 5 pieces dual i (by decide)

/-- A second proof from a supported pro-presentation, via natural
projectors and the filtered colimit of Hom to constant objects. -/
theorem no_supported_diagram (i : I) (hp : 5 ≤ p) (odd : p % 2 = 1)
    (F : Functor (category π p) L.total) (full : F.Full) (faith : F.Faithful)
    (dual : DualityAtM π p L D F)
    (Q : Diagram L.total) (r : Q.RetractsTo ((tower π p).image F))
    (ok : ∀ j, L.IntegralPart (Q.obj j)) : False := by
  obtain ⟨d⟩ := dual
  have ha := (tame_half hp odd).2
  exact L.blocks.no_embedding hp ha (tower π p) (cancel π p) (nonzero π p i hp)
    F full faith (Q.through r (fun j => L.on_label ha (ok j)))
    D.totalDual D.inverts ((F.mapIso (dualIso π p)).trans d)
end Spherical
end EGH

/- 10. Ambient ------------------------------------------------------ -/
/-!
# From a larger category to the spherical test

This layer distinguishes external arithmetic and geometric identifications
from the two proposed properties of a functor. It needs no particular model
of a derived category. We use degree-zero maps in its homotopy category.
-/

namespace EGH

universe u v w x y z a b

/-- Algebraic data used to form G/K. Openness and compactness are only
needed for identifying the resulting functions with compact induction. -/
structure GroupPair (G : Type u) where
  mul : G → G → G
  inv : G → G
  unit : G
  assoc (x y z) : mul (mul x y) z = mul x (mul y z)
  unit_mul (x) : mul unit x = x
  mul_unit (x) : mul x unit = x
  inv_mul (x) : mul (inv x) x = unit
  mul_inv (x) : mul x (inv x) = unit
  K : G → Prop
  unit_mem : K unit
  mul_mem {x y} : K x → K y → K (mul x y)
  inv_mem {x} : K x → K (inv x)

namespace GroupPair
variable {G : Type u} (H : GroupPair G)

def sameCoset (x y : G) : Prop := ∃ k, H.K k ∧ y = H.mul x k

theorem coset_equivalence : Equivalence H.sameCoset where
  refl x := ⟨H.unit, H.unit_mem, (H.mul_unit x).symm⟩
  symm := by
    rintro x _ ⟨k,hk,rfl⟩
    refine ⟨H.inv k,H.inv_mem hk,?_⟩
    rw [H.assoc, H.mul_inv, H.mul_unit]
  trans := by
    rintro x _ _ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    exact ⟨H.mul k l, H.mul_mem hk hl, H.assoc _ _ _⟩

def Coset := Quot H.sameCoset

def base : H.Coset := Quot.mk H.sameCoset H.unit

def left (g : G) : H.Coset → H.Coset :=
  Quot.lift (fun x => Quot.mk H.sameCoset (H.mul g x)) (by
    rintro x _ ⟨k,hk,rfl⟩
    exact Quot.sound (r := H.sameCoset) ⟨k,hk,(H.assoc _ _ _).symm⟩)

theorem left_left (g h : G) (q : H.Coset) :
    H.left g (H.left h q) = H.left (H.mul g h) q := by
  refine Quot.inductionOn q ?_
  intro x
  exact congrArg (Quot.mk H.sameCoset) (H.assoc g h x).symm

theorem left_unit (q : H.Coset) : H.left H.unit q = q := by
  refine Quot.inductionOn q ?_
  intro x
  exact congrArg (Quot.mk H.sameCoset) (H.unit_mul x)

def permutations : Permutations G H.Coset where
  back g := H.left (H.inv g)
  fwd := H.left
  cancel g q := by rw [H.left_left, H.mul_inv, H.left_unit]
  cancel' g q := by rw [H.left_left, H.inv_mul, H.left_unit]
end GroupPair

namespace Functor
variable {B C D : Cat} (F : Functor B C) (A : Functor C D)

def thenF : Functor B D where
  obj X := A.obj (F.obj X)
  map f := A.map (F.map f)
  map_id X := by rw [F.map_id, A.map_id]
  map_comp f g := by rw [F.map_comp, A.map_comp]

theorem full_thenF (f : F.Full) (a : A.Full) : (F.thenF A).Full := by
  intro X Y t
  obtain ⟨g,hg⟩ := a (A := F.obj X) (D := F.obj Y) t
  obtain ⟨h,hh⟩ := f (A := X) (D := Y) g
  exact ⟨h,(congrArg (fun u => A.map u) hh).trans hg⟩

theorem faithful_thenF (f : F.Faithful) (a : A.Faithful) : (F.thenF A).Faithful := by
  intro X Y g h e
  exact f (a (f := F.map g) (g := F.map h) e)
end Functor

namespace Ambient
variable {G : Type u} (H : GroupPair G) (p : Nat) [NeZero p]
  (B : Cat.{v,w}) (J : Functor (Spherical.category H.permutations p) B)
  (Ds : Contra B) (L : Pieces.{x,y,z} p) (Dt : L.OrdinaryDual)
  (crys : L.Idx → Prop)

/-- Restriction of the source formula (6.1.7). The shift is part of Ds. -/
def SourceFormula : Prop :=
  Nonempty (Iso B (Ds.obj (J.obj (.red 0))) (J.obj .chars))

/-- The part of the crystalline determinant theorem at a single tame
element with residual cyclotomic value 2. -/
def DetInput : Prop :=
  ∀ i, crys i → (2 * L.label i) % p = 1

/-- Objectwise consequence of (6.1.16). Dt includes the spectral shift. -/
def Compatible (A : Functor B L.total) : Prop :=
  ∀ X, Nonempty (Iso L.total (A.obj (Ds.obj X)) (Dt.totalDual.obj (A.obj X)))

/-- Only clopen vanishing is used from the integral support clause. A
presentation is allowed to change the indexing category completely. -/
def Supported (A : Functor B L.total) : Prop :=
  ∃ Q : Diagram.{max x y,max x z,a,b} L.total,
    Nonempty (Q.RetractsTo ((Spherical.tower H.permutations p).image (J.thenF A))) ∧
    ∀ (j : Q.Index) (i : L.Idx), ¬ crys i →
      (L.part i).id (Q.obj j i) = (L.part i).zero (Q.obj j i) (Q.obj j i)

/-- No ambient functor can have both restricted properties given the
external source identification and determinant input. The use of the
word 'ambient' does not instantiate B or the pieces with p-adic categories. -/
theorem no_ambient_functor (hp : 5 ≤ p) (jf : J.Full) (ji : J.Faithful)
    (src : SourceFormula H p B J Ds) (det : DetInput p L crys) :
    ¬ ∃ A : Functor B L.total,
      A.Full ∧ A.Faithful ∧ Compatible p B Ds L Dt A ∧ Supported H p B J L crys A := by
  rintro ⟨A,af,ai,du,Q,⟨r⟩,qs⟩
  obtain ⟨s⟩ := src
  obtain ⟨d⟩ := du (J.obj (.red 0))
  have support := L.integral_of_diagram Q r (fun j i bad =>
    qs j i (fun hi => bad (det i hi)))
  apply Spherical.no_untwisted H.permutations p L Dt H.base hp
  exact ⟨J.thenF A, J.full_thenF A jf af, J.faithful_thenF A ji ai,
    ⟨(A.mapIso s.symm).trans d⟩, support⟩
end Ambient
end EGH

/- 11. Specific ------------------------------------------------------ -/
/-!
# Specializing the ambient implication at 5

The unit u and its inverse were constructed above. The remaining arithmetic
hypothesis says which pieces meet the crystalline locus at this tame element.
-/
namespace EGH.Ambient

universe u v w x y z

theorem no_ambient_five {G : Type u} (H : GroupPair G)
    (B : Cat.{v,w}) (J : Functor (Spherical.category H.permutations 5) B)
    (Ds : Contra B) (L : Pieces.{x,y,z} 5) (Dt : L.OrdinaryDual)
    (crys : L.Idx → Prop) (jf : J.Full) (ji : J.Faithful)
    (src : SourceFormula H 5 B J Ds)
    (det : ∀ i, crys i → L.label i % 5 = (FourthRoot.inverse.coord 0).val) :
    ¬ ∃ A : Functor B L.total,
      A.Full ∧ A.Faithful ∧ Compatible 5 B Ds L Dt A ∧ Supported H 5 B J L crys A := by
  apply no_ambient_functor H 5 B J Ds L Dt crys (by decide) jf ji src
  intro i hi
  rw [← Nat.mul_mod_mod,det i hi,FourthRoot.labels.2]

end EGH.Ambient

/- 12. Control ------------------------------------------------------ -/
/-!
# A consistency check with one requirement removed

For every category with zero arrows we construct a fully faithful embedding
in the first of two components, after adjoining a zero object. The ordinary
duality exchanges the two components. With labels 3 and 2 modulo 5 this
satisfies the support requirement for any tower. Thus a contradiction
cannot come just from supposing full faithfulness and support.
-/
namespace EGH.Control

universe u v
variable (C : Cat.{u,v})

def hom : Option C.Obj → Option C.Obj → Type v
  | some a, some b => C.Hom a b
  | _, _ => PUnit

def ident : (a : Option C.Obj) → hom C a a
  | some a => C.id a
  | none => PUnit.unit

def null : (a b : Option C.Obj) → hom C a b
  | some a, some b => C.zero a b
  | none, _ => PUnit.unit
  | some _, none => PUnit.unit

def compose : {a b c : Option C.Obj} → hom C a b → hom C b c → hom C a c
  | some _, some _, some _, f, g => C.comp f g
  | some a, none, some c, _, _ => C.zero a c
  | none, _, _, _, _ => PUnit.unit
  | some _, _, none, _, _ => PUnit.unit

def withZero : Cat where
  Obj := Option C.Obj
  Hom := hom C
  id := ident C
  zero := null C
  comp := compose C
  id_comp := by
    intro a b f
    cases a <;> cases b <;> first | rfl | exact C.id_comp _
  comp_id := by
    intro a b f
    cases a <;> cases b <;> first | rfl | exact C.comp_id _
  assoc := by
    intro a b c d f g h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact C.assoc _ _ _ | exact C.zero_comp _ | exact (C.comp_zero _).symm
  comp_zero := by
    intro a b c f
    cases a <;> cases b <;> cases c <;> first | rfl | exact C.comp_zero _
  zero_comp := by
    intro a b c f
    cases a <;> cases b <;> cases c <;> first | rfl | exact C.zero_comp _

def opposite : Cat where
  Obj := C.Obj
  Hom A B := C.Hom B A
  id := C.id
  comp f g := C.comp g f
  zero A B := C.zero B A
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := (C.assoc h g f).symm
  zero_comp f := C.comp_zero f
  comp_zero f := C.zero_comp f

def pair : Pieces 5 where
  Idx := Bool
  label i := if i then 3 else 2
  part i := if i then withZero C else opposite (withZero C)

def swap : (pair C).OrdinaryDual where
  other i := !(i : Bool)
  inverse i := by
    change Bool at i
    cases i
    · exact (show (3 * 2) % 5 = 1 by decide)
    · exact (show (2 * 3) % 5 = 1 by decide)
  obj i := by change Bool at i; cases i <;> exact fun x => x
  map i := by change Bool at i; cases i <;> exact fun {_ _} f => f
  map_id i := by change Bool at i; cases i <;> intros <;> rfl
  map_zero i := by change Bool at i; cases i <;> intros <;> rfl
  map_comp i := by change Bool at i; cases i <;> intros <;> rfl

def incl : Functor C (pair C).total where
  obj X i := by
    change Bool at i
    cases i
    · exact (none : Option C.Obj)
    · exact some X
  map := by
    intro X Y f i
    change Bool at i
    cases i
    · exact PUnit.unit
    · exact f
  map_id := by
    intro X
    funext i
    change Bool at i
    cases i <;> rfl
  map_comp := by
    intro X Y Z f g
    funext i
    change Bool at i
    cases i <;> rfl

theorem incl_full : (incl C).Full := by
  intro X Y f
  refine ⟨f true, ?_⟩
  funext i
  change Bool at i
  cases i <;> rfl

theorem incl_faithful : (incl C).Faithful := by
  intro X Y f g h
  exact congrFun h true

theorem incl_integral (P : Tower C) :
    (pair C).Integral (P.image (incl C)) := by
  intro i hi n
  change Bool at i
  cases i
  · exact ⟨n,Nat.le_refl _,rfl⟩
  · exact False.elim (hi (show (2 * 3) % 5 = 1 by decide))

/-- On the actual formalized spherical source, the embedding above fails
the duality isomorphism, although it is fully faithful and supported. -/
theorem fails_duality {G : Type u} {I : Type v} (π : Permutations G I) (i : I) :
    let B := Spherical.category π 5
    ¬ Spherical.DualityAtM π 5 (pair B) (swap B) (incl B) := by
  intro B hd
  apply Spherical.no_untwisted_five π (pair B) (swap B) i
  exact ⟨incl B, incl_full B, incl_faithful B, hd, incl_integral B _⟩

end EGH.Control

/-! # Specializations and dependency audit -/
namespace EGH

/-- A concrete check with diagonal test matrices. -/
example : let A : TameMatrix 5 := ⟨3,0,0,1⟩
          let B : TameMatrix 5 := ⟨2,0,0,1⟩
          A.det = 3 ∧ A.transpose.mul B = TameMatrix.identity ∧
          B.det = 2 ∧ (B.scale 3).det = A.det := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#check Spherical.no_untwisted_five
#check Ambient.no_ambient_five
#check Ambient.no_ambient_functor
#print axioms trivial_weight
#print axioms finitePontryagin
#print axioms Spherical.Intertwiner.linear
#print axioms FourthRoot.exact_order_four
#print axioms FourthRoot.labels
#print axioms FourthRoot.inverse_spec
#print axioms Spherical.dualIso
#print axioms Spherical.cancel
#print axioms TameMatrix.tame5_labels
#print axioms TameMatrix.tame_labels
#print axioms Pieces.integral_of_diagram
#print axioms Blocks.no_embedding
#print axioms Spherical.no_untwisted_five
#print axioms Spherical.no_untwisted
#print axioms Spherical.no_supported_diagram
#print axioms Ambient.no_ambient_five
#print axioms Ambient.no_ambient_functor
#print axioms Control.incl_full
#print axioms Control.incl_faithful
#print axioms Control.incl_integral
#print axioms Control.fails_duality

end EGH
