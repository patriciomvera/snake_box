import SixRootModel
import Store4Core
namespace TriangleSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | gone (x : Nat)
  | dbl (x s : Nat)
  | pick (xs : List Nat)
  | link (a : Nat) (xs : List Nat)
  | nth (x y z : Nat)
  | loss1 (x a : Nat)
  | loss2 (x a y b : Nat)
  | loss3 (x a y b z c : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
  | bind (v : Nat) (b : Bool)
def Rule.good (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : Rule → Prop
  | .pin x s => x ∈ fixed ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .gone x => x<64 ∧ ∀ q ∈ ps, x ∉ root ++ [q.1,q.2]
  | .dbl x s => x<64 ∧ s<2
  | .pick xs => ∀ q ∈ ps, ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]
  | .link a xs => a<64 ∧ ∀ q ∈ ps, a ∈ root ++ [q.1,q.2] → ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .loss1 x a => x ∈ side true ∧ a<2 ∧ k < cost support x
  | .loss2 x a y b => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost support x + cost support y
  | .loss3 x a y b z c => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧ x≠y ∧ x≠z ∧ y≠z ∧ k < cost support x + cost support y + cost support z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
  | .bind v b => (v,b) ∈ bindings
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) (r : Rule) : Decidable (r.good fixed root support ps k bindings) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val (support : List Nat) : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .gone x => notD x
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .pick xs => lits (fun x => pos (D x)) xs
  | .link a xs => neg (D a) ||| lits (fun x => pos (D x)) xs
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .loss1 x a => lit support x a
  | .loss2 x a y b => lit support x a ||| lit support y b
  | .loss3 x a y b z c => lit support x a ||| (lit support y b ||| lit support z c)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
  | .bind v b => if b then pos v else neg v
theorem Rule.sound {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (r : Rule) (ok : r.good fixed root support ps k bindings) : Replay.Sat (model p d w) (r.val support) := by
  change Higher.Glued.Valid (model p d w) (r.val support)
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | gone x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.gone h fit x ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | pick xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.pickC fit xs ok
  | link a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.edgeC fit a xs ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub4 rootND rootLen x y z ok
  | loss1 x a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact one h lim0 x a ok
  | loss2 x a y b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact two h lim0 x a y b ok
  | loss3 x a y b z c =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact three h lim0 x a y b z c ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (by decide) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (by decide) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
  | bind v b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    cases b
    · exact negOk (by rw [assigned v false ok]; decide)
    · exact posOk (assigned v true ok)
inductive SeedTree where
  | leaf (r : Rule)
  | fork (a b : SeedTree)
def SeedTree.store (support : List Nat) : SeedTree → Replay.Store
  | .leaf r => .tip (r.val support)
  | .fork a b => .fork (a.store support) (b.store support)
def SeedTree.checked (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : SeedTree → Bool
  | .leaf r => decide (r.good fixed root support ps k bindings)
  | .fork a b => a.checked fixed root support ps k bindings && b.checked fixed root support ps k bindings
theorem SeedTree.valid {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (tree : SeedTree) (ok : tree.checked fixed root support ps k bindings = true) :
    Replay.Claims (model p d w) (tree.store support) := by
  induction tree with
  | leaf r =>
    exact Rule.sound h c sub sub4 rootND rootLen fit lim0 assigned r (of_decide_eq_true ok)
  | fork a b ia ib =>
    have t := Bool.and_eq_true_iff.mp ok
    exact ⟨ia t.1, ib t.2⟩
end TriangleSeed
#print axioms TriangleSeed.SeedTree.valid
