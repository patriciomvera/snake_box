import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26967 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 3589) (lf 3589)) (node (lf 5263725831013024772) (lf 17474107488272) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740173341) (lf 8949635451745324) (lf 8740173341) (lf 8740173341)) (node (lf 30255981217) (lf 5851894829828110) (lf 30255981217) (lf 30255981217))) (node (node (lf 27022140041) (lf 221531) (lf 27022140041) (lf 27022140041)) (node (lf 8245948021818506) (lf 6415395885439000) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 21998972991536) (lf 8953897401511990) (lf 21998972991536) (lf 21998972991536)) (node (lf 12674634408839240) (lf 13080364874800) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10876100105) (lf 13425302336536) (lf 10876100105) (lf 10876100105)) (node (lf 25682075279) (lf 17065547159580) (lf 25682075279) (lf 25682075279)) (node (lf 54629572) (lf 29976772656) (lf 54629572) (lf 54629572)) (node (lf 64874163) (lf 8175715893671974) (lf 64874163) (lf 64874163))) (node (node (lf 21649239689) (lf 17068650459190) (lf 21649239689) (lf 21649239689)) (node (lf 96933) (lf 8738939655454750) (lf 96933) (lf 96933)) (node (lf 60951) (lf 6909074462504968) (lf 60951) (lf 60951)) (lf 17556546632894))) (node (node (node (lf 99975) (lf 202035) (lf 99975) (lf 99975)) (node (lf 6415535501558918) (lf 7470925982226448) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740695599) (lf 8740315924047916) (lf 8740695599) (lf 8740695599)) (node (lf 117443) (lf 11428946791444) (lf 117443) (lf 117443))) (node (node (lf 44906123) (lf 209257) (lf 44906123) (lf 44906123)) (node (lf 8200149517) (lf 8738251655375896) (lf 8200149517) (lf 8200149517)) (node (lf 5840189336398889988) (lf 8741142436823098) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28628523) (lf 15968193531964) (lf 28628523) (lf 28628523))) (node (node (lf 28093784719) (lf 27691621404) (lf 28093784719) (lf 28093784719)) (node (lf 8386960926004366) (lf 17067426214940) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853350202382) (lf 15349719791654) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 125653) (lf 13079545936938) (lf 125653) (lf 125653))) (node (node (lf 49100435) (lf 14182435036224) (lf 49100435) (lf 49100435)) (node (lf 50163379) (lf 7048716735240232) (lf 50163379) (lf 50163379)) (node (lf 31765077) (lf 5780426305054732) (lf 31765077) (lf 31765077)) (lf 198921))) (node (node (node (lf 18106885) (lf 215361) (lf 18106885) (lf 18106885)) (node (lf 10421727417093128) (lf 7472300371771408) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 5733016363415923758) (lf 7894516866514990) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 28625477) (lf 12116681580580) (lf 28625477) (lf 28625477))) (node (node (lf 11839114384516) (lf 209269) (lf 11839114384516) (lf 11839114384516)) (node (lf 12942929384588) (lf 8950594840072216) (lf 12942929384588) (lf 12942929384588)) (node (lf 11966648901) (lf 8953898743689280) (lf 11966648901) (lf 11966648901)) (node (lf 17074804303) (lf 32791128172) (lf 17074804303) (lf 17074804303))) (node (node (lf 13383187) (lf 17068644167710) (lf 13383187) (lf 13383187)) (node (lf 10700453750265872) (lf 17072526508060) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 54894225) (lf 6624438387743752) (lf 54894225) (lf 54894225)) (node (lf 127609) (lf 13081961856060) (lf 127609) (lf 127609))) (node (node (lf 25677346447) (lf 15420862808142) (lf 25677346447) (lf 25677346447)) (node (lf 98985) (lf 8738528680768552) (lf 98985) (lf 98985)) (node (lf 56988313) (lf 6696319497816076) (lf 56988313) (lf 56988313)) (lf 216337))) (node (node (node (lf 43851399) (lf 215375) (lf 43851399) (lf 43851399)) (node (lf 61166217) (lf 13214557419544) (lf 61166217) (lf 61166217)) (node (lf 34275686047) (lf 8738530559816758) (lf 34275686047) (lf 34275686047)) (node (lf 31252071) (lf 14315973287974) (lf 31252071) (lf 31252071))) (node (node (lf 27824824975) (lf 217471) (lf 27824824975) (lf 27824824975)) (node (lf 8468059663) (lf 17475986537500) (lf 8468059663) (lf 8468059663)) (node (lf 31329723081) (lf 8953903038656608) (lf 31329723081) (lf 31329723081)) (node (lf 8953285932850350) (lf 7331290688813092) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 8138247) (lf 15416291016748) (lf 8138247) (lf 8138247)) (node (lf 6767586187497616) (lf 6556271619103774) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 124627) (lf 16376746007560) (lf 124627) (lf 124627)) (lf 66975475)) (node (node (lf 13215790084240) (lf 17488084270200) (lf 13215790084240) (lf 13215790084240)) (node (lf 5660817894048289818) (lf 7048854711065644) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 104091) (lf 12938080450572) (lf 104091) (lf 104091)) (lf 210207)))) (node (node (node (node (lf 5639) (lf 203051) (lf 5639) (lf 5639)) (node (lf 45435525) (lf 7469963909544976) (lf 45435525) (lf 45435525)) (node (lf 50690747) (lf 7894516598079532) (lf 50690747) (lf 50690747)) (node (lf 15491735330976) (lf 8385307078052878) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 7048439726935172) (lf 215393) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8200149547) (lf 7259820821862424) (lf 8200149547) (lf 8200149547)) (node (lf 25954181793) (lf 7894518477127738) (lf 25954181793) (lf 25954181793)) (node (lf 65393383) (lf 16378899782704) (lf 65393383) (lf 65393383))) (node (node (lf 9573450028423176) (lf 15415080173592) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 23533014671) (lf 13217510218780) (lf 23533014671) (lf 23533014671)) (node (lf 54626444) (lf 28369829950) (lf 54626444) (lf 54626444)) (node (lf 25579782202468) (lf 8175853332626470) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 42283657) (lf 13770116599866) (lf 42283657) (lf 42283657)) (node (lf 125605) (lf 8739901728136222) (lf 125605) (lf 125605)) (node (lf 111303) (lf 8386818101245960) (lf 111303) (lf 111303)) (lf 33342017))) (node (node (node (lf 99987) (lf 210231) (lf 99987) (lf 99987)) (node (lf 8104935922943110) (lf 6767375974161424) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062723119) (lf 8953896059334700) (lf 17062723119) (lf 17062723119)) (node (lf 118435) (lf 12940775290900) (lf 118435) (lf 118435))) (node (node (lf 6047408653) (lf 204141) (lf 6047408653) (lf 6047408653)) (node (lf 14645746213) (lf 7894101596861464) (lf 14645746213) (lf 14645746213)) (node (lf 52791941) (lf 7895069038252096) (lf 52791941) (lf 52791941)) (node (lf 65920747) (lf 13494560786494) (lf 65920747) (lf 65920747))) (node (node (lf 23798817421) (lf 30115938332) (lf 23798817421) (lf 23798817421)) (node (lf 6589012521) (lf 14594320924700) (lf 6589012521) (lf 6589012521)) (node (lf 8389164252632206) (lf 15349722413104) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33353319) (lf 7331292299425840) (lf 33353319) (lf 33353319))) (node (node (lf 9998687764228108) (lf 17068231524387) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50163351) (lf 8737566608087080) (lf 50163351) (lf 50163351)) (node (lf 25473561) (lf 11703822603276) (lf 25473561) (lf 25473561)) (lf 199949))) (node (node (node (lf 39131781) (lf 222127) (lf 39131781) (lf 39131781)) (node (lf 23800925833) (lf 7472850127589392) (lf 23800925833) (lf 23800925833)) (node (lf 25954186927) (lf 8950597792862254) (lf 25954186927) (lf 25954186927)) (node (lf 26511909) (lf 13491071125540) (lf 26511909) (lf 26511909))) (node (node (lf 6316368399) (lf 214393) (lf 6316368399) (lf 6316368399)) (node (lf 6589011495) (lf 8951007156935704) (lf 6589011495) (lf 6589011495)) (node (lf 14112033289) (lf 8951425916250184) (lf 14112033289) (lf 14112033289)) (node (lf 12886153764576302) (lf 6696460157996068) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 11416119813) (lf 13423427475496) (lf 11416119813) (lf 11416119813)) (node (lf 23802499729) (lf 7892865451577374) (lf 23802499729) (lf 23802499729)) (node (lf 54894225) (lf 11015016163336) (lf 54894225) (lf 54894225)) (node (lf 65400553) (lf 14318912446524) (lf 65400553) (lf 65400553))) (node (node (lf 7824008820894862) (lf 17482447125582) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 127657) (lf 8950047231737896) (lf 127657) (lf 127657)) (node (lf 63069) (lf 6626088192068620) (lf 63069) (lf 63069)) (lf 211225))) (node (node (node (lf 70153) (lf 211285) (lf 70153) (lf 70153)) (node (lf 7931188747) (lf 6062590089247768) (lf 7931188747) (lf 7931188747)) (node (lf 34275679903) (lf 7894517940256822) (lf 34275679903) (lf 34275679903)) (node (lf 62771943) (lf 12117486886954) (lf 62771943) (lf 62771943))) (node (node (lf 23529856647) (lf 13422884311056) (lf 23529856647) (lf 23529856647)) (node (lf 14914706983) (lf 13216704909340) (lf 14914706983) (lf 14914706983)) (node (lf 8177645701663940) (lf 14527762571272) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61186737) (lf 8175853064191012) (lf 61186737) (lf 61186737))) (node (node (lf 40185479) (lf 17480964701228) (lf 40185479) (lf 40185479)) (node (lf 10774259140674578) (lf 8948808938970142) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6128983214411523140) (lf 7329637663262728) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65661116)) (node (node (lf 15418974875792) (lf 7469551592681488) (lf 15418974875792) (lf 15418974875792)) (node (lf 25684698795) (lf 8737704583912492) (lf 25684698795) (lf 25684698795)) (node (lf 25475613) (lf 11015017736206) (lf 25475613) (lf 25475613)) (lf 218399)))) (node (node (node (node (lf 69253) (lf 210223) (lf 69253) (lf 69253)) (node (lf 5298136284355380230) (lf 6063276210278416) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 99005) (lf 7472853885685804) (lf 99005) (lf 99005)) (node (lf 54887) (lf 6626775655276558) (lf 54887) (lf 54887))) (node (node (lf 3938827) (lf 221537) (lf 3938827) (lf 3938827)) (node (lf 6051088909) (lf 8948670694709272) (lf 6051088909) (lf 6051088909)) (node (lf 13288409751712) (lf 8739493169369146) (lf 13288409751712) (lf 13288409751712)) (node (lf 61197001) (lf 13492950173746) (lf 61197001) (lf 61197001))) (node (node (lf 9575653213214728) (lf 17476664491032) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32123999887) (lf 17478134029340) (lf 32123999887) (lf 32123999887)) (node (lf 10892381711) (lf 32002359406) (lf 10892381711) (lf 10892381711)) (node (lf 25579782195284) (lf 12117473255466) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 7610840062175368) (lf 15418170064954) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 64322197) (lf 8951420279105566) (lf 64322197) (lf 64322197)) (node (lf 108183) (lf 7331836686534664) (lf 108183) (lf 108183)) (lf 201987))) (node (node (node (lf 5509637) (lf 219451) (lf 5509637) (lf 5509637)) (node (lf 14103629349) (lf 7893825645210640) (lf 14103629349) (lf 14103629349)) (node (lf 17062196791) (lf 7893829671742510) (lf 17062196791) (lf 17062196791)) (node (lf 100003) (lf 21513689108) (lf 100003) (lf 100003))) (node (node (lf 9432439139080708) (lf 201071) (lf 9432439139080708) (lf 9432439139080708)) (node (lf 23801976461) (lf 7261195211407384) (lf 23801976461) (lf 23801976461)) (node (lf 101959) (lf 7895481355115584) (lf 101959) (lf 101959)) (node (lf 61707947) (lf 16381584137284) (lf 61707947) (lf 61707947))) (node (node (lf 28097979017) (lf 13216058474526) (lf 28097979017) (lf 28097979017)) (node (lf 6589010449) (lf 15420031537180) (lf 6589010449) (lf 6589010449)) (node (lf 13040393801) (lf 25261293116) (lf 13040393801) (lf 13040393801)) (node (lf 65400551) (lf 8597929704060976) (lf 65400551) (lf 65400551))) (node (node (lf 81439) (lf 17480559688768) (lf 81439) (lf 81439)) (node (lf 25683650215) (lf 7048854174194728) (lf 25683650215) (lf 25683650215)) (node (lf 59093717) (lf 13490529011724) (lf 59093717) (lf 59093717)) (lf 208141))) (node (node (node (lf 69127) (lf 204101) (lf 69127) (lf 69127)) (node (lf 46486181) (lf 8740312165951504) (lf 46486181) (lf 46486181)) (node (lf 34276212407) (lf 8740316192483374) (lf 34276212407) (lf 34276212407)) (node (lf 64342725) (lf 16377289169956) (lf 64342725) (lf 64342725))) (node (node (lf 4865508142411944966) (lf 221561) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589009423) (lf 8741137873420312) (lf 6589009423) (lf 6589009423)) (node (lf 31325523653) (lf 7895895551027278) (lf 31325523653) (lf 31325523653)) (node (lf 62772911) (lf 6696735035905060) (lf 62772911) (lf 62772911))) (node (node (lf 40184467) (lf 12804950881324) (lf 40184467) (lf 40184467)) (node (lf 46489233) (lf 6415396690745374) (lf 46489233) (lf 46489233)) (node (lf 107153) (lf 11428943645704) (lf 107153) (lf 107153)) (lf 17144231350488)) (node (node (lf 30241275545) (lf 17070935568468) (lf 30241275545) (lf 30241275545)) (node (lf 95803) (lf 8740315387177000) (lf 95803) (lf 95803)) (node (lf 38427) (lf 6696731814679564) (lf 38427) (lf 38427)) (lf 218393))) (node (node (node (lf 9808654857) (lf 210263) (lf 9808654857) (lf 9808654857)) (node (lf 5372024290913567754) (lf 8736602387921944) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8950050334530718) (lf 7473267544726582) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 64872167) (lf 13491876431914) (lf 64872167) (lf 64872167))) (node (node (lf 7259957204161670) (lf 14594739316752) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 5444222897855681550) (lf 11980286482460) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28089931) (lf 29972572180) (lf 28089931) (lf 28089931)) (node (lf 62496944) (lf 6626366559638566) (lf 62496944) (lf 62496944))) (node (node (lf 48053911) (lf 15419380908078) (lf 48053911) (lf 48053911)) (node (lf 63794867) (lf 8949358694788126) (lf 63794867) (lf 63794867)) (node (lf 14872050501780) (lf 6626362533106696) (lf 14872050501780) (lf 14872050501780)) (lf 130687)) (node (node (lf 26147) (lf 11564209944592) (lf 26147) (lf 26147)) (node (lf 6697975103968410) (lf 7471616935095340) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 65119) (lf 12116139991054) (lf 65119) (lf 65119)) (lf 202021)))) (node (node (node (node (lf 99973) (lf 203057) (lf 99973) (lf 99973)) (node (lf 5299825684776764422) (lf 8737288508952592) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740697655) (lf 7473266202549292) (lf 8740697655) (lf 8740697655)) (node (lf 6381115388755739682) (lf 8175712672446478) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 37558923) (lf 199017) (lf 37558923) (lf 37558923)) (node (lf 14641550861) (lf 8737701899557912) (lf 14641550861) (lf 14641550861)) (node (lf 102083) (lf 8951011720338490) (lf 102083) (lf 102083)) (node (lf 61182633) (lf 16379168218162) (lf 61182633) (lf 61182633))) (node (node (lf 21647138441) (lf 26221245468) (lf 21647138441) (lf 21647138441)) (node (lf 32128196239) (lf 17066889341980) (lf 32128196239) (lf 32128196239)) (node (lf 6020685853485732934) (lf 14525085546532) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65399509) (lf 7331291494119466) (lf 65399509) (lf 65399509))) (node (node (lf 15482395) (lf 17479754382394) (lf 15482395) (lf 15482395)) (node (lf 15988452903) (lf 6133923054114856) (lf 15988452903) (lf 15988452903)) (node (lf 8670640303869078) (lf 8599298724896776) (lf 8670640303869078) (lf 8670640303869078)) (lf 207763))) (node (node (node (lf 9705989) (lf 205119) (lf 9705989) (lf 9705989)) (node (lf 6587435529) (lf 7471888054907920) (lf 6587435529) (lf 6587435529)) (node (lf 8470158879) (lf 8738529486074926) (lf 8470158879) (lf 8470158879)) (node (lf 30724709) (lf 6626776460582932) (lf 30724709) (lf 30724709))) (node (node (lf 23257750149) (lf 218023) (lf 23257750149) (lf 23257750149)) (node (lf 25413638797) (lf 8950045084254232) (lf 25413638797) (lf 25413638797)) (node (lf 60661447) (lf 8740318608402496) (lf 60661447) (lf 60661447)) (node (lf 25028547102764) (lf 16383194750032) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 7330465535302792) (lf 15419376713758) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8737020433) (lf 17482429013020) (lf 8737020433) (lf 8737020433)) (node (lf 23100636303376) (lf 6624300948789256) (lf 23100636303376) (lf 23100636303376)) (node (lf 66973415) (lf 12943180724274) (lf 66973415) (lf 66973415))) (node (node (lf 10069198377858062) (lf 15420057501768) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 93849) (lf 7893828866436136) (lf 93849) (lf 93849)) (node (lf 59093705) (lf 5992632050796556) (lf 59093705) (lf 59093705)) (lf 208143))) (node (node (node (lf 37556871) (lf 214345) (lf 37556871) (lf 37556871)) (node (lf 31317117577) (lf 8953892301238288) (lf 31317117577) (lf 31317117577)) (node (lf 25684700831) (lf 8953896327770158) (lf 25684700831) (lf 25684700831)) (node (lf 118375) (lf 12254388970534) (lf 118375) (lf 118375))) (node (node (lf 23526186635) (lf 210303) (lf 23526186635) (lf 23526186635)) (node (lf 14911036943) (lf 13215362726940) (lf 14911036943) (lf 14911036943)) (node (lf 31325523593) (lf 8953900622737486) (lf 31325523593) (lf 31325523593)) (node (lf 66969295) (lf 12116667949092) (lf 66969295) (lf 66969295))) (node (node (lf 8139287) (lf 13767023562796) (lf 8139287) (lf 8139287)) (node (lf 46488209) (lf 7893140329486366) (lf 46488209) (lf 46488209)) (node (lf 59089553) (lf 12940772145160) (lf 59089553) (lf 59089553)) (lf 130811)) (node (node (lf 25946305169) (lf 17072546181216) (lf 25946305169) (lf 25946305169)) (node (lf 8202774059) (lf 8953895522463784) (lf 8202774059) (lf 8202774059)) (node (lf 108235) (lf 12250885678092) (lf 108235) (lf 108235)) (lf 215325))) (node (node (node (lf 20573393543) (lf 210267) (lf 20573393543) (lf 20573393543)) (node (lf 31590275755) (lf 7892864646271000) (lf 31590275755) (lf 31590275755)) (node (lf 8740698673) (lf 8740317266225206) (lf 8740698673) (lf 8740698673)) (node (lf 60657319) (lf 16378094476330) (lf 60657319) (lf 60657319))) (node (node (lf 74257) (lf 17480957361168) (lf 74257) (lf 74257)) (node (lf 32124526251) (lf 13766999693340) (lf 32124526251) (lf 32124526251)) (node (lf 104075) (lf 29973626916) (lf 104075) (lf 104075)) (node (lf 30729779) (lf 6626916315456550) (lf 30729779) (lf 30729779))) (node (node (lf 9857674860046344) (lf 14592999467062) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 91813) (lf 8949633572697118) (lf 91813) (lf 91813)) (node (lf 45591) (lf 6626774849970184) (lf 45591) (lf 45591)) (lf 34290392767)) (node (node (lf 91811) (lf 13213483677712) (lf 91811) (lf 91811)) (node (lf 8809037429298330) (lf 6768204365984812) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 130783) (lf 13490529536014) (lf 130783) (lf 130783)) (lf 197927))))) (node (node (node (node (node (lf 5637) (lf 216361) (lf 5637) (lf 5637)) (node (lf 10280713976038404) (lf 6062589015505936) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8202770973) (lf 7050091661656108) (lf 8202770973) (lf 8202770973)) (node (lf 30257295568) (lf 5992632319232014) (lf 30257295568) (lf 30257295568))) (node (node (lf 5921439234722948) (lf 207763) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8245948290253962) (lf 6556133374842904) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 50691773) (lf 7050093540704314) (lf 50691773) (lf 50691773)) (node (lf 12674634408839208) (lf 13492681738288) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10884489743) (lf 13216056901656) (lf 10884489743) (lf 10884489743)) (node (lf 32128197295) (lf 17477865592860) (lf 32128197295) (lf 32128197295)) (node (lf 27970341004) (lf 28366684210) (lf 27970341004) (lf 27970341004)) (node (lf 8813030826419378) (lf 12941570111526) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 42283671) (lf 17479217511478) (lf 42283671) (lf 42283671)) (node (lf 96917) (lf 8950045889560606) (lf 96917) (lf 96917)) (node (lf 6165082517612825622) (lf 7331286930716680) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8989227831901374))) (node (node (node (lf 75403) (lf 205107) (lf 75403) (lf 75403)) (node (lf 8104935923207842) (lf 7893138450438160) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695583) (lf 8951422158153772) (lf 8740695583) (lf 8740695583)) (node (lf 120551) (lf 11703824700436) (lf 120551) (lf 120551))) (node (node (lf 53302923) (lf 199021) (lf 53302923) (lf 53302923)) (node (lf 14645748269) (lf 8949357889481752) (lf 14645748269) (lf 14645748269)) (node (lf 11406619796866052) (lf 8952248670928954) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 29152843) (lf 25274931260) (lf 29152843) (lf 29152843))) (node (node (lf 21647137417) (lf 27700010012) (lf 21647137417) (lf 21647137417)) (node (lf 8386960926002318) (lf 17479744648220) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32132931215) (lf 15349720840234) (lf 32132931215) (lf 32132931215)) (node (lf 126583) (lf 6697286402335792) (lf 126583) (lf 126583))) (node (node (lf 12803069781130) (lf 14594341644352) (lf 12803069781130) (lf 12803069781130)) (node (lf 48064167) (lf 7259822969346088) (lf 48064167) (lf 48064167)) (node (lf 23374361) (lf 6906326220285964) (lf 23374361) (lf 23374361)) (lf 201993))) (node (node (node (lf 37032581) (lf 217409) (lf 37032581) (lf 37032581)) (node (lf 23800925861) (lf 7894512839983120) (lf 23800925861) (lf 23800925861)) (node (lf 5733016363415919646) (lf 8738941802938414) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 28625445) (lf 12254120535076) (lf 28625445) (lf 28625445))) (node (node (lf 73231) (lf 203659) (lf 73231) (lf 73231)) (node (lf 12942525941900) (lf 7473263518194712) (lf 12942525941900) (lf 12942525941900)) (node (lf 14114132549) (lf 8951013599386696) (lf 14114132549) (lf 14114132549)) (node (lf 17074789935) (lf 16799538145390) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 17476666063902) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10700453749739536) (lf 17484844941340) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54894281) (lf 6694807132445704) (lf 54894281) (lf 54894281)) (node (lf 31779433) (lf 8386962519522364) (lf 31779433) (lf 31779433))) (node (node (lf 7821947101064334) (lf 17070121873486) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 98969) (lf 8949634914874408) (lf 98969) (lf 98969)) (node (lf 65385113) (lf 6907425731921932) (lf 65385113) (lf 65385113)) (lf 220433))) (node (node (node (lf 52240007) (lf 216399) (lf 52240007) (lf 52240007)) (node (lf 8174891678910600) (lf 15413589063704) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25683648159) (lf 8949636793922614) (lf 25683648159) (lf 25683648159)) (node (lf 29150791) (lf 22322141222) (lf 29150791) (lf 29150791))) (node (node (lf 27829019279) (lf 219519) (lf 27829019279) (lf 27829019279)) (node (lf 14914706987) (lf 11842310131740) (lf 14914706987) (lf 14914706987)) (node (lf 29180138121) (lf 12937537026056) (lf 29180138121) (lf 29180138121)) (node (lf 62771921) (lf 8175715625236516) (lf 62771921) (lf 62771921))) (node (node (lf 14433815) (lf 15419380383788) (lf 14433815) (lf 14433815)) (node (lf 91699) (lf 6767377853209630) (lf 91699) (lf 91699)) (node (lf 108179) (lf 16789062871048) (lf 108179) (lf 108179)) (lf 66975467)) (node (node (lf 15414813339792) (lf 5569595485728784) (lf 15414813339792) (lf 15414813339792)) (node (lf 25685227179) (lf 7259960945171500) (lf 25685227179) (lf 25685227179)) (node (lf 128667) (lf 8386818638116876) (lf 128667) (lf 128667)) (lf 213279)))) (node (node (node (node (lf 9735) (lf 204075) (lf 9735) (lf 9735)) (node (lf 8033879178167428) (lf 7892176377756688) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 96955) (lf 8738941534502956) (lf 96955) (lf 96955)) (node (lf 52837) (lf 6626363338413070) (lf 52837) (lf 52837))) (node (node (lf 7048439728771718) (lf 217441) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588487181) (lf 7470927055968280) (lf 6588487181) (lf 6588487181)) (node (lf 50690737) (lf 8738943413551162) (lf 50690737) (lf 50690737)) (node (lf 61198025) (lf 16791216646192) (lf 61198025) (lf 61198025))) (node (node (lf 9575649051678728) (lf 15419375140888) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32123999911) (lf 14591904996380) (lf 32123999911) (lf 32123999911)) (node (lf 106063) (lf 29980442686) (lf 106063) (lf 106063)) (node (lf 25579782202452) (lf 8387371883595814) (lf 25579782202452) (lf 25579782202452))) (node (node (lf 29167530633) (lf 14182433463354) (lf 29167530633) (lf 29167530633)) (node (lf 125589) (lf 8951007962242078) (lf 125589) (lf 125589)) (node (lf 126681) (lf 7331424369671176) (lf 126681) (lf 126681)) (lf 31769153))) (node (node (node (lf 6836920372497540) (lf 214327) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 86569) (lf 7471063421180944) (lf 86569) (lf 86569)) (node (lf 17062723103) (lf 6556823522405422) (lf 17062723103) (lf 17062723103)) (node (lf 124651) (lf 13078214245396) (lf 124651) (lf 124651))) (node (node (lf 4829408839209325572) (lf 207213) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14641547789) (lf 8738526533284888) (lf 14641547789) (lf 14641547789)) (node (lf 60140229) (lf 8739493974675520) (lf 60140229) (lf 60140229)) (node (lf 62772939) (lf 25543366718) (lf 62772939) (lf 62772939))) (node (node (lf 28093784717) (lf 33328787484) (lf 28093784717) (lf 28093784717)) (node (lf 8737021485) (lf 15418957791260) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252630158) (lf 29976746032) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33353271) (lf 8175717235849264) (lf 33353271) (lf 33353271))) (node (node (lf 9998691925767188) (lf 17068242825280) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 64847543) (lf 8948672842192936) (lf 64847543) (lf 64847543)) (node (lf 31765065) (lf 12116139466764) (lf 31765065) (lf 31765065)) (lf 203021))) (node (node (node (lf 43326085) (lf 198981) (lf 43326085) (lf 43326085)) (node (lf 31319216807) (lf 8950593766330384) (lf 31319216807) (lf 31319216807)) (node (lf 25954186911) (lf 7473266470984750) (lf 25954186911) (lf 25954186911)) (node (lf 64344805) (lf 14315704852516) (lf 64344805) (lf 64344805))) (node (node (lf 10611335695) (lf 215971) (lf 10611335695) (lf 10611335695)) (node (lf 6589011471) (lf 7895888303269912) (lf 6589011471) (lf 6589011471)) (node (lf 14114132489) (lf 8741144315871304) (lf 14114132489) (lf 14114132489)) (node (lf 12886153763527726) (lf 6204153822991396) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 9712814068605956) (lf 13426111840296) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 46489257) (lf 8737290388000798) (lf 46489257) (lf 46489257)) (node (lf 107209) (lf 7328538151626760) (lf 107209) (lf 107209)) (node (lf 65399529) (lf 15968179900476) (lf 65399529) (lf 65399529))) (node (node (lf 7824008685366414) (lf 15421659725908) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 127641) (lf 7261747114709032) (lf 127641) (lf 127641)) (node (lf 47643) (lf 6204150601765900) (lf 47643) (lf 47643)) (lf 213273))) (node (node (node (lf 5509489161) (lf 212309) (lf 5509489161) (lf 5509489161)) (node (lf 5370334616419582986) (lf 6766277536267288) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 6768549873409182) (lf 8738942876680246) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 64869095) (lf 12254925841450) (lf 64869095) (lf 64869095))) (node (node (lf 27829026447) (lf 13425300239376) (lf 27829026447) (lf 27829026447)) (node (lf 14910508559) (lf 15415736553500) (lf 14910508559) (lf 14910508559)) (node (lf 7614145052117128) (lf 15352396292104) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62509264) (lf 13078740630564) (lf 62509264) (lf 62509264))) (node (node (lf 48050839) (lf 13424771230766) (lf 48050839) (lf 48050839)) (node (lf 10774259677545490) (lf 6556821374921758) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 6128138514200037396) (lf 6626087655197704) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 128188)) (node (node (lf 18979) (lf 7891764060893200) (lf 18979) (lf 18979)) (node (lf 25684698779) (lf 8948810818018348) (lf 25684698779) (lf 25684698779)) (node (lf 24422941) (lf 5850795318192142) (lf 24422941) (lf 24422941)) (lf 220447)))) (node (node (node (node (lf 71301) (lf 216367) (lf 71301) (lf 71301)) (node (lf 5299825684777029154) (lf 6133644954980368) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50690733) (lf 7895066353897516) (lf 50690733) (lf 50690733)) (node (lf 58983) (lf 6697969033705486) (lf 58983) (lf 58983))) (node (node (lf 11278859) (lf 197987) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 6767377047903256) (lf 14641550885) (lf 14641550885)) (node (lf 35395) (lf 8950599403475002) (lf 35395) (lf 35395)) (node (lf 61196969) (lf 14317583900722) (lf 61196969) (lf 61196969))) (node (node (lf 19499129481) (lf 17480959458328) (lf 19499129481) (lf 19499129481)) (node (lf 25681546895) (lf 12806265531420) (lf 25681546895) (lf 25681546895)) (node (lf 14919441935) (lf 32804520052) (lf 14919441935) (lf 14919441935)) (node (lf 65399539) (lf 12254912209962) (lf 65399539) (lf 65399539))) (node (node (lf 79387) (lf 15419384053818) (lf 79387) (lf 79387)) (node (lf 16792832002196) (lf 8741138678726686) (lf 16792832002196) (lf 16792832002196)) (node (lf 126663) (lf 8177086256685064) (lf 126663) (lf 126663)) (lf 203659))) (node (node (node (lf 9703941) (lf 203069) (lf 9703941) (lf 9703941)) (node (lf 6587436553) (lf 8949356815739920) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 6768204634420270) (lf 8471207455) (lf 8471207455)) (node (lf 8530729332999330) (lf 16376749153300) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23257750155) (lf 203119) (lf 23257750155) (lf 23257750155)) (node (lf 25412589197) (lf 7472301445513240) (lf 25412589197) (lf 25412589197)) (node (lf 20746823) (lf 8739906291539008) (lf 20746823) (lf 20746823)) (node (lf 17211874710698) (lf 16793901000772) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 6203464102779016) (lf 13426109218846) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737021457) (lf 17069305270300) (lf 8737021457) (lf 8737021457)) (node (lf 10892382737) (lf 29979891772) (lf 10892382737) (lf 10892382737)) (node (lf 65400503) (lf 7331429738380336) (lf 65400503) (lf 65400503))) (node (node (lf 8463855119) (lf 17480969944128) (lf 8463855119) (lf 8463855119)) (node (lf 8668436843023510) (lf 7471066642406440) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56994505) (lf 21511591948) (lf 56994505) (lf 56994505)) (lf 197903))) (node (node (node (lf 3936775) (lf 206149) (lf 3936775) (lf 3936775)) (node (lf 23800924809) (lf 8951418400057360) (lf 23800924809) (lf 23800924809)) (node (lf 25954180767) (lf 8951422426589230) (lf 25954180767) (lf 25954180767)) (node (lf 64342693) (lf 16789606033444) (lf 64342693) (lf 64342693))) (node (node (lf 4866634042318787590) (lf 199555) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 14911036967) (lf 8952244107526168) (lf 14911036967) (lf 14911036967)) (node (lf 27030030985) (lf 8740320487450702) (lf 27030030985) (lf 27030030985)) (node (lf 66969319) (lf 11704351085604) (lf 66969319) (lf 66969319))) (node (node (lf 55915157) (lf 13425307579436) (lf 55915157) (lf 55915157)) (node (lf 23801975441) (lf 6767240414255134) (lf 23801975441) (lf 23801975441)) (node (lf 59089609) (lf 11703821554696) (lf 59089609) (lf 59089609)) (lf 128635)) (node (node (lf 25946308241) (lf 17483244043348) (lf 25946308241) (lf 25946308241)) (node (lf 8471737907) (lf 8951421621282856) (lf 8471737907) (lf 8471737907)) (node (lf 63003) (lf 11701129860108) (lf 63003) (lf 63003)) (lf 220441))) (node (node (node (lf 4757210232804084740) (lf 214359) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5372024291182003210) (lf 8947708622027800) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8950050333482142) (lf 8739904949361718) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62770887) (lf 14316510158890) (lf 62770887) (lf 62770887))) (node (node (lf 7259959083474570) (lf 15415078076432) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 23802500775) (lf 12530044393500) (lf 23802500775) (lf 23802500775)) (node (lf 11618137542525962) (lf 22053692964) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 32004743344) (lf 6696735304340518) (lf 32004743344) (lf 32004743344))) (node (node (lf 78361) (lf 17068648362030) (lf 78361) (lf 78361)) (node (lf 49112723) (lf 6768202486936606) (lf 49112723) (lf 49112723)) (node (lf 16796599297172) (lf 6696731277808648) (lf 16796599297172) (lf 16796599297172)) (lf 33349183)) (node (node (lf 84643) (lf 11839088900112) (lf 84643) (lf 84643)) (node (lf 8809175004832938) (lf 7893829403307052) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 48671) (lf 12253578945550) (lf 48671) (lf 48671)) (lf 204069)))) (node (node (node (node (lf 71303) (lf 208177) (lf 71303) (lf 71303)) (node (lf 24607805063) (lf 8948394743058448) (lf 24607805063) (lf 24607805063)) (node (lf 8740697647) (lf 7895478670761004) (lf 8740697647) (lf 8740697647)) (node (lf 118501) (lf 12938348886030) (lf 118501) (lf 118501))) (node (node (lf 44898955) (lf 201065) (lf 44898955) (lf 44898955)) (node (lf 8200149541) (lf 8948808133663768) (lf 8200149541) (lf 8200149541)) (node (lf 104131) (lf 7895892866672698) (lf 104131) (lf 104131)) (node (lf 8741766846058664) (lf 13081975487548) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 23794622089) (lf 25812566044) (lf 23794622089) (lf 23794622089)) (node (lf 6697148857535630) (lf 17479207775260) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6020121941324106766) (lf 15349719267364) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 127733) (lf 8175716430542890) (lf 127733) (lf 127733))) (node (node (lf 41760403) (lf 17480968371258) (lf 41760403) (lf 41760403)) (node (lf 10915272581735446) (lf 6415398032922664) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 111193) (lf 11014211902476) (lf 111193) (lf 111193)) (lf 208131))) (node (node (node (lf 18094597) (lf 209815) (lf 18094597) (lf 18094597)) (node (lf 14105727525) (lf 8738525459543056) (lf 14105727525) (lf 14105727525)) (node (lf 17062194735) (lf 8949635720180782) (lf 17062194735) (lf 17062194735)) (node (lf 27576901) (lf 6697145205284884) (lf 27576901) (lf 27576901))) (node (node (lf 38083205) (lf 199029) (lf 38083205) (lf 38083205)) (node (lf 6626779844921484) (lf 7472851201331224) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 8106588688450694) (lf 8951424842508352) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 25028547102764) (lf 16795511613520) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 7330465535301768) (lf 17063668106782) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8737018385) (lf 15421642156060) (lf 8737018385) (lf 8737018385)) (node (lf 54894281) (lf 7327988395808776) (lf 54894281) (lf 54894281)) (node (lf 66973367) (lf 13080619678770) (lf 66973367) (lf 66973367))) (node (node (lf 10069198377856014) (lf 17069324955720) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 127671) (lf 8949360036965416) (lf 127671) (lf 127671)) (node (lf 65389273) (lf 6203738284902412) (lf 65389273) (lf 65389273)) (lf 211217))) (node (node (node (lf 39654023) (lf 216393) (lf 39654023) (lf 39654023)) (node (lf 46486153) (lf 11565283686424) (lf 46486153) (lf 46486153)) (node (lf 34275686071) (lf 6768205708162102) (lf 34275686071) (lf 34275686071)) (node (lf 29151847) (lf 12941583743014) (lf 29151847) (lf 29151847))) (node (node (lf 21378702983) (lf 211867) (lf 21378702983) (lf 21378702983)) (node (lf 8468059687) (lf 13765120637980) (lf 8468059687) (lf 8468059687)) (node (lf 31329718981) (lf 8741145926484052) (lf 31329718981) (lf 31329718981)) (node (lf 66969263) (lf 12254106903588) (lf 66969263) (lf 66969263))) (node (node (lf 14430743) (lf 13770112929836) (lf 14430743) (lf 14430743)) (node (lf 50684585) (lf 8737565265909790) (lf 50684585) (lf 50684585)) (node (lf 43603) (lf 13078211099656) (lf 43603) (lf 43603)) (lf 128755)) (node (node (lf 30241272465) (lf 17484854656096) (lf 30241272465) (lf 30241272465)) (node (lf 8471209515) (lf 6415536008748076) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 6697968765270028) (lf 128723) (lf 128723)) (lf 217373))) (node (node (node (lf 27017941639) (lf 212315) (lf 27017941639) (lf 27017941639)) (node (lf 6556273527833738) (lf 8737289582694424) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17071677) (lf 8951423500331062) (lf 17071677) (lf 17071677)) (node (lf 119401) (lf 16790411339818) (lf 119401) (lf 119401))) (node (node (lf 2285640201) (lf 21917349912) (lf 2285640201) (lf 2285640201)) (node (lf 25682075303) (lf 14179318126620) (lf 25682075303) (lf 25682075303)) (node (lf 61710027) (lf 28364587050) (lf 61710027) (lf 61710027)) (node (lf 64875251) (lf 6697972254930982) (lf 64875251) (lf 64875251))) (node (node (lf 19253271211028) (lf 14594749278262) (lf 19253271211028) (lf 19253271211028)) (node (lf 91797) (lf 7050089782607902) (lf 91797) (lf 91797)) (node (lf 42567) (lf 7330462296989704) (lf 42567) (lf 42567)) (lf 17557085609182)) (node (node (lf 84517) (lf 14587878455312) (lf 84517) (lf 84517)) (node (lf 8809174868251802) (lf 7471891813004332) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114335) (lf 14315163262990) (lf 114335) (lf 114335)) (lf 200999))))) (node (node (node (node (node (lf 9733) (lf 197931) (lf 9733) (lf 9733)) (node (lf 10280714512909316) (lf 6414432739015696) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740166173) (lf 7261197895761964) (lf 8740166173) (lf 8740166173)) (node (lf 30257295520) (lf 6625951021549582) (lf 30257295520) (lf 30257295520))) (node (node (lf 7047339141565572) (lf 211297) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 88621) (lf 6767239608948760) (lf 88621) (lf 88621)) (node (lf 50691761) (lf 7261199774810170) (lf 50691761) (lf 50691761)) (node (lf 12673603213496360) (lf 14317315465264) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10876099081) (lf 14182424550424) (lf 10876099081) (lf 10876099081)) (node (lf 32124526223) (lf 12530312829980) (lf 32124526223) (lf 32124526223)) (node (lf 54629516) (lf 29977296946) (lf 54629516) (lf 54629516)) (node (lf 125557) (lf 8386822127777830) (lf 125557) (lf 125557))) (node (node (lf 40185481) (lf 13219146793018) (lf 40185481) (lf 40185481)) (node (lf 125629) (lf 8739489411272734) (lf 125629) (lf 125629)) (node (lf 111315) (lf 8175711867140104) (lf 111315) (lf 111315)) (lf 33354337))) (node (node (node (lf 83595) (lf 207155) (lf 83595) (lf 83595)) (node (lf 8104385361822854) (lf 8737563386861584) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723127) (lf 8741140557774892) (lf 17062723127) (lf 17062723127)) (node (lf 124647) (lf 12116141563924) (lf 124647) (lf 124647))) (node (node (lf 72205) (lf 200045) (lf 72205) (lf 72205)) (node (lf 14642600461) (lf 6768201681630232) (lf 14642600461) (lf 14642600461)) (node (lf 55939781) (lf 8953897938382906) (lf 55939781) (lf 55939781)) (node (lf 29152811) (lf 16380510395452) (lf 29152811) (lf 29152811))) (node (node (lf 23794621065) (lf 28496930844) (lf 23794621065) (lf 23794621065)) (node (lf 8386960790473870) (lf 13769684058140) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8389164252632262) (lf 29975173162) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33354359) (lf 6697973597108272) (lf 33354359) (lf 33354359))) (node (node (lf 8194894349) (lf 15418975371328) (lf 8194894349) (lf 8194894349)) (node (lf 64843443) (lf 7470929203451944) (lf 64843443) (lf 64843443)) (node (lf 25473609) (lf 11291505739788) (lf 25473609) (lf 25473609)) (lf 206089))) (node (node (node (lf 43324037) (lf 219457) (lf 43324037) (lf 43324037)) (node (lf 44388005) (lf 8738937776406544) (lf 44388005) (lf 44388005)) (node (lf 5733016363414871070) (lf 8950048037044270) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 30722629) (lf 12941315307556) (lf 30722629) (lf 30722629))) (node (node (lf 10607664651) (lf 211321) (lf 10607664651) (lf 10607664651)) (node (lf 12942929381516) (lf 7895475986406424) (lf 12942929381516) (lf 12942929381516)) (node (lf 10890807817) (lf 7895894745720904) (lf 10890807817) (lf 10890807817)) (node (lf 12886153764588590) (lf 5992772710976548) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 76309) (lf 17480961031198) (lf 76309) (lf 76309)) (node (lf 23802501777) (lf 17488066179100) (lf 23802501777) (lf 23802501777)) (node (lf 59089615) (lf 7328125834763272) (lf 59089615) (lf 59089615)) (node (lf 13237654830239832) (lf 13494278719548) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 7824008820896918) (lf 17070130262094) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 127681) (lf 7894516061208616) (lf 127681) (lf 127681)) (node (lf 47699) (lf 8174063136557068) (lf 47699) (lf 47699)) (lf 205077))) (node (node (node (lf 43855495) (lf 221519) (lf 43855495) (lf 43855495)) (node (lf 87595) (lf 17062862796824) (lf 87595) (lf 87595)) (node (lf 34275684015) (lf 7261199237939254) (lf 34275684015) (lf 34275684015)) (node (lf 29150759) (lf 16377557605414) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 221567) (lf 23529856651) (lf 23529856651)) (node (lf 14910510607) (lf 11979749609500) (lf 14910510607) (lf 14910510607)) (node (lf 31327621769) (lf 14525078206472) (lf 31327621769) (lf 31327621769)) (node (lf 62771889) (lf 12941301676068) (lf 62771889) (lf 62771889))) (node (node (lf 40185491) (lf 17065558470700) (lf 40185491) (lf 40185491)) (node (lf 10770410849977362) (lf 7893277768440862) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109141) (lf 6625950216243208) (lf 109141) (lf 109141)) (lf 66975419)) (node (node (lf 15418974878872) (lf 6062176698642448) (lf 15418974878872) (lf 15418974878872)) (node (lf 25416263339) (lf 7471067179277356) (lf 25416263339) (lf 25416263339)) (node (lf 17209720673434) (lf 13075519405068) (lf 17209720673434) (lf 17209720673434)) (lf 215327)))) (node (node (node (node (lf 34315) (lf 207147) (lf 34315) (lf 34315)) (node (lf 85543) (lf 8736601314180112) (lf 85543) (lf 85543)) (node (lf 49641133) (lf 8950047768608812) (lf 49641133) (lf 49641133)) (node (lf 54885) (lf 6696732083115022) (lf 54885) (lf 54885))) (node (node (lf 7048439728771716) (lf 218465) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14642600491) (lf 7893139524179992) (lf 14642600491) (lf 14642600491)) (node (lf 50690721) (lf 8950049647657018) (lf 50690721) (lf 50690721)) (node (lf 61197993) (lf 12943194355762) (lf 61197993) (lf 61197993))) (node (node (lf 9575653213215756) (lf 17064347627544) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25681548943) (lf 15416541862940) (lf 25681548943) (lf 25681548943)) (node (lf 14919441995) (lf 55394412) (lf 14919441995) (lf 14919441995)) (node (lf 13096848487663700) (lf 6626779413372970) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 56967833) (lf 14593536337978) (lf 56967833) (lf 56967833)) (node (lf 49629845) (lf 7895889108576286) (lf 49629845) (lf 49629845)) (node (lf 111255) (lf 8175849306094600) (lf 111255) (lf 111255)) (lf 197891))) (node (node (node (lf 68101) (lf 210235) (lf 68101) (lf 68101)) (node (lf 6587436581) (lf 8948807059921936) (lf 6587436581) (lf 6587436581)) (node (lf 8471211567) (lf 6767929756511278) (lf 8471211567) (lf 8471211567)) (node (lf 120483) (lf 13490531108884) (lf 120483) (lf 120483))) (node (node (lf 9432437527680004) (lf 209261) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14645746189) (lf 8949632767390744) (lf 14645746189) (lf 14645746189)) (node (lf 60131973) (lf 8950600208781376) (lf 60131973) (lf 60131973)) (node (lf 62772907) (lf 16793095694398) (lf 62772907) (lf 62772907))) (node (node (lf 28097979021) (lf 33337176092) (lf 28097979021) (lf 28097979021)) (node (lf 6589012497) (lf 17068231524380) (lf 6589012497) (lf 6589012497)) (node (lf 8389164117101710) (lf 25261286972) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65400563) (lf 12942912288816) (lf 65400563) (lf 65400563))) (node (node (lf 9998691925767180) (lf 17068231525952) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 48058007) (lf 6415535471877160) (lf 48058007) (lf 48058007)) (node (lf 23368217) (lf 12253578421260) (lf 23368217) (lf 23368217)) (lf 204045))) (node (node (node (lf 51714693) (lf 200005) (lf 51714693) (lf 51714693)) (node (lf 61166247) (lf 7473262444452880) (lf 61166247) (lf 61166247)) (node (lf 34276212411) (lf 8951010109725742) (lf 34276212411) (lf 34276212411)) (node (lf 61196997) (lf 15964972306468) (lf 61196997) (lf 61196997))) (node (node (lf 10615529999) (lf 217465) (lf 10615529999) (lf 10615529999)) (node (lf 14911036971) (lf 8740313239693336) (lf 14911036971) (lf 14911036971)) (node (lf 5911824443228325896) (lf 8952250549977160) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 66969323) (lf 6274522567693348) (lf 66969323) (lf 66969323))) (node (node (lf 9716662359303172) (lf 14182428744744) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25950510737) (lf 8948396622106654) (lf 25950510737) (lf 25950510737)) (node (lf 115409) (lf 8172963088050184) (lf 115409) (lf 115409)) (node (lf 65399513) (lf 8389848737566780) (lf 65399513) (lf 65399513))) (node (node (lf 21650813585) (lf 15421668114516) (lf 21650813585) (lf 21650813585)) (node (lf 65372825) (lf 8950596987555880) (lf 65372825) (lf 65372825)) (node (lf 42571) (lf 6274519346467852) (lf 42571) (lf 42571)) (lf 214297))) (node (node (node (lf 9804456457) (lf 214357) (lf 9804456457) (lf 9804456457)) (node (lf 5372024291182269986) (lf 7469964983286808) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8950050334534830) (lf 8950049110786102) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 61198023) (lf 12942120613930) (lf 61198023) (lf 61198023))) (node (node (lf 6132957785691270) (lf 13426105548816) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914706959) (lf 17065010286620) (lf 14914706959) (lf 14914706959)) (node (lf 8177645701663880) (lf 29972569102) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62509232) (lf 15964958674980) (lf 62509232) (lf 62509232))) (node (node (lf 41758355) (lf 13217536180270) (lf 41758355) (lf 41758355)) (node (lf 5516420955310408722) (lf 6767927609027614) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 6128983214411523092) (lf 6696456399899656) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65661116)) (node (node (lf 20003) (lf 8736188997316624) (lf 20003) (lf 20003)) (node (lf 25684694683) (lf 6556823253969964) (lf 25684694683) (lf 25684694683)) (node (lf 49759) (lf 11291506264078) (lf 49759) (lf 49759)) (lf 198949)))) (node (node (node (node (lf 75397) (lf 198961) (lf 75397) (lf 75397)) (node (lf 5299825134215644166) (lf 7048438636105744) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 96941) (lf 8739491290320940) (lf 96941) (lf 96941)) (node (lf 58987) (lf 6909075267811342) (lf 58987) (lf 58987))) (node (node (lf 11279883) (lf 202083) (lf 11279883) (lf 11279883)) (node (lf 8199099917) (lf 7471064494922776) (lf 8199099917) (lf 8199099917)) (node (lf 38467) (lf 7473268081597498) (lf 38467) (lf 38467)) (node (lf 65393353) (lf 15966851354674) (lf 65393353) (lf 65393353))) (node (node (lf 23794622093) (lf 23128201244) (lf 23794622093) (lf 23794622093)) (node (lf 32128196263) (lf 13218583964700) (lf 32128196263) (lf 32128196263)) (node (lf 14918915655) (lf 32807665780) (lf 14918915655) (lf 14918915655)) (node (lf 125683) (lf 6697972791801898) (lf 125683) (lf 125683))) (node (node (lf 8141339) (lf 17067437518906) (lf 8141339) (lf 8141339)) (node (lf 93751) (lf 8952244912832542) (lf 93751) (lf 93751)) (node (lf 102039) (lf 14311933124616) (lf 102039) (lf 102039)) (lf 205711))) (node (node (node (lf 18092549) (lf 205117) (lf 18092549) (lf 18092549)) (node (lf 14105727527) (lf 6768200607888400) (lf 14105727527) (lf 14105727527)) (node (lf 17062196783) (lf 7471892081439790) (lf 17062196783) (lf 17062196783)) (node (lf 117349) (lf 6907426805663764) (lf 117349) (lf 117349))) (node (node (lf 38083211) (lf 205711) (lf 38083211) (lf 38083211)) (node (lf 25413638821) (lf 7894513913724952) (lf 25413638821) (lf 25413638821)) (node (lf 54366919) (lf 8951012525644864) (lf 54366919) (lf 54366919)) (node (lf 48883881060) (lf 15970877886544) (lf 48883881060) (lf 48883881060))) (node (node (lf 7330463521249416) (lf 14182426123294) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8737020457) (lf 17481623703580) (lf 8737020457) (lf 8737020457)) (node (lf 13040393745) (lf 16383604743228) (lf 13040393745) (lf 13040393745)) (node (lf 66973427) (lf 13080351243312) (lf 66973427) (lf 66973427))) (node (node (lf 10069194215795726) (lf 14183106911304) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 98999) (lf 7893279110618152) (lf 98999) (lf 98999)) (node (lf 65385173) (lf 16376747056140) (lf 65385173) (lf 65385173)) (lf 200975))) (node (node (node (lf 10228231) (lf 209221) (lf 10228231) (lf 10228231)) (node (lf 44386953) (lf 8741136799678480) (lf 44386953) (lf 44386953)) (node (lf 34276212399) (lf 8741140826210350) (lf 34276212399) (lf 34276212399)) (node (lf 60132005) (lf 11704633152550) (lf 60132005) (lf 60132005))) (node (node (lf 4866635141830415366) (lf 201607) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468585999) (lf 8953893374980120) (lf 8468585999) (lf 8468585999)) (node (lf 31327621831) (lf 8951426721556558) (lf 31327621831) (lf 31327621831)) (node (lf 62770895) (lf 6626778608066596) (lf 62770895) (lf 62770895))) (node (node (lf 14588969297028) (lf 13217267744812) (lf 14588969297028) (lf 14588969297028)) (node (lf 46488233) (lf 7048715393062942) (lf 46488233) (lf 46488233)) (node (lf 30253879953) (lf 12116138418184) (lf 30253879953) (lf 30253879953)) (lf 33355371)) (node (node (lf 30241275537) (lf 17483252431956) (lf 30241275537) (lf 30241275537)) (node (lf 8471737899) (lf 8741140020903976) (lf 8471737899) (lf 8471737899)) (node (lf 6237280849675981850) (lf 6626775386841100) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 211229))) (node (node (node (lf 4758336132710927364) (lf 217431) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 25144679083) (lf 6063277284020248) (lf 25144679083) (lf 25144679083)) (node (lf 8949980942916766) (lf 8951011183467574) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62770855) (lf 15965777612842) (lf 62770855) (lf 62770855))) (node (node (lf 7259959083474566) (lf 15419373043728) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25682075307) (lf 12804923349020) (lf 25682075307) (lf 25682075307)) (node (lf 106187) (lf 28363014180) (lf 106187) (lf 106187)) (node (lf 60924080) (lf 6626778876502054) (lf 60924080) (lf 60924080))) (node (node (lf 3361483273) (lf 13425310200886) (lf 3361483273) (lf 3361483273)) (node (lf 8527424342803602) (lf 7894102402167838) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16796195850388) (lf 7330049980126216) (lf 16796195850388) (lf 16796195850388)) (lf 6885977045520137278)) (node (node (lf 85667) (lf 11976528377872) (lf 85667) (lf 85667)) (node (lf 8809175004832922) (lf 8738254339730476) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 115423) (lf 12940773718030) (lf 115423) (lf 115423)) (lf 207141)))) (node (node (node (node (lf 75399) (lf 197939) (lf 75399) (lf 75399)) (node (lf 31052357287) (lf 6415394811697168) (lf 31052357287) (lf 31052357287)) (node (lf 8740697631) (lf 8739903607184428) (lf 8740697631) (lf 8740697631)) (node (lf 120549) (lf 8386818906552334) (lf 120549) (lf 120549))) (node (node (lf 53287563) (lf 202089) (lf 53287563) (lf 53287563)) (node (lf 6588484109) (lf 6767926803721240) (lf 6588484109) (lf 6588484109)) (node (lf 100933) (lf 8740317803096122) (lf 100933) (lf 100933)) (node (lf 120427) (lf 13494292351036) (lf 120427) (lf 120427))) (node (node (lf 28089589385) (lf 26222821404) (lf 28089589385) (lf 28089589385)) (node (lf 8386960926004390) (lf 13219120837660) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485732878) (lf 29973600292) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64342741) (lf 12942106982442) (lf 64342741) (lf 64342741))) (node (node (lf 41760395) (lf 13769707917376) (lf 41760395) (lf 41760395)) (node (lf 10915271640894486) (lf 6556135522326568) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 25473621) (lf 6624438924614668) (lf 25473621) (lf 25473621)) (lf 209815))) (node (node (node (lf 9710085) (lf 211265) (lf 9710085) (lf 9710085)) (node (lf 14103628297) (lf 8949631693648912) (lf 14103628297) (lf 14103628297)) (node (lf 17062194719) (lf 7050091930091566) (lf 17062194719) (lf 17062194719)) (node (lf 27576869) (lf 11429486808100) (lf 27576869) (lf 27576869))) (node (node (lf 45425293) (lf 205173) (lf 45425293) (lf 45425293)) (node (lf 12942929384612) (lf 7895063669542936) (lf 12942929384612) (lf 12942929384612)) (node (lf 102985) (lf 8741143242129472) (lf 102985) (lf 102985)) (node (lf 48883877932) (lf 31180511336) (lf 48883877932) (lf 48883877932))) (node (node (lf 75283) (lf 17064349200414) (lf 75283) (lf 75283)) (node (lf 10700453750265896) (lf 17070915889180) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 59089615) (lf 11014210853896) (lf 59089615) (lf 59089615)) (node (lf 64868023) (lf 7331431348993084) (lf 64868023) (lf 64868023))) (node (node (lf 25677872795) (lf 14596220692558) (lf 25677872795) (lf 25677872795)) (node (lf 65367721) (lf 6768203829113896) (lf 65367721) (lf 65367721)) (node (lf 59093657) (lf 6274107029604364) (lf 59093657) (lf 59093657)) (lf 213265))) (node (node (node (lf 43848327) (lf 203083) (lf 43848327) (lf 43848327)) (node (lf 61170345) (lf 11840162641944) (lf 61170345) (lf 61170345)) (node (lf 25684696735) (lf 7471893155181622) (lf 25684696735) (lf 25684696735)) (node (lf 31248999) (lf 13079022697510) (lf 31248999) (lf 31248999))) (node (node (lf 23526186631) (lf 213375) (lf 23526186631) (lf 23526186631)) (node (lf 6319525391) (lf 15414394371100) (lf 6319525391) (lf 6319525391)) (node (lf 29178038921) (lf 8952252160589908) (lf 29178038921) (lf 29178038921)) (node (lf 62758575) (lf 6697971986495524) (lf 62758575) (lf 62758575))) (node (node (lf 8138259) (lf 14591657289772) (lf 8138259) (lf 8138259)) (node (lf 46486161) (lf 8948671500015646) (lf 46486161) (lf 46486161)) (node (lf 109267) (lf 14315161690120) (lf 109267) (lf 109267)) (lf 128747)) (node (node (lf 30249665177) (lf 17484863044704) (lf 30249665177) (lf 30249665177)) (node (lf 16525325875) (lf 6556273498151980) (lf 16525325875) (lf 16525325875)) (node (lf 108187) (lf 7331287467587596) (lf 108187) (lf 108187)) (lf 218397))) (node (node (node (lf 20573393541) (lf 215387) (lf 20573393541) (lf 20573393541)) (node (lf 8245948290520738) (lf 8948395816800280) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17071665) (lf 8741141899952182) (lf 17071665) (lf 17071665)) (node (lf 16267921993) (lf 12255731147824) (lf 16267921993) (lf 16267921993))) (node (node (lf 6581132813) (lf 11841667356696) (lf 6581132813) (lf 6581132813)) (node (lf 23802498703) (lf 14591636559900) (lf 23802498703) (lf 23802498703)) (node (lf 54892173) (lf 29975199786) (lf 54892173) (lf 54892173)) (node (lf 65923827) (lf 6909078489036838) (lf 65923827) (lf 65923827))) (node (node (lf 19253271211016) (lf 15417633194038) (lf 19253271211016) (lf 19253271211016)) (node (lf 125619) (lf 7472302250819614) (lf 125619) (lf 125619)) (node (lf 48711) (lf 7330599735944200) (lf 48711) (lf 48711)) (lf 17557085600958)) (node (node (lf 10276865685341188) (lf 15412515321872) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 96829) (lf 7894104281216044) (lf 96829) (lf 96829)) (node (lf 115297) (lf 21512116238) (lf 115297) (lf 115297)) (lf 202023))))) (node (node (node (node (node (lf 34309) (lf 199979) (lf 34309) (lf 34309)) (node (lf 45437605) (lf 6766276462525456) (lf 45437605) (lf 45437605)) (node (lf 21723960603692) (lf 7472304129867820) (lf 21723960603692) (lf 21723960603692)) (node (lf 30257291424) (lf 6626088460504078) (lf 30257291424) (lf 30257291424))) (node (node (lf 7048438653193348) (lf 213345) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6588487205) (lf 7048714587756568) (lf 6588487205) (lf 6588487205)) (node (lf 50691745) (lf 7472306008916026) (lf 50691745) (lf 50691745)) (node (lf 6489412817325690920) (lf 23664318512) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10884489737) (lf 14590446446616) (lf 10884489737) (lf 10884489737)) (node (lf 25681548967) (lf 12805191785500) (lf 25681548967) (lf 25681548967)) (node (lf 53053580) (lf 28369305660) (lf 53053580) (lf 53053580)) (node (lf 16271074901) (lf 8597928361883686) (lf 16271074901) (lf 16271074901))) (node (node (lf 40184457) (lf 13426116558906) (lf 40184457) (lf 40184457)) (node (lf 84629) (lf 8950595645378590) (lf 84629) (lf 84629)) (node (lf 114393) (lf 12937543579656) (lf 114393) (lf 114393)) (lf 33354305))) (node (node (node (lf 99979) (lf 208179) (lf 99979) (lf 99979)) (node (lf 8104935117636742) (lf 8948669620967440) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740691487) (lf 8952246791880748) (lf 8740691487) (lf 8740691487)) (node (lf 118467) (lf 12253580518420) (lf 118467) (lf 118467))) (node (node (lf 6047406603) (lf 203117) (lf 6047406603) (lf 6047406603)) (node (lf 8199096845) (lf 7471889128649752) (lf 8199096845) (lf 8199096845)) (node (lf 60134085) (lf 7472856570040384) (lf 60134085) (lf 60134085)) (node (lf 28087851) (lf 16792827258940) (lf 28087851) (lf 28087851))) (node (node (lf 28089588361) (lf 30107549724) (lf 28089588361) (lf 28089588361)) (node (lf 90673) (lf 14182002491420) (lf 90673) (lf 90673)) (node (lf 7825252091006094) (lf 14525088692272) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31780407) (lf 6909079831214128) (lf 31780407) (lf 31780407))) (node (node (lf 9996488740972556) (lf 15419385626688) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 50163367) (lf 7893141671663656) (lf 50163367) (lf 50163367)) (node (lf 31769177) (lf 11428944694284) (lf 31769177) (lf 31769177)) (lf 198925))) (node (node (node (lf 51712645) (lf 220481) (lf 51712645) (lf 51712645)) (node (lf 46486183) (lf 8950044010512400) (lf 46486183) (lf 46486183)) (node (lf 25954186935) (lf 7472854154121262) (lf 25954186935) (lf 25954186935)) (node (lf 30722597) (lf 13078754262052) (lf 30722597) (lf 30722597))) (node (node (lf 10607664647) (lf 213369) (lf 10607664647) (lf 10607664647)) (node (lf 89647) (lf 8739900922829848) (lf 89647) (lf 89647)) (node (lf 11964549641) (lf 8740319682144328) (lf 11964549641) (lf 11964549641)) (node (lf 12885122300288046) (lf 6626091413294116) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 11416121877) (lf 11842341328936) (lf 11416121877) (lf 11416121877)) (node (lf 46489261) (lf 6063278089326622) (lf 46489261) (lf 46489261)) (node (lf 30253883025) (lf 8383657005292552) (lf 30253883025) (lf 30253883025)) (node (lf 65400565) (lf 8387374836385852) (lf 65400565) (lf 65400565))) (node (node (lf 7824008820896910) (lf 17482438736974) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 86681) (lf 8738940997632040) (lf 86681) (lf 86681)) (node (lf 47691) (lf 11288812996620) (lf 47691) (lf 47691)) (lf 206101))) (node (node (node (lf 52252295) (lf 203089) (lf 52252295) (lf 52252295)) (node (lf 7931189803) (lf 17475181230104) (lf 7931189803) (lf 7931189803)) (node (lf 34275683999) (lf 7472305472045110) (lf 34275683999) (lf 34275683999)) (node (lf 27037223) (lf 16789874468902) (lf 27037223) (lf 27037223))) (node (node (lf 27824823947) (lf 21915252752) (lf 27824823947) (lf 27824823947)) (node (lf 8468057615) (lf 12804386476060) (lf 8468057615) (lf 8468057615)) (node (lf 31329718921) (lf 15349711927304) (lf 31329718921) (lf 31329718921)) (node (lf 62759601) (lf 8386821859342372) (lf 62759601) (lf 62759601))) (node (node (lf 41759383) (lf 17068647837740) (lf 41759383) (lf 41759383)) (node (lf 10774259678340642) (lf 8737702704864286) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15725791765) (lf 6696318960945160) (lf 15725791765) (lf 15725791765)) (lf 128244)) (node (node (lf 15418974878864) (lf 6765864145661968) (lf 15418974878864) (lf 15418974878864)) (node (lf 25416259227) (lf 7893279647489068) (lf 25416259227) (lf 25416259227)) (node (lf 25475669) (lf 15961737449484) (lf 25475669) (lf 25475669)) (lf 217375)))) (node (node (node (node (lf 4650039322884967428) (lf 208171) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7394316839) (lf 8947707548285968) (lf 7394316839) (lf 7394316839)) (node (lf 50690733) (lf 7261747651579948) (lf 50690733) (lf 50690733)) (node (lf 58981) (lf 11701398295566) (lf 58981) (lf 58981))) (node (node (lf 71179) (lf 220075) (lf 71179) (lf 71179)) (node (lf 8199099941) (lf 8737564460603416) (lf 8199099941) (lf 8199099941)) (node (lf 50684577) (lf 7472855764734010) (lf 50684577) (lf 50684577)) (node (lf 65393381) (lf 13080633310258) (lf 65393381) (lf 65393381))) (node (node (lf 9575653213215752) (lf 17068642594840) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32128196267) (lf 17065815596060) (lf 32128196267) (lf 32128196267)) (node (lf 10892383759) (lf 58540140) (lf 10892383759) (lf 10892383759)) (node (lf 25579378755668) (lf 6697148158074922) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 56963721) (lf 14594750326842) (lf 56963721) (lf 56963721)) (node (lf 64322213) (lf 8740314044999710) (lf 64322213) (lf 64322213)) (node (lf 126675) (lf 8386955540200456) (lf 126675) (lf 126675)) (lf 199555))) (node (node (node (lf 3412485) (lf 212283) (lf 3412485) (lf 3412485)) (node (lf 5513169417) (lf 7471613176998928) (lf 5513169417) (lf 5513169417)) (node (lf 8471211551) (lf 7471617203530798) (lf 8471211551) (lf 8471211551)) (node (lf 124611) (lf 14315164835860) (lf 124611) (lf 124611))) (node (node (lf 9432439138292740) (lf 197999) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 23801976485) (lf 7050088977301528) (lf 23801976485) (lf 23801976485)) (node (lf 8036632260609156) (lf 7473268886903872) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65918635) (lf 26348673092) (lf 65918635) (lf 65918635))) (node (node (lf 28093784713) (lf 34142485532) (lf 28093784713) (lf 28093784713)) (node (lf 8737021481) (lf 17480549957660) (lf 8737021481) (lf 8737021481)) (node (lf 107089) (lf 28369279036) (lf 107089) (lf 107089)) (node (lf 66974455) (lf 8386823469955120) (lf 66974455) (lf 66974455))) (node (node (lf 9998691925764108) (lf 17068653080640) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 64843431) (lf 6767379195386920) (lf 64843431) (lf 64843431)) (node (lf 31765017) (lf 12940773193740) (lf 31765017) (lf 31765017)) (lf 206093))) (node (node (node (lf 51726981) (lf 202053) (lf 51726981) (lf 51726981)) (node (lf 31317118601) (lf 7895887229528080) (lf 31317118601) (lf 31317118601)) (node (lf 25954184863) (lf 7895891256059950) (lf 25954184863) (lf 25954184863)) (node (lf 61196965) (lf 22053705764) (lf 61196965) (lf 61196965))) (node (node (lf 10615537167) (lf 219513) (lf 10615537167) (lf 10615537167)) (node (lf 8468586023) (lf 8951419473799192) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877872648) (lf 8953899817431112) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772943) (lf 6626366291203108) (lf 62772943) (lf 62772943))) (node (node (lf 9716662896174084) (lf 17068646789160) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 50684591) (lf 6133921711937566) (lf 50684591) (lf 50684591)) (node (lf 59089553) (lf 11291504691208) (lf 59089553) (lf 59089553)) (node (lf 65393369) (lf 16380497287228) (lf 65393369) (lf 65393369))) (node (node (lf 25946308249) (lf 17070927179860) (lf 25946308249) (lf 25946308249)) (node (lf 17068247830680) (lf 7895890450753576) (lf 17068247830680) (lf 17068247830680)) (node (lf 63059) (lf 6626363069977612) (lf 63059) (lf 63059)) (lf 217369))) (node (node (node (lf 9808650761) (lf 221525) (lf 9808650761) (lf 9808650761)) (node (lf 5372023466279846922) (lf 7892177451498520) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8950050334534814) (lf 8950598866604086) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 61197991) (lf 13079559568426) (lf 61197991) (lf 61197991))) (node (node (lf 7258857692533894) (lf 14590444349456) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5444222897855681574) (lf 17477328719900) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 104011) (lf 28361959444) (lf 104011) (lf 104011)) (node (lf 32004743344) (lf 16377276061732) (lf 32004743344) (lf 32004743344))) (node (node (lf 41758343) (lf 15416559452206) (lf 41758343) (lf 41758343)) (node (lf 49114803) (lf 7893827524258846) (lf 49114803) (lf 49114803)) (node (lf 16796599297220) (lf 7329775102217224) (lf 16796599297220) (lf 16796599297220)) (lf 125116)) (node (node (lf 22051) (lf 8947295231422480) (lf 22051) (lf 22051)) (node (lf 33738815147) (lf 6767929488075820) (lf 33738815147) (lf 33738815147)) (node (lf 48719) (lf 11703823127566) (lf 48719) (lf 48719)) (lf 199973)))) (node (node (node (node (lf 83589) (lf 201009) (lf 83589) (lf 83589)) (node (lf 5299825683971458054) (lf 7892863572529168) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 97855) (lf 8950597524426796) (lf 97855) (lf 97855)) (node (lf 58947) (lf 7331287736023054) (lf 58947) (lf 58947))) (node (node (lf 19668491) (lf 207203) (lf 19668491) (lf 19668491)) (node (lf 14645746219) (lf 7893276963134488) (lf 14645746219) (lf 14645746219)) (node (lf 101059) (lf 8739905486232634) (lf 101059) (lf 101059)) (node (lf 65393321) (lf 23932753970) (lf 65393321) (lf 65393321))) (node (node (lf 28089589389) (lf 26217568284) (lf 28089589389) (lf 28089589389)) (node (lf 32123997839) (lf 15417615608860) (lf 32123997839) (lf 32123997839)) (node (lf 14918915599) (lf 15348108648484) (lf 14918915599) (lf 14918915599)) (node (lf 65399525) (lf 6909079025907754) (lf 65399525) (lf 65399525))) (node (node (lf 15481371) (lf 17068651507770) (lf 15481371) (lf 15481371)) (node (lf 8470160935) (lf 8953894180286494) (lf 8470160935) (lf 8470160935)) (node (lf 126615) (lf 8388192490790920) (lf 126615) (lf 126615)) (lf 206083))) (node (node (node (lf 5511685) (lf 197951) (lf 5511685) (lf 5511685)) (node (lf 14103629321) (lf 7260781820802064) (lf 14103629321) (lf 14103629321)) (node (lf 17062196767) (lf 7894104549651502) (lf 17062196767) (lf 17062196767)) (node (lf 28627557) (lf 6626089265810452) (lf 28627557) (lf 28627557))) (node (node (lf 45423243) (lf 209263) (lf 45423243) (lf 45423243)) (node (lf 23801973389) (lf 8738938850148376) (lf 23801973389) (lf 23801973389)) (node (lf 60658375) (lf 7895893671979072) (lf 60658375) (lf 60658375)) (node (lf 25028547102764) (lf 27959285840) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 7330465535302796) (lf 15415081746462) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 6588486161) (lf 17070110579740) (lf 6588486161) (lf 6588486161)) (node (lf 13040390673) (lf 16385215355964) (lf 13040390673) (lf 13040390673)) (node (lf 64874167) (lf 8598067143015472) (lf 64874167) (lf 64874167))) (node (node (lf 10069198377858070) (lf 14595415386184) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 93865) (lf 8948810281147432) (lf 93865) (lf 93865)) (node (lf 56994457) (lf 16789063919628) (lf 56994457) (lf 56994457)) (lf 206095))) (node (node (node (lf 10231303) (lf 213321) (lf 10231303) (lf 10231303)) (node (lf 61166245) (lf 8952243033784336) (lf 61166245) (lf 61166245)) (node (lf 34276212383) (lf 8952247060316206) (lf 34276212383) (lf 34276212383)) (node (lf 16798750967972) (lf 12116950016038) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 21378702987) (lf 213919) (lf 21378702987) (lf 21378702987)) (node (lf 14914708015) (lf 11840967949340) (lf 14914708015) (lf 14914708015)) (node (lf 28104298121) (lf 8952251355283534) (lf 28104298121) (lf 28104298121)) (node (lf 62770863) (lf 6697147352768548) (lf 62770863) (lf 62770863))) (node (node (lf 6565395) (lf 13426112888876) (lf 6565395) (lf 6565395)) (node (lf 50684589) (lf 7470927861274654) (lf 50684589) (lf 50684589)) (node (lf 54891153) (lf 12253577372680) (lf 54891153) (lf 54891153)) (lf 33355323)) (node (node (lf 30249665183) (lf 17072537792608) (lf 30249665183) (lf 30249665183)) (node (lf 16525326907) (lf 8952246255009832) (lf 16525326907) (lf 16525326907)) (node (lf 128735) (lf 12113446723596) (lf 128735) (lf 128735)) (lf 212253))) (node (node (node (lf 4758337232222555140) (lf 221527) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31587130027) (lf 6766964731039768) (lf 31587130027) (lf 31587130027)) (node (lf 98881) (lf 7895892329801782) (lf 98881) (lf 98881)) (node (lf 64868007) (lf 22859012138) (lf 64868007) (lf 64868007))) (node (node (lf 7259959083209862) (lf 17068640497680) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802500751) (lf 13217241782300) (lf 23802500751) (lf 23802500751)) (node (lf 120523) (lf 22053699108) (lf 120523) (lf 120523)) (node (lf 124531) (lf 6697147621204006) (lf 124531) (lf 124531))) (node (node (lf 19244814706696) (lf 14182432414774) (lf 19244814706696) (lf 19244814706696)) (node (lf 96947) (lf 8738527338591262) (lf 96947) (lf 96947)) (node (lf 45639) (lf 8385581150655496) (lf 45639) (lf 45639)) (lf 34291445439)) (node (node (lf 87715) (lf 12801165244432) (lf 87715) (lf 87715)) (node (lf 8809175004828826) (lf 8949360573836332) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 114383) (lf 13078212672526) (lf 114383) (lf 114383)) (lf 208165)))) (node (node (node (node (lf 83591) (lf 199987) (lf 83591) (lf 83591)) (node (lf 31052353159) (lf 6767238535206928) (lf 31052353159) (lf 31052353159)) (node (lf 17062723131) (lf 7895890987624492) (lf 17062723131) (lf 17062723131)) (node (lf 124645) (lf 11291507836948) (lf 124645) (lf 124645))) (node (node (lf 44899979) (lf 207209) (lf 44899979) (lf 44899979)) (node (lf 14642600485) (lf 7893826718952472) (lf 14642600485) (lf 14642600485)) (node (lf 11406618186253316) (lf 8951424037201978) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 29153899) (lf 14318926078012) (lf 29153899) (lf 29153899))) (node (node (lf 23798817423) (lf 26886311964) (lf 23798817423) (lf 23798817423)) (node (lf 8385998717799566) (lf 15418152481820) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020685853485730830) (lf 14525086070822) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 125669) (lf 8386822664648746) (lf 125669) (lf 125669))) (node (node (lf 49102491) (lf 14182024780864) (lf 49102491) (lf 49102491)) (node (lf 10915272581729302) (lf 6767241756432424) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 23374409) (lf 11015017211916) (lf 23374409) (lf 23374409)) (lf 222127))) (node (node (node (lf 18098693) (lf 213313) (lf 18098693) (lf 18098693)) (node (lf 14105727497) (lf 7261194137665552) (lf 14105727497) (lf 14105727497)) (node (lf 17062190623) (lf 7472304398303278) (lf 17062190623) (lf 17062190623)) (node (lf 30726757) (lf 11704364717092) (lf 30726757) (lf 30726757))) (node (node (lf 45423237) (lf 207221) (lf 45423237) (lf 45423237)) (node (lf 12117892221068) (lf 8739488605966360) (lf 12117892221068) (lf 12117892221068)) (node (lf 9816541705) (lf 8952249476235328) (lf 9816541705) (lf 9816541705)) (node (lf 122479) (lf 31985818732) (lf 122479) (lf 122479))) (node (node (lf 13380115) (lf 17063668123166) (lf 13380115) (lf 13380115)) (node (lf 10699422554935312) (lf 17483234322460) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 107215) (lf 5991119685426184) (lf 107215) (lf 107215)) (node (lf 8953906156129462) (lf 8175856285416508) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 25677872783) (lf 14596229081166) (lf 25677872783) (lf 25677872783)) (node (lf 65367705) (lf 7894103744345128) (lf 65367705) (lf 65367705)) (node (lf 65385161) (lf 6625950753114124) (lf 65385161) (lf 65385161)) (lf 215313))) (node (node (node (lf 52236935) (lf 210255) (lf 52236935) (lf 52236935)) (node (lf 31319216777) (lf 12802238986264) (lf 31319216777) (lf 31319216777)) (node (lf 34275686063) (lf 7894105623393334) (lf 34275686063) (lf 34275686063)) (node (lf 27577895) (lf 13491339560998) (lf 27577895) (lf 27577895))) (node (node (lf 23529857679) (lf 215423) (lf 23529857679) (lf 23529857679)) (node (lf 14910510631) (lf 17063668104220) (lf 14910510631) (lf 14910510631)) (node (lf 31325522569) (lf 8953901428043860) (lf 31325522569) (lf 31325522569)) (node (lf 34288279215) (lf 6909078220601380) (lf 34288279215) (lf 34288279215))) (node (node (lf 14429715) (lf 14594746656812) (lf 14429715) (lf 14429715)) (node (lf 50684561) (lf 6415534129699870) (lf 50684561) (lf 50684561)) (node (lf 108227) (lf 21510543368) (lf 108227) (lf 108227)) (lf 128699)) (node (node (lf 30249665169) (lf 17488075881592) (lf 30249665169) (lf 30249665169)) (node (lf 5660817894048293914) (lf 6767379732257836) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128715) (lf 8175712404011020) (lf 128715) (lf 128715)) (lf 220445))) (node (node (node (lf 27017945737) (lf 218459) (lf 27017945737) (lf 27017945737)) (node (lf 8245123388097674) (lf 6133920906631192) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17070641) (lf 8952248134058038) (lf 17070641) (lf 17070641)) (node (lf 16267907625) (lf 12942925920304) (lf 16267907625) (lf 16267907625))) (node (node (lf 6581132809) (lf 13423423281176) (lf 6581132809) (lf 6581132809)) (node (lf 32124526247) (lf 15416273426460) (lf 32124526247) (lf 32124526247)) (node (lf 54889101) (lf 28366159920) (lf 54889101) (lf 54889101)) (node (lf 64349875) (lf 7331290957248550) (lf 64349875) (lf 64349875))) (node (node (lf 19253271209992) (lf 15419383005238) (lf 19253271209992) (lf 19253271209992)) (node (lf 64322227) (lf 7894514719031326) (lf 64322227) (lf 64322227)) (node (lf 36375) (lf 6697968228399112) (lf 36375) (lf 36375)) (lf 17557083503806)) (node (node (lf 10280714513697314) (lf 17061789054992) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740173357) (lf 8738529217639468) (lf 8740173357) (lf 8740173357)) (node (lf 12391577405141072) (lf 16789064443918) (lf 12391577405141072) (lf 12391577405141072)) (lf 204071))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc807a32385361028fda3f891a6461900a4198c490fedaf60fe88fe1e885aa16385ae6ba85967af9fb26b48cea3379b2e6c98c7a16645af6bd83fa23f85aa1639fb26b4860e1f29ff26c545ab1e887460fc9fb26b4859611084521268cea6c99b2e31e859a6ba87ca1f49b066c5853616b9fe5166dfb26b483d6143859a35284da40491863f883fd165c7a27ec9ad20309a8a1bb9b067f18fda3f891a6461900a41985aa6ba859604a9fe916adfb26b485361f49b1616a8c4b7f29b2923fc3fa1d19af60fc9fb26b483d67c88c4a7fea0067fd8cb237f9b3232386ee0ff9b063f791aa40b88fd32ccc4a0fc874680185066ba9ff67c886ea1bb803a6c184421149fc61e08cb233a8fda6cb91a6352915e7f98d8a6c58ee223660070fc8c46315845200e86e97fedaf60fe8c4a1d19f220fc9ffa801803a03086ea6a286ee3159b067fd9fc63f691a6402a00a6ba860e7f99b157fedaf60fe8c4a1d19f220fc9fb26b483d63118cde7fd9b267fe86ee31e9aea0ff9b067f98fda6c591a6189900a6a2a00b04a9f99801daf60fe87467c89ffa6ba9ebf8019fb26b4850e1d183f27f18fda469900a7e6812a6a29ebe1899b2e6c59ea73529ea57fedaf60fe87467c89fb26b4860e6c586ee7fcdb0614d9fe77f188f27fc4c4b1d19f220fc9fb26b48036011811e1ba86f61bb8c4a6a59b06114807a14d9fc63f68fe246991864028f567e69aea18481366a29a760d29ff97e6dfb26b485360f584de7fa8d4a1ea9f9a6cb5f230fc858e7c88036011845231286e97c8c58e0fc9f22114803a03086ea6a28c561659fe57c8c58e3118cea1419b2e1669ae90fedaf60fc9ade0fe858e1689f22169859e6a29b2e6c5813e35687d214143fb6bd83fa4698fda7f1a0071bb9b057f1dfb26b485367f186fa6cc5fc70f58c8e0ff43fb6b79af60fc9fb26b483d63fc86f61bb86fa6a59b066cc807a14d83fa3f891864539fc68019aea7ec9ad23239af614d9fe1801dfb26b483d66bd9b0614d807a0fe8fe2461914e323a006356a001801dfb26b483d66bd9b0614d807a0fe8fe24618f568019a760d29ffa6a2813e1628501801dfb26b483d66bd853601e83fa3f891864538c8e04d85066caa0021889a8a02b842a35dcc2235d60036ca9b2e7ffcd3e35b5ffb04881fa0555fc77ec9ad20f59af614d9a9601e83fa3f891864199ade1e89ffa7f19ae97fed00a3fc84da1358c2200484297f1c7a21f49fc66c55fcb1e89fb26b483d67d99aea1f487ca7f29b157fddfb26b4850a14385026ba5ff33f791aa40b86797fbcfe246190662035feb0f5850e1355fe71419ae97f8deca6ca5183033844d3cecf3a460513b46191397f7c3de3fc900a10a80121375fdb35d9b297f5cd4a6cb4f1b3c6801d7f4c5ae19e5fcf30a8d6d7f2db067f1c8f22035fc30f6858e109842a1cb80ae6c5861a6a24f1f40e8f1e45d8e1d7efcd5e2f25fbb2498c8a2b389457edcb662b94fa746990393cfcf3e3e95fb31c09faf1c48edd7eacbbe2825fa7387829e7e8cf3245f5f9f41091864045f9b18a9b157e5c9262518e1e7e4d0a27e3d16a45e5f8b7df91497e1cd420f781267d75f8303084493d4cf527dfd1aa40b5f7b110844600d8c461415f5f7d784dd7ddcd7a7dccf3a4565f6f4698ff17dac42a02b9a893c9cf263fe5f337cc9ae97d9cd421365f6319e902b3fc91a640a5f5f4028f1e4519ec923fc8fe19e5f4f12183e61799f5e1058c3630e9f4d7d7c022009844a31184fd7d6c5e613e5b1f09f86c93e3c5b63e39ae93cacf2a4114f8f16385d21739b1d32accaa1a5869e5cf4cab5ef86b65cc409f24b809e32a895d3cccf323e35f5746990097d4cff646a903d7d3c44a00d84fd7d2c9f22824f5f4418f5d3d3c06e0d281260f787b2138900a3c78f4e057509f461909d7d1c3e60278caa1055f434539f3f4618fe17cecc8601e84097cdcd6205185017ccc7ca6c15b1f6a29b2e04f8d5a13f5aef40291a64515ae70f780ae16e84296a3d1b63f041eb2c18fca46590e5079c1e600d81e96a1c0aa32f842969fda8669f9a8e1709aed69fc5da1719a7d6a1dae66a185ca6c75f2f2fa8c023bd8bbe2925f2b4669f2745c90b57c8dade6bd85926ba5f1f328895d7c6cbea2dd8c097c5cbea29e89ea2935f132fb9ee9762c3da0f583de7625f0f04d856206049a326d89a22cc5f0b35784fd7b0dec20e59f070ce8055355cd563548bc97c0d1ae4355eff43691963ec5efb2f483522ff9ef73eb91ae4435ef32fb896a27a8a762935eef3af84ea20687ed7bac96a2955ee73b28efd7b8c9ea2805edf6bc9ad61679afd7b6cd5a1415ed72f98b5e0ac83767b4c2fa7b3cfc246d8f91471ce7623847e73f4911e47147cf1f3814214047e31f98bc61f85ecb3508d6d7b1ccb63528d8d7b0c2da0cd83957afc62e1145ebb7ae963e1ff95fd7aec80220297f97adcbe60ca9ead7acc33e0e25eaf2119eab0b1836d7a9c3de17187aa1365ea30f58401777cc823249ddd) (ReplayFast.packedGroup 6 0x49af67ec9ad26b7845a0069afa0039b161cb87b66ba87a216383d606180ae19184223568ff24698fda10b83fd159c3ee04d8566140442f0fb9fb26b4853a7fd813669d40130039b16163801a6be9fb26b483d623f9b3237c80121ed87a66ba9b0617b85e617c9a8a6b79b2e02b872e33284323fd91aa40f86d209f87066a540130069afa23f9b3237c9fb26b48c8e16383d63d59aea0049ade17e8e0e6a2812a13990124618fe241086d6002862610240133d59aea0069afa23f9b3237c9fb26b4800e6c5858e0f5872e1b3904645a8ffe405842e6a2860a6cb8d4a332801110bc12a02b842e1394f570069afa23f9b3237c9fb26b4800e6c5858e0f585ee17985f26a29ade6cb872e02b8cca1b39f5210c48ff23f8c223e39b2e3d59b293e3cd3e6ca4e0f17985fe7f59ae923fc00e6c5858e0069afa7ec9ad20f588fe3e3872e6b785e617e9aea6a287b604a84e640491866ca8fe21498e0d3e3cf8e6cb85fe6b78cbe3729b253e3cc260039b16163801a6be9fb26b483d63329ade17985fa6ba9a8a1ed812a139901246190421b348ff6ca8f5623f9b2d3d5c00e6c5858e0069afa7ec9ad20f585f217f860a6ba9ade6a28cb21cb80ae4048f2610c48ff6ca800e6c5858e0069afa7ec9ad20f588fe46a900e32c9aea17b85e66a29ade02b872e165843132cc3d61ed85267d948ff0039b161639162055476308a8181165cffa3b991864598d89004c43200484e5003dfb26b485966ba800e189c5266ca45971659fb26b485ea1839af61169add003c5967ec9ad20f5800e46190121d89af61169ade18a862632c400f0069afa7ec9ad23f8912a23f8f5617d86066b79b2e3528cca0039b323839b29003c3d637c800e1024e0f7ec9ad20f58e0d3d5c8fe1659fb26b483d66bd845a6b7862a1899b2e6a28c564079076456a001383c7167ce9a9523fd0420069afa7ec9ad20f58c1e3239b3223f9a9609f86d61ec870a6c148ff7ec9ad232387166cc45977ec9ad20f585966b785f6183862a1899af66ba9b2e6a2850e315901218cd1863f883fd165dfb26b48e0e6ba9b2a1498e0e6ba9fb26b483fe23f8fda6a291a618c85966cb400f0038c31383c01a6be9fb26b485ea1879af66cb8cca7f08dff3fc91a63f683fe37bc53e6ca43ff7ec9ad20f583fe3219b29343df7e3f747631819fd67ec9ad20f5858e18084de04a9a89125c3f21d88cde12585f61114597352859532cdb2e6a28c5735285ca04a84dd312c5fa33784967e048ff02b85ba0f588fe10a8c1630883fe13685a923fc3d63fc8ff646991aa3f6900e0ff8c1a16a47d32c48b167cb47cb45a906916bceb23b445ab04a85ba137459716f8cca7f7442f3088431006c01a7ec9ad26ca842e15485267cc442f7ec9ad2165807a10b45977ec9ad21be9b32323801a1e883d61028fe246190661659aea1f287d26c19b1623d880d165cfe2461914e6ca9fb26b486fa6cc8c8e7b244db7d58fd9135d106429442f1bd9a950fedf6e3f6427b31e815f0f58409055cee6362401b7ec9ad21bb9b0600685526ca401b7ec9ad21be9b3232386f66a5807a1bb9b060fe83f20f5840a3f691a63fc900a16a801a05586ea1ca87421d19b166b7815e6ba856204d85ae13d8f8e35685ee6cb9a8a33280ae10c415f16d87aa13684d6308801210c41577ec9ad20f58c8e01e840a3f89186453802a6ae82527c39fe26ba401b16a9fb26b483d61be9b3232386f66a5807a1028fe2461914e3f691a640286ee6c183fa69d801a0579ade055846210b415f0fe83f21d186ea00e844217f85f61799b2e6c59ea66ba415769d801a1bd9a961bb9b060d285aa7ec9ad20f586fa6cc8c8e01e840a3f891863d5914e3f691a63fc83fa057815609e8cbe10bc5966c9427b0fc9fb26b483d609e8506011813e1ba9a8a1ca80ae10b427b7ec9ad20f5858e17b9f69055da764029fb26b483d66ba812605581f209e84de3509b2909edaea7ec858e16d9b1624285861b0415f1bd9a967ec9ad20f586fa6cc8c8e01e840a3f891864538d3a7ec9ad23239fd9006c6f66a586ee6c1834a16a9fb26b483d61be9b32323807a1028fe645a8f8a3f891863d58fde46a91363f691a644983fa0fc845612e848e1db9b266b786ea32f802a014827a0a78aca2b39b2223f8c3a34e895e25e815e343801a3838c3123fccbe0d29fb26b483d6323807a1028fe24618f563f691a63fc815e7ec9ad20f5811e004812610a9aea163850516bc56214045ab0fe86f66a586fa6cc85aa7ec9ad20f58c8e01e840a3f8918645385963a19b2516acdee7ec9ad20f58c8e01e840a3f9916a45e8e11165dfb26b48c8e372a0010fec3f27ec9ad20f599d26759af60fe845611684766b79b261d18cde113803600e80ce03285961ba86f61be8c3e3158e026a59b327fd8b3201e8c8e1028e9e3fa8d36441897a26890a66c8859b2498ace25045976bd9fb26b483fa1169ade11587460fc84766c98cde111858e0f586f61bb86fa6a59b06)) (q (ReplayFast.packedGroup 6 0xec974e53a8b4e3c297563ac8bf280b9f220bd973a3e4889a46d8efe3f08db67aa88725cc602f0a3974a208a02b3908ed1808c6f65d48bf60e983ae0e794225d394ea2f68b4e2f48f0a0ad97563ac88ae3be8efe2c78d7e36d8db25cc974629a819a2ff910a44491b646590be3e68a3e0bd89660a2828e5d084265d2600b80286f65d4973e3c5974e2de879d802c6f65d4973e3c5974e4a3cbea7cc4cab57197364a3968e2f9832a0b18caa2cda00a5cfa0225d38b7a2d894ea5d2828e2f582f6403a0273e48e0a46d8fc27aa9f522179739808e00a5cfa01f1bd97523c29756806ceb22088ed5802cb360b186f65d49eb63f091b63e48f165d38b7a2d894ea5d2a0070a382f532accaa5d39b332fa8c0932ad5c62f486f65d48b4e801973e0ca8be63c297562fc9b321af8caa50888727aa8fc246d910a2ff9fde2978a6a5d0974636c896a27a8a496ccc6f65d48f0a5d5a0065cf82c6802973a217878653a9b32805c28a0a3974a804caba3908ae5802c89a2048921801c6f65d4a0025d58bf23c5a005800c6f63c397514a3d5c65cd928e2c68b36800974e2de8b6253a974a0ad8bd60a3900e382a00a803c8223b7600b5cd94ea0ad86f65d482f63e591ae3eb973e7af973a7fd8f0e5d560032c68b161bd97528028f0a7cb97554a4cab2303528f803a0025d588ae2fd928e4a48eb23be8efe39a99d238f8ecd803cbf6801a00b1bd97523c5973d800cbf6800a007302974d800c6f63c297517fec6f65d48f0e5cf5ff72fd88c27ac42a70a98ae57fcc14a0865feb2a48a557f9cd1e7f88c657d4c8127d45fe33ae8ecd7f6cbf67f65fdf2d28a6e2ff5fdb2259eb123ccaba23c4fd74248fd57f5c8b27ac5fcb2f18ed17f1cfca1cd905746590557f0d1127e6d1963e646f71e286f5396ce623968c651bdd73e1bd97563c4974e7dfcbea2dd9f317dacbf67cc5f671fe9f533af8ed17ccca9a3015f2f2fc88ae0e28bc63be5f230ad885e6cc46f71bd878a5cf517b2f683322ff910a46d82b22199179460d1823f05b332d48bda0cc9b220db4f8f2fc8eca2308f053b1caba2b94adf2528add3b0c2c64114def4228f8e0dc47d70528359099c14a09947432ae8add1bdceb21f592924a38e363979b323a895c61bd968e3b08dee5d28ec62ae88ee2fc8ef63348e5e3668db63478c66235874238147d74a4928e38d8e5e6cc8ea257186f65a38ec237b974a3b18aba0ca8be62fc8eca22d88be3bd97365cc8d7e3349eae3f391724318d2a3668db23479742319974638189660678a421f589de2f24ec31fe8edd37bcec22f5832a37b83565cd8fae1df91ae53a8f963fcc2b22d182f53b0c28e3b046f71bd8ec31e594e91bdd5c67c8974a3b092924a38e363979b323a88aba2b98ade1bd8c9a3818ff13b0d2924a38e363979b323a88aba3b08ade3268ff13b1caba2fc8efa3c08ec63b08cd22b78c9a3195f233978bf22d1828e7c88fae46b8f960bd82b65cd9a772339a757c8c28e2f58bf23ac8efa230973a7afc32e20083556ccce5e2fc8e362cd8b862da8b7653a974a5d38bce2f68eb23b48efa1fe882e571828e316968e23388c25cd973a0ad832e0bd9b2f0d59b273d58f95316c32a0ac8c5a0db5b237b382f56bec2b2411411b2fc88d236d8f01045c11600881196bdd09244859d7061821d389ce5e2fc8e2638b8eb26754dbf5cc8dbe5d15aeb0a38ffb2ad8ff96b7ce5e6a5cbf269d5a8b22b9a773ac8ef91b7c6de1fa59d73bd99d33668da6319518346d910945ecfc20db51670ce81ae0e1500f2d18ab6403515b4469153447908944ad1b646c50db34a8de942bc1f60d450a73af8ed541ac8b20b89eb1419d756006c8b600650472f9883a0cc836d40fd0d646b90ad40ed196436500f2b682f6402d0d646b8f953fecada43691963ec83553fcce5e2fc8d123198ec63668ef53f8ce2638b8c653e3d11e3f44f5746b8fad383cfc246d907937bc32a7ad8c5b0d589a33f091b63ea48f32da8ae51b3cb522ff44030208401109c94a2b844232d782f9102ccf233b8b31006ceca005ce763be40130fa8cf2460400f3168c4602e8449001c0126bd9fb26b48dee0049af6268800e6c584226c188f2109801a6be9fb26b48006005880e41a916a4548e0d005c3d63068c2a1b340070049af626884226c180166b7858e7ec9ad20f5904645a91524058e0e306840a0019f9a6ba86163e39b2d383dfb26b49b2a37fcc8635c49a30039b160049af61089b0623c84267fb472f4478fa1108c4260069afa7ec9ad20f5870a6cc8c8e37c87066a5807a09f89a10ffc8fa19e40170049af67ec9ad2116801a6be800e6c5872e109858e0f583fe3f691a63fc903a10880161b249a310286d623fcfa63f646cf102800a1b5462732689a234d460b3f791aa40b867d10bcfe2461914e35b4427004800e6c5801a6be87b66ba84261858de1109c00e6c5801a6be87b66ba80126bd858e7ec9ad20f59ade1cb845a10b9a8a1889b2e3328dfe109442f) (ReplayFast.packedGroup 6 0x37bc19e37b60cb3aca0c7234974582fcbf23bd9eab3b3974338a8e3e674508b0eca03a03e908a03e928e44651b35ff8f0e600511b7c49849422da762a3ceb22a38f1660a4a8f3c58a8e0cb880282f8e762f48bda5fa883242296b67aa8fc246d910a7f797427fa9449422cbf28318efe2f48bda23491b2422911e4469fde5d0a0a251260c736d8db246c915a5d060bf2fc8bda3be8ef620b8db636c9742442911a46d911e3f0908a46c80163c5983b5ad97d260e819e0dc57432d28bd22f68f162ff8a6260e51b33c590535f49fb65fa504346190412a3cf165ff40fb2a380fa7df981103ec3b280e8a8e03e950a5fc90526068b5283197f1414d0521dd97dd414ceae5428b522f48bda2188e560ad90525d097be3e48f9a46d919646c91123ba86ce35f8a5e81f86a250f9fde6018d2a37540fb1e58a8d03cc39a0b38bf61a881be09c838603c80fa0cd9f052a3c3b280e981682fa0ca604a0ce6068eb22a396a6834c0161e760cf80e981682fa0ca60497f20cb8be23ab950a0ec9a8a60180e22d78a9a2fa8c062d8980e2ad8bd60a382fe3e48f9646d91ae43c8fae4358baa0d48ad6277814a24e8a054a4cbea0ea9291832d50a2d797f23c2981a831ceb22f4832e830ced63b387fa3828e426ba980d82fd81682f9f326045067037906582fcf0a82e98197bacbf236c896a2a18ef63bf9eea2928e7623589f6180a00a3488de582eceb282dced682cc70a3b35feb2fc8db23bd8efe2c98e7623581c67fa60af33d8e8982ac7063b460a72db82a5005cbf623380157c7d2ae2778a0a2808ece05d8e427c760a32fd8db20708ef62c99fe9826cbf6826609f05d8055826c1d67ba60972ad8ad5824cb763e8cbea3e88c09823cbd6818c28e40360433d5907d419dffa08790b24658f7d37bcdee2404fa30f08ab23014a8f54282b20ca8be60d88b5e8188f923e58f9e3e891b646b91724478fc23eb90b6467836e20b950a2d790662fa8a8e2c58b623be980e6068bd60a3a0421fe83552a3d50a2fa8c0a30183c22978aaa2a3980660280e2822c96626760870a288f1820c8163b74ffb2f58ff981fca5e378607b3f290561cf4f2f00791063cb60733afa0710a9ce420a960771a88aae09c607322f974581bc0d60be4ae73b48ae61fe828a0d5606b2f9887a7aa401b2fc8019819ce0a3b360630ac9741817c14a0d4605b2f988727aa60573d58f797cccbea2de9f313e1d0923e160537e68f7d42fd1b642f55c73af881657146df3af88161b7604f3828e890bfc2fe2bc82ed419ccfe6a2980521dc87641960433928ed23829a8a3a28cfe60160232fa83a280857472fc974580ec816429601f0ada0171079fb61cfa02641e60037e690815cccaba5cc4adf2ae8add109caba1095ffb33f8b560378966299899d7edc65e21089017c4cf0e6135a773c597573c49851398ce623448ea15d3cf0a606574b2fc8e5e3be574736d8efd5d0c2f60be828a0a380e260398065cfcaba3909fb55cece363b7573338c8ae55a3c1be0f455c738d8ed153acb46801542338d8ea1431cfe23b75053395887610782b62d4873e41491b63e482f60a2828e60388f338d88f1419c41e1cf50272a19f111bdd17240943b30ec88221bd43b3571973e5d38bea0ec94225a390665cea00220e975639d8eb23bd8efa232973235f832a2f986f61fe974e6a28db25d09746259819e0dc8fc23f391b645c8faa431928e2908b622de8b8e5d294ea5d4c28e0d542a72ae82a5508d73e5d38bea0eca0025d58e7669d50675cf974e2fa90651bdc6f65d590473ac8ed51bdd74e41186f65d48be27fe83ba0ef83ae57194ea508968e2d782b20ca90a65ce886e0db8fc246d8f926a2974203682f20a3a042805574f5d3a01e80e604b2fd82e20cf8395811c9ea2f250470ec876a41160432d897497f5cbd60a382b24035f6739d9a9541acbf641a50670ec86f65d48f0e41950475cfa04253aa03a2fa95c67f5968e411974a2d88c09411c2b20ca86f65d48b5e2f5828e0bd900e3e48f9638291b646b8fc23eb90460d59f665ce5fd75cfa04253aa03a2fa95c60ec82e27f5973a200a0465089b322dc8b625d081165d280da0a39ab21c19a91811e03680e4a4729181e5810e03a80fcbea808603b5cf86f65d48f165d360372fa929180cc0fa03c805580bcbf23ac8e762288ef9417d1ae417602746d9051808cb7a30250e346d90e22c1600b39a8e723195a8b2fa8aa62dc8c055cdd09242351c34708dbf45c90c532acaa228243b35cd95c632aa00a36f8b0e2c58b360ec94226a2968e2f9832a0b1a01e5d38b722de8b625d094ea5d280da2f5828e403a0260be5a8b1bd97520eb974e3c29a8a5d543b30e983b25a34dbf808968e0ec9422807974e0ee94ea1bd97522d7a01e5d38bea0b1832a2f98c0680c97563aca02e0bd8f9246d8fc27aa836a20b88720658dbe3bf60331bd97522d782c62f9887a7aa8fc22a991b65d08f927c8c0da0be43b30b1832a2f986f65d483be))) (q (q (ReplayFast.packedGroup 6 0x41cd16a41c4f8b45a8f8930cd1a630c4f1b4698f1943ed1a6457506f469906d3d9d1a63d94c334498c3143dd12e30c4bab4408ba943cd0fa2ea50ef43f8ba943ad0f22ea50e743d8ba92c1d0ea2c150bb43b8b053cdd0e62c149e742e89e5007cf360074f233c8801d7b6c52e35083de7d75ed70b1836f2f9836d7accb522ffcbda2ff4adf2d98add7abc2ce0e25eab2f99ead6bdcb828335ad32a1a0995d1ceb25d15a770efa035302cbf2302583b01f9fb9315c3de31558370fa9f8160cc3ee7c258272fc9ee5381c3ee7b6495f24b895d303cac238147cf0fb87cd0a1cac60a144170f98415113c3ea11344530fa845113dc3ee13d4c072fa8c0d2bacbea301444b0fa8449111c3ea11144430fa84412aecaba2ba4ae32ae8ae1293cbee2934c132fa8c1125dc93225d45070fb850513ec3ee13e45030fb850113fc3ee13f4a532fb8a51292cbee2924a572fb8a55296cbee2964f072fc8f053bdcbf23bd4eff2fc8efd607dfb26b446eb0fc86e90e4cbf60e443872fd83855d2cbf67ac438b2fd83890e3cbf60e34efb2fc8ef93c0cbf23c0573322ca049312c3ea31254470fb9f354b3c55e7d343972fd83954b0c96e2cc52bf0da8ba228d52bb0ad86cf2d48bda0be9fc21b352b727a8a094accb7e34a8ea14a9c08604152a3097811547fceb200551fb3358d3546cce3e3b7517b2fb896a2cc51674178fc5435ce5e04650b72fd9165424d0b645c8f9e0bf508f43591ae3e582fd06bc1ae06d80553ebc2ce7fd4def6cb82fd32bc3a241a4ae72f982b20db4a8f2f5828e7af42ef3ae8eb631942a70eca03a03e82ee2cd82a62e18b6a2df8b763eb8a8e3ac8b162c38ef636c8db65d2882e2f490920cb88022b9801637b92a6038908a5f298325ab8a6245e4ae70a982ee2cd8b862da80fa2dd83b280e8b7e3eb8bd22a38eb22c58b0e3bd90922008db236d908e2b992ba4b292b12b9c3b22cd8b6a2df8b863ac8b162c38ef636d8db22f4880242391fa24e8d9a369832e2b991b22c28ede3a786ee1c08e0632b99d147ec8022f48ad660897e25f298320389fb62598a62266908242cd19642c4ad72ad828e7af9efe2b5508f2f6950e54094fe5449fb6298908e6bd8bfd46cce0a3f892ba6ba91f93ebd8265fe983e4b295192a3ca8e3c492cd0bbc2a60bb8f9b3ac8e363b34ae747f92be4b292b50bbc2a603ea03a0ec8fae6a28ae646c984e54697fa7ae82ee1dd97e50bbc83e6a28e560ada0165f38fd251186760358902422908260f91965cc8f9a0a282ed3f4cd2a3f451b32a388023c495222d487765fb883234a82b638d8ea2391a0165f58fd251386760359053240a0020be4fd32ab86a237a4faf0a980fa80e83b22b98fd24148fae4a3984d3ebc0fa0a983b23eb9f6a3e84faf20f88020cb982654680e2422983e38c97320a282fe3e58f9a46b91963eb90820d38902052867651191533b38aa27ea505303e82a62b983b280e8fd24a397f93f4ca8e2f48f1260b95224b380e25cc828a4144fc33f491522404bb31068d7e18e4ae71e582a52a3cf1260042a703ea03a0ec82a62c38b162b98eb23be8ef620b8db62a38b722e08b6646c97fa7ae984a0cb8fc20058bb146ccbd23c5951e5ff98425f488020a3865e7af911b81089012a3c3b280e80fa0a98ae63ac8b162c38ef636c8db63be882e2a391b24468b62424832e200a01e37b92a6038908a4a898414a9d82260796aa2f5828e2f78c594a8d08a5ab97ca60c819e7b54def53f9512534865e2f78ded424d2a24a99091446cdb64469eba612832e3f0983600596b146cceb22c58b0e3bd8b7a4b092c6424ceb27aa4ae72b98b725d54fbf4248fbd446d7fe3c597f92b9cae669d91b24468b624b38f0e547982a4b298414b3d52260b98464b2c0e2422cbd60a390530bf9b267af4ae72de97550a9c0fa80e83b20a9908a6a29f123ac8ae65fe9eba612832e2ec80168328fc12b9df123ac8bda2f48f164b392ca54797fe2d4832e2008ae67ba983a5ad4ae7200832e3ac801683297ea41482b641f908246b91963eb8f9a80198422ae8e422b960d31fe8ed1807ceb28344fc354697ce5f98836393a01d0a9c0fa80e83b24229f120a9a0de6a297fa7ae832e2ecda8a5fe96b220e8be63ac8bf260d8efe3bd8e7623597e68369eae5118bb23f060df3ac8bda3c592ce4b297fe5ad9eea0cb880260ec83a5ad8eb260e974636d88ca5fa9eae8368fc25128bb346d86762ec60db2aba0d71a88de160ed83a5f48fc219791b62ecd07a24042a780e80fa4229f123ac8bf20ec82ce8088016832a0d65fe9eba4b092c65f997ce0cb9fb641f91ae3eb82a660f8bd62ec60d780e80fa4229f128328eb200582ce2fc83b22f48f164b392ca5ff97ea5f4832e2009fb641f91ae3eb8bb37af835a0a2814a83386c22a58de237a8a0a2848d9a3698d222eca00a18960cf0b3839a03f8321826cdba8265f136a297577c497566125f133c59f11422e0ba42258372f98db636c97ce60d865e) (ReplayFast.packedGroup 6 0x8098f91833cdba29f8a51830c0ba4a960a324d8bc909ad0be09a582736d9825826cbce2ff606b36c8a49467da8e44291691cbce4e4aa8f921cb9a8e46786323a295ea3829f51812c8720648375807c8660dc60172439add801c33e1b74427065842628e5feb06583697dec3327de5fe703592b97f7d0aa3fb5fc33938e897cadf2a3a250cb3bd8efa35f882e4328a3d7eec32a81a5f970ca836d432d0ca3f583717e1c1320605f833b28f057b8c96a29258130bb8ecd603c32a0d5580b2a88de9601cbc228255ef026950b328895d50fc1960dc41d30e581cb07281d201550f729f9ee12aed1822ff499b3ac8e5e3bd40fb57b82a61e380f91f2cada7c0910e2ff463321783327b544272e8836903ec63203e81032a68c0503ec10250f981243d980e1098a6e03e8b66601442757b9812542810250f97be4449f9a1f28426601894b03682fd109c10243d980e024cb662a5842625280911f2d50a57b810250f98125ef911242c90f66038bd22d4828a1f28b6639098062ae80da24e899a2bf86cd43dd812040943e43d8a5e29b8a6a601980a7bc89ea2828a024afc132254818103ec10250f80fa2978a6e29a98066028d3225292bd7dec86e2b95eeb7e69ee95d3ca865d35efb7be8ad97dacb726cc463304086322a683d1605d8162665f5f2ef8a0d6cac28e0bf581f230981b3b28ef939bc2ee2f24633040981a39b950a50f9a8a60180da03e845618c84c212d8de918cd81e6ca8c8635e86324535f5b2d782b64aa900e3e58e0a7c08ece8258bbe24e8a017d3cbbe2829f3b280809a2574e6f2ba8b126a2980650f8a6660289ea7c58a0a2808b0704c809a06049f38348355024ca0228489f202481811b8ce6e1b88c0d267cb067c9899d7cdd10644d5f0b0cf83957bacfca43091a9606c1020f458172bf82f95d3c96a29356a70bb8ed5398ce624abc2ee3b452ab0ad82f93fec96628d41035d381022978c065d3810229780fa54292aa4ab83aa5a995ee0ca86ba5f798162d78dea2ba8d263468b620bb980e3b58ece0a387fa3828ff95f7cb762ba574f03e86ba5f798166048102297950a7ba9806298980a27a9f0a57b981a28282265d35f130ac832a0da581b2f48b5209c81c25a9832a3c2981a3aca0c17c2c1026049eea6018a6260289ea5f7981629783ca070974f2948db25d35eeb03e86ba0408a5e34c8de975ad10a6a383695f7c10229780fa34b86ba37a51732d89b31040caa20404cfb0b68055304c3860cf88d91a4c9ea292426b2598a3d040c26a30181010bacb76304410360481020ba950a5f782fd040c2ea1a4981609a80fa07c84566ae84c212a84b60409d6a7259d0a6018cfa01e8d0f7a88d0e1a142eb09a98120ba9eea5a980d25428b5203e95ee5ef910a44490be7e686ba0bd827609c8afe052818607091726029eff2e88a357bad50a2d482b20bd97df7e691125ef95ed0badf0a6038692605950a60482ea5a995ee5ef87ca4428b162d990be7c442eb09a950a0ba80d260480fa57b97be0ca910a1ae9a8e09c81860da50f75429efe57b503f0b682853d6d03e2664a077cf9ea1203ceb23bf47cb0a2a01109acaa209a47af3cb90f509ad7de57b9f361a498167ba83aa5a9832a54282b22d782fa3e49a8e0db836a3e59f023d59f9a2f981f203e8ab62f5828e8258dee09a835224e807609181220568a063d689de1f290f21eb880d7cdd5ee5f783aa5a99eea54282b203480fa2f5828e09a94e97c7cb722ba426b0ca8f923e59a8e3d582695f7c0fa54297de7c2980e54295ee60497be4449f9a44290be0f286926058b5e0bd828a5cf8e423b18b167c4d8063c2981a3aca0a23bd980a35f89667c78a317c2d50a57b98127bfd7be4449f9a54280fa53a97df0ad876e5f75efb40282f17bad80e7b9cb622ba5ec335685016c7cdb25fcceb23bd51a73ac91a55efcbd27ac46931e480f909ac36e0da8352061814a09a86925ef887221f88665f7981a00697f16bac2b653a5a877e694e94afc96a27440fb03e95ed46dc0be2cc51af3449fe546acbde4af50672999065469e0a27fa4c5b2f98c59465cbd66ba51933229f95461cbf67b051732f69ef921dce5621d415732d815545bc5327e1516b2f69fdd100cc92100515f0fb9f79452cc6e7ff45ab0f685a9450c3e26c7512f11b9a85449c3ea7d6511f0f59f390dccbe60dc46db0f886d91b4c3e21b446d70f886d51b2c3e21b2442b0f6842910cc3da10c44df0f784dd138c3de13844e70f784e524fc92624f49432498941251c9262514a372f78a352b6cab62b64ad32ad8ad10dacbe60da43772f983753bacbe23ba4a432f78a4128fcbde28f4a332f78a3128ecbde28e44070f5840543bd11e43b4fbb4478fb93c8d1863c84f474618f45426d1aa4264fdf46a8fdd441d1aa4524f8345c8f81401d1724014f374658f35440d19646450e746b90e543ad1b643a505b46d9059408d1b6408507741d916d43fd07645050ab41d90a93dbd1063db4f4b4418f49)) (q (ReplayFast.packedGroup 6 0x34d4ae70cc8ae512ccc9e12c808a10561f3127a1f1885c0ee3d28fe9884d6063c3960182ce1822eba0b1883c9ca043620b4ff9402881cf0a4fe6203595965a3c2965d87fccde113619f867970587ec86e62d47671bb876587dcc564049f3e447516f320916d87cccde02e844d87bd0b282261eb620988a3c29885879c7ea1be8ed1878d04245361df33a844568bc71268b61db0308441875c87e64661d32899ec5690da36694845a69061cf02e8449872c0ba11061c73378449870cf0a57561bf07d80a603961bb20aa1811f9c7e63ba61b70fea19186ccc8e37c8e1186bc856212883e5b561ab5758f1257761a721e88625b96173184a171868c0aa863619f2179919866ccea1124dff34f8dfd865ccb6342619302b85d6863ccca10a618b04f8e05861d10a826cb3a82661832eb8ed585fc42a85ecd0a43fd0fe400617733a983585ccbee2fd813e03081ed85bc13e18484fd85ac0667a8616703380c2293616318884fd3d4c67e3d4815940ac5a219f902a10a4d773058d756c8c8a60e99b21857cb6a38c874125ccdaa25c8a49255c956280408f26f8c9a023895d856c0c211461572bb8afe2ff91820db61536ea9daa1559e59853c4fa1418136162614b1ba872500bc02e012c04a06061473288edd850cd5a8375d2b7219cb21189d2984ce14284c9b9e1499b7d84cc53284c61436f09dca1489e3984fe13e14a854e769613f6e9851e6e3613b118846a76a5e6b00f80428025b476d19e6a775854676e5e6b14d853e7a05b4776b9e6a1549e49448c07a02080726d147cb2ce87c93e1cf8644861371858445842cb3a8425b330ee9b3184cc5567675de71339de584bd642054947584acaba0da5db77bd8359766c5f276647cf5118d5a1f38bc9766cd5a13e5bb31499c616e6c85a1079cb96dedb9a6de85261489bb16deddb614c9b796e6de2676685566e6435f3ac8ecd0d3c34e2e5835d541ccd639f53cb3b893ca54149d327484c22754e3b38e8ecd28eca3a849cb8e2ff61231339cdd114c45239c8cea3c1611f2a58de9846da963bf8d9a802611322a97451cec3da0f887392e6cfce36f8fca2f981962598f362cacb9a28d4a572958a522ca8bc20e561073af8bc90b6cb163b141af0b681ae7c1c2da0e4838e0b79f0506cc1b206e805583ec13207846cf29b86cd83cd0fe3fb60af382a0ad818cbbe280604b0cf838d805ca022ef8ecd3dad09a3da5fdf45987bd0b6c3360b683897d6dfde24f503f0cd903d7d3cd0a03b8a073d2913d1a1c6863218a0640c5f2f3c298f533ec2de33e5b2306f838d5aac28e2d1832a5aa582722981be0e457f76cc8b162c69f2d267cbde259899d5f6cbd60ada0615abcb5e03692a95aac2c66c89ed55a8d86e3c29875550c50e14f853678e5513147852679649c32d389c1543c2b26c88ae51b3c0da1b355073959541270cb422d7959526ac9c226a8b31336ccda3358b31540d59a2d499b5534c2ee50ecc963b754070ad82f54f2ce4a3939545258ce4a39398fd1cbca8a30145af03e872e16b951625893ca5f8876a03e53cb0ef94426a298220368b5a0eb96ae0ac97f5258c96260f50af36d8f01258c78a610a01a3c2984516bc72e03e8bd684183ae16b94d20ca896254890ae1da9501434da8a2a69f4e3b550af6a2950e2cf8be62f58ab60b19fba3958fc63f29f023cd896654488223b78e0a2b4893a43d49630eb94d20ef93ca80b8eb280595025478962382a0f9258ce4e2d082c62f98ab642b8fc63f29f024408f362b4896224e90d25438b722a9a0ae27450d325889665448a8a36c869142bc2c60dba04a18c882e53f982654145af03ea1061cb876a6a2828e0eb83be2f585ae1e290ae5a896b650196aa0368a9a7d650af0ac90d23829f5253a8f926a39f7a7ee97d916bc28e0eb83be2f585ae5ae96a23ac82b6819900d16bc32a0aca0f242b8e0a16b97ee3aca0f9434c28e2f58b462b690d26a390ae7ee9439841c0fa841951a208a111845cfba418611380695223b78f0a38d951d842d18282661071cb80fa842876a841610f03582fd841c28e2f580fa84380fa1e2891a84182b63c297e9842c72e03e876a842610f5f982b64038e0a803610b246a1060ad90465fb61070a38bd6403a1033828edd7becb7e34a89d15fdd7f66119ed27ee57f70eb96ae7be97f64aa9ece18c5efb3ac88123b550af0ac832a2d1828e2f59efa2b690d24379a8e3ef90ae0da60ff43a8fa916bc2b20ca828e2f59aea4038f923e58e0a6a38f567d486320d598021fe85ad83cc28e2f5a0f2513900e27ccf963ac8e0a3d589f183ec8223b460f7025818183cdaea50e60ef0758a59379cd5a18584fd1cbc0fa83b83be0eb93e656b94ba57e8ab62d19f7e580872e1da95e51cbda8a57c80da0ac8be6393872e4aa8cf633f8f920ec9a8e43886b6812896657895f62a28dba37960ef03e95fe1e2a01a83660eb6a58efe39a91b267460e729f8de1838d5223c2951d837c13613f60db5808f0a58160d3) (ReplayFast.packedGroup 6 0x35e914e455909e3d7983a05681226f55b437859c1201d81220564f537208f5272751234489b8e6d0807e6e15b8f01b807671a45376e3a15214d853a6f061536e39bae153a1516e3c552155853e6ea5b776e3a3a66dd855a85463a7151a3a56e3ddb26e385427724f537289bda6d285b2048854a3d463db7299c3e2b39c918f5ce561cf63d335784f92e9c68e8978dd92bdc82a5ce4a2b2bd8a2a4394ba30068e761418d5e3bd41c736e81c50ddc3760dc8afe2c08ba22e98a424708ee92e5d10a2e563cf3b28ef58f2c99224f63c75f697b50bacab20ba4d6335884fd8e4cf0a8e463c35f2a3bf0a3950d8e4e01a5f55f670a38c59389ce260d74b970dd83722bc8b95109d0be6a384252bbcfce8e48dbe2bb8a3d7b3df667b3481320490a58e8cb3a8e862bf089a2bd03dcb8203d62e3358a2e13d3c52a3d34b9b2998b9950fc86e0cc819629a943e85599858ebcb4a29b81968eb63bb27b8d658edce322b763b32978a09861ca6a7bfa1858ebc9666615eff29a9efd8eaca9628251ab29a81962d2916a259910a66190be46a63a71529b7d5e6c0da5e64a332778d7e28c4c3330c8e11328cca22805eff42f9a8e06583760dc8afe7bf4d173488d1631960a32afa0a12a0ca9628041c70718a82294c9ea2944f8b3e290a18e8cbce2b4639f27a8a7e282639b19c86760ec60472fba045833c9ea83363974269135109c1961098afe28f601f0cca01d29dc9ea29d9ee1849c4ce17859873f39a8e36f910a8498a351bdd9865cf99a9178c37217886f63f34b972e58bfd228ce762288f018e4cfce6a38dbe4428a3981ac9ea29fa069807c192807638f095825237a638b20180f982fceb282f63870a38ad98e0c14a0d346a705e882a1a9637f41787c18ded78a3c297918ddc52673663730198c86101636f1559d0d615c846615636b41d90010d0c0e210842a30a8834115dc68a15d5f672159f658d9c6a236da3632a88de13b1ce423b1635f119a1a18d6c1867bc63577c991158d4cd7e1a4995d8d3c6b216248730b18872816841e81e46a710386a6162634b21998897b4c2b27b483691b9c0b2015457713a85750d0c3421b94c3330c91758d1caa2284634329b8221615c84e6154c1f1b58c1e057633f0cc943d8cec1520d6633703081d98ccd09a458632f36290763fb4f0736d8f055cdd736437632b57286764fa61fb21ea1f94b0ce7a4b0632782999b97e0c66e08648b739d88b67e063233aca2ba2358ef98c7ce3e38a8c658c6cb1e3bd4ec72d88ec53c1ce762328f051f4cdb22a2872e1f48ae98c5ce763bd6313215884663f630f1a8863d8c2c84e21198618c1c4d625063038c0991221599458c0c83a21b997d8bfc0e20be62fb102844d05ccc4e3178e7e05c62f704ca2f10b2c2ca01562f302c81d9814e05208762ef04c81d98bac44211180ca10262e70359a7d8b8c14614162df02c81058b6cca615ba23d7fac2b27fa62d739d8f012c3cb0e2f262d336e81c629462cf2198ae58b2c19219682198b0c69e24861af02e810d869c4ce1f05f67211883a6315ecf86ba1a65bc442320e82b22b99ece1085e772329f6579cddb25449e21789de267909e761ec9e81789de7278e87a67895e731ed87aa79c417324c8abe2cc4167059817201546e71b9a2c18b1cc3a3118d358b0c2ca0a161a720ea1a58afc0b2021810d8aeceb236d8ef503dc2d203d83218adc8ba812574b22e97498acc83e20c96358abc2e22318391869c83220f96e17f0cb5e7f0580f212a1a51f2cbce1f255131439511540c9c254052ab2d792a9279cbd2603492b24a89e58aac8225ce5a571249a5584dccea84d58270e99825801c8b280144030f584010e7c2ce0e74ae32d88ae16cccb7a6cc57f70eb97f57f6cebe205a0290e7c39e7f661070cf8bf684162a70cf83854b5c83620c92d58a8cb621d0629f2f18ed589ecaae89e629b34c8dd98a5c03201381828a4caa289f628f0b192fd6a6c3f684c855284f47db1f68bc9044cd360448cfe0389a998a2e14e15e543f21b943d8a1ca7e89f6283297a27f24b8936280627b24b893203f8b8227562732a4a2714d9d3663c58f124f053674d78f0a4d9627724b8936283627324d893281a626f20a8edd7bec92e24c9ef989acbce76da099842e10a0db626724ba15d898c8be60651972d19195354ccd23548c65858c13e356a161897cdae3688c65896d3664d38f0a4d7625765d996e3c29971894c7963c29701893d91a6448f0a645512f44b9a35692ccde1218c9e10580221125a2f13d84fa0099a2d691cc0e319512f44b9a461499a6544bc51e1549a4940ac0ae40a43db0f6912d830c3fa1015a57092a0c168ecc4613f4edb6959a3a3b660f383c8d0568ec54614d9a39695da66694853e68d5a2f30e84153b6cbae6958eda1549a2d892c13613d624756a8f125686243327a23f025841588ec23e18081e588dc74e88cccde111622f37c86d588acf1258162272eb8ecd888cf16580621f3c497a9886cc96)))) (q (q (q (ReplayFast.packedGroup 6 0x3379a0267f815a241876a87c844e008803602880c20328626741803a207870a1bb9d1673e827e0079b560608aa209c403b72b8906337876a113803a23b87260988d351c9dcfe7209c4a30f8c961c99d0e1ba85521e89fee447426373f9a0205699fe2419cae337876a11380ca1899d060048b320309be287c9aaa1118b662dc89aa81d9d0a08082621be9cfa2489be218a860e2249d124099cd228987b251b42637129d162b3949e5288f0a24888aa529415b2418cd6056875e11380220988483327871289b8415098c15a3e289061d78e922c58b2e0c8879e1208262208892116acfea2b3a305120ccd61d7869e111415b3a48b2e2c589067109cae731815a0c89aa20188dca7328d3e374848272f85aa2609c7a321874a2458eee72d474b321879e1ca874a72c8eee057827e72d8fda1c28fa68f79ccd260df461c086f215b855e72d9cb26d38f4e72a45ab1429f4671e8c861549cb6245879e1ca874a1c29cb2733827e8f784b38788d69120dcc26a88c820a7c98a24f8237135915635a415b2419cae710815a16a8dca2418cd63a49cae7319cca34f804a72e858e1829cbe01f815a32080d23918cf6374868e73084b23b99c7a08d9ffe0ec9146453848243e909e4018d9224f983a4668a662608e8a512423715585266d3829e72a415b3a48cd61829cbe73181f208d824a6d38dca1ac815a12c855671e45ab71085aa3729cc916ace92335860a72f9cc6320807e16a8e92335860a72f9cc62459cb63bc9c7a1ab84b13bccc8201f8eef1548df516ac6c21429cc634f8d72453909e24f983a25ea21a73342633a48cd62cb8b1624185aa0c88f8a1829c7a7109cae72f807a2428c92012826208d86c2372850a7329cc637dc15e304cd3e10b42632c58b2e24185aa0c88f8a72b804a242875601d8ef2098404b1808606012490712e849a72b45ab1d58e92335879e242890672b8df688d88aa39f42633a48cd61308f8a1829cae16a824a0988a1116ac04a13085aa24286c22cb875601d8eee1ebc82a3b5460b26f9f1d16ac7563a48cd61308de22728d3630f8c960d78e7d03fe1b6101407730488e5012c4c23a48f8a1d5804a241879e0c383121c0870a1bb82e601d897a27289be16a860a03f807e1eb9c9e7299c863209fa11ebc07e2499d8a32491227609d2e73b9cc675f9bfa37c827e02b8cca352812a1eb5123324807e4489cd67e89cf5448cc9201f9f5a3d440ff70f808203f45ab17a8de103fdbd27109c4616a9c6101dc0fe01287563a484c224186ee1c287021e783120c382e63e28cd68b18d367c79b7230f8c6a39f8ee222f8076021856618f868e0604f53149911d1f1c07e735a12a73d460b7249d5e6fc9c5a72f9ce201e85ab14985a901dc58e01d9b627249d5e7169d6272f85564478d3e332a32d01dd12201d9b3e6db4077448858e01d85ea18287c67e89d8273d9bfe7299cce15585a91f1dc4645b9c61182dd2e6de9cd67219cb216a9be501dd1227c3807607e9bd26f9a12a6ff40ff1308e923e2875601289061e7830e0c487021c286ee0b9858e33581f203f86a28b18d367c7863e31a87c615980774489f0e3d49b5a7299b6e01d86093d4db5a4489b3e182807670f9fa2721407714e845a01d9cc5182cf52101853a1825b5b6d89c926fc9d6272f853a332845a40a5b3f6cf9fa26d65f0f7419d1673e9fa27125b7300d8026043550773f845a72d4e0300d8026041404b1d58e92130804a1e7890a380404b01287563e28e9233584c20c395068b18d3630f8c9e3258e7e22f87261ba803a011802a04386a2162850218f550726f89ca0128a1142ae22257f45ab321815e3f69f5635085a9273e13284f855a14b9b71012c7563a484c20128e021e7830e27389ca3784e031d58e9233584c222a8de254189ca30f8d35273c0861d58e9233584c234d8c3e3278c9639f88be378824e1c9810e00e86e9012c7563a484c224289ce1e7830e1a3824a0218cd612c8df639f88be3bba3ba012810e34d803a325a149012cdf60128d16013818137dcdf638087253e2c75e87c49cf092829f0219f0d053c31e2738115007cace0f58c8a249a3e2057814e00790aa60e414f0538f8a0a763e33fa84d660e429b09f82998f7cdf21b463a7323807a10163933378e961d78625856c12a31581aa3db90197c7cc9a34d4aab2aa9f1d80fc3b680f5f232d69f2102cc0b283e423b08e83360e141b70b4839a06d8385854c5267b25fa309f8ace37c829a7e88e1d3e2cf8a251612b2b38df2464429709f8295785c13e1415c6b0ca8b4e2f4a129086cf860865c1304f84f56dddc8a1439cd914dc5366dd4453114a15a0b78395700ce428035bd703e83ba16b9b8f2d8928d6e1c34a0a75b435f3a3925f44f6335785013d7ca5e842416300d8449056c0761c487021c381626e19e0d01dcc8201d8f6234f8d7245391567cf8f5e05681220579c013d8cc823d89b41058cc8201d81623d8df763d841630568162048834a6f55b873208076) (ReplayFast.packedGroup 6 0x18c44a02880ba17a80621f187261f883e26f79cde1769cf10f8c27e0f88f523f68fa61b286d21348c2e3c647e36f69c8e1709c7d1c9c7e21379bda723872672847e36f79cde1c99cf117ada9e6a99a7e13744b30988cde3258dca1d38f023128d364098dd2179844a02e84b26ad9ac26ae87e269e44b3337844a03380361d38f021d6872a3258d36409897a01887c612c89b622a85ea67687e268848ab1d6a3922eda0b51f1dc9675c8c863bb870a74f44b33c084b27549d621f89bf112cc062320893e42790ce12c9bda7288202136ca2629c44b31358fea4258fa609f911e1b2850a1e884f5047c2720988c4a337827e0f884b26899ca66ff9a2a1ec862601e8c8675989263749d761369ac6029898a24f90961358fa63c68fea047812a4479cf614285e613d84461e8872a45044db337a1f202e874e112858e17984d912cc2720988c4a337827e31f88aa111844a88d872a1d6803602ea3de412904e3e984d67dc8fda12c87c6447850a13f8d3a35a47c767c99ea6a78626018a3da2519c9112ccdf209f86c61f18f526f69c8e17084b11f1d9fa67d86261f19ce122acdf20988c4a09f858e17d85e612c84de67d99fa33787b21899ce201ea1291eccb1a1d68039137cf5235085263f69f5632c84de04a9bed12cdbda7239c7e35087b1098ccde3a08e963a7874a16385f617984da098872a004a1fe03284b1136dca67569cf63d484da32c426309f8df2098a3dd12cc27e17a894237c826222a87b612c9c7d098cc7e09849436899a2a2cc474b3a78e963378446112875a033874a8898b311d2cbb63b345eb6859a122cc427317aa236755a2361d2827233784463128d366fe8dca37490268b59d7e75b87e31768727289872517ac74a17a85f617985fe1f847a710587a674d48ab1b586ca37c872a6899a2a00e47a71e987b673647e309f86c67279d467559e2673b9d7e01e851e7a990127cf9042307474b3128cde09f8c6a3268c967579d827279bfa37c874a16385f617985fe7559cee75f8d4a1ecc12a1ed84e67e786d51d2cace01f827e111844a1ca80ba8f79abe4128fa61358f323f689420a680e28e945eb2458c4a3379bfa09c8d363728dd27da902675f9d6e28985ea88d9d563c085da1c9cee662645eb17d90ae7558ee6157d9b265a8f1666b42736879a1a337827112cdcf667e99f686c803a45d872a3e9a3dd120dcc60078906056848272d84b21c29ccd12cc906007815a0499c7a3729cca34f8c861578fee7dc8d6e14285561499b4e12c9ca9157c12671e8dca3218f524479caa14285566d384b337c9cca34f827e15787a212c86d515adf7235a455f04d8f6282d44830499c7a01e8dca7328296731434b154911d0a5cc863bb41270a5834a7108126120434b0d284821bc9c4d0d2d2ce0a5834a71187b23129bd204a9c623728dd2350852e7199c5e13885ca2899eda4078c1641d8d8d0d2c296049c74a04942971c09cb63378c4a4b38dca0a59a4a111844a15b856a1ac80ba6d79bea7369d4a6ac81f688da2d674d85c23b994590a5c58e1a39f4689087021c9412732781263378d3637482967d1a242284429737292ce3128cde1fe86c6142856e1ac868e111844a88d872a02e80f61f8841645082963ca834a4059b366d48c566da42970a594bd105c7a61ec9cdd0a5d60e4fba2e6573412709f8c9e17a88aa0a5872a450904a3ca8f324058416142856e1579b4e72a9cc60498d42138441732784167d1a2421c4805a72f9b4e7338ace6e148ab09f8c9e1ab84167d1a2421c4805a72f9b4e7338c8a2b3834a37c9fa50a5c5ea09f879e0b987127338df21b5904a3cc88aa15b9b4e01b834a0a548ab1059f460169cbe2b382991d2c27e3a08e963a787761c0a0b21d288aa7338df22608e1245d8fa61b585eb1e887a61ec9cba72a85ea1579a2d260cc1a322898272f48ab337803a2ed8ed11d2dcb66838cde00e472774e9d46736916e6d744831208e9e1c987763278cde1138022105a1ba1bc9a0600e448332784821bc9cb2337844e11180221a38415120c4821c9c6f272c44833278cde31292ce1d6874e1d18d367359d1e6829a066f99d2e25e8dca37485c2350862674c9d267488ee6289807e3208d928cc893d007c15a2419c4a72b801e12087461c99cf9120ccde113802212047273278cde1c98d3625e9a0267f872a1d68626741807e09f8712745a3de3228ace8c190491c9ccde68099fe09cce9e1dd8039007dcae3379a0267f9c4a0568906720801e3a08e963a79d16323803a1ca874673e827e37ca3de098d04e3ce8e1100ec01211380ca2cc401f7129c8201e9cae3379a0267f815a241801e00e844e1e780ca0b980f61898d367418c6a3259d167438ace0989cfa1bb9cfe154911e3f98fee7e39f727f38e1d098c6c67c3403b3379a0267f872a1d687461899cfa741803a7458c9634d897a7438c9209f807a24f90961358fa645586d230a8d6900ecc9209f8ace37c8f1e8f7401f7129c8201e9cae)) (q (ReplayFast.packedGroup 6 0x14789161b0858e67e918600d813a04c8e025d39bde0c2830e0c7864a450913e72aa2fa102875e2cc897626f464b37289b20078b32106804b012864926fc58e33d89be72a913f1188cbe02ba17d26fc5fe37544bf12f89be6dc4fe700d81813d2c0860fddb7206040e714f852673483f6039916e0198c863d28dca3749cf27398d3e0a74f4b45083f6039916e264847a0198c8624f84d6455913e3428c2235a40e7147853e1498f4a03982e673491e245989161c291b68e98fda3f98fa67e386ee735827e8f7872a86c8e821e784ba3a191414f4c27e88b51e31c1851d3d2c7063d240e714985566d4853e7348c86026806614280e61014f4b11e845e0079ce9039cfea3d291e203981f20269f8627f9bde0809ce5478c0a66f7876304c876145bd16e72450d34349b5e6d4852e6d951df71f9c9e14b9c8946ddcf61499d81461d9f61499a1945bdd5e1499ce1459dbb2711514373a852675e451f14785528dd451f73b851e7514c1b32f8c19448dc8e1809bd931ccc723a18d01447c4a27d150d34349cee14a9d45434c55a14c9cd9138c4e23219aee85450cf072918542ee00224050b71ffa1a5423c5fa8cd504f88797b1412c8263b5502706fa2ad405c3d20f382ce7c2500721196a9316cbd60a3883a2008c593ebc0da29982153e2ccfa2cc4f6b20e8fc218c4f532598a6628f46e33ad86e1341c65a3414f4f20286562404f3b0a3a0953cace323b34f1f21a86c93bccbd68e14eef423a3850d4cbd60a383513a7cbe22f58ab60cb8a8e3aba0fd3a4c0da4224e233ee835937dc19221f837108ec2ce0e690b608ea031367d11a0d64d070548221335c9023839af932cc0da8d04ca306fa2b5323da863ec4c3f21a8d863ab8ee930bcb7e2764c2b31da3c9307de3678085ba70c4c1b10a90fe3414c170ca81967b44b9f2309add2dbce423b747f70fc83ee1fd49af26b8b6e5b588365af4b6f20c88425b042d30b491b526bc83a615497726b80be25d4a735f38a727cc94fd29cd7ce29c9f7e5f44a730408a7223b9bd529cc0fa3c397d629c97ba2d9c8164114a7357880fa6a297c23c397d61f497c62598bde2d7832e29c97b639382b62b09b8e5f24ac32ad8a8e3ef90b929cc0fa3c397d63ac8b5e0b98e760059a965a78fa220b8b628f049b7094822a0e1498b26295425449e19262ddaa772851a76749833679ee1250c39a3eb49070dfa23922ac49a87f43070c683062cc48931698d8d1fbc2ce0e8a2a51f1c9662d790ba3cf9f211d2c41e77d4727229a2c11b4c42e52086d2527882213446eb219a2ce45986c91b4c6d2529842e80694811b4c42e5208f0a1e294a11b2c32e201a1a5137c33e137442f10b949e47891de3c48f165298e26528442f10b9412120c48204046272c58d7e5fc442f7df94a23c394a610b947217ac8c260685ab2c5928d10bdf7e5288f0e529a0224f493f6200832e10b9442157c82a41144df22e9eed136c0ce11244d32a68ed63b790d22ef8ca112cc19e17844973af881a3b5448323b83627cc83c110bda8a5248b5a3c394a683291fe1f49456517949a20d865613382b63938bde259890241e905a4388b9e1f043e33f09ed50c8c2e20a5c38a5a38395098c4fe2248501056c8028e241271848cde60d411f322848103dcc9a2574063262893d007c906056801e049806204782620a58cde13483e287c844687f85f617985fe03280f634d9f1e37490ae1a78c6a325879e0c88b6e125842e7239a9e724a3da7258ee6262999110bc07a37d85521499cda1bb9cd5057c42e05744977289cf26b09d867589d72149898a12543e313483e23128cde1d1875a6829c866f98dd2189807a3219d2674884b2112803602e9aae262820224f84d64278fea433911e3d484da1429cd63799d3112cc5e617f84b1134c3e23128cde3a58e9e1d285e617fa22600e87467219be612cdcd674c852687d4297098811e72c812671e8dca73282961bb9cb50a5c07a0a54497321807a16a911d098c11e049826273144832b3859a7e48e2109ccace1669f92386426309883e268782710f8ccde2b18ac22ed8bba681874612584461ba85e61bb87ed09cce9e337803a1d19d2d098cc4a3379c9e74b9a1a6879bfa01e87461eca1f2111a1fe37486266af858e17985fe0289d6e7579cee75f86fa2628202324812a2899d8206a8f6a166411f0499c3e7139c421d1811e7184063241815a00781260189c3e7109c623129bd267799e233787b2321826211280ba0339a922cc80663a78dd21899c5e716898a080893e42790ce1368dca7194263047874e7158c8616385e617f9c46719852632c901e7dc9ffd047cc4a6f48cde87c844687f9a9216385e617f80a27119c6637485267178202289a159018c906056801e04984823378272098811e3258d36018844687f80f71a780f61e740630988cde3258d367da8dca3129026374872a1d38f0212c8062163869e0f89bda7239ca27258ee6289855d0f8c07a32184de73c8eee1c29cd9) (ReplayFast.packedGroup 6 0xa6daea6c98a8d012c2d20129ade1e082990b4c78203e87925d5429f5fa8f0a5fb404b1e0804901ec32a543404b1e4807a03e829e1e3876e0128f0e0b4858e0bd831e82e88da5fba08238297d90c7e0ba54842f716382f60c79b8e545431f03e882e6e39a8a4a497e2611982210b904619996ae1fe90b90b4c0fa012858e0b482f72358b6623942d33c394ba58195e66e39a8a1f4929239382b657e95f257d93e62ad8bde1f1404b03e882e5fa951e012960103aca5e675404b01286665128ab27b998424a490065ad404b0ad82d26109ee603a89024209f9a01240eb20097fe3af80e90b4c2b65f694ea3828f963d58a8e82097fd0a7c7920a6c0fa82e975509cce420d741ab240915a82641a30369f22199819a814407b1e4807a29c97d22fe8f166d080f901ec07a20b87821e3876e03e975623488be068984a54796b65ff9afa6a3869636d910a580a07e5ef41a33c5951a5f996b25fea2ba2d783322c595fe54390060a2a01260f407b1e080fa1e3807a068951e5ad88ba5ff9a8a6e3929260a984251280da4229601068c0fa3c39b8e06880e783280e5068d6ba61188ba600807f6a2982e548929251380da422960501ec76e1e3878203e836201e8f0e01f88de54897ee7f69846401960501fc3621e38782039407b1e3878203e951e01f98523ac88be5ff807a03ae02a1c18ec5039e2ba022cb163e8407f1db97ea1e3951e0d8878203e8ee22379fda6109006580407b6108c5a580404b2ac8aa65129f2260a401f17fa199002c07e0228532146852e01e850a00291de74e911e73f400b1c0801e7209b4a724800a27f9c95002c04a02699f267a800a6a784b60c280e671e80ba695810e0c789a62cc875e8be40e712d89161b0829a026830a35080ea44c80e625e83f5039ccbe03940eb6f680ae32f812a1639f6e7d590fa10c84e603aa1d272840eb1e88db61819c8e0e4980e21788325c1400b012809a31b8d4200284a5033ccb634291327db85be0f6400b034818604a80a60808009012cc6e35081f2092822a0969a9e6f69c9604a80a6002c00a72885ca2899ec609c81a9002da9e6f689960129c7a12380a604a99e667b99f267a85fe33aa1de112872a1d787461d6874e0339c8672387e22cc87b62cd84e6404901a410913a3d18f6e06a81a228883660398c2632e86da438800a09f8f920bd80e9039cc721c29ca5012ccbe11b8d0a43f9ae5007cd4201287027209b4a726891612e8dd2725870a1c19ca600780aa03981f208a9bda04a85ba3729ca23328a2606a8d8e09cd0763dc40e731f8d421b08dca7288cca039916208dd10635a40e71638d8e3628a263b9912101fc08a146807a039807e08d870201a8c823509c827268dd20a79c9508dc07e039808a14c851a01e850a012c70267a99f27209b4a6a79c9a24584b6021824a0c2814e1b0829a08d811604380ba01282d108dc706192407f039808a14c851a01e850a01f897a26489861c09c826d29a9e08d84b63d24237092825a6ae407f039808a146807a01f8702720407f039870201f411f11b811d04ec74e877407f01e808a14c9b4a04e9c7a320823616385f617f9c8e728827224f806a01f9a9e70f830e69542733508157055909508dc08a01e85326d28c8235082720929a9e01a823630a427314280e609c89161b0415743e815504ec07a32f848a0f79a9e11b81390f7c48a32f807a02285326d2827233d80e6320850a09280860a69bda0608e020f7830e70f43df02b812a10689260f7893e4259f6e3c69ae609f86ee74a44a77e19bd9122c07a02285326d28272142805a01a807e6a79c3e09281820c38e0109cc08a01e827201a848a12984b66a744a7128848b1469c8212a9aa909cc08a146807a09c8cbe12284a201e827232f84a5122dc821229cad129c48e71e429b021824a7e142731158c823429136426893d025c0961d8413b04e91364268c2904ecc8234240e7022851a14b807a4779cfe12880e5047ccbe2648c8285e83d9039c07a47790d2022852e1469cfe320850a890a2da7509d4e1c39c5201f86f27468df2039897a3a18271039ce8637c807e2b38c820398e1a264917e6ac8f32092829a0b98115039c07e047408b01e850a71f808a25e80e673884a64349cda1519cd2128813a1c39c45129c07a1c09c7d04ec07e16640e701e9c7e1429f4612880e5022c07a71f84a6128807a71f850a0229cea8908139022c07a71f870e0229aa601e9c7e1429f46738899201a84a6711813a166df467388c828b69cf62b3859a4289f8e3878df21bc9cd5129c07a0399c7d022c07a71f808a039dcd21518702736408b01e9c7e142808a12980e604ec70243440e709283f501ec50a147918614f8c86149855667e9cd26d480e66a98086092891612d86c2163830a04e810e045a2be02880be02e830e0c78b3272a916601e804a450846232fa0c210a49b33f78405012cdca012413b0219cd2092850a04e81810c2c0b60c2810504ec97a73484b6092850a))) (q (q (ReplayFast.packedGroup 6 0x4e843af18188be31c92821e188be31c860648783ae1da93010ebcc7222f8112181925a80693c22088d960eb83a64ec91ee2f48a6a7f98d91365ce560ad87264b98c3e46f905621d8d931e0929d2d3ca6a29891ee89e9375245cbd25d448bf3648b9624592164948606044892e00c8936013a29247aa276060a27e2a088263b78a5e4dc80da39088be4e649178a48606245a01a36549173868d9218181123c28e463878bd22d38a6a2ff910e7c08ca280692d24ea891689b4e4729a8e1e328a01a4b48e23390a26d387e01a4894e1b1818f0a806925d365cf0a47c4d931e18605363cf0a49c4d5f1478049181c60624b89362a04d233c393b930ac92e390a2a12e6c0da37b46072e586052d5c83642d47d72a8817a28446071f58c7204486062d58f163c393724eea0ca47f92524b592e22008f168a491ea299866606689024218f827fca2752d5d3b24dd8b4a298925a200832e2f48bfe4438f5630a8359181c7d631c81121818cba0448c721f586063c5a29247a46071818f163c3937249c93ba3ac8b562598a6620e833206583724328e4639da28e2e646074ec92824dd8a6a20e860532ee29247b47d71f5a29247647d731c87d62e5a259274c92e24c89d11f5c7d62e5934d274cb722a989d11f5cc724d7811229a8b4e32e923a0cb8bfe4438f56411a2761fe87d532ecbd248e4ca30cb8bd25ef81522019db5105dd361059d1d31fc3a640949cf0129a9a2734abb2ae9f9531ccaf6313e29689d4c332bd804930ac14a89d4c278a097bd0b4ceb22fc87a20b44b7f24ba15e4e64b773af8b75044d24604493422df920a24b8b964e08b523c48f162f493924e2a15e8a0937e7ac828e44391123d59f9a7af94064c5801a4bb4b972a6a27d2dfcb7e7cc93812dfcb7e1e593892dfc1123c593412ddcbf60cfa0a1044c1123af8b7e4828b964df8c263828b764e08bea82892460cf9fd649a4c277d481112e5dfda0444b7f80693921e2938a6cc8f0a4e041132dd93822fa81124e497f62b8ceb20b441131e2938a2dd93826cc920a2d7876a4bb80524c580323138c4201088624918ae201e926a0eb91727da82aa4da878204492992ddc78a4e2a01a3c29391147c51e4774ae324b828a0a38ae24df4b6b2ed8bae2cc4b6734f8a3b3218d6e7d0a169086c21a2ff4a23201a339279d8ae20d994526fcd923088d95242d4d23b548af7f8874224b8c650a7c29e227c3ae040429f243889622988ae1e289be1e1829d190ce22418429f208878a225889e22988ae28e8642588890a1e09fae5db89e60a78b6689b4643288890a1e08ede3828e421c48b662da864258589e65f2464319089e68f14b6b5d695ca5f697652d9c71229cc57a8538d5e82d4a3b618890a54b961a1e0976a7eb89e629ca26e3828e425f6989d288cf0a54c43478998b6a0d149e72019cfe7229b76457950526fd6a261c469b0528ca9190cf0a58744676b28466763403b0e98bf606f8ca26c898261a689be2ee833a2c68b2e00e8c4633a850219049bf0e981be3289b221a68636191833a7b041d7075a0cd1b8ce2a1b849873bc8f3a3228c31245ce0a3bc48e72f08a01234c2ce5d248bf0a38bd62d590928228e863bb43ab2f58b5a3d68f390bac3aa0ba47e32ac97dd1edc8ce8b5475b0658a6625982b27ba9f211b6cbd65d441a329982b606845ef17b9c110dbc32a27989a20db464b05d80f5181c1968eb9efe2e5459b0ad8875139df4210044ab1a58de1129cbd20ca8aba816448b01a8c2910ccd2237a442f42e9f210ecc36a442831f2bc8bfd012c29e0c7804a0ec879a0a9922a48b8e250ecc31e0a783b23a5835d0ecc432012829e0c7842e39783b238d878a1dd8ea20a995f257995fe52e8b6a03895fa2f39b1e4ae8a6257d44330a7831e3978b7e508442f5f7899a3718b7639794210c7c29e7df831d0fdc32a2d1a3bd0c7c31e01282a657f831e01280fa0a9a2290f7cb520d9c2b681b43478578e328518e610c7c78a0a742f70d19b990a7c2f60a7831e0bd829e80683650e4c4468778e725fc436783695fd0d1c446876844231380227c142d301380520d1a0a10a7c04a0bd82a6208829e0b48b6e60f42d301282a60b4a01a70098450b4c04a0a98f0a70098410a7c04a0bd82a60b488220d9a01a0a7a1025f643670bd804a0a9a01a0d9429f0a797e50d9c78683895190bdc10282e82f50c7d0aa03e42f70d982f688480f90bdc31e0bd83ba57f436701282a61e182f50c7c31e2fea0e25d5878603e431f01282d20b9879e0bdc8ee70085ad0b4c76a0b4804a0ec80fa0a98f163c395fe5819a8a0069e761f491fe57c95ea29c95f656b865e067834252ea03e41993e50b4c04a1da82a6580421f2d480d61988a6a066821e3dd8f8242f911628e404b1db804901fcbd67d9404b1e38792012878203ea0ba6e382d23c397ee611960654882b62f5828e401900e5ae8e0a01fa08260042d3012878203e9b8e5fa951e6108b4682d8ebe5ff96020a38a8e6c99405) (ReplayFast.packedGroup 4 0x841930d0efc0523c282d22dda01a4cd43bb0148b9649c8d8e4a2a01a3c5926500ccb7224b803224c80427da89d22a989d60ef83ba04143771f888ee0f09f19014c37601443af1258049077c87a39587e67ee405301482d24c995c607743777df81dd042c19e361887e2bb8375014c1de8a4805200c804e89d849606040538a482d204293120149231042ca967be40534758bfa00c8052010897a0eb8796480a26604283d203682aa4c7828e6a443af0eb879a48043af2f4916a4449f9a036a2666ca931d077e2922e582d24cb81de2dd9281077d1ee077921e4ec811229a81960ac925a0ca9d6a5ef41df0b4932e044804e01083ae0778b964a0842620483cd109d3b24968bd247b8a6a0659bf610991aa2a59375109d1ee29a819649683b235f832a2bc8afe0b199864c0837222d8ee64f043b32f4832a29a81962bb84260ec43af0b4932e01380420eb93b20e887ee23481e10ebc2d24cb82ce0cf804e01083ae4f088c20e5a07207843af0b4932e0e78f124d742d322f860631c81120eb885e487925a0b493c27de9a8e4428c262e593b10b4c3620b4485f6cc93b22d3885e4c0a02e4f0925a2f4a0a64e88b3a50f8cb9217db324ec833221782c6842a0a6)) (q (ReplayFast.packedGroup 3 0x4ba88a23c2933500cda7600c804e0b481126cc9312475875a480404f0b483ba0ef839e4c9804e227930d013c04e0b4839e0ef932601483ba0e892324808bf624d8abe30a8eb2005931e2f292ea2f5828e0c99aea27c97d90e8cf0e4cd439f2dd83b905ccb2e607404f0ee8bf60148e820b383a2013839e2de8cae05c439f01383ba0e8839e0ef8052348934d013c3ba0e882ce013804223089427c2a0ca07843a30ee83be0b493262de83a230282d24cd80526cc8f0e4c343bf0ef83b9181ce4e0ad90e1109d0168124297230833e8988b2e0a543bf01482d224d8abe3c583be) (ReplayFast.packedGroup 2 0x14cc062ba8b7a0f0404f014804e3c58d21013c0320138052006a0723c592524bf92e28c2832a7aa9a8e41e8f4e4b1881a4114033013836201482d200c930e04493262fa8f0e2b89335044c2d200c930e3c5805100cc04e01482d204480324c9a29247592320658a6a0ec9c6a35f82c6))))) (ReplayFast.packedGroup 1 0x13c19e213837100cc11201380320b4849603e42d32048031044c50a313404f2e5804d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,22859012653),(3,16172475043465),(4,26757124263),(5,34291150495),(6,66942647),(7,16447755603590),(11,23128252557),(12,105667),(14,1783539954434531475089),(18,88108),(19,10068167992557082),(20,15489849965712),(24,11406619394183684),(29,2346201994620343233678),(30,3100489519739412),(31,2994940296313369),(34,17003960155288),(35,31328406153),(36,28641155216),(37,12186476158605),(39,28506688165),(44,7259957204163209),(51,1025689331325168799241),(57,17553715977880),(58,9584530784526856),(60,3753832705850946193),(61,16040144767620),(62,25814925356),(63,2003119425784651268),(64,115360),(66,4475091802676767),(69,13766483845257),(70,34290097823),(71,3842321375841801),(73,16034633436815),(78,16449636225191),(83,16040807440521),(85,11442563045424686),(86,13217241003549),(87,3842394255542788),(88,15828877659787),(89,3500891359399975558),(92,34274623127),(104,1425710415571857937),(106,1750392833345878064),(107,3501489495608205956),(108,3500961728144154244),(109,10947106513543),(113,54353553),(114,3500961729889246852),(116,917894696594268122326148),(117,54353567),(119,4476813809827357),(121,14179607584911),(122,5174290599591316502),(134,896327513966534466572),(135,1985002155293291025),(141,52776195172),(142,3771846210603000457),(152,8246431608559242),(153,6203464102776845),(154,14538715573293582),(156,130773),(158,20080191621636),(161,12252775786643),(165,4601566138550009496),(166,2995146326817305),(167,25954172462),(168,49099411),(169,13217269045277),(178,3500503713500957828),(182,33215851156),(186,33479278225),(187,17279518606498),(189,235649479706780471752696553001),(191,37587527688),(193,8670639495398041),(194,11565176787588),(199,24202299088919),(200,2069500798399181304984),(208,2182315153505402393),(209,33476147362),(210,20080732949013),(211,19524392069132),(212,9998206727893516),(215,130804),(217,9857678891561489),(218,19657937923086),(219,1749582213826227220),(220,19662099985422),(221,17141390192705),(225,11016497343630),(226,13078217176214),(227,13078217176206),(228,17547939893415),(229,13078081645710),(234,785430348292074779144),(235,95788),(246,20217631100425),(247,9858297366852113),(248,1173121464749014554),(253,5849485163033),(254,151333),(255,10700385030789160),(256,20075359784997),(257,20079519484420),(258,8142874722520726),(261,3429362633680124987),(264,4261783715721736),(265,4041993747406069902),(266,10351220965264902),(267,674479280154202090513),(268,30790488752),(272,12530342776454),(273,15829952975015),(274,15828877659782),(275,15829951401606),(276,2356470166586377715354),(281,1736990112672209195556),(288,30236770847),(290,43514104329),(293,95917),(297,1750498385116020253),(298,31998434985),(300,1015996246272198065690),(303,8211520227972745),(308,59091132),(309,207685),(310,15832234676391),(311,25144679071),(312,1967302972621474314),(313,25091881586725),(317,12805221734026),(318,16105367754923),(319,16103756617354),(320,16105367230090),(321,16105367754378),(327,12942121713709),(333,12942927009837),(343,130733),(345,16105773553293),(346,54655243364),(349,3393298446534386316),(357,10387031881973294),(358,10915890115400217),(362,126689),(363,7470928281763884),(376,1015689508846934176782),(378,34284598943),(379,12805624387215),(385,3811435706829984263705),(386,8741766837915785),(393,66957935),(396,38401764895),(400,11089407460520972),(402,8212554121028237),(417,1006502200585045155844),(420,31998451398),(422,53027341),(425,45437585),(434,5660817893910927901),(435,3419216088935441),(436,28491950096),(437,21043475932690),(438,9998210889430041),(439,25550483098),(440,124599),(441,3500503231390880388),(442,2199835731973388825),(445,4582915389474774088),(457,13288137900191),(459,59088544),(462,21318889915926),(464,32805857988),(466,1755833238796631825961),(470,5438644695569),(472,12186470390404),(473,8668437649640598),(489,6697972817491507),(491,128173),(492,4439649722866683543),(493,34288004767),(497,572496398571592980114449),(498,7984500744212),(499,2310156275844569979051),(500,66962127),(501,51468945),(502,4511425016226477739),(509,17205419656858),(515,66968766),(516,99003),(540,4155541796699674),(541,10915890115400214),(548,6597182617747481127),(554,31320526470),(555,4404043690497125026),(569,54626459),(572,65383060),(575,157477),(577,14181894275727),(578,16042559109282),(581,5119507910001701913),(586,27227160352266),(591,22278551144964),(593,22278554290692),(594,19251257944081),(597,30791803082),(599,15696547383940),(600,8952248132759136),(604,31058927306),(605,15833585258121),(608,16177048687817),(609,215649430980113407581558491593241),(610,6626779440642093),(614,66974446),(615,558200063828146558086152),(616,147229),(618,4439755275993715350),(619,6556823548625471),(620,27020186634756),(621,6238580965450381),(623,25168269057070),(624,15421656855129),(627,12942391724172),(633,2346778278894571127359),(641,185097),(648,5119330199421596689),(650,3848347807923899764250),(652,11768031499820614),(653,11757088458443790),(654,3842386738301449),(655,11759150178274318),(656,11759150042745870),(657,8423450695245967),(658,16383207118022),(659,14321487285390),(660,31998451342),(661,8388202041261710),(662,16383071587470),(668,6627467443395236),(669,62496457),(672,53056196),(675,9998211568384537),(682,59085457),(686,896327513968417192470),(688,285751209068872729145651734),(692,11970670340647492),(693,850138489812765391385),(694,11970670340647444),(695,64072393),(697,19662107328025),(698,59093200),(701,127661),(705,13560860188301),(707,17209049584794),(714,11757294752402446),(725,5660818100069358106),(729,3912961640909321),(730,17281662946454),(731,109244),(735,17141265645652),(742,849867391540517939217),(743,34290890399),(744,8988394725660298),(745,4367662907744148130),(746,7786519121491432474),(748,6697148857507367),(767,24202299093072),(771,17212950832818),(772,20149733476396),(773,1588048768432087560),(774,2165429058339360262),(775,2143215012239865051183),(779,8776879538801800),(780,127532),(783,13449173369910831),(786,31319215759),(789,20493313791503),(790,2995146320525849),(799,13287466811025),(803,19596466991638),(808,1750215465683399185),(810,53027468),(812,4903334301642531340),(821,1173121465285885465),(822,8213862748890262),(830,6836922120737924),(833,4902734380209021448),(835,923491852253352173572),(837,8530729728574626),(852,4530145099213014178),(853,16455554409626),(855,12942391724192),(856,13973452838538),(861,48883879468),(871,849723348854443881484),(879,217935),(889,16447085301386),(891,1659437721558722568),(893,10071464107324433),(895,25028816295973),(896,11565311006345),(897,16448965138058),(899,164639),(904,109229),(905,34290893986),(910,65653461),(918,8777913827689634),(923,2125490676725617083546),(932,1533796807160902161),(935,2290824376312674841),(944,19662509993503),(950,15349722466349),(954,13449173917031486),(956,11970669802961433),(957,34291182830),(958,34291182782),(959,34291178686),(960,34290130110),(961,34291150511),(967,5660997938939976221),(968,7154040715702963204),(969,203559),(970,65663701),(971,7298155903778819076),(973,7588219999861902358),(974,6128138514196347417),(975,221977),(978,7048716754164361),(979,11263474168257053),(980,11759150042456590),(981,213789),(983,3768428022059512854),(984,17273598334602),(985,199439),(986,2291115287666719),(992,217873),(993,181009),(994,595841864647958121852769412),(995,17556546614943),(998,130809),(1000,15490923707544),(1001,199475),(1003,4902700979855825932),(1006,219933),(1007,221981),(1008,19731230259248),(1012,33472994961),(1013,221983),(1015,201509),(1016,8777776389260450),(1017,11839114382980),(1020,19252870132244),(1022,11757088458445326),(1026,174873),(1027,4087720769235988),(1032,211759),(1034,1839195711235432463),(1038,215893),(1039,23932512403),(1041,130748),(1042,65634989),(1043,4584398361429312040),(1044,812829860707023727624),(1045,215863),(1046,211771),(1047,213819),(1050,25146769567),(1051,199487),(1052,204607),(1053,208751),(1058,2995146319999496),(1059,6239131256561290),(1062,201541),(1063,203589),(1065,96443),(1067,34290105519),(1068,215881),(1069,2898338867443280927258),(1070,19318913398832),(1071,211791),(1073,8777019928705186),(1074,1206513730503194565161998),(1075,917894696594267584400516),(1077,34290884255),(1078,33474843312),(1080,7444104811786046486),(1081,7516303143849202714),(1082,7444245549811274778),(1083,7732475925962986522),(1084,7570346339377648666),(1085,106180),(1086,199535),(1088,215929),(1089,201581),(1094,19593791305776),(1097,8245948693173927),(1098,211839),(1099,7859057097472045),(1103,1895035234691074575),(1106,25028816327212),(1108,64037516),(1111,6556823552086183),(1114,24202299085329),(1118,8670227180917398),(1120,181023),(1124,8055501654532),(1125,4087236378506265),(1127,19735533097489),(1129,17551300064401),(1131,8777708744311970),(1132,117436),(1136,196431),(1137,4456324981715721374),(1150,8742729321386152),(1151,66940575),(1187,115416),(1188,59063953),(1192,7367300252774537),(1193,5921439235773062),(1194,19257708261896),(1195,8600822921918626),(1196,33484826825),(1197,54632076),(1199,7085619650043533),(1200,4169151857939541654),(1202,1533796807164049945),(1203,23801450149),(1241,17488084303969),(1266,8738251657244184),(1268,21043878585877),(1281,19253279076884),(1294,61196988),(1297,27295045803),(1338,19252869607958),(1344,8741145934869076),(1345,3392910798193971749),(1346,16864778488452),(1360,12942091508261),(1393,127675),(1403,16864778488461),(1448,4583551325964629038),(1449,15836132243618),(1451,9859949053882897),(1484,25146769038),(1485,174913),(1486,127676),(1487,55939732),(1488,17556412662946),(1489,66944175),(1492,5119331988141257753),(1510,2346345296701549715977),(1526,7982882241049),(1532,66972910),(1537,54605452),(1538,60907665),(1539,6768202503454263),(1540,16798482269346),(1541,3030313161403139109384),(1543,34290103967),(1548,17271987721866),(1549,15828877659791),(1652,8988677133927586),(1675,6556273527836837),(1678,15897598187146),(1680,4023837646518253609),(1681,1182864974000693092902050),(1685,12185801661065),(1698,115401),(1699,211743),(1701,66972862),(1716,27835850399),(1719,66974398),(1721,10351220562611727),(1722,19252876425753),(1725,13833995626641),(1726,19662509981209),(1735,66972879),(1737,146201),(1739,9893138809500692),(1745,6697973623847981),(1758,6274522591290413),(1763,115413),(1796,12805221734031),(1894,16448965925035),(1911,16377276058181),(1913,1755508979623324834342),(1925,16105367754383),(1946,17556679805063),(1948,3392911073621336109),(1949,66940591),(1960,10280714513697284),(1963,13078217176217),(1964,24202299088921),(1965,19662508932637),(1966,7894104281219645),(1967,9998692604721684),(1970,25028545501227),(1971,8949636802314815),(1975,1755833597797380152840),(1977,59091664),(1980,54366862),(1981,181021),(1984,213845),(1986,13081841052814),(1988,19657938711054),(1989,30253354126),(1992,19251257945105),(1993,217929),(1994,11583989342064728),(1995,4583128831501838390),(1996,115353),(1997,187241),(1998,8036633335664781),(1999,203557),(2000,187173),(2001,26486067365),(2002,54597771),(2003,496791068624948602080260),(2005,199467),(2006,20148247366148),(2007,65898636),(2008,10383794401466408),(2010,59085472),(2011,199463),(2012,208749),(2013,54655240236),(2014,19670831480345),(2015,127713),(2016,4902734242230049804),(2017,11839114910340),(2018,187185),(2021,19662099986966),(2022,215833),(2026,65904780),(2027,96421),(2028,165),(2029,11263473901919785),(2030,19670830431773),(2031,8283611403474586),(2032,13237654558633497),(2033,10106032023692310),(2034,64059547),(2036,5480287018699479080),(2037,7982875949593),(2038,109243),(2039,5174429134292280346),(2040,125163),(2041,1750639122602799633),(2042,10068163423646225),(2045,17548607307414),(2046,11548799724179985),(2047,25028816324652),(2048,164633),(2049,49114783),(2050,8989020060222626),(2051,125121),(2053,64069828),(2054,130753),(2055,19661701529105),(2056,59063961),(2057,211767),(2058,65645244),(2059,66945719),(2061,59064465),(2062,187),(2063,59060881),(2064,164637),(2065,33609588378),(2067,13246176448532568),(2069,146193),(2071,10002063475094548),(2072,65904836),(2073,128117),(2074,66952902),(2076,66942639),(2078,10106032023686166),(2081,65382933),(2082,5912387943879447048),(2083,7982875423254),(2084,17141399108760),(2086,47270111824),(2087,3500503231660102790),(2089,109209),(2090,65661077),(2091,13246191481711704),(2093,250),(2094,255),(2095,34290107554),(2097,34291146399),(2098,66936479),(2099,54353550),(2100,159513),(2101,31998434961),(2103,16103756617357),(2105,62496432),(2106,8989220839979170),(2107,8388132652801695),(2108,10317281478887464),(2109,11841933744778),(2110,7259957204163206),(2111,5138402540597580826),(2112,96373),(2114,1750392832935080982),(2115,19246962976785),(2116,66945711),(2117,161565),(2118,8989225404431522),(2119,60920496),(2120,3428728063509945901),(2121,520033226723543752651790),(2123,4474125035286059533),(2125,16448427479207),(2126,3392910653373043239),(2128,16447354001037),(2129,60132028),(2131,4221996718662178468),(2132,25028545500709),(2133,1750639124755791386),(2134,1025201040685168336390),(2136,32123213455),(2137,14321487269511),(2138,10280714513697289),(2139,16103487917711),(2140,29975465615),(2141,16447352950415),(2144,114364),(2145,3418735867608593),(2146,16448965138063),(2147,10351839440555526),(2148,20218434833935),(2149,12674015933009960),(2151,2346201817042747686455),(2152,10351839440555529),(2154,8952246238990364),(2155,7048441742037636),(2159,4757210232670917124),(2160,7892861297381404),(2161,16035036089990),(2162,12530342776457),(2163,15828877659785),(2165,2346201810574659575327),(2166,12530342776463),(2167,16448428265639),(2169,17205419931290),(2170,4584398364664692782),(2171,7587727005261271560),(2174,3465321331036290591),(2175,16036109831814),(2176,8953903055929372),(2177,7891212029933584),(2178,8953903043328016),(2179,4204719950711295108),(2181,5280754788997532676),(2188,16036111405223),(2189,16037319364775),(2191,15691170269837),(2192,16034767653517),(2193,4584398359281828376),(2194,12805221734029),(2195,4584398364667838522),(2196,3464334175761629214),(2197,4584398367353776192),(2199,8531072653024930),(2202,1750392832666121228),(2203,125101),(2204,34279884433),(2209,106179),(2210,4221996718662179492),(2213,51206285),(2214,31996600489),(2215,96411),(2218,127681),(2219,12599194369678),(2220,8949346196026908),(2222,66972847),(2223,13766481484425),(2225,17074032578728),(2226,4902734380209545740),(2227,19661701529113),(2228,14321487273617),(2229,34288008375),(2230,16860072462989),(2231,5921439236297348),(2232,27295046827),(2234,4006810749039628455),(2235,6132957785692806),(2236,6132957785691273),(2237,6132957785692809),(2239,9857681307480598),(2240,4583551739885551135),(2243,8385929326174862),(2244,4583551040603061791),(2245,34291178679),(2246,34291178707),(2247,16867739141282),(2248,8988945692585118),(2249,8952244241743956),(2250,3140426219502459932),(2253,6133578140294794),(2254,5119330268141073425),(2255,10071468409634321),(2257,51454604),(2258,2346201392622937601567),(2259,12942524359308),(2260,1959108846417918073920),(2261,181065),(2262,54366735),(2263,10351839844781577),(2264,62480529),(2265,66936465),(2266,188199),(2267,6203451058178573),(2268,20080727443977),(2270,4583551737476186152),(2271,7516300940524934170),(2272,19535271836180),(2275,31180792461),(2277,185157),(2278,11842315641361),(2279,106124),(2280,23380216818244),(2281,20081801185813),(2282,53056140),(2284,53024849),(2285,65383113),(2286,33616942762),(2291,34290130107),(2292,17273598859435),(2293,10915891057019926),(2295,21043877537298)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26967,get4 s26967 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26967 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1c21e428a1121a787de1e8894614b8d968aa88223b78ed68a78eba24188a61c587121be828601285ae144d026144428725181d3162857a05f816e0fb8cfa0a181d1241c6d22fe89060f1892220b87a62978a6a4de8f8d1f7e2aa3ce421f08787de4284bcb3c398a51f7c7a21da87761f74b1f2a887d605e86b2602808e09d46cf20d886a65d440f559840e3c58f5a566421f42887a208786ce1f7d0d20ce93463c5939d0ced04620a835e38a8e3e3ac8bf22518af284699d22c7a00a1f789ee8ee8bca0ce84f5401d59a3c595651b3cf9a1b34f5b4838aa51b3c2d21e88bfa2368e362bd8ece012815a3a98bbe8f486ce0f4800a14e9d56133883261f46cf0cb8bd232a814a0d68faa416864261f8f12629464321686c90b4c2d2633440f5678f12559421f428878a806852e3ce8f5a2088ed63ae8ea63b78e2a46c89461b48bd20ad840e62993a60bb86ce6648a96345889e2938dd666a86b635f821e5e9440f0cb8bd21e88f0a218939e6289006103804a201815219086c9103c6ae2078a4e1038a5e7f997a13cecf3a56751435948f1259f924a3c58aa659e513b2a880f137dd19e37d464b2a88caa1928a01296ca5a00c50d344e8f12434513b65c8f0a65d51331a8980910cca9610c51230ac884e7e5511f05aa09d445d8a6137984543fd8a21379841436ce5a2cc50d365d8f1666f50ab054834d428d0a242a90d280e990e3c59939434d5c64c68aa664f50ab4288822204904664f50a33c48f0a428990e5719971428c8128aa993905cc1727fd50973838f4d156c7ae01245530548211153c54e1549dc61569b89154c5521559bbd153dbce776854e7a5481f207a289295c8ba36e8a55413d01641350934248f163c498b1424d8ae3c398a9419cf123c593bd410e37a5e350173c58f0e5eb4943144857a012452f1af852e20989427eb857914bc82214b4a4b019898b02a8cbe7d3488f24d888d14bc52e1af9809151c93224d8a4a00c452f25086be40590420128513262906614b85121519da514bddb214b9d95419c98a550855279c504312ba241146c51a012502704d8f623b5501b04d8501405cede1af804a1c4853516bc8ee248871214d85ad250e00e1af894230e8c463568de23768aae404c7823a58d35250c942204850204d944632a50074e8a31d3e3ca4e8c749432098ede1c489413dcc3ee1528e053dbcf0a5bc4f5b7cb98f13d1e3d23b54a4f3788cd237a488f24c8a4e00c46df22386dd3cecf0a56649075c88f0a5c7454b36e8032897454334682ed14acbbe25c82ed146c52a14685421458905150c51a78e85426e9451b151854a1469b9d293ca92293450f002853a1439d0d14ec00a73b450f1439c9d0eecf3a0ee9c9e14e9b653cedc828db9b55050c4f670481420e14f3321b807d011ceae0cc886e7f79f7900ac04600a81813c6d67a3c296753bccf0a5864eef132a37d3b1cde237a8cd20bb40f702680f5365cdba83947ab3c294791e9c2b22d4887d105c4161e98d961ea9cd53a1ceca846436b24ea3a10c7cf763e09a8e445831e0da45334468879148c5223a19da214c9b813a1c5561499ba1148dbca77585227904e632d690b27e69815078c13e0784e4731e847a7a84e271d3844108ac22a83e4e1f0029b6673b85227274e1b7d189cd270d5022708b3a2d195a1255cbbe2554d971e99d19364df86008a0f9326ce0a4654c073018d61313cc4e6b547433268c961d04d8f7bd8d632f49169313cc4e7804d232aa83c1342c5ba1729e0932ec57a262804932bc64e2404c734169079313c47a7634a7b29e89ea7ce92b5057cc860574c2f1849c1130ac5b219f43ff16783fd309c82a0124c0b2eda3192dee3963424ac7103804908cc2328b74abf169a35d03bc0a607f80ed1b9c0862af8ac604c86e52c3cb0a2c349071449bc114ac52a2419b9614b9ba9241c55a14c9e1914adbae788852a79647572418b7a0df823e2448a8a0f347531d487562da4b7b0df823e2448b7a0f34c07460a01d2e5cf0e6644b7b0df891208f80512ddc0520f34b73235a31623847df47188d51f6c4020ef9e89124c7de1f6401f124801d269dbc677385567a7497725b89a625d8a012d3cc6e32d914a7cd8d091eccb2e1ec4afb172a15928acafa28a4af3251a0bd1f8c0821f84aef017a1bd2b8cb5e5014abb2d18f392a9c9463894063320806122fcc86854462b32488bd04ec62a04e49f7089a2f527ccb463bc498327d8981053c4c205349d7126a235051c14635849d389c8031251e28600c465b199865a03e494305ea34d234c85687e48bf020894522dd1c23d448a32a590d9227ca7636a89ea7bc90f628289522539f860bb904921fcbd22ae487b202a339217c0867e1481b14d858a01247ef021813609381811f9c8fa7f447e33249f5a100401f02e801d18bc62e85d43bf3219ea10eec53e1529b490e3dc1213d833a0e343b3321a1690e8c622862439f7fd8b2e3e342d34bc92f63c48f1663d8e2663c41132c98c2d) (ReplayFast.packedGroup 6 0x1b4811a64a98ba154991d046d2921b49a8a3ac91fe1f481024a38b166a597f20de8d7e2c389de046936e0ce411b199880220d89024209f9a41e90be0469f226388afe0668a410dfc0e602286ce61a837e3c5989d0dfc7d26258bde47f92926a2985e1b4988e0ad8e4e04696ae0df87c63e581fa2e28f5639b46cf2f286ce3c58c151b3d2921b485aa13486ce3c3993d1b3c6661fe890241f8f5641e905a3c3882a61186ca181cb920a145ab20d885264f40e702283a665c80e680e83a661f990e16aa0ba65d45ab0e995665bea2ce3f591ca3f1905e2198e4a3c28eae3ba8c3e65b86ca35f995e03e872e2a283c21ac8de1039c3a60398f5115fc81683a40e7039808a0e9987e65c95661f4995e47f9a8a4a498ce65386d2154c19a0dfcbde2d796ae29989663e490be2ca8605039c3a6895808a0e9987e65c9566039833e6a292923af849665386d2036837e3df9f9a5aba006633437f03e837e341819a297995e2ba8b0a811437f03e865a15440e70e9997661f990e1b383a639280e616a80f9039ceae1b2905e46e8a9a4a38c3e3ba8b128d4408b3d680e679da0720e98089039c0e63d683a60df857e5669a8a3e8998e2cda03a5c799be21582b27e59a8e41e993a1f5880232b47d766f971e21587d65c782b27e58fca7e682fa038876e5e847d764e880266f8eae5c788560ac9f963f1905e0ca87c21328fca41598f2237a3d62ec81dd15fc0e633f837e0e9857e0f086d20398f5a6a2872e3c397221f5999115fc0e633f8f5a0df80e615f890680e993d241d7226a299924e993aa1a88ab20e983425e984d203d89062ef86fe3b349072ac8aea2c59a8a1a8916660280f62938da23498bbe8c79a4515fcf0e039437f0398f5a163857e56699be6a2929266386d22d680da0df993a43f880a19c863b18ea00663c463b0ad884a414437f4a486d25669a8a66380da2d693a24e7883e0df98f2231863a19c90a118ec6d2566998e0368a9a07599a62999e666c58696045437f3ab883e200832e39582b60be8f927e6a026416912a420a3d61f08eea240841a1328d7e193863e18e837e040457f0398cfe0398f5a4a486d26a2858e3c39992036857e445815219c89063df9f9a5ab8a2380198f5241c21208881862978a6629599a915fcf5a039857e16ac82a134457f3c3993e4a486d26a29992036804a19c811a2419a8a66492921b48a9a075916266a411b20096ae20c90b9039cf5a0e980e615f408b046808a8c8411b16a811915fc3a665c95663d69976392857e28883a65be8eae7de886e3f591ca3ba8d7e459ca9a835805115fc57e4598f59428c04a1a388c60b88bea1b8882a3b5a29e46c8bb60e290a20bb51670e99a8a65395664a486d20368a9a075995e458ca66001876e045457f0e98f5a65c9a8a65395664a486d2633857e288e03a643457f5ab8f3e4688f9244a99763928be22d7857e3ab8eea35f8a22012915b1a3a26e82b8dd9288d6ae3e58f563e48b5e0a18b8a18181d628850a32e98a4e3008cd93d6c3a63d690a23d683a68954f5b83283a63d6914389590a3401904b3c390d266e500766d8f1266f4f5b0e98db68d986d23d6a07279d900609d82d23c5971a64d88021088f6a03580da193979e8a69989401d006565427709d99b53d6c3a63d4c27665b4f3b19d9cfd3c6c19a3d44e6f0cb88020d64ddf810834d34cc80a0124d233489f6933fcf0e5674c173c399b9288c96665749073c398f50b4c2d263b431f8b281920c7489f2a4a2d11c9cbbe2f087e910cc36683485990e9c7860e98102204878a09d959659d939a4e583a627089066628a9614b86d222799a2288979e0358c165c68bf61c986ae209904a8a784322938bb62ef8e6d1c9d93601288221c98f460aa989d31ccfb27e6a10d288cd321ada11d241c27664d83a625e852e24199a227a8a7e03d8a0a1a786ae892989e0aa8049241c2761b489c266d882284089050e9c81224684d20e947df065896629990c90e9c91a09d99364e5939a56587de5c683a680686d266e8ede3b58e0a14a99a2288998a2d689068aa99b5288c27624693964e68ed614a99a23ad8eba2ef86d259d8a963458a0a847869e1ab8912627804a364886a0668806709452b29f90f68518529241e01a66e8e4a24148b730f8d8606688b5241c7825e78cfe7ca9ff91f7c36214b83c51f5c75a66a40f737a8a0203d8a091bdc34e815822109dc09e09d45af31c90b509dd142806967e2fea2aa3c6408f2a886b205e839a09d830e023440f05f8412162408f2a886b21f5839a6bd808d09bc67214c421f8328339027c21e103826d023c08e027426f82e8796434408f09d826e02383a2377457f218883265d440f1e1821d027c09e15f42ab13385390a1c32e288421f08790a20a182aa36d840e8d9a2ba411899a1b48b2681a882a0128ca229a99a63c5995d0aad0d21038af638d804a3b38bbe16b86d23288a5e29b8a6a2808a0a026802a7e182aa83386f63c4995d16bd13234a8649)) (q (ReplayFast.packedGroup 6 0x650832e63e8282568a0ba23b81b652a884a0b3841220aa29e0df9092236855a0e59e4a1aa97aa87687490dfc1aa4eba26e38a8e3e152868e37893b22e9882a06c884a2f58aca3b5840e2a58bbe0bb950a3468a0e5ea814a0df44130cb81aa52a884a2f5826e61241b706c81aa63e8be22f58ab680e99420cb8eae06d97267ad8fc63d590e609ac35a099c9de1a641b706c81aa80e994263e8282568a0ba23b884a4ec839a0b381b6612826642488da050a121099d3ae4ec913906dc82a06d41b306aa0ba09981b21dc82690dacece3a986c909ae0ba06a81b209a994a0cb88ee56a8a8e31691963d5972e382907e89b98520bd98b220d8f4d0bdc3222f18ecd09ac1b282e81aa801972e022877256a41b382e81aa09981aa82e81b252c99026708b3a4ef93c22f5a03a652832e20c872e614882a3b5a26e2ef852a38299b229a8bfe89a910e0529f020da8a0d06ce0ba06a81b2099c7fa20090a665241b382e81aa64099c22ce93be4f08bd680e994a0cb883206c972e7ad82c63f19a8e21f8f5641e8a5e0d6814a09998b27ed97b21ae8239099ca5e4ef93c21a8823b32a81fb2938bbe27b81bb8c78ecd06cc1aa82e9902652829a56a832e4ef93c223b839a1e397b206c98b223682f506cc39a03c81be1a88a5e08e826689a416706e81b2059841215d41ab1e581fa82e88ee57181aa1a9a0923c482691a9e0ba07e95c606a88ee82487761de41ab23b87d655694e60cb880220ea0921a98e3606a4a237ad89a338382411decf121de43f70a383f507ec79607e4907212883e62f48bf152893683b803121ec5566d7473b1aa80491cdc32e0a1a11642d467719d866619c97d519dd44e195945918ed8fe5eb841e62b45331e4804a8e6853107edf7e07e42830a682810dfc67636742832f88b462ad97da0ad9aea395884a0df8f923e59f9a4388926322a02644a9f028f5873a0a0873507ee0ba80e81fa3c486391fdcbc63ad838646b8b1a2cb8ea118ec1fa18e826b5548e363b38bbe20f88020cb8bd62bd879254694f219a8d9e14c814a32a93d507ec63a556832e20095a638d88ee3b381aa2f1883620c95360c8954506ad2264888bd62b28ece2ef8eb646b81aa193980a84780f637693de5608a5e29f8d7e45aa26a564910a07e826906acbd636781aa052a3b118ec63a3c487d71dd87d51f7ce0a80547d72d18bd638d87923b38ede2ef87fa1f598c65dd8ad64b2893a2a098dd18ec63a1dd87791f5c28e5f682b66ba8e0a0df8f963b3893a3d58bbe8e08a0d1dec8ee2bd87927ae82a61de98be5dc883e2a3866a446477b6ba829a2129f9a1f5977d18ed9460cb88020a6919663f8e0a39992b21de86391f5d08209047d33a58edd1f1c85220f986d070ca920708a511e7d84e19a97ad1cbcbd609b428333382811b5d08a03597991b3c28e6ba9b2619646a71a995a50fdc3f623d832a2f583563ec9f9a3fc46a75ca8c5a651411b0468a8d136cb3210284d90a0cdf22d18be22f58ab62618e123aa91763ba8fa635186d60a090f1196cd3242a80490c8c8c60c8463b65195a666692ca5eb41eb3958be27ee82c607a462719584b117ac32a7ad89a221e44237ad88463f041b789ba29e06d86b220a86fa1c4871640f857a16283ee0594277108827620345ab8c78edd15fc32e14c455b62a865e1e397a9154e26e01244233b2857d0dfcbd653a900a2ae417305c83d208f837d0decbd60de437f60788c22cb9f090dec34e39b828e5554343571a32109dcdb200c424319a8901068e14e32e411b20d9119039df4222f408b0ac832a0a38bd63238355013e0ba013959a039808a628811a5c7884e4e8939e0e999be4018fa280e88e264e88023ab86ea610882a3b591b274d82ee0f08c021ac8a4d013c11a039808a0e981a2536952a0ca8f0e5678f1656587d23ac9a8a5618fa255d804e0678b162598fce1f78ef64328dbe1b48d7e2978a4280d89de32a825203d41a304680e602281a20908f16627971a3ac91222139a8e41e8f4e1564243068837a03941a3039811a022a0ba2f281a23c397221259122213909601241a316a8f0e64f97226a2a2ce1088b966a38342036907a5e986d23d386a6611411b039808a0e9811a068959a628827609085ea66f42434a484966a286d2610865a663880a2d680da18e41a304680e6068837e3c385ea56741a3046833e039808a0e981a21548eca23087f63c58172006981e4e683d22cb8e867c2823e0908dea349879d154c08a039811a068837b0e99049068c5ea4a484966a286d20128bca3c3999228888423d3a0025ab411b039808a046959a64e8276628837a66f87d266991fe4a49a8a63c86d2068998d0ded8a23ab92921b486661348836200890241e905a1b2882a610411b039808a1b3811a553952a0de837f3c595950dec83620087d256192926a286d255d86660668966299890241e90be4a3862628f411b0e9808a03986ce0df811a0398f164e583a60228339046c6ce1f491fe4a49a8a) (ReplayFast.packedGroup 6 0x6509afa2008eae3f180463d5905e1f084ca390a26e012800a7519d5676088de099872a45d8fa68f7827e0d39c62052871a387436f0de82f60dd8006014804e670972e6528bd20ac9afa20e88023f187a60db8f56297828a39b973e052999e29892b666c42f70dd80520bda2450dac32e16b8f4d0bdc006014804e23b83767f68e4289b804a0bd8f124d9906665283c242488363d3907a41683690f0c1d62b799b26678a6232883c252c42f7001805201388ee0dd8e4289b804a7f89fda4ec93ae65082f642484fa3b382aa2ef83d232a82520e742f70148376670800601388ee7f6994220f8e4289b804a20283e252a867210482f663e441301494aa001804e0ad89024209f9a0249f2266543e3014800601393ae4ec8e420f0c6a20e7caa23b3895629398110dfcc4231788bd0dec00601482d37f6804d078c3d21638eca230833e109839e7fd82d21148db20b79cba0788592737437701480060d1c272013434323b83390bace2201242d3230817274042af7929dee1c287021bb87061079e6e76b9e4671d93d223fa3a5084c93224d8a59014c05208487960dd426737c8e1508ec8460f8421301482121dda0a623b83ca23c88ee2bd87927f6823a0a988de7b3880a1c19d35084c006014877623b8af61e482a6027821108ece5e0d04213202971a63b979e2118a21014df7e014407f1858dc1014c23a00180520998f121e582ae01f821223c87760a2890662f88020b4421323b85dd01fc8ee0f482ae212807e084880223c828a0b4c7922bd804a8e681523778901084c8f24c8834501fc84a38d8b7e64d939656588022bd879260fa39a5e7815209080d64218f82084807e3b342af1b491e60d188f1099c05208e80061e5837a09988ee0f4906a3c498ed099c37a23b83d21b48f120ab989e15d866656582b6212890241ea02621d82650abc84a22e84de60f880a2059d35014c23a00182ea014407f06187f5014c052829807e0ab82d20df8776104437f01f8bd20f08af60cb880220c85310b4cbd201f88f20a2947a4f79ebe3ec9f9a156877651942af01f88f20a2994652b95a68ed999a0368b5a0ab877663f42af200832e20c940637b8f923e59f9a2e4905a3d590821f0834e24085162bd984d014c0521b4809e23b9ade23382d243599360df82ae627437f19990d662742eb001837a2e7805108ec2ea001823a0df88ee16685df1dd82d1166cf121668796565459b3c482b62128e5657199360cb88023ab8e3689b8792012979e090907a809905a44a859a8f587c23ba989e10684ca35f81be8c345772028c31156cb52501441323c93060d143c323c93320d1c7060d1423b00182ea08e80520dfce3223c87063b7423b0ba82390decebe3ca42af2668d7e6b7882e3ac809e1eb804a1338f4e41e9022177841e099c7925e7423b2a9807e027939506ad94662b84ce613407f23c8e323aca0a9014c09e66e400701f9f3208e807e23b80062a68051001c3c20ab81aa80e95563ab880201f823a538832a00195320df8be22f58aca2ad84d220a804a1b290623ee90ee09983790abc23a0fd82ae001823a06a83f65b383c22d1828e0df8bd61258ebe34c804a1958ece38289025cd8ad90f0c23a06aa0ba5cb83f656a423b01f823a80e855a80881aa001841201f8bd62b284d21fe85ea0f093da55595323ab873630943c301f928e2cd9a8a2a6800606a857651d9872648992e19983c117ac4d24a38b126a28a9a43d89ea7c592b629e895a03d85727e145772f586a5156c07e808823a15643c3036828e2598a660ea86f624e814a284423b4a4807d001c07e7cc807e23b823a00183c2040400780e85762f8823a01f81aa2f58aca2ad8a9a075928e6a28b36134869a4f69556563832e3ab882a001804a1a5828617a80f51a6c07e6a28bd61a686a72b58e9e06cc93a06c469b0a387fa06a9476648992e20a80da299804a84b86721bd457708e855b06aa0ba56a94b282ea03a06a994a01f9a8a15d423b80e807e4a482ae15681aa0fd921a48795562008eae01f9a8a80e92921568be206a81b61a88ab22f58aca2ad823a602814a192837a17ac9de83f42af15681aa49f927653896ee0a68e9e20f8eae0cb88022a38faa41687c235391961ef8df23ec903a44a8bd62d18ad63228be2384898645d8e523e98eea8f78cc60ab8ac115dce92667455b06aa0ba65295aa316972d104c85220f9871001d4f607c957e0458a66037800506cc9de280407f06c8f1201f440f2a1898225ca31d01fc1aa01f8802650880a125984901fc1b23c4807d0dfc85221596cd0a0c83e21596ed06dc32a0cb96ed01fc1b606a81b20a09726215807e103428382e81aa06da0066508282424837e103c772568428306a81b680199421dc81aa0cb88ee0a0437f06c883e3ab832e06a8a8e4658faa382905a89b86ca612428356883224658bc681941b706c8f1206c81aa63e884a82e8bd623b81b652aa03a0a0972623783ce17a9d3620a98490a0c1b206aa03a))) (q (q (ReplayFast.packedGroup 6 0x3d390827e682a64be83390a9c0460b980526ba83450a8c16601280063c38f1601182e6046805265198fe05c829a3a982770138e423b3426f046836e62b41ab046827505cc8360da416713280460b9805205983f605c416705986e220a826e046800649b8f0e5ca91b23ac81a90a5dd4a16f9cd909dc36e5ca426f132816680191fe01182e604680060148f0e89b99463828e4220081e30cb919601341ab109a315059c0063c58046059836e0cb88020b9811a01481aa63f827289b8c9a01341ab01181660b980520a68173388804d059c04600182e604680523c58f0e0598eb220aa02a01383f689b8e0a5f698be07896dd059c0063c38f160468496651404713280063c380461e38171011c04609d880a23b855e0a9404706a827620288021fe826e05c811a00193b64ee94ae651984e3af82a20a581661dc84ea1a298fe258a3120ab804610686c618f87f27f282f738f8e2a1524297001811a05c81aa0ca82961e397ad0abc11a00198fe25882c681e9eb50a5d8ae1dc98fe258887106ac27620281aa046972a15796b109dc2761dc817109de0ba09d8172046800663f89628c482c67ad84223f29102415873e8c98b421e397ae1e7846a813a26d09dc11a06a972a09b94168d981721e3811a06a96de5b2884223b9692197841e0e4a03a23596ea77b880e1ac9d9a77996b109bc172046800680e826e09d88027ae994682999362d082960ab877262f42af0018e4e7ad8fca4408db6456429704693220d0427705c877282e826e80e81aa04688ee07c83ce05c88de8c098fe74d842220a878e1e7426f80e81aa04681725ba827609b87725b7426f0cb880206a811a23b81f20f3817220ca0a65c68bd609b96b220a878e5a4868e3ce427704681aa5ba880223b81f20f381725b286661dc96ea5b2883623b88d674d9d021e3882a1b0423f81c972906ac0063c384ca05c81aa08fa0ca046827652b93b64ee913909dc772202811a63fa3262f58276651832e20c826d09dc33e22e8ebe205a1e508fc4ca06a817208f804a1dca0ca04680064ed93ba651896220aa26e8c991b23828e2a2d08bd62e98cf63a2918e3d59f0239b8ad2052893a7d787ad08fc4de01241ab13281a908ec42a8da8d8907ec832210986d06ae0ba07e8172142811a80e81aa104994662b82ce3d3836a41f8b923d5828652b839a050853907ec4ca05c87720eb817207e855e01241fb0b3811a23b984e236994610488021eb882a1e38bc618e83968769df5078d8fe4be827505cc0063c384ca04681e2569a36604681725378eb20ca81fa546823e54b8e76006a316195884e6c7955235f958a13384b105cc0063c3811a08e84ca05c811a569a0ca04692120d041730bd880a04684ca23b95a605c82963b288c254f833e1e8952e114865621082ad0bdc1fa01241e30db84ca0bd81e204681fa569951a4f594de39d86720ca9b1e006a2ba56295525fc952e067883a35fa1250bdc1e2046823b13291fe56941e307884ca07e811a54693d654f94de202823908fc1fa046951a54f952e537880a1958421078c4ca078811a83295a5078c4ca04681fa23b95a654693d654f952e2108f4e078907e5548f56181836907ec0063c3811a0018f1615795a5046c0063c39b8e014811a0bda03e01383f60bf82f680f837a0bd9b8e046a03e23b83623e88b122aca0360128aaa251a0ba05a922207e823d0dde36203d8a4e3688bbe06e423f55683620dd88ee238953613d84ce1959e1e08f9f16706819e56441fb44c86a207e86490dec82a2ac855e3b586b289b92264888eba3e342ff20585dd0bdc482046c36e82e82fe6e38052046a0360ed804e4a488ee53982f60a692ca5b8876e5a642ff82e811a4a4a03a5bc411b82e9f3280e9b8e014804e046947a4f7829a5199a8a52592ca1db9435046c11a80e86020128d326e380520138bd66a282fe0cb82863ea8fb242f90b20de828e1b38b9a1b5876e637437b6e380066a2958217a8a9a56489662999ffa53e869603d8a3237842ff6e38052013955a0a3865a6c98379046df3280e9b8e014804e1808d3219d811a6a282fd046d47a516811a4f742ff19d8d320129b8e014804e15f828e1968fb23d59f9a41f82fe0de89020368836624457f2f59536556883615f460320a85df6e384d109dc8c209d437b0de955908ec32a19c823916bc96a25d4267332889103cc37e03c416b05a826500ec8a600e459b2c887b1164c52e469437f24c837d15dc066391455b089885d14ccbd62ae406301a8061145c3a659444fb2a18981132cf1600140533a08051109cda63668db200c8c65033c46e033403b31f8039104c7c627943e331e913d0f0d73e1c88add0dec94a6494377556883a539436f3c380050bdcd225c340470b19fc67ad4007011805200182f67cc804d0bddb8e01142833658602833427f3618f19099caa27d24047011a0a6014800602799b5011c0520dda2460db8f1201482f60de836e0a081b623b83ca0dd80060139726) (ReplayFast.packedGroup 6 0x70281fe08b9dba3b9818b2039401020c4560498cf60f584726c39b126719a8234f8c8635c820616c822e451914e4559f7229789fe6bf906e43e909e40d9b023b988fa18a892602089be362868224f818e06281963308b3e3cb888a0af899d0dbc24672241fb07e8de10a8c3125414207115812611c9a826c185b20818a2608b9afe3b988fa26f82a21a042db0b69aca11f9dc50b6c47611c9b09046c46611c845a6b5406b01a811a6bc82da0dacde2142881a1fb8cb90d1c24673f42db378881a0469e5a7978d3e76a8c8627f8d721399e4d046cde220689fe0469e9e77382fe7a38c86100829b7dd8fed046c81a01a8cba046850a0a687ee6b2429b142881a32e853e1fb9b0d046c81a27e89fe01a8cba04d804a05e829a68d9a327729aca76f8d3e3208d724519f727db90361f99dba124811a702a19276381fa376411b186811a8bc429b01a8235000cdfe451914e7db9f3e10083be77e8002169a18d08dc81a27f82da3768a9607e834608d829a3218dfe30491461009f6e8649c290d1c4c28af42db6c39b021398dfd0b4daca14f9b0d0abc31272242a341d90350a6dc367a2a1920fe840108ddad62729cb613083124a8422f18389d506ec6e6672406b378806a76a9e5a7978d3e321a37215a8fed03fd8323bf962101ac81a27e89fe03f822e01281ba0bf82367719dbe01a9c0908dc53e0ab9e9601a9e8908bc81a27e89fe142817a06c9e9a7739e8e26487e103fc81a27e89fe0a6804a0bf81ba03f9dca76f9c0a34f8c8207f822e7638abe08d8ff508bcaa20d140ff012881a27f806614f82ae7a28c9208b80fe781422f206804a14f82d207f834506ec04a0bf8eda2978cba206813608b836a68c9dca0a88d3e76382da06e8a16364436b01282fe3b68cba2068136019853e6979a626969e8a32482a27818abe06e8ff6285909a24f897e2638d922af8ffe41c85a6061804a206813618682da6d18d3a2788d8223e85023fe87a2430888622082c61cc8f350a8cc2e85b83420cf9fbd0a6c81a27e89fe32e8136142817a06c9e9e7738c860ec8fda3fb8fde7db9f7240b8d7635c8d3a0c99e0a0a8829a0d1c49a4f8432769a9a6e02a842a0ff858e7a1849214142a30c98cb906cc50a32e881a04d82a268d9a327729dbe34f8c8235c91467dc9f6e40d8abe06c87e67639c0a0d19db90a8c50a32e881a04d80661f68fda3fb8fde7db9f7240b8abe06c87e60a88dfe6979a667819e820d1c3421848492046c382046406b26480690d0c6128cd432712681250bfde9e14f9dcd0b6ccca163861a86885966d141bb0128cba0b69e9e2af85a606e900234e907613f89be1868ee66d142db14f9dce34f81b90a9c2a676342d30959d450abdc2214f9c350a9ddea14f9e050a6c0661f68fee7dc82a207f9e4e796829a79742a370a9c3a70d829b3249ffd0a2c086092830909bc5f2356826d09dcb7a122426f158a0dd099c79a045424f08185a240a867e7e28d7507ec0ba12781f908fc3120f440ef10a80027a8406b01a8c7603b8a0686541fb021824e88341bb2afa36a09941b307f8c29059d612059963906ac1aa8ac9646212962506ad63a597886258a417306a8172583883258241ab58e9612216962905cc8362109625059c4ce03e41434f580de55e411b15ea28a8b89fbd01ed4462808a0a026895e30e8565014c2e205040472ad853206c8ba9005dd4621e9c89001c16634c84ca01180160ac816604688ee01e80063ac8e76012801a3be882e2329f966a3907a3d392de0ce4007005816601180060b9811a01488ee3c3804a0fd93b64ee804e80e99468c09afa6a38e4241e890219382a101ec11a01182e6005805205c83f601381aa01e8e4206e92fa08f41bb00581727ad8fca7e682a501eceb204680460b988ee00583620f280062d789ae235807a74d8efa0a2870a0b641ab01182e601480160fd82d105cc0060468f0e80e826e07e98ad005c4ca06a8eb205c8f06046801649b81aa05c80460b980525b781ba5ba829a0138e4208fceb28ae8e3a2c58e7239a88ad06ec11a00581aa3b8823e05c41ab132801606a41731328172005800604688ee49b8f0e5ca801a0ce417300580060468f165b2a03a07e401705980460b9811a001805223b81723c58f0e012880a09d82e223183220c98bc600593b64ee82fe01391963829fe23b482ae06e42ff1b88e4280a8e3a7f88c660abce7a10e876509dc172832826f059804a20280063c38f1601182e604680524ed93ba63fa03a651829a20c804e390826e1a5827624082a319c839e52b42770018f160468f0e011a03a65182e6014829a0138e424ee93b64209f9a2b7839e66696ae52b426f059804a20280063c38f16011811a1e7901624090827e692aa0388ade6664173059804600182e604680523c58f0e012826e80191fe42484126518f4e05c907e3a98f562a3827509bc0063c5811a23ba03a07e92de0ce826d07ec16601280063c5811a0a882ae07e883662f42af04688ee)) (q (ReplayFast.packedGroup 6 0x375454709486b2357429704790460a544bf5fc943a47e42970a582d9047c68e1a8802e163804a0478dd212f85463448d1e5a9411f3758a9627f844e3d2811d12fd04612f42830a086922c990ad12fc68e0128dd216586a20f584923b580062ef8a020268762060a0ce13984be17785aa289820251f45f333aa13611280360068e05092c24a021a1ad17ac91e14745df7829dce1179b1116dce82306826612c43e317084fe32f85ce3a08d0244d91060f885b5160c58216842cb3148ce22da80b60b28105175c5c2173869e1ad8dd629f89fe03f844e139848a26484d645585d611e85b5175d7625e5819a50a45b77729d9e3508d69160c912147427717084fe11385ce32f899209d4527773852678f453b30d8449130c53a7a69c321769e7d100d1464539f567cf822a1309d9e78d847a10044c313085767738c5670244c37a68c5670c422b1309b1103fc0c208a40cf12c80fe0339e8a7a38b666c040cf12c84023248fee7dc858216d9e9626480cd16dc4827b29e3d047c5c213f811e03389926c3411f04785a71699ac9113c44e7a245a316d85a104eccea35685f23738456877844a04e874600d8e0600687268598dc1173cc6e31e9dc9170c4ea7a5459b13f84e6307859a16e8c7a6b882022658a4916fdc8a72d846275045b716f9c0e16d9c1516fc5ce1709de116cc4b2081820216adaca6c385a71499ae1168dc2677d85ba78a459b7679d8e16e9c09165c4227a4454350e8541161de361719e7d160db0e6c4914a6c240ff7729dce7719aca03f9dbd15fd75e5db8f125da456b2eb8bb6695a1ca87380ba04382d627192c1159de2a76e85267a0449341390410a5c45212487560a5453b14e847a6c49a821769afd14eddce70285da76e44f3457844211184f28f38c3679a44b312c8c4d146dc366ce8556702450376e9e821559bb511fc442111803668e447311c847e1559e9e1759c35005c75600544ff0689e0513addc61499e3512cc4b2118846e6b240cf7a79e967729e3a6c39e0631e80cd139dc36137dc0a1499c15132cc7a11ea0f215d44c36b88c566a044b37719b0a1179e010a5c29672d449312c849278285b678f44b378a9e8616f9df512bcc0a2fca2d63c08b168ba449f8af8a8602c449b87687b6423449317485c6778448334f8d6e4528c86771447f77385d670244776e4855676344736f185d66ce446b16189cd119ddc21559bb9029cc4a337a1ce70d9b0e0298a260808af9114c4527829de21729c0d114c45234285be70e445378f85d6705444f76f852678b442378c852677041a37638526778406b068842201a81a26a28ed62ef8dc67b980f510ecace0e941a35ce81a10efc90e73f437b1179af1068dfae0ef81a20ed806a32e9daa10e8dae36e8db618580320de9dea118890a795443b01a842b42983b10efc7820ed806a0f58d9a36c8da60c5c3be3b741a30c581a2108ca9a37a43173b78e360c5441b86a95d10fed61a5888f1258443173b783b601a83163668db236983bd0c5cede0ed806a0bd83150efc0328c743170f5852e88283be0c586620de43171e083d50c0c3160c08b310f5e2020dac36a3c58f125a2436b5a08f0e5a141a30ed81a20da80690edc3e60fb8cb90dacdba00c8da233485a9068c1a201a836a5ce852e50e8cd23b78d366a283b60f58d9a27483fa19792368c743fb57695d23c595d50f5c37a197a2010edd61e5848f16586436b0ed84ae01a81a2206817a85041a3068a01a50e806a3348ede0da8e360f543f70fb8d5a43143d734d9a8a882837a19883bf5878ef2588437b576a1c2577436b1e081a301a8dc60de8d2e411806a3b7a29e0da83be2fa8aea2c28ed63558ebe1c481a10efe20219990910edc4ae32e43b332e8d5a06843830f98e5a3f886f2303437b0dea32a199865e4f8437b58495d219893f10dad3fe5008f0e4fc43476218f0a62043430d0845a11a9dc50d0dd8e11d9e010b6d09287a42bf1888a450abcbf63e242a333e8395020c0826fa407f3568cea01f42574d993ba4d38f0e4ec423b332823908bc13e0d0420750c94363c2942d07ede0e77e8ace71b418b160851901adfae01a41270839d3d03fc9922d3408307f9ab101ac06a115808203f81fa0629dea84e9e5637889ca049811507ec0fe02081970d18819062c0fe02e881a021808201a845604181270c49cfd03fc082206812601a808276a818a1429e5e32e9af21179dea11e9e5608b9e4a3b984566948cde1669a4e206813637880fe060418b0209e5e32e9daa01a9af21179dea11e9e5608b9e4a3b980667968d3e321881a0128d7205e914e378909e27f9e4e24f80de062412773f825637840ff008a1fe1d7a2d626a94020379669020c0820daa36202082fe32e806a04682da08b9b463b98456337850a194866e206813606080fe500802279d844d020c06a20680820498de2376818f012881a05e845627281160a882ad049c1fa3764083012881a05e806a1158cba04682da04980827739aca) (ReplayFast.packedGroup 6 0x59e9601790a617b405f1289c366f086aa01286b61a5845677285ce01c84b66c381f602a898a11c89963739e91005c0021aa814e025805e1288015018c06e6bf4017858804a11589a612d8015017c096000811a12886aa01286b61a5845615385ce12d806202b8dce1198082265898a019805e6df40af14680ae17389a611c8d3e08e8c1a3b88121053c09600084a211a409700086aa1a584b200086aa012811a053809609d414f00086b61a5811a115818a7a59e3a70d8cbe02b85ba6b980aa40090760538dce7a4820212d9b0d053de9632f8dd67a789fe3528d8a7a28ee231d814d062c002046818a37384a21aa804a1ad869611584de10884b6169859a08080a9062c0021aa804a1ad86960468456128845217084de31b80ae411814f30681233a082d9046c4ba00040b707d81220f483ce0b9836202d8aed03bc25275140b70698f663d040ab51480064fa40830209bba07d9c2d020c20a0809b3901bc7566ac401701880aa08c801614040636b2855669c40035ce80b60008dda3b780621c48429018cede0ed82f5000c00233480b60ed8235000c00202d8de227284be00080b637889ca01b849214b878604540035ce800202d8dea2a88ede018806e02d83b601a811a0209ad61c49dea01a800632e814e35681fe70386222049e15020dfae02d806a0ed806e0188ede046a01a02d8cba01a83b601b80623b7811a20684e614280020628dea001820602080ee07f90a632e83b20e8858e70c9f620f640ef01a80066c39aca6c28c8632f890e7b7867a40c9f3e3c980ed020c08224882be22583a1062c06a0ed8ede0469af279587127968c6e2068cba76a84e6142829a15d411b00192965d08491018c00202d8dd9000d73a02d806e0189ad677a80023719dfe0838119053ddea78182a60659d8d046ccd237183b650e814e14b8119053d1d2047400302d806e0188de27eb9e0a7819dea20682a676389fe00040631f48061049d7f2124411b1248ede38a8425018dfae01b806214b8119018c0b601b8062206811a062814e0638dc67a481260839e82081859e36d9425063ddca0198de27a789fe2af9e8a3fd8c9226c414f32e881a01a800606c814e3718126139a01a1428206091820e770412732e8d5a243861e049a14e2268205053c0aa063814e01282fe08c9b4506cc81a32e81360ed818206c8cd208d42470198c8685a8d0e3f7820e40b83fe79e423750e81fb25196a506cc50a2068cba04d8de227f8a9627ea2c606c9dce7a39dde28ea16a3088fda3f79f6e40b8325062c0b601b80620b49b0e0468cba0628dc66c1824e6a088120e840636bc811a14b9e5a76a8c8601980aa20681fa0269e4e0ef9e4a08c9e5e3719e5201884d63fa840508ccd3e3b985d208e41fb7969daa321881a32e8136060850a0a6a169065c0661a1418f2068cba04d8de205382622a5a2c5062daca37882366c4414f05f8819046d046124406f02d814e063811a01b8dea0979cb501bc11a02d818e05383b608c8c9e1c481961c386f2783818a6e49c6e77c8aa201b8df22938de207e8d5a182a3467ea892e0e08c6508cc81a7638246541411b02d818e77a9fae04641fb7839dfa07e9191065c17a890418f7eb80b6053818e065845a0db8819065dfae065418f02d9fae0de414f7eb80b608c9dea0a9814e046818e0d0414f02d9a42206823277a811a0219d8e0c29a3e0d0814e33683b60c4950508cc54602d837a08c88a2099423302d881a32e81360de8086060850a151830a84e9a4208c9a32771814e336818e02d881a0ed9c8a0c4c3124a9830f010811d08cc81a021830a84e845a6939e560538cda1829e4e08c8a960458d360c38c961d09c7210e9e6108cc81a021830a73f890e0c482320f188e60e5454702d854677a9d8e046823e541454702d837a151837a08f9c89151c45a08f9cfd0dec11a0de9da9051c3060f440b705186ae1a780b63b590a67d7a3d238641473b78712411858215180b616886a21ac814632a45a302d859637485a1165dfaa3b545833b78e36124455b522948e3c29485151c0b613fdfae11a44e7204902512cc1360f8d8323b540b702d813615882973b590a63d840b702d828b8b68edd02dc54602d8dca0a286ae012827613985820f890460a543e31ab804a13f80ae17085ce16d897a0f842771569f8612c85aa02682750a5c0b6373828a1ab804a1658dca44b802e0a58ed68a58bb62ef852a0478a023648ce2339809a139818216c8e020c0851d0a2d0465ce8289168c4b208f85bd0a2c29602d8dce37284920b68ede8a784b20a280863b590a62ed8bbe37e8a0208f85a28af80b28b789f616b89ba36a917a7ab875239f45a31688386238429702d8dce1a38dae36e802e00c811f5a98ed6851a06102dc0b61ab85ea01240b715180b5033d882001961902dc29604786c21778dd2142a1822a580b502fceba35940b73b78e2e38c95ee033808604381162518ed600f80b602f8b862ed8eba43645df0a587d2)))) (q (q (q (ReplayFast.packedGroup 6 0x17df320178a9e7b9a0366a2a0b62ef9faa192a38d017df7e017891a04040630ad883210b405f6a2928e2a681022c48b622dd805e27a90f68e79f1603d809a0738572060405f2a6928e2d88b166a287fa018805e2ad80662f5a03a02992064f3956e55795625528bde0cb882a2bc80fa55c82863ab80963ea8fb254990ea42c89de7fe80f61a594ed029c28e02890de3ef86da0d3832e05299066428a1224e946a25980da29983a9028c53227c893a1f7406759293f25938a66019409739288b5019d3f2530964a02180da28280f6280814a1938095018da8a001806259993fe59b8a6600193fe5329a8a0289665018c0064a38b1601891f63c38af25334063001928e2c580664738af20184067001928e2c59a8a01980aa02992422bc40ab48f8af1019da8a0198f0e0019672029ca66028c82a0368a9a01286720218a0a280814a025c93a0888e623df40872efa0b5019c00601940833ab87c101fd46a00193ed01dd6f600195b501cc86e21a96c501ac06a86798d901ac8d201a406f2f5804501ad80e5b640470119751019cf0e59a40630018f0e50040473ec8fbe40e8045017c04e145405b1e183c5010c0060da40376568f0a655401f007924d00cc22602c402765e80065a0401f0019349004c55a00183d5003c0061064003000801233a83ea0038db23668315003c00e00c8dea00080120078a7e01f401f0039fae32e401721a997d004c00e00c8dd9003c00e1238001003c036000805e179800e09b813a33a801e17c807e18b8dce01a9bc21129b0e28586ae70da1661ac80a203280422f080b60e1400f003808200386b2018400f00386ae019400f00d9e9e000805e4b39dca6979a6617986c214280167a58dd632d806e6c3801202ea1ce0038cf233b80420b8808613680262718506045830241a40430f39d4500dc00201785e602986ae00d813a33a85f2124844a01083f500dc0a61ac86ae0178002179805a01c803608b983685c813e3118cf233b850622c906a0cf83d20c187462ed87e900dc072017800217980762e8803602b4077034807201786ae1ac801600092ce179811a047874e130407301780021798496457405b01780a61ab86b200085e6004805a08b9836311a006785405b029805e158801614280024b385e6016a1ce01c405b02986ae1ac805e0058012375850a00092ce1798c4633c8cee10f8076021802601685065cc83ce7229d4a34f815d021c10e04189c60b58b6a3b54077029805e158801614280024b3807369c9aca6c49b0a01c80963fb407301c80a61428279004c00201785e6004a1da872844211184f26739b126729a820328cee8ba80861769afe0518075029c00201785e601a806201980832a88dd501accea0588de5019c00201785e61b0847e8a7806611280361b784f5019e29e31186de44940630178002179a1c600d83e1017c4fe01880ee000848e018805e78e856e772850a000868e01a8dca33a801e373862e7a5844a6c39e9270d80a215d806611e8996080a21501ac68e1ab856e772850a6979a660009e9e01a9e963758cb601b9b0e695824a873a1ca0b589c6102406f11e84ca3a084920498e760e4406b37480a67a4405f00880020178cea17f844a12186b6020405f018806e012800201a86b61a7805e030406b018806e00080aa01a40c31ad8dd62a5824a1759b0d020c06201b800201a85fe020406b7a5804a3759e9e27f8a96113806a020c48e1b0406b78e8d4a163869617d824a159806a6c3406f00083ea3378dd201b40630008032020806102ac4860a240831ad86be1ab869e017808233a8022112405f017a23e00d8539020c6b63758a9609286ae01286be17585a5018c0021238062373800217f8cea0fa830e1124063000848e00c8dd6096800202085fa03081321b0849e876a2ee126805e0b88062046811e02a9e9a11e9dcd047caf612440ab1d3858611e9d9e1719db9018c00217e80fe2fb98360fa81ba6b89b1210280861718061021c2da3a68edd020c032375825a000808215b868e02a808615a8ed502acdd641180a902bc00238984ad02ac50a02b89fe2a580aa0479e9a78f9e8e31b8d421008d71047cd3e04885ca70c811e70241237679e36047c47a28e40ab02a857e0fe80de0019879046c0aa15f83fa0b680d6001877e54940af08a9b1240780977dc8481020c032375825a000804a27f86c22a5858e17d824a0a284ea149844e15985aa34f806b0558489008c0223f940330008cde0fa8235005c0023128dd233783ea084811d000c0021e0801600c9fae206403300c817a7eb806901be296047406b005806d00cc0827eb80163768dea000845632e84c61fb823e29f8032142806a00183b610a8ed61638dae0bb8c6a73f9d4619e9f8a35e4083000801625183b61508ed501bc08232e40170059e0600086aa012806e128847501bc0021aa806e020c1360a5406f00086aa012801678184a2068401700086ba005405f15ba0f5005c11a00086aa025814e) (ReplayFast.packedGroup 6 0xb93f2205963a00d804656c806679d8db65d1962a20b863209c9a8e145910a826a18629782825934067002882200d881648d8339011c82248d88160874037208805e00b83d2002881658e965e00d804656c4037208800a01783d6208805e00b83d200294c24fc923648e882a03e881638d879257480d619b80361dd962a0f78f9e3b381a23e080ea1fd40374fc80fa574866e05986c202c402f2058822002923600d8822002802e01787960f5402f208800a48d881600d800a208881658e805e597802e56c83ca011c33201d8f0a596402f208800a48d923a01781620f5400b208882a03e88161fe8bd203c802e5b9832a002807e054835a3ea8f566a3910e01181a6552404735899060ca9fea7c4a35a642400b208881600b930a00d8816208802e002805e1e5a24d002c822205802e4c2800a00de3660ce400b03c805e20883ca00b882a03e881605aa24e38d87763b388de01a8f620029d5500be0ba00b80720cb818d00bc02e3b880720cb80f22f4882220a80fa20587fa3e68272065809e4f3920653581520a18af20cea26a3ea8e7602d8a6a6a3806500bc0f2017882201c83ce0cb8bd220a80fa1fe804601d802e024801202a803500bc32e03e809e00b817602b801100bc94603e90f68e7802e008802a02680567e1813683382aa87a4077208882a03e88161fe8e361dd8ece237806a03d8ea67558fc63bb8009011c32e2f480fa2f6940e53597063288eae2978a6e0118076024809d028c8162088e5e1dda32101cc32e03c882220a80fa205816a01ca366164835e0ce813e13d871e00f92624b6933e35f81ee13388660679c06707853e178407301c8796829809e0cb80f22f4882220a80fa01787fa02880ba4d88146052835a3ea9a8e18c877263641472a8894620a88162088caa7ea814651189ee3b3a31e1bf871e2939b7a1a887ba238852102ecab60cb8bd22f68f0a3ab886e051814a0d6a26a3ea9a8e41690ea0dc86ca2778a1e02e82d9051cab62a88bda32a9faa8d189de3b3893a43c8e0a40ea3a1028c0f2208a2525c14073205882201c8ee28d98f9a05592060ce407301c80f220588220288faa6a380f61dd81460559571051c8223c2818a55b40f718c806a05140a32a88bd220887fa03d95720578f0a38d956d01ccaa225180f2208882a03e926253580f63ea8fb2416903a028809e39082720e78ece5c186a23a996c601c86c9051cae654e40f305180f220588224c2805e1e5818103cc1460cb80f2069e0ba063e0a6208882a03e805e1fe809e1e58012054a26a29a8a6e00d817643d9ef24afa39d05dd96a3c2996503cc1460e680ee829882220a80fa205805e2a8807a0aa80f24b6833a1e5a1e903cc39a1a880f20f9850d051c82220581464c2821e0518822205817601f805e0f4954a2d48bd220a991a8938e361e487765de98b610c9fe66198a5e06841772088816051930a0178176060c21e89341772088816051930e4c2816338d8aa205a8ece2f19faa3ad817646b8cfa26d9809051c1460608162063819720a88221fe81960d7827238281e1065cbd203e948e0a18ca229b8fb2297995a40e80a20249975063c1620608146055caa203d8fb240e80a2055827202741572a88946208882a03e8816017936265d8e420e78ece1a89faa8f4a1ea09482a903dc32e2f487fa0d680f60528e42055416306081462f487fa0588faa3ec8f564169f9a4439eb2063879238d88220d7877652397920f798d9063ce36208882a03e89460d787763b3818e62298da3a98641060c1462f4882220a80fa3c28eae060818a52282863288a6a3ea996641681d63c79885062ceae3c28ee2208935601782560cb8bd220a80fa2f688161fe8aa205a80464348e423b3839e7ea8f621a882520aa9885060c1463b88bd2208882a03e805e1fe81820588fb23d59f9a4439eb206283d22f49eb22978e3620a8196068c9463b38bbe7ea8a0200b802a02681ca1fd41971e48822017945215f83de1dd9859062ca5e38d882206281be223818f1a88ece07191328d88eb634a8d1e354933a298933d062ce36205882225192da1dd8ece2369faa3ad817646ba38e06b41630cb8bd205841833ab832e2f48f1e4188fba058c35682180f5051c8222059206051821e55c41472f4882220a80fa1fe8f0a3ab956e38d81464f382863ea8f56416910e3c78d62549955e6b4956229a870682688f255941473ab8bd20578faa3d5905a4438f1e5498fd25578b4a0518bfd057c32e0d6814a45441577ea8ecd053cab60a38532438897e0bc414729881c6558413f3ac8b72203413b3ab9f7a0cc8fc64178b5504ccb5e8bf412749480064d34123634800658b411f57080065c1411b0e39cdd045c83e01c410f3c293d900ec78200e410720e89a23b0410320e866a33540f7027832e24540ef1c19af5032db2e2b840c319c8f6902ec89e65940b736d8a7e0a040b3734a24a68b83b902bc15229aa26902acd8e0a140a727c83a5019d90a18c98c9)) (q (ReplayFast.packedGroup 6 0x2d4a26e3828e42013828e2b687ca4378a5e3ef90a63b5a24e7ea832e817408b05e859501de0ba01d408355b8f0a55c407700290a6001802a03e800a2fe803a0008063201a24d00ec00a5ce402b1e0800a00a86ae00e88a6018a26e8a787161c486fa074403b00a800a01da01a14ba26e1da8e0a39083a602090a600e40830a389f24378f3e6ba9776843946500ec6ae00e852e55694fa4f79536551885a198841e72b890e01fe26e1ab800a77b8712457857901dc00a429802a1da803501cced68478eba34540372bd8bfa89b8e4227083a638286ae0028bd21c4857a2078c463568de23768a5e33d80362ff87ca13e910a444828e44a91024f28e8a555953230f958d00ee1de88c8dd900ac04a80e807201d88a600e800a2f48bfa5d1876a0228002201802a5e198c67f98a6a075993101cc04a80e8f0a00280761a7878a02080660188bfa01f800220197824ca815219b80726488ed62a58ec501fc03a01f407701280761da800a80e8bd22fea01a14b8022024947a4cc97866319fe601eca6a011993101dc04a80e8f0a1e2852e1da800a0208bfa01e8075020cbfa3c28081024c04a806808b0089559020c022555407f0028bfa01dc02201d407b2d4800a2fe878a000880661c978210c98c101dc78a51d40733588f8632c406f04393dd011c0463b5406b17e80fd019c00a46c405f01784d1018cc620df40538068339011c94614a4037325901100bc00a29c402b51e880651340232018001002c05e0028816008963e20a95fe208965600787fa00a8eb20ce9e76831a36604895ba03093f900ac05e0028022208965600b8822017800a008965620a95fe00a93fa19c8036205963e1fe94c60f4836a38d87921dd95d6048810201895ba5988a960684037017800a2058022208965620a802a00b80ce58f96565a1883e57f94c60f4813a00d95b900ac822017800a008965600a94c600bc7960da402b017800a205802258f882a57f8822595801e04987fa0da879205895d604095b9008c0060028822017802282e997d008c006208805e002882a00b806601a9962011a0a665b879665e80fa2f5881664494860a18fb63e08faa44a9a8e0548ab60cb801e0498be23ab8e4a43a89de8cf80525bf99520b38a962a08a0a254802a00890ce20b878e3ba978a2868a2e7e0406b8338a7e43d8b064ad40530028006208805e00b80461e5997a2059912829996e20a80fa2f594860a18fb242c9ffa0144067208882a00180fa002805e011a0a665b8bd6205991200b94860a18faa416832e00787fa03384ce01a886a020402f2088006002805e011a0a665b8bd62ad8816644832e1e5997a2d0802e03b96fe01981c68d9996265f8eae1dc98d218c81de07a8a2a3f1406705a882a20584f6019402f011a0a62a8881620a807a00b80672088006002805e011a0a665b8bd62ad8816644882a03e801e1fe80ce13382aa0e696fe2f98866019806b0ce997d019c32e3ab80824188fba09a90ed014c78e5e24047001805e208800a1fe956a011805283296fe022827265b40530148a960148822205800a0178006644997e3ab8be255a832e1fe83c201b996d014c006208800a017997e011956a20599120cb995201994860f480525bf9f7a0ac80763f2997a7e681321d6978a65886963654053017800a208800655a80da2d68be20118816644832e20a80fa00781261fe81d6658896601a81868ab98d239582b6014996e390807265e92aa3e48f964388f562e2828501cc7f63b3406b29989660548fae3dd8f7a42f8f5628d8b8e0a140670018822002805e65f804655a8816644801e04987fa1a880665bf8f3201a406701186a22088816002805e00199122f8956a0cb801e049882a1fe8aa2058997a392806663482b6014806b65b8e420e7406706f8bf601783222318bba2f18336601911e10d86361f38645014cb5a1b68faa3ec9f9a40e814d011c05e0028822205801e0ce805e0028822033800655a8816644882a03e801e049997e3ab886a3c786ea41796fe46e80360f4816265e8e4a3ba8c3e35f81c26584037133811a0aa8052236402f1a8805e208800a00781262a88375002c81600280063c5804600b8f9a590402f20888160028006011802e00d8eb220a804a3c587fa019a0a61e5967a58c806a8318db656f833204182c684295da29784a901ac0661e58069019c822205800a001804600b80363ac8f161fe806658c94ca0ad806a8318db656f83323358272193967a3d78de101ac00a0018f164958822205833a01140673e6804500bc0463ac882a012800a3c580062059e7647f8e768c580a256f9b1e35f9642587802e0cc883a189966d011c82a012800a3c48006205882201787fa0da8e361e495de01181aa58d82424209f9a019879653340672d482b60d982fa50080d2038966a4ac8d2a2ab8111011c00a001805e1dd836900dc82e5d1817100bd602133961d002c822002802e82e965d00bc822002802e3c28796596402f0028822) (ReplayFast.packedGroup 6 0xfc006598400f204800d002c00a03a4033002808900bc00a206401f0029439005c00a250400f0029fb200b805e02a800a00b80ca003401300281f9003dfb20028002147800a003891e250400f000800a5ce8061000c0360028ed63ad8eba2ed8ede8a7904601383ae03d846a02e80ae029894200b873a007804600086fa0034003002894202a80020f380767559c5672380e6737400f02a8082026838a01a80320f4800e0c680563a382da0f58042004802a031a24e65f99620058096036807a654401f002894200b80aa00f83f200780725ce80dd013c03600283ae11a89420028ede41180a6052802e02a873a23888da30c8e421dc83d601091420048492893809e0cb804d039c0e60d240f71c580a103cc00a0114073002802e0f381da238841601c9cde7239d566fb8d4204a84e103bd356001925501dc00a03b8075034c06e20187fe596400f00380d1005c4126208016644409f530802a55a405740f809a015809d03ac3e60fb8941036c0da03a40ef23d800102ac0aa00e800a1a7806382e803600083d601090a601840db0369e121179b19036c47a03640eb7749d9211b9acd038c00a00040d30f380d25e24023008948d016c00650080230088ee200d803a00440231e1a2aa80380e200d8e4200886d24f5805a437876a3cf9aea51840e34ff803688140df00a83d5022caa202240db1189ad9035d9560019665034c02a57440c7596802a65e407701d8071015c0c6015408f1429019017c50a017404b142808d00bc02e012408b0228049032c50a3d1407f01f8049030c56e01240bb05f804902dc56201240b313b804902bc16e01240ab1a38049029c17a01240a30028edd027c9460ab409b25182a1024c9468c740832518cf901fc9462e9407b2518d15015c9460154077045a34a5c1407301c96c261d8856619407301c884e87540735bc88525b9406f6458006590405f1448535016ce0a39080a5013c28e31c835100bc52e00d802e013805a1e0876a5dc405b016805d013c04e01788263b78e0a0ada08e39083a5017c02e0178782575405f1e0802e80695de3c2878a576404f00b804e01687821e194f1016c8262db8021013c02e1e0878652d402f00b80376e3805d00bc78a1da8786209849600b86ae019a26e8a78e0a1c48e4238a858a15e83a6270802205281363dc8de23768cf6411803601389f27c0918e01497da63e40533928e89013ccf62978e4200887861e289c2382876a4f2953e4f595a23a2918a4669a8e3e09fba537804e2a58141013c2220858662061952e0a786460e582de22a403763f97da569402f1e2876a1e1882612586ae019a26e38287123908e2a162857a0e989c204d8f723788dda2978cf6411802e00d804e01496323c2962d014c3667e68f3e44491a28269fc25a0404f88193fd00dd4c63c294c900bd68650096365338bce7f9402300b869e3658946844878a01381f20e98b3a2ad802a2fe800a019876a0148ed620b80220caa18600d8f0a4e398ea0bb82c63d78a4d00dc32a2f4938666c98e60bb81ea2938a5e85540230028ed63ad806600b869e3658946204a1121e2804e0e9802a2fe8036008804a0168f0a4a197160bb8ba601c8a6a346970e826969a8d59ff9016c00a3b58eb60198d962518b3a49e97120bb8ba601c8a6a33d8d1a5c2a09a5a59112037a1ed00dcf6e5bb402f204802e01680360ca804e2f48bfa05480223c2800a2fea01a5a8933201e831d016e01a016802f01286ae89b871200b405b00d832a1e2804e2f48bfa054802261c932e652932a0c78df629a9922024992d00dc812806876a00d8f0a013802a2fe88ea5bc96d25b88782008885a5a6804a198841e01f4037806876a2fe802a1e296ee008804a5cb878600d40531a7800a0168921013e03a80680521e2852e01340531e18052002878a0e990462fe852e008804a89b8e0a7f5806d014c78a0e9802a14b941a1e1852e0cb802a2f493c60a38f0a507a02e50282b6032900e2018e0a154402b80e808201d800600a8bfa893a0ca4c28051024c00a29d90f627a8daa253840e4ab408301d8006020802a4d58f0a82e936100ac79600a408300aa0a6020408f002815a000408301d8bfa002800205680820238092411802a2e0a26e38a806607c8e8200280764d98ed62a580722ef8eba0bb8a0a1aa8d1625b817e05b8dd60b289d9024c00a41180762fe800a020808e3c28e8200a80066568d6244490b2011996a7fe878e124408f0208e8201d8bfa002800205687a200a855e0238011020c0762fe800a000815a2f480060208af689b997238a8b3a024935e01c80463b58a96193868e6599faa6218a6a052819a08640930018af665c8b3a89b8e2a4d780660028bfa6558a6e358910a44490be42c855e0118ed666099660bb827e0d18ba633d8d1a82280de124408301d8bfa0028002056800600a80762bd948a0e68b1d01dc78600a404f1ea9475008c822008402b002802a01d90462fe80060028bd22bd8082))) (q (q (ReplayFast.packedGroup 4 0x382807a00f80f20159ffa7c9919a014400b02a8ac6346800a024402b0288072001801a0228b422f580423828f0a00a8bfe1f28076442828e6a3804e18c877201740170118f0a018400b00580b280e8009008c072010804a01b400b00b8c4630e800a004400f82e805a0038021022c00e450404b0038049020c00e0334077003811d01cc00e0f5406f003a24d01ac00e12440630039349017c00e63640570039961013c00e55c40470039361009c00e65f400382d800202d9fa9006c00e01083d67f6a24e01282e9001e0ba011800e001948a00d80e280e80d200c4007003800603b80f1001c00e013988600d80c65c0819207c83ce00980060798a6a6fd8a96003804e6218006596803603197020098a6a042998200f8b4a30184a601b801a635404f00d804d001c00e59b800665940270038025013e0ba00380a238280aa80e806e03b80420f5935a4d480c665e998206d97022f68bd23ab886e0198e4238a99721528ab63788a5e826a10a1f2910a2c082c20ae82926a3912a43a83723ba8d4604b8a2e3c88929011c036010403f00d804600d800e00f803a0358f0a82e9959011c03e3c58f12003800648f966a2a980d500fc00e00f995100bc02e0238015) (ReplayFast.packedGroup 2 0x293400b82e800a00c800d002c0a2010806e38a8006005808600a8026002808200680f2015809600fa3aa2a5807a847802f0308001006c04200180660058c46004400b0288e2a01980060108016021854a00280b202f400b028800601080160198e2a01f800a01a8cf6009801a0228b42)) (ReplayFast.packedGroup 1 0xd803a80ea0ba008a0ba010a0ba0028a5e02880060078ca60008de9001ca5e00180160218012282802e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2969:=zl 57 0 [56,59,61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  intro h16 h64 h78 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u120 (R u102 (zu 53 1 [55,61,37] (by decide)) 102) 120) 126)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26967 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z906,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1522,(zp true [21,28,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨Z2479,(zp false [6,17,18] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z186,(zb 44 5 (by decide)),Z186,Z186⟩,⟨Z1093,(zp true [11,21,26] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [26,59,62] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2649 u56 56),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z360,(zp true [11,28] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1182,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z596,(zp true [26,59] [32] 0 1 (by decide)),Z596,Z596⟩,⟨(R u92 (R u90 Z1344 90) 92),(zp true [14,31,59] [] 0 0 (by decide)),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z983,(zp true [7,21,41] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1577,(zp true [21,41,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1109,(zp true [11,26,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1755,(zp true [28,47,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z388,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z388,Z388⟩,⟨Z1198,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨Z2022,(zp false [18,29] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1387 92),(zp true [19,21,35] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 31 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1014 u28 28),(zp true [7,31,41] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1594,(zp true [22,31,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 57 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u118 118),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1848,(zp true [31,59,62] [] 0 0 (by decide)),Z1848,Z1848⟩,⟨Z2801,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u118 118),Z2801,Z2801⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1225 u56 56),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u102 Z2079 102),(zp false [3,6,29] [] 0 0 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3052,(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z764,(zp true [38,47] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp true [19,28,59] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1035 92),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1614,(zp true [26,28,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.1.1.2.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z335,(zb 62 3 (by decide)),Z335,Z335⟩,⟨Z1162,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1880,(zp true [47,59,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2839,(zp false [17,29,39] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [21,47] [16] 1 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1248,(zp true [14,22,28] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z824 u78 78),(zp true [59,62] [32] 0 1 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1490,(zp true [21,22,35] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z926 90),(zp true [7,14,41] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u126 Z1549 126),(zp true [21,31,47] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R Z2486 u128 128),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z191,(zb 47 2 (by decide)),Z191,Z191⟩,⟨Z1097,(zp true [11,21,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1659,(zp true [28,31,47] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨(R u120 Z2659 120),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z374 u16 16),(zp true [11,47] [16] 1 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1186,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [18,30,51] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u92 Z608 92),(zp true [28,35] [32] 0 1 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [14,38,59] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z988,(zp true [7,22,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1581,(zp true [21,59,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z261,(zb 53 3 (by decide)),Z261,Z261⟩,⟨Z1113,(zp true [11,28,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u102 Z1770 102),(zp true [31,35,47] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z393,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z393,Z393⟩,⟨Z1202,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨Z2046,(zp false [23,29] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨bk43.2.2.2.2.2.2,(zp false [23,29,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z693 u16 16),(zp true [31,59] [16] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1392 92),(zp true [19,21,59] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 11 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1021,(zp true [7,35,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1600,(zp true [22,35,62] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z308,(zb 59 2 (by decide)),Z308,Z308⟩,⟨Z1149,(zp true [11,38,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1853,(zp true [35,41,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2811 u56 56),(zp false [17,18,30] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z477,(zp true [19,21] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1233,(zp true [14,19,47] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R u120 Z2085 120),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u92 Z3087 92),(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z775,(zp true [38,62] [32] 0 1 (by decide)),Z775,Z775⟩,⟨(R u92 (R u90 Z1454 90) 92),(zp true [19,31,62] [] 0 0 (by decide)),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨bk45.2.1.1.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 41 0 (by decide)),Z141,Z141⟩,⟨Z1056,(zp true [11,14,21] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1618,(zp true [26,31,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z343,(zp true [7,19] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1166,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z1884,(zp false [3,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2885 120),(zp false [17,30,51] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,62] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1278 u26 26),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,(zp false [3,17,39] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨(R Z829 u78 78),(zp true [7,11,41] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1503,(zp true [21,22,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 22 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z957,(zp true [7,19,21] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u126 (R u90 Z1558 90) 126),(zp true [21,35,41] [] 0 0 (by decide)),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 47 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1101,(zp true [11,21,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1675 u128 128),(zp true [28,35,59] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u120 Z2666 120),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [11,62] [16] 1 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1190,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2003,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z2003,Z2003⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z613,(zp true [28,47] [16] 1 0 (by decide)),Z613,Z613⟩,⟨(R u90 Z1352 90),(zp true [14,41,62] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨bk107.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z993,(zp true [7,26,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1585,(zp true [22,26,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z273 u38 38),(zb 54 1 (by decide)),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1124,(zp true [11,31,38] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1784,(zp true [31,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z398,(zp true [14,31] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1207,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2054,(R (zp false [29,53] [46] 0 0 (by decide)) u118 118),Z2054,Z2054⟩,⟨bk107.2.2.2.1.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z724,(zp true [31,62] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1397,(zp true [19,22,35] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 3 (by decide)),Z88,Z88⟩,⟨(R u92 Z1026 92),(zp true [7,41,59] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1605,(zp true [22,41,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z321,(zb 59 5 (by decide)),Z321,Z321⟩,⟨Z1154,(zp true [11,47,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1866,(zp true [38,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2817 120),(zp false [17,20,30] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [21,28] [16] 1 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u120 Z1237 120),(zp true [14,21,26] [] 0 0 (by decide)),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z810,(zp true [41,59] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1466,(zp true [19,41,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 42 0 (by decide)),Z161,Z161⟩,⟨Z1067,(zp true [11,14,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1622,(zp true [26,38,41] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z349,(zp true [7,41] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1172,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(zp false [18,20,29] [] 0 0 (by decide)),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1284 90),(zp true [14,26,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2203 u110 110),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1513,(zp true [21,26,41] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z962,(zp true [7,19,59] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1573,(zp true [21,38,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u49 Z2505 49),(zp false [6,29,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1105,(zp true [11,22,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,38,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 Z2673 120),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z384,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z384,Z384⟩,⟨Z1194,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z2017,(zp false [17,29] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2984 126),(zp false [20,29,39] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1378,(zp true [19,21,22] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨(R u107 Z2241 107),(zp false [3,39,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 30 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1001,(zp true [7,28,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1589,(zp true [22,28,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z285,(m.conC 9 (by decide)),Z285,Z285⟩,⟨Z1135,(zp true [11,31,62] [] 0 0 (by decide)),Z1135,Z1135⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2757 u38 38) u56 56),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z404,(zp true [14,47] [32] 0 1 (by decide)),Z404,Z404⟩,⟨Z1215,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R (R Z2072 u38 38) u56 56),(zp false [3,5,29] [] 0 0 (by decide)),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,47] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [19,26,47] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1031,(zp true [7,59,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1610,(zp true [22,59,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2575,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z329,(zb 62 0 (by decide)),Z329,Z329⟩,⟨Z1158,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1873,(zp true [38,59,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2821 120),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [21,35] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u120 Z1243 120),(zp true [14,21,47] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2095 120),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨Z820,(zp true [47,59] [32] 0 1 (by decide)),Z820,Z820⟩,⟨Z1471,(zp true [19,59,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 44 0 (by decide)),Z172,Z172⟩,⟨Z1077,(zp true [11,19,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1627,(zp true [26,41,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z353,(zp true [7,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1178,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1178,Z1178⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨bk49.2.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,41] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1517,(zp true [21,28,31] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 19 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(zp true [7,14,21] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1527,(zp true [21,31,35] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [6,17,20] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z188,(m.conC 4 (by decide)),Z188,Z188⟩,⟨Z1094,(zp true [11,21,28] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R u92 Z1652 92),(zp true [28,31,35] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R Z2650 u56 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,(zp true [11,31] [16] 1 0 (by decide)),Z363,Z363⟩,⟨Z1183,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1183,Z1183⟩,⟨(R (R u102 Z1991 102) u110 110),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2942,(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z597 92),(zp true [26,62] [16] 1 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1345 90) 92),(zp true [14,31,62] [] 0 0 (by decide)),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u43 Z2225 43),(zp false [3,29,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z984,(zp true [7,21,47] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1578,(zp true [21,41,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 53 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1110,(zp true [11,26,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R Z1756 u38 38),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk49.2.2.1.2.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z390,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z390,Z390⟩,⟨Z1199,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z2032,(zp false [20,29] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2999,(zp false [23,24,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z665 u78 78),(zp true [31,41] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1388 92),(zp true [19,21,38] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.1.1,(zp false [5,9,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 31 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1016,(zp true [7,31,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1596,(zp true [22,31,59] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),Z300,Z300⟩,⟨(R Z1146 u118 118),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1849,(zp true [35,38,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2807,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨Z455,(zp true [14,62] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R Z1227 u56 56),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2081 120),(zp false [3,6,30] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u64 Z3063 64),(zp false [29,30,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z772,(zp true [38,59] [16] 1 0 (by decide)),Z772,Z772⟩,⟨(R u92 (R u90 Z1451 90) 92),(zp true [19,28,62] [] 0 0 (by decide)),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1038,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1615,(zp true [26,28,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z336,(zb 62 4 (by decide)),Z336,Z336⟩,⟨Z1163,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z1881,(zp false [3,29] [40] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u120 Z2872 120),(zp false [17,29,51] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1254,(zp true [14,22,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z825 u78 78),(zp true [7,11,14] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1494,(zp true [21,22,38] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk109.2.1.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z932,(zp true [7,14,47] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u126 (R u90 Z1552 90) 126),(zp true [21,31,59] [] 0 0 (by decide)),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 47 3 (by decide)),Z192,Z192⟩,⟨Z1098,(zp true [11,21,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u92 Z1662 92),(zp true [28,31,59] [] 0 0 (by decide)),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u120 Z2660 120),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,47] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1187,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1996,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R (R Z2969 u26 26) u62 62),(zp false [18,33,54] [] 0 0 (by decide)),(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨Z609,(zp true [28,38] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [14,38,62] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk107.2.1.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(zp true [7,22,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1582,(zp true [22,26,28] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z268,(zb 53 4 (by decide)),Z268,Z268⟩,⟨Z1114,(zp true [11,28,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R u102 Z1774 102),(zp true [31,35,59] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z394,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1203,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1203,Z1203⟩,⟨Z2047,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),Z2047,Z2047⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(zp true [31,59] [16] 1 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1393 92),(zp true [19,21,62] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1022,(zp true [7,35,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1601,(zp true [22,38,41] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z309,(m.conC 8 (by decide)),Z309,Z309⟩,⟨Z1151,(zp true [11,41,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1856,(zp true [35,47,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2812 u56 56),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z480 u26 26),(zp true [19,31] [32] 0 1 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u120 Z1234 120),(zp true [14,19,59] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 (R u102 Z2087 102) 120),(zp false [3,9,39] [] 0 0 (by decide)),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R u92 Z3093 92),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z776,(zp true [41,47] [16] 1 0 (by decide)),Z776,Z776⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp true [19,35,38] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 41 1 (by decide)),Z158,Z158⟩,⟨Z1063,(zp true [11,14,31] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1619,(zp true [26,31,59] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z346,(zp true [7,28] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1167,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1885,(zp false [3,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [22,26] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1279 u26 26),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,(zp false [3,18,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1504,(zp true [21,22,62] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk45.2.1.2.1.2.2,(zp false [6,9,18] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 22 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z958,(zp true [7,19,22] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u126 Z1560 126),(zp true [21,35,47] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(zp true [11,22,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2667 120),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z380,(zp true [11,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1191,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2006,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R u126 Z2973 126),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z618,(zp true [28,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u90 Z1358 90),(zp true [14,47,59] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 29 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z995,(zp true [7,26,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1586,(zp true [22,28,31] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u113 Z2521 113),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,(zb 54 2 (by decide)),Z276,Z276⟩,⟨Z1129,(zp true [11,31,41] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2731 u118 118),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z400,(zp true [14,31] [32] 0 1 (by decide)),Z400,Z400⟩,⟨Z1209,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z2056,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),Z2056,Z2056⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z741,(zp true [31,62] [32] 0 1 (by decide)),Z741,Z741⟩,⟨Z1412,(zp true [19,22,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1027,(zp true [7,41,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1606,(zp true [22,41,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z322,(m.conC 0 (by decide)),Z322,Z322⟩,⟨Z1155,(zp true [11,47,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1867,(zp true [38,41,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2818 120),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [21,28] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1239,(zp true [14,21,31] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u120 Z2092 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z811,(zp true [41,62] [16] 1 0 (by decide)),Z811,Z811⟩,⟨Z1467,(zp true [19,41,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 42 2 (by decide)),Z162,Z162⟩,⟨Z1068,(zp true [11,14,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1623,(zp true [26,38,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z350,(zp true [7,47] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1175,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨(R Z1913 u38 38),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [18,20,30] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z565,(zp true [22,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u90 Z1286 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2204 u110 110),(zp false [3,20,30] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1514,(zp true [21,26,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z979,(zp true [7,19,62] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1574,(zp true [21,38,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 51 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1106,(zp true [11,22,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2678,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨Z385,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z385,Z385⟩,⟨Z1195,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z2018,(zp false [17,29] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [20,29,51] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1383 u28 28),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1002,(zp true [7,28,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1590,(zp true [22,28,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u102 Z286 102),(zb 57 0 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1142,(zp true [11,35,41] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1833,(zp true [31,41,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R (R Z2759 u38 38) u62 62),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z405,(zp true [14,59] [16] 0 0 (by decide)),Z405,Z405⟩,⟨Z1218,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨(R u102 Z2076 102),(zp false [3,5,39] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [19,26,62] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 Z1032 92),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1611,(zp true [26,28,31] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(m.conC 6 (by decide)),Z331,Z331⟩,⟨Z1159,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1877,(zp true [41,47,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u120 Z2822 120),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,35] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u120 Z1245 120),(zp true [14,21,59] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z821,(zp true [47,62] [16] 1 0 (by decide)),Z821,Z821⟩,⟨Z1477,(zp true [21,22,26] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(zp false [5,29,30] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 44 1 (by decide)),Z176,Z176⟩,⟨Z1089,(zp true [11,19,59] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u64 Z1629 64),(zp true [26,41,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2628,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z354,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z354,Z354⟩,⟨Z1179,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1179,Z1179⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [14,31,35] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z883,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1518,(zp true [21,28,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z908 u26 26),(zp true [7,14,26] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1533,(zp true [21,31,38] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [6,17,29] [] 0 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z189,(zb 47 0 (by decide)),Z189,Z189⟩,⟨Z1095,(zp true [11,21,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u92 Z1656 92),(zp true [28,31,38] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2651 u56 56),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,(zp true [11,38] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1184,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2946,(zp false [18,29,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z599 92),(zp true [28,31] [16] 1 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),(zp true [14,35,59] [] 0 0 (by decide)),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 24 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z985,(zp true [7,21,59] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1579,(zp true [21,47,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 53 1 (by decide)),Z247,Z247⟩,⟨Z1111,(zp true [11,28,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u102 Z1768 102),(zp true [28,59,62] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z391,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z391,Z391⟩,⟨Z1200,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1200,Z1200⟩,⟨Z2043,(R (zp false [20,53] [46] 0 1 (by decide)) u118 118),Z2043,Z2043⟩,⟨bk43.2.2.2.2.1.2,(zp false [23,29,30] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z688,(zp true [31,47] [16] 1 0 (by decide)),Z688,Z688⟩,⟨(R u92 Z1390 92),(zp true [19,21,41] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u92 Z1017 92),(zp true [7,31,59] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1597,(zp true [22,31,62] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z304,(zb 59 0 (by decide)),Z304,Z304⟩,⟨(R Z1147 u118 118),(zp true [11,38,47] [] 0 0 (by decide)),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1850,(zp true [35,41,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2809 u56 56),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(zp true [14,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1230,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨(R u120 Z2083 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3076 u28 28),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z773,(zp true [38,59] [32] 0 1 (by decide)),Z773,Z773⟩,⟨(R u92 (R u90 Z1452 90) 92),(zp true [19,31,47] [] 0 0 (by decide)),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1042,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1616,(zp true [26,31,38] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 62 5 (by decide)),Z340,Z340⟩,⟨Z1164,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1882,(zp false [3,29] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 Z2873 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,59] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1275 u26 26),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,(zp false [3,17,29] [] 0 0 (by decide)),Z2155,Z2155⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z826 u78 78),(zp true [7,11,21] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1497,(zp true [21,22,41] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 20 4 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z936,(zp true [7,14,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u126 Z1554 126),(zp true [21,31,62] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.1.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 47 4 (by decide)),Z193,Z193⟩,⟨Z1099,(zp true [11,21,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u92 Z1663 92),(zp true [28,31,62] [] 0 0 (by decide)),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u120 Z2661 120),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,59] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1188,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1999,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u118 118),Z1999,Z1999⟩,⟨(R Z2970 u26 26),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u92 Z610 92),(zp true [28,41] [16] 1 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u90 Z1350 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 28 0 (by decide)),Z35,Z35⟩,⟨Z990,(zp true [7,22,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1583,(zp true [22,26,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z270 u38 38),(zb 53 5 (by decide)),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1115,(zp true [11,28,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u102 Z1776 102),(zp true [31,35,62] [] 0 0 (by decide)),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z395,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z395,Z395⟩,⟨Z1204,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2048,(R (zp false [29,53] [40] 0 0 (by decide)) u118 118),Z2048,Z2048⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z695 u16 16),(zp true [31,59] [32] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1394 92),(zp true [19,22,26] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 Z1024 92),(zp true [7,38,41] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1602,(zp true [22,38,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 59 3 (by decide)),Z310,Z310⟩,⟨Z1152,(zp true [11,41,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1859,(zp true [35,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2815 120),(zp false [17,20,24] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [19,38] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1235,(zp true [14,19,62] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u120 (R u102 Z2089 102) 120),(zp false [3,9,51] [] 0 0 (by decide)),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u92 Z3094 92),(zp false [29,51,54] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z808,(zp true [41,47] [32] 0 1 (by decide)),Z808,Z808⟩,⟨(R u92 Z1458 92),(zp true [19,35,62] [] 0 0 (by decide)),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨bk45.1.2.2.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 41 2 (by decide)),Z159,Z159⟩,⟨Z1064,(zp true [11,14,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1620,(zp true [26,31,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z347,(zp true [7,31] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1168,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1888,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1888,Z1888⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,31] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1280,(zp true [14,26,31] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2178,(zp false [3,18,30] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u110 110) u118 118) 126)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,11,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1506,(zp true [21,26,28] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z959,(zp true [7,19,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u126 (R u90 Z1563 90) 126),(zp true [21,35,59] [] 0 0 (by decide)),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1103,(zp true [11,22,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [28,38,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u120 Z2671 120),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z382,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z382,Z382⟩,⟨Z1192,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z2008,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z2008,Z2008⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [20,29,30] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [28,59] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1360,(zp true [14,47,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z996,(zp true [7,28,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1587,(zp true [22,28,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2522,(zp false [9,17,33] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z277 102),(m.conC 3 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1132,(zp true [11,31,47] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z402,(zp true [14,38] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1212,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z2058,(zp false [29,54] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨bk107.2.2.2.1.1,(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [19,22,47] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 Z1029 92),(zp true [7,47,59] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1607,(zp true [22,47,59] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z323,(m.conC 1 (by decide)),Z323,Z323⟩,⟨Z1156,(zp true [11,59,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1869,(zp true [38,41,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u120 Z2819 120),(zp false [17,23,29] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [21,31] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u120 Z1240 120),(zp true [14,21,35] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2093,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z812,(zp true [41,62] [32] 0 1 (by decide)),Z812,Z812⟩,⟨Z1468,(zp true [19,47,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 Z2312 45),(zp false [5,23,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 42 3 (by decide)),Z163,Z163⟩,⟨Z1070,(zp true [11,19,21] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1624,(zp true [26,38,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z351,(zp true [7,47] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1176,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(zp false [18,23,29] [] 0 0 (by decide)),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨Z567,(zp true [26,28] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1306,(zp true [14,28,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2206 u110 110),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1515,(zp true [21,26,59] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z980,(zp true [7,21,26] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1575,(zp true [21,38,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 51 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1107,(zp true [11,26,31] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1731,(zp true [28,41,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2681,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z386,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨Z1196,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z2020,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z2020,Z2020⟩,⟨(R u126 Z2989 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,35] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1384 u28 28),(zp true [19,21,28] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1005,(zp true [7,28,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1591,(zp true [22,31,35] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u102 Z289 102),(zb 57 3 (by decide)),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1143 u118 118),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1837,(zp true [31,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z406,(zp true [14,59] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1223 u56 56),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u102 Z2077 102),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨bk107.2.2.1.2.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z753,(zp true [38,41] [16] 1 0 (by decide)),Z753,Z753⟩,⟨(R u92 Z1448 92),(zp true [19,28,31] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,17,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 36 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 Z1033 92),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1612,(zp true [26,28,41] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z332,(zb 62 1 (by decide)),Z332,Z332⟩,⟨Z1160,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1878,(zp true [41,47,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u120 Z2823 120),(zp false [17,29,30] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [21,41] [16] 1 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u120 Z1246 120),(zp true [14,21,62] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z822,(zp true [47,62] [32] 0 1 (by decide)),Z822,Z822⟩,⟨Z1479,(zp true [21,22,28] [] 0 0 (by decide)),Z1479,Z1479⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 44 2 (by decide)),Z178,Z178⟩,⟨Z1090,(zp true [11,19,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R u64 Z1634 64),(zp true [26,47,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2642,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩⟩,⟨⟨Z356,(zp true [11,21] [16] 1 0 (by decide)),Z356,Z356⟩,⟨Z1180,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨(R u102 Z1973 102),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [26,47] [16] 1 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp true [14,31,41] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z904 u26 26),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1519,(zp true [21,28,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨Z2435,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z2435,Z2435⟩,(zb 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 20 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u90 Z920 90),(zp true [7,14,31] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [21,31,41] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [6,18,29] [] 0 0 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z190,(zb 47 1 (by decide)),Z190,Z190⟩,⟨Z1096,(zp true [11,21,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u92 Z1657 92),(zp true [28,31,41] [] 0 0 (by decide)),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2652,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),Z2652,Z2652⟩⟩,⟨⟨Z372,(zp true [11,41] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1185,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨Z2949,(zp false [18,29,57] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u92 Z605 92),(zp true [28,31] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [14,35,62] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 24 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z986,(zp true [7,21,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1580,(zp true [21,47,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z255,(zb 53 2 (by decide)),Z255,Z255⟩,⟨Z1112,(zp true [11,28,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u102 Z1769 102),(zp true [31,35,41] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z392,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z392,Z392⟩,⟨Z1201,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2044,(zp false [23,29] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z692 u16 16),(zp true [31,47] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1391 92),(zp true [19,21,47] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u92 Z1020 92),(zp true [7,31,62] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1599,(zp true [22,35,41] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z307,(zb 59 1 (by decide)),Z307,Z307⟩,⟨Z1148,(zp true [11,38,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1852,(zp true [35,41,59] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R Z2810 u56 56),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z472,(zp true [19,21] [16] 1 0 (by decide)),Z472,Z472⟩,⟨(R u120 Z1231 120),(zp true [14,19,21] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2084,(zp false [3,6,54] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u92 Z3082 92),(zp false [29,33,54] [] 0 0 (by decide)),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z774,(zp true [38,62] [16] 1 0 (by decide)),Z774,Z774⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp true [19,31,59] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 39 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1044,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1617,(zp true [26,31,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.1.1.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z341,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z341,Z341⟩,⟨Z1165,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z1883,(zp false [3,29] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2876 120),(zp false [17,29,54] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,59] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1276 u26 26),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,(zp false [3,17,30] [] 0 0 (by decide)),Z2175,Z2175⟩,(R (R u126 (R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R Z827 u78 78),(zp true [7,11,31] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1500,(zp true [21,22,47] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(zp true [7,14,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u90 Z1556 90),(zp true [21,35,38] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z194,(m.conC 10 (by decide)),Z194,Z194⟩,⟨Z1100,(zp true [11,21,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u92 Z1668 92),(zp true [28,35,41] [] 0 0 (by decide)),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u120 Z2665 120),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,59] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1189,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2000,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u118 118),Z2000,Z2000⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [20,23,30] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u92 Z611 92),(zp true [28,41] [32] 0 1 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u90 Z1351 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z992,(zp true [7,26,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1584,(zp true [22,26,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u38 38),(zb 54 0 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1122,(zp true [11,31,35] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1781,(zp true [31,38,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z397,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z397,Z397⟩,⟨Z1206,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2049,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),Z2049,Z2049⟩,⟨bk107.2.2.2.2.1.2,(zp false [23,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z697 u16 16),(zp true [31,59] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1395 92),(zp true [19,22,31] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1025,(zp true [7,41,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1604,(zp true [22,41,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 59 4 (by decide)),Z320,Z320⟩,⟨Z1153,(zp true [11,41,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1862,(zp true [35,59,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2816 120),(zp false [17,20,29] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z484 u26 26),(zp true [19,59] [32] 0 1 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u120 Z1236 120),(zp true [14,21,22] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u102 Z2090 102),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u92 Z3098 92),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z809,(zp true [41,59] [16] 1 0 (by decide)),Z809,Z809⟩,⟨(R u92 Z1464 92),(zp true [19,41,47] [] 0 0 (by decide)),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 41 5 (by decide)),Z160,Z160⟩,⟨Z1065,(zp true [11,14,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1621,(zp true [26,35,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z348,(zp true [7,41] [16] 1 0 (by decide)),Z348,Z348⟩,⟨Z1170,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1170,Z1170⟩,⟨Z1890,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨(R u120 (R Z2889 u118 118) 120),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,47] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2202 u110 110),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,11,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1507,(zp true [21,26,31] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z960,(zp true [7,19,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1572,(zp true [21,35,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 48 4 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1104,(zp true [11,22,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2672 120),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z383,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨Z1193,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2012,(zp false [17,23] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R u126 Z2983 126),(zp false [20,29,33] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1371,(zp true [14,59,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 30 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z999,(zp true [7,28,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1588,(zp true [22,28,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u102 Z283 102),(zb 54 5 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1133,(zp true [11,31,59] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z403,(zp true [14,47] [16] 1 0 (by decide)),Z403,Z403⟩,⟨Z1213,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2067,(zp false [29,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z747 u16 16),(zp true [35,41] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp true [19,22,62] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1030 92),(zp true [7,47,62] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1608,(zp true [22,47,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R Z2574 u118 118),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z328,(m.conC 7 (by decide)),Z328,Z328⟩,⟨Z1157,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z1870,(zp true [38,47,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2820 120),(zp false [17,23,30] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [21,31] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u120 Z1242 120),(zp true [14,21,41] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2094 120),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z813,(zp true [47,59] [16] 1 0 (by decide)),Z813,Z813⟩,⟨Z1470,(zp true [19,47,62] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 42 5 (by decide)),Z164,Z164⟩,⟨Z1072,(zp true [11,19,31] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1625,(zp true [26,41,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z352,(zp true [7,59] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1177,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1177,Z1177⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2893,(zp false [18,23,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1334 90) 92),(zp true [14,28,59] [] 0 0 (by decide)),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,20,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1516,(zp true [21,26,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z982,(zp true [7,21,31] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1576,(zp true [21,41,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1108,(zp true [11,26,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1754 u38 38),(zp true [28,41,62] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z387,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z387,Z387⟩,⟨Z1197,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z2021,(zp false [18,29] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [20,29,54] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,38] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(zp true [19,21,31] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1008,(zp true [7,31,38] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1592,(zp true [22,31,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u102 Z292 102),(zb 57 4 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1144 u118 118),(zp true [11,35,59] [] 0 0 (by decide)),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1841,(zp true [31,47,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2787,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,59] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1224 u56 56),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u102 Z2078 102) 120),(zp false [3,6,20] [] 0 0 (by decide)),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z3047,(zp false [29,30,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z758,(zp true [38,41] [32] 0 1 (by decide)),Z758,Z758⟩,⟨(R u92 Z1449 92),(zp true [19,28,47] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1034,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1613,(zp true [26,28,47] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z334,(zb 62 2 (by decide)),Z334,Z334⟩,⟨Z1161,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1879,(zp true [41,59,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2833,(zp false [17,29,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u120 Z1247 120),(zp true [14,22,26] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z823,(zp true [59,62] [16] 1 0 (by decide)),Z823,Z823⟩,⟨Z1489,(zp true [21,22,31] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 44 4 (by decide)),Z185,Z185⟩,⟨Z1091,(zp true [11,21,22] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u64 Z1640 64),(zp true [26,47,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2648,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z359,(zp true [11,21] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1181,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨(R u102 Z1982 102),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u90 Z1340 90),(zp true [14,31,47] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z905 u26 26),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1521,(zp true [21,28,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 18 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
