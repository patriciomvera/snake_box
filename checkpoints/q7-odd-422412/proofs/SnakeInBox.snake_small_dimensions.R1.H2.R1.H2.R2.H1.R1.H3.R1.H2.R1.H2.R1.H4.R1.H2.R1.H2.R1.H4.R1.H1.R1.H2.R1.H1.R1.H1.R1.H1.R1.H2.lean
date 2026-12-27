import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2573315 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416622771) (lf 1099011914909499570) (lf 155655)) (node (lf 97316511015049) (lf 7047159881) (lf 3359035) (lf 97316511015049)) (node (lf 120407060603019) (lf 6241853525) (lf 10469810204) (lf 120407060603019)) (node (lf 1482925) (lf 1908965) (lf 14630518874) (lf 1482925))) (node (node (lf 11208351879) (lf 16711622825) (lf 141303956283609) (lf 11208351879)) (node (lf 12013723795) (lf 13758980235) (lf 3408225) (lf 12013723795)) (node (lf 103914386186389) (lf 118211661586583) (lf 131951999451166) (lf 103914386186389)) (node (lf 12416589993) (lf 136905372803303) (lf 15436914790) (lf 12416589993))) (node (node (lf 13624254603) (lf 12685107357) (lf 3187075) (lf 13624254603)) (node (lf 118208171532423) (lf 15906611405) (lf 3506545) (lf 118208171532423)) (node (lf 87971601793174) (lf 1558296054712582170) (lf 548918) (lf 87971601793174)) (node (lf 7315365933) (lf 1941613) (lf 7315365933) (lf 7315365933))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 3522845) (lf 1171471)) (node (lf 972878684649324680) (lf 14027399313) (lf 102264245534736) (lf 972878684649324680)) (node (lf 10805813393) (lf 121510733455517) (lf 131953878499386) (lf 10805813393)) (node (lf 3288670225) (lf 1958119) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 1204359) (lf 12685090997) (lf 136905641320629) (lf 1204359)) (node (lf 114910844690577) (lf 14564270279) (lf 3547567) (lf 114910844690577)) (node (lf 102815008776331) (lf 14832804051) (lf 16241623068) (lf 102815008776331)) (node (lf 6912663591) (lf 7047274535) (lf 128657491050586) (lf 6912663591))) (node (node (lf 13356032135) (lf 1414163272302936090) (lf 1153058410180837560) (lf 13356032135)) (node (lf 14161436819) (lf 14698504331) (lf 3539297) (lf 14161436819)) (node (lf 121508719730829) (lf 118761685827734) (lf 442403) (lf 121508719730829)) (node (lf 8560118009301034123400) (lf 9150666052579048063176) (lf 128658296356966) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 851282596235411612) (lf 3482023) (lf 11476885643)) (node (lf 12416376981) (lf 130855844003982) (lf 3219847) (lf 12416376981)) (node (lf 1318945) (lf 120960977617098) (lf 827446) (lf 1318945)) (node (lf 15906218155) (lf 68727060930637) (lf 15906218155) (lf 15906218155))) (node (node (lf 9731956875) (lf 1745101) (lf 3490079) (lf 9731956875)) (node (lf 32437673631771) (lf 12470386349580669698066) (lf 126453501706256) (lf 32437673631771)) (node (lf 1368227) (lf 121510666272924) (lf 14630469699) (lf 1368227)) (node (lf 11879653521) (lf 1657386792259289136) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 991335) (lf 1335443)) (node (lf 7674638256168252850312) (lf 15638077641) (lf 3293509) (lf 7674638256168252850312)) (node (lf 120409073868939) (lf 16443482325) (lf 10603642910) (lf 120409073868939)) (node (lf 126455045701766) (lf 1071984270166999206) (lf 14630748250) (lf 126455045701766))) (node (node (lf 13490004103) (lf 103366643761306) (lf 1711436585662906428) (lf 13490004103)) (node (lf 954862087519248530) (lf 7315628109) (lf 3457387) (lf 954862087519248530)) (node (lf 8117414157133615939724) (lf 14564384981) (lf 14631067738) (lf 8117414157133615939724)) (node (lf 7181000715) (lf 1630362445917470794) (lf 15436054630) (lf 7181000715))) (node (node (lf 86321394720907) (lf 140750106329248) (lf 3211529) (lf 86321394720907)) (node (lf 14564139159) (lf 62128917192781) (lf 3473789) (lf 14564139159)) (node (lf 53328528777233) (lf 1810525) (lf 16107044918) (lf 53328528777233)) (node (lf 12684992653) (lf 132507057873101) (lf 12684992653) (lf 12684992653))) (node (node (lf 10671480971) (lf 127008023060679) (lf 3326245) (lf 10671480971)) (node (lf 32437673615371) (lf 133605361361107) (lf 9664692240) (lf 32437673615371)) (node (lf 434217) (lf 1585320401054597152) (lf 1015875) (lf 434217)) (node (lf 1466419) (lf 9445818464107210014896) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 3691307031) (lf 843831) (lf 9597689991)) (node (lf 5570453523) (lf 1663051) (lf 3391835) (lf 5570453523)) (node (lf 8043618171440365453450) (lf 5839151127) (lf 10603986974) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 66528037642343) (lf 16107044960) (lf 7046832169))) (node (node (lf 1812045835) (lf 68723570860085) (lf 17249018097) (lf 1812045835)) (node (lf 10671546503) (lf 13758980237) (lf 3375473) (lf 10671546503)) (node (lf 1288047087694594062) (lf 16711885013) (lf 16107462768) (lf 1288047087694594062)) (node (lf 837764100167843978) (lf 1071986469458690250) (lf 136355548954736) (lf 837764100167843978))) (node (node (lf 95118293082253) (lf 680003) (lf 3326221) (lf 95118293082253)) (node (lf 14564139145) (lf 62128917192721) (lf 85771570872336) (lf 14564139145)) (node (lf 1319071) (lf 68725987057749) (lf 119859250413626) (lf 1319071)) (node (lf 166029477330958) (lf 16175194343) (lf 166029477330958) (lf 166029477330958))) (node (node (lf 82209907429036952849072140) (lf 15503777927) (lf 3457327) (lf 82209907429036952849072140)) (node (lf 120407194837147) (lf 133605361344659) (lf 10469425180) (lf 120407194837147)) (node (lf 1482915) (lf 827491) (lf 128657222615126) (lf 1482915)) (node (lf 133603213598867) (lf 133605898215603) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 548871) (lf 12685058227) (lf 133605831098546) (lf 548871)) (node (lf 97316510998665) (lf 5973286921) (lf 3391803) (lf 97316510998665)) (node (lf 120409073885339) (lf 7852466261) (lf 15369207836) (lf 120409073885339)) (node (lf 1026919682631073954) (lf 1941733) (lf 14630559834) (lf 1026919682631073954))) (node (node (lf 13355835527) (lf 2039993) (lf 136905641238713) (lf 13355835527)) (node (lf 14161207443) (lf 129207314784459) (lf 3473761) (lf 14161207443)) (node (lf 103914386137229) (lf 118761685926086) (lf 16241639454) (lf 103914386137229)) (node (lf 11879653513) (lf 132506789404873) (lf 1982693) (lf 11879653513))) (node (node (lf 10403045515) (lf 103916399665309) (lf 3195139) (lf 10403045515)) (node (lf 963857191810515078) (lf 14027382927) (lf 3539313) (lf 963857191810515078)) (node (lf 87971601793166) (lf 1558295504352788506) (lf 14362001462) (lf 87971601793166)) (node (lf 7315234829) (lf 68727060930667) (lf 7315234829) (lf 7315234829))) (node (node (lf 17043571204103) (lf 1679561) (lf 3359007) (lf 17043571204103)) (node (lf 972878685320429704) (lf 16174948497) (lf 119856431841296) (lf 972878685320429704)) (node (lf 1319057) (lf 121510733389981) (lf 16241868858) (lf 1319057)) (node (lf 7583703057) (lf 1657386792527921232) (lf 7583703057) (lf 7583703057)))) (node (node (node (lf 1335431) (lf 12416622741) (lf 134706483601589) (lf 1335431)) (node (lf 6493974569610265067656) (lf 15638012103) (lf 3178821) (lf 6493974569610265067656)) (node (lf 120407194820747) (lf 16443416787) (lf 136349911810076) (lf 120407194820747)) (node (lf 6912532487) (lf 128108608643271) (lf 131956025983066) (lf 6912532487))) (node (node (lf 1188989886728839174) (lf 1414162721943142426) (lf 1121530463204868280) (lf 1188989886728839174)) (node (lf 10537312403) (lf 15772246155) (lf 3211625) (lf 10537312403)) (node (lf 6936696433977169445004) (lf 118211594469526) (lf 1335350) (lf 6936696433977169445004)) (node (lf 3959791659) (lf 8855486620552901755048) (lf 131956831289446) (lf 3959791659))) (node (node (lf 13624369291) (lf 17248526521) (lf 3514795) (lf 13624369291)) (node (lf 14563860629) (lf 130855843971214) (lf 3375485) (lf 14563860629)) (node (lf 18144022470673) (lf 120960977617050) (lf 1876022) (lf 18144022470673)) (node (lf 12685025453) (lf 68727060930605) (lf 12685025453) (lf 12685025453))) (node (node (lf 87420906365063) (lf 125358554317000) (lf 3522847) (lf 87420906365063)) (node (lf 50029859676187) (lf 120410953392339) (lf 128652524994576) (lf 50029859676187)) (node (lf 1400995) (lf 121510263619740) (lf 15435874371) (lf 1400995)) (node (lf 16174686377) (lf 132507057856721) (lf 16174686377) (lf 16174686377)))) (node (node (node (lf 89070240874630) (lf 16443154581) (lf 991319) (lf 89070240874630)) (node (lf 7674638256168252833928) (lf 15638143177) (lf 3342661) (lf 7674638256168252833928)) (node (lf 8043492070650799079562) (lf 14832803989) (lf 102265185058846) (lf 8043492070650799079562)) (node (lf 3288670247) (lf 1071984270166769830) (lf 1876064) (lf 3288670247))) (node (node (lf 11342585993) (lf 846779546229620890) (lf 1711436585126035516) (lf 11342585993)) (node (lf 1237015) (lf 14027432139) (lf 3506539) (lf 1237015)) (node (lf 8117414157133615890572) (lf 136903762043081) (lf 1335392) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 1630362445917470762) (lf 131957099724906) (lf 102815948431499))) (node (node (lf 112709673787531) (lf 140750106263712) (lf 3227913) (lf 112709673787531)) (node (lf 12416360585) (lf 53331750395921) (lf 3506557) (lf 12416360585)) (node (lf 10805829789) (lf 68725987057755) (lf 1982518) (lf 10805829789)) (node (lf 15906349229) (lf 130307900154029) (lf 15906349229) (lf 15906349229))) (node (node (lf 10671480967) (lf 118210990497927) (lf 3211559) (lf 10671480967)) (node (lf 50031738740763) (lf 133605361377491) (lf 86871887822876) (lf 50031738740763)) (node (lf 10773348927599370633250) (lf 133606435250403) (lf 119861129461846) (lf 10773348927599370633250)) (node (lf 11289650596080848748562) (lf 9445818464107209818288) (lf 11289650596080848748562) (lf 11289650596080848748562)))) (node (node (node (lf 11208302727) (lf 1515701) (lf 712759) (lf 11208302727)) (node (lf 10403094675) (lf 58829979607051) (lf 3473755) (lf 10403094675)) (node (lf 8043618172539877081226) (lf 119311441748167) (lf 15369224222) (lf 8043618172539877081226)) (node (lf 7046766601) (lf 66528037642313) (lf 1982560) (lf 7046766601))) (node (node (lf 9597722763) (lf 68723570860061) (lf 2105593) (lf 9597722763)) (node (lf 14429708439) (lf 14832771277) (lf 3408241) (lf 14429708439)) (node (lf 1288047087694561294) (lf 16711885001) (lf 16644333688) (lf 1288047087694561294)) (node (lf 1053936882281627786) (lf 1071986469458690218) (lf 16107143280) (lf 1053936882281627786))) (node (node (lf 112710479126669) (lf 811075) (lf 3457297) (lf 112710479126669)) (node (lf 828750302433935496) (lf 16174948557) (lf 86871082516496) (lf 828750302433935496)) (node (lf 10805829777) (lf 53332555767837) (lf 12483035194) (lf 10805829777)) (node (lf 166029074677774) (lf 1974511) (lf 166029074677774) (lf 166029074677774))) (node (node (lf 82209907429036952849072136) (lf 127008023044231) (lf 3506479) (lf 82209907429036952849072136)) (node (lf 102814874558611) (lf 981902380739747986) (lf 10469531676) (lf 102814874558611)) (node (lf 1417385) (lf 860261) (lf 131955757547606) (lf 1417385)) (node (lf 837768498751226002) (lf 134156727894226) (lf 837768498751226002) (lf 837768498751226002))))) (node (node (node (node (lf 9518817198302440800262) (lf 12148170901) (lf 2007157) (lf 9518817198302440800262)) (node (lf 114910844559501) (lf 7047028745) (lf 3522875) (lf 114910844559501)) (node (lf 102815008776339) (lf 7852433429) (lf 126454307012636) (lf 102815008776339)) (node (lf 1368103) (lf 2007269) (lf 15369715802) (lf 1368103))) (node (node (lf 11208417415) (lf 1531963) (lf 1153058410180968664) (lf 11208417415)) (node (lf 12013756563) (lf 120410282221707) (lf 3490145) (lf 12013756563)) (node (lf 121506572181645) (lf 972895731106496662) (lf 136350046027806) (lf 121506572181645)) (node (lf 15637881001) (lf 136904835915977) (lf 16644874360) (lf 15637881001))) (node (node (lf 11476787339) (lf 12685058205) (lf 3293443) (lf 11476787339)) (node (lf 10805764245) (lf 130855844004038) (lf 3252619) (lf 10805764245)) (node (lf 87971601760398) (lf 121510733439131) (lf 14630469686) (lf 87971601760398)) (node (lf 11879686315) (lf 62129722712141) (lf 11879686315) (lf 11879686315))) (node (node (lf 2080514063) (lf 1745097) (lf 3408159) (lf 2080514063)) (node (lf 972878685320413320) (lf 1080978823225868432) (lf 9664462864) (lf 972878685320413320)) (node (lf 319523) (lf 121510666338508) (lf 136351925076026) (lf 319523)) (node (lf 62125695672337) (lf 1657386792527921200) (lf 62125695672337) (lf 62125695672337)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 1103514964915290292) (lf 1204363)) (node (lf 7674566190327676371080) (lf 13490512009) (lf 3195205) (lf 7674566190327676371080)) (node (lf 120409073901723) (lf 14832836821) (lf 10469998620) (lf 120409073901723)) (node (lf 88859811120682653817520134) (lf 128108608643239) (lf 16242131034) (lf 88859811120682653817520134))) (node (node (lf 9731907719) (lf 103366643826858) (lf 1153058409375531192) (lf 9731907719)) (node (lf 12147990677) (lf 129207314768011) (lf 3309929) (lf 12147990677)) (node (lf 8117288054694580748428) (lf 1777753) (lf 12483584058) (lf 8117288054694580748428)) (node (lf 7181017131) (lf 9150666052578913616040) (lf 16242229350) (lf 7181017131))) (node (node (lf 13624500363) (lf 17248526513) (lf 3547567) (lf 13624500363)) (node (lf 12416376969) (lf 130855441318030) (lf 3391869) (lf 12416376969)) (node (lf 53328528793629) (lf 120960977551514) (lf 15435874358) (lf 53328528793629)) (node (lf 11879686285) (lf 110016382146554406048989228) (lf 11879686285) (lf 11879686285))) (node (node (lf 9731956871) (lf 14430052551) (lf 3178789) (lf 9731956871)) (node (lf 50031738724379) (lf 133605092925651) (lf 16241524752) (lf 50031738724379)) (node (lf 1466531) (lf 1585320401323098144) (lf 16107044931) (lf 1466531)) (node (lf 16174686353) (lf 141303419314385) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 2617319431) (lf 3691405351) (lf 991287) (lf 2617319431)) (node (lf 1204243) (lf 14564270217) (lf 3162451) (lf 1204243)) (node (lf 8043618172539944263826) (lf 5973401683) (lf 117658348077086) (lf 8043618172539944263826)) (node (lf 2751782921) (lf 1071983720075411622) (lf 15435874400) (lf 2751782921))) (node (node (lf 13490069641) (lf 102816283967642) (lf 2105583) (lf 13490069641)) (node (lf 10671546515) (lf 14832738507) (lf 3244397) (lf 10671546515)) (node (lf 1302559) (lf 14564384969) (lf 1876131) (lf 1302559)) (node (lf 129205167038635) (lf 1630362445917274154) (lf 136355146301546) (lf 129205167038635))) (node (node (lf 95118293049483) (lf 140749837828256) (lf 3178765) (lf 95118293049483)) (node (lf 14563844233) (lf 62128917192777) (lf 3539325) (lf 14563844233)) (node (lf 10805829789) (lf 53332555816989) (lf 16643981366) (lf 10805829789)) (node (lf 8707709976289488486540) (lf 1080994217999302828) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 711647915559436422) (lf 15503909063) (lf 3309863) (lf 711647915559436422)) (node (lf 87421711769747) (lf 120410953375891) (lf 10469269532) (lf 87421711769747)) (node (lf 1384611) (lf 1053968771944571042) (lf 15369683030) (lf 1384611)) (node (lf 102816485367955) (lf 9445818464106941382832) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 13355786375) (lf 16711622837) (lf 8121032793) (lf 13355786375)) (node (lf 12013707411) (lf 14698520779) (lf 3318163) (lf 12013707411)) (node (lf 51129237069837) (lf 119311441748119) (lf 126454441230366) (lf 51129237069837)) (node (lf 12416524455) (lf 66528037642281) (lf 16643981408) (lf 12416524455))) (node (node (lf 10403029131) (lf 12685107381) (lf 2105585) (lf 10403029131)) (node (lf 14429642887) (lf 15906513101) (lf 3457393) (lf 14429642887)) (node (lf 1288046537603203086) (lf 1117012018962530504) (lf 1335420) (lf 1288046537603203086)) (node (lf 7315234859) (lf 1071986469458493610) (lf 16644980856) (lf 7315234859))) (node (node (lf 112711552966797) (lf 598083) (lf 3490065) (lf 112711552966797)) (node (lf 972865490509791368) (lf 14027432081) (lf 10939924496) (lf 972865490509791368)) (node (lf 10805813393) (lf 68725987057741) (lf 15369453626) (lf 10805813393)) (node (lf 1450033) (lf 16040943847) (lf 1450033) (lf 1450033))) (node (node (lf 79724190736521) (lf 1035945575462789254) (lf 3522863) (lf 79724190736521)) (node (lf 120407060603027) (lf 1089990970819895442) (lf 119857237147676) (lf 120407060603027)) (node (lf 1482921) (lf 893029) (lf 16242098262) (lf 1482921)) (node (lf 4094074931) (lf 134156727894194) (lf 4094074931) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 136905641320661) (lf 1138823)) (node (lf 114910844559497) (lf 14027399367) (lf 3350935) (lf 114910844559497)) (node (lf 120407194820755) (lf 14564368595) (lf 131951865233436) (lf 120407194820755)) (node (lf 6912548903) (lf 1892455) (lf 126458467762266) (lf 6912548903))) (node (node (lf 13355901063) (lf 1414163272303001626) (lf 1153058410180968632) (lf 13355901063)) (node (lf 14161240211) (lf 15772377291) (lf 3514795) (lf 14161240211)) (node (lf 121508719730837) (lf 118761685926038) (lf 10604216350) (lf 121508719730837)) (node (lf 15637749897) (lf 136904835915945) (lf 1876092) (lf 15637749897))) (node (node (lf 13624270987) (lf 12684992669) (lf 3350935) (lf 13624270987)) (node (lf 10134659209) (lf 114362766901390) (lf 3187075) (lf 10134659209)) (node (lf 87421510402190) (lf 121510733373595) (lf 786486) (lf 87421510402190)) (node (lf 12684992683) (lf 62129722712109) (lf 12684992683) (lf 12684992683))) (node (node (lf 87420906365067) (lf 1876169) (lf 3473695) (lf 87420906365067)) (node (lf 1269787) (lf 1728595) (lf 15369109520) (lf 1269787)) (node (lf 417827) (lf 121510666338460) (lf 12483264570) (lf 417827)) (node (lf 11879686289) (lf 1657386792527724592) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 1117027413064843444) (lf 1335435)) (node (lf 7674638256168252850316) (lf 14564335817) (lf 3227973) (lf 7674638256168252850316)) (node (lf 120409073868947) (lf 16443449557) (lf 10940039198) (lf 120409073868947)) (node (lf 92370185240710) (lf 1071984270166999238) (lf 136354072559706) (lf 92370185240710))) (node (node (lf 11342520455) (lf 103366643826842) (lf 1711436585663037532) (lf 11342520455)) (node (lf 14295474325) (lf 1053962173263995018) (lf 3391851) (lf 14295474325)) (node (lf 8117414157133615939732) (lf 136903762043093) (lf 14630469667) (lf 8117414157133615939732)) (node (lf 7181131819) (lf 59930564976683) (lf 136354877866086) (lf 7181131819))) (node (node (lf 9887797121271134789642) (lf 103366442483872) (lf 3178761) (lf 9887797121271134789642)) (node (lf 14563860617) (lf 1712209) (lf 3416479) (lf 14563860617)) (node (lf 53328528793617) (lf 120410617757850) (lf 15704342582) (lf 53328528793617)) (node (lf 15906250925) (lf 110016824868412175078228012) (lf 15906250925) (lf 15906250925))) (node (node (lf 10671497359) (lf 15503794375) (lf 3195173) (lf 10671497359)) (node (lf 32437673615379) (lf 118211795902611) (lf 136349106503696) (lf 32437673615379)) (node (lf 1859747) (lf 1585320401323032608) (lf 16643981379) (lf 1859747)) (node (lf 1080961228892078224) (lf 9445818464107210014928) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 2617434119) (lf 3691405335) (lf 843863) (lf 2617434119)) (node (lf 1812127763) (lf 15638012041) (lf 3359067) (lf 1812127763)) (node (lf 8043618172539944263818) (lf 5973401623) (lf 119857371365406) (lf 8043618172539944263818)) (node (lf 7046766631) (lf 1908841) (lf 15704342624) (lf 7046766631))) (node (node (lf 900812294115631238) (lf 1548349) (lf 2097390) (lf 900812294115631238)) (node (lf 14429642899) (lf 15906480331) (lf 3309933) (lf 14429642899)) (node (lf 1288047087694594070) (lf 16711885015) (lf 15436374118) (lf 1288047087694594070)) (node (lf 129205167022219) (lf 130307900137643) (lf 16242311280) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 614467) (lf 3244301) (lf 112710479093899)) (node (lf 14564139157) (lf 53331750363153) (lf 3383707) (lf 14564139157)) (node (lf 10805829777) (lf 68725718605853) (lf 1015862) (lf 10805829777)) (node (lf 166029477363726) (lf 16175194347) (lf 166029477363726) (lf 166029477363726))) (node (node (lf 1187857) (lf 14430036103) (lf 3359023) (lf 1187857)) (node (lf 87421711769739) (lf 133605092909203) (lf 10940022812) (lf 87421711769739)) (node (lf 1417379) (lf 1089999767986790562) (lf 126458199326806) (lf 1417379)) (node (lf 133603213615283) (lf 134706483716307) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 10134610055) (lf 1515689) (lf 141303956283625) (lf 10134610055)) (node (lf 10403111059) (lf 15772262603) (lf 3375457) (lf 10403111059)) (node (lf 85837127663781805736280084) (lf 119311441649815) (lf 128653464518686) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 108807751456828358694338600) (lf 1015904) (lf 15637749927))) (node (node (lf 11476770955) (lf 12685107373) (lf 3162371) (lf 11476770955)) (node (lf 118208171532435) (lf 14027432077) (lf 3482023) (lf 118208171532435)) (node (lf 87421577519247) (lf 1558296054712647706) (lf 12482723894) (lf 87421577519247)) (node (lf 4094042157) (lf 1071985919098699946) (lf 16644014200) (lf 4094042157))) (node (node (lf 918828891648401546) (lf 630851) (lf 3522833) (lf 918828891648401546)) (node (lf 972878685320429716) (lf 16174948553) (lf 9664118800) (lf 972878685320429716)) (node (lf 1319069) (lf 68725987057693) (lf 126456320278586) (lf 1319069)) (node (lf 3288702993) (lf 1958123) (lf 3288702993) (lf 3288702993))) (node (node (lf 97316511015053) (lf 5973352521) (lf 3162419) (lf 97316511015053)) (node (lf 102814874558603) (lf 5973385299) (lf 10469769244) (lf 102814874558603)) (node (lf 1876137) (lf 1876195) (lf 136353804124246) (lf 1876137)) (node (lf 7852171285) (lf 134156727763122) (lf 7852171285) (lf 7852171285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa2e0c1e309c9 0x1940eb45c3851e 0x118e26b84628b8b 0xb222e3c04500e9) (w 0xdcc1c745c985ba 0x173619a826a8b97 0x127a23bc4d708ed 0x135c24045cf88c6)) (q (w 0x16ac16c84e88903 0x148416c84da8ba3 0x175615383488ba7 0xb2a2ebc19f0759) (w 0xacc2e145d9803e 0x9aa2eec2cb0bb7 0x9aa170c2dd05c2 0x113423545df8542))) (q (q (w 0x123c26284b488d7 0x11721e7c261079e 0x123e260845d894e 0x119a25ac4770971) (w 0x5122f0c479097e 0x2f419445e38172 0x179e07981388bcb 0x17a6209841b0aa9)) (q (w 0x17a42bf84150a85 0x17762ee82cc8aff 0x104620884150a99 0x10442aa84190b5d) (w 0x16be0d781d68823 0x17ae0b681f90025 0x7cc23684c708fd 0xa3c19441f382e6)))) (q (q (q (w 0x178409c447f850e 0x80610081fa8bdb 0x12822f7c3370859 0x5122f8c4cd099e) (w 0x2ec2a145f38176 0x129c25245f58282 0x17e62e7836e8bef 0x127c24bc4d7092d)) (q (w 0x120e267848289af 0x14c400945fb88ca 0x17f629e80128a63 0x4a299c5330025) (w 0x72c124452d8a5a 0x124a2ffc25104aa 0x18062388261088e 0x1732301c2750589))) (q (q (w 0xbcc19145cd8662 0x11e622484788c0b 0x45608b800d0229 0x45e13585350025) (w 0x14d61f4844d0985 0x1452303c09f0185 0x4a28ac5110836 0x113423e46098a56)) (q (w 0x133626784cc8c17 0x10a2225c44b08d1 0x1c40a14469866e 0x4c307c1090c1b) (w 0x14f40c1452b8a56 0x1054292453d8b4e 0x111c23845a78a22 0x2d40a0444782e6))))) (q (q (q (q (w 0x8b2308c10508e3 0x1672309c22f0092 0x126230ac547082a 0x9b41654617899e) (w 0xc4c09380b08c33 0x11c03a4127841e 0xd2230dc2cb058a 0x814058461d8552)) (q (w 0xdfc1c283fa8c3f 0x7642f0813a8c43 0xcc417783268c47 0x112622484bc85df) (w 0x13fc2cf83570b01 0x71c0e983bc897b 0xe0c15e83d48c4b 0x18a613c82ca8c4f))) (q (q (w 0x18ae11d81af0451 0x10fa316c1590281 0x5cc002846d098e 0x18c60d781da8c5f) (w 0xda319c08101b5 0x10fc0024635852a 0xa1c13e443f8882 0x18de26684ba8883)) (q (w 0xb2231cc0270595 0xdaa220c2cd0882 0x4341a5463b8612 0x18fe16f826a8c7b) (w 0x132a226c44d0909 0x1cc0a244858902 0x11402383be8c83 0x43c17a834e8c87)))) (q (q (q (w 0x173405b83248c8b 0x12be26784ae864b 0x125225ac4b503ad 0x178a245c48b098e) (w 0xf0c219449580e6 0x178e179834e898f 0xb32323c3c307cd 0x180a324c3e104ea)) (q (w 0xc34135460387c2 0x193613682c48c97 0x1092327c2770655 0xeaa328c397080a) (w 0x194e2128429034a 0x94a23ec53508f9 0x942104c2550412 0x84420745358406))) (q (q (w 0x5d60ba80128cab 0xdd2300c60102e5 0x9a41b4437586fe 0xb641b8436786ce) (w 0x195e02582cc86d3 0xc9a253c4a70981 0x17342f244c185e6 0x196618883fa8bcb)) (q (w 0xb1232dc2f10696 0x10a232ec3df054e 0xc9a0d2c425034a 0x137a32fc32b0512) (w 0x70c300466180ca 0x19962e7836c8cc7 0xad41a54667826e 0x133c2324669869e)))))) (q (q (q (q (q (w 0xa441438392899f 0xec61e183b08cd7 0x942336c0f3026d 0x133c24c466f82be) (w 0x3cc1a0866d0933 0x12c425f849a899f 0x12c62e783708937 0xd02338c2750655)) (q (w 0x10c164467386a6 0x135c1b646758096 0x55c0a244d7867e 0x129625384a48cef) (w 0x952253c4b1026d 0x904337467983d2 0x124e24982608cf7 0x10da33ec02d01b5))) (q (q (w 0x173c09b467f887a 0xc8c01383268b9f 0xb2401182c48d03 0x9dc00f82cc8d07) (w 0x1a0c13e46858c9e 0xcb41b64687858a 0x1a1e1ef86868d13 0x1a2e1f18637085d)) (q (w 0x175e1c785d70729 0x1a361d084390849 0x982347c0f30455 0x81c20744918922) (w 0x982348c3fb0806 0x4441a7448b8916 0x1a56120822e8d27 0xfba34bc2750645)))) (q (q (q (w 0x27430f46998742 0xdd60b78374813b 0x6420c7c169031d 0xe14206419182d2) (w 0xdde0b78376881b 0x6ea0dcc16b0371 0x5b40fd41bb82d6 0x103e1c2840e83f7)) (q (w 0xeaa1d4c3810751 0xe041d643ab8702 0xe0e1c183d4875b 0x1952100c16d0401) (w 0xdec1cf43d58622 0xe7e1be83cc86f7 0x632174c25905d1 0x2dc177418d82ca))) (q (q (w 0x7ce0b381f285df 0x121e6c4450009 0x11b40b940058886 0x5ce23781728887) (w 0x116a130c48d04c1 0x122422f4445897e 0x117e244846088b7 0x5ca002c4c90009)) (q (w 0x132413041738992 0x114e262845284c3 0x12421e6c49d0799 0x121c22c4461893a) (w 0x5a60b4801288b3 0x4a0bcc1790025 0x5ac009416f82de 0x5b60b6801282d7))))) (q (q (q (q (w 0x4a0bbc1770025 0x14dc009446d8a1e 0x121e29c801288df 0x4a244c4f70025) (w 0x1374009448d8a76 0x2e00581828027 0x60a007c00f0305 0xdfc1bb40118022)) (q (w 0xdde1c283d48307 0xf56007800b02d9 0x8d411781c70375 0x12461848658838f) (w 0x12761fe830b0805 0xaba25fc3d9086d 0x11241f344c5808e 0x137605182fa8993))) (q (q (w 0x46227bc0450375 0x8dc129450f8012 0x126419f453783ba 0x14ee0e483828a73) (w 0x19561dc861f877e 0x12da32cc02102d1 0x5121cfc39f08c2 0xf24300406b80d6)) (q (w 0x72c0f744b78796 0x1952300c25504a2 0xb9c1934655854e 0x1a76011832a8d37) (w 0xc9a174c48b05d1 0x69c071448b8176 0x172e1ee85ca8d3f 0xee2350c3730d21)))) (q (q (q (w 0x1a961ee86a386e6 0xe42353c245001d 0x103a354c3950516 0x9ec19446ab8422) (w 0x1ab62fc813684f7 0x1abe0db80ff0461 0x9aa29cc539026d 0x14ea1b1c36306c2)) (q (w 0x14ee1dc83bf0582 0x8ec1b785f10865 0xa40c745f186be 0x10da014c391071e) (w 0xc1c2ed46b187ba 0x1ace1e883b88bb7 0x1ad6199832f04d5 0xce619d833904d5))) (q (q (w 0x95219dc3d7086d 0xaec2e143d78446 0x88c21645c3861a 0x19441f146b78876) (w 0x13342518449085e 0xbe420146518942 0x1aee15d826a8d73 0xe3a35ec0590115)) (q (w 0x9aa35fc3e104ea 0x7240dc46c1853e 0x9dc2ec83288d87 0x1b1625283e68bb3) (w 0xefc363c0450591 0x1aca364c3df0556 0xb22359c3df053e 0x7741f246cb8532))))))) (q (q (q (q (q (q (w 0xf9615a864a83bb 0xb22366c28b0589 0x101c1fd46cf8556 0x1722369c2ed0da3) (w 0xadc1f745c9853e 0x10e41ed83a10c06 0xb6c31f43ef85b6 0x18fe16f864c85b7)) (q (w 0x1a1a326c2f7064d 0xb2a343c263053e 0x131613a8603098a 0x1b56166804b0285) (w 0x9aa101c20303f5 0x20401b46b38d66 0x1b6618382fc8daf 0x9d419480a30d2d))) (q (q (w 0x29c04f86708db7 0xe3c14985d68dbb 0x9b417b83228dbf 0x1b8e13683228dc3) (w 0xc3c20646e585e6 0x1b9e1ef8436881b 0x1b1616c86c506d1 0x175a02fc2b900bd)) (q (w 0x28c0b442b986e6 0x9d420845d7804a 0x3d430446e98afe 0x1bb621e85508dd7) (w 0x10ec2f446ef83c6 0x19c417b85528de3 0xe6421d85548de7 0xda4251844907d2)))) (q (q (q (w 0x1bbc379854d05b2 0x1bb43788543017e 0x50407a84f88ddb 0x2fc376814902a2) (w 0x137a376c6f10a86 0x18b2376c6ed00de 0x1bb41968327014e 0x151c3788543017e)) (q (w 0x1bb403886088ddb 0x3e42a246ed80e6 0x2ec2bf46f189f2 0xdcc1df46f38876) (w 0xb3416e82ae8deb 0x1be605c86088def 0x177237dc23b0865 0x193c13b8329060e))) (q (q (w 0x1bcc33b46fd886a 0x1bc233bc6ed09be 0x12da378c35f06a6 0xfa21cdc39b073a) (w 0xc140ff839b0dde 0x8ec2f8811f0862 0x43407c853f09f2 0x39c2a485290a82)) (q (w 0x12a422f843b0aaa 0x128426684a30892 0xb642ab86f106de 0x47e33b843d0aa2) (w 0x154a0ffc6ef0ced 0xf041cc854d0d4a 0x191c2a783e707d2 0x112421d855503fe))))) (q (q (q (q (w 0x15141a082990946 0x127c24b80e7023e 0x10f42a882d906de 0x151c2ab86f10cee) (w 0x7fe07b86ea823f 0x13e4182c1510a8d 0x5240a280b903fe 0x47e3768677023e)) (q (w 0x47c1ccc1590285 0x10d4367411f8dda 0x4400786088737 0xbdc338439d8a96) (w 0xe76005839c88bf 0x12de187830707f5 0x12da33bc14d09f1 0x29c1a446cf86e6))) (q (q (w 0x10e434c46eb869a 0x137618384dc8d33 0x9521cec54b0739 0x7e411746ed843e) (w 0x91c122839c8ddf 0x4c404d81328de3 0x1b403486088de7 0x1a8c1b9861e8dff)) (q (w 0x18242f586b88c3f 0x7dc20483fc8d73 0x1c0e0ad82548e03 0x1c1611f823d0739) (w 0x1822383c0ed0c55 0xe72384c09f0cea 0x4e2385c21b043e 0x9bc135470d81d6)))) (q (q (q (w 0x1c460a884f28e1f 0x131c26584810c55 0x1b416544818476 0xaf4364471384ee) (w 0xc8c2eb83288e2b 0x11f623e81d88e2f 0x12d632381af0969 0x5b236cc6d90651)) (q (w 0xc2435d47198142 0x7ea35dc34f069a 0x1c6e20183fb040e 0x176e16585db0651) (w 0x100a38ec2f30805 0x81e17983fb040e 0xbcc10381fb0805 0x1b5603886d48e3f))) (q (q (w 0xe3c1ca819f031d 0x193c18383288e43 0xf84314472384ee 0xefc36183b88c53) (w 0x1c9605f81408d87 0x1aea393c2750729 0xa1e16682c9050e 0x9aa394c10b0285)) (q (w 0x9d4390472b84e2 0x1cbe21d86e68e5b 0x61e0c581870c5d 0x62e1768331064d) (w 0x1682317c1e309c1 0x1cc61bf83810d7e 0x9d432485db0ce1 0x1cce13a83928bb7)))))) (q (q (q (q (q (w 0xe520e9c1d30705 0xca239ac0210046 0xb3c365427184e2 0x19fe1ed867e8d97) (w 0x9f239bc1890b29 0xadc1df47398512 0x1cdc2a342b78776 0x1cee02d80928e6f)) (q (w 0x15ca39ec35f06d9 0x8c22b9c5450836 0x74e15b83bb03a6 0xa3e14782910855) (w 0x1574007800b0a59 0x1cfe08682348a5b 0x14b23a0c10708e1 0x3c236452d8022))) (q (q (w 0x146c008851b0016 0x1d161b983948e87 0x3720abc15700d5 0xd5428640318062) (w 0x3d4392474786a6 0x13f41af85908e4b 0x8f412844fd8e8e 0x1d260d180da8e8f)) (q (w 0x95225ec4fd0979 0x147a27ec43b0442 0x54015474b8786 0xd406e40158506) (w 0x14723a7c1630e9b 0x40c1a547518742 0xece0d783b28207 0x172a3a9c3530a2d)))) (q (q (q (w 0x1452149c2930512 0xe8c135475584ea 0x98c30f43d187a2 0x1c821e8c3d1075a) (w 0x1d541b983dd000e 0x1c0638081b88eaf 0x1d661fe81f70371 0x1c043ac840b07a1)) (q (w 0x146c0e483b70e86 0xdcc1ee8395033e 0x7263ab87550b96 0xe8e28d83a30d65) (w 0x6c1d186df01c1 0x175c10985cb0e42 0x83428d840b0d22 0x1d5c0c087010eb2))) (q (q (w 0xdcc1ee8755072a 0x83605481fa8037 0x127420783a50d81 0x1a8c28d820d07fa) (w 0x6c3a181b50392 0xdcc1ee8395033e 0x1c820e4c7550b96 0x100a106c1fb0012)) (q (w 0x1d0c0da820d0392 0xf741ca819f0036 0x6e3aa85cb06e6 0xe9413586d30a29) (w 0x6c15b87550b96 0x169c28d837307ba 0x67e11f82308037 0x6d612382450e85))))) (q (q (q (q (w 0x14442d384190ea1 0x147400d85228393 0xc8c145842c841b 0x90421d82508427) (w 0xa3401b428b8446 0x79c0f4839c8647 0xe8e05680e4872b 0x137205ac0b50df1)) (q (w 0x10402f43a5863a 0xede1ec869880bf 0xa2a00ac1950029 0x10ec1eb428b82be) (w 0xf5600883d487a3 0x1c9a0abc0b902ad 0xccc10943d787c2 0xf6631086908427))) (q (q (w 0x1cb212cc25905d1 0x5940c342e987c2 0x102e1ed863e830f 0x131226ec3df0ca9) (w 0xf842ed44c587c2 0x176e1ee861e8a37 0x143215cc3dd0571 0x14b230fc59f029a)) (q (w 0x103c1fe452d8aba 0x7c34e455d893a 0x143e003850e8c43 0xe461c886a90759) (w 0xe0e1dd82b70705 0x2c00780110919 0xaac22043ad8b4a 0x123c03d43bb800e)))) (q (q (q (w 0x3c008816e8883 0x1b32247c37f0016 0x1a0231fc3ab0522 0x7a43a1465585e6) (w 0x94412a823f047a 0x1a460a4815109b6 0x191a34cc2ad0d25 0x192a31bc4c70c6e)) (q (w 0x1a76193832b0512 0x1a42351c1e309b5 0x1d0c12084f3043e 0x10ca354c23f047a) (w 0x7ac11b83f10782 0x133411f823d0e86 0x1aa4167836f0942 0x149c28c835f087a))) (q (q (w 0xfc60e4824109e6 0x7ac1f881c907e9 0x10f411f823d0e86 0x106428841c987b6) (w 0x1a2421641eb8a3a 0x88421d83a70d22 0x131c26985f70b4e 0x148c1af801b0a3e)) (q (w 0x14640e4852103d6 0x149c12084f3046e 0x6e11f823d0e86 0xe9c213840d0859) (w 0x2c0b541c98442 0x10642d643a78022 0x44005853287e3 0x17842f343f5801e)))))))) (q (q (q (q (q (q (q (w 0x3c009440d83ae 0xfd62c983f4884f 0xd2a2c9c0650819 0x16b617986690d3a) (w 0xc9a0adc15b04a5 0x65c1bd45e18e32 0x16c1b241978712 0x15f2344c12f0256)) (q (w 0xe04212457d8836 0x79c1294385870a 0x1a7603281388d23 0x6bc2c946a981e6) (w 0xd741ac84608b27 0x3ec0fa822e86b3 0x3d607a847083eb 0xf3a1aec06d0c51))) (q (q (w 0xd4c1b743cf8562 0x11c621d857e88c3 0x10fa314c2a70d05 0x127417d40f181e2) (w 0xebc1a0443f8806 0x86c33743418866 0x87421443af848a 0xb6423044098812)) (q (w 0x3cc1a986ac88c3 0x1b060ac86ec8d67 0x10da077c0ef01e1 0x15dc23880f187c2) (w 0x942238c5430832 0x12414346cd8446 0xef2376c3bf0c86 0x3ba0e7c1c5039e)))) (q (q (q (w 0x199435446f9802e 0xc642e7466586a6 0x14e218cc4d706da 0xc5e18c8315062e) (w 0xef218cc3530861 0xa5c01b43d387a6 0x3ae0758666852f 0x105e20d84170a99)) (q (w 0x44a1d3c00f074d 0x3aa26bc011001e 0x184c0dd40eb86aa 0x132423341bb845a) (w 0x199e3a985268a73 0x135e1d384d70469 0x115a18bc0f3062d 0x1054285445388a6))) (q (q (w 0x164098445789f2 0x135e1ea84d68a17 0x109e0058011084d 0x1aa600380090235) (w 0x36a380c0f30a7d 0x10641064727815a 0x15dc20c8542841b 0x442444417882e)) (q (w 0x802244c00f0016 0x2a61fd83fd0152 0xe9a2a1c1af0d1d 0xfc42a941c5838a) (w 0x1c2c20a83ac874f 0xfc610d821f075b 0x15de2c784150a89 0x163e0a6814f09b1))))) (q (q (q (q (w 0x149a347c6a30a41 0x6bc2d9461f8c3e 0x10542df46a38ac2 0x6040f745bf8aae) (w 0x1c4426d472d82fa 0x12d429047118b1e 0x158225ac5130a4e 0x83428845618c5e)) (q (w 0x137c20a84ee841b 0x14fc20a85648c5f 0x1d460a584fe8acb 0x19923a9c23f0d21) (w 0x10542dc4665829e 0x2c29845b98aa2 0x14c62c28011001e 0x109a2c2c1e702b5))) (q (q (w 0x79c127475589ce 0x914298475782c2 0x10f419d4759848e 0x1d6e25b83d88677) (w 0x16423abc2470ead 0x1bf22c8c56701e6 0x3cc27046fd80da 0x4ec09b806509c6)) (q (w 0x1a9e12386a689c3 0xef21c7c381071d 0x9d419446278c4e 0x1d7e0db83be8ebb) (w 0x1d8613a83e10bb9 0x109a3b1c161025d 0x53c2c784e7075e 0x57c353824e884f)))) (q (q (q (w 0x6cc07f819e89cf 0x163e0b18678833f 0x75a1dfc16b077d 0x140c24441d78bda) (w 0x9040af824e8913 0x136416c85068a07 0x3de07b860c8bdb 0x7d233cc0670e51)) (q (w 0xf7437a41f58486 0xfc611183f08487 0xeea2e4c3df0b91 0x5f40e443bb87be) (w 0xe7e1be839e8393 0xfea1e7c37d079d 0x5642f946a786e6 0x72621d81c88deb))) (q (q (w 0x1b62075c14d01d5 0x136236cc6210046 0x13aa1aac4e306aa 0x13660d786a303c6) (w 0x1424032814b0e19 0x52e29184ed0b1a 0x1462275c24507e9 0x142638884e50ea2)) (q (w 0x89a1a4c2f30691 0x1a6a351c23b01d2 0x40c6469b865a 0x59c0b981f308e6) (w 0xde41be83b28003 0x6fc0fe81930002 0x16bc2a1822903b6 0x120c2578479035e)))))) (q (q (q (q (q (w 0x6079846508ce 0xe6a0b3c09f02d5 0x5ce21a82ab0c4e 0x1baa0c9c16b0705) (w 0x57406d41f3854e 0xf7c36141fd8156 0x5740954379854e 0x37c31a80da8707)) (q (w 0xece01a808c8737 0xb12239c04d0d8d 0x29c20144af85b6 0x1aec32e4627814a) (w 0xbf43274635854e 0x1b6217ec0090e46 0x11c16540098012 0xe3e1c786de8cbb))) (q (q (w 0x1b6c38b816f07ad 0xad426246c384ea 0x30403544c58c06 0x193605f864c80d7) (w 0xe420c9c1770325 0x64a1c8c16902ea 0x1cac302419382de 0x80429a81fa8d8f)) (q (w 0x41408484868a6b 0x4261618328820b 0x153a1dcc2bd0771 0x12042a846d9882a) (w 0x12062ab854f09f2 0x8e011801f0651 0x126436dc0f3067d 0x109c1fa46df8cda)))) (q (q (q (w 0x14de29b84c6884f 0x191a2dac6d90b69 0x9941b245378a6e 0x10642a246d984c6) (w 0x16a420c854e8e23 0x1c8e05082008b53 0xfea1c2c3850ca5 0x150a1c5c4250716)) (q (w 0x1d2c2904217842e 0x16ac20c85508ca7 0x1cae20c84de8e53 0x161a0dcc1b90779) (w 0x10642ab45878e22 0x9ce13985e48e23 0xdfc0bf83810051 0x1c6c050840282ff))) (q (q (w 0x2dc06e4381864e 0x10642a345e58156 0x7ec10083a28e97 0x1d4620c84f88747) (w 0x71a27ec1e909f9 0x1d2c2ca41c78bd6 0x3fc07d816e8e97 0x16ac0c485508ecb)) (q (w 0x16ae20a85bc8313 0x16f6282823b0abd 0x1b0a3b3c29d0c05 0x180c16e80690d6a) (w 0xa2c2b147698c92 0x11ac09e814b01e6 0xfa423e84c30432 0xe5c1d085b703c6))))) (q (q (q (q (w 0xf842c6818f0726 0x180c167852304ea 0x1da4276864900c2 0x168c2d5857d074e) (w 0x52e1d385ab0392 0x19240a5801f0011 0xbf2004c57d074e 0xf5a0a5c57d017a)) (q (w 0xa9c35a81830e2e 0x52c13a85a3053a 0xe9c2be85ab000e 0x72619b86c28297) (w 0x72415581830e41 0x9d41f085ab0296 0x220a5c3a70afa 0x15f40a5864900e2))) (q (q (w 0x8c3614009874e 0x15f419b85aa8393 0x53c0c2862285fb 0x16dc2cd866b03c6) (w 0xbac0c184af0c6a 0x2427682e90a46 0x2cc3b480710086 0x1a5c19480230392)) (q (w 0x180c324806105fa 0x168c1f082750296 0x261d3857d0b56 0x38c300808107a1) (w 0xcdc05d81590dea 0x4b20a5c2230876 0x1a4165418380a2 0xbfc18a825885d7)))) (q (q (q (w 0xdbc15883e684b3 0xac6168849f0972 0x4e217ec2d900f5 0x242a9431581d2) (w 0xe8621a82ca8013 0x13b609685c301c9 0x148e06e85c30125 0x24a2a9c0850265)) (q (w 0x171206ac12d01aa 0x744049456383c6 0x12641a141cb8396 0x165c2c9851883a3) (w 0xf7c1ba434389ca 0x7040de822889cb 0xb8c1ed83f2837b 0xfce153834e8383))) (q (q (w 0xdb22bec2410461 0x106c2a7458d86a6 0xc0433145798af2 0xdbc03c819b050a) (w 0xbf41b4847d07ce 0x17dc22e82d90562 0x76423b84b908f6 0xa74387428583c6)) (q (w 0xac617082c90596 0xbea23ec2d906dd 0x165e1848345014e 0x3e436a80b50281) (w 0x53c0a8851109f2 0x19dc28840f98292 0x137c170806f06c2 0x3e62a5854701f2))))))) (q (q (q (q (q (q (w 0x19aa1b0c13b0a21 0x12a430581d9030a 0x15442a381e306de 0xd3416f835101f2) (w 0x1a402184df0d76 0x18416282cf0a96 0x196207cc3e1059a 0x1aec1a7866b05f2)) (q (w 0xffc18882e085bf 0x5bc08380a500ea 0x5fc16f83450e42 0x5fe1f082c5059a) (w 0xe4c17283ed097d 0x5fc03680210cd6 0xf8416282bb059a 0x76c26c85608043))) (q (q (w 0x106c238417f83b2 0x10c07c85e303b7 0x861f082cd0042 0x94c12881a10389) (w 0x68602682cc81f3 0x1e41b884450945 0xb2c14483e4858b 0x3fc24342df8592)) (q (w 0xbcc1d342f981f6 0xb6429c8138868b 0xa9c376437180ca 0xf960ae874c874f) (w 0x36c06f82950c95 0x3ee07d812a852b 0x188a044c0890aa5 0x10ec21b43ed80ca)))) (q (q (q (w 0xd3431d834e888b 0x154e33385188a73 0x158628e85d10d59 0xb2a18bc353062d) (w 0x12ba159c2cd0566 0x87c12744af87b6 0x10ec204459b83d2 0x166e0b1859a8813)) (q (w 0x136207ac15301e9 0x98c1394153844a 0x9ce1ef83a684c7 0x98a1b8c1e306e1) (w 0xcdc32a426384ce 0x87c10d800a84cf 0x13661708712874f 0x9d400387610e2d))) (q (q (w 0x168e17483d70e6a 0xffa2d5c3c30be1 0x101c1c545b78e46 0xcfc24c81388717) (w 0x45401e81328933 0x58c01b41158236 0x13a2070c0e101be 0x7e420144e98e56)) (q (w 0x10c08d45c585ee 0x180638885b08be3 0x157a31ac30f081d 0x4e22afc53f0832) (w 0x2dc0fe44b18962 0x17962e685e483fb 0x23a08ac115025d 0x5f40fd463b82ba))))) (q (q (q (q (w 0x10ac1ff83ab014a 0x9ac29c82f10622 0x14ec1bf836306e6 0xc9a29cc3df054e) (w 0x11cc17985e302ce 0xaec34383bd0d06 0x14ec1b985390582 0x5120b3c3df054e)) (q (w 0x14e60a480b90032 0x1c6404f816f0805 0x1a0415683270696 0x1732325c34905e6) (w 0x1c741ba864b0546 0xd2c073822703e2 0xa8e17985a10692 0x5b420886b50ca9))) (q (q (w 0x16b433482ad0142 0x7c411380e70bc6 0x10141fd83ff06ea 0xbcc15183510862) (w 0x7c626684830b42 0x9b416d865d0815 0x2ac07d422787b6 0x9b601686bc81f7)) (q (w 0xa8e21984850451 0x372156c3c307c5 0x1512105c0e30416 0x11c36143e38e02) (w 0x11e2ec86030596 0x8bc11881f701f1 0x76410a854681f3 0x119c24184790d46)))) (q (q (q (w 0x78c032831508ca 0x167c2cc84ff0a32 0x16ea117c0770a12 0x118c16c849f0e7a) (w 0x19407483150962 0x1b1410686528817 0x102c34785270a42 0x1be422a440b80ee)) (q (w 0xe402781d90276 0xb14258860b08d6 0x19425483cb0792 0x13d41b481e30d8a) (w 0x17b4279850d09f6 0x1424117840b0a0e 0x9fc1cf42c580ee 0x6ac2b6830305a6))) (q (q (w 0x11f437d843106de 0x8ec1af862b0452 0x1194266848301d2 0x19418a8463093e) (w 0xd6c14083ce8357 0x11f41f485af037a 0x16ec16c81e306e2 0x11e424f81ab0ae2)) (q (w 0x119c23184830892 0x194074831508ca 0x18dc106851e81d3 0x148411d835f05b2) (w 0x1dc074868f0a4e 0x5c077844e81d3 0x4ec09c82fd002a 0x182c235845b03b2)))))) (q (q (q (q (q (w 0xdea0d5c06503c6 0x65c14281710ea2 0x10741408359095a 0x12a4261847d07d2) (w 0x13d40f180650356 0x13cc28684fb0a02 0xb1407485070bda 0x1de03b8509045e)) (q (w 0xfa2074c41d032d 0x5c614082830882 0xbb424e84b70bc1 0x6ae21e84be832f) (w 0x1d12054c0a90851 0xbcc31041bd87ba 0x69e0d38296841b 0x8be367829304d5))) (q (q (w 0x9fe15d82b50d05 0x4c2140c01f0c71 0x75602e81d50582 0xef2141c3df0c51) (w 0xa161ef82ab08e6 0xa4e051809f07e5 0x115a14bc75b0d01 0x2fc24642c58876)) (q (w 0xddc1ff42fd8182 0xc8438d43038406 0x117c24643158e42 0x146c23842fd85fa) (w 0x10542d284110836 0xd6620d84710176 0xbf6039807105f9 0xd621adc0bb0c59)))) (q (q (q (w 0x1054292841105fa 0xbf6004841b08e2 0xd6635884210d4d 0x122a1bbc2b304d5) (w 0x10640a6851d066e 0xdee208841b08e2 0x10a20f8c1f10941 0xbb420383270b6e)) (q (w 0xaec33a846e873f 0xf7c2ea83f30526 0xe04372837504d6 0xbcc2d084c10caa) (w 0xdec0f8873c8793 0xd241b185050b7a 0xccc35a829d0b62 0x104411283c9065a))) (q (q (w 0x106c23882f30b42 0x7c620c85950012 0xdd439181670ba9 0x101c36984c107fe) (w 0x8940f88265065e 0x11c417984110cfe 0x10420b3c0090836 0xaac0c941f18876)) (q (w 0xdd41ef863f0bb2 0x69421286e10522 0x11c40f883850152 0x19fc11280090836) (w 0x106c23883370822 0x88c20840a98822 0x104421d8411085a 0xa7c0bd81b8834b))))) (q (q (q (q (w 0x11bc370826b0756 0x16a41ef82850bb2 0x106c23883c10786 0x168433f8729044a) (w 0x2420384190b62 0x6e60548411034a 0x9ac09e80610b91 0xe0410980b306ea)) (q (w 0x125c36d82e7064e 0x135426585d108d6 0x3cc0dc842f0d16 0x89420d84710a3a) (w 0x10142d0867f0e52 0x108c1cb8009080e 0x2a420881a5083e 0x16c40b3858706a6))) (q (q (w 0x774381413d8832 0x1a2c26885d10892 0x19fc39481b9085e 0x107c2118397080a) (w 0xd4c0548411034a 0x10642d881670b0e 0x4f620c8595027a 0xc9c24b82e70db5)) (q (w 0x15841b780b3093e 0x11c428e80f3029e 0x13a4167867f0836 0x4f42ca835305c2) (w 0x2420880a9080e 0x16c40b385870b42 0x42437a40a98832 0x11c409e80a90176)))) (q (q (q (w 0x11c420883370836 0x2fc33840a98836 0x1cc038816f05ee 0x168a084c37f0ec2) (w 0xbf209ec73107c2 0x106c2388135066e 0x9d4398837682cf 0x6e634b82ed034b)) (q (w 0x77612282470021 0x5140a381550a1d 0x55439240c18182 0x4dc03180ee828f) (w 0x1422840638276 0x1ce03980c0800b 0x352060c27306f1 0xf8439940d582ba))) (q (q (w 0x556132822681df 0x7c61f08275008d 0x220dec1bd0011 0x53c2ce42138e3a) (w 0xdb2112c52509de 0x22113c36906aa 0x101c00442738806 0xa7e2048008850b)) (q (w 0xff424e86ab0ddd 0x1d1a199c1f90c4e 0x2210ec21d0876 0x7dc00442f385e6) (w 0xd561fe800883ef 0x221bbc3fb0011 0x1004004437987fe 0xdce1b9800886f7))))))))) (q (q (q (q (q (q (q (q (w 0x221bfc5eb0011 0xfdc004438587f2 0xbb617680088757 0x22178c2f10011) (w 0x7e400442f785ee 0xf262f1800883f3 0x221e5c65b0011 0x1a8400443cf87b2)) (q (w 0xfde2e5800887b3 0x221fcc4910011 0x1a9400443fb893a 0xffe302800887fb) (w 0x2215cc2b90011 0x1b940044401896e 0x101e36780088807 0x22204c71f0011))) (q (q (w 0x176c0044207840e 0x107635c80088817 0x2220fc55d0011 0x1c6c00444218caa) (w 0x10962d680088847 0x22216c43f0011 0x189c00442438486 0xe061c08008885f)) (q (w 0x221a4c3490011 0x193400444318d8e 0x71e0e38008887f 0x22010c0210011) (w 0xe2c004426784ce 0x110636880088717 0x2207cc0f90011 0x8bc004444f8b8a)))) (q (q (q (w 0x4260848008845f 0x22181c3030011 0x6e40044315862a 0xe7e1cf80088373) (w 0x220cbc1970011 0x62c00444518982 0xa5e14b80088317 0x221acc3590011)) (q (w 0xccc004420d841a 0xcce24d83b48013 0xd5c11d83410451 0x46c098423b81da) (w 0x19e4304411b8de6 0x10ec36643418e82 0xed60a483d086af 0xed406c848b0afd))) (q (q (w 0x79c2c281cb0bfe 0x54426f81490302 0x72e27c814d0a22 0x72c38586330e05) (w 0x51430880a70136 0x55c05a86090c5a 0x14440a884df0292 0x72e27c8547029a)) (q (w 0x15fc067829f0729 0x1bd40a2808f011a 0x14440e5806700a6 0x151c0a884df029a) (w 0x137c16e814909f2 0x14e27c854702a2 0x1ac4208814b082d 0x1c1429f80ed0902))))) (q (q (q (q (w 0x79c0f4870b04a2 0xd042a284f903da 0x462067c14902ae 0x173421f85f500ce) (w 0x15fc2f487050dea 0x33c1da86c102b6 0x55c2a3834106be 0x13e42ab81490a96)) (q (w 0xc1426f405380a6 0x151a029c4f900a6 0x14c033c511029a 0x47c033405389f2) (w 0xa52029c4f900a6 0xe82033c2690626 0xc3413582510512 0x16c094812501ca))) (q (q (w 0x152c0a48053011a 0x10d41408606819f 0xe5437883af0ec6 0x36c2e680b503d2) (w 0x14c0a4854b01ca 0x46405683948233 0x24402d8051019e 0x33e0298149011a)) (q (w 0x14c0a48123049d 0x11c420985548233 0x46407285cd0672 0x21415f81490a96) (w 0x4661228394810b 0x152c07285c30112 0xb82044c0530292 0x22c04480e5815e)))) (q (q (q (w 0x5242a580cf010a 0x394029408980a6 0x7c30440cf8a96 0x36c072c043013e) (w 0x152c04280cf09da 0x21604480530292 0x52404981190705 0xed42bf40cf80a6)) (q (w 0x7f404f80cf00fe 0x7c04280530c12 0x1a4044814901b6 0x2ac37f407f8112) (w 0x1fe029808900fe 0xe5437885230265 0x5242a5821b043e 0x21606b80d100a6))) (q (q (w 0x212044c0a506f1 0x1fc029870b00b2 0x14c02c870a810b 0x39409540cf80fe) (w 0x87c1ca86f10116 0x32402981490436 0x24a03fc0cf00fe 0x82c057839505c2)) (q (w 0x214067807f01ba 0x1fe02981490a96 0x9ac304804503a9 0x152c09580af0156) (w 0x14c37880530292 0x2b41228382810b 0x2160298085073a 0x86c1bc8311081d)))))) (q (q (q (q (q (w 0x294378824f0266 0x10c30480ab014e 0xd40298149010a 0x1f40408033005a) (w 0x1fc04083b500fe 0xcc378805280fb 0x1c24095408580fe 0x9440438083086a)) (q (w 0xb406680c7049e 0x1fc02980850292 0x1d940528200810f 0x9ac18883f906f2) (w 0x1c2c0f3808f0576 0x33e02981490a96 0x33c07080670679 0x14c095854b0b2e))) (q (q (w 0x10d41d740678292 0xad404782c9072a 0x19c0c5826b05c2 0xd5c03e8033005a) (w 0x152c02980850292 0x19e043807f006a 0x16c02c870b0529 0x14c0a4854b00ce)) (q (w 0xe541274067810e 0x14c0a480ad01a6 0x20c385824e80fb 0x1f4033813300b2) (w 0x14c0a4807f010a 0x7fc306860880cf 0x144407a8149092a 0x19c26f8547029e)))) (q (q (q (w 0x90407c405380a6 0x86c10f800e80cf 0x14cc0a7801280fb 0x1d540a884888027) (w 0x10bc050842480ff 0x1732042c4090426 0x100c17986690a96 0xbcc1e5866904d6)) (q (w 0x1cf2043c54b06ea 0x39c28885570b9e 0x40c1a5863d09f2 0xbcc19580b300a6) (w 0x2141ff8547065a 0x1a64043408f8a96 0x1ad421084310c12 0x84c0fc82f30cd2))) (q (q (w 0x1072043c54b010a 0xf3c043811104ce 0xfe42a5808505e6 0x44413b841c810f) (w 0x214043834b011e 0x193a043c2f30a96 0x9aa047c0bd05e6 0xde4144830f053a)) (q (w 0x27c052832b08a2 0xd2c025808f0c12 0x23e179854b0692 0x5bc05980bf06c1) (w 0x21c1a382a9084a 0x151c1b684a908d6 0xd4419680530a96 0x27e1068061011e))))) (q (q (q (q (w 0x4e40b781070a21 0x27c1e480e70cea 0x21c16f8061041a 0xdb4254846b0b86) (w 0xcb4029854b0a8e 0x139204fc08f06a2 0x27e043809f07c2 0x42c16786ad0a21)) (q (w 0xf7c07386090e12 0xdd42a383f30526 0x21c17980530d2e 0x2cc210808f06a2) (w 0x36a043c09f08a2 0x1cc42ba402f805e 0x23e2a5841b0832 0x2d204fc24104a5))) (q (q (w 0x12ba050c0710832 0x2d604781550bbe 0x33e03482e1058d 0x34633680f303a1) (w 0xacc33582f104d5 0x23c00f83e10502 0x33e04780ce81c3 0x105a072c15d0305)) (q (w 0x30c013802501c2 0x23c03340e18146 0x3d61f0841680cf 0xb3415781bd082d) (w 0x7c0138025000e 0x30c07082fb04d2 0x11ba012c0f50146 0x3d630480e18832)))) (q (q (q (w 0xb8426c81f105d6 0xf7c190831d0146 0x40e047802505da 0x188c23384c90311) (w 0xdcc39041198276 0xc8405e841107be 0x88c1474129804a 0xef41d582bd04d6)) (q (w 0x186c2e382ab0c86 0x23c17683df00ea 0x2f408183210252 0xb6c0c94103804a) (w 0x40c16682cb0556 0xf7c19080a3017a 0x40e047802505da 0x156a094c15f0259))) (q (q (w 0x11b20a2c36f0dbe 0xbcc01240138026 0x72433581a48297 0xc7402383870bae) (w 0xbf20a8c3e10642 0xe1c0d282910d6e 0xbf20aac2ed07c2 0x63c1c6819d0856)) (q (w 0x131c11b823282af 0x13343338527096a 0xe4c1cb83e90976 0x1a3c1c283ab02ae) (w 0x184021804505d2 0x14840a8800702aa 0x52c17682db05c2 0x1464081851f0a22))))))) (q (q (q (q (q (q (w 0xc8418e8047059e 0x23c01281eb07c2 0xba41c2869482ab 0x55e012800701fe) (w 0xf0c39b82d90231 0x78c032860107da 0x55c27487290b52 0x40c05980ff01ca)) (q (w 0xc8417680b502aa 0x127c23e40e5804a 0x188c25e84630e6e 0x1ca403281e30276) (w 0x58c046406589d2 0xa84020826b006a 0x23c1708069019e 0x2361c28234806b))) (q (q (w 0x6e402682910d7e 0xf840238387059a 0x11404682e88233 0x195a046c119000e) (w 0x1941f0808d0086 0xc7405980e5006a 0xbb405a81550296 0x184a01ac0250642)) (q (w 0xbb404e80b1041e 0x23627b81a080cb 0x904098803f0461 0xd4062806501fe) (w 0x15f201ac0a3004a 0x19607f82c7009a 0xbb403282bb06c9 0x194022857c80cb)))) (q (q (q (w 0x52c01a836701fe 0x161a01ac0250642 0x1382032c55f0dbe 0x2760a284a908d6) (w 0x6640f282390885 0xab432384c700c6 0x16442358449099a 0x1ab425484a30942)) (q (w 0x138c2ac858b06de 0x14bc2c185890b02 0xb3c170809d0ad2 0xb9c03283e1008e) (w 0x11e04782ed016a 0x88c21483ab0629 0x161c2bb83e10876 0x52c01a80a3000e))) (q (q (w 0xd0a031c025063a 0x137a032c5990b82 0x54c0f1822b042a 0x8542a1409d87d2) (w 0xe5c04e85510b66 0x1840bf818501de 0xd4c30080f30c92 0x120c224847900ca)) (q (w 0x34423284670532 0xd4c2b340658cda 0xa64067409d8ab6 0x18c04e80d100ca) (w 0x11c17680b505ce 0x40c0a58155006a 0x2cc012831d0642 0x151c1a9860080c7))))) (q (q (q (q (w 0x7c42af85870152 0xd40238063059e 0xc84081814b02aa 0xd60598025063a) (w 0xa8402083b304d5 0x232020c069019e 0x15f407c81b3086a 0x524284824101fe)) (q (w 0xb840204047811e 0x2a42af4041811e 0x10a41d582e900c7 0x1054112843b0446) (w 0x5240298041008e 0xc8418e8007006a 0xd601282ed0206 0x54405180bd01e9))) (q (q (w 0x9601282ed006a 0xd632384a508c1 0x11e134829d05f5 0xaac032c41b0c11) (w 0x2ec23880b90146 0x1c41cc408d804a 0x2ec02382af0096 0x11e04680a3004a)) (q (w 0x2e402382a900c9 0x9405d84710146 0x2361a28416808f 0x76a04ec3990049) (w 0x1824050846f02a2 0xc2404e801f00e2 0x11c01280a3069a 0xb3400f8720813b)))) (q (q (q (w 0x2a61f0808c8143 0x27409f8047059a 0x19423840b1804a 0x42c0588321004e) (w 0x19601280a3013a 0x5f401483eb0815 0xfec364875f03f6 0x90c1b983fd02d6)) (q (w 0xdba014c3e104d2 0x1c416482cf0ca2 0x155c30483530786 0x1a342a3811f0aa2) (w 0x17a42b9841b0af2 0xc2c13e83e10052 0x9c23882fb04ca 0x11c01280a30642))) (q (q (w 0x5ba013c065074a 0x284166801f00e2 0x11c01380a307c2 0x2ec20b401f804a) (w 0x76a00fc01f004a 0x7c02980250176 0x57c07f8066803f 0xe04340827306fe)) (q (w 0xb6401a402586ea 0xf7c21a8024804f 0x1772012c01f0d2e 0xa6047831f0662) (w 0x4aa01ac01f0dc5 0x11e0af81290606 0xddc1e783110261 0x1abc1188375007e)))))) (q (q (q (q (q (w 0xde2032c24101fe 0x31c056840f0746 0x19e098812b0626 0x15401f803b02e5) (w 0xb9406686bc8077 0x5ec0e783d309ce 0x10c33a804902e6 0x3a01fc08f02be)) (q (w 0x92c12680c70352 0x19c02382450c4a 0xe041ba803b007e 0x10dc22283a900ca) (w 0x1c34b819102be 0x23c00f8025006a 0x14fc3598556804b 0x144402985470a8a))) (q (q (w 0x30c33f8024806b 0x15f41c04025800e 0xaac1ba804d0096 0x30c00f8697004a) (w 0x9041814025800e 0x15c0af812b0252 0xf7c1ba84228077 0x10c07f80290c92)) (q (w 0xcdc2e682a10076 0x30c00f80250196 0x5da012c08f000e 0x23c135403b817a) (w 0x11e04785cc807f 0xf6202ac08f0649 0x23c0084057811e 0x3e047800e8023)))) (q (q (q (w 0x1ad2005c08f0015 0x23c2e14065811e 0x276047836280cf 0x146a050c08f0571) (w 0x23c14340a3811e 0x2d604783d48163 0x1092061c08f05b5 0x23c3b040c5811e)) (q (w 0x32e0478522818f 0x712066c08f09ad 0x23c17040cf811e 0x39604786fc81a3) (w 0xe9a077c08f0b45 0x23c15840f3811e 0x3e6047822e81eb 0x302081c08f03b9))) (q (q (w 0x23c2f240c1811e 0x1f6047807c8233 0x1ce2042c08f0109 0x474027408f8636) (w 0x117422580790272 0x11ec07481d8809f 0x98422c84ab009e 0xdf41e383c50926)) (q (w 0x5c418083e707d2 0x1400a40e983c6 0x1ec0b28017012e 0x116c0ec813b0272) (w 0x3a4261860b08d6 0x160f1836906de 0x11d41c482190319 0x5c04b8195079a))))) (q (q (q (q (w 0x4e403d83e902ca 0x116c22481d90276 0x12a4251860b08d6 0x1e2002c1e3000a) (w 0x158c01c847b08ba 0x5e0f181b103ae 0x66c02784530055 0xdbc1f383e90386)) (q (w 0x17dc25c807900f6 0x78c23d847708ba 0x54229804e8057 0x562fb836906de) (w 0x95c25983b10ae1 0x5403d403984b6 0x158c0d6803908ba 0xc12e802b03b2))) (q (q (w 0x5c0f1800504be 0x7c3ae400380c2 0x5603280058d2e 0x3f4097401787de) (w 0x10642b5402b813a 0x11142b7403987c2 0x1201cc039082a 0x1004077404f866e)) (q (w 0x1961ef8373000a 0xa0a01cc0390a81 0xf7c26e82a70772 0x1ee17b816a80f3) (w 0x25e01f80f904e1 0x1ee193827b00f5 0x9ec39a8407018d 0x15a074c3dd06e6)))) (q (q (q (w 0xdcc00682f7032e 0x25c176832680af 0x1c541fe409781f2 0x3a402b816b009a) (w 0xf741b98097056e 0xdcc32180a2809b 0xbdc1ac405787ba 0x13402b816b00f6)) (q (w 0xdcc04b82b701d2 0x10141aa404d87ba 0x9ec19b85b880af 0x9d41c7407b817a) (w 0xdcc02581d2812f 0x12e0db83dd0486 0x3a60878111090d 0x3c2077c63506f1))) (q (q (w 0x106c2bd40f98876 0x2dc193411d8aa2 0xbdc2dc83370253 0xe4249411d823a) (w 0xe601c8186827f 0x3ac2c582a50d25 0xcb4023831d0b32 0x9428380050166)) (q (w 0x121a075c521001a 0x1ca40758145823a 0x3a406240eb8176 0x3a602280a2818b) (w 0xe1417683870279 0x3ac39482750656 0x4f40748234827b 0x3a607581450e52)))))))) (q (q (q (q (q (q (q (w 0x44c39480430145 0x3a417c8105023a 0x1252062c0eb018a 0x1ec39440e982b2) (w 0x34012407b818a 0x3160a78370804b 0xbc430e80670715 0x151c23e84de81d7)) (q (w 0x2a405841058aa2 0x14a054c2a9069e 0xaa41e484710836 0x44e15483c88163) (w 0x14fa001c2d90005 0xd3a03bc4df00ee 0x154208ec2a9011a 0xb0437483b70006))) (q (q (w 0xfc2a384df0a9e 0x84161826f0836 0x2c40548069023a 0xd34184811308e2) (w 0x1c428a82a9069e 0x232001c1130152 0x1141a780030486 0x21a001c2a90152)) (q (w 0x44402183bb00c6 0x21420b40218006 0x84046c375008b 0x1202010c0030222) (w 0x3ac30e843906a2 0x30c03b40a985e2 0x106c29f80a901ea 0x44408080e70afe)))) (q (q (q (w 0xf8416482cd0216 0x90c021864908e2 0x8400180490552 0xc0f983be8007) (w 0x86375800302de 0x212024c2f30695 0x3cc3934077889e 0x22c0f481e70a7a)) (q (w 0x53c278802d00b6 0x149c0a4859f0c3e 0x62c2fe8263007e 0x17241ba83ce8153) (w 0x167c0a784f10ce2 0x197c193803f066e 0x62c29380a905ee 0xc9c19b85be8153))) (q (q (w 0x1b427840b185ee 0x2c42fe859f029e 0x179a054c5270152 0xe7a058c3530bf2) (w 0x88412740eb865e 0x1d5c27540f583d2 0x814309410b849e 0x14612280510256)) (q (w 0x44605e802502e9 0x48c06a82dd008d 0x36c09080e3024e 0xcc10f81fd0222) (w 0xce0a481e90b36 0x3cc02d847f022d 0x1af4045809100fa 0x45405780d30192))))) (q (q (q (q (w 0x16429e408b849e 0x24612781310436 0x32612282470a79 0x17c402180b70151) (w 0x164379808a8153 0x24410d853d0152 0x52401980c9049e 0x1bcc021808a8123)) (q (w 0x2a602c81310236 0x1d64127821b0a62 0xfd412380a881ab 0x3541a9810b0436) (w 0xd4401981490122 0x4cc06b80228123 0x212011c05902ee 0x86c01180a9891e))) (q (q (w 0x35608080fd049e 0x5da06bc21b0151 0x40406a80d704da 0x2441a8803301fa) (w 0xd440248149049e 0x91c05440d58122 0x24406a80d7848a 0xcc06b40918066)) (q (w 0x86c01980a881ab 0x35e0a480d5049e 0x98c35e809d0045 0x24a011c177005a) (w 0x4ac04e80d308fe 0x8c01281010262 0x35412780d700b2 0xcd43a740238292)))) (q (q (q (w 0x8c05b80ab0056 0xc9a011c14901aa 0xe0c06580a701b2 0x2ac00880590236) (w 0x18ea015c00d016e 0x34402d86890be2 0xc9c1f28309007e 0x19c39d402d822a)) (q (w 0x454016804701b2 0x4940688092805b 0x17c4285848e80cf 0x34c033808b083e) (w 0x804111802d015e 0xb6127821b0056 0x2f4012817707e1 0x93c10d802b005a))) (q (q (w 0xae01180330292 0x7e247801f0845 0x125c26580570631 0xb6296848f0db6) (w 0xc9c19b863506f5 0xfd400f802d05ce 0x1d6410180c9091e 0x91412381b50206)) (q (w 0x244011802b046e 0x2f4072401f8066 0x3ec0cf809f02ee 0x90410d83ad00b2) (w 0x52400f85030516 0x2d4116401f8066 0x19f2011c1e7019e 0x3fc028402b817a)))))) (q (q (q (q (q (w 0x86c056802b02f2 0x7c01981490046 0x8c0fa80108047 0x8e00f81e70066) (w 0x31c2e48375085d 0x20404180470256 0xbbc05b81fd01be 0x23c2114051815a)) (q (w 0x31c02085c906ea 0x36c04080470662 0x1440bc802501be 0xae10d80ad0056) (w 0x2d42478357083d 0xcc0a480230056 0x9ca011c01f03ce 0x14c41a9802d05ce))) (q (q (w 0x32424783f50152 0x9140da81030406 0x79c01182370482 0xfd200fc033003e) (w 0x8e2448743029a 0x88c015c14d0c29 0x166c01181e7049e 0x1a42016c149003e)) (q (w 0x166c0118149058a 0x14a016c02d003e 0x93c111803385fa 0x8c0a4802d03ce) (w 0x18a016c01f0b36 0x8fc17e8051809e 0x92202bc02d00a6 0xb400f80570036)))) (q (q (q (w 0x79c1e886148037 0xb400f82490292 0x14c028845680af 0x6c00f8057029a) (w 0x13f401582c480a3 0x8fc011821f0b1e 0xb400f814900a2 0x53422b401b8036)) (q (w 0x11a402982fd0c2a 0x7c00d821b0422 0x52400d821b04a2 0x6c21d80328037) (w 0x53421d86148057 0x7c00d82c50056 0x7bc21e83ae8037 0x914127818102fa))) (q (q (w 0x6c28481490436 0x28c0148004803f 0xe6c05b81788053 0xbc005402b82fa) (w 0x4a016c0bd01e6 0x6c28480b7004a 0x92c21381b4805f 0xce2848247043e)) (q (w 0x11c06e801d0651 0x14605e802d00ba 0x87c06d81a3049d 0x464191805480af) (w 0x29c02b801100ba 0xf4028802f0026 0x14240a4812f0266 0x95201ec01f0036))))) (q (q (q (q (w 0xafc1644051886a 0x29c044405580be 0x18d40288055025a 0x68c06f8337008e) (w 0x340818075043e 0xf4123802d005e 0x52400f801b0a12 0x15620a822480a3)) (q (w 0x1f402bc0df066e 0xbc02980510026 0x142401e8247005a 0x1460a4801f0036) (w 0xbc028803301b5 0x52401e8247005a 0xce00f801b0a12 0xc619a80bd0061))) (q (q (w 0xbc06e828d0651 0x52404e83350062 0xc6019801b0a12 0x1b6401b821f00ad) (w 0xcc00d80530292 0x94a01bc02f0062 0x88c02a403d886a 0x524017803701b6)) (q (w 0x152017c01b00a6 0x73409586a90516 0xb4123803100a6 0x6c2848149003e) (w 0x11c1944031805e 0xf405e827704fe 0xbc01682470062 0x6c28481490066)))) (q (q (q (w 0x3c009402d803e 0x44434f400b8016 0x3e19b86b70446 0x38c194801d034d) (w 0x4c012803a8027 0x88c35b800f0016 0x2ac00f8149066e 0x15400d8509005a)) (q (w 0x1d22005c01b00a6 0x26c00886c1043e 0x4603785f2801f 0x107a009c2f70111) (w 0x190400dc16f02da 0x10c21d840f0026 0x2ec0c5835b0be6 0x7e05d8640803b))) (q (q (w 0xfc433781210735 0x3c0ba853300fe 0x441ad85f30086 0x2c00f801d0176) (w 0xcdc077400f8292 0x5dc17b80a5087e 0x17cc021801f001e 0x3e005835b0292)) (q (w 0x36c19a85390dad 0x824128820f01be 0x2c05d81490be6 0x93a008c21b02fa) (w 0x36c01582110102 0x10c0bc809b0026 0x83c12740138436 0x1ac00c872d01b6))))))) (q (q (q (q (q (q (w 0x86c008843d0026 0xd6c0a485f3001e 0xde2005c00b0176 0x4fa007c2ed050a) (w 0x87c2c74011888e 0xd7413c86f68027 0x13c2da4007800e 0x193a00cc5a90af2)) (q (w 0xbc4220401d817a 0x96235813a803f 0x179a015c16907ad 0x1423840018002) (w 0xf8404b8004805b 0x5bc1678280805f 0xf8407386dd094e 0xc60598005065a))) (q (q (w 0xce0688619007d 0x5b201bc0c30ce9 0x163201dc2730c3a 0x185c24f833f0d36) (w 0xf61a9846508c6 0xd4c35986cb099d 0x4e42fd8228807f 0xae0b7802a8087)) (q (w 0x10ec11186f10cdd 0x14618b8556808f 0x15142a780610001 0x15fc043804d0146) (w 0x629f83870166 0xcb41b683530b7d 0x127c30a804d800a 0x21c2a2866d08c6)))) (q (q (q (w 0x3e429f80010afe 0x12a403080248003 0xd44186836d018e 0xcb400180310092) (w 0xbcc33880b3000a 0x962bf80850c2a 0x11ac22682170cd9 0x16d42bb804d0952)) (q (w 0x19fc30a802f06e6 0x1594012857f0002 0x620d8000804b 0x94000804f08e1) (w 0x2dc05e802a8003 0xbe00581da804b 0x234000c00100a6 0x58407a80468063))) (q (q (w 0xa8c26f82370822 0xd4c1e18481018a 0x640d780010aae 0xc41f185450a8e) (w 0xc600080630aa2 0xca023c00b082d 0x403140338b92 0x13604384168093)) (q (w 0x4026404f87c6 0xf601e8600809b 0x4e426f80610065 0x3ac1ef803d0d3a) (w 0x151405984110876 0x42a3804f009a 0x11c2019c0490062 0x1342a2803300a2))))) (q (q (q (q (w 0x1bfa019c0490a8e 0x41436f8259012a 0xfc2c682d105aa 0x4d42ab803506a6) (w 0x15142a885470a92 0x118c043849f07be 0x13c0198137082e 0xc600080310092)) (q (w 0xc40058001082d 0xdd402283e28063 0x42019c0490002 0xbfc11c82d305ae) (w 0x10c05881df03c2 0x19842c986650932 0x14a42a481af09be 0xccc339401186a6))) (q (q (w 0x70416483c10532 0xd603083db05c6 0x18c404c829b0071 0x185c23c822b0ce6) (w 0x119c0df82390906 0x103424c804308ca 0x440f680350bce 0x1142a2855706a6)) (q (w 0x1242a685490066 0x41ba8019035e 0xc2008c031087a 0x43a580110676) (w 0x157a008c001008e 0x502000c0110002 0x5ba008c1070526 0xc0608011092a)))) (q (q (q (w 0xcac05f802a8023 0xba408483070daa 0xf84002827500e6 0xa7415d83488063) (w 0x131408d40338ece 0xacc16e805b00d2 0x14da01ac3e104ea 0x13cc11b80350ba6)) (q (w 0x1124266823b0866 0x128c250844d092e 0x163432984a9093e 0x145c29385530a42) (w 0x6400085130a32 0xcc0188005065a 0x11c40328015002e 0x18c17e841b0876))) (q (q (w 0x3c404640158002 0x440008511023e 0x4600a80010a22 0x5e27c80ed0901) (w 0x5c07b87250c11 0x1cc373855706a6 0x144408f853f082e 0x9a00bc5450002)) (q (w 0x3c400b402783c6 0x4288811f0a8e 0x144408f86e6802f 0x10fc30440318002) (w 0xce000851100e6 0x13e4254844d0e0d 0x182419681470b1a 0x1cc2a2853f0066)))))) (q (q (q (q (q (w 0xda019c0010a22 0x1c429a8143001e 0x10442ab8033001a 0x151c0188019082e) (w 0xf6c0008511023e 0x12fc00a8011002e 0x144408f8011002e 0x4a2006c001002a)) (q (w 0xd7c37d400f85ea 0x417e40118786 0x10ec3588062802b 0xcb439e4015802a) (w 0x134c16785f703e2 0x4629080110b56 0x14196868f0d89 0x44279816109b6))) (q (q (w 0x148429386530a2a 0x18c0ac80010a26 0x4600a8019001a 0x18c20d81670059) (w 0x4600080110a32 0x4421e84bf00c5 0x560b783908023 0x32008c02f0021)) (q (w 0x4288805302b2 0x14ec01040018022 0x3a006c2a700f2 0x7dc000400f866e) (w 0x5e11e80008023 0x2010c37f0001 0x434000402d821e 0xc63088000805f)))) (q (q (q (w 0x2019c52b0001 0xa2c00040358d26 0xe63a98000806f 0x201ec67b0001) (w 0x334000403f838e 0x11610e80008087 0x2004c0090001 0x6ec00040478e7e)) (q (w 0x13630780008093 0x2027c6450001 0x1ec000404b8096 0x81c14b801a8003) (w 0x1c3200dc2f300ee 0xf7c006405188d6 0x142401c8022801b 0x52402280370292))) (q (q (w 0x52427e80238876 0x1e036800680a7 0x14c110803d0a11 0x13a011c0230876) (w 0xdcc006403d854e 0x13e1798684801b 0xfdc05082910595 0x10b401082790e6a)) (q (w 0xdcc006804b0012 0xf8422281ab00ca 0xf402781928013 0x361ef8003054e) (w 0x4600880170091 0xec01a82b506d5 0xbcc00782130042 0x123a007c01f04ce))))) (q (q (w 0x58c00980390022 0x11401c80428023 0x58c01b843b09fa 0x5ac01080468027) (w 0xbc0a080b90062 0x44007401782b2 0x19c2007c0370876 0x3c00d8375004a)) (q (w 0x3e00182f3001a 0x3c008c0f9082d 0xfa007c00f0afe 0xcc402080150dba) (w 0x240b1800504ea 0xf84003857f07c2 0x104400780090026 0x3c00f0026))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16107888752),(1,1794187),(2,15503917271),(3,16107421841),(4,1925351),(5,1761313),(6,131957167710423),(8,2040022),(11,14698143882),(12,1917034),(14,14430126215),(16,12013617286),(17,16711401505),(19,37783101309056312617992209),(20,130857387614350),(21,1040449721221595270),(22,14698111123),(24,10738720915),(25,720663361352679478),(27,2039965),(31,128653196345478),(38,10738720907),(40,15975290212992829071374),(112,1035908187906162743),(116,1302663),(183,124804368777350),(265,124259512541362),(275,871575679870109442291643645984),(354,17248256028),(377,14698602707),(520,2031846),(523,1884374),(534,1017933376915914898),(546,2040046),(564,1153058410180829368),(606,14631010397),(628,15436218384),(699,16644784218),(703,2031830),(723,16644292638),(735,2031740),(759,1153058409375523000),(768,1884284),(778,2031712),(791,16644177936),(831,241),(837,37783212016548400826384464),(919,2040043),(933,1884256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573315,get4 s2573315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0xfc109802d02dd 0xbcc006801d0042 0x15fc00880038006 0xb64274400d8006) (w 0xe5c202868b0e96 0x17bc23486010786 0x88c21d80070002 0x1cbc00c844507c2)) (q (w 0x12f422283e1082e 0x1442bb400f801a 0x185411384a90b4e 0xa40028061065a) (w 0x3400780070002 0x15fc1f08437058a 0x160078411001e 0x1401b80030afd))) (q (q (w 0x15dc013862e8007 0x2400c80010b7e 0xdc00386150afe 0x1042000c003000a) (w 0x60008005006e 0x400580230afd 0xac21640018cfe 0xc4074816f0042)) (q (w 0x40ac804d002e 0xc4026803301c2 0x815901d2 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h57 h59 h76 h91 h95 h96 h97 h103 h111 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573315 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1316 82),(R Z2962 u123 123),(R u1 Z9 1)⟩,⟨Z385,(R u34 Z1813 34),Z3589,Z385⟩,⟨Z653,(R u34 Z2128 34),Z3953,Z653⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2583 82) 98),(R Z4124 u112 112),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1438 96),Z3109,(R u65 Z126 65)⟩,⟨(R u65 Z446 65),(R u103 Z1882 103),Z3759,(R u65 Z446 65)⟩,⟨Z703,Z2211,Z3977,Z703⟩,⟨(R u82 Z1007 82),Z2678,Z4142,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1529 96),Z3318,(R u65 Z227 65)⟩,⟨Z556,(R u98 Z1948 98),Z3831,Z556⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2300 u47 47) u61 61),(R Z4036 u91 91),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2753,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),Z3458,Z300⟩,⟨(R u76 Z615 76),(R u103 Z2044 103),Z3902,(R u76 Z615 76)⟩,⟨(R u96 Z817 96),Z2362,Z4061,(R u96 Z817 96)⟩,⟨(R u23 Z1188 23),(R u127 (R u103 Z2849 103) 127),(R u23 Z1188 23),(R u23 Z1188 23)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),Z2995,(R u65 Z25 65)⟩,⟨Z399,(R u98 Z1827 98),Z3620,Z399⟩,⟨Z658,(R u98 Z2148 98),(R Z3958 u57 57),Z658⟩,⟨(R u23 Z935 23),(R u59 Z2603 59),Z4128,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1471 u31 31) u61 61),(R Z3120 u123 123),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R u103 Z1893 103),Z3764,(R u65 Z452 65)⟩,⟨Z717,(R (R Z2221 u111 111) u123 123),(R Z3983 u91 91),Z717⟩,⟨Z1021,Z2694,Z4153,Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R Z1551 u126 126),Z3335,(R u65 Z237 65)⟩,⟨(R u76 Z594 76),(R (R u103 Z2008 103) u111 111),Z3868,(R u76 Z594 76)⟩,⟨Z777,(R (R Z2323 u111 111) u125 125),(R Z4042 u91 91),Z777⟩,⟨(R u82 Z1109 82),Z2767,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z1739 98),Z3465,(R u103 Z330 103)⟩,⟨Z621,(R Z2088 u57 57),Z3912,Z621⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2379 u112 112) u126 126),Z4083,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1225 96),(R (R Z2884 u55 55) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),(R u63 (R u59 Z3023 59) 63),(R u65 Z31 65)⟩,⟨Z404,(R u98 Z1837 98),Z3639,Z404⟩,⟨Z664,(R u98 Z2160 98),(R Z3964 u91 91),Z664⟩,⟨(R (R Z969 u87 87) u91 91),(R Z2642 u123 123),(R Z4132 u126 126),(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1497 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R u76 Z176 76)⟩,⟨(R Z510 u66 66),(R u34 Z1922 34),Z3806,(R Z510 u66 66)⟩,⟨Z721,(R u76 Z2253 76),Z3998,Z721⟩,⟨(R u23 Z1039 23),(R (R Z2721 u55 55) u61 61),(R Z4157 u126 126),(R u23 Z1039 23)⟩⟩,⟨⟨Z275,(R u96 (R Z1655 u95 95) 96),Z3352,Z275⟩,⟨(R u76 Z601 76),Z2025,Z3877,(R u76 Z601 76)⟩,⟨Z792,Z2329,(R Z4046 u91 91),Z792⟩,⟨(R u82 Z1119 82),Z2782,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1780,Z3496,(R u103 Z341 103)⟩,⟨Z632,Z2096,(R Z3917 u126 126),Z632⟩,⟨(R u18 Z891 18),(R (R Z2460 u47 47) u64 64),(R Z4101 u126 126),(R u18 Z891 18)⟩,⟨Z1235,Z2907,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u59 Z1361 59),(R u63 (R u59 Z3036 59) 63),(R u65 Z115 65)⟩,⟨(R u1 Z426 1),Z1852,Z3735,(R u1 Z426 1)⟩,⟨Z669,(R u59 Z2186 59),(R Z3972 u112 112),Z669⟩,⟨(R u18 Z983 18),Z2652,(R Z4137 u112 112),(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1507,(R u127 Z3295 127),(R u1 Z199 1)⟩,⟨(R u76 Z543 76),(R u98 Z1938 98),Z3826,(R u76 Z543 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R u76 Z2265 76),Z4010,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1070 u87 87),(R Z2747 u125 125),Z4163,(R Z1070 u87 87)⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1668 1) 34),Z3380,Z287⟩,⟨(R u76 Z611 76),Z2031,Z3896,(R u76 Z611 76)⟩,⟨(R u96 (R u76 Z809 76) 96),Z2341,Z4055,(R u96 (R u76 Z809 76) 96)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u127 Z2837 127),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z377,(R u103 Z1791 103),Z3540,Z377⟩,⟨Z648,Z2109,(R Z3944 u91 91),Z648⟩,⟨(R u82 Z903 82),(R u34 (R u18 Z2551 18) 34),Z4119,(R u82 Z903 82)⟩,⟨Z1280,Z2958,Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1319 82),(R (R Z2964 u123 123) u125 125),(R u1 Z11 1)⟩,⟨Z391,(R u34 Z1814 34),Z3591,Z391⟩,⟨Z654,(R u34 Z2131 34),Z3954,Z654⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2586 82) 98),Z4125,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u76 Z1439 76) 96),Z3112,(R u65 Z127 65)⟩,⟨(R u65 Z447 65),Z1886,Z3761,(R u65 Z447 65)⟩,⟨Z714,(R (R Z2217 u111 111) u123 123),(R Z3978 u57 57),Z714⟩,⟨(R u82 Z1008 82),Z2679,(R Z4148 u57 57),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1532,Z3319,(R u65 Z231 65)⟩,⟨(R Z564 u91 91),(R u103 Z1991 103),Z3832,(R Z564 u91 91)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2302 u47 47) u61 61),(R Z4039 u91 91),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1095 18),Z2755,(R u18 Z1095 18),(R u18 Z1095 18)⟩⟩,⟨⟨Z305,(R u98 Z1735 98),Z3460,Z305⟩,⟨(R u76 Z616 76),(R u103 Z2047 103),Z3908,(R u76 Z616 76)⟩,⟨(R u96 (R u76 Z820 76) 96),Z2364,(R Z4062 u57 57),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u23 Z1192 23),(R (R Z2880 u55 55) u64 64),(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),Z3001,(R u65 Z26 65)⟩,⟨Z400,(R u98 Z1828 98),Z3632,Z400⟩,⟨Z659,(R u98 Z2151 98),Z3959,Z659⟩,⟨(R u23 Z936 23),Z2623,Z4129,(R u23 Z936 23)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),(R (R Z1473 u31 31) u61 61),(R Z3121 u123 123),(R (R Z165 u2 2) u12 12)⟩,⟨(R u76 Z486 76),(R u103 Z1894 103),Z3794,(R u76 Z486 76)⟩,⟨Z718,(R (R Z2222 u111 111) u123 123),(R Z3984 u91 91),Z718⟩,⟨(R u23 Z1025 23),Z2696,Z4154,(R u23 Z1025 23)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1645 96),Z3337,(R u65 Z238 65)⟩,⟨(R u76 Z595 76),(R (R u103 Z2009 103) u111 111),Z3873,(R u76 Z595 76)⟩,⟨Z779,(R (R Z2325 u111 111) u125 125),(R Z4043 u91 91),Z779⟩,⟨(R u82 Z1113 82),Z2768,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z331,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3467,Z331⟩,⟨Z622,Z2091,Z3913,Z622⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2381 u112 112) u126 126),Z4091,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1226 96),Z2897,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1334 82),(R u63 (R u59 Z3024 59) 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z405,(R u98 Z1839 98),Z3641,Z405⟩,⟨Z666,(R u98 Z2161 98),Z3965,Z666⟩,⟨(R u18 Z971 18),(R Z2645 u123 123),(R Z4134 u112 112),(R u18 Z971 18)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1498 u125 125),(R (R Z3201 u61 61) u64 64),(R u76 Z184 76)⟩,⟨Z512,(R u98 Z1932 98),Z3808,Z512⟩,⟨Z723,Z2257,(R Z4000 u112 112),Z723⟩,⟨Z1057,(R (R Z2722 u55 55) u61 61),Z4158,Z1057⟩⟩,⟨⟨Z277,(R u96 (R Z1656 u95 95) 96),Z3353,Z277⟩,⟨(R u76 Z605 76),Z2026,Z3878,(R u76 Z605 76)⟩,⟨(R u76 Z804 76),Z2332,(R (R Z4047 u57 57) u91 91),(R u76 Z804 76)⟩,⟨(R u82 Z1120 82),Z2789,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z344 103),Z1781,Z3500,(R u103 Z344 103)⟩,⟨Z634,Z2102,Z3940,Z634⟩,⟨(R u18 (R Z900 u2 2) 18),Z2525,Z4114,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1259 u57 57),Z2909,(R Z1259 u57 57),(R Z1259 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 (R u76 Z1432 76) 96),(R u63 (R u59 Z3037 59) 63),(R u65 Z117 65)⟩,⟨(R u65 Z437 65),Z1872,Z3738,(R u65 Z437 65)⟩,⟨Z670,Z2198,Z3974,Z670⟩,⟨(R u18 Z986 18),Z2664,(R (R Z4138 u57 57) u112 112),(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1510,(R u127 (R u96 Z3297 96) 127),(R u65 Z221 65)⟩,⟨(R u76 Z545 76),(R u98 Z1942 98),Z3827,(R u76 Z545 76)⟩,⟨(R (R Z749 u31 31) u47 47),(R u76 Z2269 76),Z4014,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1072 u87 87),(R Z2748 u125 125),(R Z4164 u126 126),(R Z1072 u87 87)⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1669 1) 34),Z3395,Z288⟩,⟨(R u76 Z612 76),(R u103 Z2040 103),Z3897,(R u76 Z612 76)⟩,⟨(R u96 Z811 96),Z2342,(R Z4056 u112 112),(R u96 Z811 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u127 (R u103 Z2840 103) 127),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z378,Z1792,Z3542,Z378⟩,⟨Z650,(R Z2112 u97 97),Z3947,Z650⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2557 18) 34),Z4120,(R u82 Z906 82)⟩,⟨(R Z1282 u91 91),(R (R Z2959 u123 123) u125 125),(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1322 82),Z2965,(R (R u1 Z18 1) u2 2)⟩,⟨Z395,(R u34 Z1815 34),Z3596,Z395⟩,⟨Z656,(R u34 Z2137 34),Z3955,Z656⟩,⟨Z917,(R u98 (R u82 Z2587 82) 98),Z4126,Z917⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R Z3118 u123 123),(R u65 Z128 65)⟩,⟨(R u65 Z449 65),Z1887,Z3762,(R u65 Z449 65)⟩,⟨Z715,(R Z2218 u111 111),Z3979,Z715⟩,⟨(R u82 Z1011 82),Z2681,Z4150,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1538 96),Z3325,(R u65 Z232 65)⟩,⟨(R u76 Z592 76),(R (R u103 Z2005 103) u111 111),Z3854,(R u76 Z592 76)⟩,⟨(R (R Z775 u95 95) u111 111),Z2309,(R Z4040 u91 91),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2756,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 Z308 23),(R u98 Z1736 98),Z3462,(R u23 Z308 23)⟩,⟨(R u76 Z617 76),(R Z2063 u112 112),(R Z3909 u112 112),(R u76 Z617 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2376 u112 112) u126 126),Z4063,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1198,(R (R Z2881 u55 55) u64 64),Z1198,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R Z3016 u126 126),(R u65 Z28 65)⟩,⟨Z401,(R u98 Z1829 98),Z3633,Z401⟩,⟨Z660,(R u98 Z2154 98),(R Z3960 u126 126),Z660⟩,⟨Z941,Z2624,(R Z4130 u57 57),Z941⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1495 u95 95) u125 125),(R Z3122 u123 123),(R u76 Z172 76)⟩,⟨(R u76 Z497 76),Z1898,Z3799,(R u76 Z497 76)⟩,⟨Z719,Z2223,Z3986,Z719⟩,⟨(R u23 Z1027 23),Z2699,(R Z4155 u57 57),(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1647 96),Z3339,(R u65 Z239 65)⟩,⟨(R u76 Z599 76),(R (R u103 Z2010 103) u111 111),Z3874,(R u76 Z599 76)⟩,⟨Z781,(R (R Z2326 u111 111) u125 125),(R Z4044 u91 91),Z781⟩,⟨(R u82 Z1114 82),Z2776,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u103 Z1777 103),Z3488,(R u103 Z333 103)⟩,⟨Z628,Z2093,(R Z3915 u57 57),Z628⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2458 u47 47) u64 64),Z4095,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1228 96),Z2902,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u59 Z1356 59),(R u63 (R u59 Z3025 59) 63),(R u1 Z91 1)⟩,⟨Z406,(R u98 Z1840 98),Z3697,Z406⟩,⟨Z667,(R u59 Z2173 59),Z3970,Z667⟩,⟨(R u18 Z973 18),(R Z2646 u123 123),(R Z4135 u112 112),(R u18 Z973 18)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z1499 u95 95) u125 125),(R u127 Z3250 127),(R u76 Z185 76)⟩,⟨(R u76 Z539 76),(R u98 Z1936 98),Z3813,(R u76 Z539 76)⟩,⟨Z724,(R u76 Z2258 76),Z4004,Z724⟩,⟨Z1058,(R (R Z2724 u55 55) u61 61),Z4160,Z1058⟩⟩,⟨⟨Z281,(R u96 (R Z1657 u95 95) 96),Z3372,Z281⟩,⟨(R u76 Z606 76),Z2028,Z3879,(R u76 Z606 76)⟩,⟨(R u96 Z806 96),Z2333,(R Z4048 u91 91),(R u96 Z806 96)⟩,⟨Z1126,(R Z2805 u126 126),Z1126,Z1126⟩⟩,⟨⟨(R Z347 u87 87),(R u103 Z1789 103),Z3505,(R Z347 u87 87)⟩,⟨Z645,Z2103,Z3941,Z645⟩,⟨(R u82 Z901 82),(R Z2537 u97 97),Z4117,(R u82 Z901 82)⟩,⟨Z1267,Z2910,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1433 96),(R u59 Z3079 59),(R u65 Z118 65)⟩,⟨(R u65 Z440 65),(R u103 Z1880 103),Z3756,(R u65 Z440 65)⟩,⟨Z680,Z2200,Z3975,Z680⟩,⟨(R u82 Z998 82),Z2665,(R Z4139 u112 112),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1527 96),(R u127 (R u96 Z3299 96) 127),(R u65 Z225 65)⟩,⟨(R u76 Z547 76),(R u98 Z1943 98),Z3829,(R u76 Z547 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2270 u112 112),(R Z4016 u126 126),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R Z2750 u125 125),(R Z4165 u57 57),(R u18 Z1083 18)⟩⟩,⟨⟨Z293,(R u34 Z1714 34),Z3397,Z293⟩,⟨(R u76 Z613 76),(R u103 Z2041 103),Z3899,(R u76 Z613 76)⟩,⟨(R u76 Z814 76),Z2343,Z4058,(R u76 Z814 76)⟩,⟨Z1182,(R u127 Z2843 127),Z1182,Z1182⟩⟩,⟨⟨Z380,(R Z1796 u97 97),Z3543,Z380⟩,⟨Z651,(R Z2115 u97 97),Z3951,Z651⟩,⟨(R u82 Z907 82),(R u34 (R u18 Z2560 18) 34),(R Z4121 u57 57),(R u82 Z907 82)⟩,⟨(R u18 Z1293 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2994,(R u65 Z24 65)⟩,⟨Z398,(R u98 Z1826 98),Z3613,Z398⟩,⟨Z657,(R u98 Z2145 98),Z3957,Z657⟩,⟨(R u23 Z924 23),Z2594,Z4127,(R u23 Z924 23)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1470 u31 31) u61 61),(R Z3119 u123 123),(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R u103 Z1892 103),Z3763,(R u65 Z450 65)⟩,⟨Z716,(R (R Z2219 u111 111) u123 123),(R Z3980 u126 126),Z716⟩,⟨(R u82 Z1012 82),Z2682,(R Z4152 u126 126),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1540 96),Z3328,(R u65 Z233 65)⟩,⟨(R u76 Z593 76),(R (R u103 Z2006 103) u111 111),Z3866,(R u76 Z593 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z2311,(R (R Z4041 u91 91) u112 112),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2757,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z328,(R u98 Z1737 98),Z3464,Z328⟩,⟨Z618,Z2064,Z3911,Z618⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2378 u112 112) u126 126),(R Z4064 u126 126),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1222 96),(R (R Z2883 u55 55) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),(R Z3017 u126 126),(R u65 Z29 65)⟩,⟨Z403,(R u98 Z1836 98),Z3635,Z403⟩,⟨Z663,(R u98 Z2157 98),Z3962,Z663⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2641 u123 123),Z4131,(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1496 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),(R u76 Z175 76)⟩,⟨(R u76 Z498 76),(R Z1903 u97 97),Z3803,(R u76 Z498 76)⟩,⟨Z720,Z2252,Z3997,Z720⟩,⟨(R u23 Z1038 23),Z2710,Z4156,(R u23 Z1038 23)⟩⟩,⟨⟨(R Z272 u2 2),(R u96 (R Z1653 u95 95) 96),Z3351,(R Z272 u2 2)⟩,⟨(R u76 Z600 76),Z2011,Z3875,(R u76 Z600 76)⟩,⟨Z786,(R (R Z2328 u111 111) u125 125),(R Z4045 u91 91),Z786⟩,⟨(R u82 Z1115 82),Z2778,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1778 103),Z3489,(R u103 Z335 103)⟩,⟨Z630,Z2094,Z3916,Z630⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2459 u47 47) u64 64),Z4099,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1231 u87 87),Z2906,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u59 Z1357 59),(R u63 (R u59 Z3035 59) 63),(R u1 Z102 1)⟩,⟨(R u1 Z417 1),(R u98 Z1841 98),Z3733,(R u1 Z417 1)⟩,⟨Z668,(R u59 Z2180 59),Z3971,Z668⟩,⟨(R u18 Z974 18),Z2647,(R Z4136 u112 112),(R u18 Z974 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1500,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),(R Z190 u66 66)⟩,⟨(R u76 Z542 76),(R u98 Z1937 98),Z3816,(R u76 Z542 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R u76 Z2259 76),Z4006,(R (R Z747 u31 31) u47 47)⟩,⟨Z1069,Z2736,(R Z4162 u57 57),Z1069⟩⟩,⟨⟨Z282,(R u34 (R u1 Z1666 1) 34),Z3375,Z282⟩,⟨(R u76 Z607 76),Z2029,Z3881,(R u76 Z607 76)⟩,⟨(R u76 Z808 76),Z2339,(R (R Z4049 u91 91) u126 126),(R u76 Z808 76)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u127 Z2834 127),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z353,(R u103 Z1790 103),Z3536,Z353⟩,⟨Z646,Z2106,Z3942,Z646⟩,⟨(R u82 Z902 82),(R Z2539 u97 97),Z4118,(R u82 Z902 82)⟩,⟨Z1268,Z2946,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u76 Z1437 76) 96),Z3108,(R u65 Z125 65)⟩,⟨(R u65 Z443 65),(R u103 Z1881 103),Z3758,(R u65 Z443 65)⟩,⟨Z694,Z2205,Z3976,Z694⟩,⟨(R u82 Z1000 82),Z2671,(R (R Z4140 u112 112) u126 126),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1528 96),Z3317,(R u65 Z226 65)⟩,⟨Z551,(R u98 Z1944 98),Z3830,Z551⟩,⟨Z761,(R (R Z2299 u47 47) u61 61),(R Z4034 u91 91),Z761⟩,⟨(R u18 Z1087 18),(R Z2752 u125 125),(R Z4167 u126 126),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1715 34),Z3399,(R Z296 u66 66)⟩,⟨(R u76 Z614 76),(R u103 Z2043 103),(R Z3901 u91 91),(R u76 Z614 76)⟩,⟨(R u96 (R u76 Z815 76) 96),Z2345,Z4059,(R u96 (R u76 Z815 76) 96)⟩,⟨(R u23 Z1185 23),(R u127 (R u103 Z2846 103) 127),(R u23 Z1185 23),(R u23 Z1185 23)⟩⟩,⟨⟨Z382,(R u34 Z1810 34),Z3553,Z382⟩,⟨Z652,(R u34 Z2119 34),(R Z3952 u112 112),Z652⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2577 82) 98),Z4122,(R u82 Z909 82)⟩,⟨(R u18 Z1308 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
