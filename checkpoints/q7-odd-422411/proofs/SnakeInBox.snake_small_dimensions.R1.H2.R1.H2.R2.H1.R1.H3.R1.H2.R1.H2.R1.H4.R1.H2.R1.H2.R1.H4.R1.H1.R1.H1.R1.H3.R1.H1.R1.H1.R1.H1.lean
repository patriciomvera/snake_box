import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2570649 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10469818396) (lf 155659) (lf 155659)) (lf 1433647) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 639030) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 66526963769417) (lf 3244315)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 1876195) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 16040943791) (lf 3219847))) (node (node (node (lf 13355786375) (lf 786462) (lf 13355786375) (lf 13355786375)) (lf 62125695688749) (lf 133055135768722) (lf 68727329366077)) (node (node (lf 810733705035423890) (lf 12482986042) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515577) (lf 12765570287955625000986) (lf 3326247)) (node (node (lf 121506572230805) (lf 835680) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187757) (lf 66527500754985) (lf 3211609)) (node (lf 12416589993) (lf 15638012041) (lf 8892402629997261095088) (lf 11677319184))) (node (node (node (lf 109962438312073) (lf 1335374) (lf 109962438312073) (lf 109962438312073)) (lf 106114751783081) (lf 16443416725) (lf 2056383)) (node (node (lf 84023517546404981246148614) (lf 15369502784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136902151184565) (lf 14832795804) (lf 3309875)) (node (node (lf 157236471259162) (lf 1876092) (lf 157236471259162) (lf 157236471259162)) (lf 175926223011896) (lf 58830516477995) (lf 3539297)) (node (lf 90068884532266470469812234) (lf 1679437) (lf 9224480056519836844242) (lf 1015824))) (node (node (node (lf 7453250302387237781643) (lf 1015843) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 1015875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414163272303001642) (lf 12986944728738600517712) (lf 3375425)) (node (lf 1482915) (lf 11953940565911115726914) (lf 68726792478797) (lf 3375473)) (node (lf 4094009387) (lf 8707854109071898132620) (lf 136905641320629) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 166029477404710) (lf 16107839688) (lf 136905641107641)) (node (node (lf 5570256915) (lf 827446) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 136903762043093) (lf 3440927)) (node (node (lf 85232590957988797898440714) (lf 14362312790) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723839311931) (lf 57731273482311) (lf 3490127)) (node (lf 92370185240710) (lf 5973352521) (lf 62129722695729) (lf 3359103))) (node (node (node (lf 11208417415) (lf 15704342558) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 17044108140563) (lf 12483084346) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558569) (lf 53332555817045) (lf 3326251)) (node (node (lf 121506840682645) (lf 16643981408) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 108807751456828358694338600) (lf 3473755)) (node (lf 15637749897) (lf 58829174317131) (lf 1990771) (lf 548880))) (node (node (node (lf 5033517067) (lf 786467) (lf 5033517067) (lf 5033517067)) (lf 132504104607913) (lf 48934106488855) (lf 1958111)) (node (node (lf 117657878806662) (lf 133053792796736) (lf 117657878806662) (lf 117657878806662)) (lf 136902151184537) (lf 6510338135) (lf 3424567)) (node (node (lf 12886220956) (lf 16643981414) (lf 12886220956) (lf 12886220956)) (lf 106115557105825) (lf 1630361895557480490) (lf 3424615)) (node (lf 102815948431499) (lf 6241787981) (lf 9224471048769685307570) (lf 10939990040))) (node (node (node (lf 112710479093899) (lf 11677581358) (lf 112710479093899) (lf 112710479093899)) (lf 133603213598867) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 827470) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 1859683) (lf 3506497)) (node (lf 1482925) (lf 1745101) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 7315365933) (lf 1504253957957607494) (lf 16712130803) (lf 10469269532)))) (node (node (node (node (lf 89070240874630) (lf 11677319198) (lf 89070240874630) (lf 89070240874630)) (lf 96218744414351) (lf 63227757748243) (lf 9445854497302812229816)) (node (node (lf 12013723795) (lf 16107044918) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 136903762043033) (lf 3178789)) (node (node (lf 102265051635858) (lf 835674) (lf 102265051635858) (lf 102265051635858)) (lf 68723570860061) (lf 1612345848116297766) (lf 3277139)) (node (lf 3825541159) (lf 14027399367) (lf 1657386792527921200) (lf 3473791))) (node (node (node (lf 1122313) (lf 1015838) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 14564368595) (lf 2105595)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 68725718605853) (lf 3457327)) (node (node (lf 6936696433977169445004) (lf 15704342629) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864795044384964764) (lf 132506789159081) (lf 3342685)) (node (lf 58827026571307) (lf 58829979607051) (lf 1666395641519685682) (lf 786448))) (node (node (node (lf 11476770955) (lf 1335398) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 122610110882003) (lf 17249018097)) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (lf 1116998273120764056) (lf 6376087631) (lf 3211577)) (node (node (lf 417827) (lf 136355146301546) (lf 417827) (lf 417827)) (lf 9445602264933595545760) (lf 9224444023324234498218) (lf 3309929)) (node (lf 129205167055019) (lf 14832738507) (lf 66528306159669) (lf 10201186328))) (node (node (node (lf 9597698182) (lf 15369355310) (lf 9597698182) (lf 9597698182)) (lf 3825639475) (lf 53332287348821) (lf 3547567)) (node (node (lf 17044376608779) (lf 16107044942) (lf 17044376608779) (lf 17044376608779)) (lf 105015911276715) (lf 106994141370980030466244642) (lf 3195205)) (node (lf 1368103) (lf 1630279) (lf 132507057873069) (lf 3309941)) (node (lf 15906218155) (lf 53331750412361) (lf 2039929) (lf 105563585773596)))) (node (node (node (node (lf 4764917767) (lf 548894) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 133605092925651) (lf 16846315755)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828646) (lf 51133398278171) (lf 3309861)) (node (node (lf 88521223397525) (lf 16643981402) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810909) (lf 66528037642343) (lf 3408215)) (node (lf 11879653543) (lf 14564335817) (lf 141303419347121) (lf 10469212176))) (node (node (node (lf 110512261111943) (lf 12483584058) (lf 110512261111943) (lf 110512261111943)) (lf 91882494582086001678942224) (lf 14832836821) (lf 2105535)) (node (node (lf 30238650327047) (lf 117660629778496) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023593) (lf 53332555702301) (lf 3211569)) (node (node (lf 8117414155484147122316) (lf 16242221170) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105565935583406) (lf 1117020815994978472) (lf 3440993)) (node (lf 58827026554891) (lf 129206375243915) (lf 134706483716275) (lf 15704342544))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 119311441649815) (lf 3162371)) (node (node (lf 119309428007063) (lf 835651) (lf 119309428007063) (lf 119309428007063)) (lf 33539064487979) (lf 6375989279) (lf 3522875)) (node (node (lf 1466531) (lf 16107143280) (lf 1466531) (lf 1466531)) (lf 581699) (lf 9224444022773874507946) (lf 3244397)) (node (lf 8633859947400709554314) (lf 15906513101) (lf 68727597867061) (lf 10201374744))) (node (node (node (lf 44533509398537) (lf 11677958190) (lf 44533509398537) (lf 44533509398537)) (lf 7852204085) (lf 53332287348761) (lf 3457297)) (node (node (lf 32437673615379) (lf 14362034262) (lf 32437673615379) (lf 32437673615379)) (lf 9224227824150620029082) (lf 827491) (lf 3342661)) (node (lf 30239724199943) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 3424633)) (node (lf 12684992653) (lf 62128917192781) (lf 66527500640313) (lf 10469720092))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 101553901283135817486237712) (lf 136905775456441)) (node (node (lf 3422740499) (lf 14362001462) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 53332287234073) (lf 3293467)) (node (node (lf 50031738707979) (lf 131955757547606) (lf 50031738707979) (lf 50031738707979)) (lf 35738222026805) (lf 1908965) (lf 3359055)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 131957436268718) (lf 3375485))) (node (node (node (lf 10134610055) (lf 827422) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 1744981) (lf 68727329235005)) (node (node (lf 954862087250813074) (lf 12483035194) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558581) (lf 12765570287955624935450) (lf 3162411)) (node (node (lf 121508719730843) (lf 15704342624) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187741) (lf 66528037642313) (lf 3277145)) (node (lf 11879653513) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 442384))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 9003002018649834406036) (lf 2023663)) (node (node (lf 118207768879251) (lf 12885737536) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 14832730268) (lf 3326259)) (node (node (lf 157236471259158) (lf 15704342630) (lf 157236471259158) (lf 157236471259158)) (lf 175926223011888) (lf 1630362445917470794) (lf 3162467)) (node (lf 102816082665643) (lf 5436448843) (lf 9224480056519836844210) (lf 85772107743256))) (node (node (node (lf 15944059559947) (lf 1335420) (lf 15944059559947) (lf 15944059559947)) (lf 102816485367955) (lf 9076798002144061571270) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 14362001486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001626) (lf 1585320401457348696) (lf 3408193)) (node (lf 1417385) (lf 1679561) (lf 68726792478765) (lf 3457393)) (node (lf 7315234859) (lf 44535523139655) (lf 136905641074869) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 10469998620) (lf 1204363) (lf 1204363)) (lf 166029410254886) (lf 1728595) (lf 136904835801273)) (node (node (lf 5570453523) (lf 1876022) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 119311441764505) (lf 3473695)) (node (node (lf 102814874558611) (lf 786522) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 57731273482279) (lf 3539279)) (node (lf 95668720124038) (lf 7047094345) (lf 62129722499121) (lf 3383707))) (node (node (node (lf 13355901063) (lf 16107044894) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 6241853525) (lf 1711436585662906428)) (node (node (lf 17044108140551) (lf 128655343566906) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558553) (lf 53332555817037) (lf 3359023)) (node (node (lf 121508719763613) (lf 1015904) (lf 121508719763613) (lf 121508719763613)) (lf 106115557073053) (lf 108807751488355205353373736) (lf 3490139)) (node (lf 8560118009301034123400) (lf 58829979639883) (lf 64329148424243) (lf 638992))) (node (node (node (lf 9814001136677395988491) (lf 1335392) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 864788446912544936) (lf 12617996333166656897094) (lf 1958079)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 6510338127) (lf 3473719)) (node (node (lf 12886220952) (lf 1015910) (lf 12886220952) (lf 12886220952)) (lf 106115288670369) (lf 130307900334251) (lf 3457383)) (node (lf 129205167038635) (lf 7315529805) (lf 9224480055968940048562) (lf 10200989720))) (node (node (node (lf 112711552966797) (lf 117659421818926) (lf 112711552966797) (lf 112711552966797)) (lf 837768498751226002) (lf 9076798002144061472918) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 1876046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 63229100089443) (lf 3522881)) (node (lf 1876141) (lf 1876173) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 11879686315) (lf 1504253957890457670) (lf 16712130775) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 442398) (lf 1105927) (lf 1105927)) (lf 7010555477762724118670) (lf 63228026183699) (lf 9187586568371679461560)) (node (node (lf 14161207443) (lf 16241279030) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 136903762026649) (lf 3195173)) (node (node (lf 102265051635850) (lf 15704342618) (lf 102265051635850) (lf 102265051635850)) (lf 68723839311925) (lf 1612345848116068390) (lf 3293523)) (node (lf 3825606697) (lf 14564270279) (lf 1657386792527724592) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 442403) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416572945) (lf 14832804051) (lf 2105591)) (node (node (lf 30238650327059) (lf 12483264570) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 68725987057749) (lf 3506479)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575611) (lf 1117024664621449416) (lf 3318163)) (node (lf 58827831877675) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 827408))) (node (node (node (lf 13624254603) (lf 15704342563) (lf 13624254603) (lf 13624254603)) (lf 32439284441139) (lf 119311441748119) (lf 17249018049)) (node (node (lf 119307280507029) (lf 737347) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424494424216) (lf 6376087583) (lf 3359035)) (node (node (lf 811043) (lf 15704490090) (lf 811043) (lf 811043)) (lf 9445602264933595480224) (lf 8781713157805590528170) (lf 3342697)) (node (lf 129204361715851) (lf 15906480331) (lf 68727329415253) (lf 117657945423896))) (node (node (node (lf 11678113930) (lf 11677777966) (lf 11678113930) (lf 11678113930)) (lf 4094074931) (lf 66526426882133) (lf 3383707)) (node (node (lf 32437673631771) (lf 16241279054) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 128658163130530) (lf 3227973)) (node (lf 30239724216359) (lf 56630151028807) (lf 130307900154029) (lf 3342709)) (node (lf 12685025453) (lf 62128917192783) (lf 66528306077785) (lf 10469531676)))) (node (node (node (node (lf 4765048839) (lf 639006) (lf 4765048839) (lf 4765048839)) (lf 8781505959233624260750) (lf 133605092909203) (lf 16846315707)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828630) (lf 51133398212635) (lf 3326245)) (node (node (lf 103914654638235) (lf 1015898) (lf 103914654638235) (lf 103914654638235)) (lf 95507501207548606221221916) (lf 62129454243913) (lf 3424599)) (node (lf 12416524455) (lf 15638077641) (lf 132507057660081) (lf 245776))) (node (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645356941328) (lf 16443449557) (lf 2056439)) (node (node (lf 47830836371463) (lf 12885639232) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023577) (lf 68725987057693) (lf 3244337)) (node (node (lf 8117414157133615890572) (lf 16643981413) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1581121) (lf 1925227) (lf 3473761)) (node (lf 58827831861259) (lf 15705145547) (lf 134706483585203) (lf 16107044880))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 63225610002451) (lf 135804250415255) (lf 3187075)) (node (node (lf 101715631349909) (lf 15704342595) (lf 101715631349909) (lf 101715631349909)) (lf 33539064487963) (lf 1827030) (lf 3277117)) (node (node (lf 1859747) (lf 136355683172466) (lf 1859747) (lf 1859747)) (lf 614467) (lf 1941613) (lf 3309933)) (node (lf 8633913990596238000266) (lf 15906611405) (lf 112434528969722038816768052) (lf 15369175064))) (node (node (node (lf 1225005488064790536) (lf 12482723894) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 7852236853) (lf 66526426882121) (lf 3490065)) (node (node (lf 50029859659795) (lf 14362083414) (lf 50029859659795) (lf 50029859659795)) (lf 9224227824150619963546) (lf 860261) (lf 3211591)) (node (lf 56628540203047) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 3449251)) (node (lf 15906349229) (lf 53331750395921) (lf 1693419988130267224) (lf 10469769244))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 14027423944) (lf 136905641238745)) (node (node (lf 5570224147) (lf 737334) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 66526963769369) (lf 3359007)) (node (node (lf 85231410240267290920763402) (lf 133055269191766) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738222026797) (lf 1941733) (lf 3408207)) (node (lf 96218610196615) (lf 5973286983) (lf 1974385) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1875998) (lf 11208351879) (lf 11208351879)) (lf 26941189333009) (lf 5973385299) (lf 68726792364093)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772813337) (lf 12765570287405265141786) (lf 3244331)) (node (node (lf 88521223348365) (lf 16107044960) (lf 88521223348365) (lf 88521223348365)) (lf 103916399665309) (lf 66528037642281) (lf 3359067)) (node (lf 15637815465) (lf 1663051) (lf 9445818464106941382832) (lf 12482723856))) (node (node (node (lf 2885902347) (lf 737315) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 1761367) (lf 2023647)) (node (node (lf 118207768879239) (lf 128655746220096) (lf 118207768879239) (lf 118207768879239)) (lf 106115288604825) (lf 1826911) (lf 3359031)) (node (node (lf 106113677893785) (lf 16107044966) (lf 106113677893785) (lf 106113677893785)) (lf 175926222979120) (lf 1630362445917470762) (lf 3309923)) (node (lf 96218878664843) (lf 6241755211) (lf 9224480056519836713138) (lf 10200793112))) (node (node (node (lf 24740957921293) (lf 11677384750) (lf 24740957921293) (lf 24740957921293)) (lf 133603213615283) (lf 8191327264458147414166) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 737358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414163272302936090) (lf 1585320401457348688) (lf 3440961)) (node (lf 1482921) (lf 1745097) (lf 68727060930637) (lf 3482023)) (node (lf 4094042157) (lf 12322848423588720623686) (lf 1103514964915290292) (lf 10201563160)))) (node (node (node (node (lf 1335435) (lf 286750) (lf 1335435) (lf 1335435)) (lf 105015240155307) (lf 63228026200147) (lf 9445854497302812360920)) (node (node (lf 12013707411) (lf 835638) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 136903762043081) (lf 3490079)) (node (node (lf 102814874558603) (lf 827482) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860085) (lf 57731273252903) (lf 3260753)) (node (lf 1384489) (lf 7047159881) (lf 62129454063665) (lf 3408255))) (node (node (node (lf 13356032135) (lf 16241279006) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 7852466261) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 131953878499386) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 68725987057755) (lf 3408175)) (node (node (lf 103914386137229) (lf 835685) (lf 103914386137229) (lf 103914386137229)) (lf 864795044787683500) (lf 136905372803273) (lf 3539291)) (node (lf 1400875) (lf 50033081278475) (lf 1666395641519816786) (lf 14362001424))) (node (node (node (lf 9597722763) (lf 1876003) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328744) (lf 12617996333166656897046) (lf 1827007)) (node (node (lf 48932092846103) (lf 12885917760) (lf 48932092846103) (lf 48932092846103)) (lf 864792845361676440) (lf 6510338079) (lf 3506487)) (node (node (lf 319523) (lf 131957099724906) (lf 319523) (lf 319523)) (lf 7121298999747529801888) (lf 131407411962027) (lf 3178857)) (node (lf 129204227498123) (lf 7315628109) (lf 2007157) (lf 102264782405656))) (node (node (node (lf 94568470126730) (lf 11677679662) (lf 94568470126730) (lf 94568470126730)) (lf 1089970077883973778) (lf 9076798001593970114710) (lf 3482023)) (node (node (lf 1269787) (lf 835662) (lf 1269787) (lf 1269787)) (lf 138001394393267) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 1876149) (lf 1876181) (lf 110016824881924623227781164) (lf 3424627)) (node (lf 12684992683) (lf 1712209) (lf 16577880279) (lf 10469425180)))) (node (node (node (node (lf 4764803079) (lf 12482723870) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 9445854497302006923448)) (node (node (lf 12013756563) (lf 16643981366) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 136903761928345) (lf 3227941)) (node (node (lf 102264984453258) (lf 16107044954) (lf 102264984453258) (lf 102264984453258)) (lf 68723839311917) (lf 1612345298024710182) (lf 3342675)) (node (lf 7046832169) (lf 15638012103) (lf 1657386792259289136) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 1335350) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446953) (lf 16443416787) (lf 2105583)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 53332555767837) (lf 3522863)) (node (node (lf 8117414157133615939732) (lf 16107044965) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575599) (lf 1117024664621449384) (lf 3375457)) (node (lf 32438747488267) (lf 99740291179273090748661770) (lf 138005152948435) (lf 1875984))) (node (node (node (lf 10403045515) (lf 15704809578) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 122610110881991) (lf 17248952513)) (node (node (lf 101715631349911) (lf 786499) (lf 101715631349911) (lf 101715631349911)) (lf 1116998273120665752) (lf 6376054863) (lf 3391803)) (node (node (lf 1368227) (lf 133057014022256) (lf 1368227) (lf 1368227)) (lf 9445602264933327044768) (lf 9224444023324234301610) (lf 3391851)) (node (lf 129205167022219) (lf 13758980237) (lf 68727329415221) (lf 10201284632))) (node (node (node (lf 11678113926) (lf 131953073193006) (lf 11678113926) (lf 11678113926)) (lf 7852171315) (lf 53332287348809) (lf 3260681)) (node (node (lf 50029859676187) (lf 16643981390) (lf 50029859676187) (lf 50029859676187)) (lf 7010609527555859234970) (lf 133056209641634) (lf 3260741)) (node (lf 56628003282983) (lf 56630687948871) (lf 132507057627309) (lf 3252619)) (node (lf 11879686285) (lf 53331750412305) (lf 66528306077753) (lf 10469621788)))) (node (node (node (node (lf 9597689991) (lf 14362001438) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 133055269994707) (lf 16846250171)) (node (node (lf 99516339658901) (lf 12482887738) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 50033349713947) (lf 3162407)) (node (node (lf 121506840682651) (lf 827488) (lf 121506840682651) (lf 121506840682651)) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3490135)) (node (lf 11342766217) (lf 14027399305) (lf 9445818464107210014928) (lf 286736))) (node (node (node (lf 92369178402950) (lf 12886237248) (lf 92369178402950) (lf 92369178402950)) (lf 106114751783085) (lf 16443482325) (lf 2056431)) (node (node (lf 47832447049751) (lf 12885688384) (lf 47832447049751) (lf 47832447049751)) (lf 94300641436780481642561560) (lf 105181121517887267174711324) (lf 3162419)) (node (node (lf 1288081172555055126) (lf 16644874360) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 35738222010417) (lf 59930565173323) (lf 3490145)) (node (lf 90067113590792198824411146) (lf 13691871370) (lf 135805995344051) (lf 16241278992))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 63225878437907) (lf 122609976631495) (lf 3195139)) (node (node (lf 101715094446217) (lf 16107044931) (lf 101715094446217) (lf 101715094446217)) (lf 33539064422427) (lf 53332555800657) (lf 3326269)) (node (node (lf 10773348927599370633250) (lf 16241361010) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 680003) (lf 68727060930667) (lf 3342701)) (node (lf 1417261) (lf 14832738445) (lf 112434676557187076642734132) (lf 10201382936))) (node (node (node (lf 1225023080250834952) (lf 12885426230) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 12416622771) (lf 66526963769429) (lf 3522833)) (node (node (lf 32437673615371) (lf 14362124374) (lf 32437673615371) (lf 32437673615371)) (lf 9224218816401005428890) (lf 893029) (lf 3342663)) (node (lf 56628003266567) (lf 118210990497927) (lf 16175194347) (lf 3539321)) (node (lf 15906218125) (lf 62128917192777) (lf 1693419988130267192) (lf 10469810204))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 166029477404714) (lf 16107839692) (lf 136905641238713)) (node (node (lf 3422773267) (lf 786486) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 103972048106303450790821912) (lf 3408159)) (node (node (lf 85232590831888008332066826) (lf 136353804124246) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738222026781) (lf 2007269) (lf 3457359)) (node (lf 95668787273890) (lf 7047028807) (lf 62129722695761) (lf 3416479))) (node (node (node (lf 13355835527) (lf 835614) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 6241820755) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 1810525) (lf 3309867)) (node (node (lf 103914654638229) (lf 16241279072) (lf 103914654638229) (lf 103914654638229)) (lf 103916399599773) (lf 108807456308923179341512744) (lf 3391835)) (node (lf 15637881001) (lf 50033081294923) (lf 9445818463007429755056) (lf 12885426192))) (node (node (node (lf 5033385995) (lf 1335386) (lf 5033385995) (lf 5033385995)) (lf 132504104607917) (lf 48934106587159) (lf 2023615)) (node (node (lf 83573018345606) (lf 131954281152576) (lf 83573018345606) (lf 83573018345606)) (lf 136902151184553) (lf 6510338139) (lf 3408183)) (node (node (lf 10805805208) (lf 16241279078) (lf 10805805208) (lf 10805805208)) (lf 106115557171377) (lf 1630362445917274154) (lf 3342691)) (node (lf 129204361732267) (lf 7315497035) (lf 9076897096180008894642) (lf 10200834072))) (node (node (node (lf 95118293049483) (lf 105564793733166) (lf 95118293049483) (lf 95118293049483)) (lf 133602810945683) (lf 9076798002144061571222) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 786510) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414162721943142426) (lf 1585320401457315920) (lf 3473729)) (node (lf 1876137) (lf 1876169) (lf 68727060930605) (lf 3506545)) (node (lf 7315267629) (lf 1504253957957607498) (lf 1117027413064843444) (lf 10469228572)))) (node (node (node (node (lf 1335443) (lf 1335326) (lf 1335443) (lf 1335443)) (lf 97318524510351) (lf 63228026216531) (lf 9445854497302812360888)) (node (node (lf 10403111059) (lf 15704342582) (lf 10403111059) (lf 10403111059)) (lf 16443154581) (lf 119311441666201) (lf 3522847)) (node (node (lf 85772310036618) (lf 1876058) (lf 85772310036618) (lf 85772310036618)) (lf 68723570860077) (lf 1612345848116297798) (lf 3162451)) (node (lf 3288670247) (lf 5973286921) (lf 1657386792527921232) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 16643981342) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 7852499029) (lf 3129438)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 31339772715033) (lf 53332555816989) (lf 3440943)) (node (node (lf 121508719730837) (lf 1876070) (lf 121508719730837) (lf 121508719730837)) (lf 851282596235411612) (lf 136905372803241) (lf 3244381)) (node (lf 32438747504683) (lf 58829174300683) (lf 1666395641519816754) (lf 737296))) (node (node (node (lf 10403029131) (lf 835619) (lf 10403029131) (lf 10403029131)) (lf 1080969475564863656) (lf 12617996333166656798742) (lf 9445859000902036996286)) (node (node (lf 84122774184073) (lf 639043) (lf 84122774184073) (lf 84122774184073)) (lf 1116998273120764072) (lf 6376087639) (lf 3522871)) (node (node (lf 352291) (lf 133056611369066) (lf 352291) (lf 352291)) (lf 9445602264933595545776) (lf 9224444023324234498250) (lf 3211625)) (node (lf 102816082649227) (lf 14027432139) (lf 68727597867123) (lf 105563317338136))) (node (node (node (lf 112161729912970) (lf 11677728814) (lf 112161729912970) (lf 112161729912970)) (lf 1482805) (lf 1777753) (lf 3514795)) (node (node (lf 17044376608787) (lf 15704342606) (lf 17044376608787) (lf 17044376608787)) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 1026919682631073954) (lf 125358554317000) (lf 132507057873101) (lf 3277173)) (node (lf 11611234445) (lf 53331750412365) (lf 136356019716310) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 12885426206) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715651726) (lf 102158438002440724053245970) (lf 9445854496202495295672)) (node (node (lf 14161240211) (lf 1015862) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 1117012018828214424) (lf 3260709)) (node (node (lf 1286173) (lf 16241279066) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 1908841) (lf 3359063)) (node (lf 7046897705) (lf 13490512009) (lf 132507057856689) (lf 10200743952))) (node (node (node (lf 110511187370119) (lf 12482723875) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446929) (lf 14295916693) (lf 2105567)) (node (node (lf 47832446984211) (lf 12885540928) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 68725987057741) (lf 3178801)) (node (node (lf 8117414157133615939724) (lf 16108003440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325103) (lf 1080992018976014504) (lf 3408225)) (node (lf 58827831894059) (lf 99740291233316286277107722) (lf 134706483716307) (lf 835600))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 122610110881943) (lf 141303889133760)) (node (node (lf 101715094462601) (lf 1876035) (lf 101715094462601) (lf 101715094462601)) (lf 1531963) (lf 6376054815) (lf 3506491)) (node (node (lf 1400995) (lf 136355548954736) (lf 1400995) (lf 1400995)) (lf 9445602263833815416992) (lf 9224435015574619766954) (lf 3457387)) (node (lf 6862972516324592599178) (lf 14832771277) (lf 68727597867093) (lf 10201333784))) (node (node (node (lf 44533509398541) (lf 136351119769646) (lf 44533509398541) (lf 44533509398541)) (lf 4094107701) (lf 66526963769431) (lf 3457291)) (node (node (lf 50031738724379) (lf 1015886) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029098) (lf 1876069) (lf 3293509)) (node (lf 56628540153895) (lf 56630151012359) (lf 1080994218402152620) (lf 3375481)) (node (lf 15906250925) (lf 62127843434513) (lf 66528305946681) (lf 117658213859356)))) (node (node (node (node (lf 11208302727) (lf 737310) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 117661972979858) (lf 68727329366109)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3309863)) (node (node (lf 103914386186389) (lf 1876064) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187765) (lf 66527500755017) (lf 3539287)) (node (lf 15637749927) (lf 15638143177) (lf 9445818464107210014896) (lf 1335312))) (node (node (node (lf 109962438189190) (lf 639011) (lf 109962438189190) (lf 109962438189190)) (lf 132503030849709) (lf 14832803989) (lf 2056415)) (node (node (lf 47832446984199) (lf 12885729344) (lf 47832446984199) (lf 47832446984199)) (lf 106115288703129) (lf 14832795852) (lf 3277107)) (node (node (lf 1288081172555055126) (lf 1015909) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 1441187618913452080) (lf 59930564976683) (lf 3514795)) (node (lf 90068884478223274941366282) (lf 15705137290) (lf 133605898215603) (lf 16643981328))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 92484965266054652776169490) (lf 122609976631447) (lf 3227907)) (node (node (lf 101715631349897) (lf 16643981379) (lf 101715631349897) (lf 101715631349897)) (lf 32439015923739) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 1417379) (lf 16644014200) (lf 1417379) (lf 1417379)) (lf 811075) (lf 62129722712109) (lf 3285391)) (node (lf 3288703019) (lf 15906480269) (lf 136905641320661) (lf 128653061865496))) (node (node (node (lf 1225023082331250696) (lf 548918) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 12685058227) (lf 53332287332377) (lf 3211543)) (node (node (lf 50029859659787) (lf 14362132566) (lf 50029859659787) (lf 50029859659787)) (lf 9224227823600260169882) (lf 958565) (lf 3162443)) (node (lf 56628540137479) (lf 13423403142) (lf 16175194287) (lf 3187075)) (node (lf 8707709976289488486540) (lf 53331750363153) (lf 1693419988130136120) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25863d8822d10dd 0x258e116823710cd 0x258c3d0822b0f4d 0xfcc26583e492c7) (w 0xd641af850e92cb 0x5340a9851092cf 0x25ae1cc836e92d3 0x1a124b6c2370f7d)) (q (w 0x25c6370896f8f16 0x1dec3574973827e 0x8144bac7490d5f 0x225443b817b0a2a) (w 0x146449449779292 0x12143ee49799242 0x25f63c586e092f7 0x255c49284850fc1))) (q (q (w 0x2606080813e92ff 0xd14375c6710dd5 0x25244bd89209307 0xd1433786e892f7) (w 0x3b417c49858d1a 0x26263bd8778930f 0x262e1a285fd0dca 0xdba4c6c1011145)) (q (w 0x1e2c355498f891e 0x1de43bd87389323 0x17ea4c9c4e70ef3 0x40445449958a32) (w 0x25bc39a49979222 0x18ba4cdc1431333 0x1dda4cec6730f12 0x1e2c39a499f8f16)))) (q (q (q (w 0x268e3c587889343 0x139c4d2c62f0e6a 0x1b4e3c586d2934f 0x26a64a284010f6d) (w 0x20ac4d5c4010f35 0x1d2e336874a935b 0x8ac4bb49af8a2a 0x1dda43bc95710ee)) (q (w 0x25f435549779346 0x267e4cf86c49347 0x25aa4d8c1d105ed 0x1e2c3b049b3879e) (w 0x26de1f0836e936b 0x1d624dcc6710d1d 0xd842b586f30eea 0x19ee39f867a8ad7))) (q (q (w 0x8124ddc1d10435 0x6b417d49bd82f6 0x50410380ed137f 0x1a1633986850d56) (w 0xd124e0c9910ec1 0x1e4c31749c38456 0x18bc3388794938b 0x1d94345468f8d1e)) (q (w 0x2f44c049c78d62 0x31423549c98992 0x131c26488f89397 0x23ec267890a939b) (w 0x4040a049cd939a 0x131c266881e939f 0x242c269882093a3 0x6dc10349d193a2))))) (q (q (q (q (w 0x139c2fc859493a7 0x1b8439a8761068a 0x564134801093ab 0x1af63bf86bc93af) (w 0xcfa4ecc2ad0531 0xa242f3433f8612 0x1764186862893b7 0x89c292859093bb)) (q (w 0x27861c8837e93bf 0x278e10b80590aa9 0x261a4f2c9c70281 0xd040a089e78602) (w 0x19cc33686e10d16 0x50a339c6ab0d62 0x9f413546ab815a 0x1b4e36986e093d3))) (q (q (w 0x18524f5c1451179 0x25c40a149ed8922 0xc8c45949ef8686 0xafc0b749f1919a) (w 0x1e143c3873693e7 0x27de39f873c93eb 0x27ee27289f98dd2 0x1e44383c7650e0d)) (q (w 0x1c2639f870893fb 0x19ac36449ff8d66 0x28064cc84e48cd7 0x280e266813d827a) (w 0x28163c287870dc5 0x1cd4392c78b0e49 0x28263c386d4940f 0x211c0084a0b8d0e)))) (q (q (q (w 0x2284085810d108f 0x283e3928782941b 0x42508c8630021 0x212c008483d907a) (w 0x20e641c80109097 0x1a6c1b086690df1 0x1e3e3c7862e9427 0x263a4f9c2c513e5)) (q (w 0x19b4358498f8916 0x285e3738209142b 0x446089800b0221 0xb8a089c78b0d89) (w 0x19bc36646c584a2 0x1c6a50cc68d053a 0x1c6e22786890ef6 0x1a2238bc78b0e2d))) (q (q (w 0x20d40084a1b8cd6 0x1ac43b28790943b 0x287e10486b18c5e 0xd4a35ac6710d69) (w 0xab44834a21847a 0x2252511c8b91106 0x2896443888308ee 0x1e12513c7170e69)) (q (w 0x19bc3464a298f0e 0x28ae24886108cdf 0x24a2516c19f02dd 0x28be44388bd055a) (w 0x57436887810d25 0x250443189f28da3 0xc844f94a318642 0x20d643d888b106a)))))) (q (q (q (q (q (w 0x1a5c13086630d7d 0x27ce37783608cc7 0x218e4a0886302dd 0x19a60ae86690d35) (w 0xbda34dc0550435 0x28ce190834f03d6 0x185428385e11459 0xbda516c1550c22)) (q (w 0x1cd251ac2f900b6 0x7442aa4a379322 0x9141a74a398c3a 0x28f63c587029477) (w 0x13941f48a3f8e6a 0x290e3c387269483 0x1c1c34547198e32 0x1b22523c3e9148b))) (q (q (w 0x91c1a946af8d5e 0x1c6e38d81428d93 0x292643484d91021 0x292e18483071015) (w 0x18bc1a1897d0f11 0x254a526c31712fb 0x144a527c803062e 0x26140a14a518a32)) (q (w 0x73c34d82fa930b 0x1a6e32686490c7e 0x20a2420c8410021 0x13ac4914a5389d6) (w 0x295e14080a494ab 0x29663fd80f51215 0x296e28085070b81 0x297610489c70285)))) (q (q (q (w 0x14e24f0c9e10b49 0x297e2d1859f0736 0x22a441380f31001 0x1e4e39f879294c3) (w 0x1a3c0a1468d8d1a 0x140c283860e94c7 0xe641cf85a494cb 0x29a6336876294cf)) (q (w 0x1fec49584b11215 0x7b40fd855494d7 0xb540b282d094db 0x58c0b482d285a3) (w 0x29be114834485ab 0x24923b6c77b0ed9 0xf642bc4a718b3e 0x59c0d385a50b3e))) (q (q (w 0x29d60cd818694e7 0x29de442817b1221 0x15e253cc7770c01 0xa1417c4a7b8a0a) (w 0x1b841a04a7d84fa 0xd0436982e294ff 0x2a063bf86588da7 0x2a0e0ae80030d22)) (q (w 0x17f2542c1b10372 0x12142ff4a878a2e 0x2a2e2e7882e9513 0x1daa546c30105f1) (w 0x6dc105476b8f0e 0x25242f588fe951f 0x254415688c49523 0x2a2e54588309527))))) (q (q (q (q (w 0x2a562f485eb1209 0x2a544ad85ed120d 0x220c2f6889292b7 0x81c4d18342952b) (w 0x196c32c8002952f 0x196e2e785b08cb3 0x1ab254cc1eb03b5 0x1f8a36ac6d50f0e)) (q (w 0x61a54dc2ab055a 0xcbc1a7418782aa 0x2a760b181650492 0x82a4dfc301137d) (w 0x19c436c4a9f82f6 0x1b662ad862c8ce3 0x2a8647185eb11e9 0x1452544c2b31511))) (q (q (w 0x140427a4aa382f6 0x12ec3134aa582b6 0x16c02e8558954f 0x2aae2ad85509553) (w 0x1562556c55b0c51 0xd12557c05700b2 0x26d43814ab1855a 0x1d8c33686e68e07)) (q (w 0x1b9e20085948cdb 0x13d24dac2ad102d 0x14644a644f58bd2 0x1d5e3b287569567) (w 0x2ad60f681f3042d 0x1d5255bc25905c5 0x2ae636387558f0e 0x81a55dc67105c1)))) (q (q (q (w 0x5ec14c4abd9382 0x2b062ad859c957f 0x1bbc387c77f0e1d 0x1bfe3bf86fe9587) (w 0x1eea562c5cf11ed 0x8ac563c8750452 0x258c5634ac98402 0x2b2e2ae862c958f)) (q (w 0x232a566c1ad05fd 0x15742c94acf8566 0x1d263bd874895a3 0x1dee014802d08d9) (w 0x14e2569c43906dd 0x2b562ce85a3034a 0x179256bc43306dd 0x2b6630686150512))) (q (q (w 0x231256dc5170355 0x185256ec8c309d6 0x14da56fc2a10a2e 0x2b863068611034e) (w 0x151a571c1a50c29 0x18742a74ae58eae 0x1f263e4801095cf 0x2ba61aa828506a5)) (q (w 0x1bba575c7830c59 0x2a061b080031502 0x2a0a576c58109e5 0x179a577c25304ae) (w 0xcac0984af1851a 0x6841694af380ce 0x170a57ac35306a2 0x284c0ae4af789d2))))))) (q (q (q (q (q (q (w 0x13ce28084f29427 0x130626083690985 0x272a261c73f0ecd 0x10f42e04767931e) (w 0x18340d386109397 0x198e331815c95f3 0x2bee31c86311469 0x2bf609f899909c5)) (q (w 0x50257fc7870d0d 0x17fa580c2e31416 0x173c4bbc62f12ee 0x26964d284e29607) (w 0x127c582ca430f19 0x131c2568b078c5e 0xe9c1d68a809613 0xa6c50d81429617))) (q (q (w 0x2c3618b83409437 0x167a2bcc3db0af1 0x150a587c6550492 0x289c2734b118aba) (w 0x5141a84a27889e 0x1c9e57f87269627 0x2bfe08084a31302 0x2c561d580f50945)) (q (w 0x16942ce81f70af1 0xa0c14682f6962f 0x5044cc84e69633 0x264c3004b1b87ea) (w 0x128a4c9c519090a 0x281c2714b1d895a 0x1a340a04b1f8942 0x1b7c380468d8c5e)))) (q (q (q (w 0x2c8600183b50cce 0x163a261c4c30e79 0x163a591c51b07fa 0x1a3c09f4b2587e6) (w 0x2ca61f884e6964f 0x21e2595c48509c5 0x1e343174879895a 0x2cbe3c28787165b)) (q (w 0x1e4e31787930e39 0x138a598c68f1301 0x12ec4d24b338e6e 0x2cde25689a4966b) (w 0x1e3259cc3231625 0x189a3c6c7850f0e 0xfd43d04b3b965e 0x1cfc39e887909ca))) (q (q (w 0x1cf6436886f138a 0x2cca37cc6f906c1 0x18a23c2c7850f0e 0x13a42ac47878f06) (w 0x21e61f684e48f43 0xbea599c9f50c4d 0x268426f4b3d8666 0x1cfc38e49a18f12)) (q (w 0x18bc3c6862c8e3b 0x2cfe0ea89d68f1b 0xb9c5a0c6710f29 0xdfc2314b438c5e) (w 0x1b3e37686ce968b 0x2d1e317829b0f2a 0xae231802b08cd 0xb8a5a4c27d0c21))))) (q (q (q (q (w 0xac5a24b4b8622 0x2d361f98592968b 0x1d943c8c7910c5d 0x2d3e2c787638ec6) (w 0x1bba5a8c3f309c9 0x1bbe1b087430efe 0xd825a9c5190a1d 0x1cd427246f38de6)) (q (w 0x2d5e08082e696ab 0x2d525acc37108d1 0x18bc3c4c7890f16 0x2d6e0cf85368f17) (w 0x128a5aec5cd0c55 0x1bdc1b04b5f8202 0x2d86269862e8def 0x179a5b1c4e90b81))) (q (q (w 0x2d962e085cb0506 0x17ea2b5c1e70ad5 0x26843174b678ef2 0xf9c51f84e49343) (w 0x2d242e24b6987ea 0x2b0e56183609693 0x1caa5b5c4930c21 0x2d04317472b8e7e)) (q (w 0x2d0605e829a8e7f 0xef25b6c57d15a9 0x2dbe2a8854f00be 0x2d8239fc73f05c5) (w 0x11a23c4c4ad0f12 0x12825b0c371014e 0xd3a582c62f160a 0xf3c1de4b71834e)))) (q (q (q (w 0xba40f681d696e7 0x27f64fe862e96eb 0xd125bbc37107d1 0x291c0a04b798556) (w 0x295e0468a56948f 0x62a279c15b09e5 0x141c2f2418b82aa 0x9b60ac826c8bcb)) (q (w 0x76a0ebc15703ad 0x55c0ec41db82ae 0x6260aa818883b3 0x276a135c15904d5) (w 0x141c2f349db8a0e 0x14d628185348bcf 0x14da299c5030a65 0x14142bd45378a06))) (q (q (w 0x15de28285768af7 0x27a229cc5030a71 0xcec56349e982b2 0x29d60aa8a74958f) (w 0x2a6227ac15b09e9 0x56c5764a9982ae 0x2bc621e8af095db 0x6fa5bac15916e9)) (q (w 0x13ec29341bf829e 0xdee1ac837a8a4f 0xed21dbc35b076d 0xd6c1d943b586b6) (w 0x7060a781c08767 0x14aa294c4fb0a51 0x13fc2ee452b89f6 0x176e27f85da8bbb)))))) (q (q (q (q (q (w 0x97a130c15104c1 0x5340c0425f82a2 0x15b627e856c8303 0x10522b4c4fd0ad1) (w 0xd7420b441586ba 0x6f60a781bc882f 0xde20c1c14d0305 0x54c277437986b2)) (q (w 0x13b60a984ec89df 0x1aaa278c15309e1 0x134c4c04b7b899a 0x2c762638b1c9303) (w 0x28b2519c3331465 0x13344e74a2d8bd2 0x2c861ad8b2096fb 0x289a542c14f1509))) (q (q (w 0xd6c5854a278992 0x2c6e26c8b1a9617 0x2c7a59bc4c7166d 0x13645234b1f898e) (w 0x1e262668788948f 0xa332c6650005 0x197400146678cce 0x197e32f80028cbb)) (q (w 0x12a001c6610005 0x1a440ae404b8cee 0x19de349815c8cc3 0x572348c69502b9) (w 0x1a640ae46938d2e 0x1a56378836082bb 0x18ba1b0c6f506c1 0x1d9433c462f8f2a)))) (q (q (q (w 0x12e3b2804a8cf3 0x1d0a33ec6ed0cf9 0x1dfc34e46978efe 0x1a763bf86a28d33) (w 0x19da32ec7810cb9 0x1e0434a46778f02 0x197e3ba865e8d2b 0x1bca348c7750d21)) (q (w 0x1d7c33a46a38eea 0x1bb63af870c8ceb 0x1a4a001c75f0005 0x1d7c1b046938ebe) (w 0x1a0e399868286c3 0x1992378c7330e25 0x1ccc37b46658e66 0x1a8636f86a08de7))) (q (q (w 0x1b0a354c6df0d51 0x1b7c36e46c38dbe 0x199e36f86668dbb 0x420aac1550021) (w 0x56c008416182c2 0x55e0ab801082b7 0x420acc1590021 0x203c008415f82be)) (q (w 0x1bd642880108dbf 0x4237bc85b0021 0x1fac008470d90b2 0x1cce42f80108e27) (w 0x423a1c8550021 0x240b740118f3e 0x36006816e8013 0x13ba007c00f02dd))))) (q (q (q (q (w 0xd7c276416f86be 0x13be1af84f089db 0x13b20b7c4f902dd 0x13e427744ed89f2) (w 0x13c62808aec89df 0x2bfa3afc50715e1 0x11cc379476589a6 0x1c1c1f5447388f6)) (q (w 0x1c123bac79108f7 0x14e42d247059486 0x2b5453d81f702c6 0x1e0607b8b4a8eff) (w 0x1e56006800902b1 0xd2c3cfc3db0b45 0x203e1c48a128fd7 0x214628f85211425))) (q (q (w 0x1b8242ac05b03b1 0x279c2504859933a 0x1d8c2c9485b8c56 0x2bb633286c090bf) (w 0x172a4e5c4331395 0x502578c5c3086a 0x7dc53d4aff948a 0x19a25a5c59d0b4a)) (q (w 0x283c2514b7f862a 0xc4425880f70c5a 0x2e0e2588b149703 0x107a5b1c40b16c5) (w 0x21641a2441f8132 0x25bc3708342970b 0x2e2620585c4970f 0x2bfe1fb8aff07cd)))) (q (q (q (w 0x217a57bc25115ed 0x104c585485f8aba 0x2e3637583409717 0xd025c7c7830c55) (w 0x156c2d14b9190b2 0x189a5c9c21d0c5a 0x28a424f85ad0a7a 0x1e042d584a0972b)) (q (w 0x25c41a047818c56 0x2e5e2d5862a92e3 0x15ea5ccc55b0a9d 0xa841a74b9b83e2) (w 0x2e7e053846a973b 0x1d425d0c02502a9 0x1bcc3ad4ba38de6 0x2e9e0f48ba58ad2))) (q (q (w 0x1d3e33b874f0a4d 0x2ea62b385651425 0xd541a881f30499 0x91c19083529757) (w 0x2ebe2ae858e975b 0x1e025d8c40b08cd 0x16523c0c4b101ee 0x12825d9c3450cda)) (q (w 0x11b25dac0f50962 0x2b0c20b4bb7804e 0x2ee61d58b069587 0xf9a4d0c3f31341) (w 0xeac5ddc9c50e12 0x2efe2e78b3a977b 0x118a5e0c55d0c4d 0x2f0e24f83710816)))))))) (q (q (q (q (q (q (q (w 0x11ac23180930841 0x1d663ac8568978b 0x167a5e3c28305f1 0xd121cdc5a30736) (w 0x1cbc25e4bc9843a 0xca4006472f8d46 0x16541e6856a9797 0x150a2b5c5190b1e)) (q (w 0x1d4a5e6c3cd078a 0x27e42714bcf8cd2 0x2f4e14685e697a3 0xbec5eac27f04d9) (w 0x1b841a24bd785fe 0x2f6e08682fa97b3 0xc244be4bdd83aa 0x2f861ba844a97bf))) (q (q (w 0xbea5f1c5f70c55 0x2f9619983210396 0x2ec25f3c5650b1d 0xf6c5cd4be9814e) (w 0x6fa5cdc54f0ab2 0x1e2a0dfc6910d4a 0x1c0c2c94beb87e6 0x2fbe237861097db)) (q (w 0x2fc61a089a50542 0xdba5f9c4050b39 0x12241b74bf58a5a 0x124c1b74bf7891a) (w 0x15f43274495892a 0xd525fdc65117f3 0xf5c4b54bfd8592 0x14b456c496b8872)))) (q (q (q (w 0x185256cc65106ca 0xd025ffc6530592 0xc241a14c018612 0xbec04a826c9807) (w 0x18b2603c2f7180b 0x1a740de4c098b16 0x1db42d64c0b8cc2 0xe945cc4c0d8f1e)) (q (w 0x303e14685e49733 0x2e2a608c1eb0495 0xfb42d24b8b881a 0x1e4c2078be09827) (w 0x2f86056813e8f27 0x2eba60ac46f166d 0x9942e24baf87e6 0x1bbc2774c178bc2))) (q (q (w 0x170420f85c28ddf 0x30662748556883f 0x306e1998321069d 0x307627786970cc1) (w 0xdba3c0c3110f01 0x7c40eb4c1f8ade 0x308e0c78a129843 0x19de11c86770d71)) (q (w 0xed235cc43506dd 0xbe21dac9f30dfe 0x9542d746ff8122 0x173c3154c258baa) (w 0x1de63bc84e2984f 0x19a2614c6950df5 0x1442615c231046a 0x50a616c52102ee))))) (q (q (q (q (w 0xdc42874c2f817a 0x145c10e85909863 0x176a619c60f069e 0x2b4a3b8c6f30ee2) (w 0x1cac2514ad387a2 0x10b43b84c35938a 0x177c2e04c3784f6 0x30dc3134c398832)) (q (w 0x106c2334c378c5a 0x260e4c187409877 0x260261ec1a10b49 0x9fc1354c3f817a) (w 0x310e13482fe9883 0x2b5a622c2670b89 0x1afc12f4ad787a2 0x163c26184e6988f))) (q (q (w 0x312e23b84e69893 0x1522626c38b0a1d 0x10c421041bb8376 0x31463bb85fa989f) (w 0xd125b3cb6709cd 0x1b8427386010b1a 0x1e3c4ce89f71312 0x130c2ca458d938a)) (q (w 0x31564eb82f898a7 0x1d9239ec73d10d1 0x2b450d4765815a 0x315e33882e490d3) (w 0x167262cc6cf0539 0x185262dc36f07b6 0x10ec2f24c5d858e 0x932630c60f18bf)))) (q (q (q (w 0x138a631c16502d2 0x175c5d44c658976 0x24c0aa45d78bb2 0x74427940938052) (w 0x15542cc821698cf 0xaee15d889498d3 0xbfa635c74109c9 0x121459b4c6d83a2)) (q (w 0x12b44fd8c0298df 0x31ce242889498e3 0x148e29185251751 0x81a336c66d15a1) (w 0x3f433349a39346 0xc4c1a04c7581f2 0x9e43154c77856e 0x198263cc3130682))) (q (q (w 0x199263dc21f0446 0x15b263ec0fb01fe 0x88c0ae4c7f8796 0x9fc17f4c81843e) (w 0x3450e4c8385f6 0x3216004888b001e 0x10c621d84310b81 0x85a643c1d105f5)) (q (w 0x2a6410d4c89847e 0x2bc38d4a998432 0x138c503849e8e37 0x323613282f69917) (w 0x15642a883d30779 0x3246321863b191f 0x3212649ca3f07cd 0xb141aa4c859116)))))) (q (q (q (q (q (w 0x325e15f8350992b 0x326632386330652 0x321264dc26905f1 0x62264ec32b0652) (w 0xe7c1b74c9f833e 0x9942f085c29943 0x32962f986269947 0x2c421d4c3a90a8d)) (q (w 0x25417b4b6396c6 0xb146424ca785f6 0x134c0a04ca9857e 0x21c5424cab81ea) (w 0x28bc24887d6995b 0xcdc3274caf8556 0x184e2e686129963 0x11aa659c28304d9))) (q (q (w 0x297a049c4630126 0x81a65ac163047e 0x6dc55e4cb78d6a 0x2c444954abd95a2) (w 0x32ee1e784049973 0xcc60f9827f0661 0x56265ecc4f08d5 0xa0c1354cbf8122)) (q (w 0x18a2660c5cb0b82 0xe4c1bf4cc38ac6 0x2a0a1c9c46d08ce 0x73c5eb4cc583c2) (w 0x8dc3368c02998f 0x55c0aa821a8cdb 0x332e0f8859e9993 0x221a666c6550b49)))) (q (q (q (w 0x30842a74caf995e 0x10043d64c218ab2 0x334601080e8999f 0x2a0a669c3710a29) (w 0x1e9266ac17d02ea 0x30a41bc4cd7845a 0x1dac2d84c2986b2 0x336e35a820499b3)) (q (w 0x2de266ec2590531 0x91c60d4b798456 0xe7c1ca846a99bf 0x338e0fd857a99c3) (w 0x300a299cce10a65 0x5ec4904ce58452 0x94c18682e099cf 0x307e5338c1e99d3))) (q (q (w 0x18e03180651505 0x183a032c4eb0b5d 0x9ac4f4816d1942 0x6842d2857a9507) (w 0xe7c30782cd02c6 0x141424a836f1366 0x328c19985510ab2 0x170404c8a8305e2)) (q (w 0x192c2f484310b86 0x15441e985589507 0xd8c2b7853687a7 0xf4c178826b02ca) (w 0x14da650c0990c96 0x75c1068ceb8b46 0x32842a783b9079e 0x27a40b281690c1e))))) (q (q (q (q (w 0xd8c1e982f104d6 0x170404c864b1506 0x107a541c5e90b86 0x292439e4ca188a2) (w 0x23dc59b88e49493 0x2b45314ced91ce 0x10041f987aa99df 0xfdc2ca4cf18b2a)) (q (w 0x33c447387b119e7 0x258c10389910ec2 0x82a67aca490a2e 0x2514358c17b0d62) (w 0x29244e88cf51122 0x6b40e882e9069e 0x9ac0d2860b1506 0x2641cf853702ca))) (q (q (w 0x33d62f485c30b82 0x2492624c3f31891 0x33de4ac8915166e 0x20844438cef0fad) (w 0x33b467b8c4919f3 0x22ea67dc55b1893 0x22f44f88cfd966e 0x339e673888699ff)) (q (w 0x28f410483e707e6 0x8ac1a186e11322 0x29246768cf719fe 0x33fe16b83230602) (w 0x324e1f98c9309cd 0x324c4858a6b160d 0x33fc2378ced19ee 0x274467d8557074a)))) (q (q (q (w 0x102c17d841f0922 0x9ac28b8a8308de 0x170c04c853702ca 0xe7c1b783d30b02) (w 0x140c2f485c10862 0x2b41158984960f 0x1f5c45e8caf19f7 0xe946498821110e)) (q (w 0x33dc624855b0aae 0x27442378a4919da 0x17a4218841f0922 0x324e05e844c9893) (w 0x145c1e985811891 0x9ac58382eb069e 0x6942e1809902ca 0x33d4541860b0a6e))) (q (q (w 0x1704218839f06de 0x1cf2175c5030bd2 0xfcc273439f957e 0xe7c335878e8c17) (w 0x2f941638794960f 0x270c43e4c4984fa 0x1c9425080ed1892 0x182c3a087350dd6)) (q (w 0x21944438897095a 0x222c44088851122 0x230a432c9e90542 0x12840768c4916f2) (w 0x1d0439a86eb0e4a 0x252c3ee84ad0c16 0x2484439892f128a 0x219458388ed1222))))))) (q (q (q (q (q (q (w 0x1244228864f0b02 0xa844f489d1083e 0x102c12882eb0c1e 0x11bc2e185c10132) (w 0xbae54185e90862 0x2fea305c1a10c1d 0x10c454182eb1942 0x1542175c5e90b82)) (q (w 0x2b84432c57d0ae2 0x9f43ca89e90396 0x18342818af90c22 0x170c2e0809905d6) (w 0x258c67848738bd2 0x2612541c8c7117a 0x1a2c5348a83158e 0x2082541c9d10286))) (q (q (w 0x2a0c418881f1612 0xccc67080a71507 0x145c150864d066e 0xbec02e83bc958f) (w 0xd9420f8ac7160f 0x15441d281fb10e6 0x219420583d30ab2 0x9f43ca89e90396)) (q (w 0x18342818af90c22 0x170c2e0809905d6 0x274450d48738bd2 0x224459288869437) (w 0x1a2c5348a1b1102 0x3b405382a10282 0x2d1c4094a1b93a2 0x29c15089d11436)))) (q (q (q (w 0x156c0fd82fb04a2 0xc845414a1b93d2 0x286c2ab81ff074a 0x192c28b82a10816) (w 0x2b8467080a70b02 0x1e544f481cb10ca 0x26457c861104fa 0x183428185c30b82)) (q (w 0x21cc32485e905d6 0x7cc58385569437 0xef2541c1cb03ee 0x286c0fe855700a6) (w 0x2b841b1864b1506 0x27a40e5886510e6 0x2be4308827d0f2a 0x140c2e185c10132))) (q (q (w 0x21ce17585e90c1a 0x107a50dc3f307cd 0x2194570836510e6 0x9f428187950396) (w 0x184457c860d13d2 0x170c2e0809905d6 0x338c17d42eb8bd2 0x18ba20fc3d30aa2)) (q (w 0x2a0e18488739576 0xe942ad8bed12c9 0x25961f985590aa2 0x2aee0de86650d4d) (w 0x24e400680090ded 0x90411e80088def 0x90411e8794958f 0x340048838960f))))) (q (q (q (q (w 0x55410a4839914e 0x2fb6006800902ae 0x22624c8250019 0x312436f4ca1904a) (w 0x940c44c499942 0x2e82650c217042a 0x2e8610b821500aa 0x9b241cc00f1071)) (q (w 0x338617d82f50c36 0x2fb2671cca71741 0x338c17d4bed801e 0x20940078c4899c7) (w 0x34007883c904b 0x2e8241ec8c10012 0x276a460c57f047e 0x852624c5c315e2))) (q (q (w 0xf6453d4ced8afe 0x17fa1ecc59f0b4a 0x7b417c47798ef2 0xa1417b4cf185fe) (w 0x6840cd821499eb 0x32d62bf8cb499ef 0x23c267ac27d19e9 0x202a67fc3f50802)) (q (w 0x1bba680c4ad095e 0x13c42e14d038a3e 0x12143e14d058c7a 0x12143ea47c39012) (w 0x12bc3f74d079232 0x1d1c0b74d099146 0xeac1f24d0b8cd2 0x343e20d83929a1b)))) (q (q (q (w 0x1ca2688c37107d5 0x11ee24f837108f6 0x344e2c0861d191d 0x246a64dc61b1935) (w 0x345668087f90976 0x13ca68bcac511e5 0xdd44404d198afa 0xbd40488ce09a37)) (q (w 0x347e275888c9a3b 0x22024d8c2651361 0x7446894d2187e6 0x26ee2c089ba9a27) (w 0x29aa5c4c5cd1711 0xeac4424a6b9a2a 0x194c16383549a47 0x329c63385c89a4b))) (q (q (w 0x172664d861b012e 0x319e01180290431 0x15542a986191549 0x9dc1e4880e8aa7) (w 0x189c2c781e50326 0x10221e4c5910c52 0x1012203c40706c6 0x16c17c440986d2)) (q (w 0x18fc141828d1632 0x7dc10a480f8c9a 0x326e326864903e2 0x349e10c805703b5) (w 0x6840cd816319ee 0x34ae28c85909a53 0xca696c5b91549 0x139c1f4838f002a)))))) (q (q (q (q (q (w 0x2ef200ac3f500fe 0x14e42d3403389a2 0x2ef61e18c22871f 0x1e2a611c9d11349) (w 0xeac2514d2f87da 0x2f14003837e9a63 0x15745a74bc58842 0x34ce0db8544969f)) (q (w 0x2e1269ac4ad103d 0x26bc3c84d378556 0x3dc61a49af89d6 0x34e61908b3c986b) (w 0x254a69dc02d0125 0x1d842c74d3d8756 0x118c1ca8b449a7f 0x15e02b82149a83))) (q (q (w 0x350e01a80c501d1 0x8624f1c1d313c5 0x91c412405780ae 0x10ec60f4d458492) (w 0x10ee30a83d90c1e 0x862175c61905d5 0xf6260fc1a5033e 0x194c1a84d478a5e)) (q (w 0x352616483330646 0x23452b832304d5 0x26544ce87769a97 0xd3431c8356932b) (w 0x9241238c84869b 0x3486690889086af 0x3aa6a6c68f1955 0xfd43d14d4f813a)))) (q (q (q (w 0x4ec027806e9aa3 0x140427a4d53826a 0x15e6282857889eb 0x2f925adc50316b5) (w 0x160451c4be58c3a 0x32660a28c989473 0x35224ddc3371375 0x19545d64d49828a)) (q (w 0x30e62f48c38975b 0x2ff25eec61d17b9 0x134c5af4bfd8ca6 0x310e30d8c4296bf) (w 0x328a3cac00f0f29 0x135c6494ca38c36 0x28ee32a8a3a9927 0x352a682c6431a09))) (q (q (w 0x134458a4d4b8502 0x2ed62698bb4962b 0x2e0a6aac4d90281 0x134c4e74b8389a2) (w 0x2b661b38ad8939f 0x32ba617c4d7185d 0x13344e24caf8676 0x172619b85c89aaf)) (q (w 0x2d924f1c58113c5 0xd745614b6594b6 0x1dc627f87709587 0x1e4a1dac35b0769) (w 0xcdc663479389a2 0x2aee0a78aba998f 0x2bfa6a3c1631a8d 0x13f45d44aff89b2))))) (q (q (q (q (w 0x31c62638c709753 0x175a291c4fb0a45 0x53466a45d789fa 0x214627d885099ab) (w 0x1dd226bc4d70e35 0x132c00a471b89b2 0x1cc0028074802b 0x1d61998bac80e7)) (q (w 0x28ea3bac5e91945 0x132c50d4a3b866a 0x2d462658b509437 0x32d22e4c2690b91) (w 0x2c6634bad82d6 0x32d63288d469947 0x2ee24d0c4cb1341 0xcdc6714bb989a2))) (q (q (w 0xc1e183897c998f 0x13241ba83f507d1 0x20e6453883899c7 0x351e57885e70b85) (w 0x14425dbc023176d 0x6c0c04d5989d6 0x23dc1fa87c08303 0x1e641fa87f49ab7)) (q (w 0x15c0f881da9abb 0xd8c53d4d5f842a 0x2e061d58b8094f7 0x168a6b0c3750a25) (w 0x14145b74d638ca2 0x14046b3c36b1acb 0x140c282859e9ad3 0x29ee53d85389ad7)))) (q (q (q (w 0x257a6b6c05b1741 0x75a6b7c94b0a32 0x35c62a8854f00be 0x239a294cbcf0a51) (w 0x15ea6b9c7b107ee 0x25426bac55107a6 0x33226bbc9430a32 0x2b1c0068d79801e)) (q (w 0x1cca6bdc23d0482 0x24f4004800d001e 0x24142e789089afb 0x35fe1d58548920b) (w 0x43a6c0c1d1198d 0xc7c5f64d83811e 0x3b45664d858642 0x361e0e18cc6959b))) (q (q (w 0x24f449c85cf1281 0x28442e786f69b13 0x24006800f0e66 0x3c0ad46f79b12) (w 0x36262808009001a 0x17920aac00f02a9 0x173c4aa4d8b886a 0x12c448c4d8d92b2)) (q (w 0x7846054d8f9012 0x1b6e34986da9b23 0xd3a6c9c5cf1129 0x43a6cac2c70482) (w 0x365e65382fb00ba 0x331a6ccc5190bf9 0x366e30e81d10b02 0x3be07880ef0ccd))))))))) (q (q (q (q (q (q (q (q (w 0x18426cec0ab0ccd 0x194c6ca4d9f96ba 0x368630e85509b2b 0x15626d1c1f300ad) (w 0x7dc2a84da58b02 0x8b43cd4da79aea 0x2b562ad8ad49b53 0x309a53dca7b07b1)) (q (w 0x2e243154dab965e 0x1cac3c18b898942 0x2ab26d6c9c5133a 0xdd440d4daf8f06) (w 0x12ec4e88d2e9b63 0x208419187e71062 0x168c2ad878c9b67 0x12ec4e883011b66))) (q (q (w 0x92419187e71062 0x1954190831f104a 0x17640ae478d9042 0x10b457c86f3105e) (w 0x18b431585630b9a 0x1e0c1c483ef08de 0x20a44ce878b134a 0x1e34321857d1036)) (q (w 0x208c40688190caa 0xc7c412818d0602 0x208425d89d10642 0x1e3619187e71062) (w 0x12ec4e889ab0f15 0xc8c3f388311042 0x2e3a3c6c78d1056 0x96414d49ab933a)))) (q (q (q (w 0x36ce1668610971f 0x1f6c006800f0f91 0x1d0a3edc7db0012 0x24cc007800d0012) (w 0x3c00481569b6b 0x36e66c48d469b6f 0x3c00680091081 0x61410a4dbb91d6)) (q (w 0x36f6124857f066a 0x36fe476817b1101 0x273c6e0c0f30ff1 0x13ac4884dc38282) (w 0x239c1d5890a9b8b 0x37060808dc09b8f 0x5ec6998ab90531 0x2e8a55cc25909d6))) (q (q (w 0x65429583c70852 0x15242d985af070e 0x2ae410285110a2a 0x1d2c50a84eb036e) (w 0x1b1c3b586cb0eae 0x1b1e0bd82590532 0x1b2e05e80ad0fa5 0x1f4e43d81b7111d)) (q (w 0x228c3e684851349 0x244254ab993a2 0x34ea5d1c00d001e 0x34ee31d863f000a) (w 0x372607b81010fcd 0x1b2c3e580af1105 0x5ec05687dc815f 0x81c4e389ce8d97))))) (q (q (q (q (w 0x373600680109b97 0x81a5d1c91f1745 0x2437a4a37946e 0x24bc6e7c00d001e) (w 0x37460bd8cdc925f 0x2b452ec17b14b9 0x374e3e688a9102a 0x27fe10389ff07cd)) (q (w 0x252266dccdb0c5d 0x372a6eac89502f6 0x266c5a84dcb836e 0x375e1ba83ea9337) (w 0x86a6ecccbf08cd 0x173457b4ddb8332 0x1d242fe89d90a22 0x81257bc9890cd6))) (q (q (w 0x8ac1a14ddd835a 0x378615583409bbf 0x18c42a885991b4d 0x95c14f45998c6a) (w 0x64413c815c9bc7 0x3140ab4de589fe 0x27440a14de78186 0x37ae3938bb49bd3)) (q (w 0x26126f6c9d10d19 0x17345f74def8452 0x141c281860c9be3 0xdd41d589429be7) (w 0x231a6fac3e907ce 0x250a4b1cac912c6 0x8244e9888f02f6 0x37de2ae8d329593)))) (q (q (q (w 0x2e126fcc00b04d5 0xdd41f44b85855a 0x37f61fb885e9bf7 0x37fe19b81850431) (w 0x336a700c9d11339 0x240c45c8e038456 0x5ec328865313a2 0x1b3c4ec4e059106)) (q (w 0x18842fb8b909c0f 0x13bc1e58bbe9c13 0x19840ae86970de6 0x18bc3758c7709ca) (w 0x120423e89c513ee 0x17ec2e784ee977f 0x382e33088510d2e 0x22e4706c2290f59))) (q (q (w 0x170c4824e0f8caa 0x27642fe82510b9a 0x18bc3c786cf1312 0x22e4318863313a2) (w 0x8cc3d649058caa 0x3072708c6551172 0x227a60ec5cf0bb2 0x18c418083091b02)) (q (w 0x195445c89090c6a 0x18b40f38c1c9b03 0x79c3144e138c56 0x31dc1a0815d0bee) (w 0x28a470984b70de6 0x11f43178b2d0dd6 0x23f44688e110902 0x23ec4e889071086)))))) (q (q (q (q (q (w 0x360432a88b91212 0x240410e8e0f10d6 0x2e343be4e119206 0x148415c86010efb) (w 0x360432a88b9120e 0x12cc3794e15843a 0x18045818d029c2f 0x382c11787ac9a07)) (q (w 0x12dc2598d03056e 0x1e3c51489891c26 0x23f44688e15165a 0x23ec4e889071086) (w 0x360432a88b91212 0x240410e8e0f10d6 0x25f2681c9031c22 0x195445c89d11b02))) (q (q (w 0x382e48089031a06 0x16640e88bdf113d 0x274448084e91c16 0x240c32a88b91212) (w 0x24144414e0b9a06 0x13a40ba85210572 0x240c32a88b9120e 0x2efa0bace0b10d6)) (q (w 0xc540ae86f3096e 0x18bc37583430626 0x274442188fd11a2 0x340c32a88b91212) (w 0x23ec240847d02ea 0x2dfa0bac9071206 0x2cdc47c4b7f8626 0x5d648488fb02ea)))) (q (q (q (w 0x227c0e88599198d 0x18d431883010612 0x340e70086e0977f 0x1652705c2370f59) (w 0x23ec4838519199e 0x383e4e8879114d2 0xfe45f34e1182ea 0x12042e786ee97cf)) (q (w 0x1bbe30085fd08fa 0x384c70ac4ad11f1 0x64c5968a291086 0x1e445348be70dde) (w 0x24244e8878f1312 0x241c0ba851911f6 0x384e70888d111fa 0x265423e84810de5))) (q (q (w 0x9dc0f2815d183a 0x2f9c37781931c26 0x1e3c53489891c22 0x210c47e88d10f22) (w 0x274448381750a32 0x331a0bac90911f6 0x15446ba859903f6 0x1bbe31a863103a2)) (q (w 0x2d3a60eca230689 0x24244e888fb199e 0x3846483851902ea 0x2422709cc2b0ee5) (w 0x307445c4e199806 0x241270dc655183b 0x220c2a3878b177a 0x11f42408e090c46))))) (q (q (q (q (w 0x23f446886010bfa 0x1e443ab88fb1086 0x79463b878f1312 0x1bac32a88b90682) (w 0x24164e889090c5e 0x156c3128d2f0b41 0x21425dec63513a2 0x1e2c23e8d2f896e)) (q (w 0xfd44714e09934e 0x1a4435d82391c12 0x331c0d689050a42 0x31dc1a0830103ca) (w 0x210c47e88d10402 0x1bac600889f043a 0x18c431a89d10c5e 0x23ec48486551172))) (q (q (w 0x383443542399206 0x22e448382390d77 0x18bc3758e1b0caa 0x5d4708890313a2) (w 0x240c32a8a2309d2 0x259447141759c22 0x14242858205035a 0x240c47d86350c62)) (q (w 0x5d432886ef10d6 0x6b4702423989d2 0x8e42c8855b0aa2 0x26743b0862f0d6a) (w 0x240c4e886350c62 0x5d432886ef10d6 0x340c70c889f09d2 0x24040ba86531172)))) (q (q (q (w 0x1e0c604878a8473 0x23ec4e88e15133a 0x8e4115886b177e 0x22e448486511206) (w 0x13a448081750ca6 0x1d846678ad08473 0x242447d89d1133a 0x8e40ba86511206)) (q (w 0x12cc13c87708a13 0x2b2c3148341096e 0x12cc37c450b8aba 0x10b43b846ef896e) (w 0x1e2c59d89a507f2 0x142c1898c2b0dde 0x1b843b087831646 0x176a285c55d133a))) (q (q (w 0x14222edc2791c26 0x234411c84eb0a16 0x27442f8884311fa 0x242432988b911f6) (w 0x5d60ba86511206 0x385a11cc4811651 0x17646854509896e 0x98c17c450b8b9e)) (q (w 0x259600b8182920b 0x19a2594cca509bd 0x23fa5dfc2b1054e 0x224561417582ea) (w 0x164c31284e49813 0x274447d8343199e 0x1cd437088b91212 0x1442652ce010ec2))))))) (q (q (q (q (q (q (w 0x60628c8b530302 0x18c455781d3042d 0x3292667c6350c72 0x1512652c8b91c16) (w 0x194c7074e058eae 0x12b42724e09994a 0x382670488fe9c17 0x2e665928b991435)) (q (w 0x1be415386a10301 0x26542fe847d1752 0x238c59283730bae 0x2f9c5a98511031e) (w 0x1e3c534874b1312 0x210c47e88d10f22 0x242447d89d102ea 0x23fc28c8e090402))) (q (q (w 0x6066528653120e 0x1a8623e84811751 0x604435817b1105 0x5d43c8874b0a22) (w 0x194c483851913a2 0x2efc37c4181994a 0x6060c088fe9087 0x3072468c9d117bd)) (q (w 0x240c32a86511a06 0x288c1a048fd8302 0x19444e8899d0dc2 0x242444f830911ff) (w 0x60448186551172 0x1e0c5f189a49447 0x1e2447c4c1d933a 0x238c3d6881d07ea)))) (q (q (q (w 0x22e2652c8fb1212 0x604481865511fe 0x267460e8a7e91ff 0x24046c086ba94ff) (w 0x22e447f88fd043a 0x1aee0c089030caa 0x1ddc3108a871779 0xa62543c9d1133a)) (q (w 0x21ac44182510406 0x15140d68cc705ee 0x1e443678757150e 0xc0419e86bb0c5e) (w 0x18d44e8817511fe 0x241c48486390c62 0x288c47e821d0ca2 0x240c47d86551172))) (q (q (w 0x109420b41758302 0x1aee07e86588303 0x1d62435c9d11505 0x38143c846918d22) (w 0x315c31747598aba 0x22e62668b909107 0x143a47ec3c30df1 0xfd43c548ff870a)) (q (w 0x288e0cc81889207 0x2a0e316853f0945 0x2e265148a431711 0x27345dec68f139d) (w 0x2c4a4e6c81d11f2 0x85260ec329057e 0x273444f4c5782e2 0x17841608610913f))))) (q (q (q (q (w 0x36062008e0a939b 0x2c02704c0b90cb1 0x2c06266831101e6 0x133408084ad0279) (w 0x9fc13e8a3a827b 0x382e0fa8130899b 0x327a706c7271629 0x10a42ee4e0f804a)) (q (w 0x1a6634c86608bbb 0x355243cc8790b45 0x26e46aa468f8d1e 0x18bc3758bf09c23) (w 0x14541c3852a97e3 0x13bc6164e138a22 0x299c1ed836e9c2b 0xa540a14e178b46))) (q (q (w 0x1aee07c86ba9c33 0x5e40b98e1b8cc2 0xb84674820b061e 0x18bc33886b51686) (w 0x38260598e089c3b 0x6d40bc817315dd 0x120426f4e1f835e 0x388e16083509c43)) (q (w 0x81a712c2750c55 0x6dc4394e27843a 0x38a611385d690e7 0x16ca715c25110e5) (w 0x16ba2eec5af0bba 0x1d140ae84ed0ba2 0x1d160d782048ba3 0x2072716c09904d5)))) (q (q (q (w 0x10e470b481d815e 0x12b40808b889c2f 0x1b1608086c51c5f 0x1a5634a8721090d) (w 0x1c860f581f70aa9 0x168c2d2857517e9 0x18b42ad88788aeb 0x1b8c3748a2913ee)) (q (w 0x2d765ae8bf090f3 0xedc1b983f107c9 0x16ca1dbc7010df2 0x87460943e589d6) (w 0x2fd605380e697e3 0x384a1e3c3c70ad9 0x304e334856d8ea6 0xb92718c22b17bd))) (q (q (w 0x1b560db89d30daa 0x202a21dc43b0b3d 0x81a719c8070b9e 0x233271ac8cd0452) (w 0xab43f64cfd99fa 0x2bb657682609c6f 0x38e64af84ad1231 0xd0471dc6230bfd)) (q (w 0x136a71ec6e10eee 0xfd447a4e3f888a 0x2ac61148ab09c83 0x26fe1a189bf040d) (w 0x2f6a721cc7d02b9 0x188c2714bdb839e 0x1b8439a85ff0682 0x3916344896f1312)))))) (q (q (q (q (q (w 0x3902723c1ef0271 0x390627184e508ee 0x42632f86810211 0x271e0a189c70415) (w 0xbea724c6651901 0x2242725c1fb03e2 0x2d72726cc850a5e 0x355a5aec6450c6e)) (q (w 0x2cbc5ae4e4f8cde 0x5440438aec965f 0x2d7665b862e810f 0xbea728c2330689) (w 0x1b6c18e4e479c8e 0x1b6e256862a863b 0x2a8a2b9c5730aa9 0x14bc21d4e5386ea))) (q (q (w 0x395e15186609cab 0x39662dd85bf05d5 0x15ca72dc4bb0fcd 0x12b445d4e5d8396) (w 0x398653188169cbf 0x1efa731c22913dd 0x390672084e308ee 0x39964048d5d1895)) (q (w 0x12ec4af8d5b1895 0x3952625ce411cca 0xe8401f4e418492 0x39964dc8c2e9cab) (w 0x33fc3d583f30f75 0x2bf607a8afc99ff 0x14541d281ad0f41 0x5ec1ba8dd70416)))) (q (q (q (w 0x191431b8e408f43 0x193431f8a349baf 0x39061fd8a80946b 0x18fc095811d05f1) (w 0xfd44724e678c9a 0x39a627184e7095a 0x1f2a4d5c4ad1355 0x1f3a15dca9b0576)) (q (w 0x42254dca9b159e 0x2c43e24acf908a 0x25f2735c445015e 0x346db4e6d8456) (w 0x39be16186109b6f 0x39c632286371be5 0x111e39584470941 0x43a739caf91b11))) (q (q (w 0x165273ac00f001a 0x5ec50f47638ec6 0x39de70489f2943f 0x19fa73cc9b91955) (w 0x200a060c0c10cba 0x111c593467f9a9a 0x2bf2223c9a5138a 0x12047204afd895e)) (q (w 0x138c27280ff08fa 0x2cc4b789f70282 0x37bc37086e90172 0x7c46024def9562) (w 0x3016326863f02d2 0x39060bd8375135d 0x18fc17b8a3503b1 0x36dc2a841d98c9a))))) (q (q (q (q (w 0x39ee324863f1b12 0x139273ec46f15f1 0x8ac5a64e7f946e 0x23dc3c4881a969b) (w 0x393c0a04e8191ca 0x20a42568bb89d07 0x3a0e7418831103e 0x205c742c7891175)) (q (w 0x3a0e7418e809d0f 0x3a0c346c68d1041 0x72c29b857507da 0x17942dd82f703d6) (w 0x84234840b086a 0x18fc07383a1007e 0x58c0b4864d0c92 0x124430889ed02d6))) (q (q (w 0x10d6322863709b6 0x210425683f51405 0x283442586df0022 0x10d405380c51422) (w 0x434085811909b6 0x3b416b8149064e 0x2d342618b508023 0x206c6a687f4886b)) (q (w 0x2d42425c8e51083 0x23b2501c3f318a6 0x1eac1148a0d943e 0x2452508c881116e) (w 0x13942ca8959095a 0x1acc4c889f70ec2 0x1cf467f8963040e 0x1f0425687ae969b)))) (q (q (q (w 0x8a472f8e3498a7 0x1cd410384e518a6 0x38d63858a3d0d6a 0x38d46f38b7708d1) (w 0x10141b485e50b76 0x2d3429685a307da 0x192432286371422 0x136c248873d035a)) (q (w 0x287c4904b778a2e 0x221c3d882291c6b 0x18445bb8e5f917a 0x18dc26d849113da) (w 0x7240f8873d0c8a 0xc9c17d82f903d6 0x440b4864d0c7e 0x8ac50140118292))) (q (q (w 0x3a0e2208a5696ef 0x392e326863f1c95 0x26e41a28141102d 0x258c27287410dd6) (w 0x15d2744c73d19fe 0xfbc5bf86f90846 0x1ecc3e083ed07e2 0x87411187a90f3a)) (q (w 0xd14537834109ca 0x192431b86e10e6a 0x27ec5374e8b82d6 0x25bc0a0879b07ea) (w 0xfd450049fb9d16 0x205c3d38e8b8282 0x1cf40768e8913f6 0x33fc4b18e7e93f7)))))))) (q (q (q (q (q (q (q (w 0xf5c2024e7f8e7a 0x4e473f839b0b46 0xbec0d681eb03de 0x18fc31b89fb1c96) (w 0x27ee193864d0c92 0xd8269acd351061 0x29bc39183c5117e 0x1c1c370848707ce)) (q (w 0x25bc1ac83850856 0x5045238b1b0d16 0x3b4723436187ea 0x129c6298d3506c2) (w 0x193431f8a1113f6 0xd8639e83270be2 0x1ec44fdc85914dd 0x38fc0658361117a))) (q (q (w 0x4406d82a10e7a 0xc5c4ac40118292 0x3d448a4361900a 0x27e44e14e47900a) (w 0x1e2448a49f996a2 0x3a2667f89591cff 0xfb42d1855b0c4d 0x18dc39a878309ca)) (q (w 0x156c59d4e8d8c92 0x192431b83ed0b46 0x643c48ace9d1f 0xf9c1f4835b008e) (w 0x17347468a3d1d1e 0xc945e34e8d8102 0x218a5e3c64d0c7e 0x3a24297824b1d1a)))) (q (q (q (w 0x50c0a0851716ee 0x3b45e3873d1c9e 0x45c16b8e4f0282 0x3a26481879a96ef) (w 0x2dde39e8a1116ee 0x63400a86750e45 0x19e43838735090e 0x25bc21583850f2a)) (q (w 0x2c6c52382f70d16 0x18fc076811b0282 0x398a00ac3f50c9a 0xc0409381a917ea) (w 0x5417f82fb0f2a 0x32c326863f1632 0x3b45e340158452 0x19bc6db8141090f))) (q (q (w 0x81c5a686b30a5e 0x34d41148015035a 0x39c42f88b7718a6 0x284428b84910c22) (w 0x1cf431b864513da 0x1e9c2568902802b 0x284400a88cd1176 0x46c17f40158e7a)) (q (w 0xb2c3ca8db705ee 0x124473880150586 0x38fc326863f09b6 0x386410440118022) (w 0x1bac35a89b914de 0x4472f40158452 0x11a2008c1490e7a 0x30c04b811b86fe))))) (q (q (q (q (w 0x37ba33ac10f000e 0x1eac2568679855a 0x23d4467883f11d2 0x23dc40d8881116e) (w 0x1bcc64046b391ca 0x22e45c2847d0626 0x1efc3d782ad166e 0xfbc3d4879d0f66)) (q (w 0x1eba391c3f507e2 0x13943a080150f12 0xfd43c447238e46 0x1c8c3d188850f3b) (w 0x225c33c87c08e47 0x24fc430895f1236 0x2ac233cc72311c2 0x204c417879b10b2))) (q (q (w 0x1e743d346798cf2 0x1c8e46688171176 0x12b448c8b851109 0x2e1444b47a98452) (w 0x314c11487a912be 0x397c35987230cf2 0x31aa008c73d0022 0x1b8200ac3f5002a)) (q (w 0x383465546798d0a 0xbfa359c4af0d0b 0x193431f8db71cea 0x18fc33c83448e47) (w 0x12d437c46798c9a 0x344423444b58972 0x234c5dc88da8973 0x1abc4ec47a986ba)))) (q (q (q (w 0x53c0a686af8416 0x284615688b890b3 0x2dfa523c1710415 0x4042234a6f8572) (w 0x2c6e6ad878a888f 0x92a5a6c2510e7d 0x12b4459424b834a 0x227443d88a1002a)) (q (w 0x2f7c48d40158f4a 0x393c4e74b778452 0x1eba5bbcb77178f 0x1cf45bbcb77178e) (w 0x1cf45bb8014978f 0x33944954b778022 0x1ec44e7896f0dc2 0x1cf45bb88a31216))) (q (q (w 0x31c44184b778022 0x8a440f881b07ea 0x20843cd88150e7a 0x2e425bbc01116ee) (w 0x2e464178813055a 0x226440b8bbd1175 0x2212008c01116ee 0x32aa5bbc8f9017a)) (q (w 0xf2c5d34bf58cde 0x7625d3c6270c56 0xf0c2514c6b84ca 0x12ac596878b1486) (w 0x344663e814099cb 0x2e1418989b91902 0x29fe2568a7f0c5e 0x26fe326863f137d)))))) (q (q (q (q (q (w 0x43a0e4c1c905f5 0xd826f7c005000e 0x1c8a706c3411386 0x7bc09847238f2a) (w 0x193431f832705f6 0x18fc19381c89c33 0x14bc4a241c98c9a 0x393e0b8817b0356)) (q (w 0x18fc17c8bdd13ad 0x2dfc3774e5f8c9a 0x240078dcc9cc7 0xe6c65d85a29b9b) (w 0x1400381149977 0x3a36080887a9ceb 0x1672747c52f0c29 0x192431b85a30496))) (q (q (w 0x128c47e84e48497 0x290c39a848108fa 0x504343896f1c8a 0xc4c5bf8c8118fa) (w 0x26fa47ec223095a 0x1bac35a814101da 0x26fe6ab862f0cde 0x23747244e458e7a)) (q (w 0x3922748c22b126a 0x335246cc92d11b2 0x189c46c84ff12ce 0x168c2d2855b0a2e) (w 0x82c0a680171d22 0x3fc07d82fb035a 0xc04189814101da 0x1ad43c1874b07da)))) (q (q (q (w 0x298c3c48b2f0cde 0x355c317899d0f22 0x1934324863f0c6e 0x2366256821f043a) (w 0x2cbe3c5849b07cd 0x5ec724c87f0181 0x82c0a680171296 0x193431f82fb035a)) (q (w 0x3a4607684450196 0x6a4405832710c5 0x27b430880e9051a 0x3a4418088b90542) (w 0x50465580ff01f6 0x298c33786b5014e 0x191431b8d570c5e 0x1ebc46c873d0922))) (q (q (w 0x4426d8e450452 0x25d410540118e7a 0x2e43378d1091b3 0x25d66408a631aae) (w 0x217449d88df0626 0xd0415189749a23 0x18dc2568d1110f2 0x217449d88df0c92)) (q (w 0x257c1158957043a 0x225439e8919137e 0x5c06040118022 0x2e447e88f68183) (w 0x233c5c288b914c6 0x220415688e9107e 0xc04508487991ca 0x1eba33cc2ad0cf2))))) (q (q (q (q (w 0x1cf444286790452 0xd7453f46798022 0x9ec585831d1612 0x18042fe847d09fe) (w 0x1d3446e8e0891fb 0x23f428b85270b4a 0x944105885902f6 0xbec17c83ed035a)) (q (w 0x8e407680ff165e 0x1ad43bb8cab0282 0x2e4337870913ee 0x355c317899d0166) (w 0x192431f863714c6 0xcf418082d70c9a 0x874115821f0446 0x1cf443c86791c8a))) (q (q (w 0x391411487a30022 0x2a7c1bd48598e7a 0x199c35386fd0382 0xd6407d80ff18fa) (w 0x3fc07d80c086f7 0x25bc4c881410412 0x3061a189ef0dc2 0x21fc06082290f45)) (q (w 0x19e442c8a111066 0x136c00884450196 0x2f1c45040118e7a 0x19bc4e780148183) (w 0x1cf400880c11aae 0x567048c7a8023 0x1cf2060c22b1709 0x19e600888871c6a)))) (q (q (q (w 0x1cf433c82290f61 0x96439f40118022 0x1bf61f9885e8cf3 0x41632f86810209) (w 0x197e324863f191d 0x1a06326863f180d 0x128242cc3f11c41 0x1e6a43cc4a31716)) (q (w 0xb2c74748fd8452 0x18424bac6450c6e 0x26fe16189918bc2 0xbda4f7c17b1ac1) (w 0x167c1ec81f1180a 0x1934324863f0c6e 0x2a7e256894a94ff 0x180615684770c01))) (q (q (w 0x23c2597c26505f1 0x20225c5c8ef0aba 0xab447a4bc79c6e 0xab46be4c059102) (w 0x3c3894d11990a 0x209a6b0c00d0012 0x204447e8813143e 0x6dc6bf40118022)) (q (w 0x24007870c9023 0x103c2d9470d801a 0x234c5094e2184b2 0x284a71bc90d108a) (w 0x237642b893511ba 0x39162cf81fb07b1 0x3a3e4a984ad1225 0x7e619681f90265))))))) (q (q (q (q (q (q (w 0x18fc2a881ed1ae1 0x2644f44e918c92 0x191431f85c10b86 0x170471685c29d27) (w 0x28aa716c6450c7e 0x154274ac6450c6e 0x5ec5474e9783f6 0x3a6e31786b51d33)) (q (w 0x27cc18084291355 0x3b41f7865905f6 0xddc0d681b90112 0x2c2458e83e70706) (w 0x22ec1d583eb0416 0x3a6c44c88cd116e 0x18bc384872b0d6a 0x22fc326863f138a))) (q (q (w 0x219c0bd88b51076 0x22da74dc8c3118a 0x1c24324863f0f42 0x1d2c31786b5138a) (w 0x1e86461887d0f22 0x2d7c1f8837706f5 0x12b458e83e707d6 0x137c5948c3686f7)) (q (w 0x14542d4838707c6 0x13a4552855b0a22 0xe941d385590aa6 0x77c46684ad06f6) (w 0x22ec50f820b035a 0x1e0c3a587a1116e 0x1c2439589f70d6a 0x2714317899d0f22)))) (q (q (q (w 0x20ec45f86490c7e 0x5ec40b88bd116a 0x3a6c29d887d1186 0x4443e8867117a) (w 0xaf636882bc8023 0x2d7a1bdc5e10c1d 0x6dc5ab43a78e0a 0x137e25787f087c7)) (q (w 0x1292368c4af1629 0x2c721d8c0ff0762 0x283c31347a18e56 0x22d60f58db690cf) (w 0x9641f14b29834a 0x251c74c894e87c7 0x204a457c8af1126 0x2d5e6e489cf156e))) (q (q (w 0x205445586d10fdd 0x514180884b16ae 0x193431b8355069e 0x3a660bd8d5896af) (w 0x206c74dc3f50f35 0x223c6e889429d3b 0x2a142a44dd19156 0x22c400c85210756)) (q (w 0x96c12a889d114a 0x337414e851106b2 0x19ac0bd89af0532 0x2cb43aa878f0e92) (w 0x20444404e9f89d6 0x1d542758e9f10f6 0xf8c4464811965a 0x374440888a9104e))))) (q (q (q (q (w 0x28243c7866b115e 0xf8e31786b5165a 0x22140bd8cdd1141 0x1ad41f188af1222) (w 0xf8e3c7862f0cd6 0x28245ab821d143d 0x18bc4dc8b2d1486 0x16bc12c889c9023)) (q (w 0x183c44f85cd1ca6 0x13ac288851713da 0x18dc0bd88111226 0x1e3c3b687490c8a) (w 0x13ac69185489023 0x21ec440888f036e 0x22bc59687551022 0x2002408c62f0d6a))) (q (q (w 0x21cc18083111626 0x250c4a3894b04b2 0x193431b88a9111a 0x200c1808b1296af) (w 0x193431b87811356 0x290c504899d0f06 0x254c2e78913165a 0x16ca3c0c8ab12a2)) (q (w 0x9645a18549093a 0x1d543c7876d036e 0x32b42d7449d965a 0x17d425688790a92) (w 0x22cc1bb83ab054e 0x127444e88371162 0x2cb43aa8a430eda 0x13ec4d7838706b2)))) (q (q (q (w 0x1d242758511032e 0x2a3a43cc17b0f1e 0x21e4450862f0d6a 0x82a3c0c17b0f02) (w 0xebc138825d19aa 0x15142a485af0ac6 0x225c0db84eb0b9e 0x21fc440888f112a)) (q (w 0x1db43c0887b1112 0x1ad459687550f1e 0x20441f188af0c5e 0x97631786b516ae) (w 0x9c6489867f1051 0x303c0b4828303b1 0x2ffc307849318be 0x9c2249c6450c6e))) (q (q (w 0x1e3c3a4817b1ab2 0x204c5c188848cff 0x220444788970fda 0x19fe5968a430cfe) (w 0x20044888b83104d 0x23b44a187819296 0x19fe5968a430cfe 0x290c4168b83122d)) (q (w 0x253c4ae8807165a 0x124c28b867f11e6 0x2ce2249c73d1a92 0x202a408c64d0c6e) (w 0x1be43c685610da2 0x6b40dc8667167a 0x22420680ed029e 0x2ee425185490a86)))))) (q (q (q (q (q (w 0x1d5452183770756 0x34041ac84eb165a 0x2044425c63f1096 0x2a1243cc17b135e) (w 0x16bc18c820b04b6 0x345429085cf0c56 0xddc48c891b0ff2 0x1db44ce878309f6)) (q (w 0x13ac31786b50f1e 0x23940bd89af06b2 0x26bc1c3887906b3 0x148627d881102f6) (w 0x9441808a3303b1 0x173c25d85af0c56 0x148444a88970fda 0x124c31f863709d6))) (q (q (w 0x1db44ce87830cfe 0x97440882710f1e 0x23b2249c73d0022 0x290c13884930f02) (w 0x1cf412e8811165a 0x2e0c41644938022 0x2cb45218811100e 0x23cc4a7895d122e)) (q (w 0x1cf4008825d0926 0x1d455985fc84bb 0x9c46da85cf028a 0x1ddc4a8894312a6) (w 0x7ac0ec4271933a 0xc8c0a283530d02 0x212a249c64d0c6e 0x144427d89af070e)))) (q (q (q (w 0x13ac3c7874902f6 0x1444128849306b2 0x1d24335817b0532 0xf8c13884eb0f1e) (w 0xa8416482c5057e 0xd66008873d04ba 0x145c28c8a7f1121 0x173c34085fd03d6)) (q (w 0x22546548897106a 0xf8c16b82bf06b2 0x4412e82a10592 0xd6639e899d0eee) (w 0x2cec1f68ac11289 0xeac25680331436 0x173c2fe85171222 0xd644a488ed1296))) (q (q (w 0x1e443bb870704e2 0xb143248637133a 0xa8416483e3057e 0x9c6008873d04ba) (w 0xbe417f83211b6d 0x245a1acc64d0c7e 0x12ec1ac80ed1a62 0xa641288493100e)) (q (w 0x1e3c596866b1486 0x24e44a7895d02f6 0x9c4449894711e6 0xb2416282bf07c6) (w 0x1cf4008825d0542 0xc8c60e868084bb 0x152445187fb035a 0x242c6e3849d1706))))) (q (q (q (q (w 0x2cb452187551042 0x249c490892b09d6 0x9744738923110e 0x1cf4008864d0c6e) (w 0x20542578c3484bb 0x3cc0a042718fce 0xf8e73c872c86b3 0x124e1d580f515fd)) (q (w 0x9c41f386b31ab9 0xd64401449d8756 0x207a1acc8ab1052 0x26e4290c8a11b86) (w 0x36644a8467f8c5e 0x2012359c943129a 0xeac13886d11436 0x1c1c5968a431082))) (q (q (w 0x370c40d42718f22 0x1c1c1ac849d113a 0x18bc3c8867f1372 0x12bc5008caa893b) (w 0x91c3ca81d88f03 0x91c63581d98492 0x21066d4882a906b 0x1ad44dc82090282)) (q (w 0x178413f85c29097 0x373a43cc6450c7e 0x21e41ab8893943e 0x91c124821d0e7a) (w 0x29945fe835109e6 0x193432286370592 0x351c715883890f3 0x170a457c6450c7e)))) (q (q (q (w 0x18fc13f8939851a 0x22bc6da49478c8a 0x22be18084f3128e 0x251e22f845101c9) (w 0xd540f98249115d 0x1cf4326863706a2 0x22be008825d10f2 0x312474985070f29)) (q (w 0x253e322863f1b12 0x91c1a981fb14bd 0xb1415f894f02d6 0x192431b8879115e) (w 0x21e612e80110c9a 0x21e424ec1450939 0x38bc35648798022 0x3441289d3108e))) (q (q (w 0x218c00780090f2a 0x27b40d288391b6a 0x1cf431f8c1d09b6 0x8743228a6504ba) (w 0xd441808bfd03e6 0x193400886370592 0xcbc0b28baa8d5b 0xd445fe81f30d5a)) (q (w 0x193400886370592 0xb144a746ad90f2 0x30741a983550656 0x23ba41cc6370c9a) (w 0x2532457c89d13a6 0x250a4a7c8ad036e 0x164c2ca853f0a1a 0x81c1f383e9129e)))))))))) (q (q (q (q (q (w 0x1ad43838209115e 0x267431787910ec2 0x22be41c821d19fe 0x26e41ac82710a41) (w 0x4435688af0c5e 0x9c643c825d0e7a 0xd6645989cf1061 0x9c6008849d04e1)) (q (w 0xdac28184051695 0x7660ec849d86ce 0x18dc1918c1d06a6 0x20d2356c64d0c92) (w 0x1c8c41ac16d063e 0xb245328bfd0492 0x1d432686450c6e 0x2ba2356c0110d5a))) (q (q (w 0x21e63268637106a 0xb14457c7951b71 0x18fc31b8d6b06aa 0x253e32686490c8a) (w 0x36246a3849d0f29 0x18fc31b894f0492 0x1ab424ec6490c8a 0x1ab6008807510f2)) (q (w 0xc7c15f8835069d 0x1c8a41ac64d0c6e 0x35ac1648cb51836 0x22ba43cc6370c92) (w 0x18b2457c6450c7e 0x1e0c1f68d5b15aa 0x192431b899d0f16 0xd3c1808a6b129f)))) (q (q (q (w 0xf6445782c50a62 0x18dc3248d6b0c9a 0x3b40a08e9c92bb 0x26e41f685a31c96) (w 0x192431b862f0f16 0x51443c895d14d6 0x21e41a481d890f3 0x192431b86ad106a)) (q (w 0x766138825d0022 0x193431b831f192d 0x20d637e89368d5b 0x24dc3c184bb1595) (w 0x36d4457899d0ffe 0xc8c19082c51462 0x2ff41a983550602 0x21e6356864d0c6e))) (q (q (w 0x136c4f681a50e45 0x29946a483510642 0x193432286370592 0x22ba4aec8790d5a) (w 0x36ec6da8863106a 0x33fc2724835858a 0x22be535899d0e6a 0x87435688351022)) (q (w 0x9c40ec895d10f2 0x20aa41ac01104ba 0x206c41488310dfa 0x1bf631789b90282) (w 0x1bf24aec46f08d1 0xc840f58b3d01da 0x18fc43c821d106a 0x764138825d0022))))) (w 0x4e3 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1004408281698082910),(10,136123914217833424300824916365043906568202),(21,9076798002144061571207),(25,58829979648079),(37,15680065752117033402379),(43,8781505959783715618955),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(57,1425551),(58,1085473625619144864),(67,282270278373146871828672757766),(73,74357129233564151586283658),(87,117657944973335),(96,4464621024277013389359),(119,123615100178952994481725446),(130,1338782645162543749576811622776838),(132,1825580289944514897476308764278790),(136,12483526811),(137,3383607),(141,74356907868128918799302790),(158,37782510941179011878084630),(170,68915413320611904489603206),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,95117554827398),(176,99515601338502),(183,194621209362531),(186,17248731222),(192,12470512453119216607250),(193,10847144907794660253702),(195,11678318759),(196,11275657350),(197,11678310534),(221,13355924648406880313355),(222,10994520702001000833034),(223,2150183021712667094620374800023562),(224,10994736881380184383498),(228,8228090125123071459467),(235,837765199746654346),(236,72846414712406288529891422),(237,1053944578930204810),(252,4462605538907061055616509398958228),(284,12987052816779058995273),(293,72846488499401277683646636),(302,8929278096595452371038),(303,11289668611578937106450),(304,11289920815357093109778),(309,102266662445202),(310,133052988022930),(312,70730388479026987541471326),(349,136349642924089),(350,2434136759790973803798492227059736),(360,136352328261784),(362,136351858401432),(373,9445854496203233648866),(387,423374103060545565),(398,2515266397298923014271456770277404),(408,864795044317896860),(415,11806479192865622130736),(422,869298094524989600),(427,1085473625149415478),(428,157242646036571),(432,1080949679992610877),(444,12027664488512367419398),(445,77380440041904089104580789),(455,633900262407324415159879205032),(457,9076798001593969721478),(461,9445818464107209760944),(463,93698170950993854387904562),(467,12359732910583863271455),(468,13355929156954645700650),(472,104576031423285595711201291),(473,12175256455500821782538),(474,262473514573395310948597170186),(475,37272016120683018441663388145417178735482002489354),(483,13429788193594314154028),(484,34714767393885933500583382057903757640672481845282),(489,9224444022773874532522),(492,77380144857965164930400428),(497,190771374579741),(498,13651108587333000773682),(515,1966289),(516,14295900360),(522,12470404365078758055954),(523,12470512451469814947858),(527,5071196684071531843221825726529690),(536,9224480055968940105941),(538,34156139337732942140547119),(541,42540346794247963089591405008657973420),(547,29319919527921814218432543),(569,122408203798455938494070850),(573,60147527928094857838059594),(579,9039909001651069100059),(585,34156102417216046910119953),(586,1121521666105114777),(590,41210997091623908740048936928984432793),(602,123314123386407213708361757),(604,6774933939408913633673694268743754),(608,1810588),(609,3023201),(614,1085473625216540847),(619,396364600662286361),(623,7084252339178893434944),(630,194620672491619),(631,194621209395299),(632,16040878255),(633,1917155),(634,16712130787),(644,122408351372412926619615298),(645,2535600817310809674953263623241762),(656,1288131758479097946),(657,2535600816102142132265419658395682),(659,13282160193960348811304),(660,2434149150677748454006948261855266),(661,13282196226605859799080),(665,74962477695183292504662166),(666,136355549880488),(667,131957033337000),(668,136355079848104),(681,1071986469458493610),(692,13429734148749316948012),(693,4103505916690493054526937070523963172245274690),(694,1010267275345448851108805279782),(697,75566645434552035097026730),(698,5192913425520954056805166848802989),(699,131957302050988),(700,130307833176236),(701,131957301805228),(710,36574175444404037701083192),(716,1157554312018534570),(740,9003105586046356021395),(744,549957784193497929607120731413282958934050),(747,2535600817311215543840439949131810),(749,19940793260981850140194676532354359330),(750,921139219441970303187357696050),(754,134706416484532),(755,136355885252788),(768,113643491624268673533354039),(773,77380440041904638860337321),(777,9187586561773535690869),(791,3539038),(812,14351864145614343323654),(813,13651153631026661179442),(814,14499438098204019736582),(815,1058470172212674698),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,37783101309046965024546833),(823,3514655),(824,3547451),(825,6146189137356975144264334953611295),(826,609131789255667042618694639754),(827,2271877479334687806636249575604240),(828,4243174508307478405146),(829,3514641),(830,3547409),(831,102265051136090),(832,8929228537758970445994),(833,3318043),(834,3948017612972643049501),(838,6443221018),(839,51682348359706),(840,2271899778577775211286597128749090),(841,14794739135668052885538),(842,2434136767347830231678982132613144),(843,3187043),(844,10884029392041627942946),(845,8228094636420488282251),(846,3186987),(848,20771641885508748052392930660361502754),(849,14647165200672710262850),(852,3350827),(853,1288081174165708825),(854,8228117154419027738777),(855,36572404367797585227104294),(856,463922442357039146),(857,113648177709828263574847544),(858,3547439),(860,1103507267192979656),(861,117570471193471488694116358),(862,3186995),(865,3350835),(866,4650132810089852566438068201171888791563493407),(867,163354646046384696539016463816118745096239),(868,77380144655278989490102432),(869,5608057922228349820951),(871,3547447),(872,104576031436796394391986205),(873,2398346977999235465242),(874,3947873480190300905498),(876,1711498158918041660),(877,14020088509750865256508),(878,3350845),(879,80273610948638),(883,13577312602189237452817),(885,3547457),(886,3285329),(887,123315045737123898500644930),(888,3318099),(889,14942313105852063088706),(890,80273610948710),(891,9150675030637351862389),(892,15052993570294320398402),(895,75564874335441877667602579),(897,3023183),(898,2842959),(899,3481935),(900,3514703),(902,8855464075063215849584),(903,3187027),(905,702641815480746012),(907,3383639),(908,2842967),(909,43435675926559),(910,3514711),(912,9224444022772263690413),(913,68916999808162835327156380),(914,3383643),(915,2842911),(917,3514715),(919,2515266406971510306941989988876316),(921,1116972981198831736),(926,11677712430),(927,423371354281492506),(929,1053922586415644778),(930,11142099159290017587238),(932,3449191),(933,3481959),(935,2271889873848535090615370251567138),(938,3416427),(939,3481963),(940,4612194984015730294826),(943,136355885326525),(945,508963938806399024),(946,27808651491856697866313753),(947,609135416291447883923727786119),(949,3416435),(950,3449203),(952,297140974714950986839901093940),(954,1121529913046163637),(956,36574286124868480227016760),(957,9076798001593969860743),(958,207262304403512),(959,5192910949640875513075010908029128),(960,3579091738697773867037),(962,1715924790651093080),(963,1855551773738893372),(964,563003285842821151),(965,53332622934096),(966,106115557187614),(967,3440734),(968,3473502),(969,4243215057748501389391),(970,1026919683100868776),(974,4612122917624323760145),(975,77380144857958016494444720),(976,15827869418528638058522),(980,128649035112515),(993,9150287705671201398812),(996,684627416971264024),(1001,1053944571010342955),(1005,810742502202212376),(1013,5192893617573003846635448612364449),(1031,1103504516803109003),(1032,8228117154419229040793),(1038,117657945423895),(1042,98967590600734),(1052,5030639287969442684446846122959001),(1054,864790096045736000),(1056,131944684052510),(1057,20106601885204116591857456178595725346),(1059,80273610948698),(1061,15975961283423241551898),(1064,2454431560583041301546289728946210),(1066,1053937981860438171),(1068,106389936675054052161740873),(1069,4237612580058865964871911131797956342777077842),(1071,4612194984015461744688),(1073,98967590600828),(1074,9224457533572756381866),(1075,1562817797959811164),(1076,3468240117676453912601),(1077,562985691509047338),(1081,3948026603128125538351),(1083,614090801454732917587424321578),(1089,423371354281426970),(1097,564555065922452681441084309551),(1103,14362820694),(1111,131951865110622),(1114,1026919682966642856),(1116,436884902009831455),(1120,72844791182754471361077394),(1128,68723839295536),(1132,197365491646502),(1134,594245071879327059109264850984),(1150,35737416622110),(1151,13208337187768711716937),(1153,436900847076106257),(1154,75564874335441879479566483),(1175,98967590600806),(1180,75566940618497555468558514),(1187,67405547493827958780666004),(1191,5030634337721549685095415212113980),(1197,135797740027990),(1198,9076766473646993752153),(1200,95665095704625),(1201,1080969475362529327),(1202,10847144907794660253719),(1203,196819561537603),(1204,196819561537571),(1205,125359158403281),(1206,1116958685869383729),(1207,3383583),(1208,157784281153592),(1209,1445707159513022486),(1210,9187564038827596390553),(1211,544999332895195192),(1212,136347026006112),(1213,136349643227225),(1214,51681409073200),(1215,1117024659184681049),(1216,1288079525166702614),(1217,194068164837424),(1218,3468280650622721843222),(1219,9224227824150620028955),(1220,3449209),(1221,4464634540573453647920),(1222,837722313356206107),(1223,1026940026482163865),(1224,77380440041904088030838965),(1225,299615645461932319830211756057),(1226,4464634545523806421080),(1227,102261426741275),(1228,2892063),(1229,34155733495852521648021526),(1230,3383390),(1231,3088695),(1232,508960090381549647),(1233,176474837868586),(1234,53332622934104),(1235,53332622901328),(1236,131948241231953),(1237,4612208489316785807420),(1238,131947905556510),(1239,4243233078744483151910),(1240,619043470557057228111259017391),(1241,1026940026280878283),(1242,864757652734271518),(1243,584376615431939793531317059724),(1244,3547423),(1245,1058448728514674830),(1246,11142297321521979711530),(1247,77380440041904088030814361),(1248,3023151),(1249,1441214007528063023),(1250,3506270),(1251,3468199578132176691222),(1252,86441775180671684450902047),(1253,9224480055968940138709),(1254,77380440041904088030912693),(1255,157236270161951),(1256,95),(1257,1360145915297792047),(1258,1020099166546597750554042572848),(1259,1094477525801844870),(1260,11437526296992653131814),(1261,136355885252793),(1262,14020088512500382261301),(1263,13577348635934796931113),(1264,77380144857964063204180102),(1265,75566571647567492176797835),(1266,166582320095258),(1267,9224227823600259276827),(1268,102266997989522),(1269,725165861937872960),(1270,77380440041898040649777305),(1271,108202698242195238399959087),(1272,851266649557827642),(1273,14315123807345938333762),(1274,3121505),(1275,3514721),(1276,34155733486838174628380719),(1277,423374102859210769),(1278,2744414),(1279,28412708595820634847961130),(1281,4169432588352093806640),(1282,3121473),(1283,2892123),(1284,3416379),(1285,2580767),(1286,423381249617690671),(1287,3121499),(1288,4464548950739721314335),(1289,2028448957264014187371642338213922),(1290,3481903),(1291,176474837868582),(1292,1292563883072208918),(1293,1504264404458922058),(1294,80273610948662),(1295,463922442357047343),(1296,77378373754336014106992800),(1297,11879637126),(1298,136353803870262),(1299,3579064714900986707990),(1300,3416445),(1301,77380440041904637719543961),(1302,77380440028378443594170535),(1303,136352327532601),(1306,1004406083547447435),(1307,194067023913002),(1308,1062978718233223343),(1309,1085473625686343855),(1310,3383631),(1311,2892111),(1312,3579091739247530074182),(1313,3416411),(1314,2744607),(1315,166037463359530),(1316,1425454),(1317,85766269542459),(1318,563001634830286877),(1319,1053928081825734717),(1320,13208413754460270542886),(1321,1053905541636317214),(1322,1053905541636317280),(1323,116560246309013),(1324,85768349671451),(1325,1126035163082170578),(1326,31133308090686929583202326),(1327,633900262407333437754175783080),(1328,102265051201563),(1329,6308487190),(1330,1153058410315161784),(1331,9445818464105934692528),(1332,3481969),(1333,1278045),(1334,9224444022772263788717),(1335,1012672735531866483567863734306),(1336,77380034168492420148101216),(1337,633898146676450605271317053609),(1338,12416565415),(1339,6040182823),(1340,1855549573910167608),(1341,5192910949640875526589106177278120),(1342,9224227823600730022042),(1344,2028448957264014187361744988487686),(1345,63145347823023719496319548222385512474),(1346,2170465435547780508135207559380998),(1347,5213176008434763146304540838961208),(1348,13872496542762679066649),(1349,136347294523422),(1350,9224227823600260038717),(1352,135797739929686),(1353,9150639008432972570679),(1354,135797337145398),(1355,292766964349526058),(1356,589330187870888980417432633482),(1357,1116998270905163831),(1358,633898145016045480804145766556),(1359,56081603338331),(1360,135797739798606),(1361,13208332681418425950255),(1362,1982691),(1363,14020088509751603503133),(1364,9224444022773874122891),(1365,9224444022773874245741),(1366,1711498158918238268),(1367,9224444022773874024587),(1368,11806461178466844139537),(1370,8781505966930541256846),(1371,11585073225236054728730),(1372,837753101695549498),(1373,163425616307353245215308726278),(1374,37783101309046964621803567),(1375,11437445227251558137903),(1377,282280555275775397087943393298),(1378,66528306159694),(1379,8412584591307564245127),(1380,1360215734286155823),(1381,14020088508102268911676),(1382,9224227823600259129371),(1383,222849156487340519047714390022),(1384,13577366650333239574576),(1385,1026942225639629000),(1387,1026942225236975816),(1388,9187586567272771813577),(1389,6789194545579405934697),(1390,1053947873639292992),(1391,9445854497300932272185),(1392,633900564823282805945352782024),(1393,77380440041889242476322985),(1394,1914089222441615402),(1395,8781713157805590528187),(1396,9445602264933125718176),(1397,1855551773201891388),(1398,2312358120432819174024336059219974),(1399,16616688732438838669006218255830958086),(1400,9224480055968940073138),(1401,58337054090517623562469515),(1402,633900260636229807504444620952),(1403,573077049259803089024598132006719846801446),(1404,9445854497302812229801),(1405,1157528470878044299),(1406,29319919523416561565278230),(1407,4169319985712931749905),(1408,4612122900030191558685),(1409,4612231017210527285304),(1410,423388948615282714),(1411,68915892971992665942253714),(1412,563003285842837578),(1413,2028466290842674116885172300431366),(1414,1441220604597829661),(1415,8892402629997260972201),(1416,13356005721448725102666),(1417,77378373754336014710841497),(1418,104576031414278396255133725),(1419,633898146676450631113330368720),(1420,9224475523229637058730),(1421,68176231252060),(1422,12765709902292852490266),(1423,3579082731499056414746),(1424,262466865186225991416331452422),(1425,13577312604388663763017),(1426,13577312604388730871887),(1427,51679127093270),(1428,1049464069583937707),(1429,12987052816779059101721),(1430,3407966),(1431,75566829699321442105467034),(1432,423388396711567382),(1433,1589839395724034140),(1434,563003286044213277),(1435,68725987041368),(1436,77378373754335464955027609),(1437,563013732344250460),(1438,9224241334949502075034),(1439,8966176068551625236614),(1440,11437373169657520209951),(1441,423370803921633306),(1442,9076798002144061571272),(1443,423369154989801494),(1444,5192915903819179486774791354597557),(1445,77380144857965164930662604),(1446,806196014372839450),(1447,4612194984016132948048),(1448,1585329197751697487),(1449,13208413754460270772294),(1450,1855536379099578448),(1452,9076770979996205498439),(1453,131957033336999),(1454,51680268116010),(1455,12765561280205473407007),(1456,9076770979996204851223),(1457,60152638020808608935587475826384986186),(1458,75567014418993997520994514),(1459,36574286156395327020269648),(1460,3579091739247462924305),(1461,77380440041904637585326233),(1462,633900262407324430005165490376),(1463,9224444023324234498252),(1464,77379849507373810137301161),(1465,14027415690),(1466,851278747542053002),(1467,117653784223767),(1468,11806425149669825175577),(1469,1288082823433150489),(1470,1288082825849298975),(1471,123617277192009961460531234),(1472,309517654766501283884396142621),(1473,104576695564619044209549341),(1474,544987236320862256),(1475,157784281153584),(1476,567632531389068090837151790529822205640730),(1477,1080992561818869838),(1478,238048629981240),(1479,11437499272096421175318),(1480,1116944388996956190),(1481,7707949547534311094578645507211313),(1482,567652471836953652352421959925243681923154),(1483,114852565067372739238002739),(1484,61151262749955709211441521328944586831),(1485,75566719235055623102767306),(1486,9445602264933595480121),(1487,9076798002144061472791),(1488,71938096822548198619046034),(1489,98967590600800),(1490,2271899778577775247328590166507564),(1491,517249969260297448407461202620828797698114),(1492,2535581007851665260734022372622370),(1494,9445849990953868583085),(1495,111225787599529900205940815),(1496,9076798002144061079635),(1497,4169432579004432842800),(1498,12765709898993713274909),(1499,9076798001593969664135),(1500,481935743771099215),(1501,51682415861834),(1502,51683153895455),(1503,123617129618052973334986786),(1504,14020088509751939129436),(1505,57494100840170777183505319055308963911),(1506,609139647531821044773720580296),(1507,1116978473857392668),(1508,175933739245624),(1509,68915893012521213693763723),(1510,1630361895557636173),(1511,13318999609771288756258),(1512,1445708813008863320),(1513,136355885252797),(1514,133053592002706),(1515,75566792805832743789478034),(1516,226503757856816),(1517,75564874335441879076937867),(1518,8670825501939333308555),(1519,563001634830377008),(1520,10551960978765486702617),(1521,114852565094394337404878905),(1522,1058452027854921882),(1523,13577366650333038387277),(1524,9076798002144060530711),(1525,508960090515800143),(1526,589328374482132537426266390696),(1527,9445854497302811967577),(1528,9445818464106940342321),(1529,77380144857966264442257608),(1530,235851351318557),(1531,1121521666105204940),(1532,77380476935391137213694142),(1533,75567051312481046032531646),(1534,9187347847900856320153),(1535,9187586561773535764633),(1536,1441220604597854264),(1537,1441220604597854256),(1538,136344676868153),(1539,75566792805833294686355626),(1540,282280555275775397087943393307),(1541,2028384577127457100133599765872650),(1542,522480785271013458),(1544,864788446912536744),(1545,487304290122605574901487157182466651111458),(1546,119305401016411),(1547,75567051312482143866151093),(1548,9224435015573008892003),(1549,9445602263284059603117),(1550,9445602264933125562521),(1551,8781699622264273969294),(1552,619041959399944847107890200714),(1553,6510313560),(1554,13651153627726985224245),(1555,14020088512500852293692),(1556,247614002861602096447494873094),(1557,123616834470152191827386402),(1558,13208413748962376736809),(1559,157236001693727),(1560,1612398074985767010),(1561,500938184454415667086210982115734903988332),(1563,517249969341432039186687935647780430217282),(1564,9224493566767822201045),(1565,74357904023837396048199827),(1566,77380144857964063808233641),(1567,10551947485560669921311),(1568,103916332540050),(1569,8965973406567789445267),(1570,75566940623010502354051219),(1571,14757656497436332810258),(1572,75567014418993997520773298),(1573,12987624806367529517143),(1574,13208332681419164295238),(1575,133055471313042),(1576,1855549574715605080),(1577,6510321680),(1578,619043468896841253726173872262),(1579,8781505959783715651623),(1580,1950089428668301334),(1581,5192893617573409765085860138189000),(1582,77380440041898040716959913),(1583,134706416525492),(1584,633900564823273794347313070260),(1585,131953543487662),(1586,12987070831177568550941),(1587,8781505959783715496071),(1588,42706520563750374027340697795168649358),(1590,75566534551415712392798362),(1591,563016480385097753),(1592,37782510941179012280967216),(1593,1116946039874961433),(1594,123615100291544634567647238),(1595,1441220608355999797),(1596,14020966716625669070901),(1597,117269494144196338226946082),(1598,122407096840658888262115334),(1599,13429788193594314203180),(1600,122105197422654854925770786),(1601,9224227823600461496474),(1602,98967590600758),(1603,75566534551416262752592026),(1604,72846562137740641601667214),(1605,29319919527921814285729866),(1606,75566829699321442105467050),(1607,9224444022773874245770),(1608,1112518315744772234),(1609,12617969311018801094687),(1610,77378373754329416634466457),(1612,1112495222980583577),(1613,1067475718978773158),(1614,869298643206905910),(1615,15637733510),(1616,8781505959783715651752),(1617,9224462010780681977995),(1618,1753174),(1619,9224227824150619963539),(1621,157236269932573),(1623,977399323082367033),(1624,77380476935389487073550511),(1625,134706416214162),(1626,9187564047075141615785),(1627,238047489024042),(1628,13355951674954057777226),(1629,9445818464107209777328),(1630,609139647531816538974129930386),(1631,98416425255046),(1632,75566940618497556877885586),(1633,14020088509751536091181),(1634,16616688737389691836617105506075492358),(1635,75566645222872955261149354),(1636,71938096818028654193885318),(1637,77380144857964061660651691),(1638,8892402627796627103920),(1639,9482684924055768129675),(1640,65289336892081614470955143),(1641,1612398074918617126),(1642,2089335797133173826439968242941962),(1643,837731656990597167),(1644,1878064824006098994),(1645,423364756406353958),(1646,11437499272096421175334),(1647,9445818439364909662381),(1648,57430913249738698364502162),(1649,12322888965331752706065),(1650,436900847008981018),(1651,6442836007),(1652,11585118260682304167978),(1653,633897239908294427050964811944),(1654,8892186424225972961446),(1655,51680737746969),(1656,9224227823600260194458),(1657,13577312602188029493265),(1658,9224227823600730022058),(1659,8781505964731517976745),(1660,10201333854),(1661,279802861033585847313906262041),(1662,105559626547264),(1663,16106922065),(1665,321),(1666,1099011915781652655),(1667,1116976276981891161),(1668,837755298839748666),(1669,282281160255261575416230772770),(1670,100949253964441708053258310),(1671,74357904023836841930285190),(1672,9150395803062139101241),(1673,1058470169796796554),(1674,10469777501),(1675,133049028091982),(1676,16175194339),(1677,56630687883318),(1678,57430913249738698364502167),(1679,63229100056630),(1680,131947905556534),(1682,9187347847900856393888),(1683,4827792899038322532088157576716454),(1684,71939720199083128163524777),(1685,13577348635934797389872),(1686,16443531443),(1687,170161290163813531935665755039884986646562),(1688,104576031423286146071388186),(1689,13355929156955920621615),(1690,6510321694),(1691,423374102792110105),(1692,9224241334398806737050),(1693,1130522268155568263),(1694,1053910488633172043),(1695,1855545176132223056),(1696,9076847545038564679890),(1697,65289927187896921448718471),(1698,1085473625149415454),(1699,75567014418993997520732338),(1700,1121502422637977753),(1701,954869236559667349),(1702,51683153666077),(1703,65288783476248604570755208),(1704,53331750412342),(1705,66498447197157976790245524),(1706,157235464626202),(1707,28723388447),(1708,13208386729564038815782),(1709,8322293841),(1710,85768417189916),(1711,589331096188585190322248999078),(1712,8412526040113757782044),(1713,9187564047075276095664),(1714,9224444022774076031180),(1715,1126030764498788578),(1716,137454927306981),(1717,1153054011731779760),(1718,71938096822548197612339339),(1719,136347764269161),(1720,619041959436878880846095171756),(1721,7584088145),(1722,75566719235055623102365866),(1723,1117021358032502889),(1724,39549157734462502847207220093920559238),(1725,589328374592858040063954903182),(1726,1116991675178483832),(1727,13355924648408021327914),(1728,106390084321065885277839377),(1729,85772310077578),(1730,4827778044664693104741812838719656),(1731,75566645222872955261149357),(1732,124806650757288),(1733,134706416476340),(1734,1090003059340124272),(1735,1116978477884440669),(1736,2028392006581302911773276692037642),(1737,1116961434917298230),(1738,9187347847901661749417),(1739,75565353959795545341247644),(1740,13872496542763753201720),(1741,1058449279075877039),(1742,1012654900665982928595003260938),(1743,7707949549952457917774318036287548),(1744,8781713157805590405290),(1745,71938096881094993976279179),(1746,9224430507025579237546),(1747,75566719235055623102406826),(1749,4612231017210527318076),(1750,41543364942733780242945333632828932122),(1751,1855613346994094140),(1752,56630687883294),(1753,5192913427032332638198145307967640),(1754,1053941280395296874),(1755,1026919682631098536),(1757,98967590600782),(1758,8892199934474763706503),(1759,5234876455),(1760,85765866643483),(1761,1288115261643644959),(1762,63229100056666),(1763,7181434955),(1764,85768014356507),(1765,3948013091778749390879),(1766,1026919682631073808),(1769,56220658845648918828941359),(1770,136347495292967),(1771,5050916750347700475632246523789481),(1772,609133602681357536392710799494),(1773,71938096827051798246531214),(1774,1360181098931675174),(1775,1441214007528095791),(1776,1441187618913443865),(1777,11437247068317056942099),(1778,14905496164052754554914),(1779,968367938397724810),(1780,19193389078),(1781,10588994098295986184221),(1782,253978),(1783,10470252679),(1784,9445854497298784886873),(1785,1153058410315161816),(1786,100953939437436430749139023),(1787,109412398870107956040917039),(1788,102266662445195),(1789,12322888963682485272655),(1790,37783101309054662545375249),(1791,71937986142083756294520967),(1792,413),(1793,4169387534760613855270),(1794,1914089222441812010),(1795,15975425339125202829350),(1796,117570471175457090184601610),(1797,56826044448500371395133588),(1798,11806997156850951454767),(1799,15637733519),(1800,238049569267738),(1801,891425031574052344718489354278),(1802,886472062527993705985995104297),(1803,633898146676423603467513888944),(1804,67404514305009850864844948),(1805,16616688732437931716369072554770653190),(1806,170157800717126471842226497721177003540511),(1807,2028404386284037923464322595741730),(1808,111829881506892948957519927),(1809,77380439803184168842993824),(1810,14020088496554242383923),(1811,166038134448170),(1812,20771641895413477735140884063891873826),(1814,9003105606939492958388),(1816,4612194976866689835055),(1817,1089956879851757596),(1818,432397244965453871),(1819,27203930336646697224339496),(1820,136347495702621),(1821,113643639274780257918885944),(1822,124523971651311920491274296),(1823,1826903),(1824,284758551601764819940420280367),(1825,16617195810009183558124995084640542726),(1826,77380144857965164930506928),(1827,1080949679992332315),(1828,212942008510136900825406062598),(1829,1067475719784079514),(1830,9187527986388124172342),(1831,5050775606442694630595751628365863),(1832,1441187618644893713),(1834,128104380047494),(1835,960671696029278924051612762146),(1836,9445854495652940767411),(1837,702630267856855070),(1838,75566645434552035097141421),(1839,601709891712691809484268585094),(1840,105559425024022),(1841,20771215915288153484462613428554760226),(1842,238050106335263),(1843,8228243255208392794269),(1844,12987070831177568550929),(1845,83568722632727),(1846,508958439301939247),(1847,77380440041904637786628249),(1848,136904567415000),(1849,633900564823282798797721600172),(1850,12483518599),(1851,16617053857906804222961999335368351754),(1852,238050374574109),(1853,71335294353921087464898728),(1854,9445854497302811844697),(1855,8855000166913167458335),(1856,6510215246),(1857,134702188167317),(1858,7084112727589572313119),(1859,864759854442086464),(1860,436900847076106270),(1861,29319919527915213390299153),(1862,837719562094108699),(1863,128649974784093),(1864,71335294344913888814252206),(1866,9187577549626411516057),(1867,75566645434563579096703146),(1868,108203104088588605979025455),(1869,53331750412318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570649,get4 s2570649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7641388145115d 0x3cc41041d98022 0xc043fd888304e3 0x18dc5fe83531072) (w 0x1b5237ec8a30c9a 0xd443fd830104e2 0x91c5d182bf183a 0x18dc37e821d0492)) (q (w 0x9c645181b70c9a 0x18c57783af0095 0xc2c12b822502f2 0xb9c103820b03ca) (w 0x1a2c5048a1505ca 0x208407981410d0e 0x24740a287fb0f62 0x6dc47388d51092))) (q (q (w 0x8746b98abc8097 0x9c4492892b0dfa 0x4445181b70096 0x221c491825d0e7a) (w 0x9245fe404b83b2 0x193403a849d1746 0x25846fe40638d5a 0x249449588e70f62)) (q (w 0x248c12e801100c6 0x2e0a025c04b03b2 0x2084495890b07c6 0x248c02581450ff6) (w 0x12e00881d911ce 0x3552031ccd71159 0x5143fd882101e6 0x95e282889283b3)))) (q (q (q (w 0x307464e8d891d22 0x7cc39e864d0c6e 0x240a12ec249043a 0x9c6418879b1cb6) (w 0x18bc33f8e791ab9 0x29ac138830b8f16 0xd44025835504ba 0x97632680110c6e)) (q (w 0x87439e8a0d1101 0x193431b835504ba 0x387c104425d8022 0x282450a82e505c6) (w 0x3cc6aa86870d16 0x2e8c4108c1d0ff6 0x235447388871146 0x92412e891d1092))) (q (q (w 0xd440f983010e7a 0x4431b8355043a 0x14146db425d8c9a 0x18fc6c48e911aea) (w 0x287c4a243e38c92 0x15542ad85931122 0xf9c10383a5035a 0x1e4438486b514d2)) (q (w 0x192431f89c50c5e 0x8740258cff093b 0x1cf4326863706aa 0x1b1212ec25d0022) (w 0x18fc3178b2d0ce2 0x40433c88f30c8a 0x220447b881b11ca 0xd44180825d113a))))) (q (q (q (q (w 0x976008864d0c6e 0x97433fce35110d 0x193431b8355043a 0x29b212ec0110e7a) (w 0x18fc31b85711976 0x9c440d46ad8c92 0x9740a28a6b0616 0x370c3f342718022)) (q (w 0x19bc29084af1a12 0x148667f89c50f16 0x13bc49083770a29 0x89457786690e8e) (w 0x6bc1298e1f0412 0xb941718ab7036a 0x247429d892b0622 0x228c44388d51092))) (q (q (w 0x285447387b10ff6 0x1a243458a090e92 0x20840ec80f30d0e 0x9c447388a30ff6) (w 0x1cf4025825d028a 0x26746d741d98022 0x20e44318e7b0dee 0xafc16282c90656)) (q (w 0x193431b83530602 0x19341a986ad065e 0x18dc3248d6b057e 0x358425d830a844b) (w 0xafc162882510c6 0x9c625d878a84bb 0x974185c57114bd 0x18dc3248d6b058a)))) (q (q (q (w 0x7641648225028a 0x35c2112c0110096 0x91c1ab8d8904ae 0x192431f8225043a) (w 0x76415f82c50e7a 0xc2a112c0110096 0x89448f8ba3048e 0xb2402586490c6e)) (q (w 0x440ec82bf058a 0x23dc13887f4844b 0x1a3a12bccff1776 0x228c41087fb01e6) (w 0xe9412b825d91ce 0x18fc1f1832b14da 0x148412e42578c92 0x18dc12b8353028a))) (q (q (w 0xafc162804b0c9a 0x95e00881d9044a 0x1c1c10483e71b7d 0x1cf431787910d6a) (w 0x9c667f825d843a 0x9c44928d7304b9 0x8941268721074a 0x95c00881d9058a)) (q (w 0x76602586490c7e 0x18dc191814506a5 0x19246eb42258c9a 0x35ac1cd894e84af) (w 0x356a12ec6370c92 0x156c3c5899d15d6 0x95c1808a6b04ba 0x8941a7831f0e46)))))) (q (q (q (q (q (w 0x19246b58c1b0c9a 0x353448542578c6e 0x1e3412b825d8ff6 0x89431b864d069e) (w 0x35ac185872284af 0xb1415f86370c92 0x95e11282570592 0x203c296867505f1)) (q (w 0x27b4248831f0506 0x18fc26d87231d2a 0x18dc53288110c9a 0x95c12482470c8a) (w 0x18fc6b3872284e3 0x206a185cd890c92 0x32ac3d7439b9d12 0x1e2c4dc8d5d07ea))) (q (q (w 0x1c3c20b43e38c5e 0x2e9c4f980010b9e 0x12842718425076a 0x290c5148735163a) (w 0xfec1ff868712de 0x23943c08cab01ea 0x23d447b87f50f56 0xe6c1f188cf11d2)) (q (w 0x412e88208003 0x20441388e3f14d6 0x12c0ec85850a76 0x359c6db40018022) (w 0x3624324863f0cbe 0xc2c3268bdd04e3 0x91c00082bf068e 0x4402582570492)))) (q (q (q (w 0xc84185400183b2 0x365c3904257863e 0x95c1a7824d0396 0x192431f86371022) (w 0x764008804b0c9a 0xc8c12b424d8002 0x33fc24e8e8084af 0x24946b9849c868f)) (q (w 0x89410e834711ce 0x12c39e81d90002 0xafc18542258022 0x33fc5208e808617) (w 0x35423483710d1a 0x15644c783530b7e 0x365c5358e5d0e42 0x1924322863709b6))) (q (q (w 0x1a045f280ed02d6 0x18fc0e582f7057e 0x95c112830b0c9a 0x764008804b049a) (w 0x352c17f42258002 0x38407481ad0916 0xd5410e81a3040e 0xb14326863f0c6e)) (q (w 0x95e1f187aa849b 0x1654018817115b5 0x95c116807f0412 0x391c053824d0692) (w 0x29a40a0814301da 0x1cec35a89b90cfa 0x204467f84e50e82 0x136c535825d058a))))) (q (q (q (q (w 0x89416288110002 0x764008878d0e7a 0x1fe24e881a8063 0x9360d680ed1679) (w 0x1ad44dc82070282 0x1fc53584e50e82 0x33ca03fc63f19fe 0x32ac3458a6912f2)) (q (w 0x24943fd87b11216 0x27b403f88e71042 0x874408864509b6 0x6943268637069e) (w 0x8941628031069e 0x18dc39e81d90002 0x602580110c9a 0x4617c8a35021d))) (q (q (w 0x3c0068009108d 0x12e49b870c8063 0x1fe3e8848511e9 0x76648c81011161) (w 0x1e5a018c90f0061 0x1fc1fa87bf090a 0x3732112c4e309ca 0x12144af42578f6a)) (q (w 0x12b46ad425d8fca 0x972185c4e709c6 0xc2e1858225095a 0x139403f83f312fd) (w 0x8b4104434789c6 0x23da1cdc9150f5e 0x2e2c31643e39716 0x10fc051441791ee)))) (q (q (q (w 0x33fa24ec131026e 0x161c2fd4521848e 0xcac19480308ceb 0x1a2632a8bf88cfb) (w 0x269a346c43116c9 0x186434446ad87e6 0xd3c0fa81388dab 0x341c73446f78656)) (q (w 0x8941858c531236 0xd661ac891a8dfb 0x1c36195834b1c15 0x1c8e45981011235) (w 0x2f2a3dac3d7097d 0x2c0c4aa48358656 0x1140a0483992b2 0x18bc33786b50416))) (q (q (w 0x195466f4847938a 0x20e641c895690f3 0x556006800902a9 0x1464449c99d14f1) (w 0x267430f8d3e915f 0xfcc28c89951342 0x30741958db4929f 0x51441a834c92ff)) (q (w 0x283607a88a09403 0x8b42ca4a318fde 0x1d8a519c5190802 0x157469547638a32) (w 0x28d63e087b90f76 0x25544a68d8d00c9 0x29062ae8b3a92ab 0xd324f2c9e5040d))))))) (q (q (q (q (q (q (w 0x2b4253cc323028a 0x12ec6ae49a99352 0x10044024a7f9ab6 0x2b2c48a4a8f8f32) (w 0x195419586c89567 0x626280008d93 0x258a262c3351b29 0x5346f249638402)) (q (w 0x72608681c8957b 0x27b2560c61b182d 0x13546fd49ed8bd6 0x2b6e2688d0c95ab) (w 0xec2575c61d1cb9 0xccc59c43b189a6 0x2ce619a8d7a89a7 0x360211cc4cb0471))) (q (q (w 0x35ac52f4b57898e 0x14a627d852894bf 0x36425d5c14f1815 0xccc6c24bbb829e) (w 0x2e9627e8ba49797 0x1a42285c1530a15 0x234c567469189fa 0x107e30e841e959f)) (q (w 0x266a267c4cf1be9 0x544577499b8996 0x15d60b5857495df 0x298a57ec4c715f9) (w 0x13547204bf989b2 0x1e06263878089ab 0x312a26cc4d90d1d 0x35ac21d44c98992)))) (q (q (q (w 0x1b1626386c48877 0x2162560c5e91581 0x134469848598996 0x142e27f850a89a3) (w 0x15d25fecd6b1c2d 0x131c4d545758ca2 0x26ae0b38dd6898f 0xeda21dc6510875)) (q (w 0xfd41f343b78996 0x10261b284088997 0x25564ab89551289 0x2ede5db80271979) (w 0x2272605c1f11b6d 0x2452607c7a50996 0x24443d789191466 0x30d62ae8922982f))) (q (q (w 0x2e56521876b1729 0x1ee03d8bf100f9 0x2b5203ecdb1104d 0x32ac4054bf18e0e) (w 0x35f2625c8311236 0x2e8a635c321063e 0xdd44884c978652 0x2b561fb8ad4993b)) (q (w 0x311a654c1fb1ae9 0x29ec52f4c478006 0x28861958a2094f7 0x30a6288801b1851) (w 0x1fea5cfc371173d 0x38a42c74cad8f86 0x259c4b485fd0b2a 0x8f41a749698a32))))) (q (q (q (q (w 0xf2265ec32b1977 0x3cc1714cd79752 0x11bc5d84cdf8622 0x228465587ee9763) (w 0x3406693821499e7 0x1342684c24106a9 0x3dc2578b51140e 0x348e67988149a1b)) (q (w 0x28d2693c1c31b6d 0x250a373c5190dce 0x26a6373894b1352 0x2ea251ac1571ae9) (w 0x1be2698c85311b6 0x1e1436d4d3f96fe 0xc0454b4785895a 0x2a5e17f82f9035a))) (q (q (w 0x22ea6a5c10d0fcd 0x2ec425044df89be 0x2ec64e2872b134a 0xf926a6cb27014e) (w 0xae472843e5881e 0x74c2cc8cce9ab7 0x5840ac8d468b33 0x2eb2667c61902b6)) (q (w 0x52c6a94bad8ae2 0x2a7e54f89109ac3 0x172a5d8c4ad1761 0x31a204ac095012e) (w 0x15f402e805500b6 0x20a4268881a98d3 0x282418486c49acf 0x93e0d0824e9ae3)))) (q (q (q (w 0x86410d81a11a4d 0x2ede0038bb69a4f 0x1dfa6bdc41b0b95 0x16723bfcb4b0a06) (w 0xdfa6c0c5030a0a 0x3540634d85872a 0x2076735881c81ab 0x2e6a4cfc99f171d)) (q (w 0x18644e58b6515ae 0x36460bd89d89737 0x2512698c55d1a61 0x28d26c8c8911b22) (w 0xf20afc15b02be 0xf62d283a30346 0x151a43acd9110e9 0x17a46034a358aba))) (q (q (w 0x24dc1b74d958c76 0x2a6e54d887c9b53 0x254c47b84d11235 0xeee1e883ba9b5f) (w 0x1284559cab31225 0x27445148a431b5e 0x357e6af85a29b63 0x205c4618a5d10f9)) (q (w 0x27445c84a5d93a2 0x9c011846a9b73 0x23342ae8b809b9b 0x1fc445d88c5116e) (w 0x18425c0c9d1118e 0xdfc2da846b01aa 0x18c431f85ed168a 0x373e4e88a6281ab)))))) (q (q (q (q (q (w 0x207c40d8bb91051 0x274408084a09ba3 0x31c26f2c7271baf 0x248c46287b907ea) (w 0x10243da4df59772 0x1e0c5c9833e8813 0xc2431e86310dc2 0x1c945e18ada8f6b)) (q (w 0x27441d5863f147a 0x18fc2538d4c9727 0x206c4e888e50202 0x26743da4bc391ce) (w 0x1ed64e888bd145e 0x2e446a6c1011a99 0x2e464e8863f0612 0x1ed45c88d4d102d))) (q (q (w 0x1eba3dac9d10c7e 0x37ee4858b919206 0x24423dac9d10f6a 0x8746fa8885143e) (w 0xf6c54c85a31492 0x12fc0028d3b1b9a 0x102c20d843301aa 0x2f0c3da852d1a82)) (q (w 0x17b42538d81162e 0x190431e86310c7e 0x3564e8861b0c32 0x1f5c6e387651041) (w 0x27123b2c8871246 0x34ee4fb87b593a2 0x8964e88765044a 0x207c4428cef0fa9)))) (q (q (q (w 0x1842112c9d1044a 0x10cc2da84bf0fd6 0x2c5c31f85ed1a82 0x1864318863d1b02) (w 0x129c06a8145044a 0x35630c84090982 0x8746fa8bdf1175 0x10cc25f83db0b46)) (q (w 0x129c5e18d410816 0x10246c08b170c7e 0x17b44e886310c7a 0x372c01845b58c32) (w 0x92410e8d451b6a 0xd4416082248fd7 0x1b243f58329183a 0x15e42d182451492))) (q (q (w 0x129c06a85b50d92 0x18f420484c10c82 0x132a06ac6190c62 0x246c3e083ab074e) (w 0x24ac418895311ee 0x274430c84a701aa 0x223c50f894281ab 0xc246dc422593a2)) (q (w 0x27445c98b54874f 0x16d65f589148af3 0x375a3f5c3f30af1 0x1cd423387250816) (w 0x18fc09e84e5014e 0x3534472472593a2 0x274431f88e71036 0x2bfe57f87b0962f))))) (q (q (q (q (w 0x248c6e388210202 0x15e25aac9251216 0x129c2da84a719fe 0xfcc39245b593a2) (w 0x16d44148913129a 0x17b42538b1716aa 0x1fac4ac45b58c32 0x24ac4a988f71236)) (q (w 0x17b425380d50b6a 0xfd42bc40d58c32 0x22842f684a70f4a 0x228c30c88ab113a) (w 0x1cb206ac61b01aa 0x20845af81011c22 0x242c47389231b8e 0x308a2bcc619094e))) (q (q (w 0x15e406a846f094e 0x132c51f84e28af3 0x11bc25387a51146 0x186445588a10756) (w 0x15e430d80d5113a 0x2d346d640d593a2 0xcd4327457993a2 0x25ca392c57f0b6b)) (q (w 0x1cb64e88de1015a 0x12fa3f5c5011ac9 0x2da24b9c36306ca 0x102c5844b1793a2) (w 0x2d562058bb8969b 0x1e9a5afc8f7168a 0x274445b88bd1206 0x355439384d09207)))) (q (q (q (w 0x22e45148be296d3 0x2e4e4e88b2d134a 0x1dc2358c9d10d61 0x10b41f783f118f2) (w 0x2cdc3c586eb1452 0x27443178b2d098e 0x14bc2b888249787 0x2f7e2be85a50b46)) (q (w 0x2ef25f1c9d11d15 0x129c5c84bbd93a2 0x367a5c8c90b11ca 0x22e45148beb8542) (w 0x1e7a6a0c9d1165a 0x37944e7479f87ae 0x35964e88e889a9b 0x367e1eb83db16d9))) (q (q (w 0x206c41084a71ac9 0x4043474dcb977a 0x26446c4468f93a2 0x153c12482470696) (w 0x15f432a83db0f3e 0x1c048811a8697 0x26460db86b08237 0x372c5c8c9d11721)) (q (w 0x184408d89e89b97 0x17b4219843d0b8a 0xc4407b857893d3 0x29042f98b4e81ef) (w 0x15e64e883f31342 0x17ce15881770539 0x37964e8834711cd 0x13422dac5810b69)))))))) (q (q (q (q (q (q (q (w 0x2b82433c55d10ce 0x28243624ae19be6 0x266a6f9c6870d8b 0x287c409499b815a) (w 0x37d64e888271082 0x194c1638ae31a49 0x37f64e8878a95c7 0x382e4ac892b07e6)) (q (w 0x245261acc351249 0x2db2708c8e507e6 0xb146844e178caa 0x30745108d891a13) (w 0xeac5884e1f828a 0x2d565aa8b649623 0x1f7a3b3c37d0ecd 0x27dc49189511656))) (q (q (w 0x2cae4e889c51772 0x27444858d071349 0x24946b98bb29c53 0x2dc42d34e2b917a) (w 0x2b44e3438f871e 0x305c4e0839a96e3 0x20ac5a988269383 0x46c1354c17905e)) (q (w 0x44cd87d49c5f 0x1d542e68b629c6b 0xeac5968a411772 0x2c544184b6393a2) (w 0x2c5647b880b12a6 0x20bc44a80f517c1 0x38fe4e887e31012 0x32c25afcb5f12a5)))) (q (q (q (w 0x37ac6914cb18afe 0x228445987ef102a 0x1fd45da881a9a47 0x200c5da88289c83) (w 0x274424f8e410756 0x1fd4655881a9c8f 0x21e615088789ca3 0x1e8a729cb8b0c4d)) (q (w 0x21f272dc7b702f6 0x2dc272ec8c30d62 0x1f8441588911c9e 0xeac58b4b7193a2) (w 0x39ae3d288a31c9f 0x39e613281c30f29 0x32c419b8e6705f6 0x22c2744c11d0256))) (q (q (w 0x2f6c62a4ab99572 0x239c03f8c2297b7 0x2b0c07d84d098ab 0x11f4240872b07de) (w 0x2cdc6ab878b1772 0x29c25c4e8b93a2 0x1e44531840b0e0e 0x248c41083ab1772)) (q (w 0x284a25cc9d111ce 0x8cc23e848107f6 0x2cdc3c58313062a 0x22043d58b93170a) (w 0x233c41f88f51036 0x1e6a509c9d111d2 0x3a2a748c8291c9e 0x1e743dc87bf0f66))))) (q (q (q (q (w 0x13423d9ca131d22 0x290c05c85d91c86 0x11bc4bb822f0466 0x12e45c28b2d14c6) (w 0x20843d88887145e 0x235442488e71246 0x240c3d98929123a 0xbe2119c9d1088a)) (q (w 0x12e619b82fb1cf2 0x2f0a3d9c47d1811 0x55c5d049039726 0x284e19b810d0216) (w 0x8ce4e882331635 0x2ee41f5840b16b1 0x2b0a531c9d10756 0x102c23d4b1b88fa))) (q (q (w 0x11ee4e8846708d6 0x17b42d4823311cd 0x30265dc892296b3 0x2d6460485a90465) (w 0x17b44e58b650816 0x8ce25384f301aa 0x129c44e8e6b1155 0x1c46644b599b96)) (q (w 0x8fc004800f001a 0x12fc1b5879f0486 0x15fc5ac83370eea 0x3542f684f31396) (w 0x2e92664c2330ca2 0x30dc5e1847f03d2 0xe244a989310fbe 0x1e2c3d48bb91452)))) (q (q (q (w 0x2f0e4e88b2d134a 0x102c584853f0d61 0x11bc1c48c37168a 0x2cb44d2878b1452) (w 0x23dc47788ed1102 0x274447388e9119e 0x32bc128839e8a7f 0x1e3c5a285cb0cd6)) (q (w 0x24844438c090816 0x274427985ed117a 0x89402380149813 0x2fe44298931111e) (w 0x37445dc8b090942 0x2d7c5a28c790816 0x290c51486e108de 0x2cb44ce89a50f52))) (q (q (w 0x29c23d47a993a2 0x11bc4628e610756 0x14fc60489a50f52 0x1cf42f885ed0b52) (w 0x34dc3e8453f93a2 0x1ea64e888b71102 0x127233fc9d10cfd 0x172c076811b0296)) (q (w 0x11bc205830109a2 0x26945e1897d1486 0x16142f685a9165a 0x8944e8821d09e6) (w 0x89610e87a90cfe 0x8944618a1f10f9 0x192400085a3043a 0x19442f884a70a7e)))))) (q (q (q (q (q (w 0xf5c1e089730eea 0x2d6425f83dd07b6 0x13cc4e584c10466 0x332439e80d50bda) (w 0x2e4084422593a2 0x211c5fc81410166 0x5ec4e2866f103e 0x274442288d3022e)) (q (w 0x8961128b9087bb 0x1e7c25f84f31395 0x3542f682450afe 0x272c5aa453f8caa) (w 0x129c44e88ab09e6 0x1dd66e580d50bda 0x2854250824d040d 0x292459687911486))) (q (q (w 0xf5c1ed838f043a 0x2d942058973097e 0xccc19184f31396 0x3542f684a70eea) (w 0x1304112853f0caa 0x27f4607424d93a2 0x227445583ab1146 0x33bc3e8438f93a2)) (q (w 0x14fe4e8881b1102 0x1ee23bac9d119f1 0x11bc1fa80a714c6 0x3a444d2878b17f2) (w 0x27443c887070eea 0x352425385ed0a7e 0x13041268dcb071e 0x37ec4724225844a)))) (q (q (q (w 0x8964e884a7044a 0x1512126c3f31299 0xe3e47b88ef1716 0x275c085815705ed) (w 0x1f445e88b78908f 0x239c45b88f11102 0xeac12649fd93a2 0x9364e883eb07d2)) (q (w 0x211a531cc351255 0x33ec3eb4847821a 0x221c4928caf1042 0x1f825acc9d1117a) (w 0x2744448882b0d56 0x10e406284968d57 0x228a236c02b08da 0x127c3948a69175e))) (q (q (w 0x22c445483ab0a32 0x227445588b3115a 0x29e2394c9d1094e 0x2cac6f24b5f858a) (w 0x12e41328b0716be 0x1cd425080ed05f2 0xccc596899d1486 0x82a595c9d10646)) (q (w 0x1ac44474b799b7e 0x6b45bc8bb91286 0x285425080ed167a 0x1cf459687911486) (w 0xdac11983231656 0x372c2538729097e 0x106c20582250982 0x3542f689cb16ca))))) (q (q (q (q (w 0x242a119c9d109e6 0x244c48a89190af2 0x129c11988e51236 0x73c0ab4233844a) (w 0x2c8c61b8c228e53 0x2cb44ce8a290ec2 0x23dc5c588f111da 0x274447388e9119e)) (q (w 0x2d142dd8ae09657 0xfcc3c44b798bda 0x249458b87ba9717 0x20a258bc3ab16c6) (w 0x2c5c491894d1716 0x12fc1e08b2b1c16 0x3542f684f31396 0x16a411282330be2))) (q (q (w 0x146c61b4b17894e 0x2cb44d08b4f1452 0xfcc2ae890d11a6 0x12fc48583c113a2) (w 0x17b44e585a9094e 0x246c47285f101aa 0x244411289151226 0x8962798233162e)) (q (w 0x1be434b8e1516fd 0x26941f7847d13e6 0x216440a88b90f16 0x27143c789f70e92) (w 0x16a4253887b055a 0x229444e88370a76 0x226445988b11136 0x372c11288a91146)))) (q (q (q (w 0x1334717423393a2 0x10cc21e84390b8a 0x9143cf84bf12e6 0x3542f682330caa) (w 0x2052119c2250b02 0xfcc266c8b30f12 0x227411988ad1146 0x13a461042339b96)) (q (w 0xdc41bf8515000a 0x30545a2846b15ae 0x1d244518973114e 0x5ec14e80a70afa) (w 0x19ac44c82ad1152 0x17b406a82250f1e 0x372c45988b10e7a 0x2ae256bc9d10466))) (q (q (w 0x129c43d8ad70002 0x1d8a55ccdcb0466 0x2ae4456822b07e6 0x22c444c88a31152) (w 0x372c44e82330e7a 0x2dec3e64ab993a2 0x2d1440a800115af 0x228c2f684330872)) (q (w 0x8844214b1790f6 0x26843b1896908fa 0xf6c70b88ad07e6 0x2c5c25f83c107ae) (w 0x1d843bb874910b2 0x26743c7866f13ee 0x228c454887b138a 0x8cc39e8ab912e6))))))) (q (q (q (q (q (q (w 0x229444d88b31162 0x129c4538837113a 0x8ce4e882251b96 0xd0410e8301198d) (w 0x27441568b850ec7 0xf6c1e88a389087 0x327c20485a492d3 0x1e541218ced030a)) (q (w 0x224255cc581175a 0x2c5e4ab88c71086 0x28bc5a98b610535 0x2202595c921110e) (w 0x22da421cb511086 0x27dc595884316a2 0x19ac4ce86e1138a 0x210e4e8878f0e92))) (q (q (w 0x210c47a8b511251 0x26744fb86e1162e 0x331a421c9d1138a 0x2ae44218b070646) (w 0x94413282690c6e 0x10e42e284e9168a 0x1fac219843d1396 0xcdc4b98969097e)) (q (w 0x17b425381d10b02 0x8cc11284c101aa 0xbfc09182f68fd7 0x5ec128820b035a) (w 0x210e4a288911b22 0x2d1257bc2ad15ed 0xaea58bc4330872 0x36241a082a11a86)))) (q (q (q (w 0xc04192812b1cba 0x128466780ed05f2 0x2d14205841b0b7e 0x2cb452185ed094e) (w 0x4ae4e8899d0dc2 0x145c2d0821d1709 0x274472e82ad1126 0x225c59b88869127)) (q (w 0x224c4d289289657 0x129c095846f1656 0x4ae4e886390afa 0x82c35782510ce5) (w 0x6b40ea812a8ce7 0x2bac6cf855515ce 0x12fc1eb83db07a2 0x25cc11984c1162e))) (q (q (w 0x8943f5873d0afa 0x4ae4e885ed01aa 0xa640bd86cb104d 0x27443c7866b168e) (w 0x1f2c63989a48d5f 0x274415d86af110e 0x21f454d8abe9127 0x1e3c33588931186)) (q (w 0x1714128889393a2 0x367c25f8433087a 0x1cf409586370002 0x8944b987eb094e) (w 0x4ae4e885ed01aa 0x2cf4204854b1c2d 0x17141328af5023a 0x12fc219843d1396))))) (q (q (q (q (w 0x195436a8d9f0002 0x130409583330646 0x8944b987eb0466 0x351a095c5ed01aa) (w 0xbe417f83250a9a 0x102c2a68b648813 0x3b409184a105ee 0x10264e884a70812)) (q (w 0xa646ea80c11085 0x1e4450a878f0cd6 0x4a407340c193a2 0xd406082a11a86) (w 0x72c59f8db71bce 0x2d142df855703aa 0xd613282510bda 0x3754490858d1289))) (q (q (w 0x11bc39e8299073e 0x26844ab40c193a2 0x32bc60282ad0253 0x19ac01a846f0182) (w 0x1cf412888930f1e 0x221a01ac9d1094e 0xe7e440889116a2 0x290c32780350811)) (q (w 0x27144fb839f165a 0x129c32b85ed162e 0xc4c712403593a2 0x37944498e0b010e) (w 0x27144fb8b2d1452 0x18ac705440993a2 0x21c590827304ea 0x1536023835b02a2)))) (q (q (q (w 0x27444ce86e11385 0x21d455fc2ad1087 0x305c43b80fb0a9a 0x10246f3846b06e2) (w 0x57c1ad80470026 0x102c20d849f0942 0x14ec2f685a9168a 0x2cb45148a430e7a)) (q (w 0xe7c3c787490cd6 0x27440d689c513ee 0x11c00980868813 0x127c250815f06b6) (w 0x9d42e2840b0836 0x27442f685a90b9a 0x23d4094892884eb 0x25dc13a80c08253))) (q (q (w 0x10242378129055a 0x155427481d505e2 0xe7c01a864b1736 0x2cb452185ed094e) (w 0x1e3c33589c513ee 0x3064288403593a2 0x397428c817b035a 0x231c46188cb10fa)) (q (w 0x1cf43c78749006a 0xf041ed83d113a2 0x13046e58b17097e 0x35411289730466) (w 0xd63f5812b0bda 0xd7404583ad15d9 0x211c25084a30026 0xc0418982f901da)))))) (q (q (q (q (q (w 0x274412881510b52 0x1f3a060c2bb0682 0x21f445e88171336 0x1b8470580c1118e) (w 0x267462a88931486 0x193400089d1165a 0x372c253873d006a 0x3543f582330982)) (q (w 0x38201ac9d10256 0x125c4ed802108b2 0x102c5a285c508da 0x47409088470942) (w 0xccc25382f901da 0x27442f68b170646 0x125c7138b5e8183 0x6b42df8795168a))) (q (q (w 0x2c5c5cd8aeb0aaa 0x9941e883db0bda 0x4a64b0867e8243 0x1cf413ac6ab068e) (w 0x27444e289f70cde 0x19fc5d8894a85e3 0x1e3c335829902f6 0x28cc44643ad93a2)) (q (w 0x1e8c44a8891110e 0x245f280ed075a 0xd4c15082c5043a 0xbc40a284d3018a) (w 0x9944eb81210c6a 0x1d8450a80c104a2 0x2cb44ce87911486 0xc8c5ee85ed094e)))) (q (q (q (w 0x12fc4e8873d0666 0x8940958973162e 0x130411980350bda 0x9d201ac7eb01aa) (w 0x129c4e2866f13ee 0xd44e880010e7a 0x12fa01ac7eb0256 0xd4060c36b06da)) (q (w 0x48619a8a20806b 0x290c1038acd0941 0x27443178b2d0d6a 0x8ce5a888ac8257) (w 0x193c2aa820d0f3e 0xf441ed84a70b02 0x155410e8ddc841b 0xf441ed857d0f3e))) (q (q (w 0x83439e817b0466 0x228c44e85ed094e 0x8ca106c9d11152 0x1ad439a820d0ca2) (w 0x21ec451862f133a 0xd46e584a7113a 0x3541128b17097e 0x8364e885ed12e6)) (q (w 0x16742aa852f1821 0xf5c06a857d0f3e 0x12fc4b483d107b6 0x23c46df8e0284eb) (w 0x28a442d42f193a2 0x382c59689d11486 0x155c0d68e5d05e2 0x2de420585cd0b6e))))) (q (q (q (q (w 0x27442f68b4515c2 0x25140bd8890875b 0x12446118b5887af 0x129c1d6840988de) (w 0x2b821d6c9d10e7a 0x10242f68b450b6e 0x129c1d6864b15ce 0xd413a89d10e7a)) (q (w 0x8344b483d107b6 0x25cc06a8b17097e 0x224213ac2250bda 0x1cf21d6c9450d62) (w 0xeb411589d10256 0x2d1420585bf1cba 0x27440d6873d0bda 0x8ac51b8b508257))) (q (q (w 0x10261d68e5d16b2 0x4ac237849113fa 0x27440d6873d094e 0x18d43288ae70aaa) (w 0x8344b482750c72 0x12fc1e883db006a 0x25cc06a8225162e 0x2b8c004412b8bda)) (q (w 0xbe40ab81cb023a 0x2de420d85e105ee 0x2fec3298b4515c2 0xccc1918bdd0bda) (w 0x9d6611892482af 0x4a613a8c230251 0x2fec524815708de 0x194c2da820d0666)))) (q (q (q (w 0xd426084a70256 0x17b406a822512e6 0xaa45e4412b8182 0x30dc2ad86910b46) (w 0xfc41898315115a 0x28a45a883ed07de 0x26943c589030dd6 0x355c3178b2d13ee)) (q (w 0x21ec44c88a3102a 0x2274452889b1166 0x38620abc9d1106e 0x9a47448d891182) (w 0x272c56085c515f2 0x2fdc219843f087a 0x17b40e88969097e 0x83632686370182))) (q (q (w 0x350419e80ad18b1 0x206c3d487d10c5e 0x23dc45b88811b7e 0x36ca13ac9d111ce) (w 0x10cc21e8ac115f2 0x1e7c10e8b5c887f 0xf6c1e88555035a 0x9944c3445993a2)) (q (w 0x10fc22c84be88db 0x2bac1ed824a88b3 0x19245698bf712d6 0x834000873d08b2) (w 0x55c06089730982 0x35409586370c92 0x14ec01a85f10bda 0x129c2d48dcb044a))))))))) (q (q (q (q (q (q (q (q (w 0x10f4570424b93a2 0x25cc25f8bf708b3 0x2b7c50144978182 0xeb43ba822b13f2) (w 0xbc213ac2751cba 0x6b472e82750812 0x25a42a980010e7a 0x92c24b83db07a2)) (q (w 0x372c2d484a702ae 0x89401a85f10a76 0x4ac32486370bda 0x2fdc4f4415793a2) (w 0x3544b98035097e 0x92e09586370182 0x1e7c12286b10e79 0x154c0d6823313a2))) (q (q (w 0x1cd412583db07a2 0x22a443d88a3133a 0x8946e584a7113a 0x55c09586490c6e) (w 0x388c6c4423393a2 0x2b9c575834b0492 0x92e1ed83d10f3e 0x4765f2811d0d91)) (q (w 0x10f44e58ac11ce5 0x92e12584bf0866 0xf6c56082491cf5 0x2fdc4b5845117fa) (w 0x3042f6811d0496 0xc8c32686490c6e 0x36247338ae28183 0x11bc57085e11a5a)))) (q (q (q (w 0x2b9c575873d0252 0x125c1ed83d112d2 0x19340ab82330182 0x129c09586370c92) (w 0x8944b980350982 0xd64e885ed01aa 0x367c43689f91229 0x129c58b84bf12d2)) (q (w 0x372c45088e5121e 0x17b411289731176 0x2ae2094c0351216 0x21a43ea412b83a2) (w 0x944132812b0002 0x12fc219843d0b8a 0x25cc442890f1b3e 0x315a095c9d10c9a))) (q (q (w 0x21b410e8af703a2 0x2d444fc8bb30e72 0x4ac48a83f30a32 0x4a4324864d103e) (w 0x22ec156890b1222 0x89406a85ed094e 0x22146e588a111ca 0x2702094c0351232)) (q (w 0x16d436a886d02f6 0x21a2095c9110666 0x2d7c1a787d50542 0x94413287950492) (w 0x12fc219843d0b8a 0x22144878d9f023a 0x27444b983230666 0x366c10e8a02823b))))) (q (q (q (q (w 0x245428c8e350646 0x242c488812b023a 0x17b42538129103e 0x239411284c101aa) (w 0x24644428dcb1142 0x19cc40f411d806a 0x155443681ad02f6 0x12fc1ed83d112d2)) (q (w 0xab44b98911162e 0x89406a85ed1176 0x24644428dcb1142 0x18d431c8637006a) (w 0x1442094c9d1023a 0x21b40d6817b11b2 0xf6c1e889690aaa 0x2c5c28c84e9097e))) (q (q (w 0x25cc48a8b9b1222 0x18dc31a81290caa 0x3542f68919023a 0x372c450890f044a) (w 0x21b208ec035110a 0x4a6450896907ba 0x125c21f820d0001 0x12fc5fb8b170c6e)) (q (w 0x17b44b989110252 0x243c11284c101aa 0x22146e588a111ca 0x1b52094c11d006a) (w 0x242c4cd89150182 0xccc6a4881f0faa 0x129c442811d0252 0x89426080d50bda)))) (q (q (q (w 0x372c01a88a111ca 0x274450c8142806b 0x1fc434288c48183 0x4763b1834481ab) (w 0x2082094c9d11609 0x248c49287b10926 0x23d2095c90b0ff6 0x27443bc41439a2e)) (q (w 0x4fe4e8813e82af 0x139a106c9d10895 0x2744271422593a2 0x5064e881408467) (w 0x1282125c9d10945 0x2744272427593a2 0xd2e4e884e085e3 0x11321e8c9d1089d))) (q (q (w 0x274425243dd93a2 0x10f64e889d48813 0xfa21f3c9d107cd 0x27441f543e993a2) (w 0x10fe4e8898487d7 0x2c0a225c9d11499 0x27444c9444d93a2 0x124e4e88b46889f)) (q (w 0x18ba24bc9d112ed 0x27443c7449f93a2 0x128e4e88b2c8943 0x2d0a252c9d10f21) (w 0x274459344bf93a2 0x13864e889a68983 0x26ba271c9d1169d 0x274460644e593a2)))))) (q (q (q (q (q (w 0x15364e88b6689cf 0x26522abc9d11a6d 0x27445f045b593a2 0x19ce4e889fe8c5f) (w 0x370a355c9d11675 0x27446e9473d93a2 0x1de64e88daa8ec7 0x36b239fc9d10e7d)) (q (w 0x27445c2478b93a2 0x1d664e887588f1f 0x21ca3c8c9d11505 0x274442f479f93a2) (w 0x1fae4e88e308f53 0x2e2242dc9d112f9 0x274470e485f93a2 0x21ce4e88cda90db))) (q (q (w 0x287a223c9d1088d 0x2744734487593a2 0x224e4e88e6090ef 0x220a460c9d119c9) (w 0x2744185488393a2 0xd1e4e883468617 0x212a183c9d1060d 0x2744434484b93a2)) (q (w 0x23664e88e6c90d3 0x279233cc9d10cf1 0x2744457490393a2 0x20e64e88838915f) (w 0x253a4b4c9d11481 0x27444e3494f93a2 0x132e4e884ca92ef 0x1bf24bec9d118c9)))) (q (q (q (w 0x274459a46fd93a2 0x261e4e88b94930b 0x1e124c9c9d113f5 0x2744356478593a2) (w 0x16364e8858c8d5b 0x322a4cac9d11661 0x368c34d499d93a2 0x2fd43da49a58c92)) (q (w 0x26be39587b4934f 0x31844e0c52f18b9 0x27160b2852f058e 0x2be057881d1025) (w 0x15d23b1c76310f5 0x234050481d848e 0x2be2050c4430b8e 0x30c61d44438bbe))) (q (q (w 0x9c00e83a28b8f 0x272e2f489cc938f 0x227445586850fdd 0x1c410c49cd9142) (w 0x2fb24e8c18900ae 0x85a4eac2c70582 0x193a4edcced1c1e 0x103c72049e58bd6)) (q (w 0x27a647188f711ca 0x133e1d584cf1201 0x27e6366866f1bd1 0xfa24fdc023176d) (w 0x120c37c49fd973e 0xa24166448388fe 0x184429686b893ff 0xbc235cc6510c2a))))) (q (q (q (q (w 0x286a50cc3ef0956 0x11c3334a1f948a 0x288617883e70dde 0x892519c57f1911) (w 0xfcc520c96f0e6a 0x2245404a4d9bd2 0x6446624a83884e 0x81c0408045002e)) (q (w 0x1ad46f481410412 0x14a200bc2771372 0x5c1a14529832e 0xd2a00bc6eb068a) (w 0x2ae623b87b513ee 0x2b36318864106a9 0x128a56fc9b9093d 0x2c6b64ae39452))) (q (q (w 0x2bb619b8c8695cf 0x81a503ca070495 0x63c5bf4af5845a 0xf9a581c3450682) (w 0x173c46647058e0a 0x2c5e30e8c6c960b 0x397a381c70307cd 0x211e326863f108e)) (q (w 0x1914297860b0b49 0x12544ba460b8c92 0x2c9e27589509643 0x35e2393c7270811) (w 0x28ca596c00d0012 0x36da598c23f1996 0x301a59ac2cb0586 0x1e3c3df4b3b99ea)))) (q (q (q (w 0xaec54d4b3f8f4e 0x2a6e12c829e8577 0x10742f58bc50839 0xf9c5228d54883b) (w 0x40439389ce948b 0x2d0e7008bd88e4f 0x2b24454887510f5 0xb9650582e49593)) (q (w 0x221c3eb8a590e59 0xf3c5b7472d917a 0x8fc6c343cf8a9e 0x1db42504a0b8afe) (w 0x14d25a7c5af168f 0x301445b4535834a 0x23946a6889c96b3 0x3de25880f696bb))) (q (q (w 0x130242fc4b110bd 0x18fc6784b5f817a 0x133c1f34b618c9a 0x2d8e66c84a2899f) (w 0x18fc146827f0b89 0x71c74b427f8c8a 0x18ba5b3c6490c7e 0x2e3424f462f81ea)) (q (w 0xcdc64a8bca96f3 0x2b9657284a4970b 0x8ca5c4cc1d19c1 0xb142694b8b895a) (w 0x207c6868828971b 0x206c40a88211056 0xc8c59e4b918fce 0xc8411e8cc6972b))))))) (q (q (q (q (q (q (w 0xb041bd4b9b8386 0x18344ff861486f7 0x2e7e3ab84a493ff 0x1e1e2ae8e010f0d) (w 0x268e11589a31385 0x198a5d6c09904d9 0xa741898bb18106 0x1bac36783410532)) (q (w 0x2d0c24f82350462 0xa741398bb09767 0x1bac36783410532 0x2d0c24f82350462) (w 0x198e1398662976f 0x2f0e0e885810239 0x138a5e2c61d1a06 0x6543a74bc98a32))) (q (q (w 0xa461488e128e9f 0x262a5e8c7090f69 0x168c2ce821d0a2e 0x2b961d58ae49317) (w 0x5046f480b901dd 0xbe442a82f681df 0x2f66199834e90ab 0x216a439c17b10e5)) (q (w 0x24e442a4be18602 0x190c325857d1a32 0x215613281690c36 0xcdc10b8ae700e1) (w 0x2b9e6e7881e9273 0x18b25fac2bf1475 0xcd46844bfd95c6 0xece1e183b29813)))) (q (q (q (w 0x303623884750df1 0xd44607c1a11169 0x12ec6fe4c1186a6 0x2ff61848bfc982b) (w 0x368260bc5cf0d55 0x2e7c2a44c198b02 0x22c415688988a93 0x245408088ac9877)) (q (w 0x221c517829a98ab 0x1d5c531854698af 0x7ac0f88a5f094a 0x190c3198163035a) (w 0x2d7a62cc9230bd2 0x5143fd882101e6 0xacc51783510fae 0x24a432386330542))) (q (q (w 0x13ac4904b5f910e 0x18ec0b48c0698bb 0x87433f4c618c8e 0x1e3c443467f90de) (w 0x22f410e85e91252 0x3182632c67f047a 0x318663281f303d6 0x24ac2e783090f0d)) (q (w 0x242a636c9271252 0x17ac44388fb1c42 0x128c62e876b18da 0x31944938c611146) (w 0x8fc11e8925117a 0x22f233fc9230cfe 0x1d6443586c7173a 0x13ac12c891d11aa))))) (q (q (q (q (w 0x180c1a746c7836e 0x21ac49288bd0b3e 0x292465081ad0eb2 0x190c319892b0d8e) (w 0x17c444382590c8e 0x34ca301c92109d6 0x7c4650886f173e 0x248427586030ab6)) (q (w 0x180e323864302c6 0x1dac2d785cf1255 0x128c494825918ba 0x221c491867f0c06) (w 0x9643cf886e8c07 0xc040f688871942 0x190c49181630c06 0x21ba301c67f0c8e))) (q (q (w 0x6b40e186c78d62 0x21bc26a88e6973b 0x248447d8b9d1942 0x190c0b185eb110e) (w 0x7ec53844d58c8e 0x3a6460385170a32 0x1d2c44385a902d2 0x190c319886f094a)) (q (w 0x228c26a89290c8e 0x248431d867f0c06 0x190c0b18ca11246 0x1512538c67f0c8e) (w 0x248452f84eb14c6 0x6b40f884a30eaa 0x180c45184d514e2 0x190c319892302c6)))) (q (q (q (w 0x112452844d58cfe 0x33a40ae81770be6 0x22bc50486cf08e6 0x127c27183c30e96) (w 0x31642528b5f0946 0x7b436381c31146 0x212446a81dd035a 0x23ec4438929123a)) (q (w 0x25e449189210bda 0x112626a89270bd2 0x12943a589ef11cd 0x58c2248ca110de) (w 0x221c33f86470c86 0x25e449085ed11f6 0x24ac26a89270bd2 0xa6443c88bc8893))) (q (q (w 0x18ec17b825113b2 0x264445144738c8e 0x5ec24f86cf08e6 0x7ec0f88ca110de) (w 0x221c224892514be 0x249c2f489291242 0x18cc491816309aa 0x112633f86470c86)) (q (w 0x11ce150834f145d 0x81225fc259097d 0x37ac31742058456 0xd7c2a188da89ab) (w 0x386c0a0435f86b6 0x2e415182a9060a 0x373c5a1885b1372 0x80419c4603893e)))))) (q (q (q (q (q (w 0x18be38185928673 0x2652047c08f0dfd 0xdc073467f815a 0xaac056843e806f) (w 0x85c0cc89ba8d8f 0x1bfe0e883370b02 0x113a381c05916e5 0x194c4f2444f87e6)) (q (w 0x21e62be85a290df 0x22be4958a1b11ed 0x236e11b8b871aa9 0x1ea247dc4eb169d) (w 0x258c103497987e6 0x23b41f288e293cb 0x238e47288f311de 0x1b6a4f7ca551241))) (q (q (w 0x20c2502c343140a 0x20a440d882b175e 0x219630e886494ab 0xd0a538c0651225) (w 0x1b842c888c706c2 0xd86345896f14d2 0x2d3e4ac822b1199 0x28125afcd351041)) (q (w 0x20c440f8a058456 0x2e1e4158821102e 0x239c45b8a0511c9 0x2e1a502c8f111ee) (w 0x205c3f38831062e 0x2e766b98924970f 0x2aa420f4b9f99fe 0x3166324863f03aa)))) (q (q (q (w 0x33fa60cc1d11831 0x256262ec3ed0b46 0x318617888f707e6 0x168c4d64c658c56) (w 0x31b6324863707da 0x29a43b689a912a9 0x393a4d4c4a50942 0x12b42234c73895a)) (q (w 0xe2e1c58528888f 0x14a623c80b107a1 0x2b2a643ccff0f51 0x16ac36d4c8994d6) (w 0x290c51482e31bae 0x273c08086871412 0x12b435545ab895a 0x1f9c42f88309917))) (q (q (w 0x1b8c4b78141103e 0x217c3434cc58dc2 0x1fc445d88cd0282 0x217e6628341102e) (w 0x231446188fb1191 0x23ee2bf85a49193 0x28aa662c4770465 0x14bc47d4a2b8bd6)) (q (w 0x302e2828c0a91f7 0x2c5a576c61d15d9 0x194c4e54b17866e 0x21562bf88549397) (w 0x32f2432c1cb10c9 0x19543924cbd866a 0x332619a8e1e8e4b 0x182a4e2c6551389))))) (q (q (q (q (w 0x19344d2460b8c6e 0xdee329837a934b 0x12e2634c63118d1 0xd8c3b344b98c36) (w 0x2c860b38b208ecf 0x2a724d5c2c71355 0xcdc6934a9d8caa 0x333e1b18d9e9997)) (q (w 0x276a5efc65117bd 0xcd44ea49db8afe 0x6fe0a781be93ab 0x1d3a08dc0990235) (w 0x15fc6af474f89f6 0x2f6e19b8bda99b3 0x37f2541c35d1505 0x5345814cdb87ea))) (q (q (w 0x2f0e30e8bc29607 0x30ca3b2c7651215 0x1642a94c338ca6 0x71c2bf85711466) (w 0xcdc2c0821699cb 0x17a41bd4ce983a2 0x31a631c8c6886f7 0x36523b3c3670ecd)) (q (w 0x58c4d54cef8c8e 0x333e1b58cce9357 0x26a25edc61b17b5 0xafc00449a98be2) (w 0x11dc0ab4009858a 0x287e50f8de899e3 0x30424dac9b51025 0x330a67ccc1d028a)))) (q (q (q (w 0x1a144a84cc3861e 0x257c40489191b1e 0xfa464e88f88d0b 0x2ad41a944cf899e) (w 0x1c141254c9d847a 0x9c46b4800c8e0b 0x33ee207865a84e3 0x2442684c81f105e)) (q (w 0x3dc3f34ad595aa 0x1ebc56a89149a1b 0x192413848f991f2 0x370450642718c7e) (w 0x371c0808a44941b 0xeac4504ad59216 0x138453f8c229a2f 0x34664e6881494ff))) (q (q (w 0x22f445b84df01a9 0x1dc431540d59176 0x11fc580831104a6 0x1fe444283ef090a) (w 0xe2446988e50faa 0x200c5b487f488ff 0x8cc23f86c50622 0x28a439a8daf05e2)) (q (w 0x1a1c4b787651486 0x370453585a90e7a 0x137e535847f9a32 0x37241d58e9b0e09) (w 0x207c4108829102a 0x137e53584df1036 0x282382cc6f105d 0x28627984190bbe)))))))) (q (q (q (q (q (q (w 0xc5c3b2c2ab16f1 0x28440e4b699026 0x27046a2882517be 0x2d44178882b07da) (w 0x2da440b89cb0c92 0x20c4382881b095e 0x1f9c2f68637006a 0x34ec3e2881f1042)) (q (w 0x20844188b3708de 0x2abc37f40a1903e 0x152c67b49c19a26 0x2dcc2aa4aaf8b3e) (w 0x71c672823f0b46 0x1b143714b698ae2 0x2df2362c3091806 0x344a371c3091be6))) (q (q (w 0x2dba5bec64d18b2 0x369c10b4c038af6 0x168c594859c98df 0xf3e1e9856f079e) (w 0x23944738c8b11ed 0x197c62c826a9917 0x2dbc326857b03e2 0x2bc408d864906d2)) (q (w 0x18fc2f6843106ca 0x208438288308af7 0x82a382c7c5103e 0x1aac35a84ad19ce) (w 0x2b44424ce5893e 0x2b444b4d198faa 0x34646728d278fca 0x33960d6870517f2)))) (q (q (q (w 0x18fc32f8aa919c1 0x156c672864d0c92 0x9c44e08a490002 0x18fc3248b6f0ae2) (w 0xdfc063846899cb 0x3394174865f000a 0x322c66089c10002 0x46c2bd857104e2)) (q (w 0xd943248b6f0ab6 0x30e4578843106d2 0x17b420c85c10b9a 0x2a2444b457b8c7e) (w 0x322e495895f0fca 0x1f5448c8a891109 0xacc4344ce5895a 0x221c696c7d71252))) (q (q (w 0x39a672cb5f19ca 0x84013802d1996 0x331a010c0c508d2 0x192431f869b1446) (w 0xab4249469b839e 0x27c64af889713e2 0x315c4f886db15cd 0x38043c182d70646)) (q (w 0x27c6180849f0d9e 0x18ac511cb151235 0x29c18089f114d6 0xdfc0ac84690d36) (w 0x94432480010042 0x1cac70087830236 0x339464549f18f6a 0x208258ace010eee))))) (q (q (q (q (w 0xfb43bf4c579a5a 0x221a3bfc2f1068e 0x27c458a877f18ae 0x18dc6608e010e6a) (w 0x9441b4836d0c92 0x170422085cd1872 0x2bc408d857b0832 0x18fc2f6843106ca)) (q (w 0x20c43918dae86db 0x444027813a8883 0x7e409a4111822a 0x17b423f80a083f3) (w 0x514090447f8c7e 0x170430284688af7 0x283c729477f8bda 0x239447b84ad04ea))) (q (q (w 0x1f0463887ae93e3 0x205a507c7a50f4e 0x207c40a883118e2 0x2394080889c962b) (w 0x1b1444e4c399036 0x1cf262bc8e511ce 0x219a172cdc105ca 0x22ac45687ef01ea)) (q (w 0x219e44e88a11166 0x37045c08a4b0da5 0x1b4e5358b9110ce 0x2e1c3b183610e79) (w 0x2aa4051813912c6 0xd3c32f800b18b2 0x7ec0fb8c0b03fa 0x14dc1b18b6f0ab6)))) (q (q (q (w 0x192431f863702c6 0x292400085170c9a 0x2484358888683fb 0x28f45348b9886c3) (w 0x18fc5a887350e76 0x2dc429f873b8c92 0x19cc29f4a6986c2 0x19ce67f8c53045a)) (q (w 0x82c0a0849b14ed 0x2c943b486b51372 0x19cc1d2854f0ab6 0x2dc45348b5f0a7e) (w 0x6b40d481a506c2 0x29240fe8d7504e2 0xd4324863f0002 0xbac303851706da))) (q (q (w 0x126c68c41fd8c6e 0x1da44dc81411bd2 0xe942a7855b164a 0x346425687228ce7) (w 0xfcc3398a1f148a 0x22b433f87e08ce7 0x228a3b4c891122a 0x242c44387d70cfe)) (q (w 0x2d7c3b48673143f 0x287e50f88208ce7 0x1cec534c7691055 0x18fc29f8673143e) (w 0x71c65046738c92 0x19ca5b8c271038f 0x2ca46d3467396fa 0x2dc2594c6490c7e)))))) (q (q (q (q (q (w 0x2925b8c64d0c92 0x2962f68e831af6 0x1ec4184810111b5 0x24ac49289eb1146) (w 0x236e410890b11ce 0x1a3e256868f1165 0x228445d82370c05 0x2114469890d110a)) (q (w 0x2e1e39d8c530d1e 0x245445686e3118d 0x1e2447b4b9992b2 0x18fc5cc8b8711ca) (w 0x1cec4154b8799fe 0x236c5c3881b16be 0x39c07480a5028a 0xbac1b686731bce))) (q (q (w 0x17b431f8b7d0c6e 0x67c0d48d7500ae 0x7f45948b7102c6 0x193428b86050c0e) (w 0xbac31f86491ad2 0xf542a741fd8c6e 0xf7e324863f07be 0x192431f8c0f1b4d)) (q (w 0x19ce67f84e08a9f 0x27b450f873b88de 0x18dc2a78b298c2a 0x18fc5be86491ad2) (w 0xfcc3b4454f8bda 0x18dc5944b87935a 0x46c2e54b2996fa 0x37f2607c5ed0836)))) (q (q (q (w 0x45409c8c7194d6 0xd8c1ef8c0f0146 0x14fc50f8b871806 0x182416582c7065a) (w 0x58c6ba81d31652 0x17b45be854f16e2 0xdb401a86490c7e 0xeb2175c63705d6)) (q (w 0xa841638e5d1346 0x19240b18d75035a 0x37e40eb43ad8c7e 0x1d0435a89e48a9f) (w 0x28da304c34f0466 0x29ac3048233043a 0xba417980a30272 0x11442e5854f04d2))) (q (q (w 0xd841d6861508de 0x35d460181ad07be 0x18fc31b85ed02c6 0xdb401a864d0c92) (w 0xeb61758a490002 0x14fc50d8a3f16a1 0x4e45348a6b0a9f 0xd40038e750146)) (q (w 0x303a304c00106da 0xd8c304815f0e76 0xd846108b6f074a 0x7b40e681ef03e2) (w 0x192431f81ad0396 0x287a0afc2711492 0x29ac05087690a9e 0x14c0fd80a30272))))) (q (q (q (q (w 0x2c62c8aa9074a 0x57c32f85590aa2 0xbac00083ad04e2 0xdb401a864d03fa) (w 0xd1a029c63f0c92 0x4e40e6ca6b1a76 0x28c1b08c0307be 0x29240d681cb05e6)) (q (w 0x2df432f8b750002 0x2d94716841b18b2 0x17b40298d470bce 0xd432686490c7e) (w 0x3184495405386da 0x25bc51487350c4e 0x1cf467941fd8d0e 0xeb65b3832c85d7))) (q (q (w 0x42a7cb7d1c59 0x14c2e6854e8c13 0x4e40e683608a9f 0xd40eb8b7505e6) (w 0x38b2179c1ad1492 0xf7c179873b98b2 0x35d41388c0315f2 0x170c32686490c6e)) (q (w 0xdb430480a308a2 0x18fc2f685c10836 0xbce02985cd0a9e 0x14c2e6864d0e75) (w 0x14c0af865e80a7 0x14e2a782f302c6 0x28417889991bd1 0x172c5ba8d5314d6)))) (q (q (q (w 0xfb401780a708be 0xe8c53a80730296 0xe41be861506c2 0x28c4d5836f17ee) (w 0x401a85ed000e 0xdb432f81ad1492 0x2dbc2b882710a5e 0x18fc31b8d69079e)) (q (w 0x25da0afc0530c92 0x1b7c3e4817b015a 0x172a179ca1d0dea 0xf7e2f6841b04d2) (w 0x1d0401786b5148d 0x117c1b086fd00e6 0xdbc5b2803906fa 0x6b41ef82f302be))) (q (q (w 0xdb42f6865f03ae 0xf3c5b7857104e2 0x192431f86371ad2 0xe60298a490002) (w 0x348c0508a4b05c9 0x26ac1968d611cba 0x38b466085e70816 0x15c413880350bda)) (w 0x14c1e78a4916de 0x18fc3248d690c6e 0x41b6800b0146 0x57e01c81d5035a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,14794586003383372562438),(4,8412584594056007590023),(6,1026919682631073931),(7,1026919682631073939),(8,619037424267743180581911101586),(10,136123914217833424300824916365043906568202),(11,1072086299601892661888882589727),(16,2743315646119954792548294016868411288971280519),(21,9076798002144061571207),(24,98967590600794),(25,58829979648079),(26,16309264599),(27,65289410679054060817121415),(28,601709891823529915308190318730),(30,42540184515161372352802955639873798278),(37,1080962878159519856),(41,73451099037214275161219252),(43,8781505959783715618955),(49,1080966169043017775),(50,13651113095330943262770),(57,1425551),(58,1085473625619144864),(61,673516761516104833596112601096),(62,5839052830),(63,1116976276981882958),(67,282270278373146871828672757766),(71,9224227824150619807891),(73,74357129233564151586283658),(74,9224480055968939597971),(80,8966122040747715919902),(82,5071209064982749880622032671178901),(87,14362542103),(96,252231818252902422),(106,1053947876390469663),(119,123623216890473809235402781),(123,75566940618442023553687581),(130,1338782645162543749576811622776838),(132,1825580289944514897476308764278790),(136,66497856892333821424468114),(137,3383607),(141,9076770979995534647443),(142,792357191787861738693599961144),(144,9445602256686251507869),(148,50583642456090),(149,1080992563899138127),(158,37782510941179011878084630),(159,157232243359766),(160,19193389082),(161,136355683147854),(170,1026919682631073959),(171,4464634536726975152184),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,601709891823529915308190318763),(176,99515601338502),(183,194621209362531),(186,17248731222),(192,12470512453119216607250),(193,10847144907794660253702),(195,11678318759),(196,11275657350),(197,11678310534),(221,13355924648406880313355),(222,10994520702001000833034),(223,262473513392659557448776220682),(224,10994736881380184383498),(227,71939757092565777353384104),(228,1004405532851937419),(230,1117024659453444193),(236,1116994970222583835),(237,1053944578930204810),(252,544751652587908354480348020884),(254,1292665042236178524),(258,11142342363015744405542),(262,1540279456911474758),(274,193520556769360),(281,193520556802136),(284,1585333595798102089),(293,1558296054712582170),(294,100954161428872561898938438),(295,1080969476101775532),(299,98967590600720),(302,1116976278793887833),(303,11289668611578937106450),(304,11289920815357093109778),(309,102266662445202),(310,133052988022930),(312,1058468520059568296),(314,1558296054712647706),(319,1094497319091937461),(328,59822521210098784730594229708680224808),(349,136352327991353),(350,2434136759790973803798492227059736),(360,136352328261784),(362,136351858401432),(373,157242646298655),(376,193520556802128),(387,35738087718941),(389,1585403418477600859),(398,2515266397298923014271456770277404),(408,864795044317896860),(412,105565935583279),(415,11806479192865622130736),(419,12987624852550708895836),(421,1585320401323098192),(422,869298094524989600),(427,1085473625149415478),(428,19194658940),(431,199027308986435),(432,6442836010),(438,8966135555948604465332),(444,12027664488512367419398),(445,1121529913448865973),(453,297137347494756763937762803746),(455,13356523701925722046506),(457,9076798001593969721478),(461,1360219034901405734),(463,193530153369654),(467,1116961431427178526),(468,13355929156954645700650),(470,581900131001049607670206988463),(472,12765628834200420605963),(473,12175256457150223441930),(474,262473514573395310948597170186),(475,4549806655356813774617112663118893514687528970),(477,15705284811),(483,13429788193594314154028),(484,34714767393885933500583382057903757640672481845282),(487,5192915901401032659099711339864244),(488,1540279456911376406),(489,9224444022773874532522),(491,131948911910951),(492,77380144857965164930400428),(494,1540279456911474710),(495,9224466535823470715027),(497,131957099700302),(498,111829881547431942942285874),(499,183623811194954),(500,183623811194950),(501,183623744045126),(515,1966289),(516,1558295504352788506),(522,12470404365078758055954),(523,14020606488578863251516),(526,75264561495060220309299400),(527,594283158614237235012905025690),(536,9224480055968940105941),(538,34156139337732942140547119),(541,616568497394428304389024645292),(542,124523824041332732282282032),(543,292764765326139414),(544,1558374126413906012),(545,77380440041904088031076521),(547,4612122917624860860447),(548,135805390921824),(549,68723839205405),(550,563016481593032760),(551,36574175471427284128694297),(556,633900564823264781100677505224),(566,75566829699321442105466907),(569,77380402896184122224148537),(573,4990022473165680667865277316849738),(575,601709589481358502467090972764),(577,123314123386405014953541657),(579,9039909001651069100059),(585,30790016974870),(586,1121521666105114777),(587,66528238829624),(590,465519862336850895076083253388),(591,432),(592,420),(593,416),(594,424),(602,123314123386407213708361757),(604,73450656103665879947215002),(607,517946396431958042),(608,2080587798),(609,3023201),(610,1121502422705234089),(611,563013731606028348),(612,1585403418746036311),(613,1504255607157899281),(614,837722863112421434),(615,1504330932764147791),(616,12765628834750780792858),(617,9445602263284059447449),(618,37782289539703984942719001),(619,396364600662286361),(620,5301854234),(623,75566940618501953313538200),(624,6510280784),(625,563012083009781840),(626,517972787932479526),(627,63779392733266),(630,194620672491619),(631,194621209395299),(632,16040878255),(633,1917155),(634,16712130787),(644,122408351372412926619615298),(645,37783396502000237560561704),(656,869292046472192081),(657,2535600816102142132265419658395682),(659,13282160193960348811304),(660,12618009843414642122777),(661,13282196226605859799080),(665,74962477695183292504662166),(666,136355549880497),(667,131957033337000),(668,136355079848104),(671,1245262),(676,58830449360938),(678,4464634540575601393744),(681,1071986469458493610),(683,35737819283481),(692,13429734148749316948012),(693,4103505916690493054526937070523963172245274690),(694,1010267275345448851108805279782),(697,75566645434552035097026730),(698,75264524673627467636146349),(699,131957302050988),(700,37783396483988587696324687),(701,9445602256686251483289),(710,4464621025927824416824),(716,1157554312018518155),(725,37783175050993310567456799),(730,544999334170386520),(739,74357904023837396048224403),(740,9003105586046356021395),(744,549957784193497929607120731413282958934050),(747,2535600817311215543840439949131810),(749,19940793260981850140194676532354359330),(750,921139219441970303187357696050),(754,134706416484532),(755,136355885252788),(761,11437526317883373985814),(768,113643491624268673533354039),(769,247607957531442168561255333919),(773,9187577559522553233577),(777,9187586561773535690869),(791,4169450593403881996336),(812,14351864145614343323654),(813,13651153631026661179442),(814,14499438098204019736582),(816,14315123789751604543522),(817,2312442301262406305528384630046738),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,37783101309046965024546833),(823,3514655),(824,3547451),(825,16106922072),(826,113643491678320666631405649),(827,2271877479334687806636249575604240),(828,517946946456313882),(829,3514641),(830,869298643206905946),(831,409860005374976025),(832,8929228537758970445994),(833,3318043),(834,9150638988642702975007),(836,75566940609495306230833342),(838,75567014418993997521035474),(839,6862625695717206384671),(840,277331515939561726010775109666),(841,14794739135668052885538),(842,2434136767347830231678982132613144),(843,3187043),(844,10884029392041627942946),(845,8228094636420488061062),(846,3186987),(848,20771641885508748052392930660361502754),(849,14647165200672710262850),(852,3350827),(853,68727262249052),(854,62128917250127),(855,684577933377290287),(856,56628540203050),(857,113648177709828263574847544),(858,3547439),(860,616568497394383259598470086840),(861,117570471193471488694116358),(862,3186995),(865,3350835),(866,41543364942717760942804246024092516383),(867,292764215570325529),(868,8892199942721302167709),(869,5608057922228349820951),(871,3547447),(872,104576031436796394391986205),(873,594281948101817467363150725170),(874,74357904109416234798817470),(876,1711498158918041660),(877,14020088509750865256508),(878,3350845),(881,5071211540859101677588408938487839),(883,911196413096837984256539762736),(885,3547457),(886,3285329),(887,123315045737123898500644930),(888,3318099),(889,14942313105852063088706),(891,5192841610489794583762768982392980),(892,15052993570294320398402),(894,193530690732129),(895,1058448728514699406),(897,14027415695),(898,16644243486),(899,3481935),(900,3514703),(902,58337496888945382551404692),(903,3187027),(905,702641815480746012),(907,3383639),(908,2842967),(909,43435675926559),(910,3514711),(912,9224444022772263690413),(913,102262903136283),(914,9224480054869159846063),(915,409872651033993247),(916,842269349062525062),(917,3514715),(918,7084252369415664271391),(919,2515266406971510306941989988876316),(921,1116972981198831736),(927,32989308665882),(929,1053922586415644778),(930,11142099159290017587238),(932,3449191),(933,3481959),(935,277330306866150144393750085666),(938,3416427),(939,3481963),(940,563012083009732650),(943,136355885326525),(945,837753097467330607),(946,35738154885145),(947,9076798001593365766279),(949,3416435),(950,3449203),(952,297140974714950986839901093940),(954,1245280),(956,563016481593065532),(957,9076798001593969860743),(958,207262304403512),(959,5071218968503322467622510980022422),(960,436899197002965021),(962,4612208489316584456252),(963,563013732679901244),(964,563003285842821151),(965,5071211540861057158561563217985562),(966,106115557187614),(967,66524816007216),(968,7708172341677700124820318760296474),(969,4243215057748501389391),(970,1026919683100868776),(974,4612122917624323760145),(975,481918149437308975),(976,15827869418528638058522),(980,563012083009585200),(985,20106885878558996460207921833785753627),(986,428),(993,9150287705671201398812),(1001,1053944571010342955),(1005,810742502202212376),(1013,563012080190840879),(1031,1103504516803109003),(1032,8228117154419229040793),(1038,75264524673627467636285613),(1042,98967590600734),(1050,8412584596254762442891),(1052,9150675063618673508408),(1054,864790096045736000),(1056,131944684052510),(1057,62126769504303),(1059,73450914515709449399935110),(1061,1950190583201185818),(1064,2454431560583041301546289728946210),(1066,1094507216642728117),(1068,12987052816778924777545),(1069,4362567728),(1071,5071211540861573906121589627748378),(1073,98967590600828),(1074,1085496717980688557),(1075,594281947880321408497971839007),(1076,252231819058208793),(1077,562985691509047338),(1078,20771215838525594552040946039781605407),(1079,75567051276441802310688958),(1081,463901001410535466),(1082,56628540211247),(1083,1585335794821431313),(1084,9445818463007631081648),(1089,32989308600346),(1097,12885426198),(1103,14362820694),(1111,183626764263498),(1114,1026919682966642856),(1116,436884902009831455),(1120,53332421484570),(1124,8929278079549129097266),(1128,68723839295536),(1132,62126769537071),(1133,8855274913432499069024),(1134,594245071879327059109264850984),(1137,13651680614312114241586),(1148,1504334231299113039),(1149,77380440019366845756072105),(1150,35737416622110),(1151,13208337187768711716937),(1153,216198623455862810),(1154,75564874335441879479566483),(1175,98967590600806),(1180,71937986142083756361736326),(1187,67405547493827958780666004),(1191,37783396483986388673036367),(1194,111834788989416825521307698),(1197,135797740027990),(1198,9076766473646993752153),(1200,95665095704625),(1201,131954280636463),(1202,10847144907794660253719),(1203,196819561537603),(1204,563013732679901276),(1205,125359158403281),(1206,1116958685869383729),(1207,3383583),(1208,157784281153592),(1209,1810633),(1210,9187564038827596390553),(1211,211692274780987414),(1212,4612194984015663063088),(1213,136349643227225),(1214,1585335794821431325),(1215,5192876272810894596925715515646058),(1216,1288079525166702614),(1217,194068164837424),(1218,68725987016733),(1219,1032479775976032704315389599826),(1220,3449209),(1221,5192893617573557248911475242180664),(1222,837722313356206107),(1223,1026940026482163865),(1224,481941788937347119),(1225,35737886384145),(1226,50031738740758),(1227,102261426741275),(1228,2892063),(1229,34155733486838173957087257),(1230,3579082731499056414794),(1231,13909362977973501091862),(1232,508960090381549647),(1234,8228090126223656927371),(1235,6107160605),(1236,73148867577749285422645296),(1237,9187564047074403557545),(1238,131947905556510),(1239,347),(1240,619043470557057228111259017391),(1241,1026940026280878283),(1242,105561236906014),(1243,584376615431939793531317059724),(1244,3547423),(1245,1058448728514674830),(1246,11142297321521979711530),(1247,77380440041904088030814361),(1248,75566645434563578962501801),(1249,1441214007528063023),(1250,9187586567272771625129),(1251,8560262142083443318919),(1252,86441775180671684450902047),(1253,1121529912375124149),(1254,8633913981794842525727),(1255,157236270161951),(1256,8781505959783715635334),(1257,1360145915297792047),(1258,616566079062971041391935086764),(1259,1094477525801844870),(1260,11437526296992653131814),(1261,8892380086706598437034),(1262,14020088512500382261301),(1263,13577348635934796931113),(1264,77380144857964063204180102),(1265,75566571647567492176797835),(1267,9224227823600259276827),(1268,1558363129284288590),(1269,725165861937872960),(1270,9445854489604284416153),(1271,128650578780256),(1272,72544182775575135145017370),(1273,14315123807345938333762),(1274,3121505),(1275,3514721),(1276,20871110678),(1277,9076888077435143315591),(1278,827018303371867587776281698327),(1279,633900564823228749553268490392),(1280,564558995374124356240726499467),(1281,4169432588352093806640),(1282,8855301910285949304879),(1283,1589821252104175642),(1284,3416379),(1285,9224457507731615899821),(1286,837755294678491163),(1287,7084387447166841782288),(1288,4464548950739721314335),(1289,71937986142083755489321094),(1290,3481903),(1291,176474837868582),(1292,1585320401255915597),(1293,1504264404458922058),(1295,12483493984),(1296,32156760415885819592554071804247617771616151420934),(1297,1558374124400640092),(1298,136353803870262),(1299,3579064714900986707990),(1300,3416445),(1301,9445854496201354182809),(1302,77380440028378443594170535),(1303,136352327532601),(1304,837755296490446875),(1305,8892186423676082929806),(1306,13356005721448724906026),(1308,1062978718233223343),(1309,1085473625686343855),(1310,3383631),(1312,157786428866640),(1313,3416411),(1314,360331405865246746),(1316,1425454),(1317,85766269542459),(1318,4169401058206027079702),(1319,1053928081825734717),(1320,13208413754460270542886),(1321,1053905541636317214),(1322,13577884630810639474718),(1323,116560246309013),(1324,85768349671451),(1325,1126035163082170578),(1326,864726316048834582),(1327,77380403125895195037925544),(1328,102265051201563),(1329,131957099700320),(1330,1153058410315161784),(1331,9445818464105934692528),(1332,131953878827120),(1333,1278045),(1334,9224444022772263788717),(1335,1012672735531866483567863734306),(1336,111834271913060480337002546),(1337,633898146676450605271317053609),(1339,6040182823),(1340,7121285486749087408281),(1341,633900262407333436651174461608),(1342,9224227823600730022042),(1343,10469777496),(1344,2028448957264014187361744988487686),(1345,2028471242300489109506482273075206),(1346,2170465435547780508135207559380998),(1347,5213176008434763146304540838961208),(1348,13872496542762679066649),(1349,136347294523422),(1350,9224227823600260038717),(1351,1080949678986108956),(1352,135797739929686),(1353,9150639008432972570679),(1354,135797337145398),(1355,619027450519005841303162716207),(1356,589330187870888980417432633482),(1357,11437499272096353927190),(1358,72844901930780055794163868),(1359,6845898845),(1360,135797739798606),(1361,13208332681418425950255),(1362,1982691),(1363,14020088509751603503133),(1364,9224444022773874122891),(1365,9224444022773874245741),(1366,1711498158918238268),(1367,348489191548209394790801730070072096317609),(1368,11806461178466844139537),(1369,114856808354456190638047292),(1370,8781505966930541256846),(1371,11585073225236054728730),(1372,544988887400505424),(1373,163425616307353245215308726278),(1374,1819518574713471015),(1375,544997681681326127),(1376,1121529911972421813),(1377,282280555275775397087943393298),(1378,66528306159694),(1379,8412584591307564245127),(1380,1360215742808981551),(1381,14020088508102268911676),(1382,1130509621691547808),(1383,27202970889757340920266758),(1384,13577366650333239574576),(1385,1026942225639629000),(1386,3948035621323838808095),(1387,86445058975841879511719967),(1388,9187586567272771813577),(1389,12322906976431257542726),(1390,1053947873639292992),(1391,287),(1392,77380440041904639397527752),(1393,381),(1394,486447589735653418),(1395,737302),(1396,9445602264933125718176),(1397,8781708637711678005421),(1398,1058449279075868826),(1399,2028404386284037923462673126735878),(1400,9224480055968940073138),(1401,58337054090517623562469515),(1402,1360149213027319825),(1403,69955694489722056765698014160976535590),(1404,9445854497302812229801),(1405,1157528470878044299),(1406,3579078226246335963158),(1407,4169396549658261839898),(1408,4612122900030191558685),(1409,123624471534807940591976487),(1410,864757656761294912),(1411,68915892971992665942253714),(1412,563003285842837578),(1413,2028466290842674116885172300431366),(1414,1441220604597829661),(1415,8892402629997260972201),(1416,109412398870107956041179215),(1417,77378373754336014710841497),(1418,7084387447166841782302),(1419,1058448728716075162),(1420,9224475523229637058730),(1421,20106885878558996460207921833785753618),(1422,12765709902292852490266),(1423,3579082731499056414746),(1424,9187564038826791084185),(1425,13577312604388663763017),(1426,13577312604388730871887),(1427,9150638968851158327395),(1429,6107627574),(1430,589328374482132536876309217422),(1431,75566829699321442105467034),(1432,633898146676441600820774281358),(1433,1589839395724034140),(1434,9187505471138766872729),(1435,68725987041368),(1436,71939498851661743459262606),(1437,75566792805833294686396586),(1438,9224241334949502075034),(1439,1116998264395530256),(1440,11437373169657520209951),(1441,4362534960),(1442,9076798002144061571272),(1443,371),(1444,5192915903819179486774791354597557),(1445,77380144857965164930662604),(1446,950328247362216010),(1447,1080969472007086127),(1448,1585329197751697487),(1449,13208413754460270772294),(1450,41543405515000276553340936792578941007),(1451,12987070839973862924305),(1452,136352327385145),(1453,131957033336999),(1454,837720113729355807),(1455,761886),(1456,1004405533187612826),(1457,63779392602162),(1458,75567014418993997520994514),(1460,633900866870243244516457177261),(1461,77380440041904637585326233),(1462,633900262407324430005165490376),(1463,9224444023324234498252),(1464,8670974116328251973800),(1465,14027415690),(1467,117653784223767),(1468,4362567736),(1469,1288082823433150489),(1471,123617277192009961460531234),(1472,8855491103256975245371),(1473,104576695564619044209549341),(1474,42540123643161972589124066347754717337),(1475,8855274908480669622351),(1476,42539210840644854047128021607371710610),(1477,1585335794821455960),(1478,9445602263283052814489),(1479,11437499272096421175318),(1480,1080992565912895518),(1481,37783396411922745173442591),(1482,9224241334398605303962),(1483,114852565067372739238002739),(1484,5071211540863344856619556692303903),(1485,9224443999681512857773),(1486,16106913873),(1487,1966161),(1488,71938096822548198619046034),(1489,98967590600800),(1490,277331515939597768003812868140),(1491,517249969260297448407461202620828797698114),(1492,2535581007851665260734022372622370),(1493,247605539200129040543652315146),(1494,133055068405939),(1495,111225787599529900205940815),(1496,2312442300355490579888528234397719),(1497,20771499908638801226874592310742794274),(1498,12765709898993713274909),(1499,2312474499490712752606993862410274),(1500,481935743771099215),(1501,247606446115881703097323814922),(1502,6107389983),(1503,123617129618052973334986786),(1504,14020088509751939129436),(1505,11806974655902626881592),(1506,1058448728513847352),(1507,1116978473857392668),(1508,4612231016111888195664),(1509,589328374592853540312551121064),(1510,1630361895557636173),(1511,13318999609771288756258),(1512,335),(1513,136355885252797),(1514,133053592002706),(1515,75566792805832743789478034),(1516,9445602263834016809136),(1517,73449180359629785277874310),(1518,8670825501939333308555),(1519,75264524660114467851730974),(1520,12684107824),(1521,3579082724898160984081),(1522,1058452027854921882),(1523,13577366650333038387277),(1524,9076798002144060530711),(1525,7707949549952457917741880228413497),(1526,589328374482132537426266390696),(1527,9445854497302811967577),(1528,1914086472320417871),(1529,77380144857966264442257608),(1530,8892199941622327533721),(1531,1121521666105204940),(1532,5301854230),(1533,75567051312481046032531646),(1534,563009333223759931),(1535,9187586561773535764633),(1536,1441220604597854264),(1538,136344676868153),(1539,75566792805833294686355626),(1540,9445602256685983072409),(1541,130304208887976),(1542,123314123386405015691821122),(1544,633894216007131734358571180192),(1545,487304290122605574901487157182466651111458),(1546,68725986951197),(1547,563016481593196636),(1548,1062978719843836079),(1549,9445602263284059603117),(1550,9445602264933125562521),(1551,8781699622264273969294),(1553,6510313560),(1554,13651153627726985224245),(1555,14020088512500852293692),(1556,487301631484064890391735115939970007236679),(1557,123616834470152191827386402),(1558,13208413748962376736809),(1559,157236001693727),(1560,1612398074985767010),(1561,61149538735237690344213275016021549164),(1562,1080992561818869856),(1563,517249969341432039186687935647780430217282),(1564,12482887707),(1565,9150449853946866901047),(1566,77380144857964063808233641),(1567,10551947485560669921311),(1568,103916332540050),(1569,8965973406567789445267),(1570,75566940623010502354051219),(1571,1338782651207984607975840436797446),(1572,75567014418993997520773298),(1573,19194413180),(1574,13208332681419164295238),(1575,133055471313042),(1576,1855549574715605080),(1577,6510321680),(1578,1080966172666748955),(1579,5071211540861352306459044244488223),(1581,5192893617573409765085860138189000),(1582,9445804952204788637777),(1583,134706416525492),(1585,131953543487662),(1586,114860940452145351875067964),(1587,8781505959783715496071),(1588,9482711950601267404939),(1589,9150454359204419666040),(1590,8707867602271345451038),(1591,5071196684071531843221824921223310),(1592,10469777488),(1593,4612167956919938048017),(1594,123615100291544634567647238),(1595,1441220608355999797),(1596,14020966716625669070901),(1597,117269494144196338226946082),(1598,122407096840658888262115334),(1599,13429788193594314203180),(1600,122105197422654854925770786),(1601,9224227823600461496474),(1602,98967590600758),(1603,8855000167463594500144),(1604,14020228126288189939772),(1606,75566829699321442105467050),(1607,9224444022773874245770),(1608,1112518315744772234),(1609,12617969311018801094687),(1610,77378373754329416634466457),(1611,7121294487350735511648),(1612,1112495222980583577),(1613,1067475718978773158),(1614,633897238321680763784212512910),(1615,15637733510),(1616,8781505959783715651752),(1617,9224462010780681977995),(1618,1753174),(1619,9224227824150619963539),(1620,619042563973584676605262274730),(1621,157236269932573),(1622,1116978479696125980),(1623,977399323082367033),(1624,77380476935391136340992175),(1625,134706416214162),(1626,9187564047075141615785),(1627,238047489024042),(1628,13355951674954057777226),(1629,77378373754336014710988973),(1630,9445602261634188157085),(1631,98416425255046),(1632,75566940618497556877885586),(1633,14020088509751536082989),(1634,1585333595798208599),(1636,9445755388969320947865),(1638,8892402627796627103920),(1639,9445849990953801851085),(1640,65289336892081614470955143),(1641,1612398074918617126),(1642,2089335797133173826439968242941962),(1643,2329668603827925542803029412029136331589442111276283396130),(1644,5192893616363598330599663195250854),(1645,53332488609809),(1646,11437499272096421175334),(1647,11585118260681968443421),(1648,57430913249738698364502162),(1649,12322888965331752706065),(1651,6442836007),(1652,1058448728581857422),(1653,633897239908294427050964811944),(1654,8892186424225972961446),(1655,9187591041181961060522),(1656,4464634536726975143992),(1658,9224227823600730022058),(1659,8781505964731517976745),(1660,633894216007131734357967085721),(1661,111830250545370408986271794),(1662,105559626547264),(1663,16106922065),(1664,589330187870888980967792672934),(1665,321),(1666,1099011915781652655),(1667,1116976276981891161),(1668,111834788462426939776712734),(1669,282281160255261575416230772770),(1670,619044377546416687234102550558),(1671,74357904023836841930285190),(1672,9150395803062139101241),(1673,1058470169796796554),(1674,10469777501),(1675,837728359865212986),(1676,83568923762711),(1677,56630687883318),(1678,57430913249738698364502167),(1679,63229100056630),(1680,131947905556534),(1681,102265051037754),(1682,9187347847900856393888),(1683,83571205464087),(1684,71939720199083128163524777),(1685,13577348635934797389872),(1687,170161290163813531935665755039884986646562),(1688,579393721486876025016562384936),(1690,6510321694),(1692,9224241334398806737050),(1693,353),(1694,1053910488633172043),(1695,20771215883096574528309364107185029154),(1697,65289927187896921448718471),(1698,1085473625149415454),(1699,75567014418993997520732338),(1700,1121502422637977753),(1701,842258351797813276),(1703,65288783476248604570755208),(1704,53331750412342),(1705,66498447197157976790245524),(1706,157235464626202),(1707,28723388447),(1708,13208386729564038815782),(1709,1441218405574451217),(1710,85768417189916),(1713,9187564047075276095664),(1714,53332488609822),(1715,12766200791903456444442),(1716,137454927306981),(1717,1153054011731779760),(1719,136347764269161),(1720,69291080491829598976788531426051448863),(1721,7584088145),(1722,75566719235055623102365866),(1723,1117021358032502889),(1725,75566940618497557213364371),(1726,1116991675178483832),(1727,13355924648408021327914),(1728,1153054011731779792),(1729,85772310077578),(1730,15637995654),(1731,75566645222872955261149357),(1732,124806650757288),(1733,134706416476340),(1734,1090003059340124272),(1737,1116961434917298230),(1739,75565353959795545341247644),(1740,13872496542763753201720),(1741,1058449279075877039),(1742,1012654900665982928595003260938),(1746,9224430507025579237546),(1747,75566719235055623102406826),(1748,1080980472493310064),(1752,126039372185873367890886682),(1754,1053941280395296874),(1755,1026919682631098536),(1756,136343804411934),(1757,98967590600782),(1758,8892199934474763706503),(1759,5234876455),(1760,85765866643483),(1762,63229100056666),(1763,7181434955),(1764,85768014356507),(1766,9076798002144061022343),(1767,253974),(1768,128649035137054),(1770,136347495292967),(1771,12765561280206010277919),(1772,609133602681357536392710799494),(1773,71938096827051798246531214),(1775,1441214007528095791),(1776,1441187618913443865),(1777,11437247068317056942099),(1779,968367938397724810),(1780,19193389078),(1782,253978),(1783,10470252679),(1784,9445854497298784886873),(1786,16106512414),(1787,109412398870107956040917039),(1790,6510313552),(1791,71937986142083756294520967),(1792,413),(1794,1914089222441812010),(1795,15975425339125202829350),(1796,117570471175457090184601610),(1798,11806997156850951454767),(1800,131947905630289),(1801,891425031574052344718489354278),(1804,67404514305009850864844948),(1812,136349643145306),(1813,8855301903690087465008),(1814,9003105606939492958388),(1817,1089956879851757596),(1819,27203930336646697224339496),(1820,136347495702621),(1821,113643639274780257918885944),(1822,124523971651311920491274296),(1823,10552654588641559904347),(1826,77380144857965164930506928),(1827,104580717175522187203534930),(1828,212942008510136900825406062598),(1829,1067475719784079514),(1830,9187527986388124172342),(1831,3948040131521341415441),(1832,157240632500302),(1833,114856808354456192248676430),(1834,128104380047494),(1835,960671696029278924051612762146),(1836,9445854495652940767411),(1837,3154436112),(1838,105557411618858),(1841,20771215915288153484462613428554760226),(1842,238050106335263),(1847,77380440041904637786628249),(1848,136904567415000),(1850,12483518599),(1851,16617053857906804222961999335368351754),(1854,9445854497302811844697),(1855,8855000166913167458335),(1856,6510215246),(1858,7084112727589572313119),(1859,864759854442086464),(1862,837719562094108699),(1863,128649974784093),(1866,9187577549626411516057),(1868,108203104088588605979025455),(1869,53331750412318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570649 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f452c87350615 0x2e541f38a451a32 0x1c14135853f17f2 0x18fc2f68d4705a2) (w 0x2846e08a4483af 0xbfc29f81f91a46 0x75c4d58e590296 0xfb42cd839d0356)) (q (w 0x102c228845d007a 0x28c55480350c9a 0xdbc29880010016 0x2dbc2b8827106da) (w 0x14c31b8d69079e 0x19240af8559074a 0xe4002818b0c7e 0x11a40d089e0807b))) (q (q (w 0xf45b28bf70c2a 0x2c1b78531018e 0x17b40008039000a 0x2dbc2b8827106da) (w 0x18fc31b8d69079e 0xbaa01cc0530c92 0x29ac05082f11332 0x52c0038e75093a)) (q (w 0x74c10c807100de 0x33dc0cd83ed143e 0x26ac30a88fb075a 0x179c2988a671642) (w 0x19342f68e2d06de 0xe44e0824306da 0xf3c5b7857104e2 0x192402986371ad2)))) (q (q (q (w 0x2e6449240398c7e 0x14e1d189b6807b 0x86a037c0550229 0x24520afca99038a) (w 0x75e25689111792 0x22cc4a983ab0e4d 0xb4647b88311236 0x244c45586e31189)) (q (w 0x71408a42e59052 0x45655a82170272 0x17b4738845114b5 0x280c45b41c58c7e) (w 0x231c45d88cd095a 0x18441508e2b1686 0x11a41d185bb0a2e 0x101c31b85ed17ee))) (q (q (w 0x14d422883a285e7 0xf841b782f316ca 0x7d40fb82f7080e 0x361c0e18a0b043a) (w 0xd431f85ed1736 0x19343248ab502d6 0xcb620380528617 0xe760b581f503ee)) (q (w 0x193432486371661 0x7c40f7832c875b 0x19241d6839d1942 0x5ac0b180350c9a) (w 0x193431b8cba865b 0x2e045258db0873b 0xbc443387371b82 0x45467f8a6b0142))))) (q (q (q (q (w 0xe7401a80a3143e 0x32840f78ab50c0e 0x114419686490c9a 0x18fc2f68cc10816) (w 0x38b42e685e7000e 0x141df80290616 0xdb401c8187005a 0x58c0c4801f004a)) (q (w 0x234c4868694875b 0x10ac168868f096e 0xf3c61c89f0879f 0x2d7c1e7cd3b044a) (w 0x29446d8cff1bfa 0xeb4065803701d2 0xe0430385f1088a 0x102c228832d16b6))) (q (q (w 0x1c31f85ed1982 0xc2c71685cd0bce 0xb400283bf0052 0x61c0c4801f004a) (w 0xeb61b6803902c6 0x33fc6fe83cf1629 0xdc07480a511b6 0x173401c84450196)) (q (w 0x17b466084510816 0x179c2f880070c7e 0xe061c0836d1c5a 0x4e41e7ccff18e1) (w 0x7d41c080a3143e 0xd45ad83ad043a 0xcb4303839d1cea 0x18fc2f68cc108a2)))) (q (q (q (w 0xc2c71685e7000e 0x7c0168005077e 0x2ad41b680390052 0x19343248189004a) (w 0x137a1cec163030e 0x17b401a80a3022a 0x28cc0f780070c7e 0xc2c1ce823f0c9a)) (q (w 0x940168005077e 0x61c0c48029003e 0x19241b6803902c6 0xe1427c8694822b) (w 0x2a7c4b385130a22 0x128427087490856 0x228a1d6c5171bfa 0x2084473892315aa))) (q (q (w 0x32c1d6c3ad093b 0x15d41e083ed022a 0x181c1ce823f0d72 0x179c22885f1065a) (w 0xefc1858e2d1982 0xa400f8025005a 0x61c0c48005000e 0x18fc2f6844502e2)) (q (w 0x58c01c836d0c92 0x17c41d6402982d6 0x1934324815e822b 0x2c54271803c82bf) (w 0x3a405288db05ca 0x87411e845f01ce 0x17b400580571982 0x145c32686490c7e)))))) (q (q (q (q (q (w 0x38b42f386070c0a 0x58c29b83a106da 0xe4014800105a2 0xf411b88ba8617) (w 0x37f45af8c53095a 0x29465e88db0702 0x1c4062803701d2 0x40af82d10616)) (q (w 0xe431f86370bda 0x179c30386050052 0x14dc1d0836d1c5a 0x138c3ef403782c6) (w 0xe401b8a690fca 0xa5460040378a2e 0x12b444288a11176 0x127c37582d11b9e))) (q (q (w 0x91c33e834e8617 0xc2c08a432d82c6 0xb44256832d0782 0x12746fe8b5f14d6) (w 0x111401b852d06de 0x5ac01c864d0c6e 0xdb471685e70c0e 0x45668c8ae6806f)) (q (w 0xb445af830b895a 0xdc0658a1f1bfa 0x36143bf40378072 0x172c66080070122) (w 0x18fc2f680370816 0xde1b68e2d0bce 0x11bc24884e1143d 0xcb61b68e2d0bce)))) (q (q (q (w 0x37a45a884991a31 0x37d44dc87350282 0xfa4524870b147a 0x192438689d10a7e) (w 0x29a450f81630c9a 0xe04535847e8703 0x57a1c0c163059a 0x2d2c1c0800100e2)) (q (w 0x11a41b183710722 0x24419686150236 0x234003800b012a 0x17b420585cb1982) (w 0xe4324863f0c6e 0xdb471685e70052 0x2c660411b806e 0xe8c4e3845d00e2))) (q (q (w 0x18fc2f680df080e 0x1be04a806e81bf 0xf82196c059077d 0x1ae01a806b080e) (w 0x330422e84070745 0x37c0fc80dd0136 0x5ac01a806b06de 0x18fc0378c9b0922)) (q (w 0x40af832d0bda 0xb2430380390052 0x1ae1b68e2d0bce 0x9446e08a4b10bd) (w 0x2e4436989cd01aa 0xa84164806b14d6 0x179c2e6863f0bda 0x1ae01c836d1c5a))))) (q (q (q (q (w 0x28a439a8c6514c5 0xbac343896f03fa 0x2e444338b811496 0xfb401b409b94d6) (w 0x326c11f8cd90b3e 0x18dc04d84df0002 0xa401c864d0c92 0x38b42e685ed0c7e)) (q (w 0x8540f6834e8137 0x18dc00082c9047a 0x1f4206ac64d0c92 0x35423f40dd8cfe) (w 0xa401c8a6b0136 0x26e1b68e2d0bce 0x14fc50f8b871bf9 0xbc459982d081bf))) (q (q (w 0x38b424e85cd0236 0x181c2cf855b0072 0x207412383ed069e 0x1934195864901be) (w 0x179c06a86370136 0x37e014836d1c5a 0xfd408d830b05a1 0x2d7c29f8a1f18a6)) (q (w 0x179c06a803901be 0x356014836d1c5a 0x37e003800b00e1 0x46e0a581f90146) (w 0x236c4f68cff006d 0x7cc11f813700d6 0x38b42f3863703ea 0x17b431f806f0236)))) (q (q (q (w 0x35401c802902be 0x1ae01a836d0136 0xfb466c8cff11b5 0x4e406d89ed006e) (w 0x8540f681ef026e 0x57c037811b00d6 0x192431f86370bda 0xa401c80350c9a)) (q (w 0x26c1b68e2d0bce 0x2346bd406b81aa 0xda037c5ed0146 0x7cc0fd89ff18ba) (w 0x254660811108a2 0x17b40a58a1f03f2 0x58c01a86490c6e 0x35404d8e2d0bce))) (q (q (w 0xdb4035800100de 0x4e40a340378c7e 0x52c69c832103de 0xdb40378037006a) (w 0xc84608406b8c7e 0x193431f86371a72 0x31746fe409b82d6 0x29240d681eb06c2)) (q (w 0x5ac0b184b919c2 0x37f439640d594d6 0xc04198872d18ba 0x29ac050809b01aa) (w 0x2d84725806b1c32 0xf7c32686490c6e 0x18fc1b6806f006e 0x1be5af8dfc80d7))))))) (q (q (q (q (q (q (w 0x2e7204dcd3d1235 0x130206acc1b0a42 0x1f8444880db815a 0x221c06d87d68237) (w 0x2d7c4d78d6681b7 0x3b46f68139903e 0x14d2035c03900d6 0x263c1b7805305e6)) (q (w 0x9c17b840707c2 0x8fc0388023003a 0x87411e81f503e6 0x70c1df8ca10436) (w 0x1ac0008c9b134a 0x58c0b58029006e 0xd432686490c7e 0x1b2011c03906da))) (q (q (w 0x14c6a180e7024a 0xa6002816719ee 0x2e8c02586e71af9 0x83c0174037925e) (w 0x68c00283bf0052 0x49c08c8bda8053 0x39c01480e914ae 0x1d8401b81a10346)) (q (w 0x114422f845d1c02 0x17b46a38b650a6a 0xd432686490c7e 0xe42bb800106da) (w 0xa610e84070046 0x12444f68bff049d 0x2e8c643804a806f 0xdc0d28db510c6)))) (q (q (q (w 0x18dc2f6821d0052 0xbe2014c0230072 0x16ec05281270232 0x11a457c8d4301ce) (w 0x7142488bed166a 0x192431f86370bda 0x314000836d0c9a 0x248c5318ae4806f)) (q (w 0x22ba035c90b11ce 0x1b647b89590136 0x246448a81d70af1 0x2392052c3e70756) (w 0x1ee2073c81b0f12 0x294092ce8f19b6 0x1ac67f806d01ce 0x9c01b87b50e12))) (q (q (w 0x15c0d68071003a 0x19240148219042a 0x401180390c9a 0xde09288ee8053) (w 0x243448883771441 0x2041c2884511a6 0x373c43b878907d2 0x27dc384866f1aaa)) (q (w 0x314c6fe40a58f6a 0x132a052c06f014a 0x49604d87c117a2 0x1ebc12188fb16a9) (w 0xfb41fa825718a6 0xde01b8125014a 0x37a423e80ff1ced 0x32d433788f50282))))) (q (q (q (q (w 0x1ed41ff83fb166e 0x23dc3d5824301ce 0x23a441f88811b76 0xdc40d88cf11ca) (w 0xde324863f0c6e 0x2ee44c4861f0bf9 0xba420584a108e6 0x351c5b2892915ca)) (q (w 0x85465a8517035a 0x24ac491824307b2 0xdc48588e71746 0x18fc31b85ed0052) (w 0xe41b6864d0c92 0x373a014c0010046 0x20943ed80e7815a 0x32d45b24125990a))) (q (q (w 0x2c2450d840b0fc2 0x1f443ea87df0756 0x412093c7b50e12 0x45c04483eb06ee) (w 0x4e41d581b91ba2 0x207c4148b5f0142 0x49c5bd88191036 0x21d4358821d029e)) (q (w 0x19bc324863f0bda 0x2fe2082c7b50e12 0x23dc41887e5015a 0x4e60568de8824f) (w 0x1ed441387dd0cde 0x1e8a082c127020a 0x204c44288970f3a 0x2dec3f241279102)))) (q (q (q (w 0x19bc7408127014a 0xdc67f87b500de 0x49409381051492 0x8c01c836d0bda) (w 0x1f5a01bc02905ae 0x41644380a581ce 0xa601480370ee9 0x2ecc5178caf1459)) (q (w 0x5c431b85a9117a 0xde4438849123a 0x1fec01b8323069d 0xf6452189251706) (w 0x67c0cc819b0946 0x239c5d1892b1246 0x192431b88211216 0x37f201bc2d70c9a))) (q (q (w 0x67c1ec812599fe 0x29ac0cc86370c92 0x66c326834f0646 0x1a520afc1990c6e) (w 0x2ecc0eb81c58556 0x1ab41f98baf0a36 0x239448888851176 0x12dc1af8845121a)) (q (w 0x1d542ae84ad0966 0x75e70087610946 0x2edc1b982ad0389 0xfcc50c8adb0952) (w 0x24fc44b88cd0d5a 0x252c48d88e110c2 0x1c2474781d711ee 0x34fa0e2c7b513ee)))))) (q (q (q (q (q (w 0x22dc1fc83fd085a 0x20fc47b8e53082e 0xbc461188cf11d2 0x128c51481c516a2) (w 0x2b0a0e2c7b513ee 0x92c1c48089084a 0x12b45c587891612 0x24d448a83ab1432)) (q (w 0x23c4415894d12b2 0x1ed452189f7038a 0x6641ec815f0946 0x18dc2d4818d033e) (w 0x57e0b882d70c92 0xfb41f98b4b1b51 0x1e241b3836b0a06 0xc44128dbb02aa))) (q (q (w 0x192431b815f10c6 0xdb42228029006e 0x25a2014c0230072 0x218c018804b095a) (w 0x2d4472940379b6a 0x38dc59189108097 0x1e1c450830f061a 0x12b425984b70aba)) (q (w 0x28a43b0804b1d1e 0x1ed42518e0113ee 0x26c1f98a448097 0x12c47b88310e46) (w 0xeac3d0404b831a 0x256448a81010f6a 0x22b441588f1129a 0x22f201bc0370096)))) (q (q (q (w 0xc041848a49098a 0x24945728787036e 0x24ac49188a314c6 0xdc48588e71746) (w 0x242c5de88a2806f 0x29220aac8210097 0x87412186b51592 0x57e3248cb5093e)) (q (w 0x36ec1d58b4d1981 0x57c6da800f10c6 0xc471685070c7e 0x179c01b815502be) (w 0x8c0148e2d0b9a 0x8e1b685ed0072 0xa612180df042d 0x21ea01bc9b5105d))) (q (q (w 0xab44ab40399876 0x20ba0afc891118e 0x220a0ccc8271b32 0x21a43e741c59b92) (w 0x376c5d041d790fa 0x7be17f810f00aa 0x46326863f0021 0x232c3e7844f118d)) (q (w 0x7e645e88b71186 0x43e0878def0d35 0x4ea0fec6ad12ad 0x2492051c0a30296) (w 0x52e41088e715fe 0x84234811919a1 0x3140a5867308de 0xe941de83690146))))) (q (q (q (q (w 0x1c8416781c9108e 0x361c5cd810f03ea 0x193432485ed16d2 0x9a42df8d890a02) (w 0x3b431b863f006a 0x7e2010c02309e6 0x14fa08cc2bb1686 0x1c1408c80d5148a)) (q (w 0x2dcc1de836316da 0x7dc39083a500ba 0x3b43248637043a 0x356326863f05f6) (w 0x4640eb822b0235 0x297a08cc2bb0e0a 0x35460d81190ae2 0x840008a4905a6))) (q (q (w 0x3624280864909e6 0x3b431b802304a2 0x86326863f05f6 0x239c49183ab0295) (w 0x29145af40d59216 0x46450382f08233 0x124405141198756 0xef41b1836915c2)) (q (w 0x13cc390810f00ba 0x361c5cd8a0b03ea 0x9a46c486490bda 0x18dc01a80230b72) (w 0x84326863f05f6 0xf540518d96821f 0x18445fb84890ae6 0x192431f8637059a)))) (q (q (q (w 0x13c5b940a38c9a 0x15c40ff85a30aa6 0x1154017404f848e 0x2b84039804108ae) (w 0x1741de815b06c6 0x193431f82fb0c6e 0x2fe46fa402f8002 0xe5423480a70a7e)) (q (w 0x2bac5fb860d15c2 0x61c051804f005e 0x362428086490bda 0xbec31b82690b7e) (w 0x4010864d0c7e 0x8c2dc810f1492 0x8601184f3006a 0xbe27087891a0d))) (q (q (w 0x362401081cb09e5 0x2fbc61140218046 0x8a020c6370bda 0x1bac706404f89e6) (w 0xaec1a381f90e82 0x26cc67540a394be 0x18443078489091a 0xb34050872d0146)) (q (w 0x29b45b880011492 0xcc40fd8a6b009e 0x841808321064e 0x18fc31b85ed0b72) (w 0x8c6c485010c92 0x33fc5228a048043 0x2843968b711492 0x17342f384690922)))))))) (q (q (q (q (q (q (q (w 0xd8c1b485c506fe 0xef46c1841b0b46 0xe9402e815b16e6 0x7cc0fd8a6d1bde) (w 0xbdc1808321064e 0x18fc31b85ed0396 0x2d84076864d0c92 0x13cc0118d890042)) (q (w 0x2dc427940218046 0x8c6c4823d0147 0x46e68c8bf8821f 0x2ef43378ad710f5) (w 0x46c50f814b8f6a 0x72674d806e830f 0x22720c3c1871042 0x206c472888101ba))) (q (q (w 0x840878001030e 0x23dc62b88b681bb 0x19b468b410f9036 0xf4172855d0c5e) (w 0x61e0878cff141e 0x242c451810101a9 0x2314080811881ab 0x254a0ebc8991176)) (q (w 0x61c48d87230232 0x43c06a8cff03ae 0x20844d68b1481ab 0x35610e823f01aa) (w 0x22da08cca111231 0x30020c3c89d1ae2 0x7ce48c81d7855a 0x35ca01ec03d1055)))) (q (q (q (w 0xf45e883e71436 0x1c841d2810f007b 0x13c5b88b69043a 0x18fc31b85ed0002) (w 0x8c6c4864d0c92 0xf20fac0dd0042 0x7dc06a8555074a 0x3624280823f116a)) (q (w 0x192431f80a3021e 0x3565de811a807b 0x204c0fbc875104d 0x292406ac76301aa) (w 0x18fc2f6810f007a 0x3740fa80210046 0x1bc0a5811a807b 0x21e450f853f07da))) (q (q (w 0x18dc4b1804f0ae2 0x8406e80231b12 0x8601e821d03ea 0x87401080a31491) (w 0x1f5a010c023007a 0xc244b8403d8d8e 0x1f5445d8de90556 0x28e44288a11a32)) (q (w 0x37f410e855b18d9 0x50206ec8d117fa 0x152c4ed414b9482 0x192431b88790b4a) (w 0x122422141f58c9a 0x1bc41041f98bda 0x20840ffc9ad00df 0x92e5de8898841f))))) (q (q (q (q (w 0x3a14466424f9176 0xc0457642cd917a 0x136442d88a301da 0x1ec44928237177a) (w 0x52a167c90b11ce 0x3b4062802712ba 0xbdc57688470b7e 0x744326863f0bda)) (q (w 0x1f9437f8be1004f 0x1e0436388b31016 0x25643e08237177a 0xb3c01080230f12) (w 0xb4611b885a8297 0xc0418b80270ff1 0x22843ea86ff05a2 0x1ebc11b88d10d8e))) (q (q (w 0x49c0a5891b122a 0x8c01082cd059e 0x93c40b4027841e 0x9e5cf80268297) (w 0xab43c48c011141 0x2d7c0938e3906b2 0x1ed46fe86e10cde 0x5540e882cf9c02)) (q (w 0x193467681d10296 0x2ef45e288a28297 0xa7a168c90b145e 0x11a405382d393f2) (w 0xb962f682510b7e 0x49c1728b17059d 0x10145d0839905a2 0xb342a5856f0052)))) (q (q (q (w 0x6142cf89e100de 0x18dc0a58171033e 0x90c0fa864d0c92 0xa60118021004e) (w 0x17b42978aaf0875 0x8c32686490c6e 0x52e010824302c6 0x7d40a583ed0051)) (q (w 0x8c01080270486 0xa669d86fc804f 0xbe270802f04b9 0x3020a5c00100de) (w 0x221c3eb8ce7015a 0x2924037814b0487 0x52e01380010576 0x3b42aa81ad1205))) (q (q (w 0x3542ce8a971366 0x16e45fb853f0ade 0x8740d0860f0c2a 0x1934324863f0bda) (w 0x7e429780230a02 0x373a06ac6370042 0xe442db8469014e 0x15bc5fb836f15f2)) (q (w 0xb3406a85a50b3e 0x140432485ed00de 0x9c0008a490046 0x18dc01081f90a5e) (w 0x6942ce40d58296 0x52e32486370b46 0x239447b807f166d 0x1c1415d824317f2)))))) (q (q (q (q (q (w 0x1d24618846880ff 0x2cdc250846f12f6 0x1fc0538d191a4e 0x1c141b782430832) (w 0x145c29785310576 0x292428084e90bda 0x15bc01180270002 0x8406a83ed0296)) (q (w 0x1c14014824280ff 0x2fdc30a41f98576 0x1fc2d281a103f2 0x3541f6814b0ade) (w 0x140432486370bda 0x452480230042 0x39fc492407f804e 0x3561668b4f0456))) (q (q (w 0x39fc21a84ad0235 0x225c36387e48237 0xf601e88868343 0x7e636387890fa9) (w 0x12b400b8741073d 0x7e4442887f1066 0x68401e811b09fa 0x35603782cd01aa)) (q (w 0xfcc3f080e71121 0x8ac01e411b935a 0x46c41088bd124a 0x4524853f01aa) (w 0x23da013c07f004e 0x9c279403d895a 0x26ac38240278046 0x1fe01386490042)))) (q (q (q (w 0x380439a86fd143d 0x9c32489ab0646 0x296406d40d58042 0x97436c814a8237) (w 0x46c017823307da 0x29ac70087350f06 0x19244d5830101aa 0x356010807f004e)) (q (w 0x33b4524802f0485 0x2c3c666854b07da 0xd3c150819b034e 0x924326863701aa) (w 0x8c01089ab009e 0xbe03f80270c92 0x263c1728127110d 0x7bc0b889e10ade))) (q (q (w 0x276c6768dbd1472 0x1bfc0e8870301be 0x7d41f68a9d00de 0xbc00082c51992) (w 0x18fc31b8249009e 0x8c280864d0c92 0xf3c017c0270042 0x401386371992)) (q (w 0x296426c404f8046 0x1e34027807f91ce 0x8c6648163065e 0x18dc32682c5069e) (w 0x9c01080010482 0x13e017820e8047 0xbc06ac4ad0249 0xc8c535899a8237))))) (q (q (q (q (w 0xb1c30a81a5069e 0x49e159844e824b 0x257c092846f1499 0x2b433f88b3024e) (w 0x25643f288f71296 0x17b408a811b112e 0x8c017864d0c6e 0x4140278021004e)) (q (w 0x1f5a010c023009e 0x1ed433788210272 0x228c180846c8047 0x28bc60083410282) (w 0x84326863f117a 0x19bc70086e11042 0x26c2013c92b0f6a 0x248c20588a304fe))) (q (q (w 0x2964268827501ee 0x9c60e8a6b0ff6 0x1ed439580230002 0x18fc31b85ed110e) (w 0x239c41080210c9a 0x412011c90b1256 0x171422886110586 0x208431f86370bda)) (q (w 0x9e01180210bc2 0x99413e8e95143d 0x8401185e1004e 0x9e07388308047) (w 0x30745358cdb0f81 0x225c47b80270fca 0x8c010864d0c6e 0xbe2f08028804f)))) (q (q (q (w 0x460e8a3b079d 0x18dc1468023005e 0xbe32680210512 0x272c2378b37103d) (w 0x8401180270052 0x13c59b8114809f 0x8401489cb08de 0x2282014c0270046)) (q (w 0x13e12882651602 0x23945068be30f5d 0xc7c00840f78ff2 0x13c2e2841b01ee) (w 0x18fc2f6881f0ff2 0x18dc60e8a6b0046 0x42027c0210c9a 0x3de132831f0b92))) (q (q (w 0x4163da866f05d5 0x13c0828d0d1029 0x307407b863f0bda 0x84000864d0c6e) (w 0x9e0178029004e 0xa6070845701d5 0x1714228845f01d1 0x17b4014828f0502)) (q (w 0x1e92014c0210c7e 0xfd46ae87a7060e 0x17b4017c10f1bfa 0x29ac01380230c7e) (w 0x251c1458010809f 0x13c13285c50836 0x874010863f0bda 0xfa070c0270292))))))) (q (q (q (q (q (q (w 0x379c00380e5091e 0x18fc4078b190022 0xa3c14181650c9a 0x384535802f051a) (w 0x8431f85ed0052 0x9c0a4821d0046 0x13c20d8010805f 0xa24142827d0b8a)) (q (w 0x18fc2f6821d005e 0x19244e8402f8042 0x13e01081650c9a 0x192400f801d0431) (w 0xa44e8801f8c9a 0x840b2864d0c92 0x9c0a4802f0002 0x38c00f804e8053))) (q (q (w 0xa1c2e2845108be 0x17b4014828904fa 0xbc00080210c7e 0x311200fc0270292) (w 0x8431f85ed0836 0x20c406e88148053 0x38fc24287ce805f 0x19bc12e87c3161a)) (q (w 0x38043da8c230dc2 0x9c0118e290576 0xbaa027ca6b003e 0xd0400886e112de) (w 0x114430882a1050a 0x18fc31b85ed0b8a 0x1784014801f0142 0x10206ec04f0042)))) (q (q (q (w 0x178401180dd04fa 0x1060278a6b0042 0x292c3f783171165 0x374132801081bb) (w 0x178401480410602 0x2d22008c021009e 0x135457e840b08de 0x1f3c3f888cd015a)) (q (w 0x442f0887d1176 0x17b400f80a1009e 0x8c010863f0c6e 0x28c48d4011804e) (w 0x1e3c36288b0803f 0xfd437187a48053 0x99412585ed0f12 0x8c013863f0042))) (q (q (w 0x19bc010826506b2 0x46444240418f6a 0x13c74a801e809f 0x22ec48d88a10612) (w 0xa0c01380230082 0x7e010827d04ca 0x239447b81870945 0x18fc01380230bda)) (q (w 0x4d2020c02104ca 0x7c02040a18222 0xbe5af802e803f 0x8c132801f102e) (w 0x4a200fc021004e 0x359a020cac10816 0x425181d11486 0xbdc07680410e0a))))) (q (q (q (q (w 0x2d7c017832505f2 0x193431f881f102e 0x1060768dec805f 0xbc192864d05f2) (w 0x840088027003e 0x2392051c0230c7e 0x12b41ac403d807a 0x8c3da866f0146)) (q (w 0x178474a87d481c3 0x30040278de10542 0x22ec48d88a10612 0x4400f802f110a) (w 0x28c0108023004e 0x2d741fa87a4809f 0x18fc2e2840b1bae 0x21443a740e39bfa))) (q (q (w 0xa423e85fd03ce 0x22c450c8b510c4e 0x21ec44d88b30072 0x2ef444e8899106e) (w 0x1cd413785cd0bc2 0x37f41c48e010eee 0x13c07080e31846 0x38045218a290dc2)) (q (w 0x18fc00f802f0946 0x8401180270022 0xf8a008c0a30bda 0x7e2ca859107e6) (w 0x8644680bd104d 0x8e21c896b18b5 0x9e46383f3116d 0x22b2014c43908b1)))) (q (q (q (w 0x346c010402f87e6 0x1f41ee820d1926 0xfc4377404f841a 0x1982051c233044a) (w 0x64c3168c7903ce 0x1bba070c3430682 0x77c0df40e3871a 0x39617182e1008a)) (q (w 0x1e42074c50b0a89 0x128c0e287831486 0xf9a07bcdc91c02 0x370451841058756) (w 0x1f5415588ba821f 0x4565e884ce8223 0x200208cce8d1109 0x46e40288090b6a))) (q (q (w 0x4963dc8ae50f5d 0x143a093c22b0b25 0x7f449441499852 0x44687414b91ea) (w 0x16a456c4187800e 0x31ec3a286608337 0x1ac20d0c2a30552 0x2dc6f141bf836a)) (q (w 0xf0c1e58542816f 0x65c0c88510838b 0x106424584668323 0x10c46ec41ef8022) (w 0x7d620c801115e2 0x7e614281fb1745 0x7ee45584eb1151 0x1a2a0fecd1f111d)))))) (q (q (q (q (q (w 0x90e6f483f517e2 0x14aa125c1b71379 0x1a9c0e0425d8ea6 0x1141bb8a8084cb) (w 0xe0c209840d1afe 0x13ac26883eb038a 0x1c1c1d581051772 0x1ed439584a50eae)) (q (w 0xccc18f8b2e84eb 0xccc18f8c8c84ff 0xa160d48e548503 0x5a143c4ad1571) (w 0x27bc65c42298452 0x2002144c9251246 0x1f02145c94b062e 0xa3e3d787bf19f6))) (q (q (w 0x127a0ccca8b0331 0x327c02b42298452 0x7b40ed843b000a 0x28ec1228cb51942) (w 0x18d42d041db8afe 0x162c5fe42bb8b4e 0x1e22166c8d11bfa 0x202c32887fb151e)) (q (w 0x1fea167c7e70ff2 0x5c470342d19a2a 0x94402a821b093e 0x3740e78afb05f6) (w 0x202431a86390c62 0xb9616787ed0602 0xbce3fd83f318e1 0xbde259847d1341)))) (q (q (q (w 0x131a179c2f30fe9 0xc1e5bc8c230bee 0x1fd2185c46702e9 0x320454386f30752) (w 0x128c3c78755043a 0x200c611847d0902 0x6b40e781d51492 0x20243f987e90ffa)) (q (w 0xb3c5e387ed0ff6 0x374405831305a2 0xbcc40286550fe2 0x124c00a8a4883ab) (w 0x1fa43fe82e50f1e 0x1fb402188090fe6 0x202c18982cf178e 0xbec6a58afb04a2))) (q (q (w 0xc04318863903aa 0x201432a87f101ba 0xb3c5e38b7905e6 0xbcc40286550fe2) (w 0x7560158174802b 0x20243fd8477092d 0x1c646eb42d1859e 0x11dc3f787e71926)) (q (w 0x351c53587fb04fe 0x1fe404a88090fda 0x106c3fb840b059e 0x25631986310132) (w 0x1fda172c2cf178d 0x170c2e6841b05a2 0xb9431986310132 0x1aaa04ac0950fe2))))) (q (q (q (q (w 0x29ac23b82870cea 0x1fe416788090ff6 0x201425089891016 0x179c0fa87f70b9a) (w 0x172c13385c1059e 0x18cc0038631012a 0x3743c24287802a 0x19543fd87f108ee)) (q (w 0x179c0fa87f7050e 0x173413482671016 0x1fe404a85c10b96 0x20243198631000e) (w 0x33c204ac015059e 0x19543f88a6b178e 0x7d616788090ff6 0x834300850d1001))) (q (q (w 0x44c38b898913b2 0x19543f886e10dca 0xb3c40487fb08ee 0x14341c3874e84cf) (w 0x26244ec820d0c02 0x1cd439c86cf0e2e 0xc5431182330e82 0x2f1c1338341068a)) (q (w 0x1704128840b0fda 0x7d42e685d90b86 0x18cc31887e908ee 0x202c2c282cf1012) (w 0x7d632a87f10ff6 0x267404080470cb1 0x19843fc8a6b163e 0x1ff44ec829b031e)))) (q (q (q (w 0x4c40487f30fd2 0x202c18a83130ff6 0x2543898bc70fda 0x19543f882cf002a) (w 0x1ddc71d8232841b 0x834366811313ee 0x2f1c3fd880b1012 0x83632a87f1059e)) (q (w 0x1be42508b0315ed 0xdbc40083c110a2 0x11f4062876703de 0x1ff43ff8cad0902) (w 0x18c431b87f30fd2 0x1fec16788090c66 0x99e346802a83df 0x202c10689831715))) (q (q (w 0x99c3fc840b0ff6 0x5d431b86310c66 0x2543898bc703ea 0x19543f882cf002a) (w 0x7be68181ee841b 0x26741068047010d 0x1fb45e381ef163e 0x1fcc5258313062a)) (q (w 0x1fc43fd80130b52 0x1fe4535840b0caa 0x5404a871304ce 0x18dc3188633059e) (w 0xc1c40581f502ea 0x19543f887f914d6 0xb3c40487fb1016 0x1fec5478c70812b))))))))) (q (q (q (q (q (q (q (q (w 0x3745bc4095812a 0x159c5df8d9883df 0x163c61686f90bae 0x1ddc3a4848117ce) (w 0x12844a782f70ec2 0x1ff440085191c02 0x13a440487f30fd2 0xfcc16787ed012a)) (q (w 0x5d20fac7fb0fea 0x11bc23b87c30b8e 0xb3c40486330c6e 0x7d60fa880a841b) (w 0x17340abca6b02ad 0x18c410680970b8a 0x2f1c3fd88090c66 0x201432a87f1059e))) (q (q (w 0x55c404409783ea 0x1fc41678bc70ff6 0x17340fa88050caa 0x55e31886330b8a) (w 0x18dc237847703a9 0x1fec40481570c66 0x29ac58f41d5859e 0x102c07687fb0ff2)) (q (w 0x1fe4535812884d3 0x25c38981d50816 0x7ba04bc01501da 0x18e43188b79151a) (w 0x19543f882cf178e 0x25e04b81f5100a 0x1ba44fb8d150465 0x11dc18541d58682)))) (q (q (q (w 0x7be319863708de 0x202404b85bf14fe 0x25616787fb012a 0xa6c0898e3d1845) (w 0x202c3fd880904a2 0x1fc41678bc70fda 0x29c0fa88050caa 0x9a40ab4097812a)) (q (w 0x18c418080dd05f2 0x201432a87f10c72 0x1fec0ea809703ea 0x19543f882cf178e) (w 0x1c4a04bc1f5100a 0x8340ba80c5818a 0x25404b84770f86 0x5416788090ff6))) (q (q (w 0x25e06180c4812b 0x3163da870907d1 0x305a06ec7f507e6 0x1ddc54385fd1a5e) (w 0x380418a8313043a 0x1fc41728b791686 0x201432a880b1c66 0x11ac1b8880101ba)) (q (w 0x1f0c23e8175012e 0x18dc3f987e908ee 0x25440380150c66 0x1fec23782cf1012) (w 0xae42fc8cd6802b 0x11344054097856e 0xb3c4048095100e 0x1fc41678bc7002a))))) (q (q (q (q (w 0xd2c2c38c1681bb 0x46a089ce010e6a 0x5406e86551c66 0x561678809012a) (w 0x1fbc1878bbf0fd9 0x174204ac7e90ffa 0x3664292852304e6 0x3762b385cf0bfa)) (q (w 0x9dc04a82d70635 0x1bcc36e80dd012e 0x1db42b385650df2 0x1de460b87610f06) (w 0x1fa43fe8e010942 0x1ddc2e789690fe6 0x202423e84811c02 0x314204aca6b0ff6))) (q (q (w 0x29ac04a8e010226 0x25640485cf0ff6 0x5ba06ecca90aa1 0x89c33086970d62) (w 0x6dc6fb89d30442 0x31043af85c48227 0x14bc61e86148237 0x187434441578ca2)) (q (w 0x5d61a48bca82df 0x2a920c3c5ed030d 0x91459c8c6f0502 0x74430e858119d2) (w 0x7d60f689da83ab 0x214a106c5eb1949 0x8860a781531afe 0x3282113ce4f1005)))) (q (q (q (w 0xf640b182698386 0xa062bf83350caa 0x1c406f805519c1 0xc846768a33004a) (w 0x1c619a81690386 0xcd40ba8bf517d9 0xa1e32a857f1ad6 0x32ac3cc82270ff5)) (q (w 0x127c4dc878d1ca2 0x29ac14381a71476 0x1c60388281028a 0x1c419a8b8506a5) (w 0x1c632a857f1ad6 0x28ec0d382d514f5 0x15fc32a81470646 0x2752038c0710502))) (q (q (w 0x5d46508a3b0386 0x35ac19a8071196a 0x2fb2038c6550afe 0xd545748075034e) (w 0x19542bf8d6b066a 0x1c61408071034f 0x1532113c4ad1bf9 0xa062c4858b0d42)) (q (w 0x308c27083fd0ddd 0x3746d38d9a850f 0x37630e81d10b02 0xb3e1918cf905e9) (w 0x138425483f10df1 0x27dc50c84831846 0x21420442d18f6a 0x1ed439580fb0982)))))) (q (q (q (q (q (w 0x1c6122807085ab 0xa72172c5251a15 0x187460342f38566 0xc2e1f98c1485ef) (w 0x23cc56f8d551059 0x58c0cf8d00861b 0x2d605a813e8637 0x245c265849b19b5)) (q (w 0x1294383830d11e6 0x2de209fc7bd124e 0x30ac5bf878704f2 0xcb61568b78861b) (w 0x514604432f96fe 0x11f461143318caa 0xfec0ae85090de6 0x31dc6ad822f07fe))) (q (q (w 0x124a1a3ce010dc2 0xb6e2608b7905b6 0x1e1a1a4c59713b5 0x2f4456d435f8b9e) (w 0x5be199816e86c3 0xdb61848beb1801 0x37a21b9c4eb1621 0x12645b1438193fa)) (q (w 0x173c12c87790cf2 0x12a425589f28707 0x337410182e08723 0x6dc436439584b2) (w 0x96412981128733 0x12941cc86b50eae 0x186c09f4113893e 0x11a4322846484a7)))) (q (q (q (w 0xd4c0d38e44873b 0x5dc0bf8aee834f 0x2c1c42d88ca8743 0xbfc6218215043a) (w 0xcdc64182fb0602 0x395a1d4c93d0c36 0x382442d8b79045e 0x10c42e893b11be)) (q (w 0xbfc12882d3031a 0x186c41782fb0602 0x1efc19b8171112a 0x10e1d480050312) (w 0x1c9434285bf083d 0x241c4ad80110726 0xc8c16980a7017a 0xea40b880431196))) (q (q (w 0xbec2d488f5105e 0x186c17f8251112a 0x2462021c005066e 0x23d4019c9510066) (w 0xfcc49441898b02 0x15fc4ab88f50312 0x25b44ab40438086 0x52a0c4c21d19da)) (q (w 0x35f42358a3308de 0x6240c28025005a 0x2f4483895b0022 0x16a442d8dcf014e) (w 0xbec44a882f0602 0x232c19b861b1906 0x24a45cf8c148297 0x31ac404895f1b7a))))) (q (q (q (q (w 0x186c17d814b0646 0xbfc02189d7066e 0x2f54021c3370c36 0x1dec10d414b800e) (w 0x16cc483840b13f6 0x13ac250876d07ca 0x18ec31e89511232 0x52c17d8aed0c7e)) (q (w 0x10c09f8949066e 0x2d1c1f2414b84a2 0x25441c98919120e 0x329c57686810c76) (w 0x10c09f8949066e 0x98c04c8cbf04a2 0x19da0c4c14b0e66 0xdcc2ea8c73031a))) (q (q (w 0x232c4af8d7d10b6 0x1b444048b95064e 0x217449d882f1252 0x1ed439583010402) (w 0x35fc1d5854303c6 0x10c09f84eb11ea 0x86e25287571292 0x86a117c61f04e9)) (q (w 0xbb40a5873304c6 0x252427585af0312 0x12843b68043027e 0x344c4a8891904a2) (w 0x150a0a5c043154a 0xeac27585af045e 0x24644a8876d0eae 0x187425084a512be)))) (q (q (q (w 0x23d442e893b11be 0x2524128814b1946 0x139a0a5c043027e 0x1d5c2a18bb90c3e) (w 0xd820c4c3ab094a 0x1a941bb86a3189a 0xeac2a481bd1576 0x24a210dc4a10e92)) (q (w 0x103410d8045163a 0x15842b181890826 0x152439587570a86 0x24641d587b5094a) (w 0x2c5c4a884eb12be 0x2524021813f0296 0x80416b893b11be 0x52e0e8804391ea))) (q (q (w 0x52c47a80ed09b1 0xfd4494421b905e 0xce10d88f50066 0x1efa0c3c187027d) (w 0x7bc11940338066 0x23141af88c68437 0x1e0c5cb422f919a 0x8ce700873f0252)) (q (w 0x1a42169c5e9137d 0x35dc4a642ed83ce 0x2d607d80b48753 0x64c12c82a301c9) (w 0xeb62f6813e81cb 0x4fa1dec5e9027d 0x170409f43bf8b86 0xf562e2813e8787))))))) (q (q (q (q (q (q (w 0x17921eec619027d 0x16fc09f43e58b52 0xffe2de813e87f7 0x1082136c5a904d9) (w 0x106409f44098b52 0x106e2d485ee8833 0x2a92210c5df027d 0x16a465144318b52)) (q (w 0x10e6624813e886b 0x4fa21dcd05027d 0x16a46c644439a8e 0x11463c5813e889f) (w 0x20e222ac5a918bd 0x1b5409f44578b52 0x11762d4895488b3 0x4fa22fc5a913f5))) (q (q (w 0x12e409f4035806a 0x11a62d48bd488cb 0x4fa236caf7027d 0x16a40a144739cb2) (w 0x11fe2d489c48287 0x301a242c5a91675 0x16a420e44898b52 0x12762d48cb2883b)) (q (w 0x4fa25cc5a91b15 0x215409f437b86f6 0x132e2d488e2898b 0x2f5a267c5a91191) (w 0x16a462744d58b52 0x137e2d489a889b3 0x4fa008c011027d 0x9fc09f43df87be)))) (q (q (q (w 0x46e08d813e84ff 0x2eb217bc5a905ed 0x99c09f44e38b52 0x4fe169813e84cf) (w 0x69a169c4eb1afd 0x69e32a857f048a 0xa22283c16314e5 0x173c2fe42899b8e)) (q (w 0x14861f682f08a17 0x149625284eb1c09 0x151229ac8ed11de 0x12943ab8ae51b8a) (w 0x18fc20e8b448a7f 0x1394454454b8c76 0x14646ac454d9156 0x164c1c585908a9f))) (q (q (w 0x22a474c887a8717 0x96426745539156 0x3a6443e456590fa 0x2ab22b8c8c3118a) (w 0x3fc0a045738602 0x15e630f8dfc8aeb 0x17720cbc1971cc5 0x19a43b787530522)) (q (w 0xa4615182a90d26 0x9a22c3c2231825 0x9a60b1857f066e 0x1626156877d0bf9) (w 0x162e14d89650531 0x21ec4428bbd1025 0xafc162800c8b27 0x11bc59588848b2b))))) (q (q (q (q (w 0x40e08184be8b2f 0x89a25fcc1f1659 0x38e4494459b87e6 0x168615683408b3b) (w 0xd4c1a686310909 0x16a62078b628b4f 0x2b2a2dbc3ab1231 0x157429245b995c6)) (q (w 0x247c113890e8b77 0x59c0b6816b10c6 0x24dc1f988ea8b7b 0x16f41f68d81123e) (w 0x2d0a2dec6430c66 0x5b40b3883d043a 0xd9c20245bf82d6 0x140c2df82bb06d6))) (q (q (w 0x194453245bf8a0a 0x16f42df82a11a22 0x5ac0b68167107a 0x247c25682cc8b7b) (w 0x5ac453883d10c6 0x16f449b816d02ce 0xc3407142cd921e 0x1ab45a88baf046a)) (q (w 0x235c42684f712f2 0x5ac0b68167107a 0x24dc7008761123e 0x355c4fb88eb0b7a) (w 0x5ac0b68167104a 0x140460c8933123e 0x38e4a082cd0a0a 0x1cd448f8b5111d5)))) (q (q (q (w 0xb362de89371c02 0x49c2c883fd032d 0x235c42684f70c4a 0x210c46c822b123e) (w 0x5ac0b68167107a 0x38c5248e010ec2 0x250416685bd126e 0x23ac2cd886281c7)) (q (w 0x243c0b6816b02ce 0xd9c5f94127926e 0x1954282850306d6 0x21d2071c0e3024e) (w 0x101415d8197843a 0x1414281836b06ce 0x5ac0b3892f1116 0x38c2bf887102da))) (q (q (w 0x8b443a40e3824e 0x38e071891e824f 0x18e420898100c5 0x210a099c1450265) (w 0x59e4158817006e 0x5ae56884c316ad 0x5aa0b6cdb9102d 0x33e45c4416b8802)) (q (w 0xaee07183230666 0x91419885951401 0x38c19a81450d92 0x4cc08d8130859b) (w 0x2604459411b828a 0x1e0c31488311236 0xd9e3da8e010cde 0x2444454813d1295)))))) (q (q (q (q (q (w 0x2a6a1b5c8271242 0x209c409881502f6 0x130e250866b1b9e 0xca42f3809f0235) (w 0x225a08dcc4107aa 0x221c442887b027a 0x2f4c1ea413d9026 0xf5601a80a11882)) (q (w 0x2841f0832b0aed 0x30d460b892889ef 0x13dc25384410696 0x27dc2618a491b4a) (w 0x101c21887b50e56 0x130440a4501973e 0x14041ea45038cf2 0x16c02e806908de))) (q (q (w 0x130c1ee405b821a 0x2ce40918a4909ee 0x19045668c1d1626 0x101c02d86310c7a) (w 0x51402a805d021a 0x263c034848b0922 0x130c524405581c6 0x16e01a86311812)) (q (w 0x81c1a580631215 0x6b433789f70d6a 0x1cc03087b5093e 0x1aa02ecb9f1492) (w 0x14044fb81ad0696 0xcd412089e30f6a 0x11bc5cf805b00ba 0x2b4c2488035094e)))) (q (q (q (w 0xc8c09983db091e 0x4c4194832b001a 0x38c4c78069028a 0x34c06c845b00aa) (w 0x31c06480a708a6 0x19341aa4055800a 0x191c1aa405b8c6e 0x16c5a2805d8c66)) (q (w 0x3420480eb0346 0xca419580350b2a 0xda403481310266 0x34e071814506c6) (w 0x130c52483350425 0x10cc0998051009a 0x2d12026cb45014e 0x34c1b7804d0832))) (q (q (w 0x1406380550192 0x29e402d805d01c6 0x51401d819d0346 0x13600280c701ae) (w 0xd2028c0e31069 0x25cc01f405b8812 0x1340288145026a 0x1652026c005018e)) (q (w 0x51402680eb15e6 0x38c02a8005018e 0xeec5f284c2809b 0x1cc09b8061006a) (w 0x8f403381eb1492 0x3472030c145069a 0x81c0d684c30666 0x1ce053849f0d6a))))) (q (q (q (q (w 0x1ad41f48dbf0411 0xdc43da849f0e12 0x101c5cf836f0746 0x1cc01a813700d2) (w 0x340d282411492 0x29c1a6821d00c2 0x34402a81450192 0x13404f809d019e)) (q (w 0x1860718005018e 0x21d40bd80630735 0x19bc35a813d06d6 0x292405387b5093e) (w 0x1532031cb9f0646 0x110c029825906e2 0x74c02f84f30aee 0x17dc4a7405f81c6))) (q (q (w 0x22b445888b3098e 0x1ce44e88a31142 0xd9c2fa8dcf105d 0x13a402985110ab6) (w 0x96408d844308c2 0x17c10b805900e6 0x4f41b5829d053e 0x2b341958301014e)) (q (w 0x5c45cf840700ba 0x12843a4866b033e 0x302431a80571a4a 0x4b40318241066a) (w 0x154067809d013e 0x51406880510192 0x1340978005018e 0x38c03083231882)))) (q (q (q (w 0x20c45af8450809b 0x4f428184c1103e 0x68c566805d173e 0x14408f859501d6) (w 0x514180832b1882 0x14e071810d01da 0x7da02bcdcf1025 0x292402b80598982)) (q (w 0xb141a6821d0482 0x205202fc0ed028a 0xd4260849304b2 0x3b410e8058806b) (w 0x28202cc0a71492 0x29c15080d1006a 0xfc4b980a0806b 0x8f40068d4f013a))) (q (q (w 0x51401a834d00b2 0x434029805f01da 0x3240638055009a 0x15c07180a7000a) (w 0x14bc4f6404d814e 0xee01d840480a7 0x15bc01d818b0355 0x145878e45199a)) (q (w 0xd54325834d059a 0x19540a282c50492 0x2d1421b80ea8077 0x156071898f06de) (w 0x6b402b86b106d5 0xee41f0855507da 0x1660348ccf0ade 0x16427984c30885)))))))) (q (q (q (q (q (w 0xec29881a900aa 0x1741aa864b00a6 0x9245c6826b159a 0x19540a28165058a) (w 0xee16680011492 0x353c248848f0a71 0x4ea02ac005050a 0x353c4c7802300d2)) (q (w 0x38c04e8005007e 0xe5c02d84628047 0xd942478d5301d6 0x27402a802306c6) (w 0x91c323864b001a 0x19540a28a0106a2 0x38c02882cd0002 0x3b401a8056801b))) (q (q (w 0x165403a80670262 0xec028800d01a2 0x3240638145009a 0x1607180a7000a) (w 0x15fc19a857b17d9 0x127a006c0e30caa 0x38c1b74023996e 0x3e071800e806b)) (q (w 0x1e5201dc0e30929 0x38c563403f81c6 0x1460718bca809b 0x119202ac0e31b6d) (w 0x38c4ea405781c6 0x16e0718c1080b3 0x2202fc0e319f1 0x38c167400981c6)))) (q (q (q (w 0x18e071817480c3 0x12fa033c0e303a9 0x2c4179406981c6 0x1d61d0829c80e7) (w 0xd541a88241192d 0x1d8204ec121066a 0x3cc06d409f9c02 0xd4c3fd83211146)) (q (w 0xb1c5d1823d0242 0x194c19a82c10592 0x2c607986788143 0x145c18f837b1146) (w 0xc043fd85911746 0x27410e8241047a 0x27c050835506a2 0x2084443833514c6))) (q (q (w 0x248204fc653124a 0x2494050c21d1a56 0xafc05240c79252 0xf0a064c821110e) (w 0x9ac04c8d990b9a 0x13a431884391242 0x70c0f6854500b6 0x249419a8215035a)) (q (w 0x16e11e82a11252 0x327427486310885 0xcd40d682110a8a 0x5c414c82511942) (w 0x8f4150833500b6 0x19ac4c48a630892 0x2e8c25187550942 0x248c443809f0192))))) (q (q (q (w 0x94466f88a280b7 0x48422183210ff6 0x18f431a84f106a6 0x8f4410833500b6) (w 0x127c338892b0892 0x16e04f80c91746 0x16c2e78d991241 0x249449584a11312)) (q (w 0x16e150809f1252 0x208402d82c50149 0xb942c8405b910e 0xb6410e87591a56) (w 0xa346618787069a 0x1d841df84430b9a 0x266700878313ba 0x242c1808a6b01ed))) (q (w 0xcd43188351013a 0x13cc04c409d9256 0x24ac494891d1092 0x16c451809d14c6) (w 0x2664918925013e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,14794586003383372562438),(2,869281049879920779),(4,869296444452053127),(6,596745436247970294647456243865),(7,98967590600851),(8,14967038066),(10,17248256028),(11,1072086299601892661888882589727),(15,111230030895605706849525808),(16,6845816855),(17,3221610538),(19,1080969470195408960),(20,77380440041902439099179208),(21,9076798002144061571207),(23,8855274878243026100282),(24,98967590600794),(25,136351992635512),(26,14228750536),(27,136352327213086),(28,1116998273186873401),(29,136903761952921),(30,6510321742),(31,98968060395688),(32,1269791),(33,9150427329908933083256),(37,12483035167),(38,869293696008708231),(39,188022394642514),(40,71938207561566033504755880),(41,77380440019370694583591065),(42,98967590625448),(43,6936818041063652671602),(44,75264413790486196592697516),(45,72544183122400691205963872),(46,1112495223182065824),(47,77378373754336013838426265),(48,633883637795516125613051297945),(49,71938207561566033437589665),(50,13651113095330943262770),(51,8670839013837727195278),(52,71939683305591681538424974),(53,131957099593770),(54,183634549883004),(55,655390),(56,8892384591956231446619),(57,11437526309087280939033),(58,421967250820813811770522984700361306193930),(61,673516761516104833596112601096),(62,5839052830),(63,10469769247),(67,282270278373146871828672757766),(71,9224227824150619807891),(73,74357129233564151586283658),(74,9150287690829002579996),(75,284383374490720373382679385148133515967118628992000034),(76,334877730636638743855421205102836788756531),(77,128651182596171),(78,621504237181247340885056421947),(79,75264487762114474132373600),(80,13577600841912312234080),(81,1010265462141132823407404638274),(87,14362542103),(88,4243021385370123362333),(90,1288079527045750803),(91,11437373171306787553299),(96,252231818252902422),(98,5369356358),(99,13577920662911092359264),(106,131949784735835),(110,1080993118353318063),(111,1204367),(112,7870515857365382719099762832277538),(114,427413762655321143917864083924467887513646),(115,3691241497),(116,60150102410084754279964678472482504744),(119,123623216890473809235402781),(129,4243160996958571937803),(130,1504261105521393743),(132,1825580289944514897476308764278790),(135,102265050619931),(136,864774697379110967),(137,20771479611373917140677596261455773727),(138,128657222402127),(140,102258205515803),(142,792357191787861738693599961144),(146,1053901691734540304),(147,508963386433069073),(148,50583642456090),(149,1080992563899138127),(156,157233854013465),(159,9445854480805909438578),(160,19193389082),(161,136347294523470),(164,59485062437019639940397353020015870024),(165,9150643509288452178040),(170,1523808),(171,75264709154593297802068137),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,1117024661869035577),(176,99515601338502),(179,1117024661868503070),(181,37783101309056312618123281),(182,136352327237662),(183,9076883580982811697339),(192,12470512453119216607250),(193,10847144907794660253702),(195,118207567519858),(196,37783175096033157212422223),(200,1612345298024603689),(203,97313691721775),(204,13873068499366673055774),(205,9187586566721338155123),(208,64473683330876377718920003313610309666),(211,72846414577307098084139168),(221,13355924648406880313355),(222,10994520702001000833034),(223,463903200903553035),(224,10994736881380184383498),(226,1630361895557537869),(227,71939757092565777353384104),(228,6510207006),(230,1117024659453444193),(235,11806479223652350386231),(236,1116994970222583835),(237,5050929130655008919965213956440239),(247,9482572292279950385241),(249,96723215717230329721217079),(250,72846377670307601288913069),(252,1067457027952148576),(253,1053944575104409658),(254,128650578780214),(255,16106922014),(258,11142342363015744405542),(262,16712130646),(263,1966110),(269,106394954698379647324528732),(272,1630431714076123171),(274,193520556769360),(275,68725987041360),(276,30225580753343275612758033),(279,72544183117861903179186236),(281,37783175028475312430604314),(284,1585333595798102089),(289,31133418915283601272782865),(293,91277847448039477437923375),(294,100954161428872561898938438),(295,105565599039519),(297,16845856882),(299,98967590600720),(302,15053083657681976754216),(303,11289668611578937106450),(304,11289920815357093109778),(306,14905446625006609326090),(307,5071216493529679989141502619082866),(308,1085470326346080429),(310,98968060182643),(312,1058468520059568296),(314,2332742054721878788405404268773410),(319,9224241334399343476850),(320,170161290386944800003544789032789858385954),(323,123315045795672343192469570),(324,13356523701926863134816),(325,85768752603197),(327,13651707570480413556752),(328,276899572657911084732245871725231149004965029429477410),(349,77378373740808171385200786),(350,2434136759790973803798492227059736),(360,123314123386406114666496025),(361,109412029908202684592807978),(362,50032745373715),(365,2398342472750273388566),(373,157242646298655),(374,277331515939561726011110653986),(376,193520556802128),(379,71031402511887020007440499),(387,37783396411922746918314044),(389,563012082338488349),(390,8295815047059457006203898740146210),(397,589330189457326991202948866217),(398,2515266397298923014271456770277404),(406,66524816048183),(407,1012672735531866483567460941858),(408,8892199934474696499353),(412,105565935583279),(415,11806479192865622130736),(419,20771641853318679663114805925367791633),(420,8892398124745547440298),(422,869298094524989600),(427,1085473625149415478),(428,19194658940),(431,4612231017211802509372),(432,481935193277063238),(438,63144820804757237320623140408467660859),(441,896306371617738378730550288463),(444,12027664488512367419398),(448,6775032983679258392679767895302175),(449,37783396492986988374745143),(453,61146921975065661993044060364001869858),(455,13356523701925722046506),(456,117269494288334069109948482),(457,9076798001593969721478),(458,6369444173129812637842476311650351),(460,20771357899574858552920570202153041951),(462,972895731106496662),(463,193530153369654),(467,1116961431427178526),(468,1117024664687558761),(470,16577650802),(472,12765628834200420605963),(473,12175256457150223441930),(474,262473514573395310948597170186),(475,4549806655356813774617112663118893514687528970),(478,16712130674),(483,13429788193594314154028),(484,34714767393885933500583382057903757640672481845282),(487,16107405409),(488,1540279456911376406),(489,9224444022773874532522),(491,131948911910951),(492,77380144857965164930400428),(494,16846250098),(495,9224389968580612087922),(497,131957099700302),(498,134704402956403),(499,183623811194954),(500,183623811194950),(501,183623744045126),(509,124808731189362),(511,135804921208946),(522,12470404365078758055954),(523,14020606488578863251516),(524,118211795902578),(525,136356019486835),(526,75263823598273475072557171),(527,594283158614237235012905025690),(528,136905641074802),(536,1859699),(538,9224214306202697425011),(541,1099009712664731762),(542,124523824041332732282282032),(543,292764765326139414),(544,1558374126413906012),(545,75567014418984648584872050),(547,4612122917624860860447),(549,68723839205405),(550,563016481593032760),(551,1080930438875078768),(554,134704738500723),(555,9150665987699942031416),(556,74357830295411193424625778),(558,111834788980406319745728562),(559,9076798001589473304691),(564,103915862507635),(566,69955694489685184269945350939214274598),(569,9445854491253283381362),(573,4990022473165680667865277316849738),(575,9187586566719794389107),(577,123314123386405014953541657),(578,75564874335441879748132979),(579,9039909001651069100059),(580,75564874335441879412588659),(585,30790016974870),(587,66528238829624),(590,134702188085363),(591,432),(592,420),(593,416),(594,424),(602,123314123386407213708361757),(604,134704335847539),(608,2080587798),(610,1085498914386649202),(611,563013731606028348),(612,1585403418746036311),(613,13651644574513335222322),(614,837722863112421434),(615,8633940981403917746226),(616,12765628834750780792858),(617,9445602263284059447449),(618,75564874330928932191354995),(619,396364600662286361),(620,119311172780147),(623,72544182798103029892923440),(624,6510280784),(625,116010557792371),(626,517972787932479526),(627,63779392733266),(630,194620672491619),(631,194621209395299),(633,1917155),(634,16712130787),(643,77380144857965161776283817),(644,122408351372412926619615298),(645,13872514559911175979064),(656,193528073035868),(657,2535600816102142132265419658395682),(658,517973337956999210),(659,13282160193960348811304),(660,12618009843414642122777),(661,13282196226605859799080),(665,74962477695183292504662166),(666,1053905541971689514),(667,131957033337000),(671,517973337956802602),(676,58830449360938),(677,75869282632262419310248051),(678,8633913959253377761318),(679,108203325485551235583762470),(681,108207494769468566795665455),(683,35737819283481),(690,8633940981403917746235),(692,13429734148749316948012),(693,4103505916690493054526937070523963172245274690),(694,1010267275345448851108805279782),(696,108207494796490164559937583),(697,1711498163213279348),(698,157236269932555),(700,563014282167197776),(707,32702437332454480851705718958408879864043574444066),(708,4464634540573453680695),(709,767611684168065468537604784168),(710,4464621025927824416824),(713,1523766),(715,1777718),(716,1157554312018518155),(718,16643981405),(720,1441218405574606903),(723,477902286077406522610403246195),(724,522480784801194034),(725,37783175050993310567456799),(730,544999334170386520),(731,1116958685466845259),(732,563012083009683516),(733,4612203994514123972650),(749,19940793260981850140194676532354359330),(750,921139219441970303187357696050),(761,11437526317883373985814),(769,247607957531442168561255333919),(773,9187577559522553233577),(777,9187586561773535690869),(812,14351864145614343323654),(813,13651153631026661179442),(814,14499438098204019736582),(816,14315123789751604543522),(817,2312442301262406305528384630046738),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(823,3514655),(824,3547451),(828,517946946456313882),(829,3514641),(831,409860005374976025),(833,3318043),(840,277331515939561726010775109666),(842,2434136767347830231678982132613144),(843,3187043),(844,10884029392041627942946),(846,3186987),(852,3350827),(853,68727262249052),(854,62128917250127),(855,684577933377290287),(856,56628540203050),(857,113648177709828263574847544),(858,3547439),(861,117570471193471488694116358),(862,3186995),(865,3350835),(868,8892199942721302167709),(869,5608057922228349820951),(871,3547447),(877,14020088509750865256508),(885,3547457),(886,3285329),(887,123315045737123898500644930),(888,3318099),(889,14942313105852063088706),(891,5192841610489794583762768982392980),(892,15052993570294320398402),(894,193530690732129),(898,16644243486),(899,3481935),(900,3514703),(903,3187027),(909,43435675926559),(910,3514711),(913,102262903136283),(914,9224480054869159846063),(916,842269349062525062),(917,3514715),(919,2515266406971510306941989988876316),(927,32989308665882),(929,1053922586415644778),(932,3449191),(933,3481959),(938,3416427),(939,3481963),(940,563012083009732650),(946,35738154885145),(949,3416435),(950,3449203),(952,297140974714950986839901093940),(954,1245280),(956,563016481593065532),(957,9076798001593969860743),(963,563013732679901244),(966,106115557187614),(967,66524816007216),(969,4243215057748501389391),(975,481918149437308975),(980,563012083009585200),(985,20106885878558996460207921833785753627),(986,428),(1001,1053944571010342955),(1013,563012080190840879),(1032,8228117154419229040793),(1042,98967590600734),(1056,131944684052510),(1057,62126769504303),(1061,1950190583201185818),(1064,2454431560583041301546289728946210),(1068,12987052816778924777545),(1069,4362567728),(1074,1085496717980688557),(1077,562985691509047338),(1079,75567051276441802310688958),(1081,463901001410535466),(1082,56628540211247),(1097,12885426198),(1103,14362820694),(1116,436884902009831455),(1120,53332421484570),(1128,68723839295536),(1132,62126769537071),(1134,594245071879327059109264850984),(1148,1504334231299113039),(1150,35737416622110),(1151,13208337187768711716937),(1154,75564874335441879479566483),(1175,98967590600806),(1180,71937986142083756361736326),(1200,95665095704625),(1207,3383583),(1209,1810633),(1210,9187564038827596390553),(1211,211692274780987414),(1212,4612194984015663063088),(1214,1585335794821431325),(1215,5192876272810894596925715515646058),(1218,68725987016733),(1219,1032479775976032704315389599826),(1221,5192893617573557248911475242180664),(1222,837722313356206107),(1224,481941788937347119),(1225,35737886384145),(1226,50031738740758),(1227,102261426741275),(1231,13909362977973501091862),(1235,6107160605),(1238,131947905556510),(1242,105561236906014),(1244,3547423),(1245,1058448728514674830),(1246,11142297321521979711530),(1248,75566645434563578962501801),(1249,1441214007528063023),(1252,86441775180671684450902047),(1255,157236270161951),(1260,11437526296992653131814),(1261,8892380086706598437034),(1262,14020088512500382261301),(1263,13577348635934796931113),(1267,9224227823600259276827),(1268,1558363129284288590),(1269,725165861937872960),(1270,9445854489604284416153),(1271,128650578780256),(1273,14315123807345938333762),(1274,3121505),(1275,3514721),(1284,3416379),(1286,837755294678491163),(1289,71937986142083755489321094),(1290,3481903),(1291,176474837868582),(1292,1585320401255915597),(1293,1504264404458922058),(1297,1558374124400640092),(1298,136353803870262),(1299,3579064714900986707990),(1300,3416445),(1301,9445854496201354182809),(1303,136352327532601),(1306,13356005721448724906026),(1309,1085473625686343855),(1310,3383631),(1313,3416411),(1316,1425454),(1319,1053928081825734717),(1320,13208413754460270542886),(1321,1053905541636317214),(1322,13577884630810639474718),(1324,85768349671451),(1326,864726316048834582),(1327,77380403125895195037925544),(1328,102265051201563),(1329,131957099700320),(1333,1278045),(1335,1012672735531866483567863734306),(1336,111834271913060480337002546),(1339,6040182823),(1341,633900262407333436651174461608),(1342,9224227823600730022042),(1345,2028471242300489109506482273075206),(1346,2170465435547780508135207559380998),(1348,13872496542762679066649),(1349,136347294523422),(1352,135797739929686),(1353,9150639008432972570679),(1354,135797337145398),(1360,135797739798606),(1361,13208332681418425950255),(1363,14020088509751603503133),(1364,9224444022773874122891),(1365,9224444022773874245741),(1368,11806461178466844139537),(1369,114856808354456190638047292),(1371,11585073225236054728730),(1373,163425616307353245215308726278),(1374,1819518574713471015),(1375,544997681681326127),(1378,66528306159694),(1381,14020088508102268911676),(1383,27202970889757340920266758),(1390,1053947873639292992),(1396,9445602264933125718176),(1398,1058449279075868826),(1402,1360149213027319825),(1410,864757656761294912),(1412,563003285842837578),(1413,2028466290842674116885172300431366),(1415,8892402629997260972201),(1417,77378373754336014710841497),(1419,1058448728716075162),(1420,9224475523229637058730),(1421,20106885878558996460207921833785753618),(1425,13577312604388663763017),(1426,13577312604388730871887),(1427,9150638968851158327395),(1435,68725987041368),(1438,9224241334949502075034),(1439,1116998264395530256),(1440,11437373169657520209951),(1441,4362534960),(1442,9076798002144061571272),(1448,1585329197751697487),(1449,13208413754460270772294),(1452,136352327385145),(1455,761886),(1457,63779392602162),(1460,633900866870243244516457177261),(1461,77380440041904637585326233),(1467,117653784223767),(1468,4362567736),(1469,1288082823433150489),(1471,123617277192009961460531234),(1477,1585335794821455960),(1478,9445602263283052814489),(1479,11437499272096421175318),(1481,37783396411922745173442591),(1482,9224241334398605303962),(1487,1966161),(1489,98967590600800),(1490,277331515939597768003812868140),(1491,517249969260297448407461202620828797698114),(1492,2535581007851665260734022372622370),(1493,247605539200129040543652315146),(1496,2312442300355490579888528234397719),(1498,12765709898993713274909),(1500,481935743771099215),(1501,247606446115881703097323814922),(1502,6107389983),(1503,123617129618052973334986786),(1504,14020088509751939129436),(1505,11806974655902626881592),(1510,1630361895557636173),(1511,13318999609771288756258),(1512,335),(1513,136355885252797),(1516,9445602263834016809136),(1518,8670825501939333308555),(1519,75264524660114467851730974),(1522,1058452027854921882),(1523,13577366650333038387277),(1524,9076798002144060530711),(1532,5301854230),(1533,75567051312481046032531646),(1536,1441220604597854264),(1538,136344676868153),(1540,9445602256685983072409),(1541,130304208887976),(1542,123314123386405015691821122),(1545,487304290122605574901487157182466651111458),(1546,68725986951197),(1547,563016481593196636),(1549,9445602263284059603117),(1550,9445602264933125562521),(1553,6510313560),(1554,13651153627726985224245),(1555,14020088512500852293692),(1558,13208413748962376736809),(1559,157236001693727),(1561,61149538735237690344213275016021549164),(1563,517249969341432039186687935647780430217282),(1564,12482887707),(1567,10551947485560669921311),(1571,1338782651207984607975840436797446),(1573,19194413180),(1577,6510321680),(1578,1080966172666748955),(1585,131953543487662),(1587,8781505959783715496071),(1588,9482711950601267404939),(1594,123615100291544634567647238),(1595,1441220608355999797),(1596,14020966716625669070901),(1597,117269494144196338226946082),(1598,122407096840658888262115334),(1599,13429788193594314203180),(1600,122105197422654854925770786),(1601,9224227823600461496474),(1602,98967590600758),(1604,14020228126288189939772),(1607,9224444022773874245770),(1608,1112518315744772234),(1610,77378373754329416634466457),(1612,1112495222980583577),(1616,8781505959783715651752),(1618,1753174),(1621,157236269932573),(1623,977399323082367033),(1624,77380476935391136340992175),(1626,9187564047075141615785),(1633,14020088509751536082989),(1634,1585333595798208599),(1638,8892402627796627103920),(1641,1612398074918617126),(1642,2089335797133173826439968242941962),(1644,5192893616363598330599663195250854),(1645,53332488609809),(1646,11437499272096421175334),(1647,11585118260681968443421),(1648,57430913249738698364502162),(1649,12322888965331752706065),(1651,6442836007),(1654,8892186424225972961446),(1655,9187591041181961060522),(1658,9224227823600730022058),(1662,105559626547264),(1665,321),(1668,111834788462426939776712734),(1673,1058470169796796554),(1674,10469777501),(1676,83568923762711),(1678,57430913249738698364502167),(1680,131947905556534),(1684,71939720199083128163524777),(1688,579393721486876025016562384936),(1690,6510321694),(1698,1085473625149415454),(1700,1121502422637977753),(1704,53331750412342),(1708,13208386729564038815782),(1710,85768417189916),(1713,9187564047075276095664),(1714,53332488609822),(1715,12766200791903456444442),(1719,136347764269161),(1722,75566719235055623102365866),(1727,13355924648408021327914),(1732,124806650757288),(1737,1116961434917298230),(1740,13872496542763753201720),(1741,1058449279075877039),(1742,1012654900665982928595003260938),(1754,1053941280395296874),(1759,5234876455),(1763,7181434955),(1766,9076798002144061022343),(1767,253974),(1768,128649035137054),(1770,136347495292967),(1771,12765561280206010277919),(1775,1441214007528095791),(1779,968367938397724810),(1780,19193389078),(1782,253978),(1784,9445854497298784886873),(1790,6510313552),(1791,71937986142083756294520967),(1792,413),(1796,117570471175457090184601610),(1800,131947905630289),(1801,891425031574052344718489354278),(1820,136347495702621),(1826,77380144857965164930506928),(1827,104580717175522187203534930),(1828,212942008510136900825406062598),(1830,9187527986388124172342),(1832,157240632500302),(1837,3154436112),(1838,105557411618858),(1841,20771215915288153484462613428554760226),(1842,238050106335263),(1847,77380440041904637786628249),(1854,9445854497302811844697),(1855,8855000166913167458335),(1859,864759854442086464),(1863,128649974784093),(1868,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570649 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a2052c0a100b9 0x249470087610142 0xca427984428193 0x337c3fd80c9069a) (w 0x19c449588210132 0x38043b080a5093e 0x228c04e8a631252 0x248c492809f00b6)) (q (w 0x1cfc080890a8133 0x27612888a30602 0x274050c0a10699 0x298c49488210132) (w 0x249402d8e010ec2 0x29ac2dc4099813e 0x31c1a683010646 0x1d84531892b0132))) (q (q (w 0x249404f805b1c02 0xc0405040999246 0x38043b0809906be 0x24a402d892b14c6) (w 0x16e4918925013e 0x167a04cc335034d 0x34a40fc8ba303ea 0xd4c57483550132)) (q (w 0x16c32a857f048a 0x3f403a405b866a 0x128424984c10cd6 0x235449082691146) (w 0x2b40ee8887123a 0xa8402c82c90fae 0x9142bf8821110e 0xef405887fa80eb)))) (q (q (q (w 0x228c5d181db0652 0xc04722806303ea 0xcd465a80751476 0x195402d8821110e) (w 0x242a031c2450afe 0x391453d831b00e2 0x9142bf8655066a 0xcd472281f500c6)) (q (w 0x28ec122857f0caa 0x32840f88a7a80eb 0x195419a8d2914be 0x1d403182450afe) (w 0x27e2838a7a813b 0x18c03a809d04d2 0x18e32a857f048a 0x329403ac0bd1b9d))) (q (q (w 0x1dd44f5812a813b 0x239c031805b0676 0x216c21785da80b7 0x18e3c385b916f2) (w 0x32050c2951685 0x234a006c331183a 0x23541ae835b1612 0xef432740a591c2)) (q (w 0x11bc1b640b18ca6 0x2940548d9c818f 0x33e19289048193 0x2d0a068c01109b5) (w 0x102c1ce40d3846e 0x35e28785b306e2 0x19a206cc5e30069 0x71a06dc21f0446))))) (q (q (q (q (w 0x57c5bc40e382c6 0x3ae70086e11bbe 0x3de4788b591085 0x5340508889002d) (w 0x285424f8bf90412 0xdc050c0a5094a 0xcec07b88430456 0x37b40228e0881ef)) (q (w 0x82c415810d814a 0xa643c7827318f6 0xf5c4ab815f053a 0x3dc49a88571122) (w 0x129450a84a10cd6 0x17ea075c33b01d6 0x3de28f850f070a 0xfc42ba8e090721))) (q (q (w 0x1ed42708c230cde 0x2aa421a411b814a 0x47e324863f1a26 0x13741c8838506c1) (w 0x17c2424121814a 0x18dc31f80111022 0x39fa008c3230666 0x25644158925173e)) (q (w 0x4ae3a985268247 0x1992096c15f08ad 0x2d0414f8abd02fe 0x2532097c0a5017a) (w 0x5ec039413189d6 0x4ce0528a8480e7 0x1992001c0a50005 0x2943334135814a)))) (q (q (q (w 0x4ee052856a826f 0x1bca09ec0a50e5d 0x2944f94163814a 0x5d605286f882cb) (w 0x19720bfc0a50cb1 0x29461b418b814a 0x67e0528770833b 0x148a0d1c0a51751)) (q (w 0x29463e41a7814a 0x71e0528c748353 0x33520eac0a51575 0x29442841db814a) (w 0x7b605283c883d7 0x14220f8c0a51749 0x29437741f5814a 0x7e605283b683ef))) (q (q (w 0x1aea108c0a51c11 0x29425a4213814a 0x4260528108842f 0x21a120c0a5174d) (w 0x29400b4087814a 0x91e0528482802f 0x180a077c0a501dd 0x29434a426b814a)) (q (w 0xa360528c0c850b 0x8a2051c0a50145 0x29413a4229814a 0x25e052809684eb) (w 0xa02166c0a505a1 0x2946234281814a 0xa1e0528286859f 0xd1a089c0a50225)))))) (q (q (q (q (q (w 0x29473142d1814a 0x296052839885cb 0x7aa179c301098d 0x279c5bc431b862a) (w 0xc9608b8a0c8643 0x9fa194c25307bd 0x2c002427f84a6 0x2e3288052800b)) (q (w 0x19a029c33300c1 0xccc2d340618666 0x38e2c080e280cf 0x2da2195c5811381) (w 0xeb413343318afe 0xd0c16e820684cf 0xd1e33781408687 0x1b21a5c17f02c9))) (q (q (w 0x78c0ea406d97a2 0x78e1d58d7f0a86 0xd366ac874b0949 0x242441880bd0485) (w 0xae43304243912e 0x31dc42d8b43062a 0x6ea1aace010dc2 0x11417141bb875e)) (q (w 0xa4c26042e385c2 0x914006435b8e7e 0x92464a400d8caa 0x11e426b42498caa) (w 0x11c4585435d86ea 0x1e4c05a871b08ea 0x2d63da866f06ea 0x2d7c4108d651035)))) (q (q (q (w 0xa840b8829886c3 0xc040d6834f042a 0x1b3436b8ab705ce 0xf447342e784b2) (w 0x1aac2e9814886c7 0x168c2d2855b0a2e 0x261a1b2c4a10e92 0x2dfc2e68175081a)) (q (w 0x2d0c15081910c22 0x7141b2821d10b6 0x11bc1c487490eae 0x128425284a307da) (w 0x23b427582271846 0x34432486450c6e 0x23bc473883f11d2 0x23dc03888b706c6))) (q (q (w 0x262a1b2c44511ca 0x305c1f6855b180a 0xd9447a8143044e 0xd8c47b8071116e) (w 0x239406886490c6e 0x3b4094436391ce 0x904180840d15da 0x38043c1853b098e)) (q (w 0x184467a827086cb 0xd942e681430c16 0x2cdc1f6846f0712 0x191447b803d044e) (w 0xcc40e8858511d2 0xd8c32686370c7e 0x50e47388e501a2 0x22744728bbd06c1))))) (q (q (q (q (w 0xbcc47b41438286 0x5a60b481c30912 0x1a2138c9cf1139 0xa0c24e816901be) (w 0x2d644f68a2b0b9a 0x192431f86370542 0x239c47280d10c9a 0x9ec03240698022)) (q (w 0x6a434f815d0306 0x8d411888ef0282 0xa645a18b791786 0x23a4068825100d2) (w 0x127c36786e1107e 0x4445b84a10eda 0x19bc44080b91ca2 0x50c4788e010f6a))) (q (q (w 0x1a61b088e50402 0x19bc14a83210281 0x34c3d540df8f6a 0x23bc1a688ec81a7) (w 0x17342d784e9023e 0x2d644f68a2b0a2e 0x37c06982a10526 0x394400888b700d2)) (q (w 0x344326863f0c6e 0x19bc47888e506c2 0x50c250876d0f6a 0x461b08dcf1102) (w 0xd840088b7b0fa1 0x22043da866f11ce 0xd843da866f04e2 0x39c440401191ca)))) (q (q (q (w 0x4400080698fa2 0x4dc166401186c2 0x2ac05488331112 0x19bc2ba8bf90272) (w 0x3ec09b40a98f6a 0xb340648dce8157 0x19bc2ba88331112 0x34646f440c98f6a)) (q (w 0x1ed433780cb0152 0xf9c1e28dfc81a7 0x37e3da870907de 0xd820a1c0fb02fd) (w 0xfa2069c01101a6 0x22620b4c24d1c22 0x1e5a0c1c8bb0202 0x126c1f3423187ea))) (q (q (w 0x8c411387e4849b 0x11c09b42318faa 0xf9c05c80b302ea 0x1c242158dcf01be) (w 0x446fe84e10f6a 0xe141f4427186c2 0x1c24270801104e2 0x19bc1b081410f6a)) (q (w 0x89c44b42718f6a 0x9c61388293910a 0x17dc2e68a2b10b9 0x20cc14c85af0542) (w 0x18dc0a8814d02a6 0x89c49f42cd81a2 0x1db41668271121a 0x127c25084e10d9e))))))) (q (q (q (q (q (q (w 0x9c600880d30462 0x9c2166c4ad182d 0x1f02179c0111aa2 0x156c1fa87bf059a) (w 0xb36068801104e2 0x592190ccab1009 0x15d4108811b08fa 0x373c198c7b50cde)) (q (w 0xfcc4ab893510ae 0x2cfa1b1c3ef07e2 0xd8c2d1821d048a 0x43248637059a) (w 0xfb41b080d30462 0xbcc008827107ea 0x1e942438798859b 0xdb422581411456))) (q (q (w 0x1e9c62987c10586 0x87411f824504ae 0xfd400086450c6e 0x38043c186e104e2) (w 0x12444ba87b50cde 0x440698231059a 0x15bc01a425786c2 0x28ac2f1855b024a)) (q (w 0x12444ba8c0b0586 0x43268349035a 0x169429680d30462 0x192412b85a3059a) (w 0x9c41fa863707da 0x1ebc1388b9f0022 0x34e008827107ea 0x27bc0f1412582aa)))) (q (q (q (w 0x2cc218811f1246 0xb5c5248dcf0172 0x19bc2ba84a50eae 0x47e48588870f6a) (w 0x80409c80010fad 0x221c3da866f023e 0x34c008836101a2 0x12c404a4001824a)) (q (w 0x366a008c5f10ef2 0x173431440d18646 0x47e0c586fa81a7 0x25640580951009) (w 0xd4a092c3190ef1 0x2c4a09cc64b0c6a 0x110a0aac6330c8e 0x5d20acc15b02b2))) (q (q (w 0x30c0c3418b8cd2 0x338432082fc8463 0x5840ac425784da 0xfc4216819e82b3) (w 0x1b6c119830718f2 0xc242568227166e 0x1b842518a291182 0x5c24f41619c02)) (q (w 0x2efc2fe419f8456 0x163c2bc81f70ace 0x25441d484810276 0x25344a1893110a6) (w 0x134c45542718856 0x10945da8dd71006 0xe241e5872b050a 0x2cdc11387b50d56))))) (q (q (q (q (w 0x3a3c41480cb1262 0x17c422289531226 0x194c1648a2b0b9a 0x13045f481288197) (w 0x1c452441298002 0x30c002874280e3 0x1600084670056 0x7c40238b510769)) (q (w 0x120423e83cb03d2 0x131c3138b090252 0x3a3c2e78b37044e 0x14205891312a6) (w 0x32c4a888291262 0x1670087830e6a 0x34c40d382b10bf9 0x12ec240847d0482))) (q (q (w 0x173c4c28c15154e 0x1e0c3bb893110a6 0xae25d81251c02 0x223c002880312a6) (w 0x1222002c0cb12a2 0x18cc31d832300be 0x36d2061cc990c8e 0xa8416286b30d92)) (q (w 0x92426f4125828a 0x1740aa821d12fe 0x200c0a28c99024a 0x223c4a985cf0056) (w 0x18cc700877712a2 0x30c455405d8c8e 0x17401582591006 0x2544447800512a6)))) (q (q (q (w 0xfd43dc40058196 0x11bc015c8ef09c2 0x4340b24005800a 0x2fe435a820b01be) (w 0x2924477817b093e 0x24c442982531962 0xeb40008829111e 0x120432a8943000a)) (q (w 0x32c4a8802b08fa 0x3a3c080812880bb 0x11bc02e88ab1226 0x141d688290056) (w 0xfcc1388b5080bb 0x59434b84ef0292 0xac5f3848108fa 0x1114447893112a6))) (q (q (w 0x1cd41d4894d12a2 0x1d2470087770ec2 0x17400289430942 0xcc426040058196) (w 0x37f438484ab049a 0x1ab41f987b50902 0x2534498885311de 0x2f45fc88ee8057)) (q (w 0x20a444780051202 0x244c0548828800b 0x1600287df11de 0x17602280470a91) (w 0x2922054c1a91901 0x426d40c38386 0x32e18487648003 0x2922092c0ed1acd)))))) (q (q (q (q (q (w 0x2f0c40a411d823a 0x69e5e18a4882ab 0x248a0e1c2e50ec9 0x8f40714005800a) (w 0x7a659b87e481c7 0x3920f8c98d1215 0x42c06740e5867a 0x42e67187a2819f)) (q (w 0x138211ec23f04d1 0x394600423f87fa 0x282470086e111a2 0x30fc45940e58946) (w 0x392124c91b112e 0x53410542698fd6 0x75c0aa4271829e 0xb0e184806282ab))) (q (q (w 0xb3666289f50c59 0xbce5a88cc511e9 0x20c2183c6990b15 0x4dc3a34319874e) (w 0x8e4198434989de 0x46c108812086a7 0xe422688b286c7 0x84433043659162)) (q (w 0x8dc200843c86cf 0x13ec27e8590846f 0xfbc25b82f086d3 0x91e12380a285e3) (w 0xad617882b50cd2 0xe021b5c2111bd1 0x13844dc870908de 0xdb6000849f0f6a)))) (q (q (q (w 0xbce66282f312ad 0x2c921b6c3f506d9 0x28a1b7c4fb09fa 0xbc411c817508fa) (w 0xdee0d982e08147 0x215a1c0c0b91bd1 0x4da1c8c14d040a 0xe5e6e780b90166)) (q (w 0xd0c138821318f5 0x14fc29a43438282 0x84c48686608733 0x11f409d439b8202) (w 0xfcc3568b510472 0x21240cf413b86de 0x11f4120439d923a 0x12b41138b370472))) (q (q (w 0x22cc450889d0b9e 0x1e0c39a88a51162 0x4040b043a19c02 0xe8e48c895f11ea) (w 0x2ef448d81d71109 0x161402583a10746 0x18a20ebce010dc2 0x90c3e042ed85da)) (q (w 0x75e29d81d68487 0x246471c81010465 0x1204120423392be 0x12b41138b3708fa) (w 0x16aa120ce010f06 0x25c2fe43a18612 0x1ddc3c1847d0902 0x173c70085b50ec2))))) (q (q (q (q (w 0x22b445988a90a32 0x25e45288371162 0x1cd43b0813b11ed 0x252c4af89591c02) (w 0x9a4442413b8a76 0xe84134c90d122a 0x75c29d80970276 0xc242c488868277)) (q (w 0x249449585cf0a32 0x4ec45189291242 0xb44201413b83ae 0xd5460b8dfd0ac2) (w 0x1af437681f50146 0x75e35f86c10d86 0x11f40f581c51bf9 0xd942fe831505ca))) (q (q (w 0x97c15685a1185a 0x3dc2d7808b03ae 0x1d243b6875518ee 0x161437589f70eee) (w 0x139c70084a10946 0x25c24f85cf0f6a 0x22ac45988a903f6 0x25e45288371162)) (q (w 0x19a45de87150829 0xc0c18280b30852 0x124c5a085b30b5e 0x96415685a1185a) (w 0x1b3c3a4876d112e 0x127c27584a10dd6 0x257c49f886112a6 0x75e09d80971296)))) (q (q (q (w 0x7d60d985630a89 0x25c0eb83090465 0xae417642338276 0x2de43c184b7056e) (w 0xc2470088d11726 0x3dc0c5425f90a6 0x7f444688891066 0xab415b82b91986)) (q (w 0x1e0c3a484b70966 0x2e4c5bc825f0eee 0x173c1848e010942 0x25c2c281d70466) (w 0x8dc3e041d78276 0x8ce700895f12b2 0xc342ae8b2303ed 0x25244a889571596))) (q (q (w 0x1e0c3b0893b10ba 0x214c14042379c02 0x13ac07b425f929a 0x97c1af894511ba) (w 0x18a425b84b303ce 0x8dc2e78c771726 0xc244688c010326 0x1ddc3c187490466)) (q (w 0x75c70084a10dc2 0x62a04bc13b012e 0x330c0c98bcd084e 0x2de43bc8c7701ee) (w 0x1ddc3c187490eaa 0xc2446884e70dc2 0x173c70084a10946 0x247449489211256)))))))) (q (q (q (q (q (q (q (w 0x27bc49188a31092 0x152204bc13b012e 0x177416c8545078e 0xc14334875d0ee6) (w 0x4ee250876d0606 0x62e0d981e70a89 0x4ec0ca818f0699 0x6ce2758b791686)) (q (w 0x31fc23e81630eb5 0x37f461181c50712 0x79e04b88cc83af 0x7dc119cbbf10f9) (w 0x7ac2fe85fb0902 0x277425b84b3061e 0x22fc41d8c170c52 0x1e0c3bb85cf1132))) (q (q (w 0x90445d41eb9c02 0x232c0f385cf117e 0x22f42c2853b012e 0x8cc0ba4237812e) (w 0x2f9c23e84810ace 0x1d8445f883b03d6 0x38043bb8d990a32 0x173c46188c70b6a)) (q (w 0x22f404b88cb03ce 0x173c2b28097046e 0x25c44c88cb03ce 0x79e2bf8a48812f) (w 0x7ae1f9824d16a1 0x246a119c17713b1 0xa6a11bc8b3177a 0x1982126c5f30cc6)))) (q (q (q (w 0x2e410880870466 0x21e07f80fb049a 0x12b459b846f0251 0xc540438dec8467) (w 0x21ec01c8c770b42 0x20dc45888a91142 0x1b84250866b114a 0xe604b82371c02)) (q (w 0x50408c810103e5 0x1b843da866f0072 0xe612782371c02 0x5a04bcbbd1175) (w 0x12f20f9c6b504e2 0xe5c215873101be 0x40442284e11bfa 0x8de192811901fa))) (q (q (w 0x228211ac2350689 0xbc44e424f899a 0x8d61548234805f 0xdfc21180131615) (w 0x2d14235847b083a 0x2ec05a425f8002 0x373c053825f113e 0x11bc0a0819b01f6)) (q (w 0x89c59b866f07e2 0x22cc44e84ad0f6a 0x2ee45288371152 0xe042f580b5113d) (w 0x228444e887b0176 0x19bc45288371152 0xa8c1a140b58f6a 0x246c07283811802))))) (q (q (q (q (w 0x3804370890d110a 0x127c35a87b50cde 0x2ee29d80b5177a 0x502017c02f049d) (w 0x9a470888e5046e 0x2ef411bc7b50cde 0x14ec01c80bb005e 0xef41b687a48177)) (q (w 0x1d444f424f913a 0x1f02127c87b049e 0x586080836d02c2 0x58412fc36d0f5d) (w 0x111c44b4161877a 0x2ddc6e742699392 0x1ed433782690503 0x23da0b0c161113e))) (q (q (w 0x2f444f82698466 0x239461c8881132a 0xe41de824f02c2 0x19bc12440bb8176) (w 0x58644f84470f6a 0xe2124cbbd005d 0x93e5de80b5816a 0x111420a80b31b9d)) (q (w 0x1044097429b910a 0x10a438a829b113e 0x62c53885b3072e 0x9ac12c84eb0376) (w 0x243447288851226 0x2d41278911108a 0x1d54250876d0cd6 0x146c06b40b58946)))) (q (q (q (w 0x29c5bb80bd050a 0x13ac237842b179a 0x37f412c8dcf015a 0x221448a823709c2) (w 0x2ef4488890d1c22 0x1db43aa80b5005e 0x17c425084a30e92 0x2c2205ac0bb0072)) (q (w 0x11144598b370302 0x2f414683d081af 0x1c4406b889f06ea 0x15d41c08003026e) (w 0x19bc38e82d51432 0x38043da83ab0e6a 0x22a444e887b1156 0xd8a001c8a5106e))) (q (q (w 0x24fc43084410aea 0x1cac4a9889711ee 0x1ed44ca82330cde 0x5840018101077a) (w 0x77401840d78006 0x124409f800b0736 0xa841ad82a90546 0xc240658c010faa)) (q (w 0x1b8442286511236 0x1ed433783811c02 0x35c45088850502 0x246a06bc2490197) (w 0x243448a89130586 0x32c01780d7108a 0xe42f880bb016a 0x12340cd404b8096)))))) (q (q (q (q (q (w 0x24c40728952816b 0x35e435894a8177 0x4be21581c30509 0x5861128b8b1c21) (w 0x124468c81e90fad 0x16c524418188de 0x28c0e381408317 0x2464422890d1236)) (q (w 0x19bc7008735177a 0x40411941bb8f6a 0xb2468c87d70fca 0x102c2d885cd0c22) (w 0x12843b6818108ce 0x60600080a70ca6 0x215c3f4800d0f8d 0x10845b541c3866a))) (q (q (w 0xacc4cf8a8883d3 0x24643ea891b0b9e 0x3408742259a32 0x1f4c3ac8896846f) (w 0x9260fe888f1122 0x5ec49680a51295 0x29612c820b029a 0x127c35a81b70492)) (q (w 0x2a541194249800a 0x92444b8447113e 0x46444288871492 0x211448681128493) (w 0x5040808c550e46 0x1412487b50cde 0x10a420a41139492 0x151a124c5b30b5e)))) (q (q (q (w 0x37f45a882dd0766 0x1cd438081f71566 0x128c3aa8e010f06 0x373a0fbc55d121a) (w 0x7dc0e3824f8172 0x1c8c422855d1646 0x40407e899718aa 0x1d84089805b000a)) (q (w 0x19bc0a085931c02 0x2b40c0405b8f6a 0xc2089cdcf04b2 0x8940a28c1d1812) (w 0xcd4318863b0226 0x17ec0f7805e8227 0x173c6f383010816 0x89417085190cb6))) (q (q (w 0x21bc0d681d303b2 0x38c2c081131aea 0x10c44cb805b066a 0x12843b68e010eee) (w 0x315412c849f0ce2 0x40808723021e 0x38e08c81010502 0x13bc240847d0291)) (q (w 0x6ec0e38747050e 0x243442284a10e92 0x1d8428c8be70202 0xa34143410f9c02) (w 0x2f9c12781c7021e 0x211448681d90a32 0x40429d8c550e46 0x2c47008761132e))))) (q (q (q (q (w 0x16c07183dd0b02 0x7c408c8001066a 0x8cc4a5405b9bda 0x36fc14f40e39222) (w 0x49c3d7410f97f2 0x2924080899718aa 0x16c3da866f0282 0xeb413488e480b7)) (q (w 0x54e0a983488227 0x5020c0c481047d 0x4663da866f0232 0x16c0ddcbbd1109) (w 0x298400687dc80b7 0x71c38a824909d6 0x2f405c80ad0386 0x3cc12c83350b0a))) (q (q (w 0x1db46e780f90202 0x3ce02d80050942 0x1954079834705cd 0x16c12283350afe) (w 0xeb41b640f38232 0x2f444f87af1872 0x40407981c39b9e 0x74e11b8d1881e7)) (q (w 0x3ce08c80f31bd9 0x127c35a81b70149 0x7663588910814b 0x292405281010385) (w 0x4643da866f0282 0x16a052c00501e6 0x373c080833503a6 0x109c61140f39bda)))) (q (q (q (w 0x9e45b18415084a 0x33740d7819302ba 0x13b40bd86b110ea 0x1d1c38a824909f2) (w 0x2e413881c7026a 0x3e407e810104b2 0x1ad4250876d0cd6 0x43c5244119893e)) (q (w 0x43c05e8118821f 0x292429d84a10cd6 0x3cc6f6810f84b2 0xa9c7094119814a) (w 0x1d2414c819102ba 0x6bc3a684a10cd6 0x84409a815305be 0x2114488890d03b2))) (q (q (w 0x2cc08080fd14ee 0x14ec2c28ded0172 0x3cc08c8dcf1492 0x7c40dd805b014a) (w 0xbc451405b9bda 0x47c1bc402f80b6 0x29605e80b90166 0x16c45180031141)) (q (w 0x9d426e81048007 0x20dc452889d0236 0x1ed438488ab1146 0x16c00188a910f6) (w 0x8ec10b8cda81e7 0x65408481370d6e 0x21d402e81b1021a 0x3cc44e8ded0d62))))))) (q (q (q (q (q (q (w 0x5ec2a9854d070e 0x22a441b88a50676 0x12843a488ab1146 0xc0fd802f0b0a) (w 0x16c43d80b30172 0xfb460a88b281e7 0x12409b40fd99b2 0x37f42928543042e)) (q (w 0x16942cf83ed0ab6 0x15346ac83870a2e 0x343f780fd02e2 0x29242bf8335048a) (w 0x2b405987cd01e6 0x22a441b88a50172 0x1d2445588a310f6 0x195425187550942))) (q (q (w 0x16c00181fb005e 0x4d413240039b9e 0x1ac443a804503be 0x286a079c0b30172) (w 0xbaa07ec141008e 0x19bc0178335001a 0x21ec05687cd0f6a 0x3cc6f6400d80b6)) (q (w 0x22a441b800d1492 0xc29d805b10f6 0x28ec52440039b9e 0xbe116816a801b) (w 0x208400181c91035 0x1ab44ac40038006 0xf42ce847702c2 0x2b14032405b85e6)))) (q (q (q (w 0x1ca032c8ed11ea 0x18aa039c71f0d9e 0x12ec18889851be2 0x11aa080ce010f06) (w 0x432741058002 0x43600084668213 0x2fea08cc0010ef5 0x4299411b8002)) (q (w 0x24e0008092823f 0x11620a9c0010725 0x422f416b8002 0x6be0008cb08327) (w 0x11ea0ddc0010e49 0x46e641c38002 0x5be000816e838f 0x2c20e4c00104cd))) (q (q (w 0x2c61ee80018002 0x29220e9c5811491 0x61452441d183a2 0x76610a8a48830b) (w 0x29220f8c2191491 0xcdc52441f7848a 0x73e0e78a48842b 0x258210cc2010b05)) (q (w 0x10d452442258402 0x1360268a48846f 0x292211dcced1491 0x26ec524423f9a26) (w 0x93e21d8a48848b 0x2922132cc671491 0x37fc524405180a2 0x9a61008c6284cf))))) (q (q (q (q (w 0x2922135cc691491 0x284c52442758b32 0x15e02b8a4884f3 0x29220d7c1af1491) (w 0x276c52441bb8376 0xa3658b8a48850f 0x292202cc0591491 0x366c524429b9272)) (q (w 0xade6508a488567 0x292215cc32b1491 0x18452440dd81ba 0x52e0a58a4880c3) (w 0x2922021c0431491 0x1ca452440338066 0x8f611e8a488587 0x292204cc0991491))) (q (q (w 0x344524415582aa 0x43e100810e81a3 0x8ea100c52d0069 0xc245bc423b83ee) (w 0xe0c40f42d19062 0x205c40a88310612 0xb660018039105e 0x205440b803705a1)) (q (w 0x16ba168c0030072 0x5fa16ec4ff09f2 0x184a16fc0b7017e 0x102c2898b630a2e) (w 0x29c082810d06e2 0x1d2424f86cf053e 0x2052170c5eb0942 0xb9e00188990096)))) (q (q (q (w 0x89c259839703f1 0x9c1788b5101fa 0x84c0a041f9916e 0x79418180b90cc2) (w 0x26e445c8b4305b6 0x12843b682dd093e 0x43c6f6421384b2 0xb82087c003102e)) (q (w 0x3941ac42db8922 0x12844dc876d05ba 0x7e2072c259093e 0x1ed439a89b90e12) (w 0x233440b8e01093e 0x22fc46188bd118e 0x7e629d80031076 0xc170c04b041d))) (q (q (w 0x9c74341f983f2 0x60c1194027919a 0x6d408141839176 0x329405b80bf02fe) (w 0xa8415587e505b6 0x5ec66e829f0342 0x1ad4430894b1236 0x96416e849f0d9e)) (q (w 0x2cda081c4a10eda 0x1e0c37084ad018e 0x80430a40c79c02 0xec1de865103d2) (w 0x40e08188cc836b 0x205a0f4c075102d 0x39404bc003012e 0x1e9a072c53b05ce)))))) (q (q (q (q (q (w 0x205c0f48ca506da 0xef400188bd116e 0x207a100c2d101ca 0xbae4188821018e) (w 0xc100804b102a 0x7e432880e5077a 0x43c45e40e585a2 0x43e17380e50006)) (q (w 0x6fc0d082df053d 0x209c418817b1802 0x1ad470086e1101a 0x31a0dfc49f0d9e) (w 0x208440f81bf041a 0xb74087804b0206 0x194400182e704b2 0x7e416884a10eda))) (q (q (w 0xce408d410381ca 0x39408183bd07ba 0x3960fc82d10006 0xc0c0c7814d060d) (w 0x2de45a18cdd060a 0x1db416e849f0d9e 0xcfa081c2590942 0x1bac3678671072a)) (q (w 0xec737410f8612 0x9e01388bc831f 0xc17382e1012d 0x6fe1898bba812f) (w 0x2312098c1311289 0x231c45b88bb06e6 0x33720fcc8c3119a 0x1e7c0bd824b067a)))) (q (q (q (w 0x6dc06b820184b2 0xdc408240d784b2 0x53c1c841b788de 0x157418a838a841b) (w 0xb940ce8c228497 0xff41fc82a90f06 0x1ea442188d91c02 0xb462ae8abf0456)) (q (w 0x12a0c1c0030305 0x2f3c295404b8006 0x6c410f89bc85bf 0x226044810685c3) (w 0x5dc0d982131245 0x1b3c66e8103029a 0xb742518755093e 0x40e250876d04b2))) (q (q (w 0x13ac09d837b0521 0x1d543a4849f0ce2 0x1db412c82dd0946 0x230a083c2a90942) (w 0xb8a09dc8c51322 0x2dc43a817f067a 0x68416d8ca5017e 0x80414f88530fbe)) (q (w 0x19c436786b502f6 0x1db412c82dd093e 0x2de15582a10942 0x2fe4658b05099d) (w 0x156c31285211ac5 0x32d415b81ad0a4a 0x1b841a08b43043a 0x6860f38e010e6a))))) (q (q (q (q (w 0x1f3c2f584910219 0x2d0405380ad194a 0x10520d9c259171e 0x19fc37884c101f2) (w 0xaf4617815d015a 0x16cc20581b30322 0x205c2e985d503ea 0x133c4618add119a)) (q (w 0x1b3c4dc883b118a 0x128c3aa8749093e 0x1db412c82dd0be2 0x40c41840f98942) (w 0x40e70086e11802 0x41e43081071295 0x31c08080890b65 0x191c410882714a6))) (q (q (w 0x198415b868306d6 0x6b40ef8cb502ba 0x19e4171821d029e 0x41c18488d110d6) (w 0x40c15082a30552 0x26e42c280f90176 0x19442f8849f0ce2 0x1db412c82dd03ce)) (q (w 0x25c00182e70942 0x161a044c2d901ca 0x1b841a08b430626 0x2ee25087491c02) (w 0xa8c063c2a91825 0x22cc0bd82e10176 0x22ac44c81fb1152 0x16140018837114a)))) (q (q (q (w 0x1d2424f86b5012e 0x43a07cc0e50942 0x35c4a98943016e 0x17c404480f90276) (w 0x127c35a86cf05b2 0xe2044c0e50006 0x22407280970196 0x205445180031132)) (q (w 0xc4c1118bb0816f 0xd045a18299053a 0x127c3678e010dc2 0x60c0f48ca48197) (w 0x233440b8039077a 0x35e0448003117a 0xe00180390631 0xef4175804b01ad))) (q (q (w 0x22406b80030ca2 0x4aa001c097016e 0x9dc125403996fe 0x2262b188dc8097) (w 0x91a001c0030b25 0x261447b409785e2 0x252a05bc8e70fea 0xb5c00140d78486)) (q (w 0x2d44077821681cb 0x25242dd895e81f3 0xea4549850a8203 0x1ddc447895112a6) (w 0x218407c41039c02 0xe3c27e88971062 0x1cd427585250b76 0x1d5c24f89b91c02))))))))) (q (q (q (q (q (q (q (q (w 0x23b207cc181094a 0x3e4083c94b0616 0x256407780a281f3 0x215c49a88f11056) (w 0x380439a80f91122 0x255a077c49f1372 0x298c29240f98202 0x1740ea41019242)) (q (w 0x77c0a08dcf0102 0x2d4c52a801f0036 0x1d8427585190a9e 0x1d2c24f89b91c02) (w 0x3bc08380e5094a 0x2a9c23e80888037 0x8e44be8c2d04aa 0x4c422e844f05e2))) (q (q (w 0x2244478894512b2 0x38043c187350036 0x12843b684a50e96 0x8bc2d088968037) (w 0x404491401f86be 0x40613180028113 0xa083c31f0005 0x72c001410f8c3a)) (q (w 0x4ee0e880028257 0xa0c1c3230005 0xbf400141b385f6 0x74617c80028397) (w 0xa0f4c2ff0005 0x3940e041f585ea 0x7ee07282608383 0xa0dec0e50379)))) (q (q (q (w 0x854001420184a6 0x85619980028427 0xa061c0c30005 0xba400141cf839e) (w 0x8be1938002842f 0xa121c2ef0005 0x2f74001424b9632 0x96660d800284a7)) (q (w 0xa130cbe50005 0x8dc0014263883e 0x75607281d4846f 0xa13bcb3d0005) (w 0x8fc00142919a3a 0x9161228002847f 0xa14eca7d0005 0x3945d5429f9a92))) (q (q (w 0x1460288002857b 0xa133c2670005 0x39418e42d78f1a 0xb6e0728ace85b3) (w 0xa13cc2790005 0x15c001411d823a 0x6be0d7800280af 0xa171c4850005)) (q (w 0xa3400142e58912 0xb9e5ca8002851b 0xa174cb8d0005 0x2f64001429b8536) (w 0xace159800285d7 0xa047c08f0005 0x69c00142ed898a 0xbbe6778002834f))))) (q (q (q (q (w 0xa179c4d50005 0xae400142f590ca 0xbe619480028573 0xa13fc27f0005) (w 0x14c00142f785ee 0x1c6038800280a7 0xb3a0b7c16f0005 0x37400142cf81ca)) (q (w 0x186030800281bb 0xa0a5c14b0005 0x320c00140438086 0xce019800285f7) (w 0xa161c2c30005 0xaec001406780ce 0x8f611e80028577 0xa04cc0990005))) (q (q (w 0x3940f140cf819e 0x95e12b800283c7 0x932001c0d10005 0x39407940d181ca) (w 0x21e072808681e7 0x6fa126c0e50cc5 0x39406541bf81ca 0x2140fe85b28197)) (q (w 0x257a041c0b30106 0x22f2042c951146a 0x3960c58a2f16f2 0x7f444b8d930b59) (w 0xbfe593894885fb 0x35e49580d711ed 0xb404984d90231 0x1c109819303e2)))) (q (q (q (w 0x7c2d088908127 0x153c4ec888c803f 0xafc16280548233 0x11f40e2831a8327) (w 0x256411382550bfa 0x57c22e812d0262 0x251448a8891089e 0x1d5c700877710ae)) (q (w 0x7c250876d094a 0x4b624f86eb0206 0x57e44685bb112d 0x157409e82d31295) (w 0x60429f847d079a 0xb7403286ad16a2 0x1d5c700873508ba 0x3e4250876d094a))) (q (q (w 0x7c60a286fc827b 0x74431880530df9 0x2540c1813d04a2 0x380439a821301de) (w 0x1407c843101ba 0x14e21880dd0112 0x157c44b823505b1 0x4f413981510aba)) (q (w 0x1bac077801f025a 0x12943ab81f9093e 0x40c1cc84fd01f2 0x3740d6808900a6) (w 0x87426f40538862 0x7c40fa806704a2 0x84c00d80950306 0x10c406e8e010e6a)))))) (q (q (q (q (q (w 0x374002818b0086 0x8740ec401b8862 0x4641f98171087a 0x7d431e825100ca) (w 0x7c09683010366 0x1b3c3758e010426 0x12843b6874b093e 0x12943ab81f90086)) (q (w 0x6c21880dd0206 0x14c00d81030512 0x10c406e84a50eae 0x740c981aa8037) (w 0x994133811f0dfa 0x760c280c30426 0xd3c0f880090399 0x85c00e86350272))) (q (q (w 0x9fc02680550886 0x13cc06182010426 0xeb409d8e010e6a 0x85c5e9824e8013) (w 0x7e0b488e4803b 0xd2a026c36f11d1 0xd401583b10782 0x4141b8837d003e)) (q (w 0x11bc23e80a70166 0x27642c68493029a 0x1c2424f86cf055a 0x13400987b50e56) (w 0x4e0c08e010ec2 0x254200fcd210525 0x4c04288f50b6e 0x740e88251003e)))) (q (q (q (w 0x2432b80270212 0xb0c0e4840b0832 0x329409183ad05f2 0x804109805b03fe) (w 0x1cd427981ad0036 0x4ec25287571c02 0x2417383ce8013 0x9a009c01b0402)) (q (w 0x10c00f8013065a 0x80400481b30602 0x1aa004c2130036 0x502009c1ad0276) (w 0x168445e82e714b2 0x6cc1808929110e 0x1bac4dc80130426 0x8040048821093e))) (q (q (w 0xb4c44040098036 0x23c2009c88d110a 0x6e4a2891505a6 0x43c0e98aa9047d) (w 0x204c3c78816803b 0x26e40a081fe8057 0xd600480ed093e 0x2401a80411041)) (q (w 0x7411b823e8013 0x380439a81ea803b 0x91201ac7b50e12 0xb540f1402d805a) (w 0x13ac07e83810087 0x252c4a988f70136 0x10c406e89591236 0x1ed4384849f1372))))) (q (q (q (q (w 0x6f2029c4a50eae 0x2c8c0ef81650d3a 0x16ec2ae89790966 0x244c1788b5101fa) (w 0x239448689151222 0x1d8439a849f1372 0x1563da87091c02 0x253202dc3e30a69)) (q (w 0x6e02d83f30036 0x174c15e851d0291 0x1aac27581e104f6 0x23b41f188ef082e) (w 0x374026803507f2 0x38043c187610862 0x12b411384a50e96 0xe040f1403581fe))) (q (q (w 0xd409888f1129a 0x17ac11980fb01fe 0x26e421880dd088a 0xd62528757093e) (w 0xd402dcc2f1949 0x15411383890036 0x1cd43ab805302c2 0x3804252801f1372)) (q (w 0x10c40ff80dd093e 0xa541c285148037 0x7ac25484c1050a 0x23dc3568b511432) (w 0x1c2439a891b1296 0x134252874b0f6a 0x23fa01ace010ec2 0xbc45a8812f071a)))) (q (q (q (w 0x1cd447288451222 0x1bac11a84a50e96 0x38043b0804d093e 0xaac01a816101aa) (w 0x38043758735034e 0x111406e84e9093e 0xb408240358246 0x17c401a402d838e)) (q (w 0x84c0588027003e 0x2740e980090036 0x97c4724027803e 0xb540bf8120806b) (w 0x1ab42ba838116a2 0x21844a988f70136 0x13439a849f1372 0x672029ce010ec2))) (q (q (w 0xe241f983f907c6 0x14c5c58227095a 0x17c4091804d006a 0x1e0c3b08735077a) (w 0x127c4dc805b1c02 0x6c0ff8027003e 0x334c082401b8012 0x32940538caf052a)) (q (w 0x22f46178de9034e 0x2c437589b90e96 0x10c427a849f094a 0x84c0e980dd09d2) (w 0x248441088870012 0x6fc03140278036 0x78c4f7892b00d6 0x371c2ba838105aa))))))) (q (q (q (q (q (q (w 0x26e43ab823511ce 0x127c25288bd0dd6 0x17c401389230316 0x208449288870012) (w 0x6c4858849123a 0x43c218801c8013 0x156c16680d68037 0xc042cf8d15194a)) (q (w 0xa1c00183ad0066 0x7dc0dd86550566 0x4ec08781e70426 0x1bac0d340038036) (w 0x9e24f82ad003b 0xd644b895f119a 0x9e48c80271175 0x37a2026c275047d))) (q (q (w 0x12044dc83ef0662 0x33f445b849f044e 0xa32029c8bf1076 0xb41fd815b04d6) (w 0x29c237821b030e 0x25bc4fb8de91716 0xab40d386e10dd2 0x6bc02684ad00a6)) (q (w 0x8ca016c10f075a 0xeb4016814b01da 0xd400d809d004e 0x1bac2fb811c804f) (w 0x21f424f8b370482 0x9c4448895110a 0x79c2c28003006a 0xe09d810f0a76)))) (q (q (q (w 0xae41ff829b0519 0x8ec03082b7004a 0x79c10981f70376 0x9600d813b021e) (w 0xdc40b8d0302a9 0xc01a8813105e 0x46a001c009004a 0x127a013c10f077a)) (q (w 0xc45e8a2f003a 0x2400d8027004a 0x12bc61140038426 0x6e3f68885144a) (w 0x309c48d89a71015 0xc040c180331a2a 0x7dc32a809f001a 0x76700878303ce))) (q (q (w 0x9ec4d3886105b1 0x6342fe84ff0b9e 0x79c1ec8a7b0a2e 0x125c13d82d8804b) (w 0x86c0f7814d095a 0x138c0c682dd13b2 0x33c0e8800f04a2 0x1cd4367811704f2)) (q (w 0xab4250876d1c02 0x23c3c781e5043a 0x1bac2d083010426 0x13f40eb400f893e) (w 0x542758525062e 0x1d5c68a8a4f0516 0x158c15e4015894a 0xce1978816805b))))) (q (q (q (q (w 0x32d402c80510019 0x1aaa006c1e703ee 0xa1201ac4ff09fa 0x6ba026c40f081a) (w 0x1463288201077a 0x185c31d824b05dd 0x96c09b40538c2a 0x2fc05183810aea)) (q (w 0x22dc45f88bb1076 0x26e446688cb10fa 0x1567008735093e 0x13ac0518c2d16fd) (w 0x2444489891b0b42 0x239448c8845121a 0x1cd424f86eb110a 0x166252874b1c02))) (q (q (w 0x54049800f0585 0x47465281ad039e 0x9431886331cca 0x1e3c2d0821d03ca) (w 0x8f40f38585055a 0x38043bb849f0dd6 0x5620981e2801f 0xbfc5dc83810aea)) (q (w 0x3c71c88f512a2 0x12943ab849f1372 0x1aa40de400f80b2 0x15d405184c703c2) (w 0x220444b8d930026 0x3c444888f112a 0x8f400e805500b2 0x380439a849f1372)))) (q (q (q (w 0xca007c4a50eae 0x294c03880a3185a 0x20bc40f88311036 0x204c4068823104e) (w 0x380439a8009001e 0x3e00184a50e96 0xeb46528c2f0035 0x26e404c81bb03e2)) (q (w 0x8047008735093e 0xe042ba80aa8037 0x22ec41d80a31bda 0x232c43e88b7117e) (w 0x1cd424f89b9119a 0x7ec4ec401d9c02 0x2dfc36180b302ee 0x16840518c771b9e))) (q (q (w 0x211448689111236 0x1b3c37588e51232 0x967008735093e 0x8e416a833101a1) (w 0x254c47b83ab1432 0x1b3c430893f1296 0xce7008735093e 0x3b40e3826700ad)) (q (w 0xeb417c823302b2 0x2cdc2378477194a 0x79418081cf0066 0x1e3c2d0811d043a) (w 0x127c37584f3055a 0x50c0b240338402 0x13445dc842507e2 0x89c1c085751432)))))) (q (q (q (q (q (w 0x38e447a8951166e 0xcc49d885d12be 0x1cd424f89b9004a 0x963da872b1c02) (w 0xb5458484771635 0xeac50c8239166e 0x22544428881112e 0x740128889111e)) (q (w 0x380439a81e70036 0x216450c87b28037 0x37446b38c23198a 0x20bc40f8d351036) (w 0x1cac007801b1046 0x2470087b50e6a 0x21c6f6400f8006 0x754169892b0626))) (q (q (w 0x1e3c1c0857503ca 0xb544dc86cf0eae 0x127c25288bd145e 0x62c49480e51b8e) (w 0x212448588e71246 0x221c4108921123a 0xc2007c003001e 0x2c515854b0bc6)) (q (w 0x4440d780b50922 0xa040d085eb0542 0x2444489891b1176 0x1443288213110a) (w 0x62200dc23d001a 0x23142ba8381002a 0x26e446688b715ba 0x562528757093e)))) (q (q (q (w 0x6bc05a84230a95 0x17c46528aa1050a 0x11bc47480510ca2 0xe240e282ab185e) (w 0x13ac59b82270342 0x84c47688f711de 0x12943ab849f1372 0x8f4006801b002a)) (q (w 0x13ac021401d80a2 0x1d5c4a589530136 0x127c4dc8575094a 0x1aac5dc8568804b) (w 0x3842e9840d062a 0x4dc0bf875b02ea 0xfc46f680fb0352 0x942568227006a))) (q (q (w 0x8842ba8a190702 0x1bac2c28015003a 0x1e0c39a849f1372 0x14425287571c02) (w 0x5600d823d001a 0x6442a18c790059 0x6841d58575095a 0x220444b887d0026)) (q (w 0x2224446888f03fa 0x1bac109801b002a 0x38043c1849f1372 0x14425287570e96) (w 0x132009c23d001a 0x308c17883f10556 0x1bc40b81a11ba2 0x207c69a88311036))))) (q (q (q (q (w 0x204c41188271052 0x1cd42f882130026 0x8f400680511c02 0xe046e38042801b) (w 0x239c49189ef0aea 0x3444388211216 0x127c25289b90eae 0xc004800f00a2)) (q (w 0x9b413e82ea8007 0x57c448400988d2 0xd7c448400d911e 0x3e44a888f112e) (w 0x452009c28f0f59 0xb04175401587ee 0x11bc07a81288037 0xf5c57a8e5a803b))) (q (q (w 0x962528a150416 0x92016c1a303d9 0x3422012c003035a 0x27a462588f91956) (w 0x19bc384872b0eda 0x329404a87b50942 0x944271809102a6 0xbcc0f48643000e)) (q (w 0x10c4087826305ce 0x12018c025042a 0x4448940339912 0x49c3df401186be) (w 0x35bc74c40439292 0x44026c94b12a6 0x13602688968023 0x2452008c0110085)))) (q (q (q (w 0x254008882b1956 0x19bc1808183001e 0x3e252874b0f6a 0x132a008c21505ca) (w 0x54c22e8013002a 0xa4412884e3000e 0x18ec00781f504ae 0xc4250876d0022)) (q (w 0x3e01282150006 0x103c2e68e7d009d 0x1cac4f488f90b52 0x32943da87090e3a) (w 0x944271809102a6 0x7a4321803f000e 0x98c13082e705e6 0x194c10a8431021e))) (q (q (w 0x2acc4d38804800f 0x312c16b8a6b0066 0x85417382e50602 0x38043c187b50cde) (w 0x46012800f000e 0xc0470087830065 0x1ed433781831896 0x20ac19089148027)) (q (w 0x1ed433781830026 0x14c22a860e8027 0x854163834f034a 0x49c3e040158ca6) (w 0x183a018c8971296 0x25cc014853707ca 0xa632982150dee 0x223c448802f0061)))))))) (q (q (q (q (q (q (w 0x1abc44288870f46 0xa614f80290542 0x15745e085cd1865 0x854164800514d6) (w 0xd4415086ae805f 0x8545358147073e 0xce32987b513ee 0x96444881971289)) (q (w 0x312c01982c9005e 0x23400a803f0052 0x4c0fa825704a2 0x1d843c180110c76) (w 0x1c3da8e010cde 0x854012800f0ca6 0x3ac72e40078006 0x373c0798140801f))) (q (q (w 0x14ec461883b0023 0x67a009c7b50cde 0x4c115820d06d2 0x129450a8e010ec2) (w 0x560cf887c8027 0x4c012c8331112 0x5ec11582088053 0x209c409802f902e)) (q (w 0x129450a80290067 0x95438a82488053 0x294099813706e6 0x373c04180b9017a) (w 0x139428d851d0372 0x15c456e817b0b76 0x20ec45f88cd118a 0xfe252874b1186)))) (q (q (q (w 0x10e4a1804b1295 0x8ac1068369002d 0x38043b0849f007e 0x1d5401284a5142a) (w 0x285401984a30ed6 0xa62012c029094a 0x1eea014c2550546 0x24d441588570452)) (q (w 0xb8406380ba8067 0x231a025c131129a 0xc01280338066 0x13ec0994007800e) (w 0x20c05c8223069a 0x19bc6e788750022 0x19ac014876d0f6a 0x2a012c14f0942))) (q (q (w 0x1f74652800b8596 0x13e35880028053 0xc027814f0021 0x13e3da866f0a76) (w 0x305403b807900f5 0x248440087b70a2e 0x1b2c14a82e90bfa 0x19546e782070416)) (q (w 0x38043bb87b50cf6 0x9da028c4a5142a 0x6b4029c5510ae6 0x252c49785cf00a2) (w 0x38043c1804f1292 0x10c417a810f0006 0xfb406240518afa 0x15f428b850d199a))))) (q (q (q (q (w 0x60c07887ec80ab 0xa84066834f1c92 0x20cc10a85fd0bf6 0x19540be80550102) (w 0x14a02ace010eee 0x1544404053821e 0x11146e781410416 0x19bc44b8d93112a)) (q (w 0x6b42528a150f6a 0x364c700878300a6 0x1444468357112e 0x106c2be84310006) (w 0x1ac2028c00702de 0x1e0c0298055835a 0x204c54588311c02 0x10c40018051104e))) (q (q (w 0x42028c0070afa 0x28543da866f04e2 0xe3401c4011894a 0x63422685fd0073) (w 0x24bc2e782ad0b42 0x24b44a4894b1186 0x1b843bb804f109e 0x1c17a85851c02)) (q (w 0x17fa029c0510862 0x1ddc2d085fd0072 0x1e6a01cc2ad0dc2 0x20bc4da88171326) (w 0x144001805300af 0x5f40d4888480a7 0x1140e040599066 0x31ec34e80590416)))) (q (q (q (w 0x5040f9821f1902 0x21f444488330a76 0x28543da866f093e 0x8a43d14045894a) (w 0x204c02dc87d00b3 0x14402988331112 0xa9c14c40518006 0x13ec0ae405384aa)) (q (w 0x13ac74c8135185a 0x20c05c81b90362 0x373c13886b10022 0x1db4252874b142a) (w 0x1284335817b00a6 0x15b2031c00300c3 0x2e40ca81b9026e 0x373c43a86b10106))) (q (q (w 0x5ec28884a10eda 0x2544032c4a50e96 0x1614031885d05fe 0x6a420a40638006) (w 0x149c3a687510e1e 0x17f45b18425071a 0x5cc14a8297089a 0x2e42e78e010eee)) (q (w 0xac40ca85fc80cf 0x14c104820b0266 0x50404180b900ce 0x1ed43378dcf185e) (w 0x129450a8e010eee 0x213c250876d0cd6 0x252c2e78943125a 0x161400180631292)))))) (q (q (q (w 0x4cc1bb881a80c7 0x16bc029825b0d62 0x294c0bd8c2d1546 0x209c545882f1052) (w 0x12943a580631046 0xc250876d0cd6 0x18a41e68a8280a7 0x22c16782730ef2)) (q (w 0x5f400c84e480c7 0x373c0a0805d00c6 0x16bc3c187b50cde 0x1d2c07b84a10eda) (w 0x18e7008777094a 0x7f444a8d93111e 0x223440982fd112e 0x1db402988331112))) (q (q (w 0x1c00180510942 0x19e29d801080a3 0x373c61780ad0051 0x13c49787b50cde) (w 0x10c4003805105ea 0xe941f3881a8053 0x6b45ef855907da 0x43c43a86b1043a)) (w 0x1c24027c8270afa 0x10c400180290f6a 0x14c00700a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9224493564016828334194),(1,46),(2,15705055338),(3,131953476190323),(4,9445602258885475975283),(5,1121528812796190873),(6,1080992561147330602),(7,1117024661868503082),(8,477438189041475615),(9,72544220011345648525107231),(10,58032608756052511449956383),(11,130869909614858717284810783),(13,9445854468161995710640),(14,74356870420632588821717021),(15,16106922038),(16,6845816855),(17,3221610538),(18,4746368604595764696196988004515871),(19,1121528814138540146),(20,1058444878814273591),(21,105561236832286),(22,284383374490713567236697926273087931102221872086188066),(23,91280983439592193591205918),(24,8322424879),(25,131954281152559),(26,8389435484),(27,136352327213086),(28,560806112327599525082808339950619091861538),(29,136903761952921),(30,6510321742),(31,61484137616742852094654095195260706847),(32,1269791),(33,61149234187093149990778266231129899042),(34,71031475915984220404965407),(37,17979470804371516751993842389533396462159399059244988861038626),(38,108208011494480361317867567),(39,6774941374605673660383808482304030),(40,136351522701427),(41,1117025214443446327),(42,94015156838447),(43,136352327131166),(44,3689641578407657750559),(45,7084000113957173215263),(46,58830448975883),(47,77378373754336013838426265),(48,70726625077492230119612447),(49,11419330894642318225394079344813216123385651937311),(50,318524236190689610871120358951068350300191),(51,1058402540972269599),(52,10201186335),(54,16108044412),(55,655390),(57,103669853607938883508887577),(58,5838921759),(62,5839052830),(63,10469769247),(65,13651644520081872052243),(75,123323420671525002857275417),(77,128651182596171),(78,14361747487),(80,355820107911782431),(81,123323420671536547930841167),(84,16617195807533303664053200469329403910),(87,14362542103),(91,10469703758),(96,252231818252902422),(98,5369356358),(100,3579078221300077158425),(101,20771499876441781772478168083892322338),(105,1711502556964683836),(108,1121531011081502901),(109,123616354697173141394153506),(111,6510207053),(113,9076766414266586882074),(115,3691241497),(116,60150102410084754279964678472482504744),(121,262474420197709230964178378775),(128,12148170899),(129,9150666053126252814442),(130,1108004270018969750),(131,12953559221),(133,12322888965331752706102),(134,1108004270019068054),(135,2056427),(137,7932613415384176123930),(145,1966192),(146,12766200826538140327966),(147,508963386433069073),(149,15772000427),(153,264949393471234821048244518918),(154,1823976541990764550),(155,1841990940500246534),(159,9445854480805909438578),(160,19193389082),(171,75264709154593297802068137),(174,14905419600110310195234),(177,1824012830304206920),(179,1117024661868503070),(181,9076883580980865515634),(182,136352327237662),(183,135256105377985),(186,1837523629186318408),(193,12953559197),(199,77380440041904636981321881),(204,13873068499366673055774),(205,9187586566721338155123),(206,63140865398124028221031242144504447048),(207,4169414556358378012703),(212,14942272545964605792262),(218,9187564028380088311922),(219,1108003715900186695),(225,609131789255441827448658452554),(229,1126003272882405530),(232,1126004373065187482),(237,255045873156951779398740230154),(249,15975330763532558262303),(250,855787295240175770),(254,128650578780214),(256,2056306),(258,11142342363015744405542),(263,1966110),(264,14351814606019314769930),(266,1581247),(268,131957436268591),(274,62128849821743),(275,68725987041360),(276,3689641574558494613521),(279,12684992669),(280,118207768846450),(281,74356870569254675194044442),(289,12684976283),(291,1010265462141132823406800633881),(292,916177787546131378791088799762),(294,282280554353289553171869614098),(297,1058450378654457995),(302,15053083657681976754216),(308,131953543487535),(312,20267261987),(315,1126006022332563610),(334,1126004372863885466),(346,479138343840596640478417246265181223534617),(349,9445602246789371732114),(360,20771499908640918138506648404736991266),(363,12953559070),(365,3320540048901900681222),(367,2434166482744992814041768730624034),(368,91277847448042775972798509),(369,9224227824150485745779),(372,1153027618821611673),(373,1153027620096901296),(374,132507191648370),(376,1585335794821357645),(378,132506923581613),(379,8670825501938863652979),(381,1126004372595359898),(382,13651707635903234719798),(422,517972787999858726),(425,479137679226598751647774847614042306240535),(427,1085473625149415478),(430,3800466176182080233497),(432,30),(435,2028377149487147582856308617043978),(437,14352854949078310838282),(438,9076766411516599853073),(462,508959538813460511),(470,16577650802),(478,16712130674),(489,9224444022773874532522),(501,183623744045126),(536,1859699),(543,292764765326139414),(566,69955694489685184269945350939214274598),(569,9445854491253283381362),(575,9187586566719794389107),(591,432),(592,420),(593,416),(594,424),(604,134704335847539),(612,1585403418746036311),(626,517972787932479526),(627,63779392733266),(630,194620672491619),(660,12618009843414642122777),(679,108203325485551235583762470),(683,35737819283481),(696,108207494796490164559937583),(715,1777718),(718,16643981405),(720,1441218405574606903),(730,544999334170386520),(733,4612203994514123972650),(816,14315123789751604543522),(820,15089887040847405711394),(821,3449143),(823,3514655),(840,277331515939561726010775109666),(843,3187043),(854,62128917250127),(855,684577933377290287),(856,56628540203050),(858,3547439),(868,8892199942721302167709),(869,5608057922228349820951),(885,3547457),(888,3318099),(898,16644243486),(899,3481935),(900,3514703),(932,3449191),(933,3481959),(938,3416427),(939,3481963),(946,35738154885145),(950,3449203),(967,66524816007216),(980,563012083009585200),(986,428),(1042,98967590600734),(1056,131944684052510),(1057,62126769504303),(1061,1950190583201185818),(1081,463901001410535466),(1082,56628540211247),(1097,12885426198),(1132,62126769537071),(1150,35737416622110),(1175,98967590600806),(1207,3383583),(1211,211692274780987414),(1238,131947905556510),(1244,3547423),(1246,11142297321521979711530),(1249,1441214007528063023),(1260,11437526296992653131814),(1263,13577348635934796931113),(1275,3514721),(1290,3481903),(1291,176474837868582),(1297,1558374124400640092),(1299,3579064714900986707990),(1300,3416445),(1310,3383631),(1313,3416411),(1320,13208413754460270542886),(1321,1053905541636317214),(1326,864726316048834582),(1333,1278045),(1335,1012672735531866483567863734306),(1339,6040182823),(1349,136347294523422),(1352,135797739929686),(1361,13208332681418425950255),(1364,9224444022773874122891),(1365,9224444022773874245741),(1368,11806461178466844139537),(1375,544997681681326127),(1402,1360149213027319825),(1412,563003285842837578),(1415,8892402629997260972201),(1435,68725987041368),(1441,4362534960),(1455,761886),(1468,4362567736),(1469,1288082823433150489),(1471,123617277192009961460531234),(1487,1966161),(1532,5301854230),(1545,487304290122605574901487157182466651111458),(1550,9445602264933125562521),(1553,6510313560),(1554,13651153627726985224245),(1558,13208413748962376736809),(1559,157236001693727),(1595,1441220608355999797),(1596,14020966716625669070901),(1597,117269494144196338226946082),(1600,122105197422654854925770786),(1602,98967590600758),(1607,9224444022773874245770),(1608,1112518315744772234),(1618,1753174),(1621,157236269932573),(1626,9187564047075141615785),(1645,53332488609809),(1649,12322888965331752706065),(1651,6442836007),(1662,105559626547264),(1676,83568923762711),(1690,6510321694),(1698,1085473625149415454),(1710,85768417189916),(1732,124806650757288),(1737,1116961434917298230),(1759,5234876455),(1767,253974),(1770,136347495292967),(1780,19193389078),(1782,253978),(1790,6510313552),(1792,413),(1801,891425031574052344718489354278),(1827,104580717175522187203534930),(1830,9187527986388124172342),(1868,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570649 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9c400884eb00c9 0x1962c284a5142a 0x1eda035c0030be2 0xb242b880718452) (w 0x12e430686110a2e 0x2a443ee8491021a 0x30bc05380ad194a 0x19bc32885f11b9e)) (q (w 0xc252874b0f6a 0x1ae035892d109e 0x1ac40ca81b105bd 0xe1c612807790ea) (w 0x20c45298e991546 0x203441188271052 0x12843a5876d00d6 0x16140018029094a))) (q (q (w 0xa600380510be2 0x185c2ad830101a5 0xd5c1638b0f069e 0x16a035c651042a) (w 0x16a03cc8331112 0x15f46428e4d00d6 0x2224419858505ea 0x16e70087831026)) (q (w 0x9cc31584991109 0x76c2ea85af09ce 0x38043c1888903ba 0x21f203dc4a10eda) (w 0x32d4035821d002e 0x20cc2c28c851c9a 0x97200bc8971112 0x641c38195026e)))) (q (q (q (w 0x66272834d0412 0x7cc640831316f1 0x11fc30a887d0542 0x321472680170c86) (w 0x640be807b026a 0x373c0a0808300ba 0x20cc32885f10b0a 0x127c2cb88971112)) (q (w 0x38043c187b50cde 0x12843b684a5142a 0x16c44781fd111a 0xa440988970b2e) (w 0x1c218800300a2 0x5e57a87b6800f 0x129450a8011128a 0x209c42089bc8053))) (q (q (w 0x85417d81ad0052 0xc2528a15000e 0xca014c10f0a76 0x4e01480030026) (w 0xbe413802f1055 0x129450a80290026 0x2bd43d140138006 0x285410a82fb035a)) (q (w 0x54448810f094a 0x20cc44488131122 0x4e00180070026 0x22014c5bb0f71) (w 0x7d4318810104d2 0x49c01481ad05f6 0x854252874b009a 0x1844ab4029820e))))) (q (q (q (q (w 0x5a014c0290067 0x5e4a284a5142a 0x6c40dc836b0cc1 0x25242ae89df002e) (w 0x24b44a289431296 0x19bc1378029109e 0x5e70087610f6a 0xa632982690035)) (q (w 0xfa00bc107002e 0x12843b68757033e 0x1d2c74c84fb029e 0x40c0078033094a) (w 0xfc0128204801f 0x1db42528757142a 0x231a012c17b0942 0x215c49a89590096))) (q (q (w 0x5ec00785f1004a 0x12943a58a1504de 0x270c1568042801f 0x2514461822b11b2) (w 0x1b8400b800f109e 0xa2007ce010ec2 0x8ac43a4017820e 0x153c4178017102e)) (q (w 0x209c415882902f6 0x3e252874b001e 0x9f42d786111b25 0x18c431d82510506) (w 0x340d6827703ea 0x1db410a8107112e 0x540fe85970942 0x20cc44488131122)))) (q (q (q (w 0x1c0018013001e 0x2410e8022801b 0x9dc0e881ad0202 0xc10a8655020e) (w 0x26006810f000e 0xa007c19b01b1 0x6a412440138046 0x30bc0a080b3052e)) (q (w 0x19bc37881791b9e 0x82c250876d0f6a 0x1a5c27684a5142a 0xc0098c8118f6) (w 0x213c29d800704de 0x244618827125a 0xec007818e8027 0x39c3ee400f8ca2))) (q (q (w 0xbec1e98647001e 0x1c2188013035a 0x209c006857d021e 0x4c3c789488027) (w 0xe2012c0091186 0x173c01282231c02 0x342c280031296 0x24461892d109e)) (q (w 0x19c009c0131292 0x191c00740258006 0xaac17d83d30f8a 0x43c4398b43035a) (w 0x10c447e80030afa 0xc009800d000e 0x3e0048025102e 0x3c4178ab10f35)))))) (q (q (q (q (q (w 0x1b840048025102e 0x81a004c0031c02 0x3e0838277035a 0x112009c1070035) (w 0x204c087826f001e 0x3e00184a5142a 0x1954083829d069d 0x3c10e8045042a)) (q (w 0x34087800704de 0xc004888d1026 0x6e40b983668013 0x8c1048dcf0362) (w 0x9bc00184a5142a 0x230a007c92d109e 0x3c10e801300e2 0x3400380530ca2))) (q (q (w 0x209c496884f0006 0x21d4007c0091286 0x87c609401b8006 0x208c52988170446) (w 0x8740098065101a 0x14c2f886510036 0x342c2800704de 0x5ec00484a50e96)) (q (w 0x76a007c003001e 0x373c0dc81b10106 0x129450a80230412 0x76a00dc4a10eda) (w 0x4c00c887d043e 0x161413785f10ca2 0x4e10e88891066 0x225417e8d9300c5)))) (q (q (q (w 0x6c041805d0026 0x9bc44b8dcf0282 0x129450a87b50cde 0x222441984a10eda) (w 0x223c0fe8813111a 0xc0068009001e 0x37b44134007800e 0xa004c00701da)) (q (w 0x154171400d90ea 0x24006821d069e 0x195410a810f0006 0x37b4409400d820e) (w 0x1c076800d001f 0x1c0768140801b 0x204a009c7b50cde 0x15417b4019809e))) (q (q (w 0x18a200dc813042a 0x6c18082431556 0x4c41880191516 0x1ed470087090f06) (w 0x15f400380030012 0x26218810f001a 0xe14410847d0059 0x146452882b10b6a)) (q (w 0x5c4178a8b0332 0x204c418882b02f6 0x4c4068823104e 0x1d843bb87830e96) (w 0xc0048e01094a 0x2104439400d84de 0xbda00bc827035a 0x4c409801705ae))))) (q (q (q (q (w 0xc10a8009001a 0x1ac40d68c8e8013 0x1c087857d1552 0x4c00188270862) (w 0x3600380ed001e 0x28540048013005d 0x3e001800d094a 0x222440980151121)) (q (w 0xc006800f1066 0x96c09940098012 0x1dc2e78c2d0b5e 0x12843b68c250d62) (w 0x3a640bd84e5070e 0x212a006c4a50e96 0x5ec24f800701da 0x3e0018013104e))) (q (q (w 0x208c40685850019 0xc0bd84e506ee 0x20c4529881b001e 0x4c41380091052) (w 0x240a088128013 0x1c076849f1372 0xa54099820a800f 0x11bc0e140098546)) (q (w 0x57405c81a8801b 0x28463b80da801f 0x6da009c49f0dd6 0x2fe435680c5014e) (w 0x31dc054401587e6 0x2de45bf8246802f 0x1ed44fb82f1056a 0xad45bf83408033)))) (q (q (q (w 0x6e04b821f0446 0x32011c6e10e6a 0x22ec67e83ab095a 0x8bc0e54025919a) (w 0x289a014c10f0256 0x5ec060402d88f2 0x205c43e88c3015a 0xaac440402f8f9e)) (q (w 0xaac40940338fa2 0x19a404b403b8f8a 0x29744bb873503be 0xa94056817b12de) (w 0x230c0178b7b055e 0x21f445b87cf119a 0x205c41d88bf117a 0x24b400d894a805f))) (q (q (w 0x304673817b0fba 0x25bc39a86e1087e 0x6c44b403f9bd2 0xfc44488870f96) (w 0x2854370873504e2 0x10fc6f4868b12de 0xfe00887dc8037 0x3462021c003015a)) (q (w 0x10c44387cb0192 0x1a429d80030036 0x87c11180188037 0xc4188823101a) (w 0x6450b83448033 0x2084409882702f6 0xc00d87c51036 0x6e155803e8033))))))) (q (q (q (q (q (q (w 0x6c44380c90f95 0xc29d8bf91a32 0xbc00c80330076 0x87c06540198006) (w 0xa01dcb430037 0x24065402f805e 0x28435a821f0446 0x1f1c3f287df093e)) (q (w 0x2b405c86cb0fb2 0xc0038bf90166 0x221c06488848087 0x10e02180458f96) (w 0xcc3b283150195 0x1f444408dbf11ee 0x1c02188e9107e 0x6601780030032))) (q (q (w 0x20c470080230aad 0x206c0018823101a 0x1f1401788131042 0x7c44340198032) (w 0xbe07982328047 0xaa004c2a90011 0xc411880d0036 0x257a00dc813000e)) (q (w 0x24ec42e8dd50076 0x83a019c0070006 0x8541d6816b01ce 0x83c01f8019000e) (w 0xeb40b580030a76 0x8c00c8007042a 0x6410a83ad02d6 0x26b4016403f800e)))) (q (q (q (w 0xb63e2807d1042 0x1f2c446835d110d 0x373c01640439102 0x329410a8007004e) (w 0xb600c803f015e 0x20bc41080730a51 0x373c3e2807d104e 0x10c409404b8006)) (q (w 0x3294057802d0096 0x3459b402d807e 0x1f943eb84ad0756 0x2fe405380ad1a32) (w 0xb40028007077a 0x2bc5fc400d8032 0x39c3e8400d801a 0x114440400d801a))) (q (q (w 0x2d7c092400d801a 0x1abc12881d1103e 0x80416b82eb0542 0x128c5218215000e) (w 0x351400180191026 0x194c10c82ed001a 0x85400382010002 0x6001802d0032)) (q (w 0x3464006c0df06a5 0x9c43ec87e30fae 0x373c39a8a15015a 0x1140018e01094a) (w 0x438280690002 0x1ebc11687a88003 0x3cc08940199236 0x5441f88ed1b9e))))) (q (q (q (q (w 0x48c00383bd0006 0xb61ce88bc802b 0x48c0168015003d 0x8a00ac20f0006) (w 0x14ec1078015013a 0x7e03a887c802b 0x373c07983ad0465 0x22ec466801f194a)) (q (w 0x20ec43e88bd1186 0xfe001802d800e 0x257c017c02f1b9d 0x252442e89291232) (w 0x10e00383ad0006 0xfc04e8003157e 0xfe45378174808b 0x120423e884311b2))) (q (q (w 0x225c44a8b37044e 0x20cc4448887110a 0x59c001803f008a 0x14ec00180150246) (w 0xfe0088910802b 0x24bc02080291001 0x19bc29d80111956 0x11cc01f80030f6a)) (q (w 0x4fc6e780a7021a 0xef400084910016 0x14ec00a8651000e 0xc03c809d0006) (w 0x7c0178ca48017 0x22f446188bb119a 0x7e001883b10fa 0xf040ee86910339)))) (q (q (q (w 0x4fc0ab81b5104a 0xe2463c82a10552 0x28a4370803b08de 0x38041f6817b1846) (w 0x209c69a88310946 0x205c409806f1042 0x1944005880d1046 0x1c00185f1077a)) (q (w 0x15f42c2853b0002 0x4c051400b802a 0x213c490894b11da 0x5441264015925a) (w 0x5ec23689d909f6 0x87c11180150053 0x2de44fb866b0166 0x1ed42508dcf0f1e))) (q (q (w 0x14ec1008043055a 0x5600383ad0006 0x1ed400989f70145 0x221c44a8881112e) (w 0x272009c8331112 0xc0168013002a 0x2c02b800b0a76 0x9445b400b8006)) (q (w 0x22f400f8dcf014e 0xea00ac007077a 0x21144898a770012 0x102c51180351c8e) (w 0x29c05980b9021a 0x129450a80071b9e 0xef400084910006 0xfaa00fca6b000e)))))) (q (q (q (q (q (w 0x1ac2012c8f70136 0xfac48882db0092 0xb601e84ad1bda 0x9c463d80470421) (w 0x28546f680a107d6 0x82a017c4a50e0e 0x36fc28a8b090a82 0xbc47688e511de)) (q (w 0x94016803518f2 0x41408683710816 0x373c05380b30172 0x42488007077a) (w 0x12843a48e010dc2 0xc2528707142a 0x2cc05c8008804b 0x248c6738dcf0076))) (q (q (w 0x9448e88491256 0x28a450a801f022e 0x5425184a51486 0x2740058003000e) (w 0x222441980588013 0x26004887d0006 0x203441582d11061 0x205c00380031046)) (q (w 0x5600588291042 0x58c29e84251611 0x1bc59b8389033a 0x1d4c709881f1a6a) (w 0x6d40ae86690782 0xa8415482a305c2 0xec5148749142a 0x20c425184a1094a)))) (q (q (q (w 0x209c0bd80150b0a 0x205c40988211052 0x17c4004880d1046 0x2c00080070006) (w 0x22dc00688928013 0x380439a88bf1076 0x2445e88cb1176 0x31e4154800e801b)) (q (w 0xcc6e782e10466 0x25444af89190b3a 0x24ec4a4885d1252 0x129450a8e010dc2) (w 0x1d465283ad0006 0x5c4a5400f800e 0x24b4427891101c6 0xa00ace010dc2))) (q (q (w 0x19ac00382010052 0x5c00a8920802f 0x88c6e780b30172 0x3c3c785a1043e) (w 0x3403a8ca5075a 0x1b842518a29000e 0x2c00184a11c02 0x4c43e400d8012)) (q (w 0x360048003001a 0x1d5401c862101d1 0x5cc0bd8203043e 0x5b42518e011086) (w 0x2034418801b0056 0x204c40b80031046 0x2c414882f006e 0x308a004c009001a))))) (q (q (q (w 0x1ec43d78799003a 0x338c413400b8f36 0x28f4617879b1036 0x13243a087351372) (w 0x2dc00e88e4801b 0x89c490400f94d6 0x48c018803f0022 0x8c1078b9f0a76)) (q (w 0x362464840118006 0x307402f82e904a6 0x40c181450d92 0x240b78655042a) (w 0x5603f88208027 0x344408cdb0f45 0x329410a8027002a 0x24003816f075a))) (q (q (w 0x36008801314d6 0x465358dfd0029 0x643d482270449 0x140918b9f00da) (w 0xe0018009001a 0x2c6ae836d001d 0xaec53580150022 0x19bc32a814101da)) (q (w 0x411883ad0f6a 0x600380090006 0x84440810b110d 0x373c0008ca5185e) (w 0x1ed4337870906c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h31 h55 h59 h61 h64 h72 h79 h91 h97 h103 h109 h112 h115 h126
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570649 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3955 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1129,Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R (R Z4038 u91 91) u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),Z2240,Z3445⟩,⟨⟨Z634,Z4119,Z634,Z634⟩,Z1500,(R u98 (R u82 Z2577 82) 98),Z3670⟩,⟨Z938,Z1799,(R u127 Z2847 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3972 u79 79) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1186,(R (R Z2115 u97 97) u109 109),Z3195⟩,⟨⟨(R Z506 u66 66),(R Z4055 u109 109),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1394,(R Z2299 u61 61),Z3506⟩,⟨⟨Z704,(R (R Z4135 u112 112) u115 115),Z704,Z704⟩,Z1528,Z2656,Z3726⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z2908,(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z3994 u103 103),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1213,(R u98 Z2163 98),(R u127 Z3256 127)⟩,⟨⟨Z536,Z4072,Z536,Z536⟩,Z1433,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3560⟩,⟨⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R Z4152 u126 126),(R (R (R Z748 u7 7) u16 16) u31 31),(R (R (R Z748 u7 7) u16 16) u31 31)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2719,Z3764⟩,⟨Z1048,Z1905,Z2959,(R (R Z3917 u72 72) u126 126)⟩⟩,⟨⟨⟨Z244,(R Z4015 u126 126),Z244,Z244⟩,Z1260,Z2211,Z3323⟩,⟨⟨Z612,(R Z4101 u126 126),Z612,Z612⟩,(R (R Z1469 u31 31) u61 61),(R Z2457 u16 16),Z3614⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),Z2761,Z3826⟩,⟨(R u18 Z1081 18),Z1955,Z2995,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z2062 u72 72) u103 103) u112 112),Z3113⟩,⟨⟨(R u1 Z424 1),(R Z4042 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),Z2252,Z3463⟩,⟨⟨Z643,(R Z4123 u126 126),Z643,Z643⟩,Z1504,Z2597,Z3686⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1810 34),Z2872,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3976 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z513,(R Z4059 u115 115),Z513,Z513⟩,Z1399,Z2330,Z3525⟩,⟨⟨Z710,(R Z4139 u112 112),Z710,Z710⟩,Z1538,Z2671,Z3738⟩,⟨(R u82 Z1012 82),Z1855,Z2912,(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3999 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1226,Z2179,(R u127 Z3260 127)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4076,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1439,(R u63 Z2388 63),Z3575⟩,⟨⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R Z4156 u115 115),(R (R (R Z827 u72 72) u79 79) u112 112),(R (R (R Z827 u72 72) u79 79) u112 112)⟩,Z1646,(R (R Z2726 u55 55) u61 61),Z3787⟩,⟨Z1057,(R u34 Z1916 34),Z2963,Z3921⟩⟩,⟨⟨⟨Z282,(R Z4022 u103 103),Z282,Z282⟩,Z1280,Z2220,Z3328⟩,⟨⟨Z616,(R Z4106 u103 103),Z616,Z616⟩,Z1478,Z2488,Z3618⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2776,Z3832⟩,⟨(R u18 Z1094 18),(R (R Z1983 u7 7) u55 55),(R u127 Z3045 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3963 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1167,Z2080,Z3120⟩,⟨⟨(R u65 Z446 65),(R Z4046 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2259,Z3488⟩,⟨⟨(R (R Z667 u79 79) u109 109),(R (R Z4127 u109 109) u115 115),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,Z1510,(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z3884⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u79 79) u126 126),Z141,Z141⟩,Z1197,(R u98 Z2145 98),(R u127 Z3248 127)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,Z1403,Z2339,Z3540⟩,⟨⟨Z718,Z4143,Z718,Z718⟩,(R Z1552 u126 126),Z2692,Z3749⟩,⟨Z1027,Z1872,(R (R Z2935 u59 59) u61 61),(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4006 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2197,(R u127 Z3295 127)⟩,⟨⟨Z594,Z4081,Z594,Z594⟩,(R Z1443 u91 91),(R u63 Z2396 63),Z3582⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4160,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1655,Z2748,Z3799⟩,⟨Z1064,(R u98 Z1936 98),Z2969,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4027,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R u18 Z1290 18),Z2224,Z3339⟩,⟨⟨Z620,(R Z4110 u103 103),Z620,Z620⟩,Z1484,Z2513,Z3633⟩,⟨Z917,Z1746,Z2783,Z3848⟩,⟨(R u82 Z1109 82),Z2016,Z3071,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3967 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,Z2093,(R u127 Z3161 127)⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3495⟩,⟨⟨Z698,(R Z4131 u109 109),Z698,Z698⟩,Z1519,Z2652,Z3718⟩,⟨(R u82 Z997 82),(R u98 Z1836 98),Z2900,(R Z3896 u72 72)⟩⟩,⟨⟨⟨Z177,Z3986,Z177,Z177⟩,Z1205,(R u98 Z2154 98),(R u127 Z3252 127)⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,Z1412,Z2344,Z3546⟩,⟨⟨Z722,Z4148,Z722,Z722⟩,(R (R Z1600 u79 79) u91 91),(R Z2697 u115 115),Z3760⟩,⟨Z1039,Z1888,Z2947,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,Z2205,Z3317⟩,⟨⟨Z601,(R Z4091 u115 115),Z601,Z601⟩,Z1452,(R u63 Z2402 63),Z3596⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R Z4164 u126 126),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u34 (R u1 Z1663 1) 34),Z2752,Z3813⟩,⟨Z1072,(R u98 Z1943 98),Z2978,Z3932⟩⟩,⟨⟨⟨Z372,(R Z4033 u126 126),Z372,Z372⟩,(R u18 Z1303 18),Z2230,Z3395⟩,⟨⟨Z630,(R Z4114 u109 109),Z630,Z630⟩,Z1496,(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨Z934,Z1768,(R Z2804 u126 126),Z3860⟩,⟨(R u82 Z1119 82),Z2025,Z3091,(R Z3951 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2034,Z3106⟩,⟨⟨(R u1 Z420 1),(R Z4039 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),Z2241,Z3447⟩,⟨⟨Z638,Z4120,Z638,Z638⟩,Z1501,(R u98 (R u82 Z2583 82) 98),Z3680⟩,⟨Z940,(R u34 Z1800 34),(R (R Z2855 u103 103) u115 115),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3973 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,Z2117,Z3196⟩,⟨⟨(R Z509 u66 66),(R Z4056 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1395,(R Z2300 u61 61),Z3517⟩,⟨⟨Z707,(R Z4136 u112 112),Z707,Z707⟩,Z1529,Z2664,Z3729⟩,⟨(R u82 Z1008 82),Z1850,Z2909,(R (R Z3901 u72 72) u91 91)⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,Z1215,Z2166,(R u127 Z3257 127)⟩,⟨⟨Z542,(R Z4073 u115 115),Z542,Z542⟩,Z1436,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3561⟩,⟨⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R Z4153 u115 115),(R (R (R Z749 u7 7) u16 16) u31 31),(R (R (R Z749 u7 7) u16 16) u31 31)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3765⟩,⟨Z1051,(R u34 Z1906 34),Z2960,Z3918⟩⟩,⟨⟨⟨Z249,(R Z4016 u126 126),Z249,Z249⟩,Z1267,Z2217,Z3324⟩,⟨⟨Z613,(R Z4103 u103 103),Z613,Z613⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2762,Z3829⟩,⟨(R u18 Z1083 18),Z1959,Z3007,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3960 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2064,Z3117⟩,⟨⟨(R u1 Z426 1),(R Z4043 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2253,Z3464⟩,⟨⟨Z650,(R (R Z4124 u109 109) u112 112),Z650,Z650⟩,Z1506,Z2598,Z3688⟩,⟨(R (R Z969 u91 91) u115 115),(R u34 Z1811 34),Z2875,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3977 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,Z1400,Z2331,Z3536⟩,⟨⟨Z713,(R (R Z4140 u112 112) u126 126),Z713,Z713⟩,Z1540,Z2673,Z3739⟩,⟨Z1021,Z1866,Z2922,(R (R Z3906 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z218 u7 7),(R Z4000 u112 112),(R Z218 u7 7),(R Z218 u7 7)⟩,(R Z1229 u72 72),(R Z2191 u59 59),(R u127 Z3261 127)⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,Z1440,(R u63 Z2390 63),Z3577⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z4157 u115 115) u126 126),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,Z1649,Z2733,Z3789⟩,⟨Z1058,(R u34 Z1917 34),Z2964,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z293,Z4023,Z293,Z293⟩,(R Z1282 u91 91),Z2221,Z3333⟩,⟨⟨Z617,(R Z4107 u103 103),Z617,Z617⟩,Z1479,Z2499,Z3619⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),Z2778,Z3835⟩,⟨(R u82 Z1103 82),(R (R Z1984 u7 7) u55 55),(R u127 Z3050 127),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3964 u79 79) u91 91),Z88,Z88⟩,Z1176,Z2083,Z3121⟩,⟨⟨(R u65 Z447 65),(R Z4047 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2265,Z3489⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R Z4128 u109 109),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,Z1513,(R (R Z2619 u55 55) u59 59),Z3704⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),Z3885⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3983 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1199,(R u98 Z2148 98),(R u127 Z3249 127)⟩,⟨⟨Z524,(R Z4064 u126 126),Z524,Z524⟩,Z1404,Z2341,Z3542⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,(R u127 Z1583 127),(R Z2694 u115 115),Z3756⟩,⟨Z1032,Z1874,(R (R Z2938 u59 59) u61 61),(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1236,Z2200,(R u127 Z3297 127)⟩,⟨⟨Z595,(R Z4083 u109 109),Z595,Z595⟩,(R Z1444 u91 91),(R u63 Z2398 63),Z3589⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4161 u126 126),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1656,Z2749,Z3800⟩,⟨Z1065,(R u98 Z1937 98),Z2971,Z3929⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4028 u115 115),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u18 Z1293 18),Z2226,Z3341⟩,⟨⟨Z621,(R Z4111 u103 103),Z621,Z621⟩,Z1490,(R (R Z2537 u97 97) u115 115),Z3635⟩,⟨Z922,Z1752,Z2789,Z3849⟩,⟨(R u82 Z1113 82),Z2019,Z3085,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3969 u79 79) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1181,Z2106,(R u127 Z3163 127)⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,(R (R Z1364 u31 31) u59 59),Z2285,Z3496⟩,⟨⟨Z700,(R (R Z4132 u109 109) u126 126),Z700,Z700⟩,Z1521,Z2653,Z3719⟩,⟨(R u82 Z998 82),(R u98 Z1837 98),Z2901,(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,Z1208,(R u98 Z2157 98),(R u127 Z3253 127)⟩,⟨⟨Z530,(R Z4069 u109 109),Z530,Z530⟩,Z1413,Z2345,Z3547⟩,⟨⟨Z723,Z4149,Z723,Z723⟩,Z1606,Z2700,Z3761⟩,⟨Z1043,(R (R (R Z1899 u97 97) u103 103) u109 109),Z2948,(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1251,Z2206,Z3318⟩,⟨⟨Z603,Z4093,Z603,Z603⟩,Z1453,(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3602⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4165,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 (R u1 Z1666 1) 34),Z2753,Z3816⟩,⟨Z1074,(R u98 Z1948 98),Z2989,Z3933⟩⟩,⟨⟨⟨(R (R Z374 u7 7) u16 16),(R Z4034 u91 91),(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,(R u18 Z1306 18),Z2231,Z3397⟩,⟨⟨Z631,(R Z4115 u112 112),Z631,Z631⟩,Z1497,(R u34 (R u18 Z2557 18) 34),Z3644⟩,⟨Z935,Z1770,(R Z2805 u126 126),Z3861⟩,⟨(R u82 Z1120 82),Z2026,(R (R Z3092 u59 59) u64 64),(R Z3952 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3111⟩,⟨⟨(R u1 Z421 1),(R (R Z4040 u91 91) u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),Z2242,Z3460⟩,⟨⟨Z639,Z4121,Z639,Z639⟩,Z1502,(R u98 (R u82 Z2586 82) 98),Z3682⟩,⟨Z949,(R u34 Z1801 34),Z2859,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1188,(R u34 Z2119 34),Z3197⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1397,(R Z2302 u61 61),Z3521⟩,⟨⟨Z708,(R Z4137 u112 112),Z708,Z708⟩,Z1532,Z2665,Z3733⟩,⟨(R u82 Z1009 82),Z1852,Z2910,(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3997 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,Z2170,(R u127 Z3258 127)⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,Z1437,Z2382,Z3572⟩,⟨⟨Z815,(R Z4154 u115 115),Z815,Z815⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3773⟩,⟨Z1052,(R u34 Z1910 34),Z2961,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z261,(R Z4017 u91 91),Z261,Z261⟩,Z1268,Z2218,Z3325⟩,⟨⟨Z614,(R (R Z4104 u103 103) u109 109),Z614,Z614⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2767,Z3830⟩,⟨(R u18 Z1087 18),(R Z1979 u55 55),(R Z3016 u126 126),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3961 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1157,Z2070,Z3118⟩,⟨⟨(R u65 Z440 65),(R (R Z4044 u91 91) u115 115),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),Z2257,Z3465⟩,⟨⟨Z652,(R Z4125 u109 109),Z652,Z652⟩,Z1507,Z2604,Z3692⟩,⟨Z970,(R u34 Z1813 34),Z2878,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,Z1401,Z2332,Z3538⟩,⟨⟨Z714,(R Z4141 u115 115),Z714,Z714⟩,(R Z1548 u126 126),Z2690,Z3741⟩,⟨Z1023,Z1867,(R (R Z2933 u59 59) u61 61),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1231 u72 72),(R Z2193 u59 59),(R u127 Z3262 127)⟩,⟨⟨Z575,(R Z4078 u126 126),Z575,Z575⟩,(R Z1441 u91 91),(R u63 Z2392 63),Z3578⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4158,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1653,Z2739,Z3793⟩,⟨Z1059,(R u34 Z1922 34),Z2965,Z3924⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4024 u109 109),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R Z1285 u91 91),Z2222,Z3335⟩,⟨⟨Z618,(R (R Z4108 u103 103) u115 115),Z618,Z618⟩,Z1480,Z2511,Z3620⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z2779,Z3837⟩,⟨(R u82 Z1107 82),Z2011,(R u127 Z3056 127),(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3965 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1177,Z2086,Z3122⟩,⟨⟨(R u65 Z449 65),(R Z4048 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2269,Z3491⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R Z4129 u109 109),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,Z1515,(R (R Z2620 u55 55) u59 59),Z3706⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),Z3886⟩⟩,⟨⟨⟨Z175,(R Z3984 u91 91),Z175,Z175⟩,Z1200,(R u98 Z2151 98),(R u127 Z3250 127)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,Z1406,Z2342,Z3543⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,(R u127 Z1588 127),(R Z2695 u115 115),Z3758⟩,⟨Z1037,Z1875,Z2944,(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,Z2201,(R u127 Z3299 127)⟩,⟨⟨Z597,(R Z4085 u112 112),Z597,Z597⟩,(R Z1445 u91 91),(R u63 Z2399 63),Z3591⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4162,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1657,Z2750,Z3803⟩,⟨Z1069,(R u98 Z1938 98),Z2972,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4030,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R u18 Z1297 18),Z2228,Z3355⟩,⟨⟨Z622,(R Z4112 u103 103),Z622,Z622⟩,Z1494,(R (R Z2538 u97 97) u115 115),Z3637⟩,⟨Z924,Z1763,Z2795,Z3854⟩,⟨(R u82 Z1114 82),Z2020,Z3086,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3970 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R (R Z2111 u97 97) u109 109),(R u127 Z3165 127)⟩,⟨⟨Z497,(R Z4053 u103 103),Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2294,Z3498⟩,⟨⟨Z701,(R Z4133 u112 112),Z701,Z701⟩,Z1525,Z2654,Z3722⟩,⟨(R u82 Z999 82),(R u98 Z1838 98),Z2906,(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3988,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1210,(R u98 Z2160 98),(R u127 Z3254 127)⟩,⟨⟨Z531,(R Z4070 u112 112),Z531,Z531⟩,Z1420,Z2354,Z3553⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z4150,(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,Z1617,Z2706,Z3762⟩,⟨Z1044,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2953,(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1254,Z2207,Z3319⟩,⟨⟨Z605,Z4095,Z605,Z605⟩,Z1455,Z2446,Z3604⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R Z4166 u126 126),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R u1 Z1668 1) 34),Z2755,Z3817⟩,⟨Z1076,(R u98 Z1949 98),Z2991,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R (R Z375 u7 7) u16 16),(R Z4035 u91 91),(R (R Z375 u7 7) u16 16),(R (R Z375 u7 7) u16 16)⟩,(R u82 Z1316 82),Z2235,Z3399⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,Z1498,(R u34 (R u18 Z2560 18) 34),Z3651⟩,⟨Z936,Z1781,(R u127 Z2834 127),Z3864⟩,⟨(R u82 Z1121 82),Z2028,(R (R Z3093 u59 59) u64 64),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z2061 u72 72) u103 103) u112 112),Z3112⟩,⟨⟨(R u1 Z423 1),(R (R Z4041 u91 91) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),Z2247,Z3462⟩,⟨⟨Z640,Z4122,Z640,Z640⟩,Z1503,(R u98 (R u82 Z2587 82) 98),Z3684⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1802 34),Z2871,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3975 u79 79) u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1398,Z2329,Z3524⟩,⟨⟨Z709,(R Z4138 u112 112),Z709,Z709⟩,Z1534,Z2670,Z3735⟩,⟨(R u82 Z1011 82),Z1854,Z2911,(R Z3903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3998 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1223,Z2174,(R u127 Z3259 127)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4075,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1438,(R u63 Z2385 63),Z3574⟩,⟨⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R Z4155 u115 115),(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z825 u72 72) u79 79) u112 112)⟩,Z1643,(R (R Z2724 u55 55) u61 61),Z3774⟩,⟨Z1053,(R u34 Z1911 34),Z2962,Z3920⟩⟩,⟨⟨⟨Z281,Z4019,Z281,Z281⟩,Z1271,Z2219,Z3327⟩,⟨⟨Z615,(R (R Z4105 u103 103) u112 112),Z615,Z615⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3617⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),Z2768,Z3831⟩,⟨(R u18 Z1089 18),(R (R Z1982 u7 7) u55 55),(R Z3017 u126 126),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3962 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,Z2076,Z3119⟩,⟨⟨(R u65 Z443 65),(R Z4045 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1334 82),Z2258,Z3467⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R Z4126 u109 109),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,Z1509,(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),Z3883⟩⟩,⟨⟨⟨Z139,(R Z3979 u79 79),Z139,Z139⟩,Z1196,(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1402,Z2333,Z3539⟩,⟨⟨Z716,(R Z4142 u115 115),Z716,Z716⟩,(R Z1551 u126 126),Z2691,Z3745⟩,⟨Z1025,Z1868,(R (R Z2934 u59 59) u61 61),(R (R Z3908 u72 72) u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4005 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1234 u72 72),(R Z2195 u59 59),(R u127 Z3263 127)⟩,⟨⟨Z593,(R Z4079 u103 103),Z593,Z593⟩,(R Z1442 u91 91),(R u63 Z2394 63),Z3579⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4159,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1654,Z2747,Z3794⟩,⟨Z1063,(R u98 Z1932 98),Z2966,Z3925⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4025 u112 112),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1288,Z2223,Z3337⟩,⟨⟨Z619,(R Z4109 u103 103),Z619,Z619⟩,Z1481,Z2512,Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z3847⟩,⟨(R u82 Z1108 82),Z2013,(R (R Z3068 u91 91) u115 115),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3966 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1179,Z2088,Z3123⟩,⟨⟨(R u65 Z450 65),(R (R Z4049 u91 91) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,(R Z2275 u112 112),Z3493⟩,⟨⟨Z671,(R Z4130 u109 109),Z671,Z671⟩,Z1516,Z2647,Z3716⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),Z2898,(R Z3895 u72 72)⟩⟩,⟨⟨⟨Z176,Z3985,Z176,Z176⟩,Z1202,(R u98 Z2152 98),(R u127 Z3251 127)⟩,⟨⟨Z528,(R Z4067 u103 103),Z528,Z528⟩,Z1407,Z2343,Z3545⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,(R u127 Z1594 127),(R Z2696 u115 115),Z3759⟩,⟨Z1038,Z1877,Z2946,(R (R Z3912 u72 72) u115 115)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,Z2203,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1447,(R u63 Z2401 63),Z3595⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4163,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1658,Z2751,Z3806⟩,⟨Z1070,(R u98 Z1942 98),Z2977,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z369,Z4032,Z369,Z369⟩,(R u18 Z1299 18),Z2229,Z3366⟩,⟨⟨Z628,(R (R Z4113 u103 103) u126 126),Z628,Z628⟩,Z1495,Z2541,Z3639⟩,⟨Z926,Z1765,(R Z2801 u126 126),Z3858⟩,⟨(R u82 Z1115 82),Z2021,Z3087,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3971 u79 79) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,(R (R Z2112 u97 97) u109 109),Z3194⟩,⟨⟨Z498,Z4054,Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3505⟩,⟨⟨Z703,(R Z4134 u112 112),Z703,Z703⟩,Z1527,Z2655,Z3724⟩,⟨(R u82 Z1000 82),(R u98 Z1839 98),Z2907,(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z3993 u103 103),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1212,(R u98 Z2161 98),(R u127 Z3255 127)⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,Z1432,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3559⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4151 u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R (R Z1628 u31 31) u64 64),Z2710,Z3763⟩,⟨Z1046,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2958,(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1256,Z2209,Z3321⟩,⟨⟨Z608,Z4099,Z608,Z608⟩,Z1464,(R Z2456 u64 64),Z3613⟩,⟨⟨(R u82 Z902 82),(R Z4167 u126 126),(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 (R u1 Z1669 1) 34),Z2757,Z3823⟩,⟨(R u18 Z1077 18),(R u98 Z1950 98),Z2994,Z3935⟩⟩,⟨⟨⟨(R (R Z378 u7 7) u16 16),(R Z4036 u91 91),(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,(R u82 Z1319 82),Z2236,Z3424⟩,⟨⟨Z633,(R Z4118 u115 115),Z633,Z633⟩,Z1499,(R u34 (R u18 Z2561 18) 34),Z3661⟩,⟨Z937,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u127 Z2841 127),Z3866⟩,⟨Z1126,Z2029,(R (R Z3094 u59 59) u64 64),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
