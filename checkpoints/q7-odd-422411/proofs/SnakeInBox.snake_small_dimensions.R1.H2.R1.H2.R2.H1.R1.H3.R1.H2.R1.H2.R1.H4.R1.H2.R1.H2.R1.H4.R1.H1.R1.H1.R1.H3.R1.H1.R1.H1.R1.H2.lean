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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906611405) (lf 10201333784) (lf 9518817198302440800262)) (node (lf 106113677893785) (lf 133056209641634) (lf 16241361010) (lf 106113677893785)) (node (lf 15906349229) (lf 16712130803) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860061) (lf 3440943) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10403045515) (lf 133605092909203) (lf 1335392) (lf 10403045515)) (node (lf 1876141) (lf 1117020815994978472) (lf 1876141) (lf 1876141)) (node (lf 91882494649641645356941328) (lf 1121530463204868280) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 106115557171361) (lf 3547567) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 12013756563) (lf 1540279456911376406) (lf 12483264570) (lf 12013756563)) (node (lf 15637749927) (lf 132507057627309) (lf 15637749927) (lf 15637749927)) (node (lf 1089970077883973778) (lf 1126035162746568894) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1876173) (lf 3539291) (lf 1876173) (lf 1876173))) (node (node (lf 50029859659787) (lf 1558296054712582170) (lf 827488) (lf 50029859659787)) (node (lf 129205167055019) (lf 1666395641519685682) (lf 129205167055019) (lf 129205167055019)) (node (lf 136902151184565) (lf 3457291) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663051) (lf 3539307) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1204363) (lf 183623811194950) (lf 10469769244) (lf 1204363)) (node (lf 417827) (lf 1908965) (lf 417827) (lf 417827)) (node (lf 1360113478899417126) (lf 136905775554793) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 106115557187741) (lf 3244337) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 13624369291) (lf 7852433491) (lf 11677728814) (lf 13624369291)) (node (lf 56628540153895) (lf 1630361895557480490) (lf 56628540153895) (lf 56628540153895)) (node (lf 132504104607919) (lf 8389566573) (lf 132504104607919) (lf 132504104607919)) (node (lf 869299194305118368) (lf 3359055) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 954862087250813074) (lf 9076770979996205891734) (lf 639043) (lf 954862087250813074)) (node (lf 1400875) (lf 16175194287) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 1024065) (lf 12416622771) (lf 12416622771)) (node (lf 56630151028807) (lf 3514795) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 85772310036618) (lf 53332555816989) (lf 16107044960) (lf 85772310036618)) (node (lf 8633913990596238000266) (lf 134706483585203) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 864792845361676440) (lf 3408159) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 58829174300683) (lf 3252619) (lf 58829174300683) (lf 58829174300683)))) (node (node (node (lf 2617319431) (lf 62127843434513) (lf 14362001438) (lf 2617319431)) (node (lf 1466531) (lf 1612345848116297766) (lf 1466531) (lf 1466531)) (node (lf 105015240155307) (lf 136905641238745) (lf 105015240155307) (lf 105015240155307)) (node (lf 12953575611) (lf 3506487) (lf 12953575611) (lf 12953575611))) (node (node (lf 9887797121271134789642) (lf 14295916693) (lf 15704342582) (lf 9887797121271134789642)) (node (lf 95668787273890) (lf 8781713157805590528170) (lf 95668787273890) (lf 95668787273890)) (node (lf 32439284441139) (lf 2056415) (lf 32439284441139) (lf 32439284441139)) (node (lf 581699) (lf 3359063) (lf 581699) (lf 581699))) (node (node (lf 47832447000599) (lf 53332287348761) (lf 16107044942) (lf 47832447000599)) (node (lf 58827831894059) (lf 1085498367919587536) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443220149) (lf 794689) (lf 16443220149) (lf 16443220149)) (node (lf 7047028807) (lf 3424615) (lf 7047028807) (lf 7047028807))) (node (node (lf 1286173) (lf 14832795804) (lf 15705350250) (lf 1286173)) (node (lf 4094042157) (lf 9076897096180008894642) (lf 4094042157) (lf 4094042157)) (node (lf 1414162721943142426) (lf 3522847) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15705137290) (lf 3416479) (lf 15705137290) (lf 15705137290)))) (node (node (node (lf 13356032135) (lf 1728595) (lf 16107044894) (lf 13356032135)) (node (lf 1417385) (lf 108807751488355205353373736) (lf 1417385) (lf 1417385)) (node (lf 8781505959233624260750) (lf 1121531563521933528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 106115691421873) (lf 3506491) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 5570453523) (lf 16443482325) (lf 12482986042) (lf 5570453523)) (node (lf 2751782921) (lf 1941613) (lf 2751782921) (lf 2751782921)) (node (lf 63225610002451) (lf 2023615) (lf 63225610002451) (lf 63225610002451)) (node (lf 1679561) (lf 3539287) (lf 1679561) (lf 1679561))) (node (node (lf 1269787) (lf 136903762026649) (lf 786522) (lf 1269787)) (node (lf 96218878664843) (lf 1990771) (lf 96218878664843) (lf 96218878664843)) (node (lf 1396146674501730326) (lf 3482023) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14564335817) (lf 3211625) (lf 14564335817) (lf 14564335817))) (node (node (lf 8117414157133615890572) (lf 1859683) (lf 1015910) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 136905641320629) (lf 15906218155) (lf 15906218155)) (node (lf 9224227824150619963546) (lf 3309861) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906480331) (lf 1015824) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1138823) (lf 8707854109071898132620) (lf 10201563160) (lf 1138823)) (node (lf 10805805208) (lf 827491) (lf 16644014200) (lf 10805805208)) (node (lf 8707709976289488486540) (lf 16712130775) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 95509714830349899516968988) (lf 3457327) (lf 95509714830349899516968988) (lf 95509714830349899516968988))) (node (node (lf 11476787339) (lf 117661972979858) (lf 15704809578) (lf 11476787339)) (node (lf 1876149) (lf 1925227) (lf 1876149) (lf 1876149)) (node (lf 106114751783085) (lf 16846315755) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557105825) (lf 3178821) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 14161240211) (lf 122610110882003) (lf 12885688384) (lf 14161240211)) (node (lf 12416589993) (lf 1067481769849749676) (lf 12416589993) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 1024121) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876181) (lf 3318163) (lf 1876181) (lf 1876181))) (node (node (lf 50031738740763) (lf 1558295504352788506) (lf 1876064) (lf 50031738740763)) (node (lf 129205167022219) (lf 1666395090623021106) (lf 129205167022219) (lf 129205167022219)) (node (lf 106115288604825) (lf 3326221) (lf 106115288604825) (lf 106115288604825)) (node (lf 50033081294923) (lf 3482023) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 1335435) (lf 183623744045126) (lf 10469998620) (lf 1335435)) (node (lf 811043) (lf 1941733) (lf 811043) (lf 811043)) (node (lf 166029477404714) (lf 136905775554777) (lf 166029477404714) (lf 166029477404714)) (node (lf 106115557138589) (lf 3408183) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 13624500363) (lf 14564368595) (lf 11677958190) (lf 13624500363)) (node (lf 30239724199943) (lf 138004481728715) (lf 30239724199943) (lf 30239724199943)) (node (lf 132504104607917) (lf 14020088509751603462204) (lf 132504104607917) (lf 132504104607917)) (node (lf 869299194305052832) (lf 3457359) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1237015) (lf 9076798002144061472918) (lf 786499) (lf 1237015)) (node (lf 32438747504683) (lf 1974385) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685058227) (lf 991345) (lf 12685058227) (lf 12685058227)) (node (lf 56630687948871) (lf 3162467) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 102265051635858) (lf 68725718605853) (lf 16241279072) (lf 102265051635858)) (node (lf 1417261) (lf 9224480056519836844242) (lf 1417261) (lf 1417261)) (node (lf 1414163272303001642) (lf 3440927) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 58829979607051) (lf 3449251) (lf 58829979607051) (lf 58829979607051)))) (node (node (node (lf 11208302727) (lf 14027423944) (lf 737310) (lf 11208302727)) (node (lf 1859747) (lf 1612345848116068390) (lf 1859747) (lf 1859747)) (node (lf 8781505959783715651750) (lf 136905641238713) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12953575599) (lf 3522871) (lf 12953575599) (lf 12953575599))) (node (node (lf 9597698182) (lf 14832836821) (lf 16107044918) (lf 9597698182)) (node (lf 92370185240710) (lf 9224444023324234301610) (lf 92370185240710) (lf 92370185240710)) (node (lf 63225610018867) (lf 2056383) (lf 63225610018867) (lf 63225610018867)) (node (lf 614467) (lf 3424599) (lf 614467) (lf 614467))) (node (node (lf 47832447049751) (lf 136903762043093) (lf 1015886) (lf 47832447049751)) (node (lf 58827026554891) (lf 1085498367919587504) (lf 58827026554891) (lf 58827026554891)) (node (lf 9002857885867424759956) (lf 3162371) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4899528713) (lf 3457383) (lf 4899528713) (lf 4899528713))) (node (node (lf 121506840682651) (lf 14832730268) (lf 1015909) (lf 121506840682651)) (node (lf 11879686315) (lf 9224480055968940048562) (lf 11879686315) (lf 11879686315)) (node (lf 105015911276715) (lf 3178789) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315497035) (lf 3506557) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 9740205152083657170950) (lf 63228026216531) (lf 1015838) (lf 9740205152083657170950)) (node (lf 1482921) (lf 136905372803273) (lf 1482921) (lf 1482921)) (node (lf 1450033) (lf 1121531563521933496) (lf 1450033) (lf 1450033)) (node (lf 106115691389105) (lf 3522875) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 12013707411) (lf 1761367) (lf 12483035194) (lf 12013707411)) (node (lf 7046832169) (lf 132507057873101) (lf 7046832169) (lf 7046832169)) (node (lf 133603213615283) (lf 1958111) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745097) (lf 3391835) (lf 1745097) (lf 1745097))) (node (node (lf 32437673631771) (lf 136903761928345) (lf 1876058) (lf 32437673631771)) (node (lf 129204361732267) (lf 64329148424243) (lf 129204361732267) (lf 129204361732267)) (node (lf 1396146124410372118) (lf 3514795) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638077641) (lf 3309929) (lf 15638077641) (lf 15638077641))) (node (node (lf 157232243359766) (lf 63229100089443) (lf 15704490090) (lf 157232243359766)) (node (lf 12685025453) (lf 136905641074869) (lf 12685025453) (lf 12685025453)) (node (lf 9224227823600260169882) (lf 3326245) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13758980237) (lf 10200793112) (lf 13758980237) (lf 13758980237))))) (node (node (node (node (lf 1204359) (lf 1504246261309063238) (lf 102265050841116) (lf 1204359)) (node (lf 12886220952) (lf 860261) (lf 12886220952) (lf 12886220952)) (node (lf 1433647) (lf 16577880279) (lf 1433647) (lf 1433647)) (node (lf 106115557187765) (lf 3506479) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13624270987) (lf 133055135768722) (lf 1015843) (lf 13624270987)) (node (lf 1026919682631073954) (lf 1630362445917470794) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 132503030849709) (lf 16846315707) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115288670369) (lf 3293509) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 14161436819) (lf 9076798002144061571270) (lf 131954281152576) (lf 14161436819)) (node (lf 15637815465) (lf 1080994217999302828) (lf 15637815465) (lf 15637815465)) (node (lf 1482805) (lf 1024113) (lf 1482805) (lf 1482805)) (node (lf 125358554317000) (lf 3375457) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 102814874558611) (lf 1810525) (lf 835680) (lf 102814874558611)) (node (lf 6862972516324592599178) (lf 138005152948435) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 136902151184553) (lf 3457297) (lf 136902151184553) (lf 136902151184553)) (node (lf 58829979639883) (lf 3391859) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1335443) (lf 1712209) (lf 1335326) (lf 1335443)) (node (lf 1368227) (lf 2007269) (lf 1368227) (lf 1368227)) (node (lf 166029477404710) (lf 136905775456473) (lf 166029477404710) (lf 166029477404710)) (node (lf 106115557073053) (lf 3424567) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 15944059559947) (lf 14832804051) (lf 14362001462) (lf 15944059559947)) (node (lf 56628540203047) (lf 9224444023324234498250) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607913) (lf 2056439) (lf 132504104607913) (lf 132504104607913)) (node (lf 869299194036617376) (lf 3490127) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 30238650343447) (lf 9076798001593970114710) (lf 1015875) (lf 30238650343447)) (node (lf 58827026571307) (lf 132507057856689) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443154611) (lf 991329) (lf 16443154611) (lf 16443154611)) (node (lf 56630151012359) (lf 3342691) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 102265051635850) (lf 68725987057693) (lf 16643981408) (lf 102265051635850)) (node (lf 4094009387) (lf 9224480056519836844210) (lf 4094009387) (lf 4094009387)) (node (lf 1414163272303001626) (lf 3473695) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 129206375243915) (lf 3187075) (lf 129206375243915) (lf 129206375243915)))) (node (node (node (lf 11208351879) (lf 16107839692) (lf 786462) (lf 11208351879)) (node (lf 434217) (lf 1612345298024710182) (lf 434217) (lf 434217)) (node (lf 8781505959783715651726) (lf 136905641107641) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12819325103) (lf 3391803) (lf 12819325103) (lf 12819325103))) (node (node (lf 1225023082331250700) (lf 16443449557) (lf 1015862) (lf 1225023082331250700)) (node (lf 1384489) (lf 9224435015574619766954) (lf 1384489) (lf 1384489)) (node (lf 32439284424723) (lf 2023663) (lf 32439284424723) (lf 32439284424723)) (node (lf 811075) (lf 3473751) (lf 811075) (lf 811075))) (node (node (lf 118207768879251) (lf 136903762043081) (lf 14362083414) (lf 118207768879251)) (node (lf 90068884478223274941366282) (lf 1085498367919390896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1396146674501828646) (lf 3350935) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564270279) (lf 3506535) (lf 14564270279) (lf 14564270279))) (node (node (lf 8117414157133615939732) (lf 1827030) (lf 1876092) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 2007157) (lf 12684992683) (lf 12684992683)) (node (lf 9224227824150620029098) (lf 3195173) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14027432139) (lf 3383707) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 9814001136677395988491) (lf 133605092925651) (lf 1335386) (lf 9814001136677395988491)) (node (lf 1876137) (lf 136905372803241) (lf 1876137) (lf 1876137)) (node (lf 26941189333009) (lf 1121531563521802424) (lf 26941189333009) (lf 26941189333009)) (node (lf 106115691389089) (lf 3326269) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 12013723795) (lf 1540279456911474758) (lf 128655343566906) (lf 12013723795)) (node (lf 7046897705) (lf 132507057873069) (lf 7046897705) (lf 7046897705)) (node (lf 133603213598867) (lf 1958079) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876169) (lf 3473755) (lf 1876169) (lf 1876169))) (node (node (lf 50029859676187) (lf 977398781112287384) (lf 16107044954) (lf 50029859676187)) (node (lf 129205167038635) (lf 1666395641519816786) (lf 129205167038635) (lf 129205167038635)) (node (lf 1515577) (lf 3547567) (lf 1515577) (lf 1515577)) (node (lf 15638143177) (lf 3391851) (lf 15638143177) (lf 15638143177))) (node (node (lf 19193389082) (lf 106994141370980030466244642) (lf 136355548954736) (lf 19193389082)) (node (lf 11879686285) (lf 1103514964915290292) (lf 11879686285) (lf 11879686285)) (node (lf 1548349) (lf 3326251) (lf 1548349) (lf 1548349)) (node (lf 14832771277) (lf 10200989720) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1335431) (lf 183623811194954) (lf 10469720092) (lf 1335431)) (node (lf 352291) (lf 1876195) (lf 352291) (lf 352291)) (node (lf 26941189349415) (lf 2039929) (lf 26941189349415) (lf 26941189349415)) (node (lf 106115557187757) (lf 3522863) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 11476885643) (lf 5973385299) (lf 1335420) (lf 11476885643)) (node (lf 30239724216359) (lf 1630362445917470762) (lf 30239724216359) (lf 30239724216359)) (node (lf 106114751783081) (lf 16846250171) (lf 106114751783081) (lf 106114751783081)) (node (lf 869299194305118384) (lf 3342661) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 99516339658901) (lf 9076798002144061571222) (lf 12885917760) (lf 99516339658901)) (node (lf 15637881001) (lf 16175194347) (lf 15637881001) (lf 15637881001)) (node (lf 3825639475) (lf 1024097) (lf 3825639475) (lf 3825639475)) (node (lf 1630279) (lf 3490145) (lf 1630279) (lf 1630279))) (node (node (lf 102814874558603) (lf 68725987057755) (lf 15704342624) (lf 102814874558603)) (node (lf 8633859947400709554314) (lf 134706483716275) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136902151184537) (lf 3359007) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033081278475) (lf 3424627) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 89070240874630) (lf 53331750412305) (lf 12482723870) (lf 89070240874630)) (node (lf 1400995) (lf 1612345848116297798) (lf 1400995) (lf 1400995)) (node (lf 166029410254886) (lf 136905775456441) (lf 166029410254886) (lf 166029410254886)) (node (lf 851282596235411612) (lf 3473719) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 24740957921293) (lf 16443416787) (lf 786486) (lf 24740957921293)) (node (lf 56628540137479) (lf 9224444023324234498218) (lf 56628540137479) (lf 56628540137479)) (node (lf 1466419) (lf 2056431) (lf 1466419) (lf 1466419)) (node (lf 869298094524989600) (lf 3539279) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 47830836387863) (lf 1777753) (lf 786510) (lf 47830836387863)) (node (lf 32438747488267) (lf 132507057660081) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443187381) (lf 925793) (lf 16443187381) (lf 16443187381)) (node (lf 13423403142) (lf 3408231) (lf 13423403142) (lf 13423403142))) (node (node (lf 102264984453258) (lf 14832795852) (lf 1015904) (lf 102264984453258)) (node (lf 3020251149) (lf 9224480056519836713138) (lf 3020251149) (lf 3020251149)) (node (lf 1414163272302936090) (lf 3490079) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 13691871370) (lf 3219847) (lf 13691871370) (lf 13691871370)))) (node (node (node (lf 13355901063) (lf 16107839688) (lf 1875998) (lf 13355901063)) (node (lf 10773348927599370633250) (lf 1908841) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 8781505959783715618958) (lf 136904835801273) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1581121) (lf 3440955) (lf 1581121) (lf 1581121))) (node (node (lf 1225023082331250696) (lf 14564368533) (lf 12482887738) (lf 1225023082331250696)) (node (lf 3825541159) (lf 9224444022773874507946) (lf 3825541159) (lf 3825541159)) (node (lf 63225878470707) (lf 2023647) (lf 63225878470707) (lf 63225878470707)) (node (lf 11953940565911115726914) (lf 3490135) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1253401) (lf 136903762043033) (lf 14362312790) (lf 1253401)) (node (lf 102816082665643) (lf 1085498367650955440) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146674501828630) (lf 3449251) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012103) (lf 3539303) (lf 15638012103) (lf 15638012103))) (node (node (lf 8117414155484147122316) (lf 1585320401323098192) (lf 15704342630) (lf 8117414155484147122316)) (node (lf 11611234445) (lf 136905641320661) (lf 11611234445) (lf 11611234445)) (node (lf 9224227824150620029082) (lf 3227941) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738507) (lf 786448) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 10403029131) (lf 133604958691475) (lf 786467) (lf 10403029131)) (node (lf 1482925) (lf 1080992018976014504) (lf 1482925) (lf 1482925)) (node (lf 62125695688721) (lf 1121531562716496056) (lf 62125695688721) (lf 62125695688721)) (node (lf 106115557171377) (lf 3350935) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 14161207443) (lf 1540279456911474710) (lf 131953878499386) (lf 14161207443)) (node (lf 11879653543) (lf 130307900154029) (lf 11879653543) (lf 11879653543)) (node (lf 837768498751226002) (lf 1827007) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1745101) (lf 3490139) (lf 1745101) (lf 1745101))) (node (node (lf 50031738724379) (lf 1558296054712647706) (lf 1015898) (lf 50031738724379)) (node (lf 102816082649227) (lf 1666395641519816754) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115288703129) (lf 3293449) (lf 106115288703129) (lf 106115288703129)) (node (lf 8560262142083443769480) (lf 3457387) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 19193389078) (lf 128658163130530) (lf 16107143280) (lf 19193389078)) (node (lf 15906250925) (lf 1117027413064843444) (lf 15906250925) (lf 15906250925)) (node (lf 33539064504349) (lf 3408175) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906513101) (lf 117657945423896) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p1640691 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e1fb811f0851 0xd9a242c1d90389 0xfac1c0436787ea 0x1226031807a890f) (w 0x12121e9c35907a5 0x80c0e2448b83ea 0xdc61ae83708407 0xdb2246c0ad0211)) (q (w 0x1f2247c38307c6 0x344085449180c6 0x24409e800e8927 0x125e247807c892b) (w 0x4fa24cc04d00fd 0x95c18f449b8292 0xf1e1e483c6893b 0xeb21d5c3e30755))) (q (q (w 0x127e1c283ad8792 0xe521abc3570719 0x128e1b484a187e2 0x3a252c34908dd) (w 0x1084007441d883a 0xd661ac83828843 0x1ae036800900d5 0x564036c35b0721)) (q (w 0xfac1d9438386de 0x129e120836b0767 0xdaa1d8c3f50761 0x1b40ad44a986ae) (w 0xd741c3406d86de 0x12ae1dc810d070f 0xdba1d8c3b10789 0x95c18e435b86b6)))) (q (q (q (w 0x12b61d181b686df 0x109e23a84270149 0xd5604b835506f5 0x5d21bdc0210231) (w 0x69a257c177004e 0x12841c544b18252 0xea2259c15b02da 0xeea1d4c3c507ea)) (q (w 0x4a423f43f587e2 0xeac1b644b58856 0x11b225cc209096f 0x11b21a1c3470686) (w 0xe321a5c34b069e 0x4ac0d5438d890e 0x37c1bd817888db 0xdee19f833b0662))) (q (q (w 0xbaa243c27b08cd 0x1fa25dc287051a 0xa8225ec10d091e 0xa8616a82d303b6) (w 0xd2c234834d08f9 0xa24146831a8697 0x7640ee82d688fb 0x11bc1358458897f)) (q (w 0x40415944c18812 0xfac1f344c381ea 0xae41694397872e 0x131614582c287cf) (w 0xd4a263c38d021d 0x41b9835387da 0x3340698373812e 0x13261f883e481a7))))) (q (q (q (q (w 0x132e1f283f1079d 0xdfa266c0f301d1 0xe561ca837f87e2 0xe6a058c08d0161) (w 0xa1c140435d86ba 0x5ec21d439b8126 0xada267c12f026e 0xa02012c023004a)) (q (w 0xdfc1f242818602 0xf7e1f183de86ff 0xf9607a80fb0229 0xf72268c13702d9) (w 0x134e1c583dd87e2 0x7121e8c3eb07a1 0xe3408443eb8466 0xc7c0a782fc871b))) (q (q (w 0x31c14f414f8632 0xab226ac319063a 0xd4c1d144d7864e 0xdca000c1b70002) (w 0x56a1a9c131026a 0xa1c13f438d871a 0xd1c1a8844684ff 0x9c40df827286a3)) (q (w 0x9ce11c82ea84e3 0x31e18c80c70639 0x21d1c3f106d1 0x1fa000c1e303ce) (w 0xb0a1f8c1570952 0x4b416942c38402 0x12a604081a8888f 0x12241d1c3a30775)))) (q (q (q (w 0x9821ddc06304c2 0xb0a26cc1e500ba 0x136e16b82d101fe 0x13760a6815102e9) (w 0x10aa26fc05b00f5 0x129c03d442b868e 0x10a62158428894f 0x6da215c1890951)) (q (w 0x6440bc43a7874e 0xede1e483b689c3 0xe4a271c1cf0489 0x5c12343938742) (w 0xe4c0ad4017848a 0x5e00b84e28743 0x982271c06302e1 0xe940db44e580c6))) (q (q (w 0xe961e483be836f 0xabc156802b03dd 0xf260be81a6877f 0x1f2273c1f503dd) (w 0x24c13f44b98972 0x50e048814284ff 0x50217ec28d05f9 0x23c07241418122)) (q (w 0x3a604780e881cb 0x2ca073c08f01cd 0x24409f40b3811a 0xbfe14682fe827f) (w 0xb1214fc289053d 0x24424d42c58516 0xa0604982808937 0x352266c08f0999)))))) (q (q (q (q (q (w 0xa1414c40d5810e 0x22e045827c850b 0x2069c08701a5 0xd8400e40018366) (w 0x9f61ba8096803b 0x25a14cc377012d 0xf8c1b2409786f2 0x761f1801c86c3)) (q (w 0x9f21b2c3ed0795 0xfa414c427d87de 0xd7e1e1835e8533 0xd8a0dbc3c3036d) (w 0xe7c1be4363873e 0xdde1cf839c86eb 0x3a046c08d001d 0x23c00740938126))) (q (q (w 0x246048800e811f 0x3a1bcc40d001d 0x1c052400f8846 0x2e00580a4800f) (w 0x22a006c00d0149 0x242045c283036a 0xb52048c00b000e 0x6d60d280a58402)) (q (w 0xbca139c22d04e5 0x1f2141c2ed045e 0x3fc262437d896e 0x13621cec2d105ae) (w 0x114111439f84d6 0xdf61be82068447 0x5741e443c38422 0xf2e00a808c8793)))) (q (q (q (w 0x6aa1f1c1b707b5 0xb4a1f4c12b030e 0x9ac12f43ed857a 0xfc11243ef80ba) (w 0xb4a01fc24b048a 0x5e20edc2d503b6 0x38e071840d80ce 0x6440c380dd02f1)) (q (w 0x13a614d81c48847 0x95612a82530389 0x96e12d82590389 0x6b2275c2c70681) (w 0x7f424244ed82ce 0xa6c0a744858466 0x59c18f414f8376 0x5e4020814089df))) (q (q (w 0xe6c15a414182ea 0x13c60a882fc856b 0xbba279c04d00f5 0xbb227ac2f90276) (w 0x69a111c2eb0446 0x71227bc191030e 0xbec18e44f98576 0x13ee11781c485f7)) (q (w 0xfaa27ec05300fd 0xbdc17543eb83ee 0x86c11f44ff843a 0x140624a8176847f) (w 0xeea281c05102b1 0x1341f84505809a 0x14260b2831e8a0f 0xc6c285c23505f9))))) (q (q (q (q (w 0x143e13c82908a1b 0x144611a822b05d5 0x462289c1250229 0x5d2266c117099a) (w 0x7e40f745158276 0x6a228bc2b7055e 0x304059451982be 0x146e0ee81c48183)) (q (w 0x147609d82f905d9 0x147e0bc804102e9 0xa42290c05d00f9 0x132c16e452387a2) (w 0x14960fa821285bb 0xbcc175814d027d 0x91c0ea81ce8a4f 0x3e416941d5849a))) (q (q (w 0x14a61ca816a849b 0x552295c13705c1 0x4ac27b452d826e 0x7740eb824a8a5f) (w 0x14a6294810e8a63 0xb5a299c0ad08c9 0x13e229ac20d052e 0xbc1b944f9897e)) (q (w 0x146c18d402d805a 0xbe09f849b0146 0x26406182d70589 0x122c0ee831b02d2) (w 0xadc145825b038a 0x5cc28e8191055e 0xbb41758045005e 0xbe19e83010a22)))) (q (q (q (w 0x77615781f9056d 0x26c0dc82bb053d 0xcf40ee8173027e 0xb5414f41f9808a) (w 0x7b40fa80e50222 0x27c18d81f9055a 0x5cc09f849b0136 0xcf401781b903ba)) (q (w 0xc0417682eb008a 0x4461218222805f 0x113c0b9c34708a5 0x7e61a2846e83db) (w 0xd2423f429f86a2 0x11a214fc29f088a 0x7e2162c47f068e 0x10ba162c2c5069e))) (q (q (w 0xd1c23f43498a66 0x7e42344373869e 0xb1408884ea83f3 0xc041758511005e) (w 0xb1c15e82ae805f 0x106c1a384148223 0x11fe0c8829e888b 0x11fc0bc802903dd)) (q (w 0x77415b82af0202 0x24424d80dd0222 0xa24063831d0292 0xbac022802f0632) (w 0x10d215bc30105da 0xd14219447f87e2 0x12c0ae847f07e2 0x10641a2841a87e3))))))) (q (q (q (q (q (q (w 0x1354298812f07e2 0x24424d80dd0222 0x114063831d0292 0xc6414482ed05d6) (w 0xadc19d8301005e 0x44426a81bb0446 0x524144809101ba 0xc7406383190936)) (q (w 0xbb41758045005e 0x48c003402f8602 0x2340894223824e 0x2360058007011e) (w 0x1a15bc4170015 0xadc1bc43f1882e 0x5405942b787e2 0xf2a1bcc1150226))) (q (q (w 0x147c08a81130042 0x236006808c8797 0xada1e5c3cb02f1 0x44a15bc417001a) (w 0x7fc26243f18592 0x102a20bc2d305ae 0x1a20cc26704d2 0x117a219c16102ca)) (q (w 0x9b620c840704da 0x130220cc1850351 0x5940d6426d84da 0xac4191839a88ff) (w 0xd7c04b42b18566 0x8540dc8216812f 0x85e0df8212842b 0x54426e802702ed)))) (q (q (q (w 0x9e19f8331029a 0xa3a130c1e504c1 0x344153428f85ba 0x99e133841285bb) (w 0x120a1afc49f0219 0x104e1a1846f069a 0x110e1a884a50885 0x50a252c18709c1)) (q (w 0x50e0a682e9008a 0x5a174c1e508f5 0x44a0ebc24503ae 0xada011c1170046) (w 0x13e2122c12d0256 0xc7c20b831b046a 0xbe191802e856f 0x6a2260c29d082d))) (q (q (w 0x13160b381910312 0xb0a140c2870501 0xc9c21142c38516 0x131604084c48847) (w 0x38a26ec30109fd 0x3404840e3864e 0x13e6192851c8123 0x13020a7c1bd029d)) (q (w 0x6441f444c18132 0x13e618084f887d3 0xf2a258c1930961 0x83c10443cb832a) (w 0xbfc17644ff8396 0xc5c16945118506 0x147613d82908a37 0x83e229820f07f1))))) (q (q (q (q (w 0xefa298c1cb0525 0xa1c299c1c10516 0xa2414582d28a6f 0x114c0e584788a73) (w 0x14f60e7824a8a77 0xabc156802b01c9 0xfdc108844e8057 0xbbc191827e8423)) (q (w 0x15060c480828a7f 0xf2a2a1c32502e9 0x34049454581ae 0x24e14380070016) (w 0x49e0b28127034d 0x147c0bc802900d1 0x9601280328a3f 0x3a2a3c13702ad))) (q (q (w 0x11c4006800b000e 0x34003808e801f 0x1526049851088e3 0x1244203c05b080d) (w 0xdfc084454b80fa 0x144259437f85be 0xea61d482768a9b 0x153e22781e508b1)) (q (w 0x552203c063080d 0x9ec05682dd09a6 0x8a41f142dd826e 0x74405d828503e6) (w 0xa5415482e305be 0x34416e81090522 0xf7c1e9835904f6 0x5541c584c9071e)))) (q (q (q (w 0x9da05dc0ad026e 0x144128823f0762 0x14c02683fe8213 0x34003842082ab) (w 0x13c21641f38016 0x1242027c15507fa 0x7ca0aac10b091e 0x127c10341f388c6)) (q (w 0x3440aa42298216 0xb7602d84f284a3 0x14aa171c3a307dd 0xa2418c438b8436) (w 0x2b423b4319851a 0xec608684930862 0xa42104c1cb0411 0xd1c22b43df815a))) (q (q (w 0xa5c1f343e388aa 0x2fe05f80b287cf 0xfbe0c5815f0951 0xff617c81610639) (w 0xffe0a581490961 0x302210c3a309b1 0xdc403e442d802a 0xa540e882848863)) (q (w 0x8040e241d18522 0xd4a142c2d5097e 0x32c06780ab014e 0x115e0b081a888ab) (w 0x1042022c045027d 0x8cc142413f809e 0x1046247810a850b 0x11de07980ff0565)))))) (q (q (q (q (q (w 0xb5416b82c109d1 0x124c1ca816e8583 0xadc169439581a2 0x124e1ad84fc856f) (w 0x43a206c0df0819 0x324247c07f091e 0x38607084c0893f 0xada15fc2bf0565)) (q (w 0x37415f44a9853a 0xcdc09684a889a7 0xcfc19884ae8953 0x13a61a28468895f) (w 0x8ec027805107f5 0xfee0058470809f 0x1a2063c0c70125 0x1482238c00d0016))) (q (q (w 0x12bc073452b86e2 0x39e19f833102ea 0xcc404983fb055d 0x99c20d44af8676) (w 0x10c0e7824884cf 0x156034800500aa 0x9a40e7c4210a41 0xfec238817a8493)) (q (w 0x8220bdc33f0662 0x1a21afc0ad06be 0x5ea210c003000a 0x149416a417b8122) (w 0x131c0ad447183b6 0x14862a78466898f 0x145a1afc35f08f1 0xc7228bc33b0662)))) (q (q (q (w 0x2b4298452585f2 0xb4c08084168a63 0xabc07a802a8203 0xbb220bc33b0662) (w 0xcdc19882eb008a 0x154619b836e808b 0xc6a2a9c12f02b5 0x154c0ba455585f2)) (q (w 0x138e06884e28aa7 0x98a134c26909b1 0xfea030c06103d6 0x31606281eb81e6) (w 0x138a131c0ad0a39 0xf8420a835d86ba 0x53407344d98552 0x96428584f1013e))) (q (q (w 0x39e19b84ef0636 0x106a12cc33f0855 0x79415483e106ba 0x110409b80d104f6) (w 0x106a1aec45f086a 0xe9422f834704d2 0x102c14b829107aa 0x9ec1ae84c501ce)) (q (w 0x1204229847b015a 0x59c1a3843508f2 0x79426c42698826 0x116409b80d104f6) (w 0x16426782de86bb 0xa9413080c90652 0xcc40f2826b0552 0xf742648459067e))))) (q (q (q (q (w 0xa441ea83cf074a 0x13140738409052e 0x2b413d835d0876 0x10bc235846508de) (w 0x59c134844f08ce 0x39e21484430826 0xbb2134c52b0781 0xcdc198814b02a2)) (q (w 0x4b4095842704fe 0x59c19f84ed0352 0x106c124845e84d7 0x11ec13580810816) (w 0x110c1a3841308a6 0x124420d424981ce 0x9241b9426b8882 0xa24109839c8493))) (q (q (w 0x15220dec1bd0382 0x14e40d681630122 0xcfc19d83370662 0x14440de80908427) (w 0xcc4109812d0126 0x14620dec33b066e 0x1052109c33f030a 0x13b420942a580b6)) (q (w 0xa941ca42a9867e 0xfbc0d4840902fa 0x4b409581f302be 0x10ec19f82a90236) (w 0xd4c0f4801c854b 0x4d408e80ab005a 0x42c08780f102fe 0x12841ac816f02e2)))) (q (q (q (w 0x16c03e836906da 0x20420483f7082a 0x113c225841f08c2 0xa940fc401d81a2) (w 0x10a4221843b003a 0x76124842f08ce 0x6f40f9812d09d9 0x7e4109833f07d2)) (q (w 0x7412480e70886 0x1164134839e803b 0x204204841508de 0x9242278467003a) (w 0x344294401d8886 0x39e02d807c805b 0x3c60408409082a 0x4d61a3835f0869))) (q (q (w 0xfbc0bfc347084d 0x6f609680fb067e 0x83c2a8813507c5 0x54408d83470826) (w 0x3ec21481bd031e 0xcfc22181a9035a 0x1154086413582e6 0x12841ac816f02da)) (q (w 0x16c03e836906da 0x7cc20a83ef0812 0x107c225842f0876 0x10a4096813508c2) (w 0x46c0d480fb02fa 0x4d619f8443035a 0x4d609a81f906e6 0xcc415e84710985)))))))) (q (q (q (q (q (q (q (w 0x15441f141738676 0x5cc0c781510a76 0x25a0b9c33f034e 0x2e40e9801b028a) (w 0x43421380ef0022 0x4ac01a80370216 0xd640b9811b025a 0x1f425c836d06c2)) (q (w 0x83c205841b00b6 0x1094239845307f2 0x15c1a384130882 0x10a409a8081003a) (w 0xa52008c3730886 0xf340458465039a 0x43408e835306aa 0x33c065813108aa))) (q (q (w 0x6040b7816d09a2 0x107c23082a308de 0x102421d842f0896 0xf441ac844f07ee) (w 0xda41b5836d0942 0x102420a80f100b6 0x4d404080110876 0x462218429003a)) (q (w 0xa8200dc28b0055 0x59c2094037857a 0x6aa008c4430022 0x25e19f81890102) (w 0x5ec209833b0951 0xcfc27b81a7030a 0x2e604b833b0a72 0xcec29c803702f5)))) (q (q (q (w 0x2e40b3816302be 0x1540bb4037812e 0x6140a680270536 0x5ec2a8849d04ae) (w 0x96419f833104ea 0x4b4095833708fa 0x14cc0bd4027806e 0x156049833b0662)) (q (w 0x7400880270825 0x14cc1fd40278886 0x24c19d83310a2e 0x15419f80e3012f) (w 0x4ac013815f033e 0x110c00e8037025a 0x1072008c2c50022 0x116c006800b000e))) (q (q (w 0x3619184ea800f 0x117a00ec26b08bd 0x9ba013c44100c6 0x34423d403783fa) (w 0x125c08540558882 0x32e0c6846c8173 0x13d2067c193024d 0xc0c24e40e3864a)) (q (w 0x3c619384d281df 0xb02044c08906a5 0x14e415b411d8142 0x38e18080e2824f) (w 0x12a2098c5390509 0x6ec10b409d813a 0x51607c83fa826b 0x69a0afc05f0815))))) (q (q (q (q (w 0x8ac29e41638246 0x5ce0ea82250376 0x106020804305e5 0x6e14380a10035) (w 0xbca021c04900ed 0xa2c168417b8442 0xe5c26841818512 0x6f613d828e833f)) (q (w 0xbc209fc04f027d 0x5020e9c22d0472 0x117a0a0c32d0602 0x75623d845304c2) (w 0x97a0afc15f08bd 0x7e61d181e980c6 0x4d401b42138912 0x153c2828414806f))) (q (q (w 0x4d621784670802 0xb9413781b50639 0xcc418281d7045a 0xc8c197818109b6) (w 0x60601b84430826 0x9140078251000d 0x104a003c12d0236 0x1c0c581a902c2)) (q (w 0xb5409484290196 0x60422180cb0586 0xcbc01b82710666 0x62c22b40078646) (w 0xde1a3844e801f 0x105403183c307ed 0x11a422c84670a9e 0xde1918037068e)))) (q (q (q (w 0xdc0c0c37308dd 0xd1c21d4007800e 0xc9400380378882 0x18c21883c0800f) (w 0x119c2a7841509ca 0xc8c0dac26508b2 0x7210bc35103af 0xec41c2835b068e)) (q (w 0x4c408d81290852 0x7f41928323065e 0x1c11981d704de 0x1e0eb8373042e) (w 0x1e0038325006d 0x75e16481930681 0x6ee0dc81bb04dd 0x81a10bc12d08fd))) (q (q (w 0x8962298221841e 0x91603e83a304c1 0x119a052c1fd0149 0x18c132844f048a) (w 0x8640fc84908493 0x92420a41f9802e 0xcfc0fc4249868e 0x694292809283f3)) (q (w 0x294156812d0256 0x141a0d2c2c70402 0xc74177815d025e 0x8640d2826f0472) (w 0x1341dd821303c2 0x9c413280810802 0x3c0f94213885e 0x7e4007c2170196)))))) (q (q (q (q (q (w 0x6ec13882650426 0xd0c20a8305000e 0x7e62218249068e 0x7e4109c34708b1) (w 0xef41d5822083f3 0x99423d81d503ca 0x88622f845308de 0x25401a810703a1)) (q (w 0x3b40c1803101aa 0xe4045817102da 0xdd41bb836507b6 0x12b40db800106c6) (w 0x79c0f18227074e 0xf1427281e904ee 0x12841fa83d106c2 0xda41b5836d06ce))) (q (q (w 0x12e403e81cd0392 0x1134212820f07f2 0x11e4031845308e6 0x104c18382210546) (w 0x106c0318443032e 0x1c40fc846f08be 0xb6413282cb04e2 0xc601e849a8003)) (q (w 0x114201ac31909a9 0xd1c2744039868a 0x40c08001007b 0x1c616381308003) (w 0x552045c3470369 0xacc08d84290192 0x11a4163807103ae 0x7dc22c8415068a)))) (q (q (q (w 0x7f4100808b060a 0x1c000823304de 0x105204ac3470886 0xd1c06ac4590922) (w 0x10a4085838506b6 0xf4038811b0252 0x22c15980c90886 0x9bc24283eb0402)) (q (w 0xcec12184bb0376 0x8cc0038305012a 0xea4112403d8002 0x11ec0f28265041e) (w 0x22e127845308be 0x12d406481550835 0xb1c03882b30236 0x11bc2428373069e))) (q (q (w 0x22c100847507d6 0x6ec237826f0886 0x4119803d08be 0xe0c03d4001800e) (w 0x4ec06b8090807b 0x22e206850080e3 0x6540bc807102ed 0x9bc13f827280e3)) (q (w 0xc1409482c9014a 0x127c2704091800e 0x105403980ad009a 0x3c232842f0802) (w 0x3e26281890322 0x79410384b70931 0x106c21a820f0806 0x7b4007834708f6))))) (q (q (q (q (w 0x24401b84c50852 0x9c420980070002 0x84c22f400f8886 0x5d2007c00f0123) (w 0x19624a8065011e 0x22e0ca840d0116 0x11a40f282110451 0x19c032408f88ce)) (q (w 0xe601c845280cb 0x19e234811f011d 0x1384064803906e6 0x10a40c4819100ca) (w 0x1384064806680cb 0x912033c18900e6 0x10cc07984e100b2 0x105403381ab0352))) (q (q (w 0x644132846308ce 0x19401c83730312 0x3c1a540398852 0x11041a2843e80cb) (w 0x23e007829e80cf 0x88c03880730355 0x6240c8808b019e 0x9bc0e0808f0072)) (q (w 0x9c4000806709f2 0xc1413f8273001e 0x117a01cc065000e 0xe4007845d068a) (w 0x10d41a3842e801f 0x7040e1826e8073 0x6000803680cb 0x40c884eb0589)))) (q (q (q (w 0xc14003800f0886 0x4b422b809280cf 0x29426b80f1034a 0x32a038c20103ee) (w 0x31a039c42300e6 0x8b411c827301c6 0x12ba038c07104de 0x4c410080e3025a)) (q (w 0x1c412a84850486 0xcec032830500e6 0x41628189067e 0x104c13880670886) (w 0x1202000c007001e 0xa742844007868e 0x1960b082fa801f 0xa740b2850d001d))) (q (q (w 0x2b426340678136 0x2b4255824080e3 0x4ac08e407380a2 0x23e18083fc8117) (w 0x10dc21e81cf0809 0x72c03940958872 0x8c019811680e7 0x58404640338166)) (q (w 0x10b408a408d82ca 0xa6c27d40a587e2 0x144a063c31f063a 0x104403f40cb8592) (w 0x3b60ff82b4819f 0x32a078c19f0715 0xdfa065c125049a 0x3c2079c0ad026e))))))) (q (q (q (q (q (q (w 0x9ec079410780be 0x42e251816e81e7 0x45e15681f5077d 0x47616481250a89) (w 0xcc40a8814b05dd 0x174279411f866e 0x61c09183ca80bb 0x5842aa412581ae)) (q (w 0x52e008825c8263 0x7aa0aac191034d 0x30e0d581a90186 0x1720b6c1230885) (w 0xa04157405d85c6 0xb1c16a416f866a 0x606243846482ef 0x442076c1f501d9))) (q (q (w 0x99c20a4183864e 0x2e602d80b8832b 0xdba0cfc2190479 0x72c0cf41a58606) (w 0x5161458144833f 0x2720c1c0dd0305 0xb24052409d82ca 0x2360c9808c814b)) (q (w 0x4c209ac13508b1 0xce40a041318602 0x27604c809c8283 0xcec04b85370015) (w 0x18c1be400b8662 0xbba04bc4590a9e 0x25420740318062 0xfd41a381d4812b)))) (q (q (q (w 0x9b42a58369026a 0xb4204ac095080e 0xaec08b82d5018a 0x137420940c583ba) (w 0x2fc1e541358662 0x37c19d833106f6 0x1ac00f8078817f 0x254222406b80de)) (q (w 0x2c06d8378812b 0x110a06fc33f0676 0xefc15e800b013a 0xcec1988537018a) (w 0x134247400b858a 0x2e0058412818b 0x1ba0d4c1df0405 0x36408c40218042))) (q (q (w 0x494221406f899a 0x6a206cc33b0662 0x3f407f8119842a 0xcec06540ff8142) (w 0x3dc08c40cb867e 0x32c07f837901f2 0x264000833f0676 0xcfc0b140cb8142)) (q (w 0x119c04b843a81ff 0x110a04bc415089e 0x90c065831301fe 0x364022852705fe) (w 0x5400c81f107ca 0x2cc00180050026 0xcec19883050162 0x2640058135067e))))) (q (q (q (q (w 0xcfc19d806e8027 0x8602080208033 0x48c08980f5034d 0xcfc19d801102ce) (w 0x9b422180950083 0x11417f80130016 0x9c122406f826a 0x7b420d845f08f6)) (q (w 0x22c1068097068e 0xbfc005833b058a 0xf204ac135008a 0x100c01380ad009a) (w 0x5741a38479086a 0x4ac10681a7012e 0x2540ca82c50116 0xcfc005818d0676))) (q (q (w 0x11417f804100de 0x10a013c013026a 0xcc01080f7000a 0x10a400c81230226) (w 0xc14020818d004e 0x419f833b0662 0xbfc00980990016 0x110c0378135008a)) (q (w 0x12401d817a800b 0x1dc0414013860a 0x214252818701ee 0x4d400980050002) (w 0x61c06140138662 0x28419f8331094a 0x4e00280130886 0x148200cc2e908bd)))) (q (q (q (w 0x660f68019068e 0x11141be820d0115 0xb140f684130032 0x4c02c833b0886) (w 0xde2005c00b026a 0x2c00880d702da 0xcfc19d8099000a 0x2e1a3847a800b)) (q (w 0x110c162809d0825 0x140bf80138676 0x8400981f28043 0x108405f4005800a) (w 0x21403c402180d2 0xd412b80278092 0xa40f781b9037e 0x3f413f84770042))) (q (q (w 0xc142a28125023a 0xb9c09e80930676 0xcc40bc8001000a 0x147a010c413067e) (w 0x94c15f81fb004e 0xcc40b4831d04aa 0x139a013c33f0676 0x40c16a82b1003e)) (q (w 0x9c162812b057a 0x24c143833b060a 0xcfc1988179027a 0xb9c01080110826) (w 0x1413f8001000a 0x406e827e8003 0x110a000c0050126 0x24c000801f830e)))))) (q (q (q (q (q (w 0x7c0ba4001800a 0x419f833101ba 0x1413f80050126 0x48c06f827e8003) (w 0xdaa00fc0050126 0x7405680218a46 0x35200ec479086a 0x119421d83490042)) (q (w 0xb4c14b801d068e 0xcec16282bd0256 0x9e400f842904fe 0x110c00080050126) (w 0x23c22140018026 0xcc418282ef0486 0x16209800105f2 0x56c1ff83490851))) (q (q (w 0x12241b58357058a 0x1544200804d0886 0x4ec0a4843b085e 0x104c17c8005025e) (w 0x16000841508b2 0x69c13c83df0969 0xa5c23c811f05d6 0x23c09884350486)) (q (w 0x419f8331060a 0xf5c002834f068e 0x134244837102c2 0x120c21a84030882) (w 0x141a683470002 0x7617c84828027 0x38c222801308bd 0x120c047824304ae)))) (q (q (q (w 0x41a3834d003a 0x1d2000c443000a 0x72c11e400580d6 0x7617b81c48027) (w 0x12842a383c909a1 0x7e1b5835706d2 0xa42010c1610831 0x1452013c0bd016e)) (q (w 0x8a014c191030a 0x3a409380030182 0x4a4260837901ea 0xc72011c2c90962) (w 0x87417b82470062 0x13424440318002 0xd619384ea8067 0x33a01dc04d019d))) (q (q (w 0x1c23540418192 0x10e1c3810e800f 0x8e4116853f03a5 0xd60c88034808b) (w 0xc612a80310389 0x1004024c3470805 0x1a60b0815280b3 0xdac06483570aa5)) (q (w 0x1ae056807f091e 0x152005c00b08cd 0x2c068843b068e 0x1be221819100ab) (w 0x2ac09c813301a5 0x1d60ac8157014e 0x8403bc17f03e5 0x8622183e9042e))))) (q (q (q (q (w 0x1bc02a82c50826 0x4bc2a1800680df 0x15040ba407980ea 0x1d40978007064a) (w 0x64400580c90a0e 0xdac1ab844300aa 0x21602b806f00fe 0x24e232834708f1)) (q (w 0x46c25e8095815a 0x20c0c48155012f 0x154037808502ba 0x112a041c0570886) (w 0x1122042c44d068e 0xeac0d881b30416 0xd1c230409d86da 0x27404180a788e6))) (q (q (w 0xd240ac408380fe 0xbcc0cf83e28157 0x3c09780ef049e 0x1dc0f6815b053a) (w 0xa413f84650692 0xd5c06483250602 0xb140b3852f0766 0x51c13e40b18886)) (q (w 0x7440ad80b387b2 0x11940c08349004e 0x100405580b1000e 0xb2c00580cd010e) (w 0x29c18383d106ae 0x2cc0e84027858a 0x98c13d815b017a 0x1c03a8479015a)))) (q (q (q (w 0xb2c00580cd010e 0x1d616280a7060e 0xa7427f80ef07c5 0xa423c807703da) (w 0x59c2978075064a 0x32401383470092 0xf441ab8443058a 0xeac04e80830826)) (q (w 0x15403f836b06da 0x1d41a383f6804f 0xf441ab808509f2 0xe2409084bc8053) (w 0xa403b80b50532 0x5640ad814704fe 0x110c0cb852f012a 0xb2c00580cd010e))) (q (q (w 0x15401380a70826 0x55a013c357058a 0x9c0ae81a100f2 0x110c0c8800b06ae) (w 0x32402a8085014e 0x61403b402780de 0x9c1b5807e8053 0x13e40de8006804f)) (q (w 0x12603b8219038e 0x91c12582f504fe 0x14bc14b829d08f2 0x440778257034a) (w 0xc0c221840302ce 0x124049406f8826 0x91c12582f504fe 0x6942978297053a))))))))) (q (q (q (q (q (q (q (w 0x59c00880ef04ae 0xc0c03783470802 0x12c024c4430826 0x14c037c3e3009a) (w 0xb1401c802700eb 0x111402a81050016 0x110c0c38028804f 0xe402984448053)) (q (w 0x164026844480ab 0x1541f18079834a 0x2b41c0835702b6 0x5340498039091a) (w 0x4bc209807702c2 0x110c095812d0236 0xe2041c2c5004e 0x16422280878a0e))) (q (q (w 0x69c0ae841302ce 0x20e041812f0886 0x5740b3808700b1 0x110c2228413025e) (w 0x6940a18246810f 0x14c02c83e304ae 0x24c038804b009a 0xcfc0978027010e)) (q (w 0xe420981910672 0x20e2218083088a 0xe40be80950059 0x24c03a8070805b) (w 0x2c0978027020a 0xb401b40758072 0x20c097844500ea 0x502016c2c50016)))) (q (q (q (w 0x2ec1698037028a 0x2140ae8161061e 0xc0426081a7000e 0xb2c22183350672) (w 0xc1c01c80a70016 0x31402c40758826 0x9c041c1a702ce 0x104c01c80ad088a)) (q (w 0xf9c15340878886 0x10c1eb83e10a3a 0x1c13d8087067a 0xe4056800b004e) (w 0x7b400c8206810f 0xbe403b808b041a 0xcf417682830982 0x104c01684430666))) (q (q (w 0x20c221401984fe 0xeba041c0390826 0x9c04180190086 0x1d401c80ad088a) (w 0x13f40374043810e 0xe40058105097a 0xd1c204406f888a 0x13425e40758816)) (q (w 0x3cc003408380b2 0x11c03482f505f2 0xdc05c80750106 0x1dc1c2835b00de) (w 0x46c096812b091a 0x9c22180ad0086 0xe4209800b005a 0x2b4247402d888a))))) (q (q (q (q (w 0x16402680270126 0xb72021c4450072 0xdc03a805b0216 0xe422181850316) (w 0x2e403a404782fa 0x8403b80370316 0x6640d180fb025a 0x8620984430236)) (q (w 0x40400382970a39 0x8419c833d0032 0xe141d6838107a2 0x24c056802d021e) (w 0x9c01c800b088a 0x16c02480368033 0x1f403a804b07c6 0x6b4040848f09fa))) (q (q (w 0x43c1c2835b0032 0x10c02b81670042 0x111404980ad005a 0x110c00584130072) (w 0x1a00cc027020a 0x7c019402185e6 0x9e221804d00c6 0x14d200cc0190589)) (q (w 0x43410485310236 0xed41c383ab07a6 0x552016c0ad0772 0xaa019c443030a) (w 0xe6c021c3330322 0x12619e809f011e 0x4440fa801d0735 0x5dc0d780f50986)))) (q (q (q (w 0x6c02480770256 0x41400c831d067a 0xce400783330322 0x1940e2401d8886) (w 0xaf415d805780ee 0xce4007829b003a 0x41422181910036 0xb14199833d0032)) (q (w 0x110c0b3833909de 0x72c0168240803b 0x14c037c1ed0126 0xf8c16284450072) (w 0xcf400e824f04ae 0x7b40e58092803b 0x1d402a805b094e 0x2040c88445006e))) (q (q (w 0x95c1f1824f003a 0x44402b407d8886 0x43c13c80c903ba 0xdb41e883590522) (w 0x24c07380ad06d6 0x111401c803700ea 0xa5c162800f0536 0x74040807d09de)) (q (w 0x110c0c8801b0672 0xccc19e8019020a 0x9e40638020803b 0xa440ae812f026e) (w 0xa5c056803d02b6 0x4ac15e82d30126 0x64082801b0672 0xd5c02d8333067a)))))) (q (q (q (q (q (w 0x1d426f836b07a2 0x11140268191006e 0x7402c84430072 0x1940a781c48043) (w 0x143c0884057811e 0x1c41c780c907a6 0x196056801902b6 0x87c118819d0009)) (q (w 0x11417b82ef063a 0x1940978137000e 0x6340e28093052e 0xaf401081db05a6) (w 0x6c02b80770256 0xccc0828019067a 0x64401b8339001e 0x110c01c8445009a))) (q (q (w 0xaca002c01d00b2 0x1dc04581f5093e 0x41419e80ad0092 0x13419c800f0666) (w 0x1642218039088a 0x1415d81bf003a 0x1616280930032 0xe3c1e9853103d9)) (q (w 0x95403783e28043 0x93c19e801b0576 0x6440828019000a 0xe4222804d0666) (w 0x7402c8443058a 0xf5c1b8807e808b 0x111402682970522 0x2b413c801d00b2)))) (q (q (q (w 0xe400c802f0126 0xc6c0cd82d28093 0x1be19e83390886 0x1c021813700c9) (w 0xa5c02480930736 0x64082804500de 0x64401b833d0666 0xb1401c8445009a)) (q (w 0x10e00e80590886 0x46c24580410565 0x64400d82d305a2 0xccc19e8019020a) (w 0xe42218445009a 0x25c093401b80b2 0x8d4188801b057a 0xe40268043062a))) (q (q (w 0x16400282c5088a 0x6419c833d003a 0x6e04a8038800b 0x5a00ec4bd0889) (w 0x69c297839b082e 0x71418982f7045e 0x4ac15e81db05a6 0x954007805700ee)) (q (w 0xb1c00281050606 0x5e14684430032 0x10622f815f01e1 0x1041a3810708b1) (w 0xdc0be818d00ea 0x4ac2978007034e 0x15c0e2807705ee 0xc2414d8313053a))))) (q (q (q (q (w 0xa3417a8039000a 0x106221801707c6 0xb1c221812b07d9 0x13c03684fc8087) (w 0x63c09b8081088a 0x11601c8443006e 0xdb41d5820903d9 0x12601c820d09fa)) (q (w 0x13e237810908bd 0x24c1f180490889 0x5940b080768093 0x46c00e40578886) (w 0xf8c00281a700aa 0x15c04980ad002e 0xe400c80410086 0x12416b40658886))) (q (q (w 0x1940a88077025a 0x6416380410086 0x72020c0170886 0x46c028801b8036) (w 0x96c021812700b2 0x10418a83110616 0x64163801707c6 0x6a00bc28d0072)) (q (w 0x1400dc1a70236 0x110c02b83e300aa 0x10608b82d0803b 0x111200ec1510039) (w 0x6407680c90076 0xac400c403b8072 0x54400d40498916 0x110c03b8057000a)))) (q (q (q (w 0xa4c26582e08037 0xfc12381c70432 0x20c222403f800e 0x4601c81050022) (w 0xd401f8137006d 0xc4404980ad0022 0x110c01c8019052e 0x1c00b81bf05ea)) (q (w 0x240b940118606 0xc9c02480e50006 0x3bc02c803b0662 0x12c00882d1063e) (w 0x46c00e83030036 0x1dc17c8151034e 0xb1c002810500ae 0xaec0df828d0886))) (q (q (w 0x69a001c019002e 0xc4c0fa83230986 0x4ac021808b05fa 0x6fc22182c7013e) (w 0xc14e84468013 0x1400b82bb0012 0xe2218019058e 0xcb416382bb0081)) (q (w 0xe3409780688013 0x28c0e28055046e 0x46c0ec80c90052 0xb440b7802b00ee) (w 0xb1c082844705a6 0xc8401c8093015a 0xa0400483e3065a 0xc02b831b0606))))))) (q (q (q (q (q (q (w 0x1162008c0190886 0x17c1e3826d04ee 0x4dc0ad84b30722 0xa40c5803700ea) (w 0x93c01c844300ee 0x72c0f6401782fa 0x14412783b70482 0x6e01c83e300b2)) (q (w 0x116416d805d0889 0x9b402783470656 0x1c01c807507c6 0x6c1c883f302b6) (w 0x5c04d80450312 0xb3c0d381ad02fa 0x24c0568005041a 0x16402882b9000e))) (q (q (w 0x24008828b04b6 0xc8400c83010502 0x15c18d830307c6 0x5e22180390006) (w 0xb5c08d807303d9 0xa2c12d8059002e 0xa041f180090022 0xc8418d824f0606)) (q (w 0x15c0498019058e 0x52a004c0390006 0xa401a8069046e 0x56c0978137006e) (w 0x41411f83b90726 0xc04980ad0032 0xa7403b829b0072 0x24186824f0886)))) (q (q (q (w 0x4bc1d040118476 0x8ac14882ef07ae 0x34017814b04f2 0x1400c81050646) (w 0xe40018093015a 0x24186829b052e 0x1c0088090802f 0x1aa008c23b002e)) (q (w 0xac22280178052 0x6416381050662 0x1224222401b8072 0xe441ad8091003b) (w 0xe4056813702b6 0xe6c00d8035006e 0xa74049800505b2 0x6415d84430012))) (q (q (w 0x1c000800c8037 0x441f182550036 0xc3414480050032 0x40a540118012) (w 0xb4009401b801a 0xb1c1f1821b03da 0x1c12780930072 0xc340df801b0122)) (q (w 0x41400280090536 0x15c01c80790032 0x4fa009c0110006 0x44009825504b6) (w 0x4600482890072 0xcc01b805b003d 0x111425e811b00fe 0x2b400283ef00ea))))) (q (q (q (q (w 0x23c00380390126 0xc7418183e300aa 0xa7403b80110006 0x4e22180570012) (w 0xac16680270121 0x641638105006e 0x24c01c80170072 0x4c02c832d088a)) (q (w 0xa0400383e300aa 0x4418e808f0606 0x15c004829d00ee 0x260018443000a) (w 0x17c1f1854d00b1 0xc74048825504b6 0x444003832d026e 0x2b40508003005e))) (q (q (w 0x14bc01b80390126 0x7d40c6807502fa 0x140d380f50562 0x6415e8177058e) (w 0x4622180090256 0xeb40f681cb0409 0xa4401883d507c6 0x9e4140839b0556)) (q (w 0xac40f081f50022 0x1429781a701ea 0xa5c16381db0142 0x2b40bb820d0086) (w 0x2415e812b0126 0x4622180390032 0x41c9850307c5 0xe6c148800d07ae)))) (q (q (q (w 0x84296401384f2 0xdc001802f000e 0x59c02c80130306 0xa5c04980ad061e) (w 0x6400280390086 0x440ae84430012 0x6e1988116802f 0x6c125804b0039)) (q (w 0x71c00b83e30122 0xe441e9835b0526 0xdc003852d071e 0x1640098183005e) (w 0x5740b38317061e 0xa5c04980ad0022 0x4ac15e804302ee 0xb1c01c80030012))) (q (q (w 0xb1400280190886 0x4a416240038826 0x110c0018429000b 0xcb414080248013) (w 0x2642608165024e 0x5420980a506f2 0x64c164811507e2 0x110c00184290252)) (q (w 0x2bc0444011858a 0x3d404640138152 0x104c0c981ad0356 0x110c09485390022) (w 0x5600184290592 0xbc4048821900c1 0x1c0b8812f0026 0xda400f84a107ea)))))) (q (q (q (q (w 0x3240c9807b007a 0xdc07580a7010a 0xc4c0ae800b01ae 0x24c16482d3061e) (w 0x36c09480f904fe 0x12c40b38059009a 0xc214801101ea 0x104c16280390886)) (q (w 0x2c03180908017 0xc21480d7006e 0x3c03b400b8022 0xb142218301011e) (w 0x54403b40138826 0x15c0d3831d001e 0xb1409481930826 0x3e22180030852))) (q (q (w 0x4dc0b584930731 0x5e01c80110192 0xdc00cc0e10051 0x3c18183e3002e) (w 0x69c0be8013000e 0x440c9800b00ae 0x10a416484430252 0x2e20982c50006)) (q (w 0x110c09480190021 0x104c00184290592 0x2e0058444801f 0x3d407c851b0961) (w 0x104c00184290886 0x32009c00b0022 0x3c03b8023023e 0x15c09381a7053a)))) (q (q (q (w 0x12fc12e822b0026 0x110c00184290326 0x6620983010016 0xdc02d810b09bd) (w 0x69c03a817d001e 0x111402b808100a6 0x5400980190072 0xc2148193058a)) (q (w 0xf8c00880c90826 0xb2416240158886 0xc2148009002a 0xc9402b80228013) (w 0x3409482c90026 0x2400082c503ae 0xc21481930602 0x1112000c4130886))) (q (q (w 0x19c02c8077008e 0x4005830304ae 0x15c0d380110192 0x10a40c982c90026) (w 0x2620984430006 0x241f180170889 0x69c0be800f006e 0x64c164801300ae)) (w 0x104c22180030852 0x141628001000e 0x22180030852 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640691 : (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) p1640691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h31 h55 h59 h61 h64 h72 h79 h91 h97 h103 h109 h112 h115 h126
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u128 := (R u64 Z3264 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1948 98),(R Z3931 u112 112),(R (R u1 Z18 1) u2 2)⟩,⟨Z815,(R (R Z2538 u97 97) u115 115),(R Z4166 u126 126),Z815⟩,⟨(R u82 Z1120 82),(R u127 Z3045 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1510,Z3539,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z231 65),Z2106,(R Z4000 u112 112),(R u65 Z231 65)⟩,⟨(R u82 Z912 82),(R Z2697 u115 115),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1208,(R Z3123 u128 128),Z1208,Z1208⟩,⟨Z1644,Z3620,Z1644,Z1644⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),(R Z4064 u126 126),(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),Z2795,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1285 u91 91),(R (R u127 Z3263 127) u128 128),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R u98 Z1740 98),Z3741,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z633,(R (R Z2300 u47 47) u61 61),(R Z4133 u112 112),Z633⟩,⟨Z1064,(R (R Z2935 u59 59) u61 61),Z1064,Z1064⟩,⟨Z1433,Z3366,Z1433,Z1433⟩,⟨Z1852,Z3809,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1983 u7 7) u47 47) u55 55),(R Z3952 u112 112),(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u82 Z2583 82) 98),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3099,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1529,Z3547,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z2125 34),(R Z4025 u112 112),(R u65 Z238 65)⟩,⟨Z926,(R (R Z2726 u55 55) u61 61),Z926,Z926⟩,⟨Z1217,(R u64 Z3188 64),Z1217,Z1217⟩,⟨(R Z1655 u128 128),Z3680,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨(R Z509 u66 66),Z2220,(R Z4079 u103 103),(R Z509 u66 66)⟩,⟨Z1023,(R u127 Z2841 127),Z1023,Z1023⟩,⟨(R u82 Z1316 82),(R u64 (R u63 Z3268 63) 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1752,Z3763,Z1752,Z1752⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z2333,(R Z4137 u112 112),(R (R Z666 u79 79) u109 109)⟩,⟨Z1074,Z2948,Z1074,Z1074⟩,⟨(R Z1441 u91 91),Z3462,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z1868,Z3854,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2021,(R Z3970 u79 79),(R u1 Z91 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2616 u55 55) u59 59),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1157,Z3111,Z1157,Z1157⟩,⟨(R u127 Z1583 127),Z3578,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z2152 98),(R Z4045 u91 91),(R Z272 u2 2)⟩,⟨(R (R Z965 u91 91) u115 115),Z2749,(R (R Z965 u91 91) u115 115),(R (R Z965 u91 91) u115 115)⟩,⟨Z1236,(R u127 Z3255 127),Z1236,Z1236⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3716,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z522,Z2230,(R Z4110 u103 103),Z522⟩,⟨Z1038,(R Z2906 u128 128),Z1038,Z1038⟩,⟨(R u82 Z1332 82),(R u64 (R u63 Z3274 63) 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1802 34),Z3787,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z671,(R (R (R Z2378 u109 109) u112 112) u126 126),Z4144,Z671⟩,⟨(R u18 Z1087 18),Z2962,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3467,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R (R Z1904 u97 97) u103 103) u109 109),Z3875,(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R (R Z1904 u97 97) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2064,(R Z3977 u79 79),(R u65 Z130 65)⟩,⟨(R u82 Z906 82),Z2673,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1181,(R Z3118 u128 128),Z1181,Z1181⟩,⟨Z1634,Z3595,Z1634,Z1634⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2160 98),(R Z4055 u109 109),(R u1 Z426 1)⟩,⟨(R u18 Z973 18),Z2753,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1251,(R u127 Z3259 127),Z1251,Z1251⟩,⟨(R u98 Z1735 98),Z3724,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z618,Z2265,(R (R Z4124 u109 109) u112 112),Z618⟩,⟨Z1052,Z2912,Z1052,Z1052⟩,⟨(R (R Z1366 u31 31) u59 59),Z3335,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3794,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z723,Z2488,(R (R Z4157 u115 115) u126 126),Z723⟩,⟨(R u82 Z1109 82),Z2995,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1497,Z3495,Z1497,Z1497⟩,⟨(R u98 Z1937 98),(R (R Z3917 u72 72) u126 126),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1955,(R Z3939 u126 126),(R u65 Z24 65)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u34 (R u18 Z2551 18) 34),(R Z4167 u126 126),(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1126,(R u127 Z3050 127),Z1126,Z1126⟩,⟨Z1526,Z3540,Z1526,Z1526⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2112 u97 97) u109 109),Z4008,(R u65 Z232 65)⟩,⟨(R u82 Z914 82),Z2700,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1210,(R u127 Z3161 127),Z1210,Z1210⟩,⟨Z1646,Z3632,Z1646,Z1646⟩⟩,⟨⟨(R u65 Z450 65),Z2197,(R Z4070 u112 112),(R u65 Z450 65)⟩,⟨(R u82 Z1007 82),(R Z2804 u126 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1286,(R u64 (R u63 Z3265 63) 64),Z1286,Z1286⟩,⟨(R u98 Z1742 98),Z3756,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z634,(R (R Z2302 u47 47) u61 61),(R Z4134 u112 112),Z634⟩,⟨Z1069,(R (R Z2938 u59 59) u61 61),Z1069,Z1069⟩,⟨Z1437,Z3380,Z1437,Z1437⟩,⟨Z1854,Z3830,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1984 u7 7) u47 47) u55 55),(R Z3960 u126 126),(R u65 Z29 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2586 82) 98),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z3100,(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1538,Z3574,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2145 98),(R Z4033 u126 126),(R u65 Z239 65)⟩,⟨Z934,Z2743,Z934,Z934⟩,⟨Z1223,(R Z3202 u61 61),Z1223,Z1223⟩,⟨(R Z1656 u128 128),Z3684,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨Z512,Z2221,(R Z4085 u112 112),Z512⟩,⟨Z1025,Z2859,Z1025,Z1025⟩,⟨(R u82 Z1319 82),(R u64 (R u63 Z3269 63) 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1763,Z3765,Z1763,Z1763⟩⟩,⟨⟨(R (R Z667 u79 79) u109 109),Z2339,(R Z4138 u112 112),(R (R Z667 u79 79) u109 109)⟩,⟨Z1076,Z2959,Z1076,Z1076⟩,⟨(R (R Z1469 u31 31) u61 61),Z3463,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1872,Z3861,Z1872,Z1872⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z3971 u79 79) u109 109),(R u65 Z117 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2619 u55 55) u59 59),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1177,Z3112,Z1177,Z1177⟩,⟨(R u127 Z1588 127),Z3579,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R u98 Z2154 98),(R Z4046 u91 91),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z967 u91 91) u115 115),Z2750,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1239,(R u127 Z3256 127),Z1239,Z1239⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3719,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z531,Z2252,(R (R Z4113 u103 103) u126 126),Z531⟩,⟨Z1039,(R Z2907 u128 128),Z1039,Z1039⟩,⟨Z1337,Z3317,Z1337,Z1337⟩,⟨(R u34 Z1803 34),Z3789,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z701,(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z4151 u126 126),Z701⟩,⟨(R u82 Z1103 82),Z2964,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1484,Z3488,Z1484,Z1484⟩,⟨(R u34 Z1911 34),Z3878,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z2076,(R (R Z3980 u79 79) u126 126),(R Z165 u2 2)⟩,⟨(R u82 Z907 82),Z2690,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1182,(R Z3119 u128 128),Z1182,Z1182⟩,⟨Z1637,Z3596,Z1637,Z1637⟩⟩,⟨⟨(R u65 Z440 65),Z2170,(R Z4056 u112 112),(R u65 Z440 65)⟩,⟨(R u18 Z983 18),Z2782,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1268,(R u127 Z3260 127),Z1268,Z1268⟩,⟨(R u98 Z1736 98),Z3735,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z621,Z2269,(R Z4126 u109 109),Z621⟩,⟨Z1053,Z2922,Z1053,Z1053⟩,⟨(R (R Z1367 u31 31) u59 59),Z3337,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3799,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2499,(R Z4161 u126 126),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z3007,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1499,Z3496,Z1499,Z1499⟩,⟨(R u98 Z1938 98),(R Z3919 u79 79),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1979 u47 47) u55 55),Z3945,(R u65 Z25 65)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R u34 (R u18 Z2557 18) 34),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1129,(R u127 Z3056 127),Z1129,Z1129⟩,⟨Z1527,Z3542,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2115 u97 97) u109 109),(R Z4015 u126 126),(R u65 Z233 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2721 u55 55) u61 61),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1212,(R u127 Z3163 127),Z1212,Z1212⟩,⟨Z1649,Z3639,Z1649,Z1649⟩⟩,⟨⟨(R u65 Z452 65),Z2217,Z4075,(R u65 Z452 65)⟩,⟨(R u82 Z1009 82),(R Z2805 u126 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1288,(R u64 (R u63 Z3266 63) 64),Z1288,Z1288⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3758,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z650,Z2329,(R (R Z4135 u112 112) u115 115),Z650⟩,⟨Z1070,Z2944,Z1070,Z1070⟩,⟨Z1438,Z3395,Z1438,Z1438⟩,⟨Z1866,Z3835,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2011,(R Z3962 u79 79),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2587 82) 98),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z3105,(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1540,Z3575,Z1540,Z1540⟩⟩,⟨⟨Z249,(R u98 Z2148 98),(R Z4039 u91 91),Z249⟩,⟨Z935,Z2747,Z935,Z935⟩,⟨Z1226,(R u127 Z3253 127),Z1226,Z1226⟩,⟨(R Z1657 u128 128),Z3686,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨Z518,Z2222,(R Z4101 u126 126),Z518⟩,⟨Z1027,Z2898,Z1027,Z1027⟩,⟨(R u82 Z1323 82),(R u64 (R u63 Z3270 63) 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1765,Z3774,Z1765,Z1765⟩⟩,⟨⟨(R (R Z668 u79 79) u109 109),Z2345,(R Z4139 u112 112),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),Z2960,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3464,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z1888,Z3866,Z1888,Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R Z3972 u79 79) u112 112),(R u65 Z126 65)⟩,⟨(R u18 Z891 18),(R (R Z2620 u55 55) u59 59),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1179,Z3113,Z1179,Z1179⟩,⟨(R u127 Z1594 127),Z3591,(R u127 Z1594 127),(R u127 Z1594 127)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u98 Z2157 98),(R (R Z4049 u91 91) u126 126),(R (R Z377 u7 7) u16 16)⟩,⟨Z970,Z2751,Z970,Z970⟩,⟨Z1247,(R u127 Z3257 127),Z1247,Z1247⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3721,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z542,Z2257,(R Z4115 u112 112),Z542⟩,⟨Z1046,(R Z2909 u128 128),Z1046,Z1046⟩,⟨(R (R Z1363 u31 31) u59 59),Z3328,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3791,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z720,(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),(R Z4152 u126 126),Z720⟩,⟨(R u82 Z1107 82),Z2965,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1495,Z3489,Z1495,Z1495⟩,⟨(R u98 Z1932 98),Z3881,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R Z218 u7 7),Z2093,(R Z3998 u109 109),(R Z218 u7 7)⟩,⟨(R u82 Z909 82),Z2691,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1188,(R Z3120 u128 128),Z1188,Z1188⟩,⟨Z1638,Z3604,Z1638,Z1638⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2191 u47 47) u59 59),Z4060,(R u65 Z446 65)⟩,⟨(R u18 Z985 18),Z2783,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1280,(R u127 Z3261 127),Z1280,Z1280⟩,⟨(R u98 Z1737 98),Z3738,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z622,(R Z2271 u112 112),(R Z4129 u109 109),Z622⟩,⟨Z1058,(R (R Z2933 u59 59) u61 61),Z1058,Z1058⟩,⟨Z1394,Z3339,Z1394,Z1394⟩,⟨(R u98 Z1839 98),Z3803,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2513,Z4163,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R Z3016 u126 126),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1500,Z3525,Z1500,Z1500⟩,⟨(R u98 Z1942 98),(R Z3923 u91 91),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1982 u7 7) u47 47) u55 55),(R Z3951 u109 109),(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u82 Z2577 82) 98),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1130,Z3071,Z1130,Z1130⟩,⟨Z1528,Z3543,Z1528,Z1528⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z2119 34),(R Z4016 u126 126),(R u65 Z237 65)⟩,⟨Z922,(R (R Z2722 u55 55) u61 61),Z922,Z922⟩,⟨Z1213,(R u127 Z3165 127),Z1213,Z1213⟩,⟨(R Z1654 u128 128),Z3641,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩,⟨⟨Z497,Z2219,(R Z4078 u126 126),Z497⟩,⟨(R u82 Z1011 82),(R u127 Z2834 127),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1290 18),(R u64 (R u63 Z3267 63) 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1746,Z3762,Z1746,Z1746⟩⟩,⟨⟨Z652,Z2332,(R Z4136 u112 112),Z652⟩,⟨Z1072,Z2947,Z1072,Z1072⟩,⟨Z1439,Z3460,Z1439,Z1439⟩,⟨Z1867,Z3837,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2020,(R Z3965 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2615 u55 55) u59 59),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z3106,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R Z1551 u126 126),Z3577,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z261,(R u98 Z2151 98),(R (R Z4041 u91 91) u112 112),Z261⟩,⟨Z937,Z2748,Z937,Z937⟩,⟨Z1235,(R u127 Z3254 127),Z1235,Z1235⟩,⟨(R Z1658 u128 128),Z3688,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z519,Z2223,(R (R Z4105 u103 103) u112 112),Z519⟩,⟨Z1037,Z2901,Z1037,Z1037⟩,⟨(R u82 Z1329 82),(R u64 (R u63 Z3272 63) 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),Z3786,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R (R (R Z2376 u109 109) u112 112) u126 126),(R (R Z4140 u112 112) u126 126),(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z1082 18),Z2961,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3465,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3868,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z2062 u72 72) u103 103) u112 112),(R Z3974 u79 79),(R u65 Z129 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2647,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1180,Z3117,Z1180,Z1180⟩,⟨Z1606,Z3593,Z1606,Z1606⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u98 Z2158 98),(R Z4053 u103 103),(R (R Z378 u7 7) u16 16)⟩,⟨(R u18 Z972 18),Z2752,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1248,(R u127 Z3258 127),Z1248,Z1248⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3722,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z565,Z2259,(R Z4123 u126 126),Z565⟩,⟨Z1051,(R Z2910 u128 128),Z1051,Z1051⟩,⟨(R (R Z1364 u31 31) u59 59),Z3333,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3792,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z722,(R (R Z2457 u16 16) u47 47),(R Z4153 u115 115),Z722⟩,⟨(R u82 Z1108 82),Z2994,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1496,Z3491,Z1496,Z1496⟩,⟨(R u98 Z1936 98),(R (R Z3909 u72 72) u112 112),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z2100,(R Z3999 u112 112),(R u65 Z225 65)⟩,⟨(R u82 Z910 82),(R Z2696 u115 115),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1192,(R Z3122 u128 128),Z1192,Z1192⟩,⟨Z1643,Z3613,Z1643,Z1643⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),Z4061,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),Z2789,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1282 u91 91),(R u127 Z3262 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u98 Z1739 98),Z3739,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z628,(R (R Z2299 u47 47) u61 61),(R (R Z4132 u109 109) u126 126),Z628⟩,⟨Z1063,(R (R Z2934 u59 59) u61 61),Z1063,Z1063⟩,⟨Z1432,Z3357,Z1432,Z1432⟩,⟨Z1850,Z3806,Z1850,Z1850⟩⟩,⟨⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R Z2537 u97 97) u115 115),(R Z4164 u126 126),(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R Z3017 u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1506,Z3538,Z1506,Z1506⟩,⟨(R u98 Z1943 98),Z3929,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640691 ok1640691)
