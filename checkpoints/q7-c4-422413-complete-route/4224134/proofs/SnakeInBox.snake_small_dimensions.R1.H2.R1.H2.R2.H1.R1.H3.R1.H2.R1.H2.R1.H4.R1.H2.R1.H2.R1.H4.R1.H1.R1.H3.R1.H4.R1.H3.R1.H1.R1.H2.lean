import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s1951275 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68727060930667) (lf 141838208024582) (lf 141838208024582)) (node (lf 53330676293657) (lf 114852675792889672121417788) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 3391835) (lf 139100906021037) (lf 139100906021037)) (node (lf 67626072694859) (lf 102265185058846) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 1237015) (lf 111225898279995991998988336) (lf 1237015) (lf 1237015)) (node (lf 15772115119) (lf 8658067521) (lf 15772115119) (lf 15772115119)) (node (lf 56630151012359) (lf 3506539) (lf 56630151012359) (lf 56630151012359)) (node (lf 139103053766813) (lf 128655343566906) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 50029859676187) (lf 139104933028021) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849681) (lf 3473695) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412361) (lf 3441021) (lf 53331750412361) (lf 53331750412361)) (node (lf 106390194929471083827036192) (lf 128657222615126) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 10551960965571011592206) (lf 136905574121688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 3350935) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215052822) (lf 131951059927056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1892518))) (node (node (node (lf 43432789811215) (lf 7584211051) (lf 43432789811215) (lf 43432789811215)) (node (lf 123705863938201) (lf 139104060407996) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581231) (lf 3318163) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 123155906297886) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 30238650327059) (lf 1085497268139327664) (lf 30238650327059) (lf 30238650327059)) (node (lf 1450157) (lf 8657838145) (lf 1450157) (lf 1450157)) (node (lf 7315497035) (lf 3482023) (lf 7315497035) (lf 7315497035)) (node (lf 6510338135) (lf 128655746220096) (lf 6510338135) (lf 6510338135))) (node (node (lf 50031738740763) (lf 8121147447) (lf 50031738740763) (lf 50031738740763)) (node (lf 133603213631667) (lf 3440943) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595473) (lf 3473791) (lf 132505178595473) (lf 132505178595473)) (node (lf 123709890896033) (lf 128658296356966) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 18144022470681) (lf 8389615723) (lf 18144022470681) (lf 18144022470681)) (node (lf 136901614297257) (lf 3178821) (lf 136901614297257) (lf 136901614297257)) (node (lf 14497276054) (lf 105563317338136) (lf 14497276054) (lf 14497276054)) (lf 136905372803303))) (node (node (node (lf 43433863536647) (lf 7449960527) (lf 43433863536647) (lf 43433863536647)) (node (lf 56628540203047) (lf 1056863) (lf 56628540203047) (lf 56628540203047)) (node (lf 1532063) (lf 3309923) (lf 1532063) (lf 1532063)) (node (lf 14765744282) (lf 117659958689846) (lf 14765744282) (lf 14765744282))) (node (node (lf 118208171548823) (lf 111830139851395719213236274) (lf 118208171548823) (lf 118208171548823)) (node (lf 1360147563827028006) (lf 3293443) (lf 1360147563827028006) (lf 1360147563827028006)) (node (lf 100949364644900102929465358) (lf 3178869) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 6376087631) (lf 1835104) (lf 6376087631) (lf 6376087631))) (node (node (lf 102265185861787) (lf 7986798679) (lf 102265185861787) (lf 102265185861787)) (node (lf 16443154611) (lf 3277107) (lf 16443154611) (lf 16443154611)) (node (lf 50033618214931) (lf 86871082516496) (lf 50033618214931) (lf 50033618214931)) (lf 123709555343520)) (node (node (lf 35736342749209) (lf 8255332443) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414197357163462682) (lf 3440975) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332287348809) (lf 136349643374616) (lf 53332287348809) (lf 53332287348809)) (lf 136355549880488))) (node (node (node (lf 95668115996815) (lf 7449731119) (lf 95668115996815) (lf 95668115996815)) (node (lf 15637749927) (lf 974943) (lf 15637749927) (lf 15637749927)) (node (lf 35738222010401) (lf 3309929) (lf 35738222010401) (lf 35738222010401)) (node (lf 53332555817037) (lf 136351656640566) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 117659959279767) (lf 2007157) (lf 117659959279767) (lf 117659959279767)) (node (lf 1433743) (lf 3547567) (lf 1433743) (lf 1433743)) (node (lf 13960339598) (lf 3539321) (lf 13960339598) (lf 13960339598)) (node (lf 6375989279) (lf 1982578) (lf 6375989279) (lf 6375989279))) (node (node (lf 17044242358287) (lf 66528305946681) (lf 17044242358287) (lf 17044242358287)) (node (lf 11437512781245968695318) (lf 3522871) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852499029) (lf 119856431841296) (lf 7852499029) (lf 7852499029)) (lf 108203214782563847118798886)) (node (node (lf 53330676293663) (lf 8255135803) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 3293523) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709622509721) (lf 1277980) (lf 123709622509721) (lf 123709622509721)) (lf 13355992209000642732106)))) (node (node (node (node (lf 92919001391241) (lf 139104396091627) (lf 92919001391241) (lf 92919001391241)) (node (lf 53330676293649) (lf 139104664527069) (lf 53330676293649) (lf 53330676293649)) (node (lf 139100905906333) (lf 3440987) (lf 139100905906333) (lf 139100905906333)) (node (lf 67626072694811) (lf 105563719991326) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 30238650343447) (lf 132506990739664) (lf 30238650343447) (lf 30238650343447)) (node (lf 12483674284) (lf 8658034753) (lf 12483674284) (lf 12483674284)) (node (lf 7047028807) (lf 3285391) (lf 7047028807) (lf 7047028807)) (node (lf 139103322218653) (lf 1572928) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 50031738724379) (lf 138554908754100) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 3490079) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 3359103) (lf 62128917192783) (lf 62128917192783)) (node (lf 106390194929469984315408416) (lf 123159932829786) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 88521357615255) (lf 136905573990584) (lf 88521357615255) (lf 88521357615255)) (node (lf 66524816023607) (lf 3408193) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038389123694614) (lf 85772107743256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1908841))) (node (node (node (lf 43432789794827) (lf 7584211047) (lf 43432789794827) (lf 43432789794827)) (node (lf 123705863905425) (lf 1056891) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581215) (lf 3375457) (lf 1581215) (lf 1581215)) (node (lf 104576584825608357357895706) (lf 1425454) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 47832446984211) (lf 1990771) (lf 47832446984211) (lf 47832446984211)) (node (lf 1941677) (lf 3162371) (lf 1941677) (lf 1941677)) (node (lf 7315529805) (lf 3506545) (lf 7315529805) (lf 7315529805)) (node (lf 6510338127) (lf 1687630) (lf 6510338127) (lf 6510338127))) (node (node (lf 120407194837147) (lf 7986896999) (lf 120407194837147) (lf 120407194837147)) (node (lf 102266796671155) (lf 3457327) (lf 102266796671155) (lf 102266796671155)) (node (lf 132506252353681) (lf 3506559) (lf 132506252353681) (lf 132506252353681)) (lf 123709823844560)) (node (node (lf 18144022470673) (lf 8389615707) (lf 18144022470673) (lf 18144022470673)) (node (lf 136901614182553) (lf 3293509) (lf 136901614182553) (lf 136901614182553)) (node (lf 1761430) (lf 1245208) (lf 1761430) (lf 1761430)) (lf 136904835915945))) (node (node (node (lf 43433863667727) (lf 7449960495) (lf 43433863667727) (lf 43433863667727)) (node (lf 100067236446375) (lf 1007735) (lf 100067236446375) (lf 100067236446375)) (node (lf 1499311) (lf 3408231) (lf 1499311) (lf 1499311)) (node (lf 1794202) (lf 119858981978166) (lf 1794202) (lf 1794202))) (node (node (lf 118209782161559) (lf 111830139851395168316571698) (lf 118209782161559) (lf 118209782161559)) (node (lf 11142328842871013425166) (lf 3326211) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 100949364644900102929432590) (lf 3375481) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 6376087583) (lf 1884262) (lf 6376087583) (lf 6376087583))) (node (node (lf 8117414157133615939732) (lf 7986798647) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16443187381) (lf 3408183) (lf 16443187381) (lf 16443187381)) (node (lf 12470512453668838203410) (lf 102264245534736) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 63229100089443)) (node (node (lf 53328528793625) (lf 8255332411) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107379) (lf 3457359) (lf 12685107379) (lf 12685107379)) (node (lf 53332287332377) (lf 86871887822876) (lf 53332287332377) (lf 53332287332377)) (lf 1925227))) (node (node (node (lf 3422740499) (lf 1974385) (lf 3422740499) (lf 3422740499)) (node (lf 12416589993) (lf 909407) (lf 12416589993) (lf 12416589993)) (node (lf 11806492703664571351072) (lf 3391851) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 53332555816989) (lf 1523770) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 119307280507029) (lf 68727597867123) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 3383707) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695886) (lf 3187075) (lf 1695886) (lf 1695886)) (node (lf 53332287299617) (lf 2031736) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10551960966121102983190) (lf 113643749955258445950943320) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 11437512780695877238806) (lf 3359035) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 123154966773776) (lf 1761367) (lf 1761367)) (lf 108203214782563297027211302)) (node (node (lf 35736342732825) (lf 2072701) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 3424599) (lf 68723839311931) (lf 68723839311931)) (node (lf 136903762043033) (lf 123155772080156) (lf 136903762043033) (lf 136903762043033)) (lf 13355992209000575549514)))) (node (node (node (node (lf 1812062219) (lf 139104396091565) (lf 1812062219) (lf 1812062219)) (node (lf 123705863954589) (lf 139104597410012) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581243) (lf 3490139) (lf 1581243) (lf 1581243)) (node (lf 67626072629275) (lf 1294366) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 47830836387863) (lf 132506990739632) (lf 47830836387863) (lf 47830836387863)) (node (lf 15704899756) (lf 8657969249) (lf 15704899756) (lf 15704899756)) (node (lf 5973352521) (lf 3375473) (lf 5973352521) (lf 5973352521)) (node (lf 138553499295962) (lf 119859653066816) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 50029859659795) (lf 138555110105268) (lf 50029859659795) (lf 50029859659795)) (node (lf 63225878470707) (lf 3522847) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353743) (lf 3383707) (lf 132506252353743) (lf 132506252353743)) (node (lf 123709890961617) (lf 126458467762266) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87421577519247) (lf 136904768684216) (lf 87421577519247) (lf 87421577519247)) (node (lf 66524279136281) (lf 3440961) (lf 66524279136281) (lf 66524279136281)) (node (lf 1769687) (lf 86871619387416) (lf 1769687) (lf 1769687)) (lf 66528037642343))) (node (node (node (lf 43433863536651) (lf 7584211023) (lf 43433863536651) (lf 43433863536651)) (node (lf 1482921) (lf 1056887) (lf 1482921) (lf 1482921)) (node (lf 1532087) (lf 3490145) (lf 1532087) (lf 1532087)) (node (lf 104576584825607806998102042) (lf 105565330604086) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 30238650327047) (lf 111830139851395719213367378) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685025453) (lf 3187075) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 3391859) (lf 1695823) (lf 1695823)) (node (lf 6510338079) (lf 1753174) (lf 6510338079) (lf 6510338079))) (node (node (lf 120409073885339) (lf 7986896983) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074931) (lf 3506479) (lf 4094074931) (lf 4094074931)) (node (lf 50033618231379) (lf 3539327) (lf 50033618231379) (lf 50033618231379)) (lf 123709823844512)) (node (node (lf 35736342749213) (lf 8389615675) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 3342661) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 117657945423896) (lf 1777753) (lf 1777753)) (lf 136905372803241))) (node (node (node (lf 113810124972175) (lf 7449927759) (lf 113810124972175) (lf 113810124972175)) (node (lf 7046832169) (lf 1007727) (lf 7046832169) (lf 7046832169)) (node (lf 1499295) (lf 3457383) (lf 1499295) (lf 1499295)) (node (lf 1810525) (lf 123157516910646) (lf 1810525) (lf 1810525))) (node (node (lf 118209782210711) (lf 1999091) (lf 118209782210711) (lf 118209782210711)) (node (lf 1360147563759845390) (lf 3482023) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 100949364644899552838074382) (lf 3424633) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 6376054863) (lf 1917034) (lf 6376054863) (lf 6376054863))) (node (node (lf 1302559) (lf 7986667575) (lf 1302559) (lf 1302559)) (node (lf 1499191) (lf 3424567) (lf 1499191) (lf 1499191)) (node (lf 5973385299) (lf 105562780467216) (lf 5973385299) (lf 5973385299)) (lf 194621209395299)) (node (node (lf 35736342749201) (lf 8255266907) (lf 35736342749201) (lf 35736342749201)) (node (lf 12550824091) (lf 3490127) (lf 12550824091) (lf 12550824091)) (node (lf 53332287234073) (lf 100066027552796) (lf 53332287234073) (lf 53332287234073)) (lf 109412288176133265261609034))) (node (node (node (lf 5570224147) (lf 62129722695729) (lf 5570224147) (lf 5570224147)) (node (lf 15637881001) (lf 14093889000144529899614) (lf 15637881001) (lf 15637881001)) (node (lf 178126521466952) (lf 3441003) (lf 178126521466952) (lf 178126521466952)) (node (lf 139103322218715) (lf 113262180548666) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 7969822190145161576584) (lf 13724936103172250435636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62125695688721) (lf 3408159) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 3391869) (lf 1712209) (lf 1712209)) (node (lf 106390194929471084095537184) (lf 2064508) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 10551960966121102983182) (lf 113643749955258445950812216) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12282388631) (lf 3391803) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038939215151174) (lf 126453501706256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1900775)) (node (node (lf 53328528777241) (lf 114852675792889672658419804) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311901) (lf 3473751) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904298930329) (lf 126454307012636) (lf 136904298930329) (lf 136904298930329)) (lf 1933547)))) (node (node (node (node (lf 1171471) (lf 138554573168812) (lf 1171471) (lf 1171471)) (node (lf 88521223381137) (lf 139104597409980) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581239) (lf 3539291) (lf 1581239) (lf 1581239)) (node (lf 104576584825608357357961290) (lf 117658348077086) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 47832447000599) (lf 132506990543024) (lf 47832447000599) (lf 47832447000599)) (node (lf 15704998062) (lf 8657969217) (lf 15704998062) (lf 15704998062)) (node (lf 58829979639883) (lf 3408241) (lf 58829979639883) (lf 58829979639883)) (node (lf 6510338139) (lf 123158187999296) (lf 6510338139) (lf 6510338139))) (node (node (lf 50029859659787) (lf 8121147495) (lf 50029859659787) (lf 50029859659787)) (node (lf 11289920813158069854226) (lf 3359023) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709085573265) (lf 3408255) (lf 123709085573265) (lf 123709085573265)) (node (lf 123709890961569) (lf 128657893703776) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1318945) (lf 8389615731) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 3547567) (lf 66524816023577) (lf 66524816023577)) (node (lf 14497276054) (lf 100065759117336) (lf 14497276054) (lf 14497276054)) (lf 13282196226605859799080))) (node (node (node (lf 43432789794823) (lf 7449960551) (lf 43432789794823) (lf 43432789794823)) (node (lf 12081004712) (lf 1056879) (lf 12081004712) (lf 12081004712)) (node (lf 1532079) (lf 3514795) (lf 1532079) (lf 1532079)) (node (lf 1802459) (lf 1490998) (lf 1802459) (lf 1802459))) (node (node (lf 47832447049751) (lf 111830139851395719213367346) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 3260675) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929465414) (lf 3424627) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 6376087639) (lf 1785946) (lf 6376087639) (lf 6376087639))) (node (node (lf 120409073901723) (lf 7986896951) (lf 120409073901723) (lf 120409073901723)) (node (lf 7852171315) (lf 3522863) (lf 7852171315) (lf 7852171315)) (node (lf 63228026216531) (lf 85771570872336) (lf 63228026216531) (lf 63228026216531)) (lf 123709823778976)) (node (node (lf 53328528793629) (lf 8255332459) (lf 53328528793629) (lf 53328528793629)) (node (lf 1414197357230645274) (lf 3408207) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 53332287348821) (lf 123155503644696) (lf 53332287348821) (lf 53332287348821)) (lf 131957033582760))) (node (node (node (lf 113811198828687) (lf 7449927727) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524455) (lf 1007711) (lf 12416524455) (lf 12416524455)) (node (lf 1433759) (lf 3539303) (lf 1433759) (lf 1433759)) (node (lf 53332555817045) (lf 126456051843126) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 100066162573463) (lf 1990834) (lf 100066162573463) (lf 100066162573463)) (node (lf 1433767) (lf 3514795) (lf 1433767) (lf 1433767)) (node (lf 1704143) (lf 3449251) (lf 1704143) (lf 1704143)) (node (lf 6376054815) (lf 1966192) (lf 6376054815) (lf 6376054815))) (node (node (lf 18144022454287) (lf 2039929) (lf 18144022454287) (lf 18144022454287)) (node (lf 11437512781245968695334) (lf 3473719) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7852433491) (lf 1179664) (lf 7852433491) (lf 7852433491)) (lf 108203214782563847118798918)) (node (node (lf 53328528793617) (lf 8255266875) (lf 53328528793617) (lf 53328528793617)) (node (lf 12550824091) (lf 3539279) (lf 12550824091) (lf 12550824091)) (node (lf 136904298930391) (lf 102265050841116) (lf 136904298930391) (lf 136904298930391)) (lf 13355992209000642732130))) (node (node (node (lf 3422773267) (lf 111225898279995991999184976) (lf 3422773267) (lf 3422773267)) (node (lf 15772115117) (lf 8658067569) (lf 15772115117) (lf 15772115117)) (node (lf 56630687948871) (lf 3457387) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890977949) (lf 126456320278586) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 1269787) (lf 139104933028083) (lf 1269787) (lf 1269787)) (node (lf 62126769446929) (lf 3440927) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 3416479) (lf 53331750412365) (lf 53331750412365)) (node (lf 106390194929471084095471648) (lf 119861129461846) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 10551960966121102950414) (lf 113643749955258445145505848) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1515577) (lf 3522875) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 128652524994576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 15571148966)) (node (node (lf 35736342732817) (lf 114852675792889672658288700) (lf 35736342732817) (lf 35736342732817)) (node (lf 139100906021045) (lf 3490135) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398278171) (lf 100066161770526) (lf 51133398278171) (lf 51133398278171)) (lf 1941613)))))
set_option maxRecDepth 65536 in
private def p1951275 : Prog := (q (q (q (q (q (q (q (q (w 0xcd21e5c3370591 0xb961728335866e 0xa72163c345058d 0xd0a15dc2bb0686) (w 0xa741858343868a 0xb6a0e0c1c1079b 0xc5216dc30b068a 0xd0c199430b856a)) (q (w 0x7c604c81f0862b 0xa72162c2b90589 0x12402e43438696 0xd6a1a5c079068b) (w 0x88a1adc07900ea 0x5ec13243cf8406 0xf4610181fc82f7 0xbca1e9c30f0619))) (q (q (w 0xaa41c142f38652 0xaa41b743d58712 0xc3c17a43d786d2 0xcf419f82e285eb) (w 0x13602683ae85c7 0xe9216ec33f05b9 0xe6a1d2c3c30552 0xad4165404d809a)) (q (w 0xec40d483ac856b 0xb2e0da83ac8353 0xbea172c2e504b9 0xafe15f82fb866e) (w 0x2cc167c2b9059d 0xcf619f833c8167 0x47215bc2b70585 0x69c1d742c385d2)))) (q (q (q (w 0xcfc18041a78762 0xf6617982c08787 0xeda16ac3cb05a9 0xeb2105c3b30416) (w 0xcba1e5c385036e 0x6b41c243db866e 0xb8e171811a87bb 0x97a1eec3dd0761)) (q (w 0x6ac1d543338666 0x70e16d81c287bf 0xaaa16ac2d50169 0xcfc19642db8676) (w 0xcb419f83128677 0xab415580008627 0xab619e83268557 0x38607080e306e1))) (q (q (w 0xc9e14b80c501e1 0x7f215cc2b905bd 0x76a051c0a30156 0x79412f42df8122) (w 0xe8c07183ba84bf 0xcb61ef83b081c7 0xc6a18fc329063d 0xc7218dc2d3067e)) (q (w 0x8b40fa832f066e 0xa64148825e8653 0xa06100828084bf 0x90a197c2010441) (w 0x34e130826501a6 0x7ba059c0b30671 0xcde1308263013a 0x64a19cc31f03f1))))) (q (q (q (q (w 0x19409d433d80ca 0x2ac10340658326 0x5409c437183fa 0x5c09d4015828e) (w 0xf7e0a28136802f 0xa6c04880b304bd 0x77404c80928167 0x2cc1d9809383c2)) (q (w 0xe3c1b583bb01ca 0xd4018816d02ee 0x1c1c5816b02ca 0xf7c1db80bd0276) (w 0x541ab80170716 0x561d781af075a 0x2661d781af0759 0x47400082db05d1))) (q (q (w 0xebc0d883aa8167 0x97e0bb8164817b 0x63a14dc2cb0755 0x19400a42cb833a) (w 0x196187832a802b 0x276130809d04c5 0xb6e0db802500b5 0xaf2064c0c9046d)) (q (w 0xc5412e42e9867e 0xf340de425d853a 0xc561e18346837b 0x46e15182e50235) (w 0xc02172c04900b5 0x53405942e985d2 0x1040c540b382a2 0xc320a6c275024e)))) (q (q (q (w 0x50c10f406580ca 0xbb6176811c8603 0xd3217fc30f05fd 0x3c614e80f10572) (w 0xd3416cc2e705b1 0x592173c29d01b2 0x50c110430d82da 0xcae0bb81ca8443)) (q (w 0x99219fc02f00b5 0x25e0f581df012e 0x77e0ee81f103c1 0x91208ec2eb0239) (w 0x7ae11a823701a2 0x6220f8c30f0609 0x4ba122c29d062a 0x2402e42eb823e))) (q (q (w 0xb960d982e4860b 0x20d6c1ad0695 0xacc00042b18562 0x615780008567) (w 0xa72157c34d0539 0xc8c000429d8692 0xbe618482f88003 0x472158c3090561)) (q (w 0xb84159411d8612 0xb860db833e8567 0xbaa0eac31103a9 0x172175c20f024e) (w 0xb6a184c13507b2 0xadc02d42db8082 0xf6c178430f8686 0x47418c4311845a)))))) (q (q (q (q (q (w 0x806100827c823b 0x2920aec11f02b9 0x27c10340a98152 0x26c132409f83fa) (w 0x9f610181ed044a 0x2360f7808d0485 0x576125814f02b9 0x8f20f7c2e304fd)) (q (w 0x33e1168233019e 0xb9211ec02f00bd 0x7a40ee4243805e 0xae615c80ee84ff) (w 0xcba073c0e70731 0x9a414042098412 0xa06027819284d3 0xb8e02081b300b9))) (q (q (w 0x236069808d066d 0x7da069c3130459 0x344065422d863e 0xee4065c237046a) (w 0xf7419e81a681a3 0xc4e0b581a885cb 0x70c19342e585ca 0x32c1bc83b900fa)) (q (w 0x6540b6813d0736 0x4e401f804f0096 0xe3c0c9818f02ca 0xc401a829106d6) (w 0xf7418981a9065a 0x12e17283b1034e 0x2c2027c0c50461 0x8fc11a4139859e)))) (q (q (q (w 0x6a60d783ae834f 0x57e017825502bd 0xe9c1c1807706a9 0x70e152830080ef) (w 0x6fa097c127025d 0x7a411241438286 0x90407f82868463 0x3a6074826481ff)) (q (w 0x75a0c5c1270315 0xeb2069c24b01a6 0x90601a81d782d6 0xd6c1a880830711) (w 0x5600a804a8107 0x82203bc08300ed 0x8340e14083853e 0x82614f82688387))) (q (q (w 0x5320afc1b702bd 0x6c4175414d8362 0xa1e0dc830484d3 0x57214fc1b30689) (w 0x1a416d415d8362 0x6de0db823c85b7 0x7da0a1c2a50285 0xa840f741f784ee)) (q (w 0x50e0d5814283df 0x7ba0d5c21303ed 0x74c0ec41ef81fa 0x84e12083ac83ef) (w 0x20a11ec12703f5 0x362041c209055a 0x28c05340d9818a 0x8260848105014f))))) (q (q (q (q (w 0x2440d5831b01ad 0x6ae062824f03a6 0x79c09481570239 0x8cc1178123012a) (w 0x2c40ec81db03f6 0x85c13781d30356 0xb5c18f830b056a 0x31406b82d30676)) (q (w 0xdb204ac2530122 0x4ba011c02f0046 0x941c840b18422 0xaba011c02306ce) (w 0x6e418440258272 0x13e0a7804e81af 0x4c408f81270791 0x854099411d8266))) (q (q (w 0xae41574123823e 0xb601682aa8253 0xa1c097c2e90299 0xa6014802c8267) (w 0xe1a016c203044d 0x6dc1c241398046 0x8dc1dc4157871e 0x76608f82de8357)) (q (w 0x2b605780ad0461 0x2be07080e706cd 0x56c011802706c9 0x38613883b8804f) (w 0x39e1d882a90745 0x76e1b0820306bd 0xee20f3c2750769 0x8820fdc3b504de)))) (q (q (q (w 0x9bc1da42218176 0x50c03281c2844f 0x4be09782e280cb 0x840a1c16d02d1) (w 0x12413c830e82d3 0x8be16780b48387 0xe4a118c2030769 0xeba120c3bf005e)) (q (w 0x9e41d740e181c2 0xb5406d426f8736 0x79e0f383ae81b7 0xef20ecc25503b1) (w 0x66c0a6428781f6 0x93c1258396829b 0xe6c13b83b48337 0xeac009838484ef))) (q (q (w 0x1e40398368854b 0x1e40408364855b 0x1cc0378362856b 0xd9403e83728573) (w 0x9d40c5407d8572 0x8be11782ae8317 0xabe0f282bb0665 0xeda037c06f06f1)) (q (w 0xabe1d983bb055e 0x48a013c0d5004d 0x6c40584123836a 0x36612780d88163) (w 0x13a0dac21503b1 0x864110404f84e2 0x4760d7811c83b3 0x13a0c5c1b10315))))))) (q (q (q (q (q (q (w 0xa9c0ec404f84aa 0xaf416e80ee835f 0x6c60d1837881df 0x7661be80430789) (w 0x8b210cc06906f5 0x9cc1dc422183a6 0xad41c1422d8736 0x2041b54255855a)) (q (w 0xce01983ac8103 0xed2139c1370755 0xa441db83bd0402 0x1fc1bc4201852e) (w 0xad608a83ca855b 0xae60c7819f00a1 0x12c01a82bb8326 0xeaa15ec16b0192))) (q (q (w 0xad20dcc3850372 0x6cc1d742b5857a 0x26401a81b3870a 0xad404c816b056a) (w 0x6cc165804a806b 0xcd4186825a8133 0x79414c82910682 0xa460ca818e84b7)) (q (w 0xef411d825b0402 0x5dc0464201876e 0xee41d982010776 0x2641e580350096) (w 0x67410340358366 0x12c0fe80ab031e 0xd608a81b3006a 0xd601a83df0095)))) (q (q (q (w 0xd40dc408d8536 0xd6046815b0426 0x6e2046c1370535 0x2340ad8213026e) (w 0x12c0a281b8811b 0x97c0ef408d811a 0xf2c01a808d0096 0xdc0b54035822a)) (q (w 0x2360258179006a 0x592013c0270271 0x5dc1dd408d811a 0x23604683ca8133) (w 0x2340b580630321 0x18e05e804b039e 0x46a09cc035071d 0xde411d80fd00f6))) (q (q (w 0x5b414c83b9077a 0x46e025819f033a 0xe8a0adc19d03d5 0x56c08d81918216) (w 0x5e41b580e5011a 0x4e405e804b0132 0x18e14d816500c6 0x56046801502d5)) (q (w 0x20a031c13700c5 0x71c0b24083817e 0xcac14d40998096 0x2fc04c829a817f) (w 0x26609b804b00c6 0x2640e881770535 0x18e09b804b00c6 0x2f204cc29703dd))))) (q (q (q (q (w 0x560d483ad002a 0x12c0b281c5031d 0x12a05fc01500c6 0x3f404140e584be) (w 0x2fe05f829a8107 0xd5c1bc80830321 0x4f404683bd076a 0x51c0cf819d032a)) (q (w 0x5405f8145076e 0x52041c0630096 0x32a041c083031e 0x1ec04c40bf806a) (w 0xef41dc83790476 0xd405780bf0776 0xdac05e819f032a 0xd604681910096))) (q (q (w 0xd601a80e50535 0xd601a818f0179 0xd404682810179 0x23400b80a2806b) (w 0x51404f80350106 0x20c01a80630096 0x5e40188166802f 0xa6c00b808d0096)) (q (w 0x5c0a28370802f 0x5e04180630096 0x12c00b82cb0029 0x1d4036834e802b) (w 0x540248188802f 0xd6174818a8063 0x540488253045d 0x18e0f680e88097)))) (q (q (q (w 0xd5a018c2790061 0x3740b5406b80d6 0x7ac12f81a48107 0x32c0418236811b) (w 0x104099408381da 0xe841bb838106a6 0xd402e4099873a 0x1fc1a84035802a)) (q (w 0x54122407f86e6 0xb9c0b4825c8147 0x54124821104ea 0x2f60fe83b4815f) (w 0xe8c07182a3015e 0x8dc06180c9071e 0x4141dd82350472 0x23411a8283047e))) (q (q (w 0x20c1d783ab0736 0x52c00b807e8107 0x16a00bc06703a2 0x5402f405b802a) (w 0x17600a805c80bf 0x61a030c01500c1 0x540df407f802a 0x2be00a8160811b)) (q (w 0x63205fc01502c5 0x5409840dd802a 0x39600a813481c7 0xd0a074c0150379) (w 0x5414e40fd802a 0x3c600a80f08237 0x702098c015061d 0x540124133802a)))))) (q (q (q (q (q (w 0x4a600a8128804b 0x70a09ac015055d 0xbfc0574015802a 0x8c013837e8273) (w 0xef415083a28047 0x36e04880da804f 0x9c08281070195 0x2fa065c3b9034e)) (q (w 0x1440c9415b857e 0x49c08e83c080a3 0x5860b283ac823b 0x58e0b9817505d9) (w 0x23609f81990119 0x28e138814f0145 0xeda09fc15b00c1 0xca20adc3a3054e))) (q (q (w 0x59e147828d0516 0x4dc0ad814501cd 0xf1c15483a8826f 0xe54154838c828b) (w 0x5d616580e682e7 0x61e1dd82a30745 0x5fc067815902cd 0x7d418e83db051a)) (q (w 0xeaa067c28f0516 0x32c0c34159826e 0x8f20bfc22b02cf 0x5740e982fd063e) (w 0xeb413f83af0766 0xa3c1458159076a 0x61c0bb83b902da 0x39c01382cb01ce)))) (q (q (q (w 0x56c0bf802707a2 0x9a40e9831082b3 0x5760a7828d0516 0x2160d180850399) (w 0x53c0bbc15902c1 0xb2c1d7416782ce 0x59e0738167004e 0x38c09080050555)) (q (w 0xcc40e5813d0162 0x1fc00f80cf032a 0xbd40f8823301ba 0x7d418e832107b6) (w 0xa3c146828b03a6 0xe7a002c12704ae 0x7c406e81d90222 0x7e2042c085024e))) (q (q (w 0x49c00280850642 0x32c13f81ff04f6 0x5640ad816701ce 0xebc145828f004e) (w 0x9c0ad8203076a 0x21607380270596 0xb2c1d7815d0179 0x98411c83b302c2)) (q (w 0x2c606581cb027a 0xecc1d7815d02c1 0x88c1e8813d076a 0x2c411c819d0196) (w 0x5640ad80e7010a 0x7740ac8261004e 0x34c0e980bc8163 0x8e41d98161023e))))) (q (q (q (q (w 0xe6a067c1e903c6 0xe3c08883b5012a 0x45c08a81fd0716 0x37c1d982570436) (w 0x2c406781e904c6 0x56c0b380cb010a 0x61c145828f02b2 0x22c16d836a810b)) (q (w 0xc1c162835706f2 0xa2c0a7812700fe 0x68c0ca81870196 0xe1400483af004e) (w 0x16405f407f810a 0xbc41e182fb01ba 0xa2c08f826905de 0xd72045c127051a))) (q (q (w 0xd640a7808b04fe 0x4f40a583850012 0x2140ac807f0396 0x1fe0ad81870196) (w 0x22e1af81db03f9 0x72c0a583850012 0x86c04540958436 0x30401683b48117)) (q (w 0x4c004838b0116 0x1fc04a83850392 0x56c0428159004e 0xe140048356805b) (w 0x56401681d10296 0x584073808502b6 0xb6013817502b2 0x1fe10281030511)))) (q (q (q (w 0xf5c12a8071074d 0xe401e408b87aa 0x18c075800302f6 0x5d4013400383da) (w 0x73404483748073 0x90401181730082 0xb402f81b700ba 0xe140ac80630072)) (q (w 0xf60c3815b010a 0xf3c1d281270289 0x48c072813d0396 0x47c01e82c105e6) (w 0xb40ac8027051e 0x61c0ad81ed0072 0x61c04b81770766 0xf60ac816502b2))) (q (q (w 0xbcc071811d075d 0x8c09e805f0582 0xa0c04d80eb0452 0xa3c13e809d04ca) (w 0xe1403181ed005a 0xf40b28097010a 0x5640ad81870072 0x68c00b4023804e)) (q (w 0x56401383a301ce 0x22a00bc08502b6 0x56c0ac80770006 0x8c0338187010a) (w 0x5e00b81cc8007 0x56401180670006 0x56400b80e68007 0x4bc1bc401780ce)))))))) (q (q (q (q (q (q (q (w 0x262011c1a3070a 0xe1408080350092 0x72c144807f0296 0x2140ac81370046) (w 0x8140738017005a 0x8e0f9815b004e 0x8e40b0815d0765 0xa24142813d015a)) (q (w 0x56401181950396 0x8140c380e70196 0x81405e815b004e 0x2f2011c15b004e) (w 0x53c00240358462 0x7fc13f81610766 0x39c065803504f6 0x9c0ac815b030e))) (q (q (w 0x35c024839a800b 0xecc047811f01fe 0x49c002827f02c2 0xa3c0118385006a) (w 0xb40428159004e 0x56c0c380170006 0x4dc1d58039075e 0x1617f80be8007)) (q (w 0x3f200bc3390235 0x49c00b402385ea 0x13a00bc21104ea 0xbc0af80d904b2) (w 0xf6c17d830705b2 0xbb2013c14f0606 0x9a2016c16f02e2 0x3f2011c2750046)))) (q (q (q (w 0xd610a811f0272 0xe612780c501e1 0x2bc05f815502a5 0x13e13883ae807b) (w 0xeaa02fc28101c1 0x8240014063828e 0x1de13a823c8007 0x28a025c2170095)) (q (w 0x94c06d407f849a 0xd61288034810b 0x4d2011c2110045 0x84403b40898416) (w 0x21610b808480ef 0x7ea011c2510045 0x8641b7408b846e 0x69c116407d80fa))) (q (q (w 0xef4136839a811f 0xde2047c08f012b 0xeda035c38500d6 0x25e0ff813d043e) (w 0x46c05f818300c1 0xbc417982c505f6 0x3e4094409985ee 0x43c04940438086)) (q (w 0x53c01380308127 0xc608383a2804f 0xbb204dc19301c1 0x3a409981970282) (w 0x3f41e9808d02c6 0x4c400e80dc813b 0x7607e81f1008a 0x1160cb81990585))))) (q (q (q (q (w 0xec2051c1bb015d 0x69c1dc407380e6 0x16e077805a815b 0x3a201cc0030071) (w 0x3241dc40af8006 0x2f600180fc8163 0x3c2060c0030235 0xc09840c58006)) (q (w 0x32e00181328193 0x4a2012c0030049 0xc04440cf8006 0x5600180148113) (w 0x12a041c0830771 0xc046404b8006 0x1fe001807e811b 0x5a01ac0030069))) (q (q (w 0xc01140178006 0x17e115805e8047 0x262021c0030085 0xc04b40998006) (w 0x276001809c812f 0x7204dc22b0135 0x74c03b40038006 0x92c11080c0803b)) (q (w 0xe8c04083b080ef 0x34e07a81928103 0xe141d180790761 0xde403d836a80f3) (w 0x1bc1d8407b8746 0x82403c406f870a 0x6c4034836a81af 0x1ca034c05500fa)))) (q (q (q (w 0x1a61b580690346 0x2040d1810b01ad 0xe14085807b0346 0xab41ab406980d2) (w 0x1ae035810b0746 0xedc106807f02c1 0x6540a581c500c6 0x6c40ce83af0082)) (q (w 0x414013839a8083 0x5f40bc83bb075a 0xe3c1d7804103a2 0xe1403683a3020e) (w 0x654033819d0362 0x9e037806b00d2 0x172002c0050179 0xe12020c00b008e))) (q (q (w 0x11e1b583a300e2 0x4fa02dc04900b5 0x2640728181030a 0x4e14982950026) (w 0x50402080290089 0x2f406580af056e 0x10610780768053 0x342022c24b03ed)) (q (w 0xc2c06040638336 0x782022c0450496 0x16a034c0a7016e 0xe140108033008e) (w 0xce083821303ae 0x1a2035c10d00d1 0xda034c06b0126 0xde0b5816502f2)))))) (q (q (q (q (q (w 0x8941db406b875a 0x2ac01281e3043a 0x2a41138041008a 0x92c10b83b5014a) (w 0x1a41d9838f0122 0x44415240418716 0x12c003813b008b 0xe2c1e883bd04ce)) (q (w 0x9405d819080db 0xe2c10b82a500be 0x4141d140258496 0xb2c19283b1035e) (w 0x12c05a804f058e 0x24410b83ab004a 0xedc0fe81ff0716 0x172012c06d013e))) (q (q (w 0x13415b8385004e 0xb34140818f007e 0x2d402782710136 0x24407682170096) (w 0x9c003813a804f 0x104036809f004a 0xe2c03483b3071e 0x96053810d014e)) (q (w 0x12c04580d303cd 0x9405380b1071e 0x9e1c580690766 0x4b4053838b008a) (w 0xac0a880be8083 0x4414082b1075e 0x3609682a5001a 0x214030801f0079)))) (q (q (q (w 0x4441c2802f0026 0xadc12982f9001a 0xeda006c11f05fe 0x2d2008c09703ca) (w 0xc5c1678013808a 0x11200fc091042e 0xae1c580a7025a 0xeb40da800d03a9)) (q (w 0xac0258111006e 0x4b4020801f03e6 0x9405380b1071e 0x3603483b30716) (w 0x85c00682cd0025 0xecc058838f0122 0x29c096838b00d2 0xbc051400d804a))) (q (q (w 0x94c08f812302ae 0x8406180848027 0x4c1d6816b0356 0xb3417d82b705ea) (w 0xe1415280b50592 0xe2c1c78091042e 0x3408883b1025a 0xecc01280a70162)) (q (w 0x441dd400d80d2 0x62008c0ad07a2 0x9ac0a483af0502 0xc9400883bd013e) (w 0x2d401382c703fa 0x9cc09d80070096 0x2c41c78091042e 0x1a41d98025014e))))) (q (q (q (q (w 0x1e00683ab0716 0x1c1d580b90275 0x46089838e801b 0x2841cd80490072) (w 0x30418f801d076a 0x854003824b009e 0xebc03483b3001a 0x354017806a8027)) (q (w 0x2cc002401980aa 0x47c01a812b024a 0xed41d680170046 0xe6c05880a1006e) (w 0x85400380590092 0x3c02a80690766 0x6aa002c00d0016 0x2c41cd80c50186))) (q (q (w 0x140648019071e 0x1a41d9800d042a 0xeb412f83ba800b 0x5e1d98251048e) (w 0x6613780a103cd 0xebc03480170009 0x1600980070032 0x3dc079803b00a5)) (q (w 0x20c0d5816502d6 0xbc0168034803b 0xdac043801d075a 0xc1bc82b3013a) (w 0xe3c1da8127029a 0x7c409680b10142 0x6405e83d3011a 0x1a41d98215000e)))) (q (q (q (w 0xeb2001c3af001a 0x31c12180290286 0x6c066800105a2 0x5406280cf0042) (w 0xadc001839b0092 0xecc0068215017a 0x1c00c83af00d2 0xef407d805a8003)) (q (w 0xc405680210736 0xe3c1dd816b0162 0x9441298247075a 0x4c00283b10002) (w 0x24007800b06ae 0xebc00680690766 0xe12000c0070032 0x1c0008003822e))) (q (q (w 0x1608b80068003 0xe3c1cd803901a1 0xe1402b8113021e 0x1c00c8001000a) (w 0x1a41d9800d042a 0x64c15c80788003 0x2e08780098212 0x42007c10f000d)) (q (w 0x2c0c9803f05c2 0xadc0038001070a 0xecc0068215017a 0x5a4057401180d2) (w 0x63c01f81950192 0x2c00883ad0326 0xecc10a8001070a 0x460348007001a))))))) (q (q (q (q (w 0xec2009c11300c5 0x3c00980110576 0x4603480070002 0xedc0f2829100c9) (w 0xf441dd83b103fe 0x25404782bb03fa 0x2c007801104ee 0x1a41d9800d000e)) (q (w 0x600381170002 0x140c781a100a1 0xfc004805c8017 0x85405e82b70326) (w 0xe1400083b3001a 0x1403480070026 0x140058094800b 0xa1a002c007021e))) (q (q (w 0xeec0198031015a 0x92c1298247071e 0xe12004c3b304a2 0x42408b83a3035a) (w 0xe6c00480bd056e 0xecc0068215001e 0x641d7800100d2 0xa004c007000a)) (q (w 0x5c07d80cf0092 0x222001c3b3042a 0x4640b6817d0296 0x33c0e681cf06ae) (w 0x124033804700ea 0x2f415b8385053e 0x68c08b83a30736 0x10c1bc8003077a)))) (w 0xecc10a80170746 0xec400781090736 0x141d780190012 0x1a4003800d0002))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1951275 : (runProg 5 (evenMask 217) (s1951275,get4 s1951275 0) p1951275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h67 h69 h73 h85 h95
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951275 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2755,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z796,Z3201,Z796,Z796⟩,⟨Z1535,Z3735,Z1535,Z1535⟩,⟨Z2293,Z3965,Z2293,Z2293⟩⟩,⟨⟨Z512,Z2883,Z512,Z512⟩,⟨(R u85 Z1064 85),(R u63 Z3268 63),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1765,Z3808,Z1765,Z1765⟩,⟨Z2365,Z4060,Z2365,Z2365⟩⟩,⟨⟨Z622,Z3004,Z622,Z622⟩,⟨Z1218,Z3464,Z1218,Z1218⟩,⟨Z2016,Z3876,Z2016,Z2016⟩,⟨Z2460,Z4119,Z2460,Z2460⟩⟩,⟨⟨(R Z750 u31 31),(R (R Z3118 u123 123) u128 128),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1400,Z3613,Z1400,Z1400⟩,⟨Z2195,Z3914,Z2195,Z2195⟩,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨Z309,(R u63 Z2808 63),Z309,Z309⟩,⟨Z816,(R (R Z3227 u125 125) u128 128),Z816,Z816⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3756,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2299,Z3972,Z2299,Z2299⟩⟩,⟨⟨Z524,(R Z2911 u128 128),Z524,Z524⟩,⟨(R u85 (R u82 Z1103 82) 85),(R u63 Z3274 63),(R u85 (R u82 Z1103 82) 85),(R u85 (R u82 Z1103 82) 85)⟩,⟨(R u34 Z1911 34),Z3830,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨(R u63 Z2388 63),Z4074,(R u63 Z2388 63),(R u63 Z2388 63)⟩⟩,⟨⟨Z634,(R u63 Z3025 63),Z634,Z634⟩,⟨Z1274,Z3539,Z1274,Z1274⟩,⟨Z2047,Z3884,Z2047,Z2047⟩,⟨Z2476,Z4153,Z2476,Z2476⟩⟩,⟨⟨Z778,(R u63 Z3126 63),Z778,Z778⟩,⟨Z1429,Z3632,Z1429,Z1429⟩,⟨(R (R (R Z2220 u99 99) u105 105) u123 123),Z3925,(R (R (R Z2220 u99 99) u105 105) u123 123),(R (R (R Z2220 u99 99) u105 105) u123 123)⟩,Z2678⟩⟩,⟨⟨⟨Z319,(R u63 Z2820 63),Z319,Z319⟩,⟨Z935,(R u63 Z3235 63),Z935,Z935⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3773,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R (R Z2324 u101 101) u105 105) u111 111),Z4039,(R (R (R Z2324 u101 101) u105 105) u111 111),(R (R (R Z2324 u101 101) u105 105) u111 111)⟩⟩,⟨⟨Z545,Z2935,Z545,Z545⟩,⟨(R (R Z1151 u21 21) u31 31),Z3325,(R (R Z1151 u21 21) u31 31),(R (R Z1151 u21 21) u31 31)⟩,⟨Z1982,Z3842,Z1982,Z1982⟩,⟨(R u63 Z2396 63),(R u97 Z4086 97),(R u63 Z2396 63),(R u63 Z2396 63)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u63 Z3035 63),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1323 82),Z3559,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2077,Z3897,Z2077,Z2077⟩,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z783,(R u63 Z3136 63),Z783,Z783⟩,⟨(R (R Z1473 u21 21) u31 31),Z3683,(R (R Z1473 u21 21) u31 31),(R (R Z1473 u21 21) u31 31)⟩,⟨Z2228,Z3938,Z2228,Z2228⟩,(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u63 Z2826 63),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u82 Z1000 82),(R u63 Z3242 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1618,Z3799,Z1618,Z1618⟩,⟨Z2331,Z4048,Z2331,Z2331⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2965,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u95 (R u85 Z1169 85) 95),Z3339,(R u95 (R u85 Z1169 85) 95),(R u95 (R u85 Z1169 85) 95)⟩,⟨(R (R (R Z2006 u99 99) u101 101) u111 111),Z3864,(R (R (R Z2006 u99 99) u101 101) u111 111),(R (R (R Z2006 u99 99) u101 101) u111 111)⟩,⟨(R u63 Z2402 63),(R u97 Z4098 97),(R u63 Z2402 63),(R u63 Z2402 63)⟩⟩,⟨⟨Z735,Z3087,Z735,Z735⟩,⟨(R Z1364 u31 31),Z3579,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u34 Z2134 34),Z3908,(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z2616⟩,⟨⟨Z787,(R u63 Z3140 63),Z787,Z787⟩,⟨Z1503,Z3704,Z1503,Z1503⟩,⟨Z2256,(R u97 Z3948 97),Z2256,Z2256⟩,(R Z2724 u21 21)⟩⟩⟩,⟨⟨⟨⟨Z184,Z2781,Z184,Z184⟩,⟨Z797,Z3220,Z797,Z797⟩,⟨Z1546,Z3737,Z1546,Z1546⟩,⟨Z2295,Z3966,Z2295,Z2295⟩⟩,⟨⟨Z518,(R (R Z2906 u119 119) u128 128),Z518,Z518⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u63 Z3271 63),(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨(R u34 Z1802 34),Z3823,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2371,(R u97 Z4066 97),Z2371,Z2371⟩⟩,⟨⟨Z628,(R (R Z3016 u106 106) u114 114),Z628,Z628⟩,⟨Z1235,Z3465,Z1235,Z1235⟩,⟨Z2019,Z3880,Z2019,Z2019⟩,⟨Z2461,Z4124,Z2461,Z2461⟩⟩,⟨⟨Z751,(R (R Z3120 u123 123) u128 128),Z751,Z751⟩,⟨Z1401,Z3615,Z1401,Z1401⟩,⟨Z2196,Z3918,Z2196,Z2196⟩,Z2647⟩⟩,⟨⟨⟨Z315,(R u63 Z2811 63),Z315,Z315⟩,⟨Z821,(R u63 Z3232 63),Z821,Z821⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3758,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2300,(R u97 Z4021 97),Z2300,Z2300⟩⟩,⟨⟨Z528,Z2912,Z528,Z528⟩,⟨(R u85 (R u82 Z1109 82) 85),Z3317,(R u85 (R u82 Z1109 82) 85),(R u85 (R u82 Z1109 82) 85)⟩,⟨(R u34 Z1917 34),Z3831,(R u34 Z1917 34),(R u34 Z1917 34)⟩,⟨(R u63 Z2390 63),(R u97 Z4080 97),(R u63 Z2390 63),(R u63 Z2390 63)⟩⟩,⟨⟨Z648,(R u63 Z3029 63),Z648,Z648⟩,⟨(R (R Z1282 u73 73) u81 81),Z3540,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2057,Z3885,Z2057,Z2057⟩,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z779,(R u63 Z3127 63),Z779,Z779⟩,⟨Z1440,Z3639,Z1440,Z1440⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R u97 Z3927 97),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,Z2682⟩⟩,⟨⟨⟨Z320,(R u63 Z2821 63),Z320,Z320⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 Z3237 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3786,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4040,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩⟩,⟨⟨Z548,Z2938,Z548,Z548⟩,⟨(R Z1154 u31 31),Z3327,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1983,Z3858,Z1983,Z1983⟩,⟨(R u63 Z2398 63),(R u97 Z4092 97),(R u63 Z2398 63),(R u63 Z2398 63)⟩⟩,⟨⟨Z720,(R u63 Z3036 63),Z720,Z720⟩,⟨(R u82 Z1329 82),Z3574,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2089 u33 33),Z3902,(R Z2089 u33 33),(R Z2089 u33 33)⟩,Z2499⟩,⟨⟨Z784,(R u63 Z3137 63),Z784,Z784⟩,⟨(R u85 Z1478 85),Z3684,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2236,Z3940,Z2236,Z2236⟩,Z2700⟩⟩,⟨⟨⟨(R u1 Z420 1),Z2859,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u82 Z1007 82),(R u63 Z3244 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1629 u31 31),Z3803,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨Z2333,(R u97 Z4052 97),Z2333,Z2333⟩⟩,⟨⟨Z595,Z2966,Z595,Z595⟩,⟨Z1191,Z3341,Z1191,Z1191⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3866,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,⟨Z2453,(R u97 Z4100 97),Z2453,Z2453⟩⟩,⟨⟨(R Z747 u31 31),Z3092,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R Z1367 u31 31),Z3589,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2170,Z3909,Z2170,Z2170⟩,Z2620⟩,⟨⟨Z789,Z3177,Z789,Z789⟩,⟨Z1504,Z3719,Z1504,Z1504⟩,⟨Z2259,Z3952,Z2259,Z2259⟩,(R Z2726 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z2794,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z807,(R (R Z3224 u125 125) u128 128),Z807,Z807⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3739,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2296,(R u97 Z3968 97),Z2296,Z2296⟩⟩,⟨⟨Z519,(R (R Z2907 u119 119) u128 128),Z519,Z519⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u63 Z3272 63),(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨(R u34 Z1810 34),Z3826,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨(R (R Z2376 u102 102) u106 106),Z4069,(R (R Z2376 u102 102) u106 106),(R (R Z2376 u102 102) u106 106)⟩⟩,⟨⟨Z631,(R (R Z3017 u106 106) u114 114),Z631,Z631⟩,⟨Z1248,Z3467,Z1248,Z1248⟩,⟨Z2045,Z3881,Z2045,Z2045⟩,⟨Z2472,Z4127,Z2472,Z2472⟩⟩,⟨⟨Z761,(R (R Z3122 u123 123) u128 128),Z761,Z761⟩,⟨Z1404,Z3616,Z1404,Z1404⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3919,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,Z2652⟩⟩,⟨⟨⟨Z316,(R u63 Z2814 63),Z316,Z316⟩,⟨(R u82 Z907 82),(R u63 Z3233 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3762,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2302,Z4035,Z2302,Z2302⟩⟩,⟨⟨Z529,Z2933,Z529,Z529⟩,⟨(R u82 Z1113 82),Z3318,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1958,Z3835,Z1958,Z1958⟩,⟨(R u63 Z2392 63),(R u97 Z4082 97),(R u63 Z2392 63),(R u63 Z2392 63)⟩⟩,⟨⟨Z654,(R u63 Z3030 63),Z654,Z654⟩,⟨(R u18 Z1293 18),Z3542,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2065,Z3886,Z2065,Z2065⟩,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z780,(R u63 Z3128 63),Z780,Z780⟩,⟨Z1447,Z3641,Z1447,Z1447⟩,⟨Z2223,Z3929,Z2223,Z2223⟩,Z2691⟩⟩,⟨⟨⟨Z335,(R u63 Z2823 63),Z335,Z335⟩,⟨(R u18 Z983 18),(R u63 Z3238 63),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3789,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2329,Z4041,Z2329,Z2329⟩⟩,⟨⟨Z557,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z557,Z557⟩,⟨(R (R Z1155 u21 21) u31 31),Z3335,(R (R Z1155 u21 21) u31 31),(R (R Z1155 u21 21) u31 31)⟩,⟨Z1984,Z3860,Z1984,Z1984⟩,⟨(R u63 Z2399 63),(R u97 Z4094 97),(R u63 Z2399 63),(R u63 Z2399 63)⟩⟩,⟨⟨Z724,(R u63 Z3037 63),Z724,Z724⟩,⟨Z1341,Z3575,Z1341,Z1341⟩,⟨(R u34 Z2119 34),Z3903,(R u34 Z2119 34),(R u34 Z2119 34)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨Z785,(R u63 Z3138 63),Z785,Z785⟩,⟨(R u95 Z1485 95),Z3686,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2241,Z3944,Z2241,Z2241⟩,Z2721⟩⟩,⟨⟨⟨(R u1 Z421 1),Z2872,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1011 82),(R u63 (R Z3247 u31 31) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3805,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2358,Z4053,Z2358,Z2358⟩⟩,⟨⟨Z616,(R Z2991 u50 50),Z616,Z616⟩,⟨Z1192,Z3462,Z1192,Z1192⟩,⟨Z2011,Z3874,Z2011,Z2011⟩,⟨Z2458,(R u97 Z4102 97),Z2458,Z2458⟩⟩,⟨⟨(R Z748 u31 31),Z3094,(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R u95 Z1379 95),Z3591,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2191,Z3912,Z2191,Z2191⟩,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z790,Z3198,Z790,Z790⟩,⟨Z1516,Z3721,Z1516,Z1516⟩,⟨Z2268,Z3955,Z2268,Z2268⟩,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z2805 u102 102) u114 114),Z300,Z300⟩,⟨Z814,(R (R Z3225 u125 125) u128 128),Z814,Z814⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3741,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2297,Z3970,Z2297,Z2297⟩⟩,⟨⟨Z522,(R (R Z2909 u119 119) u128 128),Z522,Z522⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u63 Z3273 63),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1866,Z3827,Z1866,Z1866⟩,⟨(R u63 Z2385 63),Z4070,(R u63 Z2385 63),(R u63 Z2385 63)⟩⟩,⟨⟨Z633,(R u63 Z3023 63),Z633,Z633⟩,⟨(R Z1259 u17 17),Z3536,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2046,Z3882,Z2046,Z2046⟩,⟨Z2474,Z4136,Z2474,Z2474⟩⟩,⟨⟨Z777,(R u63 Z3125 63),Z777,Z777⟩,⟨Z1413,Z3620,Z1413,Z1413⟩,⟨(R (R (R Z2218 u99 99) u105 105) u111 111),Z3923,(R (R (R Z2218 u99 99) u105 105) u111 111),(R (R (R Z2218 u99 99) u105 105) u111 111)⟩,(R Z2673 u50 50)⟩⟩,⟨⟨⟨Z318,(R u63 Z2817 63),Z318,Z318⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z3234 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3763,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R u97 Z4037 97),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩⟩,⟨⟨Z531,Z2934,Z531,Z531⟩,⟨(R u82 Z1120 82),Z3323,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1979,Z3837,Z1979,Z1979⟩,⟨(R u63 Z2394 63),(R u97 Z4084 97),(R u63 Z2394 63),(R u63 Z2394 63)⟩⟩,⟨⟨Z660,(R u63 Z3031 63),Z660,Z660⟩,⟨(R u18 Z1297 18),Z3543,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2076,Z3896,Z2076,Z2076⟩,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z781,(R u63 Z3135 63),Z781,Z781⟩,⟨(R (R Z1471 u21 21) u31 31),Z3682,(R (R Z1471 u21 21) u31 31),(R (R Z1471 u21 21) u31 31)⟩,⟨Z2224,Z3931,Z2224,Z2224⟩,(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨⟨Z346,(R u63 Z2824 63),Z346,Z346⟩,⟨(R u82 Z998 82),(R u63 Z3239 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3792,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨Z2330,Z4044,Z2330,Z2330⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u95 (R u85 Z1166 85) 95),Z3337,(R u95 (R u85 Z1166 85) 95),(R u95 (R u85 Z1166 85) 95)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3861,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,⟨(R u63 Z2401 63),(R u97 Z4096 97),(R u63 Z2401 63),(R u63 Z2401 63)⟩⟩,⟨⟨Z726,Z3071,Z726,Z726⟩,⟨(R Z1363 u31 31),Z3577,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u34 Z2125 34),(R u97 Z3905 97),(R u34 Z2125 34),(R u34 Z2125 34)⟩,Z2615⟩,⟨⟨Z786,(R u63 Z3139 63),Z786,Z786⟩,⟨(R u85 Z1490 85),Z3688,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2255,Z3945,Z2255,Z2255⟩,(R Z2722 u21 21)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z2880,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u85 Z1058 85),(R u63 Z3266 63),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1763,Z3806,Z1763,Z1763⟩,⟨Z2359,Z4059,Z2359,Z2359⟩⟩,⟨⟨Z618,Z2992,Z618,Z618⟩,⟨Z1202,Z3463,Z1202,Z1202⟩,⟨Z2013,Z3875,Z2013,Z2013⟩,⟨Z2459,Z4114,Z2459,Z2459⟩⟩,⟨⟨(R Z749 u31 31),Z3096,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨Z1394,Z3596,Z1394,Z1394⟩,⟨Z2193,Z3913,Z2193,Z2193⟩,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z791,Z3200,Z791,Z791⟩,⟨Z1533,Z3722,Z1533,Z1533⟩,⟨Z2283,Z3964,Z2283,Z2283⟩,Z2753⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1951275 ok1951275)
