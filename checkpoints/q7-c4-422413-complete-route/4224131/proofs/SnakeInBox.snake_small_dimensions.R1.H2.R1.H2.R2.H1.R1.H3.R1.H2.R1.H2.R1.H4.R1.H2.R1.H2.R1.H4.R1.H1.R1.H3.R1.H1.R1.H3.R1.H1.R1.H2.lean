import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044960) (lf 90119) (lf 90119)) (lf 12685025453) (lf 5973401683) (lf 3342661)) (node (lf 10403111059) (lf 8929061901273685835922) (lf 2007269) (lf 9664225296)) (node (lf 33537051025421) (lf 1531963) (lf 134706483716275) (lf 11677319203)) (node (lf 1368103) (lf 1728707) (lf 3162371) (lf 12483076154))) (node (node (node (lf 1237127) (lf 133056342933606) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 103972048106303450790821912) (lf 3490145)) (node (lf 30238650343447) (lf 16443187381) (lf 132506789159081) (lf 100065759117336)) (node (lf 157232310509594) (lf 35738222026781) (lf 134706483601589) (lf 1876131)) (node (lf 1384489) (lf 5436416009) (lf 3375385) (lf 128655746220096))) (node (node (lf 11476770955) (lf 106114751783057) (lf 68725718605853) (lf 3342701)) (node (lf 88520954929301) (lf 101167352135830) (lf 62129722712109) (lf 10940022812)) (node (lf 53328528777233) (lf 139100906021045) (lf 843831) (lf 11677646894)) (node (lf 15637749897) (lf 6241755149) (lf 3326245) (lf 15705071722))) (node (node (lf 1433735) (lf 63225878470707) (lf 1585320401323032608) (lf 3187075)) (node (lf 17044376608779) (lf 106115288719529) (lf 9298226494919463764140) (lf 11677319198)) (node (lf 1400995) (lf 9298023808193998979228) (lf 136905573990584) (lf 12214550582)) (node (lf 129204361715851) (lf 133055068520594) (lf 3473723) (lf 16241279062)))) (node (node (node (node (lf 1138823) (lf 15435874405) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 53332287348821) (lf 3162451)) (node (lf 14161240211) (lf 7852171315) (lf 127558852821158) (lf 9664462864)) (node (lf 88521223397525) (lf 1414163272302936090) (lf 134156727763122) (lf 12482723875)) (node (lf 100617059377319) (lf 1679555) (lf 3293443) (lf 131953878499386))) (node (node (node (lf 9740205152083657170950) (lf 133056611369066) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446959) (lf 50033349713947) (lf 3342691)) (node (lf 47830836371475) (lf 3825655859) (lf 1925227) (lf 13087473688)) (node (lf 18144022470681) (lf 68723570860061) (lf 9298276040563618513076) (lf 16107462768)) (node (lf 3825606697) (lf 14564270217) (lf 3522845) (lf 138551351017536))) (node (node (lf 9887797121270329483274) (lf 132504104607917) (lf 53332555702301) (lf 3457393)) (node (lf 101715631349909) (lf 35737953558581) (lf 139104396091627) (lf 105563585773596)) (node (lf 53330676293649) (lf 106115557138589) (lf 8121131097) (lf 15369355310)) (node (lf 32438747488267) (lf 129757137707148) (lf 3359023) (lf 16241942642))) (node (node (lf 10035389090458612408332) (lf 133602945179827) (lf 133606435250403) (lf 3416479)) (node (lf 50029725442067) (lf 136901614297257) (lf 1657386792527921232) (lf 548894)) (node (lf 434221) (lf 1441187618913452064) (lf 1711436585663037532) (lf 126456051843126)) (node (lf 8633859947400709554314) (lf 5704933397) (lf 3350935) (lf 827482)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 166029477404714) (lf 53332287348761) (lf 3391835)) (node (lf 99516071190675) (lf 7852236853) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 121508719763613) (lf 846779546229620890) (lf 68727597867123) (lf 1597475)) (node (lf 127004935774343) (lf 1876169) (lf 3482023) (lf 12885450816))) (node (node (node (lf 110512261243017) (lf 136355548954736) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 1558295504352788506) (lf 3342697)) (node (lf 100615582834835) (lf 3691405351) (lf 1630361895557480490) (lf 15369175064)) (node (lf 18144022437905) (lf 68723839311917) (lf 991347) (lf 16644333688)) (node (lf 7046897705) (lf 12175328511995280900106) (lf 3473695) (lf 1597530))) (node (node (lf 112711552868493) (lf 132503030800529) (lf 138553297895628) (lf 3277173)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 139104127639725) (lf 10469769244)) (node (lf 106113677861009) (lf 139101174472861) (lf 8120901689) (lf 133052584837166)) (node (lf 102816082665643) (lf 53331750363153) (lf 3522863) (lf 16913031292))) (node (node (lf 792721505079361672) (lf 102816619585683) (lf 1876069) (lf 83572547584016)) (node (lf 32437673615371) (lf 136901614280857) (lf 132507057856689) (lf 786462)) (node (lf 1482915) (lf 106115557105825) (lf 14020088509751603462204) (lf 136351656640566)) (node (lf 4094042157) (lf 14832804051) (lf 3506497) (lf 16107044954)))) (node (node (node (node (lf 1597587) (lf 16644874360) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 53332287332377) (lf 3375457)) (node (lf 954862087519248530) (lf 12148170901) (lf 136904835915977) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 102816283967642) (lf 136905641320661) (lf 737315)) (node (lf 127005875298439) (lf 1026937276964864194) (lf 3211529) (lf 12885688384))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 68725987057755) (lf 3506539)) (node (lf 1253401) (lf 101717107957927) (lf 15839617194) (lf 133051108442136)) (node (lf 53328528793617) (lf 106115557187757) (lf 942183) (lf 102266258800686)) (node (lf 15637749927) (lf 7315497035) (lf 3195173) (lf 1876163))) (node (node (lf 11745239175) (lf 8855301943827363070096) (lf 53332555800657) (lf 3277175)) (node (lf 7969822190145161576584) (lf 94300641405253634983526424) (lf 132507057627309) (lf 133051376877596)) (node (lf 352291) (lf 9298023808194401697964) (lf 136905641107641) (lf 105565330604086)) (node (lf 129205167038635) (lf 63228026200147) (lf 3211577) (lf 1876054))) (node (node (lf 5570453523) (lf 6863008549520194945170) (lf 958565) (lf 95667175669776)) (node (lf 102814874558603) (lf 136901614182553) (lf 16175136944) (lf 16107044894)) (node (lf 1482925) (lf 106115221553312) (lf 139104597409980) (lf 13087752250)) (node (lf 11879686315) (lf 16443449557) (lf 3195205) (lf 827488))))) (node (node (node (node (node (lf 155655) (lf 16241279072) (lf 155655) (lf 155655)) (lf 15906250925) (lf 5973401623) (lf 3162443)) (node (lf 12013723795) (lf 1482805) (lf 1892455) (lf 13087408144)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 134706483585203) (lf 11678277678)) (node (lf 30239724216359) (lf 1859779) (lf 3187075) (lf 15369453626))) (node (node (node (lf 1368199) (lf 136354877866086) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 136903762026649) (lf 3514795)) (node (lf 47830836387863) (lf 16443220149) (lf 136904835670185) (lf 102264782405656)) (node (lf 157232310509590) (lf 68723839311931) (lf 139104933028053) (lf 15435874339)) (node (lf 3288670247) (lf 7047159881) (lf 3424537) (lf 131954281152576))) (node (node (lf 1269899) (lf 132504104607919) (lf 68725987057749) (lf 3285391)) (node (lf 119307280507029) (lf 101167352037526) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 53330676293661) (lf 103916399599773) (lf 712759) (lf 11677679662)) (node (lf 8560118009301034123400) (lf 7315496973) (lf 3162407) (lf 16107044931))) (node (node (lf 95667176423558) (lf 92487031301390908245950482) (lf 1585320401054597152) (lf 3219847)) (node (lf 32437673631771) (lf 106115288719513) (lf 9298240007367613317292) (lf 12214255646)) (node (lf 1466531) (lf 1581121) (lf 136904768684216) (lf 12214599734)) (node (lf 129205167022219) (lf 1744981) (lf 3506491) (lf 16643981398)))) (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 48934106603545) (lf 3211609)) (node (lf 14161436819) (lf 4094107701) (lf 15571148966) (lf 15369109520)) (node (lf 121506840682651) (lf 1414162721943142426) (lf 1099011914909499570) (lf 12483584058)) (node (lf 127005338443943) (lf 1745091) (lf 3326211) (lf 133053390143546))) (node (node (node (lf 84122371432583) (lf 136355146301546) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 1558296054712647754) (lf 3178857)) (node (lf 30238650327047) (lf 31339772698647) (lf 59930564976683) (lf 10201251864)) (node (lf 18144022470673) (lf 35738221977629) (lf 9150688575524852891828) (lf 16241279011)) (node (lf 3288670217) (lf 15638012041) (lf 3359007) (lf 704579))) (node (node (lf 112710479093899) (lf 132503030833297) (lf 68725987057693) (lf 3482023)) (node (lf 119307817394325) (lf 35737953558569) (lf 132507057873101) (lf 13087506460)) (node (lf 88521223381137) (lf 139101174472885) (lf 8121131065) (lf 126455514972206)) (node (lf 58827831894059) (lf 62128917192781) (lf 3408175) (lf 16643981379))) (node (node (lf 10035389090458612408328) (lf 102816485367955) (lf 8634112179769926238370) (lf 3506557)) (node (lf 50031738724379) (lf 136901614297241) (lf 1657386792527921200) (lf 1597470)) (node (lf 10773348927599370633250) (lf 1441187618913386528) (lf 1711436585663037500) (lf 128655075131446)) (node (lf 8633913990596238000266) (lf 7852466261) (lf 3375425) (lf 1876058)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 166029477404710) (lf 48934106505241) (lf 3490139)) (node (lf 99516339626131) (lf 7852171285) (lf 136905372803303) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 103366643826858) (lf 68727329415221) (lf 1597603)) (node (lf 100617059360903) (lf 1745101) (lf 3514795) (lf 13087801408))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 1810525) (lf 3359083)) (node (lf 100615582834823) (lf 3691405335) (lf 130307900334251) (lf 126454038577176)) (node (lf 35736342749209) (lf 68723839311901) (lf 991335) (lf 16912449571)) (node (lf 11879653543) (lf 1679437) (lf 3490079) (lf 786499))) (node (node (lf 918828891648401546) (lf 132504104607889) (lf 121510263619740) (lf 3309941)) (node (lf 7969714099905612644488) (lf 66524816023605) (lf 130307900154029) (lf 15369207836)) (node (lf 88521156264080) (lf 139100905971869) (lf 66527500640313) (lf 136351119769646)) (node (lf 96218878664843) (lf 62128917192721) (lf 3162419) (lf 737366))) (node (node (lf 3422724115) (lf 133603213631667) (lf 827491) (lf 85771570872336)) (node (lf 50029859659787) (lf 106115288604825) (lf 16175169768) (lf 1875998)) (node (lf 1417385) (lf 106115490054320) (lf 139104664527069) (lf 138550679928886)) (node (lf 4094009357) (lf 16443416787) (lf 3522881) (lf 16241279066)))) (node (node (node (node (lf 873787397950750854) (lf 16912449637) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879702695) (lf 66526963769417) (lf 3408225)) (node (lf 1237015) (lf 16443154611) (lf 136904835915945) (lf 10200793112)) (node (lf 8117414155484147122316) (lf 1548349) (lf 136905641320629) (lf 1335386)) (node (lf 6715398561535624495238) (lf 1646665) (lf 3244301) (lf 12885729344))) (node (node (lf 5033385995) (lf 106114751783081) (lf 53332555816989) (lf 3539307)) (node (lf 48929945346069) (lf 101717107957911) (lf 15772434602) (lf 136349643374616)) (node (lf 53330676293663) (lf 106115557187741) (lf 942167) (lf 105564793733166)) (node (lf 12416589993) (lf 6241787981) (lf 3227941) (lf 15435874371))) (node (node (lf 1187975) (lf 1466419) (lf 53332555735073) (lf 3424633)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 139104127393965) (lf 136349911810076)) (node (lf 417827) (lf 9298023808194401697948) (lf 136904835801273) (lf 12214362166)) (node (lf 129204227498123) (lf 63228026216531) (lf 3309881) (lf 15435874390))) (node (node (lf 10134659219) (lf 8929061901273753084066) (lf 1876195) (lf 100065222246416)) (node (lf 85772310036618) (lf 7084382990303170461848) (lf 1990771) (lf 16241279006)) (node (lf 1876141) (lf 614467) (lf 139104597278908) (lf 12482953274)) (node (lf 12684992683) (lf 14564368533) (lf 3227973) (lf 1876064))))) (node (node (node (node (node (lf 548871) (lf 16643981408) (lf 548871) (lf 548871)) (lf 15906349229) (lf 5839151127) (lf 3244363)) (node (lf 14161207443) (lf 3825639475) (lf 128108608643239) (lf 9664380944)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 134156727894226) (lf 12214255651)) (node (lf 30239724199943) (lf 696393) (lf 3195139) (lf 126456320278586))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 136903761928345) (lf 3539297)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 8855486620552901755048) (lf 105563317338136)) (node (lf 157232243359766) (lf 68723570860085) (lf 139104933028021) (lf 15436374118)) (node (lf 3825541159) (lf 5973286921) (lf 3375389) (lf 133053792796736))) (node (node (lf 1400971) (lf 132503030849681) (lf 53332555767837) (lf 3375473)) (node (lf 88520954929289) (lf 100617260679318) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 53328528744465) (lf 139100906021037) (lf 13798705061769037660214) (lf 11677728814)) (node (lf 1400875) (lf 15906611405) (lf 3211559) (lf 16107724912))) (node (node (lf 1187857) (lf 102816619602099) (lf 1859683) (lf 3375485)) (node (lf 50029859676187) (lf 136902151184567) (lf 1974385) (lf 12482723870)) (node (lf 1859747) (lf 35738222010417) (lf 2072701) (lf 12214640694)) (node (lf 6862972516324592599178) (lf 5973385299) (lf 3522875) (lf 16912449622)))) (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 53332287348809) (lf 3293529)) (node (lf 15944596496403) (lf 3825639445) (lf 15503999142) (lf 126453501706256)) (node (lf 121508719730843) (lf 103916399648939) (lf 133605831098546) (lf 12885426211)) (node (lf 100616656707719) (lf 1679561) (lf 3350935) (lf 136351925076026))) (node (node (node (lf 92919001391241) (lf 138554169589866) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 1558296054712647706) (lf 3211625)) (node (lf 47830836371463) (lf 3825655847) (lf 1630362445917470794) (lf 10201284632)) (node (lf 35736342749213) (lf 68723839311925) (lf 9298262528114529304756) (lf 16241680498)) (node (lf 7046832169) (lf 127557845983368) (lf 3408159) (lf 1597526))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 139103053717661) (lf 3506545)) (node (lf 101715631349897) (lf 35737953558553) (lf 132507057873069) (lf 10469687324)) (node (lf 106113677893785) (lf 106115557073053) (lf 8121032793) (lf 128654538260526)) (node (lf 58827026554891) (lf 53331750395921) (lf 3457327) (lf 16644595832))) (node (node (lf 11879587985) (lf 133603213615283) (lf 8929260084949279064226) (lf 3539325)) (node (lf 32437673615379) (lf 106115288703129) (lf 1657386792527724592) (lf 704542)) (node (lf 1384611) (lf 1441187618644951072) (lf 1711436585662906428) (lf 131953610063926)) (node (lf 1417261) (lf 7852433429) (lf 3408193) (lf 15435874394)))) (node (node (node (node (lf 1597579) (lf 16242221170) (lf 1597579) (lf 1597579)) (lf 166029410254886) (lf 66526426882073) (lf 3539291)) (node (lf 99516339658901) (lf 12416622771) (lf 132506789404873) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 103366643826842) (lf 112434528969722038816768052) (lf 704547)) (node (lf 127005875364007) (lf 1876173) (lf 3547567) (lf 12885606464))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 106114751783085) (lf 53332555817045) (lf 3391851)) (node (lf 83573018345606) (lf 3691307031) (lf 15839617250) (lf 128653061865496)) (node (lf 53328528793625) (lf 95509714816837451367415836) (lf 991319) (lf 16912769148)) (node (lf 12416524455) (lf 5436448843) (lf 3522847) (lf 1597536))) (node (node (lf 11745239179) (lf 7084346957107568115856) (lf 138553297895580) (lf 3342709)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 139104396091597) (lf 126454307012636)) (node (lf 105563922071696) (lf 139100905906333) (lf 13872496542763149099064) (lf 138550143057966)) (node (lf 129204361732267) (lf 12396716465226405969936) (lf 3326259) (lf 786518))) (node (node (lf 1812127763) (lf 133602945163411) (lf 860261) (lf 9663922192)) (node (lf 50031738740763) (lf 136902151184553) (lf 132506990739632) (lf 15435874334)) (node (lf 1482921) (lf 106115490054304) (lf 139104664527037) (lf 105565599039546)) (node (lf 7315365933) (lf 14295916693) (lf 3547567) (lf 16643981402)))) (node (node (node (node (lf 2617434119) (lf 16913309820) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 53332287234073) (lf 3440993)) (node (lf 17044108140563) (lf 12685090997) (lf 136905372803273) (lf 10939990040)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 139104664576213) (lf 786467)) (node (lf 8486285992611741450374) (lf 5973352521) (lf 3457297) (lf 15369502784))) (node (node (lf 5033517067) (lf 97318524493969) (lf 68725718605909) (lf 3244397)) (node (lf 48932092846103) (lf 100617327796375) (lf 1941613) (lf 138548666662936)) (node (lf 35736342732825) (lf 139101174472891) (lf 942135) (lf 11677491246)) (node (lf 15637815465) (lf 7315529805) (lf 3260709) (lf 15436636262))) (node (node (lf 1433745) (lf 32439284441139) (lf 1585320401323098192) (lf 3449251)) (node (lf 1269787) (lf 101717107974297) (lf 9298240007368016167116) (lf 138548935098396)) (node (lf 811043) (lf 9298023808194401632412) (lf 136905574121688) (lf 13087719478)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 3359035) (lf 15704342614))) (node (node (lf 10403094675) (lf 8929043885775664726162) (lf 1908965) (lf 102264245534736)) (node (lf 102264984453258) (lf 9150418326558640242840) (lf 7852679267) (lf 16643981342)) (node (lf 1876149) (lf 680003) (lf 139104060407996) (lf 12482986042)) (node (lf 11611234445) (lf 16443482325) (lf 3260741) (lf 15435874400))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 1777753) (lf 3211601)) (node (lf 12013756563) (lf 4094074931) (lf 15571149026) (lf 9664413712)) (node (lf 85837127663781805736230924) (lf 1414163272303001626) (lf 134156727894194) (lf 12215148598)) (node (lf 88859811120682653817520134) (lf 11953940565911115726914) (lf 3227907) (lf 128655343566906))) (node (node (node (lf 40134926082057) (lf 131957099724906) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622097) (lf 119311240331416) (lf 3162467)) (node (lf 30238650327059) (lf 1499191) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 1318945) (lf 68723570860077) (lf 136905641074869) (lf 16107044899)) (node (lf 7046766631) (lf 15638143177) (lf 3391773) (lf 136352327729216))) (node (node (lf 11476885643) (lf 106114751766673) (lf 68725987057741) (lf 3408241)) (node (lf 119307817394327) (lf 1515577) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 53330676293657) (lf 139100906021021) (lf 2039929) (lf 11677769774)) (node (lf 32438747504683) (lf 15906480269) (lf 3244331) (lf 16241279043))) (node (node (lf 10035244966473436856328) (lf 100617462112403) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 32437539397651) (lf 101717107875993) (lf 62129722499121) (lf 12885426206)) (node (lf 434217) (lf 1441187618913452080) (lf 68726792364093) (lf 15369420854)) (node (lf 8633913991695816810658) (lf 7852433491) (lf 3277117) (lf 786522)))) (node (node (node (node (lf 1597575) (lf 16107044965) (lf 1597575) (lf 1597575)) (lf 1360113478899417126) (lf 66526963769431) (lf 3359067)) (node (lf 86321931657363) (lf 7852204085) (lf 1908841) (lf 128652524994576)) (node (lf 121506840682645) (lf 103916399583387) (lf 2007157) (lf 12886237248)) (node (lf 127005875314855) (lf 1745097) (lf 3449251) (lf 138550948364346))) (node (node (node (lf 110511187435657) (lf 133057014022256) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 1558296054712582170) (lf 3309929)) (node (lf 47832447049751) (lf 3825655831) (lf 1630362445917470762) (lf 10201333784)) (node (lf 53328528793629) (lf 35738221912093) (lf 9298276040562678857908) (lf 16643981347)) (node (lf 3825541129) (lf 12175256454401242972170) (lf 3440927) (lf 737347))) (node (node (lf 112710479126669) (lf 132504104607913) (lf 139103053652125) (lf 3539313)) (node (lf 119309428072601) (lf 66524816023607) (lf 139104127639757) (lf 10469720092)) (node (lf 106113677893777) (lf 139101174472877) (lf 8121032761) (lf 131953073193006)) (node (lf 90068884532266470469812234) (lf 62128917192777) (lf 3506479) (lf 16912449603))) (node (node (lf 97317584773257) (lf 133602810945683) (lf 8929278099347788546210) (lf 3383707)) (node (lf 50029859659795) (lf 136902151184565) (lf 1657386792259289136) (lf 737310)) (node (lf 1417379) (lf 106115557171377) (lf 1711436585126035516) (lf 133053121708086)) (node (lf 4094009387) (lf 14564368595) (lf 3473729) (lf 15704342618)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 66526963769429) (lf 3318163)) (node (lf 117108525703317) (lf 12685058227) (lf 132506789404841) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 139104933028083) (lf 1335382)) (node (lf 127005338427527) (lf 1876181) (lf 3383707) (lf 12885639232))) (node (node (node (lf 2885787659) (lf 138554706460786) (lf 2885787659) (lf 2885787659)) (lf 97318524526737) (lf 53332555817037) (lf 3457387)) (node (lf 100065692762246) (lf 11437233557518980268054) (lf 129758144512170) (lf 131951596797976)) (node (lf 35736342749201) (lf 106115557187765) (lf 991287) (lf 100067235512366)) (node (lf 11342766217) (lf 6241755211) (lf 3178789) (lf 1876035))) (node (node (lf 1187979) (lf 8855234388183685070992) (lf 138553297830044) (lf 3252619)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 139104396091565) (lf 131951865233436)) (node (lf 319523) (lf 7084401006900703232156) (lf 136905641238713) (lf 102266795671606)) (node (lf 102815948431499) (lf 1728595) (lf 3424567) (lf 827478))) (node (node (lf 3422773267) (lf 133603213598867) (lf 893029) (lf 10939924496)) (node (lf 102814874558611) (lf 136902151184537) (lf 16175169712) (lf 15704342558)) (node (lf 1876137) (lf 106115489988768) (lf 139104597410012) (lf 12482797626)) (node (lf 7315234829) (lf 14832836821) (lf 3178821) (lf 16912449626)))) (node (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 66526963769369) (lf 3473761)) (node (lf 17044108140551) (lf 12416622741) (lf 136905372803241) (lf 95667712540696)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 139104664576181) (lf 1335392)) (node (lf 8486322021408760414342) (lf 7047094345) (lf 3490065) (lf 126456722931776))) (node (node (lf 10403029131) (lf 132503030849705) (lf 68725718605901) (lf 3309933)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 68727060930667) (lf 10469228572)) (node (lf 53328528777241) (lf 103916399665309) (lf 843863) (lf 13087653934)) (node (lf 15637881001) (lf 5436448781) (lf 3309861) (lf 15704342595))) (node (node (lf 1433739) (lf 32439284424723) (lf 1585320401323098144) (lf 3539321)) (node (lf 17044376608787) (lf 136901614297269) (lf 8855504637150434525356) (lf 1335326)) (node (lf 1368227) (lf 9298010295745849426076) (lf 136905574121656) (lf 12214517814)) (node (lf 129205167055019) (lf 116562394103954) (lf 3391803) (lf 16107044950))) (node (node (lf 12013707411) (lf 8929061900174174208146) (lf 1941733) (lf 105562780467216)) (node (lf 1286173) (lf 9150449853405299277976) (lf 64329148424243) (lf 16912449566)) (node (lf 1026919682631073954) (lf 811075) (lf 1139544861982818492) (lf 12483035194)) (node (lf 15906218155) (lf 16443416725) (lf 3293509) (lf 15704342624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ee344822b0e89 0x1cea262c4770989 0x19fa41ec22b0466 0x20f641e86790452) (w 0x17ac41fc66f0b55 0x210e33785ea9083 0x20c4400841f0d6d 0x211e07a811e908b)) (q (w 0x1fd437e878d0276 0x212e02280629093 0xdb42f9c5950be5 0xdb42c985f0909b) (w 0x37418a484f8b66 0x196e32e865a90a3 0x1722429c469090d 0x4ec23148558cde))) (q (q (w 0x216641f861890af 0x19bc2ee485b8246 0x1a3242ec6190bbb 0x19d242fc81f07a6) (w 0xb02430c6f907a6 0x1722431c2c5036a 0x6e425348439086 0x16d62ca85b490cb)) (q (w 0xc5a2cfc6230b3d 0x84406e8867838a 0x165c2d585c90242 0x2cc0c982c28b57) (w 0x21ae114836c90d3 0x21b62e6864b0b61 0xb02437c0b10581 0xe0c25a48718136)))) (q (q (q (w 0xf4c0a2846290e7 0x14cc29a87da90eb 0x208c29f87e290ef 0x3d4090487990ee) (w 0x1d0243ec13b10f7 0x1dc243fc7530a6a 0x1d7a440c5350a86 0x220e44087e30a6e)) (q (w 0x1b94442c1cb0421 0x4dc34448878dc2 0x154c27748898276 0x1864322836d08c6) (w 0x9dc00d45538bd6 0x19842e9488b82c6 0x174e0b582630b6e 0x14ba446c32306cd))) (q (q (w 0xc6c428488f8542 0x17ac2d883690242 0x17242e685970b22 0x4d405081228b2f) (w 0x214614a82788b93 0x22460fd81ff0af1 0xda418285dd0bd5 0x225609d83231127)) (q (w 0x122244bc4c909e5 0x145c2844899832a 0x227642081229137 0xcec3c7489f86d6) (w 0xbb40bf48a18f52 0xd441a387749147 0x19a430d48a19142 0x1c5c00d48a58cce))))) (q (q (q (q (w 0x188c31048a78f5a 0x1184455c5f11153 0x22be1278378915b 0x11822c7c58f0bad) (w 0x19a42f645d790b2 0x19bc30748b18cce 0x177a459c6190c1f 0x22de2d688b58cd2)) (q (w 0x1c6e3d8871b0035 0x22e63be80f701f2 0x22ee39a87d10035 0x1c3e3c9870f0035) (w 0x1c7e38f87b50035 0x1c2e3bc870b0035 0xdd41bc820106bd 0xe1c2c68600917b))) (q (q (w 0xbcc45148bf8b82 0x23060ca821e9147 0x84c2e6c5910b99 0x1c8400d48c38bde) (w 0xc1a462c3990e43 0x12042bb48c784b6 0x14d441c48c988fe 0x20405b48cb8fca)) (q (w 0x1e542a18758919b 0x1b8c2a186ec919f 0x1d74383801a91a3 0x17462ca85d08e0f) (w 0xd3c469c23506ed 0x1d7c16787e291ab 0x150c3b948d78f2a 0x236e0ca82c491b3)))) (q (q (q (w 0x1d8c3af840f0ee1 0x237e334866691bb 0x5fa2c9c5930b65 0x198c2dc45b38372) (w 0x2012470c16b0bb2 0x228a471c7d50a6a 0xce419e881d0e6a 0x239e11a817e91cb)) (q (w 0x1c5e3ec871702fd 0xc4a474c5f7070d 0x15e2475c16102c6 0x228c476c47f0902) (w 0x1cd40bf48a391d6 0xbcc4518735903a 0x14d43c648a385da 0x14d437e48eb8ef6))) (q (q (w 0x14dc37e48ef8dda 0x16342e048f18dc6 0x10c00d458d82d6 0x74418b8313010e) (w 0x23ce28b85608b83 0xc4a473c23b11cd 0x23d619c837303f2 0x158c240851b0b65)) (q (w 0x141a2d9c15f0ac2 0x23e623d88f78902 0x23ee18a80470625 0x1c7a47ec8ab06d5) (w 0x87a47fc74503ba 0x77c25c490183be 0x241629d87a49207 0x90c1b949078f2a)))))) (q (q (q (q (q (w 0x242e28b85069213 0x1842486c469096d 0x11a4286490f8cd2 0x244e28b855c9223) (w 0x24563ef84930fb5 0xafa48bc4d509ed 0xafa48cc15f02c6 0x24640ca88e7052e)) (q (w 0x206429a87d891cf 0x246e0ca848a9233 0x247619183210db9 0x247e36c83210f15) (w 0x48a490c3830919 0x238416c4923909e 0xc5a492c81711c3 0x24a60ee89278086))) (q (q (w 0x24ae381873f0035 0x1f9a14cc2990131 0x1412496c6d101ca 0x48a497c47b0902) (w 0x13ca498c21310da 0x57c0ce493389b2 0x14fc29c87e0833b 0xcdc1328312926b)) (q (w 0x11f4240855e926f 0x2c413882c09273 0x24f61d384f89277 0x1d4a49fc5910c91) (w 0x1f9a4a0c741081e 0x250e36888070882 0x12e21d6c4950759 0x18ca4a2c1fb040a)))) (q (q (q (w 0x72c18446338cde 0x5e417e466f8652 0x89c1b6494782e6 0x252e0df84f89293) (w 0x13824a6c8b106d1 0xa7418a44e188fe 0x19842c0494f852a 0x5ac00385b712a3)) (q (w 0x25561fd809892a7 0xdaa4abc3a90065 0x1a4acc2111086 0x191a2c0c5830b02) (w 0x143c2b5458391be 0x177c33485ca8c8f 0x256e1af83728bbf 0x25763c681cb0ea5))) (q (q (w 0x11b22cac5950bc9 0x1992236c16508f6 0x112c2b445e58bba 0x258602284ba92bf) (w 0x17ba4b1c2cf06d9 0x15da2c8c6490b22 0x192c31b46498992 0x18d24b2c5e10c6f)) (q (w 0xb841b946358cd2 0x25a625e857c92cf 0x13ca4b5c49509e5 0xff42be496d897a) (w 0x17dc330860892df 0x180e33086028c13 0xebe1c383af0bee 0x15ea4b8c33d0af5))))) (q (q (q (q (w 0x89c34849738a46 0x82c11489758e9e 0x25d641e897492ef 0x13b24bcc4bf0add) (w 0x5e412c497b897e 0x25f60b982fe84b3 0x14b24bfc3f10731 0x26062ae85630542)) (q (w 0x15724c1c29706ad 0xbea4c2c48f0a1e 0x6fc2524987852a 0x158a4c4c55d0ac2) (w 0x6d40ce498b837a 0x1aa434e801a931b 0xde414e83768d3b 0x1c4a885f68d53))) (q (q (w 0x5b400d4951870e 0xdd40dd82fc82db 0x9cc162498f86ee 0x264e247855e9323) (w 0x5aa4cac2730631 0xfe42bb48bf917e 0x1f4c07586cc932f 0x11ae23d846a9333)) (q (w 0x115a47ec8fd08bd 0x118a22ac4550726 0x188c326445787a6 0x266e1fe85048c9b) (w 0x26762ae81bf0ac1 0x47c4cfc85908bd 0x268e051811e9343 0xb024d2c2730a19)))) (q (q (q (w 0x19a42d649a784ce 0xc1c45b81209353 0xa74102817e9357 0x26b62b0899d0aee) (w 0x13d24d7c33306d1 0x12fc25649b1849e 0x26ce24984f8895b 0xdd24dac40308bd)) (q (w 0x26a430849b7829a 0x3d421788470c23 0xa6c15183129353 0x26ee42c84629373) (w 0x10ba4dec0e3023d 0x22cc22f49bf8872 0x193431049c1885a 0x193613985068c43))) (q (q (w 0x14640bf84cd094d 0x11a425d44cd8a42 0x78c29082789387 0x11a44e185050a1a) (w 0x1d2a4e2c0110e06 0x27164e287370a82 0x26524ddc9bb023d 0x125c24449c783c6)) (q (w 0x138c4e5c18f1393 0x76c290851d02fe 0x1c0c23489c30a0a 0x1d2a4e6c3930e92) (w 0x27463a089cf8a7e 0x1d024e2c9c5139a 0x7fc0f249cd8a86 0x274e28684bb1116))))))) (q (q (q (q (q (q (w 0x14643a985330e95 0x273439b82750a12 0x271400d89d308d2 0x1b0a3a9c7030e7e) (w 0xb9c16149c5868e 0xcec4db49cd831a 0x1806300838693a7 0x27224eac351136d)) (q (w 0x27260bf84e30322 0x27240b984cd090d 0x11a428285210a3a 0x1c0c3a989d10726) (w 0x140415f44cd8e92 0x2726458856e8ea7 0x275e191814706d2 0x47a4ecc8a50ad1))) (q (q (w 0x17cc4d749db90b2 0xca418349dd8c4a 0x2786203856293bf 0x117a4f1c8590241) (w 0x940ce49e5880e 0x121a4f3c2bf0582 0xa6c0bf852f0936 0x274423485050a1a)) (q (w 0x13341cc84cf09a6 0x133639f87490e06 0x47a4f4c2eb0d3d 0x19842fb49eb815e) (w 0x1cea2fbc3870c4e 0x189e093813b06ee 0xb024f6c2e1057d 0x6d42b149ef810a)))) (q (q (q (w 0x5fa4f8c49b0912 0xfcc28d839909a6 0x11a44f8856109a7 0x27d60c7848893e7) (w 0x9a428349f78936 0x26b42bd49f98a36 0x145c1cc83ef07e2 0x27a439b49ad899e)) (q (w 0x19e24f4c5430822 0x117c1e9812700e2 0x199c334861b08ba 0xe1a22ec4390ad2) (w 0x27c426945fb8bf6 0x133420389d108d2 0x199e38187490e7e 0x12240db81b308b9))) (q (q (w 0x134c1cc849b078e 0x11a425e850f07e6 0x13344d6875513a2 0x117638187490e7e) (w 0x138c269c1ff0975 0x141c04583df0726 0x1d3c4e8846908ba 0x1d2439f84cd135a)) (q (w 0x134c0bf445d8e06 0x27c44f98507052a 0x11a422e84070cce 0x1d2439f84cd13a2) (w 0x11763a187450e06 0x117424388650919 0x11764e884690e92 0x21fc269c4930ab9))))) (q (q (q (q (w 0x132c1cc83ef07e6 0x133439f874908ba 0x145c2bb445d93a2 0x199e0e284b8899b) (w 0x1292381c0f50615 0x143c2b648658372 0x146c1348508935b 0x27ee07a842e93e7)) (q (w 0x14ba2ffc5ff070d 0x27f6282850d0536 0x3d407289c50e71 0x18263048386938b) (w 0xc1a309c6230c25 0x277422f462390ba 0x27fe12d830493bb 0x13ca500c0dd0859))) (q (q (w 0x11a425a4a038926 0x281e22e89d1140b 0x28261608025057d 0x11b2505c2e50ac1) (w 0x1fc14c446d8706 0x11ae0b2846a8533 0x66a13fc16304fd 0xe041ef419b82be)) (q (w 0x14ae240852a87bf 0x11ba296c4810a59 0x58c13e446f82ca 0x7960b081e484fb) (w 0x7aa0f3c16103cd 0x5840f441eb82c2 0xf861c083e083d3 0xa020cfc15f033d)))) (q (q (q (w 0x1204294428182c6 0x9ee0b1827a8a53 0x223a13cc16304f1 0x1204297488f8902) (w 0x137e23f84de8a5f 0x129a252c47d0949 0x11fc27144a788fa 0x137623f84dc89c7)) (q (w 0x25d2428c16310a1 0xdec1d8497586c6 0x73e0ac81ce8763 0x1452248c4750921) (w 0x56c131451588f2 0x131e23b84c684c7 0xf72261c4770985 0x55c0c343dd86fa))) (q (q (w 0x5760ae8466830f 0x228a233c0b31399 0x56c2e948a391ca 0x23961b788e68ba7) (w 0x1702473c72f1249 0x4c442345c182de 0x16262c48006924b 0x1a2c5c58b000d)) (q (w 0x161c00345858b0a 0x161e2db816a800f 0x5aa2dbc5b902d5 0x16f40b545b98b76) (w 0x5ae2df816a8b77 0xe1a2dec5f9070d 0x19642a243878bfa 0x169e33485a68a8b)))))) (q (q (q (q (q (w 0x16722d1c65d0b45 0x17d42d4459d8c96 0x16fe33085c28b53 0x16da2c2c6630b09) (w 0x198c2de45b78cc6 0x1e32b80068b7b 0x17ea2dcc6570b71 0x190c2dd45c38cae)) (q (w 0xe1e32183868b77 0x16222fac6170c19 0x185c2ff45898c2e 0x17562f485d48bf3) (w 0x6a2c5c5e90b15 0x5c400d415f82be 0x5960b2801a82e3 0x6a0b0c1610035))) (q (q (w 0x5bc00d416382c6 0x17a636f801a82df 0x6a2fdc7250035 0x1ca400d45fd8e5a) (w 0x1836360801a8bff 0x6a30bc7310035 0x340bf401b8cee 0x4e009817e801b)) (q (w 0x5fa00bc01702fd 0xdfc0ae417f8e26 0x1ee4390415d88e6 0x11ae1c1846a8c87) (w 0x592237c47b08dd 0x1ee40bf41658706 0x17a637585e882ff 0x17f22fdc7bd0bf5)))) (q (q (q (w 0x1f142ff45fd8f92 0x1836365860c8bff 0x6a30bc7cd0c2d 0x22d4183401b8d06) (w 0x195e07589de8c97 0x1966009800d02c5 0x7a232ec0f51345 0x7ec0f44661808e)) (q (w 0x440448319062a 0x19a61af83748cc7 0xb0a33bc6110241 0x192c2d646838302) (w 0x1b0607289ea8c97 0x1432365c3f11335 0x13821f9c50707e6 0x1b7e27984f90406))) (q (q (w 0x1c4e2bd820509bd 0x48c05680a90b15 0x1c9628c84d28e43 0xdaa394c34d06ed) (w 0x2141ef472d9392 0x1ee604583de8e63 0x24aa4cdc5830ad5 0x27260098017001a)) (q (w 0x268a4e6c3d70a11 0x88439649df81ca 0x124c27984f9097a 0x27ae19e857c8e5b) (w 0x10b2506c50f0a09 0x13fc2164a0f8c22 0x138a508c56d0cae 0x57a509c4bb03fe))))) (q (q (q (q (w 0x96c4384a158046 0x130c2fc863e942f 0xdd410082568987 0xce41bb463f86f2) (w 0xa744e44a198492 0x15842bb857b09a2 0x286e3a48523133a 0x15da50ec0dd023d)) (q (w 0x287e29187138e26 0x2842510c50f0ac1 0x10b2508c44101d6 0x15f2511c0e50882) (w 0x1d244e44a258546 0x289e0a188fc9393 0xe621eec60907b9 0x15f4304c44d089e))) (q (q (w 0x265e1fb89969453 0x15a2515c14706d1 0xf5c2164a2d897e 0x28c61a8873a945f) (w 0x1ce2519c2ed1391 0x147c283486790ce 0x28de0c782c2946b 0x18c251cc24d1391)) (q (w 0x229422f4a3b8b1a 0x117a51fc56d147b 0x138a455c3691156 0x12ec22e81ff071a) (w 0x7a2520c469140a 0x289a521c319068a 0x175c08f4a278642 0x291e1d38896948b)))) (q (q (q (w 0x78c524c0f9062d 0x198e04586629497 0x12ec25a81d909c5 0xe3424a86de949b) (w 0x294613982be949f 0x1952507ca0f023d 0x94c1bc4a538b1a 0x295e172837294ab)) (q (w 0xdb252cc4070ac1 0x12741cc4a5b858e 0x297e24c848694bb 0xe6252dc5f314b5) (w 0x28e2530c4250846 0x26dc1bc834d0692 0xbdc1bc4a3985ee 0x299617b856294c7))) (q (q (w 0xdaa533c32306d1 0xb7c2af4a698646 0xd042bd4a6b8a4a 0x21c13e4a6d8a4a) (w 0xb12537c313062e 0x26142744a7184e2 0x237c30f893f0ad2 0xb7c2b049858c36)) (q (w 0xcfc132831494e7 0x13441aa857c94eb 0x29e6174856294ef 0x6ec2b14a7b8936) (w 0x29f6264849f09ea 0x29fe25281750a59 0x2a061a983551391 0x23f2541c4850585)))))))) (q (q (q (q (q (q (q (w 0x156c5414a858646 0x29ce28d8a729507 0xc4a4a6c94d0ad9 0x1ce4543c27303b2) (w 0x51c4a6831b0646 0xbac39d89c90d3e 0x2a2616382e505d2 0x1cdc2a088530e95)) (q (w 0x158c287851b1512 0x76c25d4a898aba 0xe9c42989d09517 0x2a36191872c93a3) (w 0x10ec2bd8a810d85 0x8142bd4a818866 0x14541c28490951f 0x2a46050811e870b))) (q (q (w 0x15822fbc5f702b9 0x9cc18a4a9385d6 0x146c1368508952b 0x2a6626b8578952f) (w 0x1ee628287b90a0d 0x279a54dc33906e5 0xca45084a9d84e6 0x2a7e0de84a49423)) (q (w 0x298201ec03d075d 0x7fc0f243af89aa 0x2a8e0d188be9543 0xec250dc3f11435) (w 0x12d2301c8e90c06 0x124c0ce48e988da 0x148c1cc4aa5893e 0x2aa62688578954f)))) (q (q (q (w 0x1c8250fca1f0731 0x13b2555c12101c2 0x14442b64aad8c42 0x2abe1c784528a23) (w 0x8c611682310b19 0x48a558c0dd0241 0x28c43614ab3815e 0x117622e8a049463)) (q (w 0x1d2a142c2850ba5 0xe12520c53f1482 0x7c42c686310caa 0xa4427484ed035a) (w 0xe161728374835b 0x18c62fc86530a29 0x18c2329c2f7136d 0x15a40d682910796))) (q (q (w 0x29043a684bf0ade 0x13ec380873d0e8e 0x187c49f87550e9e 0x145255ac61b11be) (w 0xfac3184a5394a6 0x146428242918522 0x15bc1488568956f 0x2ae6396873a8523)) (q (w 0x2aee1cc849d0dbd 0x272255ec99f10f5 0x29cc5448abb1266 0x1cdc249872514f6) (w 0x1cfc29f85430e96 0xe6239fc7550e92 0x1d262648a47132e 0x13e2426c84d0c49))))) (q (q (q (q (w 0x9dc18c49338376 0x1d4429d8740948f 0x2aee24984869513 0x12ba520ca410e81) (w 0x119406e80f510ce 0xf8c1f387b91382 0x143c0d683cf156a 0x237c2b785690636)) (q (w 0x186c29f8633127e 0x1d1c22f86190c3e 0x13ec3a187410e02 0x6b63aa874f097e) (w 0x19b4380c5b50245 0x27a42b0850f0ad2 0x1d543a784bf0806 0x29043a681ad080e))) (q (q (w 0x21fc37087410a8e 0x274422e874a835b 0x2aea22ec53f0e7e 0x714258474788d2) (w 0x9cc4d2831908ca 0x47c39c80dd0852 0x16d41eb8405108e 0x1cdc30c86330c4a)) (q (w 0xcec55c44298a86 0x1ce413983150636 0x288c06e80f50d86 0x1d2c39b84291382) (w 0x1864307853f0a86 0x11743a6875508be 0x1b843a18a89035a 0x1cfa22ec7450e82)))) (q (q (q (w 0x6b43a0845d080e 0x6b643f87451512 0xdd412682471465 0x4d434f81270c4e) (w 0x4ec39d81390cf2 0x1b0c51c887e88bb 0x4bc34f86790e76 0x49c09a81390276)) (q (w 0x6b63708745035a 0x14143dc83ef1435 0x14fc28b874b08d2 0x6b4544874110fe) (w 0x3d454a87388c4f 0x270439b80dd138a 0x10a622f84290a86 0x250428b89e90ac1))) (q (q (w 0x189c3a68429080e 0x2a243a186e10e82 0x1172214c745035a 0x10a409d812f1462) (w 0x6b63a286e1035a 0x122a214c1990919 0x10e43a1445d8332 0x189e0d687450eaa)) (q (w 0x158a33cc1b30915 0x157a34fc49b05f2 0x2a04361c49b05d2 0x21fc2a185170e6e) (w 0x6b43138a890e82 0x1d0c3a089cf0e8a 0x189e1c984de835b 0xf4c22b862109dd)))))) (q (q (q (q (q (w 0x1cde44583148c43 0xafa39cc0a30245 0x14942b0473f84b6 0xe641e284f28e87) (w 0x1d3617a85628e97 0xdca3a7c2030af1 0xfe429647558442 0x115a43fc55f10cf)) (q (w 0x157a4a0c3d3155a 0x50451f49c58546 0x3ac21649cf8896 0x27a6510856c93a3) (w 0x286e012808502bd 0x10ec3b983470d89 0x10e45424a218872 0x28ce0f084b89463))) (q (q (w 0x277251cc1c50421 0x112c47e49dd8896 0x12fc3b54a418666 0x2a160ef83189503) (w 0x29a2544c04702c1 0x162a456c439115a 0x15b2556c0ed01e2 0x2ad61968369051e)) (q (w 0x162607780f30b11 0xda255cc43b144d 0x1c1a168c31d05a2 0x2afe3b380170026) (w 0x2702560c2d70b19 0x3455f4ac38876 0xfe41f78504957f 0x2b1e1a38316958b)))) (q (q (q (w 0xf7a564c4691589 0xa5c2bd4acb87de 0x2b3e219845e959b 0x10aa568c3ef0e61) (w 0xc4a459c45f1166 0x1d9c55f4ad384da 0x2b561798378957f 0xbb41ba4ad7849a)) (q (w 0x1ca6123872895b3 0xdd256dc2770629 0xd2455f4add8692 0x1f408e4adf869a) (w 0x15c3834ae18232 0x11a45094ae380b6 0x146c2834a13940a 0x62c10f4ae584da))) (q (q (w 0xce419b8abe95cf 0xc5c043831295d3 0x2bb6011821e95d7 0x482577c20109ed) (w 0x50435f4af181ca 0x19bc2f2897895e7 0x60410945e58652 0x260453f898895eb)) (q (w 0x26262e88af49303 0x29fe041802102c5 0x58a57bc23909ed 0xa6c13c4af98106) (w 0x254a57dc50d0a0a 0x6541614afd83de 0x12340dc819a95ff 0x177c182419b890e))))) (q (q (q (q (w 0x12ec55084b48bbf 0x2c061d3848a9543 0x15e4581c3c508a5 0x112c2f24b058af6) (w 0x143c4cd84ea960f 0x266e2b18561091e 0x83a584c9391031 0x92454d48439086)) (q (w 0x1c2cd80489617 0x177e2ef8214800f 0xc52586c0230919 0x60439f4a439486) (w 0x165410783050e7f 0x14244014b0f8ba2 0x2c4e24984889623 0x2c5612e83250609))) (q (q (w 0x236074808d0205 0x1ee2074c49d09e5 0x2c665628b178a2e 0x196426883450af1) (w 0x1574428829508fa 0x22c58c8561133a 0x145c28385050702 0x2c6e56287b89633)) (q (w 0x1e6437381390cfd 0x2c7e225845e963b 0x2c863b085430fa5 0x196442881d90975) (w 0x11f44ce8561052a 0xe040458b1b0aba 0x1e92428c5070a0a 0x17f258dc6930482)))) (q (q (q (w 0x2c8e40a8013001a 0x1962592c23b046a 0x1c2a593c23b046a 0x2ca63c18013001a) (w 0x340b0815f043d 0x4a595c17f0026 0x1bcc0064b2d8de6 0x2cbc59685e8965f)) (q (w 0x87c0218a14965b 0x2ca600b8b28942b 0x2852597c17f02c1 0x5c5954b3195d6) (w 0x2cc659883169657 0x5c5964b3383a2 0xff42954b2d8de6 0x170259ac57d0af2))) (q (q (w 0x5c3874b3780c2 0x7440ee800d1673 0x4c59c4b3b8f3a 0xb1259cc79d001a) (w 0x223a59ec1930166 0xc5259fc50707e6 0x12325a0c31903f6 0x11a42444b4388d2)) (q (w 0x2d1e14e8312968b 0x2d260dd81b5043d 0xf7a5a5c34514dd 0x25bc2954b4d87e2) (w 0x2d3e26b8af692df 0x14a25a3c295168d 0x10ec36e452992de 0x10ec363496f8872))))))) (q (q (q (q (q (q (w 0x132427a4b518efe 0x1b3c22587f696a7 0x145c2bc4b5592de 0x3644aa80d096af) (w 0x2d661e284de92ab 0x2d6e2bd857903be 0x12ea5aec23b02fd 0x143c4e64b5f83be)) (q (w 0x250e5aa8942939b 0x12ba5b0c2f506f1 0x2242844b6388ca 0x12fc37b4adb95b6) (w 0x15e45ac857a96cb 0x107c0a2894096b3 0x2da653f82be96cf 0xe9c4324b6b8586))) (q (q (w 0x158a5b6c55f0ac2 0x14b41fc838f10ca 0x11c18a486596da 0x2dbe14d82a31372) (w 0x2dc60ff8203043d 0x23bc2a182eb0dc5 0x1140f54b738dda 0x2dde0b98b4916eb)) (q (w 0xdca5bcc02f01a5 0x28943244b7b867a 0x124c27a46498992 0x14941a08578944b) (w 0x51c426845e96fb 0xb1c177869b0dce 0x15742af840714c2 0x10cc29286f30dd6)))) (q (q (q (w 0x2e0624f893296ff 0x2e042af857309e5 0xbd45bd4b83893e 0x127c499855e970b) (w 0x2e2629d86ec970f 0x2e1c28b8b8b8df6 0x24ce4998562970f 0x1bb25c3cb871659)) (q (w 0x124c5c6c6f50a7e 0x2e4611084f6971f 0x1bc427c822116fd 0x2cb25bfc4f309aa) (w 0x2dfe5c78b7f1706 0x14942bd829d0abd 0x2dfe5c78b7f170e 0x14fc5c1c4930de9))) (q (q (w 0x15ea5c3c6ed11de 0x21541084b8f86a6 0x72c1b385eb1727 0x2e4e0e58b92972b) (w 0x1bba5cbc1cb095d 0xe9c4294b998872 0x2e7624d84889737 0x2e7e26584950731)) (q (w 0x2e7c253838d1425 0xfcc28d84a78a3e 0x66c59682690a0e 0x240f081db140a) (w 0x12340dc86f30dd6 0x17a20cdc85308d2 0x141c0f2808b032e 0x284e28d8ae50a0a))))) (q (q (q (q (w 0x9b42f4819703c9 0x2e7e28285070116 0x284c5cf8521094d 0x1bcc37581ff165a) (w 0x214c234848d0372 0x15f20cdca050336 0x66c25d44a78866 0x5e41ae419b88d2)) (q (w 0xb9454d435b86b6 0x148619c831686bb 0x2c22509c2e50ac5 0x1aba5cfc7fb081e) (w 0x201220ac40f082a 0x2e8620a86bb0822 0x2e8e3ea841f0d55 0x8ec5d2c2e106f1))) (q (q (w 0x140c045827e974f 0x2e8c3f145038536 0xa6c15f4ba19742 0x1ffc20886b49753) (w 0x1ae420888029757 0x8d41a78372975b 0x2ec6022821e975f 0x9fa5d9c4110dd9)) (q (w 0x2ed616182bf0106 0x2cb25dbc20509ed 0x14a5dcc34d0692 0x15f401f8053878e) (w 0x2cb201fc117023a 0x2e0a08ec24f0492 0x2e0e37188f10a82 0x2eee17a82ef1659)))) (q (q (q (w 0x13e25dec19b0df5 0x4a45484bbf893e 0x101c2b18ba09523 0x11ac0c58b2a9783) (w 0x109c2ae4bc388f6 0x12045e2c39708fa 0x140c34bc78722 0x18ac31685bf0b7a)) (q (w 0x1623a81a70922 0x16fe17b833b06e9 0x222433a81490de1 0x93c1248abe8293) (w 0x149e29383988c57 0x2984178809501b5 0xe341c984269113 0x11be1c1846e9793))) (q (q (w 0x2c7250dc3811435 0x10545d14b1d8292 0x16fe0a685be882b 0x277a32cc0170cb1) (w 0x24bc4fe49df8252 0xf761be83dc93fb 0x180a318c4790c61 0x24e45b6460386f6)) (q (w 0x29060a18a4096db 0x1962444c17d1111 0x9dc56d465982fe 0x201c09786dc95b7) (w 0x2ca63c18b289747 0x2f2e1f9852f0a0d 0x117a4a3c94706e5 0x7fc0f54bcd9152)))))) (q (q (q (q (q (w 0xdca5e7c21f1762 0x2f4e5958bd185b6 0x2f5600a80190e1d 0x272617082db1391) (w 0x13d623e847f09e9 0x2db25ebc0210585 0x74c0b74bd9832a 0x2f5413482751672)) (q (w 0x2f5625f84ae83a7 0x246a5edcbd90585 0x1b2c3dc4bdd891e 0x28ee51d849097bf) (w 0xafa5f0c267057d 0x2f6415f4be384d2 0x185a5f2c2690a36 0x20640068013002e))) (q (q (w 0x2fa625f894097cf 0x200c5f5c53b0fa9 0x2fbe26b84f697db 0x2d25f8c08101f5) (w 0x42c0a94bf38042 0x2fde02e815297eb 0x2fe619c83371655 0xc521aec24906b9)) (q (w 0x198418a4bfb8102 0xcdc0bc89370cc3 0xafc01280b497fb 0x259e127896697ff) (w 0x2cfa600c4c909ed 0x135c2be4c0384e6 0x2f2c0c7846a980b 0x2a62603c27314a2)))) (q (q (q (w 0xc4a604c4d70a52 0x5c0b24c0b83fe 0x303623d800d0026 0x57a607c2650cb1) (w 0x8d454d4c11802e 0x305611d83729827 0x77c5984c1785ea 0xe0c1c48a4c9833)) (q (w 0x306e044850c949b 0x2cb260ec3d308c1 0xde419c8337049a 0x10c18c4c1f86ea) (w 0x50460f86749843 0x5060a186e7024e 0x307e49d88690bd1 0xc5a4f4c8df13d1))) (q (q (w 0x25ea611cc0f0686 0xc622c1c9790b06 0x9346074c239846 0x1240834c25848e) (w 0x41e13983128093 0xc42613c14f06ed 0x20418c4c2981ee 0x941604c2b8582)) (q (w 0xb02616c27314a2 0x30be012818d181e 0xc4a618c2310c01 0x189c2954c338636) (w 0x14ae1508b59166a 0x189e29183f70ac1 0x35a61ac04301f5 0x8c5eb4c378166))))) (q (q (q (q (w 0x9cc132852c9873 0x24a41008bb09877 0x30ae1388c2a9253 0x19d261ec0810581) (w 0x65415f4c3f8456 0xb0c0c78c0e9883 0x31c05a4c438582 0x2cb40c78b8c988b)) (q (w 0x15b2623c339066e 0x19944e6c42d139a 0x22942884c498c26 0x311c15f48a588be) (w 0xce419b8b2d05c2 0x312e43f8a12988f 0x21fc53d4c4d893e 0x1bf429c86f50936))) (q (q (w 0x21fe37d82e10a62 0x2cb2627c49709f1 0x9cc19c833710fe 0x13e243fcc47067a) (w 0x2cb4127887f1706 0x1b8a5c1c339066e 0x1bd443f8c478a82 0x314e0cd86f698a3)) (q (w 0x126c0a089e50ac5 0x19ac45488f105ea 0x112c0cd86f712f2 0x50429e86fa8283) (w 0x1bc45c186f918a2 0x1bfc19d86bf0636 0xce419b8b2d067a 0x158a0a0c87f0dc6)))) (q (q (q (w 0x157a43fc55f10ce 0x2d2460648f185ea 0xbbc60649e5968e 0x3032478c55f11e2) (w 0xd9a5c1c2df05d2 0x5c34e4c519186 0x1ac400686b10026 0x198e33185088d3b)) (q (w 0x6bc1d28409117d 0x215c23083c103e6 0x1a4035836b06da 0x20fc2ce85eb0c32) (w 0x624161406b8b62 0x74457541f385ce 0x5c0068160874b 0x167612783728783))) (q (q (w 0xe6262acbef02fd 0x14942918c55122e 0x15e4278855e922f 0x21ec07186ce89e3) (w 0x13c41b94c558242 0x14f415f862a89e3 0x2c8c124817f02be 0x196400b8013001a)) (q (w 0x13c424085170a4a 0x13c61b982490b3a 0x2c8a2cec5d11109 0x303432c890b0a7a) (w 0xd3c2a38b09002e 0x2afa315c4f10696 0x340af862b057e 0x2c240098659002e))))))))) (q (q (q (q (q (q (q (q (w 0xd2c1a7817f0a8e 0x15d44d8462b89e2 0x18ac278849f0abe 0x18ae28b855e89e3) (w 0x26c624f824f09f1 0x17f4172853d157d 0x242c0098017001a 0x135c606847f0cb2)) (q (w 0x315e27882f505de 0x17ea62cc33d0625 0xbd41728abf0a82 0x2afa62dc4f105de) (w 0xbbc17a82e50a82 0x316c006880b09e2 0x316e27882f505de 0x316c00985411015))) (q (q (w 0xbbc17a82e5157e 0xe445e24c5b89e2 0x316c00b848105ee 0x2aec27882ef05ea) (w 0x13c417782f5181a 0x13d627a8b2a8723 0x315c1c8824909ed 0x2f162a088208723)) (q (w 0x28605780a10d55 0x4c00b800d0e3d 0x3ac07a86be98af 0x317607286c698b7) (w 0x1dea62fc023033d 0x318635186e50146 0x28435080a30ebd 0x4c409a86888143)))) (q (q (q (w 0x844436887a98c7 0x319e009801a98cb 0x17ea62bc7fb18ad 0x202c0098017001a) (w 0x31ae1a5837498d3 0x3192591c0171645 0x1a4c37d81cb0272 0x6407e4c6d9052)) (q (w 0x38c5484c6f802a 0x31ce0e2820e98e3 0xda263ac22906d5 0xb0a63bc2cd0266) (w 0xf1c2714c2f985e 0x31ee17282be98f3 0x57a3a6c49b0e99 0x941518b6f17f6))) (q (q (w 0xa6c15082bf0582 0x14ec28d880298fb 0x114263fc7d511c6 0x320608b8113009e) (w 0x1952641c2271245 0xa2413185150baa 0x14f42a187e084c7 0x117c2878a588bab)) (q (w 0x11f42ae46558ada 0x20f43d14a598902 0x12fc5cb497792ee 0x321e1208376990b) (w 0xc4c644c2b9043d 0xe041c589fc9917 0x9cc28449fd8706 0x323e1238376991b))))) (q (q (q (q (w 0xda24bec17912f9 0x14d43e94c91913a 0x48264ac0f51927 0x32662f58c97907e) (w 0x32760998c9b86d2 0x21dc24781b50915 0x143c150855505fe 0x151c16384330af6)) (q (w 0x16d40904c9f86c6 0x4cc4f1845e9943 0x327c650865e93c7 0xc6c19187e513c6) (w 0x1f5464e81330172 0xb1c64a80b9082a 0x6545b8465f8a6a 0xc741698b9493c7))) (q (q (w 0x31960e58c6496e3 0x1c5a64ac4430bf1 0x18c264ec237047a 0xda42238443051e) (w 0x327e25f89790ad6 0x328e22384430c01 0x3252652c4390fa5 0x2cc1614c95888e)) (q (w 0x8c43144ca78332 0x32ae0d88a3a9953 0xc52656c1950919 0xf3c2fb426b84d6) (w 0x25ec223844309fa 0x237c49f89790ad6 0x13f61b585ed0bde 0xf3c27483a308c5)))) (q (q (q (w 0x13a625f84fc8747 0x21ac18f831d1581 0x308227ec22906d6 0x3dc45345f783ba) (w 0x308604d811e9583 0x1f6a657c05d0d09 0x32c62a085d508d2 0x21e429884690fc1)) (q (w 0x15342314cb38fc6 0x17c449f88a909de 0x10e4230454d8bde 0x19ac2a88bcc996b) (w 0x22aa4a6c56d129a 0x152e4a6854b0a92 0x1f4a078c0f10b01 0x253618488ab81ea))) (q (q (w 0x141a65bc4930abd 0x32e63ee875f1962 0x11a45cec18b1739 0x32f62a087da9977) (w 0x220c28d87171976 0x1f740ea875f1972 0x1c5a65cc75f0baa 0x38c3664cbf9976)) (q (w 0x1f7c48a84f89983 0x1c5a662c4831987 0x293c1f7842705e2 0x32dc269823f0472) (w 0x327a527c7df198a 0x22a432286650746 0x18ec31c86330be6 0x293c64fc4bf095e)))))) (q (q (q (q (q (w 0x7142b287ab0276 0x220c29b87d50952 0x141c284846508d6 0x1bb43ca83230ebe) (w 0x13ec3bd8cb90952 0x8fc11c8716949f 0x33263ef8cc5198f 0xaa40ae8ca91119)) (q (w 0x18cc1828b15095e 0x19b433285f30b2a 0x1f6c66484bf0ad6 0x143c44185410a36) (w 0x1d7c38a87d7149e 0x32e40e287950646 0x1d7c2ea84fb0ef6 0x132e26584b8911b))) (q (q (w 0x1d7c527ccb10975 0x32943964b158fba 0x32e62ea875e9953 0x1a12664c13b0fa9) (w 0x32f43af4ccb8466 0x32a609d8ca8997b 0x111c22184390079 0x25e42568c9f0746)) (q (w 0x1eac65487df097e 0xf609d84fb0fae 0x119425f86470a0d 0x22a4654803d0fbe) (w 0x17c431988df127e 0x14dc2f585ed0bde 0x1f5409d83691106 0xf637683230ebe)))) (q (q (q (w 0x4ec02e8ccb113d 0x1f541578ca90fbe 0x32f401e88d70646 0x2c5437687950ebe) (w 0x1dec3af888d0baa 0x14341f983de807b 0x26dc17b8b3e895b 0x18542da88470142)) (q (w 0x159428683d7085a 0xe74318464781ea 0x9741da888d87ca 0x10b42b6846108be) (w 0x237c30c8307137e 0x16b441f88b5121e 0x1774624425d8872 0x211c15983070bc6))) (q (q (w 0x13ec21c853704ba 0x243c4e6425d81ea 0xd3438b42b391be 0x1d7c12e87d4939b) (w 0x97c185425d8f56 0xa443ee83dd0956 0xed41ce8cb107ca 0x1184323842d08be)) (q (w 0x1f5c3d58439137e 0x1d7c29b80f509f6 0x237c48788b50faa 0x21ec41f86190b5a) (w 0x97418d83290d9a 0x1c5a12ec6ed0fa6 0xddc1bc834d05e6 0xd2417689b68957))))) (q (q (q (q (w 0x12ae0a684ab0c8f 0x1dea4dfcb7515cd 0x21ea12ec03d04ba 0x3d418385e30b26) (w 0x8ec11a871695cf 0x2732255c4ab0c8e 0x97465c49cd8692 0x1b3425586aa84bb)) (q (w 0x49258ac12f026a 0x31261848b3f916e 0x1bb412e8b150fa9 0xbbc2b0403d807a) (w 0xf4c65a425d8a36 0x2b9e57387d2993f 0x1e54191803d04b6 0x33243ca4ca98ef6))) (q (q (w 0x31da654c6ed1952 0x1d7c35580a1113a 0x17ac1578368996b 0x178c2ee8593108e) (w 0x1bb43e980f5060e 0xca407189aa9997 0x309e1208c269357 0xde44e682f51105)) (q (w 0x3336120814f06ee 0xf4c3ef82431365 0x3d421c8a44999f 0x1f6c66787d319a3) (w 0x333434288830a82 0x1b3425580a10ebe 0xf412d8b151356 0x1f543768ca90ef6)))) (q (q (q (w 0xa5c14a8908807b 0xd4c1aa8716852b 0x18ac24f87de9953 0xdac16388d70466) (w 0x325a666c79506d2 0x1f8a64bc5eb1156 0x6ec3158ccf8a6e 0x334e3f28ca9037a)) (q (w 0x25415282f1199d 0x8e411f87170a3e 0x118425e84a699ab 0x17c449f88a909da) (w 0xf1453044a78bde 0x145c2b08b570af6 0x129c1b682c711ae 0x33543ef8cd787a6))) (q (q (w 0x1eb43ec822119a6 0x1e5401e87e50ebe 0x3356266888299a7 0x13245e78bc30a0d) (w 0xf43f28cd50aea 0x12f42668cce99b3 0x1f7c11983d309da 0x33342f7893f19b2)) (q (w 0xd4c1aa81111952 0xf43f2875f0636 0x128427c4ccd8f2a 0x147c26a83990e2e) (w 0x1f642bd857d0a3a 0x128601e87e50f5a 0xa940cf80cd0759 0x1cc406b40cd82ea))))))) (q (q (q (q (q (q (w 0x2f0c0188b770a16 0x2f3c01180cd0e2e 0x24f427b85730992 0x12842268609021e) (w 0x1f943d687d917de 0x1a146698ccd007a 0x335a018c7d50296 0x333401887df0466)) (q (w 0x52c3ea868519a6 0x1f943ca87ad0fb2 0x28bc2844031807a 0x43e1e987d4819b) (w 0x6f40dd862b1105 0x334c3ea419f9952 0x13b2122c2450d0a 0x1a1449f810f821e))) (q (q (w 0x1c5c1b6823d0bde 0x147c25e820311ae 0x8842bd857d0a2e 0x222438b44a18f2a) (w 0x1f8c11b823d005e 0x1f5466985370d0a 0x1f7c2508609089e 0x1eb43ec819f048a)) (q (w 0x67e01e87e50ebe 0x91601e8cd50fc9 0x29840dc84cf179d 0x128617c899d0c56) (w 0x1f6412285751106 0xf43f28ca90f5a 0xf72018c031033e 0x117c23083e5076a)))) (q (q (q (w 0x1854312842d13f6 0x3d46658ca104be 0x18243e9839b0faa 0x1f5c18d80310866) (w 0x1d7c3bd87ad0fb2 0x1bb427d803d0fca 0x125427c40318f2a 0x91628b8882833f)) (q (w 0x12563f2825f8af6 0xf2c618450b807a 0x2f0e5ab8882945f 0x332618c4170c01) (w 0x21ec066c5ad121e 0x2f0c2b98ccb81ea 0xc428584330fa6 0x1bb401e87e50ef6))) (q (q (w 0xc8464c836a8063 0x1bb4110877b01c6 0x142e3ca80310d9a 0x12942348485179d) (w 0x18ac2508561074e 0x220c1ab890b05e2 0x1eb43ec8577040a 0x1f921abc03d0fca)) (q (w 0x1c5a250c03d048a 0xfc422944a589a2 0x97c2bc83c50a12 0x3004235425f848a) (w 0x235c315890b0926 0xf43f28c9b058e 0x1dec36680e30642 0x332c3e94bc38f2a))))) (q (q (q (q (w 0x2f0c25083570866 0x142c37680310ef6 0xf43f2803104be 0x1e5418d8c908063) (w 0x3d4066884684bf 0x9142bd84330fa6 0xf43f2877b04be 0x1e5435582cd0142)) (q (w 0xc601886ed0ebe 0x2742066c4cf08d5 0x21ec3e942458876 0xd5e1198cae84bf) (w 0x135424f8a610ac5 0xc465c44a185f2 0x2f0e0ff857c8a17 0x1284648c4d70e2d))) (q (q (w 0x482657c7ad0fb2 0x33363668ccb81c6 0x2984282849b0199 0xbe44ce808b0c56) (w 0x15ec1a98ca904f2 0x32e44418517099a 0x142c3f287ad0fb2 0x235c64d40cd807a)) (q (w 0x260a654c0e30f2a 0x145c266857b040a 0x3343668cb91952 0xf428586ed0fca) (w 0x52c02940cd8ef6 0xa6c08b811b0afe 0x44043807f02f2 0x14a13dc28104f6)))) (q (q (q (w 0x45c08d814b040e 0x2bec008808700fe 0x15ec2be85010a06 0xc6c19086cd04f6) (w 0x1f943bd850b019a 0x1f8203fc795007a 0x1dec12d82610062 0x32d437640318ebe)) (q (w 0x33418d8494819b 0x175401e807f0f2a 0x2b9c376407f8ebe 0x98607a8c98819b) (w 0x10b422f83d90841 0x16b441f890f0c32 0x17d447987e110f6 0xb3c165842502d6))) (q (q (w 0x1c543eb82c711ae 0x3d41cd80b90ebe 0x8bc1ea427b8f2a 0x16f40b582310c0e) (w 0xf941da85f90c02 0x27ec216845f08c2 0x16b441f890f0c32 0x98413d836d10f6)) (q (w 0x1f4c1cd87d501ea 0xc8418e86cd0c12 0x1f5c3d580cd063e 0x1e543d687150fb2) (w 0x2a8a066c4330dda 0xadc22f831f07ca 0xb441b683b5085a 0x243c2c7861918ee)))))) (q (q (q (q (q (w 0x16bc41f8261148a 0x3d442389a90b5a 0x18243e9839b0faa 0x1c543ec87d70f56) (w 0x8be16684330f5a 0xc84071864b18e1 0x1aac050822f0d9a 0x1dec018807f019a)) (q (w 0x1e5401e87e50ebe 0x1e543768cc90dda 0x1fe1e984ec8063 0x1f4a066c5170af5) (w 0x12ac35580a1124a 0x6fc5a98b76845f 0x18aa140cc9104f7 0x17543ed82b78936))) (q (q (w 0xd3c38b82f50a82 0x1f94441875f0696 0x32e21ecc031007a 0x1f9444183d9019a) (w 0xd3c38b4495807a 0x16d41178ccc8957 0x1a141e984610c4a 0xe443ef84330482)) (q (w 0x8be37687d5162a 0x1a1407a83d31489 0x1bb4219814f0fa6 0xdcc17b80a117ee) (w 0x2c5411783d906ee 0xe443ef877b0faa 0x125437680311106 0x3212018c03d0fca)))) (q (q (q (w 0xf6114832309d2 0xbc4117c5c90d55 0x88453485eb107e 0xf663af87950276) (w 0x72c10782b11129 0x7e465c890d0fba 0x1f6c1ec87170406 0x1d7c16381bb0a82)) (q (w 0x29a42f588550e82 0x1e54376813b0442 0x15ac25e8a0287b3 0x1f7c24accb70a1e) (w 0xac418244e98fb6 0x714285c20f0a07 0xf43ee8cb10976 0x237c1ec854109d2))) (q (q (w 0x17b442a85dd0c66 0x1eac1108a690bd6 0xc8c3a0875f0fae 0x1e54376813b0fca) (w 0x143c652856c87b3 0xf43ee8cb110a2 0x17b42ea863311be 0x330c1148a690bd6)) (q (w 0x4ec44183d90a82 0x1d7c3eb87ab0faa 0x1f943ca83230e82 0xf6018877b0dda) (w 0x142a1ecc2290fbd 0x3122285c8550bba 0x3d4183457f9156 0xaae15581228b1f))))) (q (q (q (q (w 0x237c2b584bd1409 0x17d62a087db0b96 0x17d410a82b50afd 0x1dec65888510a1e) (w 0x1d7c3f280310e82 0x172c45a894c8aff 0x5746428cc28beb 0x2ab42f086290c6e)) (q (w 0xad41588c49060a 0x84410a8221030a 0x1f9438a87ab0bea 0x15fc3ee854109f6) (w 0x1d7c3bd80310e82 0x3b607680f08aff 0x161c0768b3f0615 0x61415a82b10306))) (q (q (w 0x172432986aa81db 0x3b410a85cf0b26 0x1d0438a87d70f56 0xc94193831b0ebe) (w 0xc42bf83290d9a 0xf601e877b0fca 0x7140e58a4f0fb9 0x1d043af877b007a)) (q (w 0x220c2ea87d50062 0xdd201ec6ed0ebe 0x15043af40ed85de 0x60e2648a0481e3) (w 0x61628585eb06cd 0x24f41f784d50731 0x8a43ef84d3144a 0x1f740e581850442)))) (q (q (q (w 0xaa448585091962 0x145c3d687d904b6 0x1d7c6588b188553 0x8841148cc2864b) (w 0xc142f085cd041e 0xaa419287dd0396 0x1aaa193c7db0ebe 0x28ac2698a25075e)) (q (w 0x88411485eb0fbe 0x72c18281850bba 0xaa419282ad0fba 0x1eb43ec8517064e) (w 0xc43a0875f0ef6 0x6163ed87d5007a 0x1752154c4c91405 0x2c620c2c75f030a))) (q (q (w 0x614441432788d2 0x18e20c2c79501e2 0x1aac5cb8147179a 0x11a42038a610fba) (w 0x12643dc855d08ca 0x10cc2268609089e 0x145c5ab80cd097a 0x1f6c3ea87ad0fb2)) (q (w 0xc6c2a085d506cf 0x61444183210d9a 0x1d043af877b0f2a 0x12aa0c2c03d0062) (w 0x25ac30443af8696 0xebc24d88f0889b 0x174410a44ab869e 0x2d5c25e8b970c76)))))))) (q (q (q (q (q (q (q (w 0x1f6c48584650956 0x142e3ee81cb0a2e 0x12ac5cb84bd16ad 0x287a255c51708ca) (w 0x15fe1c783930d96 0x18dc25585c98f72 0x1f6412d83050bc2 0x72c28b83910f5a)) (q (w 0x1dec01e83270fba 0x140a2fac0310e82 0x142c255863b0b2a 0x1f740e585f51216) (w 0x3c43ed875f064e 0xc43a0803d030a 0x1d7c2ea88830ef6 0x17d604582788a07))) (q (q (w 0x137c485850502f2 0x132c02281e48ca7 0x22ac376404588a6 0xf1425586528997) (w 0x145c5ab80cd0fba 0xc43a0877b064e 0xf41c885030636 0x3c43ed8883030a)) (q (w 0x96c158850a8957 0x132c18542b18baa 0x18ec0e585950562 0x175419284ab0fba) (w 0x1d7c3bd80f11106 0x61401e80310e82 0xf605086ec8063 0xaca0c2c86d0421)))) (q (q (q (w 0x152a158c43901ea 0x1f54376813b194a 0x1f8c3bd87e50646 0x3d446382b08957) (w 0x17ac2f685dd0997 0x2ad41dc888c8a07 0x117c230856d0ade 0x189433689fb085a)) (q (w 0x3d42818ca10c2a 0xc8c3d587d30872 0x12ac2a3877b0fca 0x140e3ea813b09f6) (w 0x142e16f82e90e2d 0x1082329c1d50971 0x1bb2210c5bd0c16 0x80c25c45038a06))) (q (q (w 0x2e4c2f5460b83f2 0x8a444ac36b111b 0x2972463c3231157 0x136627b84f909b2) (w 0x215446bcaf50585 0xdac44f85eb0136 0x130c0e58304924b 0xfac31881690512)) (q (w 0x237c2b7856d077a 0x17ac2f6839d0bba 0xc8c1b588ad1462 0x92c38b41698872) (w 0x1dc142428984a2 0x13a203bc309060a 0x142c2f688df0a72 0xc8c110823906d6))))) (q (q (q (q (w 0xc4255877b0fca 0xa1627285030fc2 0xa141f5c9351985 0x13943a085030956) (w 0x1a1464f87d2850b 0x1f6a261c7d5046e 0x130c10f81950a72 0xda40ea85f11152)) (q (w 0x1f9419182c70a16 0x140c3f084ab0ef6 0xa143ef80310e82 0x253604d889e8987) (w 0xc8c29c87db15fe 0x140c3f0877b0fca 0x8445349838062 0x2bfc5da8bb117c2))) (q (q (w 0x88449a87db032a 0x1d0428184c31306 0x13aa261c6ed0062 0x1804289848f0462) (w 0x110c2b583a31132 0x24fc45487db088e 0x17c449a89d711be 0xda435585ed0bde)) (q (w 0x1f5c3d582c705d6 0xc43bd83230e2a 0x123c44c42318fc2 0x24fc3ed84eb0887) (w 0xc8c1b585ef0a72 0x1d043f080310ef6 0x1f7425f850308de 0xa143ef87e50986)))) (q (q (q (w 0xafc5d88a7e888f 0x1f6a289c19515fe 0x8c42898983926a 0x1d0425587d50f5a) (w 0x12fc281846f0062 0x8843f284c30fba 0x8c614287df088e 0x17ac41f825f0dd9)) (q (w 0x1f94191822106d6 0x12ac1f587950ef6 0xdaa12fc7950a06 0xc8c114826184c2) (w 0x1dec3f2825f0fa6 0x8c637687950462 0x97e5b6829b10c9 0x8c4142c13b0dd9))) (q (q (w 0x1c5a118c7d50f2a 0x197c35543eb969e 0x211c50b8306888f 0xdac2f5883f0bba) (w 0x11bc24644ab81ea 0x140e14e85788987 0x140a13dc23f04f5 0xb7422345038542)) (q (w 0xfac32fc0310ef6 0x13da13dc27b0fc6 0x9ec37642818502 0xb041f8873084f7) (w 0xfae134851f0a12 0xfac398c5310fc1 0x2bdc11f87170c92 0x1f8c01884c909ee)))))) (q (q (q (q (q (w 0x28d4620846a9353 0x2ec45b549d784d2 0x1c5c50bc18913f7 0x1eb44eb8cc7169e) (w 0xc413d89a90e62 0x8c43ca87df0fc6 0xb7c663828084f7 0x289c36642818062)) (q (w 0x15842198609080e 0x29ac2928649093a 0x1eb43ec8221198e 0xa0460080310ef6) (w 0x11ac4fc89349353 0x331c53589150926 0xf7a513c0310fbe 0x23cc2828ac504ea))) (q (q (w 0x24d4515c5170a0e 0xc428987db08d6 0xa044d48a270f5a 0x1e543ea827b0fbe) (w 0x325c1b6427b8462 0x1bb43bd82c70442 0x197e32f87e28503 0x197c38b82e7088d)) (q (w 0x21e40ca821f03aa 0xc43f182810ef6 0x197c38b41d58dda 0xf4c34282370dda) (w 0x1f54110836d0a9a 0x229a140c2c70fc6 0x14041628b3d0162 0x11bc4be81fb0af2)))) (q (q (q (w 0x87c5e7848d03d6 0xa0401881951762 0x1e540ea8b7710f2 0x7563a0827b0462) (w 0x1d0443c8cb31959 0x154431042818062 0xf4c2a6836d0a9e 0x11bc4eb8c9d0d0a)) (q (w 0x1eb42898221195a 0xa0443c80310fc6 0x8c43ea879503aa 0x194a0eac74104f6) (w 0xc4285828189a2 0x18ac1d38a9e888f 0x139449a854d91e6 0xe9c30446538fb6))) (q (q (w 0x197e479862b019a 0x87429284a5096d 0x25845b5818916da 0x2db44fd421d8f5a) (w 0x87423684a58a2e 0xc427287ad0ca6 0xa0465f421d888e 0x1824229428197ca)) (q (w 0x15e42bd84cf0c4e 0x29ac29282970932 0x6546208281176a 0x1eb43ec8447043a) (w 0x24d210ec03109ca 0x80c100828196ae 0x242c4488c88888f 0x142c22389350a2e))))) (q (q (q (q (w 0x111e3ed846b0062 0x11bc49f844309dd 0x1a145ab85ef07a6 0x3274101820106da) (w 0x130a221c0310442 0x87c5e781fb16ae 0x142c22381950886 0x110e01882c705be)) (q (w 0x1eb432984a51305 0x1a12223c4e50062 0x3274203848f0c42 0x13945f288f30c56) (w 0x65428984c30442 0x75410e8443088e 0xc43d6874104f6 0x75611887950faa))) (q (q (w 0x87638b82011811 0x132428181bb140a 0x2b3a13dc8791802 0xa7416e857b1742) (w 0x6fc4fa44438542 0x604639890c888f 0x111c38b848d09a2 0x110c398803108d2)) (q (w 0x17c442a88a910f2 0x1f7c114886b0bd6 0x1f5401882c704f6 0x9a44f3427b8fc6) (w 0x82c47481750062 0x8c4264879504f6 0x6f444b427b83aa 0x300430582310e2e)))) (q (q (q (w 0x28d213dc27b0462 0x1296234844384d2 0x17ac2ee86670611 0x2664366832106d6) (w 0x130e3d687d90c12 0x13243ca822112d6 0x8c43bd86491802 0x87424b88968c93)) (q (w 0x9ec3248c010306 0x63c5a141838462 0x87601884a50e2e 0x13f41e583cf1861) (w 0x22a42f5855308be 0x15f42e788550866 0x6040e281fb041e 0x874268848d121a))) (q (q (w 0x1c543eb87ab08d2 0x1f7c11487e30ef6 0x1f540c188790e62 0x1f8c0ea82310f2a) (w 0x87618d89588307 0x117a13dc77b0396 0x17cc454836d0aa2 0x10cc5cb863b0c72)) (q (w 0x9ec2bc857b097a 0x1dec28f844308ca 0x25b45cb427b8062 0x12361b585eb0c66) (w 0x2e5c25883b9098d 0x8442e586350773 0x123418f858d0c82 0x125c0c7848908ca))))))) (q (q (q (q (q (q (w 0x2dc413d87170342 0x15943ea87150fae 0xc43bd81cb0fc6 0x177403b427b89ca) (w 0xdac5ca85eb05ae 0x1134366448d8396 0x123418d83210afa 0x13ec13d81ed09ae)) (q (w 0xa9c3d687d90fae 0x1cc43bd87e30062 0x39c2e9427b8fc6 0xee2073c3050612) (w 0x190407385e10c6e 0xd4c2c684650d9a 0x1c543eb82830886 0x72c2b28031054e))) (q (q (w 0x25fa073c4fb0ef6 0x14242bc857b09aa 0x1c5c134851f01ce 0xc43d687d9189e) (w 0xe62073c19f09ca 0x15f42bd84d50a3a 0xc6c19086cd0c12 0x39a141c7ad0fb2)) (q (w 0x67c3bd828317de 0x88411282230e62 0x21e43ee87e304f6 0x13042a784ea81cf) (w 0x14c449f848d172a 0x9ee114836b0bde 0x12f42a88acf0af9 0x22a42f58b9706da)))) (q (q (q (w 0x172c2e788550c6a 0x1634314815d0422 0xdb20aec4fb0396 0x8a40ae82d7111a) (w 0x9ec18e831f0636 0xa9c3f187df0906 0x1f5c38a877b0062 0x1f7443c80e70e62)) (q (w 0x1f543ca87e30306 0x3002073c1d50462 0x101c479850b0402 0x133418d843311fa) (w 0x23a4264803116ae 0x884600415d8992 0x27fc485415d82ba 0xdac2f589350bba))) (q (q (w 0x197c54c850a8307 0x24d43d687d90a2e 0x9ee18d83210d9a 0x28ac12d82c71125) (w 0x24d4018877b1216 0x11ac13d877b0396 0x1dec3ed815d0fba 0x9ee154815d8062)) (q (w 0x289426b8c4f0e2d 0x29ac3bd88950442 0xa0e3ee80310926 0x1b341b3846f090d) (w 0x9ec141831b0642 0x1dec0ae84830926 0x12f4266415d8faa 0x123c47e84eb0866))))) (q (q (q (q (w 0x9ee479862b080e 0x1f8413d89450a15 0x1f7c01887db0a72 0xc6c1b585ef127e) (w 0x63c24542838faa 0x15da1dcc49b0553 0x29ac29284990986 0x8a414183b90e2e)) (q (w 0x8c40ea815d0fbe 0xc4073877b0f2a 0x15d44c984ea8507 0xc42858283097a) (w 0xc6c1b585ef127e 0x39c0ae87df0452 0x25143ca81d50462 0x24fc13d87e08507))) (q (q (w 0x9ee1b585ef0a72 0xc84366865f1269 0x1eb43ec850b04f6 0x1f6c01887d50ef6) (w 0x9ec268828084f7 0x5743ef82290fb6 0x117c2038a7a84f7 0x15f429284330e2e)) (q (w 0x2c0421342818af2 0x148c530818f0773 0x29ac2af85630e2e 0x12f426784eb091e) (w 0x17c449f88a90502 0x1f543d687d90bde 0x126415442818a16 0x149426187170887)))) (q (q (q (w 0x1dec01885790afa 0x29ac1548716889b 0xe6430489728553 0x113426782a90932) (w 0xa041b583210d9a 0xc43bd87ad0fb2 0x122c0c08c508503 0x23f42038563058e)) (q (w 0x10ba154c4990452 0x83c0e483030c06 0x117c20c848b0302 0x215430788a90796) (w 0x1aac2f585f1094e 0x1f5c16382eb06da 0xe6c11480310ef6 0x199c10741c98932))) (q (q (w 0x122c31281810ba2 0x7242b1840708be 0x130c24c82a90fa6 0xa04268857d0866) (w 0x1dec254828304f6 0x5743ef82290faa 0x7543ca823101ce 0x72c114821c8393)) (q (w 0x172210ec77b0fba 0x1f6c23589350a2e 0x1f7213dc7ad0fb2 0x2d62140c77b1156) (w 0x27dc38b82838a4a 0xc84366836708de 0x87413d84830502 0x1dec018815d0fbe)))))) (q (q (q (q (q (w 0x121c24c8a288503 0x32aa154c7ad0fb2 0x19141b684eb0746 0x173c42a88a90bd6) (w 0x193c52d8bb48607 0x604244848f09d6 0xaa425e8303041e 0xc74366836708de)) (q (w 0x5e40f688ab0642 0x87413d84830502 0x8a40e487dd0396 0x39c2a3815d0fbe) (w 0x1dec38a87d703aa 0x8c43ca87d50062 0x1264212856281cf 0xa14073415d85d6))) (q (q (w 0xafa073c7950faa 0x2ed20e4c297053a 0x10e455e41d58312 0xdc0fb8006843b) (w 0x15bc04e809f0786 0x237c4de81050612 0x186c2da85a90b2a 0x1e07183290c4a)) (q (w 0xb844e68c8f0e2d 0xde01880e705b6 0xdd41bc824d1399 0x279a01bc0e7006e) (w 0x9ee17284930486 0xb8438b83af191d 0xa0601880e705b6 0xdd41bc824d075d)))) (q (q (q (w 0x23f2140c0e70502 0x14ec41a42a9844e 0xd0c55f43678a6a 0x10e44cf439b867e) (w 0x14e029811a8747 0x254a1d7c22712c5 0xb5c07980ef015a 0x16d41b681210246)) (q (w 0x1894198832d0be6 0x3be21c845f0552 0x190c61181d1181d 0xb0416181f30326) (w 0x48409180dd0136 0x30e438d42a99276 0x20fc30c845f0872 0xaa649d805f0552))) (q (q (w 0x714106c1810419 0x37404d83170586 0xdac09081230636 0x10be2f985d10b6a) (w 0x10ba226c05f183d 0x189415481ad044e 0x1bf43fa843908be 0x27ea154c5350f4e)) (q (w 0x232a0c9c00f0326 0x77452442a98552 0x129604d8122891b 0x308c18d894d03e5) (w 0x7ce0ee80f9091a 0x10e4253c5350fe9 0x9540fc8c228953 0x130629a87a684ab))))) (q (q (q (w 0x6240ee80f91845 0x1f340c989fb0c2e 0x12f429d82908987 0x118441883cd09ee) (w 0x10343fa8439193e 0x189420788170f96 0x6b4113842f0cda 0x103c37e8b9f0986)) (q (w 0x21a40f986168987 0x28020f9c2211276 0x119c41a825507b6 0x2ad416c44c7985a) (w 0x20fc0d085eb06da 0xd407c872104aa 0x18042ec84c70c2e 0x12a423083cd0b7a))) (q (w 0x24ec15380b90fea 0x185439788170f96 0x884217866d0c4a 0x130c3d381f3035a) (w 0x1e9c41c86fd006b 0x103c2068409173e 0x554440893b0552 0x1f3824e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(3,480499473145944359174848778923432426545168),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(24,12483739734),(26,459514579059580614599902138661613377017414953095973788270147474613434616291516433),(27,837757502158413910),(30,100065759379479),(31,626464157735231702525732356240),(34,596758131481871397932275957916),(36,386605299826214757733571640212996262854666),(41,4807475826508591366795195292188810),(53,26216800788927012968970154280951686093392832618513),(59,52174511276858908223245567086349860904),(63,13577312604388260708369),(70,703177750965524787600633831443),(80,100065758928919),(102,1139547611231649980),(115,12886425686),(116,136905372827849),(118,1121502422705283232),(119,766338322517847296614438874161603742754959523008118775825),(120,12214657110),(131,1094478076094898346),(135,13577312604387522510865),(142,1085473625149415454),(160,106115557187614),(164,9664208929),(174,1121523314298642585),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(180,11419319741546961422224856298497859665496098856992),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(184,873797843311214726),(191,107214464712872),(193,42041886246269303741712400101287477280),(194,157783140196394),(195,10847144912192706764806),(201,828762948562706567),(205,133606435250206),(206,1035923583082487942),(207,132506654941360),(214,1425454),(228,103916131229862),(231,10994736881380184383498),(233,4929100957977402469016370397888576),(234,73146875104243433854066857),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(249,343045835818860992655483318925366414467089),(262,1360178899908419626),(270,37782510941183409924603935),(279,10552222210637309599775),(280,138551351525462),(290,12765583798204147130397),(300,8855301946026721869968),(302,1121529912375124149),(303,5111783787408652626005323712716967),(304,27505460743210812423012383),(305,36272091640008663909163026),(309,846779546430816403),(316,837769598330101906),(317,616566985941803192001534238888),(318,1089971177462849682),(319,1089973376486105234),(320,1139512971044724822),(321,76473745650166568704188588),(322,53332085841953),(324,1085466478122246230),(328,517249969341432039186687935647780430217282),(330,1085473625216540847),(332,116560246309013),(340,23021416341734270991076299475017458599245469974545),(341,10551794345579810914335),(344,8458366497383650357368226083987487),(345,1032515441575152628765896966170),(347,9335174031210414801065),(360,11806208973589042167833),(385,27678525455491462346131452411567388436408637341728),(402,9335174031210683220054),(403,9335174031210683621558),(427,788192062968700977),(429,1135012671898730652),(430,9187564022332975931565),(435,16644980823),(450,1121502422705299616),(451,14794739153262386675778),(456,139104932995265),(461,6973711533059362496566),(465,10588994101595125514272),(466,846779546028318867),(470,1085494518286459016),(471,96718529974000387191210001),(472,1486246156249423882),(476,1040450825162637464),(480,68915929865476964667949194),(492,1080911193931391023),(494,282280555275775397087943393298),(495,14228807826),(496,16242073746),(501,9335146997514868547765),(505,133605831123122),(522,10201538649),(528,2434136767347830231678982132613144),(532,127008761110663),(535,8782746403573205529156259024207903),(545,1121523314298642601),(547,1040455771153162409),(550,6899911046515867721758),(554,16913244316),(555,12987016787981636993041),(558,127558852468871),(563,100616656593031),(565,15705358563),(566,16242229475),(567,16242262243),(582,846779546028187787),(584,13282196222757367775272),(586,114857140427432995092144188),(592,626472924403071551762119073945),(594,157240296472607),(595,16643735639),(597,3732416480631746550397719739105311),(598,133605830836370),(608,136352327458880),(610,13429788191944845393964),(613,8458542304514273450104985848602655),(614,1139547611231781084),(617,1121530463808970968),(620,75264524628591470422917293),(622,1135039063399416012),(623,1080994218401956012),(624,1135037413930401964),(625,1135039063399170220),(628,940909692278124850247493140540),(632,1139547611097211064),(634,8892141388229699272872),(641,139104060121269),(645,1121498024323154006),(648,14020088512500852293692),(649,8523269561548874842287),(650,13724918087124272185396),(656,869297544030929050),(659,75264672202539662455619765),(660,9150688575525389566132),(661,5132063722038993922395282962063532),(662,1135041812513849524),(663,1135043461982617780),(674,14757935753601934344246),(677,37783396411922745173442592),(678,76473745663680668939780273),(703,5132066197314535769347329586012354),(704,14351864145614343323654),(705,37783101309053563100954672),(706,14499438098204019736582),(707,14315123789751604543522),(708,122407096840658888262115334),(709,15089733908562725388294),(710,15089887040847405711394),(711,11584965138844997795871),(712,3023169),(713,3514655),(714,3547451),(715,91583030719768198914506783),(718,1950117466483327023),(719,3514641),(721,3449113),(723,3416349),(724,3547421),(725,124828527693181698831548447),(729,9187573042176412975271),(730,3547423),(731,14499591230488700059682),(732,14647165183078376472610),(733,14794739135668052885538),(734,14499591248083033849922),(735,1121502422637977753),(736,7158183480145334345862),(737,14647165200672710262850),(742,3481903),(744,3547439),(745,282280554095039643588122443794),(746,1982519),(747,1292586425543950368),(750,3383611),(751,2213875028714106208294),(754,309519165923766777377276010522),(756,80273610948638),(761,3547457),(762,950361788171845811),(763,102816284008587),(764,14942313105852063088706),(765,1035908187906162790),(766,1089951383434608754),(767,1080944184179867760),(768,15052993570294320398402),(772,9335079443521531822237),(773,15772033197),(774,702641815480746012),(775,3383643),(776,2842911),(777,3514715),(779,1116972981198831736),(784,34155991763778151360233489),(785,1589803657770450970),(787,1139547609755197624),(789,1139547611231748280),(792,297140974714950986839901093940),(794,3416427),(799,72542670448848202592682128),(803,106115020071065),(805,1292566082363998234),(806,1099011914909311159),(810,7708187234437712904646561622360096),(811,11585118278274758623261),(812,1026919683100868776),(813,3449209),(814,86441553801713006451875865),(815,626472924476817976968210743453),(816,70729097265498520043225259),(817,73753441168057331587858579),(820,623980117333645621125818089628),(823,94905289007684416478355482),(827,190767415156762),(828,127558852419753),(833,101167351906343),(846,810742502202212376),(847,1121523315305160857),(852,106115020226720),(864,86441553801710807428620317),(865,1121530463137489065),(869,133605831188693),(879,1135039612953886924),(896,238046415151126),(897,11584965138294637936671),(899,819735405792378934),(901,837749804301860922),(903,864771402066083904),(905,9335151511563212128460),(907,98967590600790),(909,80273610948698),(911,80273610948704),(914,9187573055923462799573),(916,869289846577012881),(918,616566985867709920896671514656),(920,16241336406),(922,1135006073687965820),(923,73449401725068866288173190),(924,1288077324331507737),(927,101167351095335),(929,1139547609419415733),(931,1121529914053189863),(932,76473450479740094625972418),(933,72846340947973834312057026),(934,1121523315305357481),(935,1139544858761240749),(937,9039999095634050605222),(938,106115490054193),(988,134156727894228),(1053,783705507583754289),(1054,864786795631353905),(1055,3383583),(1056,2629919),(1057,1445681871819456550),(1058,1117024659184681049),(1059,10551947470165694996502),(1060,86447346525242053827764246),(1061,95668988412038),(1062,1589806406348177440),(1063,1292568830941724704),(1064,9187577560622870315190),(1065,133606435258599),(1066,3383599),(1067,12986944725439260139551),(1068,2892063),(1069,194065950040086),(1070,2892091),(1071,8855473062466563088465),(1072,1080943081916342302),(1073,100617260703894),(1074,5111783787408652626005323712725159),(1075,1135041812513890484),(1076,828762948495417479),(1077,11806425149669892284448),(1078,2482463),(1079,828762948696744083),(1080,101167352135703),(1081,15839617219),(1082,12987016787981636935697),(1083,1884281),(1084,2031846),(1085,1288079525166710815),(1086,10551974509357860085791),(1087,9298280542513306992820),(1088,16644489303),(1089,2031798),(1090,1360145915297792047),(1091,11142671185715952746526),(1092,616555801939071663091001532552),(1093,8965991420966902775942),(1095,1135043461982617785),(1096,139104596893867),(1100,1044962122311065775),(1101,1139547611231568050),(1102,176473763995670),(1103,2398346971950310744086),(1104,851266649557827642),(1105,7121285487298574753916),(1106,309521584070576447957808676896),(1107,80273610948694),(1108,3514721),(1110,309514329630138468605683433504),(1111,1085473625417785504),(1112,3121473),(1113,29319845736440270149992480),(1114,3416379),(1115,2580767),(1116,707150362641645626),(1117,1134987379708313724),(1118,76169447916704787734986908),(1119,2028448957264014187371642338213922),(1120,1040432131049119914),(1121,176474837868582),(1122,64080595611984007657504902),(1123,37783101309038718284587040),(1124,16980418780),(1125,16913465468),(1126,100065961238662),(1127,12886392896),(1128,1490974),(1129,869298093920985248),(1130,1139516820342284448),(1131,11142662183467386011695),(1132,138550679928919),(1133,1040432131183337622),(1134,136351656386614),(1135,3416445),(1136,2434136757675242939008448914014232),(1137,2031712),(1138,69823878667341090608521391),(1139,614054529363309102598229131288),(1141,16644522042),(1142,16980418748),(1143,2031646),(1144,9187577554575019221164),(1145,1139547611231617208),(1146,869297544769192109),(1147,133606032556210),(1148,16309330098),(1149,103366643826827),(1150,29319845722916825407553568),(1151,6899852479376994861102),(1152,1058448728581857446),(1153,129758144192687),(1154,133053792575552),(1155,16241918016),(1156,1085473625686343855),(1157,1139547611231699122),(1158,1094504467595583658),(1159,3416411),(1160,1094503917571162290),(1161,1139547611231748312),(1162,1121524407836917846),(1163,626472924550663518750707679400),(1164,2031845),(1165,127558852468911),(1166,1134992872366907451),(1167,8929061886975671803965),(1168,15503745190),(1169,2398328957551801262102),(1170,455617245211614282398937907231),(1171,103366643761291),(1172,842269349196906635),(1173,783706608773414958),(1174,85768349671451),(1175,16309330130),(1176,1771099121151472033814),(1177,1121528813937426601),(1178,1982567),(1179,869297544702107818),(1180,16711983288),(1181,842274297670213779),(1182,132505715417264),(1183,3481969),(1184,34156139337730741036646417),(1185,16912711773),(1186,15772131501),(1187,74960522106096258035064984),(1188,11806208971939372072977),(1189,132503567728809),(1191,102816753819802),(1192,2028448957264014187361744988487686),(1194,455616342022563348727372857480),(1195,977373487780929670),(1196,2398346971951317467168),(1197,623980117333645621126086623388),(1198,9150422825756194070571),(1199,14020088509751603503133),(1202,2974011),(1203,1085473625686335657),(1204,139102986403949),(1207,1134992874514653275),(1208,1139544860908855483),(1210,1080959577744744497),(1211,8855301942176215605295),(1212,14020088508102268911676),(1213,13577366650333239574576),(1214,1116998273120706712),(1216,5111783787408652626005325860470984),(1217,16242229334),(1218,874060931337305936670510252112),(1219,7084382990303103352984),(1220,238055474987055),(1221,1121515066820534441),(1222,1035929630799093894),(1223,74960522106096258303393944),(1224,1094477526070509718),(1226,1094477526070542490),(1227,139104060383445),(1229,616559428347343398083389521968),(1230,136905573990569),(1231,1292586425544015904),(1232,29319845722898681519357974),(1233,10551929440923711389721),(1234,1094498968359362743),(1235,828762948898046099),(1237,4611951758295341195293),(1238,1711502556964552764),(1239,11806479192865420607517),(1240,136905372475561),(1241,136905372786864),(1242,12986944727638752886807),(1243,869298094524833945),(1244,134702725243050),(1245,29319698112917294823981078),(1246,10551803340134145040406),(1247,70730683680984159992774825),(1248,29319845736440270149648410),(1249,133606435250346),(1250,1121523863249158325),(1251,8966176068551893532811),(1252,7121276478999942758446),(1253,1085494518957400233),(1254,869298643206905942),(1255,37783211944479808718872593),(1256,12765561280206010277917),(1257,869297544769020057),(1258,1139516820946133145),(1260,1589839395724034140),(1261,1589788262728417302),(1262,37782510927659966457446429),(1263,10551947485558790660121),(1264,136904768421977),(1265,1067480117562171565),(1266,8375664084311025746090),(1267,8486331036855090659496),(1268,126039704146252481790967868),(1269,1139540462862344379),(1270,869295345343209638),(1271,950360688727310483),(1272,1121523315976634537),(1273,1121529911972389045),(1275,1121523315976364201),(1276,1121529913046130869),(1277,7158165463547868733606),(1278,138555110088899),(1281,136905372827879),(1282,133606502392039),(1283,1094503915490492462),(1284,101167352135815),(1285,1121530462130938039),(1286,133605831098485),(1287,27808651527870649867649046),(1288,940939013525403965817992208413),(1289,1121523865061171383),(1290,7158129430352400441490),(1291,7158165463547868733609),(1292,1085473625619144864),(1293,116009685147786),(1294,1288114707726852118),(1295,5132066196407620016681475903127746),(1296,57128644878783260614418486),(1297,12765709898993713274909),(1298,1121528814205984944),(1302,14020088509751939129436),(1303,153824247165813226898073070772647151149090),(1305,129758144094347),(1307,1040432681274646678),(1308,166037731803183),(1309,2434149150677748454006948261855266),(1310,1715924790516842528),(1311,37783211944482009621430304),(1312,4612122915974116933661),(1313,76473192009122789901680778),(1314,29319845686869884500394006),(1315,1094477525197996179),(1317,1058449279075721355),(1318,1135039063264878779),(1320,1094477526137757862),(1321,2434178864865468816020628893401122),(1322,1085473625417711761),(1323,1121502422705299632),(1324,16711983320),(1327,136904701657289),(1328,9187505488733100589209),(1329,1121502421899804825),(1330,1121523865061171353),(1331,11806479192865622130720),(1332,11806479192865622065184),(1333,1139547610493149365),(1334,1139547609687875765),(1335,8929070911221921120426),(1336,842273746773524627),(1337,1121529912375042229),(1338,842273747780214938),(1339,1139539913106366621),(1340,1121523865061089449),(1341,1121523315305275561),(1342,9335174030111171870889),(1344,8633895950355312517174),(1345,75264229494205337832972438),(1346,1058448728716075162),(1347,8966176069101918019757),(1348,873792346357121158),(1349,129207784284299),(1350,616566985867709920896671506464),(1351,1139544862049927341),(1352,10551785325185745502233),(1353,1121530462130856089),(1354,1094478076094898330),(1355,1121529911972421813),(1357,869297544769175725),(1358,73450729886136926427529384),(1360,1058470169729679498),(1362,9187564044322335940742),(1363,76473745672681269380055234),(1364,1139544861915447469),(1365,1012721393541574235948188950557),(1366,123615100291544634567647238),(1367,121509726724252),(1368,157240564908063),(1369,1288077325875019807),(1370,114859759342597481028821024),(1371,1121529913046376658),(1372,29319808829428677921341469),(1373,136905372786914),(1375,819754099772031030),(1376,6899789433930282745942),(1377,29319808829438021958082586),(1378,133605831155925),(1379,1139513521471725722),(1380,1094503917571219669),(1381,14564352146),(1382,1139544860908757171),(1384,14564352151),(1385,1094478076094881962),(1386,869291496448458905),(1387,869287647553724561),(1388,869298094323531929),(1389,1099011912359174291),(1390,869295895300276381),(1391,7121294492848293650486),(1392,8117414157133615882380),(1393,100065357209654),(1394,1121529913046163637),(1396,7121294495598012334134),(1397,103366643761299),(1398,96768768688263),(1399,132506990387373),(1400,1288079523354763293),(1401,702614870398582801),(1404,873796744135131270),(1405,8966135548799832473746),(1406,16616688737389691836617105506075492358),(1407,1040432681274695830),(1408,127008157278374),(1409,130306960687260),(1410,1139544860371943580),(1411,309519165923789295375412863002),(1412,15369437304),(1413,1085473625619234989),(1414,15503999111),(1415,1072111691360620170398830813226),(1416,1098993769745629280),(1417,1121528813870399654),(1419,1139547611231699156),(1420,9335174031210683580598),(1421,8929021365024385925136),(1422,12886081569),(1423,12987070831177165439005),(1424,1491034),(1425,8929251051358054056050),(1426,73147133340642768407642226),(1427,564559297937638673671957897362),(1428,837768498281513018),(1429,8412526042313250930856),(1430,98967590600734),(1431,54408008332827574003646598),(1432,7158183480145401471146),(1433,7158183480145401471149),(1434,9335169527061367193780),(1435,873801694353678509),(1436,864790096045736000),(1437,58035339234529919429312576),(1440,102816283992218),(1441,133606435250342),(1442,1094503917638443174),(1443,102816753819818),(1444,101716571013289),(1445,76473487157030168680571050),(1446,14832787602),(1448,837755298839748666),(1450,138548934877277),(1451,1139547611231781052),(1452,9335151511563211866284),(1453,626471413208682846405227020459),(1454,7195099482442733838508),(1455,129207784399023),(1456,1121502421899878560),(1457,1630427866926506026),(1458,1053911039865626654),(1459,36574175493945280184918033),(1460,7158165463547197448330),(1462,9187577558973266985127),(1463,134702725243019),(1465,12416393246),(1466,128655344107691),(1468,65289410570967669760229521),(1469,1139516821147680944),(1470,1139547610761617589),(1471,1139547611097038878),(1472,136905372410025),(1473,1121521114201645228),(1474,9335174003719671251113),(1475,16175144990),(1476,942110),(1477,1982494),(1478,1884190),(1479,1139544860908757149),(1480,16175169585),(1482,32341164021669329658839087),(1483,13355929156955920621615),(1484,68725987057694),(1485,1094503917571219657),(1486,1121523315976298665),(1487,125906430140503),(1488,16644243545),(1489,1134992876326101023),(1490,869295345208991904),(1491,869295345141883040),(1492,1103483076057931942),(1493,1053925882802675799),(1494,1089954680358510679),(1495,1139516820946280621),(1496,96768768655499),(1497,53332286881817),(1498,8929061902373466046630),(1499,132503836164269),(1500,869298643206905886),(1501,1121502422503882782),(1502,129208119345182),(1503,136905372336297),(1504,127555698098265),(1505,1139531664621674667),(1506,133056342933559),(1507,16711983256),(1508,14564303000),(1509,9298276039463032750258),(1511,8744810635517526139046),(1512,869298094457921712),(1513,564558995521729838427049132200),(1514,13356005721448725102634),(1515,101167352037511),(1516,75264635363083714307678375),(1517,75264635363083714307678358),(1518,127005875363945),(1519,134156727894237),(1520,828762948898177171),(1521,1094475876803190950),(1523,1116991675178483832),(1524,309519165923789311318398599185),(1525,942176),(1526,1982560),(1527,139104395591853),(1528,85772310077578),(1529,10201784466),(1530,995384038738034832),(1531,96218073235608),(1532,68915893012529460567990440),(1533,846779546229465235),(1534,70729281732942006387622062),(1535,6789226075723660451986),(1536,139104396075184),(1537,76171477315281164759933111),(1538,1139543211641372845),(1539,5111781311830583955540573393682601),(1541,1067456478330634413),(1542,124806650757288),(1543,8412557571359201657000),(1544,564559297457987292910505246854),(1545,869297544769167533),(1546,869298094524981417),(1547,1121502422705234089),(1548,8670843516337842946223),(1549,1094498966211616915),(1550,12987016787981905428497),(1552,1288112508703596570),(1553,68915671624569631903293594),(1554,68915893003520062491336849),(1555,869298093920854161),(1556,6936818042713054355603),(1557,842274297670353043),(1558,1094477526137757831),(1559,68915671629080378624622727),(1561,102816283967549),(1562,10470252690),(1563,65288783485251954930679943),(1564,12349530247),(1565,9298262511619103187123),(1566,828762948696760467),(1567,648580472037040158),(1568,1040432681274720431),(1569,69823878640316744065187990),(1570,977369639960068230),(1571,12214657054),(1573,623997044361371742119478616244),(1574,5111783787408689352836095596200105),(1575,132506654736553),(1576,2398346976349431128102),(1577,133606165790750),(1578,1288115259294613535),(1579,98967590600800),(1580,1139516821147631786),(1581,85768014356507),(1582,6862891406993494630427),(1583,126456052383911),(1584,102264782405655),(1585,79167052046361),(1586,32342123247851515010088991),(1587,564555065922452710034360025104),(1588,1035926881885814886),(1589,1139516820946329760),(1590,4908922523547625601238539262361647),(1591,13087752347),(1594,11806425149670160719904),(1596,1135039063398908045),(1597,1121502422369714342),(1598,1103488573884522677),(1599,16443154528),(1600,623985859804967667872587481233),(1601,19647110815760756311769105),(1602,109412398870107956040917039),(1603,869298093920878737),(1605,56826413437437686773571754),(1606,1099011913835569335),(1607,869298093786661009),(1609,991322),(1610,122408351372412926619615298),(1613,2398346976348357255194),(1615,106390084321065885076029457),(1616,238046415151130),(1617,123315045737123898500644930),(1619,1040432681274515591),(1622,127008761110703),(1623,76473745654671817061900374),(1624,129207850680375),(1625,136355214286934),(1627,1121530463808970936),(1628,16241836118),(1629,9187573052624927580329),(1630,15436529750),(1632,702608824829468699),(1633,1121493071755526230),(1634,1121523312620339286),(1635,1085466478122491990),(1637,1288061931168718877),(1640,309514329630138465305336471574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc12ac5350d29 0x4c0af82c483e7 0x303c0bf8017001a 0x130e1a18b368953) (w 0x308c263c1fd0235 0x20fc09080dd09cb 0x6b4113836d0bd6 0x1bf45f383430986)) (q (w 0x49c29a88190f9a 0x1392261c155058e 0xe8c3cb44e58686 0x103c27280dd0242) (w 0x1b9c3d487a71672 0x49c0aa84c30f3a 0x220416e82e70192 0xd820f9c25503e6))) (q (q (w 0xe8e18a831903f6 0x18321dfc3bf117d 0x2ec42fe44c380aa 0x1542fe44fd94a2) (w 0x17f22a7c3a304e6 0x774151846b0c9a 0x99418c831503be 0x2ac4226454f8a9e)) (q (w 0x144427e81950a9e 0x189430d85b511be 0xccc520845f0442 0x21a449d84c30896) (w 0x113402a88ba889b 0x1136434893b081e 0x21a422680550c2d 0x21b410a444d9276)))) (q (q (q (w 0x13f60e284c38246 0xb0418c81810136 0x10bc312454f857e 0x7fc18b455388be) (w 0x153a2e5c2050b93 0x11340d6836704e6 0x49c0a585350dfa 0x176615985ac889b)) (q (w 0xb0404d811f0fea 0x288a2f0c0dd04e6 0x20d43fa83db0cee 0xccc22680dd0bc2) (w 0x20e436d86fd0896 0x13040a581270a6a 0x1b12226c1f31102 0x250c22f45e19566))) (q (q (w 0x183629d88368c07 0x2acc3b8462984e6 0x9cc55883a28c67 0x20fc31982dd06ce) (w 0x1b6c37e89af0bd6 0xb1c29a87a71072 0x49c0f9814b089a 0x113603081ac83e7)) (q (w 0x26c0c082271261 0x24ec16082bf11fe 0xd0c62b82e708ce 0x18ce18c8315067e) (w 0x1f9c28882b31005 0x47c2d688df1286 0x37440382c10136 0x7ce0f988e28a23))))) (q (q (q (q (w 0x18642d688df0ca9 0x89c44f4637907e 0x10241e686008c83 0xf446514643881a) (w 0x15a2324c45f08c6 0x328c3008461077a 0xc5a329c40d0812 0x10144ed44c7898e)) (q (w 0x283a32ac9c108be 0x199e32a84010806 0x19de06e8b210872 0x1a7c119840711f9) (w 0xd0c3968abf0eda 0x2a044c247218636 0x1db40ec83d3193e 0x158c34f8493157e))) (q (q (w 0x64424547418872 0x10455f87070936 0x1d04065811b03fa 0x9b413b8721062e) (w 0x10e40a5867b024e 0xc5419f87208323 0x49c59084390322 0x2afa0c8c14b0cf6)) (q (w 0xbe40648721098e 0x2c840c8843905e2 0x19ec3b4876f0cee 0x150c29f853b0dc6) (w 0x23640a581f3024e 0x208465385fc8193 0x9cc0c8c53f0a76 0x6420fec2eb1276)))) (q (q (q (w 0x2cc50d8165134a 0x3e40fe82c1057e 0x303a0fec2eb1276 0x32c16181b909ca) (w 0x24e42b0855f018e 0x139400640cb85d6 0x10408d44c788ce 0x10e42b64041862e)) (q (w 0x87c4ba889e8cef 0x6f424f82c30136 0xd0c1868c0f0372 0x131c0b180410636) (w 0x219c1c580970ac6 0x9cc13280cb1876 0x24ec49c814b024e 0x4c597404185d6))) (q (q (w 0x31c05985630372 0xb0415f833f0686 0x7f40208319062a 0x7cc175893b1272) (w 0x30b40c840418192 0x32e49d80f90bd2 0x9cc0fec53b0df5 0x2cb40dc8562898f)) (q (w 0xafc19f8343018e 0x32c26383150582 0x7cc06482eb0082 0x150c29d876e8083) (w 0x32e04380fa8193 0xccc2018637023d 0x150c59086c50caa 0x32e02180ca8e83)))))) (q (q (q (q (q (w 0x2b2a128c251177d 0x6a41df486d8112 0xda408281ed051a 0xc6c1b0810306d6) (w 0x6b41148832851b 0xdac1008a1509b2 0xefe189831b06c2 0x194a446c5430dc5)) (q (w 0x15a419884770b1a 0x143c2d688df0c6e 0x186422f84070ac2 0x14ec36c4331907e) (w 0x1d8407287408ca7 0x49c2a186c50896 0x1223a0c04103e6 0x47c2cd829301c2))) (q (q (w 0x14ec20185c30c62 0x11842b7856d077a 0x20fc2d388df1152 0x10242f585ed0be2) (w 0x27744d781ed081a 0x1b1455f844b0666 0xbe42a187650eb6 0x1943a082c705e2)) (q (w 0x7cc2a3812702aa 0x101c4e740498082 0xef62af85630a1e 0x22322cdc44b0d7d) (w 0x17b2024c8d90092 0x29041b5840713d2 0xbac49d8c348e83 0xc5413986529127)))) (q (q (q (w 0x29ca44ac31b0666 0x9cc1d182c1018e 0xac61b489785d6 0x30ec1c583ff02c6) (w 0x22ae175893b0ac2 0xb0415180c70ac1 0x23a617583a3062a 0x39408f84030ca9)) (q (w 0x18dc29d87f30df6 0x49c4a188950ca6 0x224e449889705d6 0xc4c05980471175) (w 0xa3244ac93b0582 0x118422f83e3081a 0x17ac30c83bf1286 0x20fc4dc80150b4e))) (q (q (w 0x47c2b088bb0b5a 0x26c06380b3061e 0x24e409382c1112a 0x206c3e782eb1276) (w 0x1bfc06e86dd0e66 0xa3644986291126 0x224c14688970c19 0x1060f980410092)) (q (w 0x233a024c4390f2d 0x9cc483428d8082 0x2dbc2728b38861f 0x158438781b901f2) (w 0x31c06080b30ac6 0x24ec3ce82c1057e 0x7cc0aa830f05d6 0x2412060c041051a))))) (q (q (q (q (w 0x30cc31b430f84e6 0x374387811f008e 0xb04474809b0166 0xbac49d8127061e) (w 0x52c364844b0dce 0x10414680c10f52 0x150c3b1404183e6 0x2002146c0410183)) (q (w 0x14ec401430f996e 0x1c7a1f1c273077f 0x18cc16080f90166 0x49c37883e31276) (w 0x7cc17580410f32 0x1043448155051a 0x237c4a1856c89cb 0x47c2b085ad0a1e))) (q (q (w 0x23a404d80c701ba 0xbac09383e30582 0x52c36883330de2 0x10427288070f32) (w 0x288a020c28d03e6 0x7ce2d68401121e 0x1b140728af10caa 0x250c46c85431642)) (q (w 0x1222146c127029a 0x18a665b84e58a02 0x20d2146c28d1119 0x2164578463387b6) (w 0x124c3b6489388be 0xeac01948958ed2 0xd7424f8c0e912f 0x1fca4a9ca65129b)))) (q (q (q (w 0x258e13989618a76 0x1a4a4b5c53b105d 0x254c4b5496d8a76 0x24e422f8c9f080e) (w 0x13ba4a9c27305c6 0xf4c18d8a570442 0x2534287896b0ada 0x24e45328a0b091e)) (q (w 0x187c49f827305c6 0x25364a9861b11be 0x25ae54d81f90a41 0xb0c2af81b9181e) (w 0x2ac44a680c710ce 0x25b44a986250b6a 0x49c139826512c6 0x2536171893902a2))) (q (q (w 0x5fa4a9cb6f0025 0x3ec0af8315066e 0x299450581b912a6 0xafc47a80c70166) (w 0x24e449d814d0582 0x2534306496385c6 0x5344a1896304e6 0xd9a306c041051a)) (q (w 0x7cc08f494d84e6 0x103c36d87f501ca 0x271c6038c0c83e7 0xafc4fe84ad02be) (w 0x25ce42d845e92db 0x7ce160809b03e6 0x26824bfc94d1286 0x20e43fb840f01ca))))))) (q (q (q (q (q (q (w 0x26c4a1897f0dba 0x49c306894d0582 0x10414682e3029a 0xc4c0598a888c1b) (w 0x1bac26382c1062a 0xb8c49d860d0282 0x20c2146c041051a 0x118422f83d3081e)) (q (w 0x18a624986288c1b 0x254a4bfc28d0181 0x264e5328a0b0372 0x144418c854f11fd) (w 0x2cc38f88fb0636 0x2014171893b0582 0x31c059871f1326 0xf8c16082bf11ea))) (q (q (w 0x1bc44bf82e31276 0x1040a6828d0ff6 0x26d40914041824e 0x8442e685b10c3e) (w 0x7440d6828d844e 0xa3247fc1c50a23 0x126c245497f838a 0x1c1c3b481971327)) (q (w 0x6b40ee85430a7e 0x9b413b865912fe 0x10cc06488ff1272 0x1c1e2a1867a832f) (w 0xc5c09388cf032e 0x1040aa81110216 0x23fe1e68950832f 0x1fd20cbc1971101)))) (q (q (q (w 0x11524a8c45f081e 0x1040cb897f8296 0x42c18a4197911a 0x268622a89998222) (w 0x2afa0cbc041032e 0x7142a1867b0a22 0x233c088810b062e 0x104219812702aa)) (q (w 0x25fc0cb82f905e2 0x65c5b988810082 0x14461fe8c3a832f 0x6e460781d70321) (w 0x15842af80c70586 0x9cc2a382eb1612 0xc5c0cb851104e2 0x446020810b0222))) (q (q (w 0x1a52288c40f0551 0x10342048b9f006a 0x144441c4035881e 0x4441b345118d2e) (w 0x10422a819704e6 0x1152088c0411342 0x4460208111029a 0x4442a183e30ec5)) (q (w 0x1da2020c0411342 0x109a088c5430a7e 0x15842af83f7074e 0x1fc465b87ec832f) (w 0x75c02d816e88ab 0x29434d497f8cb2 0xfe461d40a58142 0x26862498cb70ac6))))) (q (q (q (q (w 0xf060bf80130781 0x42c53680cd04f9 0x15824d4c34701ee 0x3ea4e7c52505e2) (w 0x20c06b49d780ae 0x23cc291827d0532 0x273c01682f9133a 0xc5c41f8a1c84fb)) (q (w 0x21ac1a288910bd6 0x134c16386590eda 0x1b8c28b88f30d3e 0x233c06481110806) (w 0x101c4e78a590a86 0x276e02081ad024e 0x9f64e7827d0cb1 0x27a60668b0316ad))) (q (q (w 0x12e213eca5904f9 0xe0c2358a61099e 0x145c31587b90936 0x3324fac9390846) (w 0x14ec22f87a50866 0xd1c559883f0c32 0x10ec4cf49ff824e 0x27fc36486c18d82)) (q (w 0x49c37387590f2e 0x714219828c93ff 0x26a418b80cd0cf6 0x6b409383470296) (w 0x10ec0728654851b 0x1b8c14686558d8a 0x27fc2a180c91642 0x304020812713b6)))) (q (q (q (w 0x35c00788cc851b 0x158c25181c10732 0x3c42541c185f2 0xf0426781c114c2) (w 0x4240ff852303d2 0x23b4536857d0af6 0x266418a831311f6 0x3032084c3470296)) (q (w 0x70628b890b133a 0x212e00b801301f5 0x7041a288910625 0x101c4e780c90a2e) (w 0x1d8c32a86e28383 0x4240e085431642 0x4260208127051a 0x11bc0eb89f70781))) (q (q (w 0x208407c8a4b062e 0x24e429f853b0322 0x99413982eb1276 0x1041a381090383) (w 0x7fc0dc817e851b 0x29b42be81610ac6 0x266418988fb018e 0xa3416082bf1412)) (q (w 0xbac49d8041068e 0x134425c428d8212 0x92c5f744d183b2 0x276e0f184ba8cab) (w 0x10ec4ffc0e50ccd 0x200c36c87f31403 0x9cc14681270a76 0x42413981fd0212)))))) (q (q (q (q (q (w 0x23ec1a28012944f 0x290c0ec817e9453 0x28a407d815f0632 0x31c4e785630372) (w 0x289c16082bf1412 0xbac49c893b051a 0x315a084c0410212 0x84a146c3450682)) (q (w 0x17444a48a27855a 0x89c64f86250be6 0x219c28084869457 0x245465b85630536) (w 0x1752518c7df0fb6 0x33c55d84d30a02 0x1f7c2a087db1462 0x6b4093875f1456))) (q (q (w 0x26844c14a318fca 0x10bc3128c9f0fbe 0x1f9451882eb04e6 0x260e0d68227024e) (w 0x17ac09182af1291 0x8442e788550b26 0x1d7c4d48317038a 0x26a61a38227024e)) (q (w 0x12f4657807f0fbd 0x1f6c0ae86090afa 0x994217864f126a 0xd1c4d482eb04e6) (w 0x52c34282271306 0x1eb43ec81ad024e 0x10ec31b8af080ff 0x260e36683330faa)))) (q (q (q (w 0x17ac4d4c83f15e1 0xccc4c182c706d2 0x8a43a049838d9a 0x24d43ed89a10fbe) (w 0x49c4c187e48e83 0x28c63e987950dda 0x126c4f483450e2d 0x9b4479862b0846)) (q (w 0x1d7c2a085d50fb6 0x16462c884ea946b 0x1f7c247822910d6 0x2d5c269855d097a) (w 0x15042ea87db0a2e 0xb1c067827d068a 0x33e093875f146a 0x10b422f83e50841))) (q (q (w 0x20fc1e7890f0c32 0x26c08f8a450b5a 0x25fc104806f01ae 0xd141d984db00a2) (w 0x148c38b82990732 0x49c05c856114f6 0x1f643eb87ab0a8e 0x1b34072843b0f5a)) (q (w 0x99413882eb0dda 0x154a028c15d0fa6 0x10ec1148051080e 0x1b3449a87db05d6) (w 0x9cc09387d30dda 0x1f7c1448cc280a3 0x9cc132893500a2 0x1fc0aa8a31019e))))) (q (q (q (q (w 0x1e5437687d3035a 0x832028c1090faa 0x4842d8848b0b9a 0xc5418980dd038a) (w 0x24543ed872d0636 0x89c51585410fbe 0x1bb4093814b0d0a 0x49c4c187d30872)) (q (w 0x1bb43e987950faa 0x47c06e88e880df 0xc6c38b86370686 0x158c47d8c7d0372) (w 0x26c06388a70ac2 0x24ec16082bf1412 0x10e4037875f05d6 0x1eb40d681270fca))) (q (q (w 0x4243ea86ed0fa6 0x198c565406f80a2 0xc9428b88f30a12 0x175203fc75f0baa) (w 0xd1418981ff16ae 0x1fc17882f90e2e 0x6e451440cf8ebe 0x31c45389cf0ac6)) (q (w 0x24ec16082bf1412 0x14403780cf05d6 0x5aa028c1090fb2 0xdac16b82d3065e) (w 0x33e21d889280df 0x1b02084c8dd0d8a 0x1444404209881e 0x10bc1638948841b)))) (q (q (q (w 0x20aa13ec2270be6 0x1a3a169c8310992 0x32192c6910992 0x253410643b388ce) (w 0x10ec4b9420d80a2 0xb9c16e84a88843 0x1a3e1a28c0a8953 0x129a449c1e30971)) (q (w 0x12b41b348dd80a2 0x3dc0ff81e90966 0xc5418988fb0afa 0x1b6a474c999068e) (w 0x25fe09386fd1402 0x2052254c4a90581 0x14d44bf492f925e 0x14410688dd11d2))) (q (q (w 0x164c578420d8082 0x23a6114880091bb 0x836028820d11c5 0x3cc20b841b11fd) (w 0x22a4090845f08c2 0x17c405580a7107e 0x2ae1d78c830bd6 0xc4a1d7c2730e61)) (q (w 0x154418d85971472 0x189422f83af0a96 0x1f9421c822704fa 0x152e199854a875f) (w 0xebc342814b0d9a 0x49c3f284391106 0x220a2a8c7e30f2a 0x31f41d948ff80a2)))))))) (q (q (q (q (q (q (q (w 0x15ec07b88a70d1e 0x266418a88fb0afa 0xd1c29887e104e6 0x1f8c3d687d902aa) (w 0x1f543e986ed0aa2 0x23fc0d68051041a 0x25fe02b88a68767 0x852500c0b30162)) (q (w 0x41c0e28a318b2e 0x26441a282c70302 0x9cc50084a90582 0x23fc1d985310fc2) (w 0x1f4c37687e30aa2 0x8343ec87d50f2a 0x14609381ad00a2 0x2c8a106c6610625))) (q (q (w 0xf0425b43b3902a 0xd142e444b7981a 0x17261a28c048aa3 0x4c330c15f057d) (w 0x2cc61748ff801a 0x2cd2500c2eb1272 0xc5432c82730aa2 0x114c464455191da)) (q (w 0x15421cac395072e 0x262229c173068a 0x1fc21ffc07d07fe 0x1a1a51cc8330872) (w 0x18da520c6970872 0x2e6437f4a438666 0x1b5c19988329493 0x21ac1b68b911497)))) (q (q (q (w 0x84a527c5eb06d2 0x17442da89490556 0x2aa155c2270be6 0x135c62b40ab859e) (w 0x12863da87fb0942 0xc622d5c5ab0bd5 0xdb252dc3c11096 0x111430045ab8b56)) (q (w 0x10cc23044458892 0x18944c482c28893 0x7140c082149313 0x9cc08389910b2e) (w 0x297606e8a948b2f 0x152e367854b0fed 0x190253fcc0f0951 0x1fdc540c323015e))) (q (q (w 0x2a263be87610d0e 0x20cc40787c302d1 0x1dfa0b4c78912ee 0x201c3b186891502) (w 0x2a0607a86668f87 0x236254cc5430ead 0x2a7e54c8a810872 0x6b40938a890f86)) (q (w 0x31943b547c380a2 0x44433d8327044e 0x2c8454c85430192 0x49c544c0e7035a) (w 0x223402880e70f86 0x2c823e1c05101ce 0x1b12551ca991502 0x2a0421d8ab18a86))))) (q (q (q (q (w 0x2af60608a991642 0x52c4468acf81ce 0x14407381270f86 0x1be45f78b7e8f87) (w 0x320a446c2210452 0x2b9e3fa8687059e 0x14407387c31101 0x3d421d86668f87)) (q (w 0x2bde44080e695eb 0xcc23e1c7c3119d 0x48c498832d034a 0xcc611386411906) (w 0xcc404d89891369 0x1ee2198c2270872 0x18ac06384231506 0xcc43c7851711e6))) (q (q (w 0x14fc29d87850f16 0x39c093877d0dca 0x19f43bb870905d6 0x262602887c3035a) (w 0x27fa581c9ff0d8d 0x49c3be8b1596a2 0x2382591c6c701ce 0x84c195832f034a)) (q (w 0x173c2f8836b06da 0x52c59186e4965f 0x280a4c4c0511312 0xc96348868d064a) (w 0x1a463438a411501 0x209441b874702d1 0x20b429f853b07a6 0x1fdc43d8c6500d6)))) (q (q (q (w 0xc743e7881b0e66 0x1a4411389250646 0x5a61758547035a 0x158424e849f122d) (w 0x245e17589390ac6 0x197c21183830f71 0x2c8e49c88f30a2e 0xf4c2be84c9105d)) (q (w 0x2a04636806b0866 0x204c3f9869310f6 0x14ec591872b0f8e 0xbac492831b063a) (w 0x14fc0e58324966f 0x16b412d88b50616 0x31c07a887b0582 0x20f411389170d0e))) (q (q (w 0x5a459b822112ea 0x39c0d6812702aa 0x26243e182eb00a2 0x96c43889bc864b) (w 0x1fdc4d5883d8c6e 0x250c48e8a810d9e 0x247629f87ec922f 0x88411487f11366)) (q (w 0x1b3c1908925035a 0x3343294b37835a 0x1b5259ec4ab0636 0x8a436b89b30a7e) (w 0x10cc21d8b3d0442 0x245c59bcb371502 0x6b409383250296 0x1f0c175805101ce)))))) (q (q (q (q (q (w 0x231c37b43259312 0x1bec546819b0df2 0x292429f853b0dea 0x123c3104b3d8dfe) (w 0x23cc31584070c43 0x3a43044b3f83fa 0x2dfc1aa84d70afa 0x55433a8b3f0df2)) (q (w 0x2cfe3758939024e 0x101c29d88f30df5 0x2cfc0a586bf1572 0x49c3778b3d111a) (w 0x39c0d68989064a 0xc963e182eb00a2 0x26cc446c53f0ff9 0x12ac11082291002))) (q (q (w 0xbac09388070646 0x2c8c40149898fce 0x89c255853b0636 0xbac093868902aa) (w 0x29844e74b3d8fce 0x200427b84a109aa 0xc8425582210452 0x262459e814b0da2)) (q (w 0x39c0d681270fce 0x1ed43e182eb1272 0x1bc402883250efe 0x89c0774325864a) (w 0x14447540ef881e 0x10d445f44a1864a 0xf344a4845f05ae 0x1ac2f5861907a2)))) (q (q (q (w 0x1a5c207887b107e 0x206c39988390fee 0xc8c18e831f0f9e 0x2ab420786488d2f) (w 0x1fa438c87af0fee 0x21f409087f50d0e 0x17ac2f8883f1152 0x1a5c44f836b015a)) (q (w 0x1fd2348c691044e 0x2d54540854b8a96 0x1a4609386910296 0x1aa34bc18f1769) (w 0x1cbc34a887b07a6 0xc7429a87cb102e 0x14d463282d2917f 0x98418d88bf0afa))) (q (q (w 0x9862538a810866 0x986130822704a9 0x10ec169c5350db5 0x52c2538a81117f) (w 0x49c250869104c2 0xc9402880e7035a 0x25ca250c32511c6 0x163416184450136)) (q (w 0xcbc16382d70302 0xdac1b682130656 0x128419288ee85af 0x31c5528562864b) (w 0xbac16082bf1412 0x7144e1879e8943 0x1e84108853f120e 0x21ec2d885cd110a))))) (q (q (q (q (w 0x1e7a348c1270f2e 0x1e8429f89070e8e 0x128412d830b0396 0x16b445a869112ee) (w 0x1e5c07a812710f6 0x52c57a86c88617 0x6b409387970616 0x1dd43cc87c301ce)) (q (w 0x39c2608051064a 0xc94373832500a2 0x60416382c280a3 0x158a0a5c21306da) (w 0x23ec0b2430b8926 0xc961398c2d095a 0xa2c156876511c1 0xdac0ab81a503de))) (q (q (w 0x17ac10982111292 0x4ec2d8883f0b9a 0x1d820abc2270a8e 0x3c2156c7d3015e) (w 0x19243b940f18a7e 0x32420188a91646 0xc5c0e282110b9e 0x162c3b280dd044e)) (q (w 0xab4056807501e6 0x2bc3ad87050242 0x4ec05c81570246 0x2884390877281e7) (w 0x1da40798347067e 0x55c09182ad015e 0x3ce078813b0172 0x128609d82af0b55)))) (q (q (q (w 0xd1c3f28a2b09d1 0xaac33684a10636 0x89c07880f30ebe 0x2e40ab8123055a) (w 0x2bc55f40f18276 0xbe42d583430e2e 0x48c07882c705e2 0x4ec05c822702ae)) (q (w 0x3c4383868481e3 0xc944b040f1835a 0x3ce3e982eb1276 0x55e113813b1249) (w 0x24ec0e088fb0321 0x24544f041c185d6 0x128621c8c9f08be 0x12f4657810f0fbd))) (q (q (w 0x1f943048a6d0afa 0x1eb43ed815d0942 0xc9407989350382 0x189432781570636) (w 0x24ec09d822704fa 0x702079c2eb1272 0x1a14175893b064a 0x12860c78a50821f)) (q (w 0x6c34686930026 0xd0c500853f0a76 0x3cc342810f067e 0x3c4175893b1272) (w 0xab457340f1835a 0x1442079c13b0ec2 0x4ec49d82a9006a 0x11c43db80ee806b))))))) (q (q (q (q (q (q (w 0x29fc5f3873502b2 0x26c18d834312b2 0xb9c16e8c830b56 0x4ec2538035058e) (w 0xc941b34035844e 0xd1c2d582c71276 0x89c441813b006a 0x24ec1924035835a)) (q (w 0xd1c3f085ab058e 0x1f4c3f183af0a62 0x220c09d8227006a 0x9543424035835a) (w 0x1b1201ac0f1006a 0x252405785eb1352 0x117a077c13b1906 0xf4422285f90812))) (q (q (w 0x1ac2c6816b079a 0x1894195832f0596 0x2acc15586411906 0x1ebc3678761055a) (w 0x89c09d87e90e32 0x43e46e8b2e81e3 0x4ec3b287050d8a 0x2e411380f10a86)) (q (w 0x1c1c2a38035035a 0x1f9451a807e81e3 0x25241b582c70666 0x89c578883f0bd6) (w 0x3c434287d30d9a 0x1fe01a813b035a 0x1ac360858d0c85 0x205c39786db065e)))) (q (q (q (w 0xb2c16486410f96 0x3bc0578ab3059e 0x2aa035c2270276 0x1c543f186cd0876) (w 0x4ec03587ab0fae 0x1a54104867280d7 0x3cc084806b0d0a 0xd409d81ad00fe)) (q (w 0xf440d7802880d7 0x161403480670b32 0x37c08080e1015a 0xc6c09081230b56) (w 0x2cbc0ab859f0b26 0x1fa438c87af0d9e 0x89c153813b0172 0xa61758547035a))) (q (q (w 0x1cac36c8813021d 0x55c18d83250a76 0x89c15380b90052 0x24ec2a3813b035a) (w 0x164c597402985d6 0x1f4c08786cc80cf 0x151c01487d70e2a 0x6b411382a70172)) (q (w 0x17ac16b40298276 0x2aac2d8883f0b9a 0x103c42b83d1088a 0x1ebc36787f512a2) (w 0x89c09d87e90e32 0x1cbc5974069835a 0x117c2c9840f102e 0x1a4169843b15e2))))) (q (q (q (q (w 0x189411382a70172 0x1a609d81ad04fa 0x17ac2fc806f1291 0x20fc20d8417079a) (w 0x10ec578845f08c2 0x1c543e987e30d9a 0xa403487ab0fae 0x6b4113827d0c4a)) (q (w 0x2b2c64640298276 0x1a12034c51711e6 0x19cc343843b13fe 0xd4035813b0052) (w 0xd61c184868053 0x1ae2b1848f09dd 0xb62037c40708b2 0x83203fc28b034a))) (q (q (w 0x2be19f80ab84da 0x10e451080cd0ee5 0x1fc44f40df8866 0xf54114886b1262) (w 0x17e42de85db0c0e 0x1024200842b076a 0x186422f8461081a 0x16b441f890f0bd6)) (q (w 0x3862a1813b0246 0x21ac109807f06d5 0x7a4523407f8452 0x11a42e5805715c6) (w 0x1fc3b68abb1406 0x18942ed85f30ba2 0x38405689b50b12 0x1d6c06f866701ba)))) (q (q (q (w 0x32408887650e0a 0x6b405c8b210a86 0x1fe2a380650276 0x21aa070c2f10511) (w 0x16c42e68229144e 0x2ba077c83f0bd6 0x330c3a382890496 0x3142057c7db0fbe)) (q (w 0xad415785ab0636 0x2bc11480ef0246 0x1fc3af85d50a82 0x27a2057c13b035a) (w 0x27fa078c8f30846 0x32459086c501be 0x1fc01440df8a86 0x330c0708cb680ff))) (q (q (w 0x2bc2070c7db0fbe 0x150428b80e101de 0x1b344c187e50baa 0x2bc03f87d30ebe) (w 0x220c014813b035a 0x30b40b284ac80ff 0x75c61140af84e6 0x229a077c0f90e2e)) (q (w 0x3e4057819100b6 0x642079c2eb1276 0x153c139893b00ae 0x3ba080c13b05d6) (w 0x117c20388ab14f6 0x1f7c114842f0c4a 0x10e449a87db1342 0x99408087d30fca)))))) (q (q (q (q (q (w 0x6b4079854f04e6 0x3be17589390276 0x16c4bf83470381 0x24ec07783471646) (w 0x24ec4eb40ef85d6 0x157a080c2eb01e7 0xe0c2358c7d090a 0x12b405789c70746)) (q (w 0x1b62084c27314a2 0x43e29d87f313fe 0x24ec09d81010212 0x1fc0778b5505d6) (w 0x9cc3a041018052 0xccc08f809b0582 0x1b343f280e51486 0x6b45aa81010fa6))) (q (q (w 0x1fc07782eb0276 0x10ec36c41018052 0x212a084c53b0fe6 0x11b45308a7b139e) (w 0x134444984bb099e 0x3ec02380151272 0x43a0abc2eb1276 0x47a084c1090276)) (q (w 0xffc06a809b00ce 0x151c09d80b90ac2 0x154a033c22901ca 0x19a0acc43b0276) (w 0x8a40ac8407139e 0x254a033c2eb054e 0x19c3ef80e10caa 0x3ec0ab846f13ee)))) (q (q (q (w 0x1b3449a87db1272 0x1a43eb87d30e2a 0xc5a033c2eb1276 0x55e1a280e183ae) (w 0x101c4e78a7b0025 0x55c621809b0842 0x1f6c0338ca7114e 0x4243e986cd126a)) (q (w 0x24e4077810100d2 0x6b402882eb1276 0x19e03f80290276 0x2a1a034c0f91581) (w 0x16c0b240ef8686 0x3dc07c8273095a 0xd9c02d80688203 0x2c44b641018202))) (q (q (w 0x303425482e708ce 0x2f2c18a847b0686 0xd9c084ca7504e6 0x56639887e282af) (w 0x426080810902ae 0x9c402b8367114d 0x154418a846704e6 0x40453a8109068e)) (q (w 0x2400580fa8203 0x55e5aa854a8213 0x4ec0ab866702b1 0x21ac52541af96aa) (w 0x20fc52741c186d2 0xe4c36f84dd0242 0x32342348485111e 0x2c45388089131a))))) (q (q (q (q (w 0xb1c601805701f6 0x4ec0d681af01e6 0x165a104c10901ba 0x9cc51480fb0162) (w 0xd14163813b035a 0xb9c1ca82dd1096 0x1a3c13889d684fb 0x212c1a2827d166a)) (q (w 0xe5407982e705ba 0x1fc03381010412 0x14d445340f38052 0x2f9a104c93b0c2e) (w 0xa6213ec7170a6a 0xa2606c80d107f6 0xae01580b31412 0xae01580570411))) (q (q (w 0x55c07283670d99 0xb741d18273035e 0x19c080813b0056 0x3cc028802900fe) (w 0xae080802a82af 0x114c0d7c65914b5 0xe5401582e705ba 0x19c08080f302ae)) (q (w 0xa603f802900a2 0x319a015c34301c1 0xa22033c00d002e 0x2cc50482c3003e) (w 0x2400580fc803f 0x38600980fc80ff 0x382079c05701f9 0x2a7c59040e1802e)))) (q (q (q (w 0xf220abc13b0203 0x117c2198ae1040a 0x186406a840714c2 0x48407e883f011e) (w 0x37409d804d00ae 0x24e403f88cd18de 0x34404780f28413 0x233410480e1005a)) (q (w 0x39a104c93900fe 0x15820abc02902ae 0x2224530802f0a4e 0x1c6c540870a8513) (w 0x15c02d84330553 0x29845bc42ab8232 0x23c570844f0c12 0x3cc026835502f6))) (q (q (w 0x2334637813b1512 0x4342bc407f80fe 0x3ce240847f1192 0x38610482f901c1) (w 0xd4c144844f0af5 0x382086c2f10a4a 0x31bc079810d00fe 0x2da03fc13b1512)) (q (w 0x5415440e18042 0x226c06440f3801e 0x23c1ef82790413 0xd540268113012e) (w 0x137c2be411382f2 0xe240798aa10866 0x3ce1c180150032 0x128c06c800d016d))))))))) (q (q (q (q (q (q (q (q (w 0x15842918399005e 0x822154ca610ac6 0x9e4154839307be 0x13c08a420981ce) (w 0x36c2128a610c12 0x8240478017005a 0x6457d80c88413 0x82213cc3830702)) (q (w 0x8260738279021a 0xbe4154c543157d 0x1fc089810d0412 0x4ec07382791512) (w 0x1fac2198a8080ff 0x4ec03f88c90f06 0xa4028815701ce 0x13c53080da80ff))) (q (q (w 0x23c00b8115005a 0x19f4198877c81b7 0x5a438487770f1e 0x44e175813b035a) (w 0x21ba07ec04301f9 0xff42284157810e 0x8260ab80fc82d3 0x9e603f82eb0052)) (q (w 0x1c2c156c4391501 0x5400c88bb0e36 0x1c2164c13b001e 0x25c1008399005e) (w 0x5a402681150232 0xbe49c8a610ac2 0x13602b8c3902dd 0x1e2c41b88c7105d)))) (q (q (q (w 0x4ec0d6853b1052 0x8044a2827509b2 0x23c0588c810582 0x24e40178393009a) (w 0x279a017c2c905d6 0x24e40ae84a30cb2 0xff408b404d85d6 0x15840268399012e)) (q (w 0xa2453083590ac6 0xd62038c2eb1272 0x46602b82ab02e2 0x3204160829706b1) (w 0x4620b4c08f0162 0x5a4164813b1872 0xbc0388393009e 0x14413c82c90226))) (q (q (w 0x1fc175802901ce 0x279c15e80d8805f 0x148c1cc815d0756 0x24e453085630ac2) (w 0x136c2be404f85d6 0x3192038c355089e 0x1c2c38d87c1044e 0x5400c8aa10036)) (q (w 0x2ed2089c383001e 0xd540388b23009e 0x13e175817902e6 0x158c2b0804d154d) (w 0xbac49c8a61139e 0x23cc0dc8bb4809b 0xbac10441198ac6 0x2541a9803e82d3))))) (q (q (q (q (w 0x4c006815e807f 0x24e44798119176a 0x9e632c88fe8413 0xb0c13f81b90c55) (w 0x12c08a80c30582 0x82413c846702da 0x12e22782eb1272 0x5c16181b701a1)) (q (w 0x23e025808f0162 0x134227803f02d2 0x24e409d8113009e 0x640c8403f85d6) (w 0xd540278b23002a 0x36c02540c385d6 0x434026844f02d2 0x60a025c2eb1272))) (q (q (w 0x17fc2fd831b0452 0x4ec12889f701e6 0xe0c55087c10396 0x3c00c80150e16) (w 0xd4c08b40db835a 0x10cc06d817f012a 0x31bc385871b1502 0x12c00780150032)) (q (w 0x4ec0d6803f0186 0xa40738051005e 0x58c330402f80fe 0xbac49c808e807f) (w 0xbc09d8ace8097 0x2c0c3be407f8052 0x4ec48b8b550276 0x2c54363408f85d6)))) (q (q (q (w 0x6b459b813b0efa 0x1fc04782eb0276 0xbe01480e7005e 0x14d43fa82ad1071) (w 0x23e09d807f91d6 0x13bc1b681b10921 0x16c441f893f0bd6 0x11642fc88490c5e)) (q (w 0x205c3e5840d0806 0x14fc3fa8437086a 0xdb40d8816a812b 0x24fc2f585f909d6) (w 0x26ec2d8883f079e 0x205c3e5813b1092 0x257441540c38e5e 0x19641078a7701b7))) (q (q (w 0x239c16081a1034a 0x3ce40c82a7058e 0xdb42f5883f10f9 0xc0c061809b01e6) (w 0x15ec2be851f097a 0x205c18d831f063a 0x10dc21a80f50e5e 0x14fc1b3843b0db6)) (q (w 0x1fd45408433012a 0x20aa04ac1ad0276 0xb745ca8be714ee 0x4ec25582c705ce) (w 0xb458083ac8187 0x13545f38399031e 0x20c428f851d09ae 0xc6c04a857b0afa)))))) (q (q (q (q (q (w 0x2e443c83670186 0x20640d6808f04c2 0x10ec36d84330f9a 0xb63fa813b1502) (w 0xb741a982690549 0xe645f380970a3a 0x21e41b3819f092e 0x13dc26b84d509f2)) (q (w 0xb411082291062 0x1fd4540843b0db6 0x6b404788190f9a 0x39c47585350276) (w 0xa6014802f15ee 0x1c7a016c03b0761 0x200c653827311f6 0x24ec29f853b0ffa))) (q (q (w 0x23e06087d4805f 0xbac01740958052 0x1f54402831b012a 0x15c38f40978052) (w 0x2e6175805b1276 0x1a241f188710c81 0x25c3ea81ad0172 0x254014880505d6)) (q (w 0x10f41cf8630812f 0x13ac2b584ed087e 0x150c3ea40c38ade 0x52405c809481e7) (w 0x25e0148805012e 0x58205cc2e7146d 0x43618988fb1412 0xa43ea8535012d)))) (q (q (q (w 0x44e63f8c56812f 0x88411489b31001 0x14fc17587fd0956 0x1f9c3ea832311c6) (w 0x12c57080fc822b 0x15ec2be8c7f078e 0x1ed4027804d089e 0x45407ec80711c6)) (q (w 0x25c3bf81ad00a2 0x15aa08bc0950052 0x193c33680c3051e 0x72c5ca84bf161e) (w 0x12b2061c2290646 0x1c7a0b4c2c10162 0x315c0b482751516 0xbac23489f713f2))) (q (q (w 0x32dc12581128307 0x30c40082511366 0x200c02d81830ffe 0xbac29f853b0ffa) (w 0x1f543d981ad0a8e 0x52407e88e30fce 0x1dfc0288095022e 0x3ca07ec029012e)) (q (w 0x3c41df40f38052 0x45440388e305d6 0x1b4409680f30ec6 0x1dfc3ea81ad01fa) (w 0x1c7a079c029012e 0x13402581570086 0x315c17384670f6a 0x201c471835506a6))))) (q (q (q (q (w 0x1dfc0d68051022a 0x2540798029012e 0x92c63f83588097 0x30c40089b3196e) (w 0xbac3bf87b3100e 0x27d462b404d8ffa 0xd541a988f303ce 0x16c0c187ff009a)) (q (w 0x14ec17587fd1006 0x52429a88e30a7e 0x1f9c3ea81ad0096 0x2540798029012e) (w 0x145c114830e8097 0xbac3fe88030956 0x4b4471853f0a76 0x25402586d106b6))) (q (q (w 0x6b43f380f30636 0xa404b877f0faa 0xc1439f82148053 0x13601488d08097) (w 0x14ec08682730df5 0xbac49d86ed0dd6 0xd9c0ac409591de 0x11ac0cc8164812f)) (q (w 0x1b9401480948187 0x158204ac029009a 0x17ea079c2f10a36 0x2cb200ac0150032) (w 0x1c5a07ec343067e 0x23643f24113867e 0x4460888cbc822b 0x12fc47e84071335)))) (q (q (q (w 0x50c39686f90452 0x63c07e86bf0b36 0x1bec0cd8a510dee 0x2dcc29f853b0dea) (w 0xc6c37686ff11de 0x1f6c29d882081fb 0x194c3664117926a 0x3f607e86e08293)) (q (w 0x14ec37a82b70df5 0x23bc5b98b2d0a7e 0xd041a281578dda 0x13404a802901fa) (w 0x17fa026c0290dca 0x256009800d002e 0x3f641684390fdd 0x28940c1cb57022d))) (q (q (w 0x67e4d986f88323 0x88411488ef0dea 0x39c29f80290dc2 0x1ee20d0c04d0602) (w 0x15842af8423090a 0x9a4027815683cf 0x79c55c82bf0d7e 0x234437583010dde)) (q (w 0x2dcc47984070a2e 0x1254477404f91de 0x82629f86f516e6 0x25e4463845b12f5) (w 0x193c33682090df2 0x13c37f8323161e 0x1bec0cd86f70396 0x6844688b730dea))))))) (q (q (q (q (q (q (w 0x1b84073853f0a76 0x13418080510052 0x13e4a1856e809b 0xa6014804d0de1) (w 0x143425680890629 0x1ee455d857e809b 0x146c2af40518a2e 0x92c59c82f10343)) (q (w 0x82624989b304a2 0x1e52128c029119d 0x986014879f0a7e 0x1b2213fc5010abd) (w 0x72c3814289825e 0xaae0978420851f 0x27cc59c80710d92 0x2a0c568849b0136))) (q (q (w 0x18ac028840714c2 0x1e4c175890711e6 0x15a2028c7970f3a 0x10b425f83d7141a) (w 0x82430986650f46 0xa3c58e85e30bba 0x9cc3ba80f51502 0x1e54175816904b6)) (q (w 0x1e5c3cc84390dce 0x1dd406e854e80e3 0x2c742808a810cce 0xbac3cc8209196e) (w 0x3212104c7970dce 0x1dd412d828f12ca 0x2c72164ca51057e 0x22a4387845f00ae)))) (q (q (q (w 0xb04203866b0162 0x143c28085630ad2 0x12fc16481e7090a 0x1c423282090f46) (w 0x1443d48439120e 0x1e541758ca70f32 0x1cec373825104c2 0x14601487970f42)) (q (w 0x9d438781db1385 0x27dc4fc81691672 0x329c028890708d2 0x984128802905d6) (w 0x1e9c29a879480a3 0xf02014c02900a2 0x14e43b4405183f2 0x2f143b740718a7a))) (q (q (w 0x7e4537407180e2 0xc6419c83c083b7 0x5c2564209862a 0x21ec37b42518cb2) (w 0xd2c60642618f0e 0x175c57842c9869e 0x4e433942cb8876 0xd2c5f342cf825e)) (q (w 0x196410642d7869e 0x924055824f0492 0xb6661f86f88157 0x141a181c6590959) (w 0x1bfa182c2970546 0x72c413430f9746 0xad433d43198f12 0x84c09081250272))))) (q (q (q (q (w 0x2b6215ac5d10b6a 0x193c4bd432b866e 0x1f7c37687dd056a 0xd2c56c432f822a) (w 0xd561238c568663 0x9e60bf801704f1 0x2e424b80c50385 0xfac2bd40b9831e)) (q (w 0x9e2062c0970a3e 0x31606283599232 0xd6e0ba817904ad 0x80c45484490af9) (w 0x54452a43898b9e 0xb3c57986748757 0x22d40e5804a875b 0x12e2d885cd0b5a))) (q (q (w 0x22121d7c1cb0bbd 0x12c2e6831b0eaa 0x32dc088404b8b62 0x11a418243b19102) (w 0xf021dac0c90222 0x303425a84bb08fe 0xf1e09789bc877f 0x1b421e4c15115ad)) (q (w 0x2c40af43cd8256 0xf4616082bf1412 0x220a1eaccc10ef5 0xa8c1d843e38722) (w 0x53401883b186be 0x40446843eb8052 0x98613087ee87f7 0xa41bc8bb707d5)))) (q (q (q (w 0xffe17b888287d7 0xfae01483e307d6 0xec420bc54315bd 0x8041b783e30062) (w 0xaa21d8c02907d6 0x1db2154c34f0696 0x49c1fd43eb8a86 0x1afc62d85e487f7)) (q (w 0x106e37786f70dca 0xc3c20d812f1561 0x1bfa187c9430062 0xc3c080841b8836) (w 0xaa420b894307d6 0x6b41d880c10062 0xa2187c0310052 0xffc1b943e387c6))) (q (q (w 0x105e1d6810087d7 0x94e1f5825311a2 0x3221f5c3ff13a9 0xa41ff888101e2) (w 0xc3c018802907d6 0xcc41aa868887d7 0xcc6093812b06ee 0xdd21aac3ff136d)) (q (w 0x30401883fb07fe 0xa418783eb084b 0xb2425a430f8062 0x12dc323804487d7) (w 0xff42408c010492 0x13241f5857d0af2 0xec41aa8028808b 0x114129803086ab)))))) (q (q (q (q (q (w 0xd541d88029061e 0xa2022c0310182 0x95a129c0310552 0xdd41b981510c16) (w 0xc3c12983ff0553 0xefa022c0450052 0xfec5318201076a 0xc3c01880291106)) (q (w 0x94e01880c1008a 0x11412984250061 0x16fc44140458052 0x95c1ad81da84a7) (w 0x3c41ba837302a2 0x94c441833d05ee 0x76e1f18029008a 0xce457485430e2d))) (q (q (w 0x94c014430f866e 0x2ac65c4355808a 0xdd41b989390082 0x1140ed830f05ee) (w 0xcba055c8830052 0x1f7c34280e507a6 0x88436686ed0fa6 0xdd41b981510082)) (q (w 0xc3c055835507fe 0x76c0228029035a 0xcac50c81ae8157 0x4446588aba861f) (w 0x24e418780410ebe 0xa402281db05ee 0x2ac02282531106 0x8040d740ab8052)))) (q (q (q (w 0x24e41958a6306ea 0xf4c16541af85ee 0x1b3437687d30fbe 0x54402082538d0a) (w 0xce464742cb824e 0xb2c0d78882865f 0x2ac022802906aa 0x322022c08f03b6)) (q (w 0x126c08840ab8c56 0xa402282f30156 0x32e2055c8830062 0x275407880c98192) (w 0xbcc0558883067a 0x2fb2055c029008a 0x220a0edc69f13ea 0x4e408043559362))) (q (q (w 0x16fc01888d10e0e 0x37c20b41018792 0xf2408083ad11a2 0x8ac15a862481bf) (w 0x1f7c34280e5193e 0x37c36687e50fa6 0xf2408083ad11a2 0x1140d6888306aa)) (q (w 0xd7a022c0ab0052 0xde41b9814d0082 0x116022808e8157 0x37e1a7834b04f1) (w 0x37c1b982490189 0xb8c1c889d5072a 0x3ea062c029008a 0x7f2080c31511f6))))) (q (q (q (q (w 0x2c0a078c0f1021e 0x12c62a410f9502 0x23bc087877d0fde 0x49c0788529020e) (w 0x15f42bc843306ea 0xb8c4ea839501be 0xaa40fc835b035a 0x3141b982570406)) (q (w 0xe5406f837502a2 0xa402282e313aa 0x314093815104a6 0x27541ca80df06ea) (w 0x12e014804505c6 0xe441bc80b910f1 0x12c02282e3049e 0xadc36c40b98052))) (q (q (w 0x14ec29f843b0daa 0x216462a40c5821e 0x1a1c15ac45701e3 0x101c062877d0fe2) (w 0x3161d681750232 0x6cc50980c70585 0xcf45bd8375037a 0xf2417189d5018a)) (q (w 0x46645f810e818b 0x1fd4343840f0569 0xeb408c877d0fe2 0xcf419280968233) (w 0x55c06281191276 0x27541e4817302ea 0xa4022804b05c6 0xeb405c82530172)))) (q (q (q (w 0xb8c4ea804b0792 0x238a025c029008a 0x12c01480b98722 0x3194017877e818b) (w 0x88406282a90ffe 0xe5406f83730662 0x1b443f387d50de2 0xa402282e313aa)) (q (w 0x2232017c04b0e8a 0x8440e287d503b6 0x173405c88011076 0x1f9c0958af10b62) (w 0xf2434489d50da2 0xa417187450de2 0x238c022802f0096 0x2ee41ba402f8096))) (q (q (w 0x2e65dc89b68097 0x1afc1948b870779 0x466020830e818b 0x46437280c511dd) (w 0x1bb437983ab0cea 0xb8c05c802f0dfe 0x1bd2062c029008a 0x106c0fe819b0a7e)) (q (w 0xb8c05c86ed1492 0x1040d741578df2 0x31447781570083 0x11417186ed0172) (w 0x25a05cc02f0052 0x12041cb89390f72 0x26dc1a68279181a 0x18da062c2e30c8e)))))))) (q (q (q (q (q (w 0x1f943bd887b0652 0xeac1d6810f0d9a 0x18dc62a415785c6 0x1df436787f70652) (w 0xb8c1d583ad02ae 0xd74607896282af 0xb8c49c8157061e 0xac42d64157818a)) (q (w 0x26ac194887b04b6 0x1b343f2877b02b2 0x103c10e41db821e 0x94e36e86c70db6) (w 0x20e43c683290995 0x117c1ed840f106a 0x22d44878619085a 0x39457885ad107e))) (q (q (w 0x3c44a842a984a6 0xeb40ed877d0fa6 0x25340f9881c81e3 0xeac1d689430232) (w 0xc6c159411985c6 0x16b40ac8273064a 0x1f9436680e50242 0x24ec08c81db8fa6)) (q (w 0xeac1d6815701e2 0x3144a180b905c6 0x4660178029008a 0xa8c0ce81e70291) (w 0x7c12382790392 0x4bc1d6837906ea 0x24e406280b9024e 0x7e014804505c6)))) (q (q (q (w 0x55e4d583291079 0x79e3be86cf0fee 0x1b343f281570ef5 0xb8c00f81e7021e) (w 0x11406289430172 0x6ba00fc02f0052 0xbc062801f0596 0x7e08c8029008a)) (q (w 0x4bc0abc2d30d99 0x129c06282a8835f 0x96c659816883e7 0x2c1c4d587dd02b2) (w 0x1f943ef877b07aa 0xb8c0d781f30d9a 0x11406289430172 0x7c08c802f0052))) (q (q (w 0x18fc12383588173 0x2e416583790656 0xb8c0628119003e 0x7e0178029008a) (w 0x132a05cc53f0d19 0x16b43c28825116a 0x2e409c81230a7e 0x4e410e40b9923a)) (q (w 0x1f4c3bd8685018b 0x27dc5c680b90fca 0x284c2af84070a02 0x10e42c7878e8173) (w 0x20fc45a86190c1a 0x95409c81230b5a 0x4e46684119894e 0x1f7c3bd868507a6))))) (q (q (q (q (w 0x23bc08c87e50fa6 0x2ed404d825b0172 0x6f40d982c3057e 0x26dc1bc831b049e) (w 0x5d4171814d13a6 0x31c1ba40b98792 0xef450982c30636 0x1afc05581bd0366)) (q (w 0x1bb437f867511de 0xf240b9817505c6 0x31c52886688233 0x284c2af82c310ce) (w 0x5d417181bd0366 0x26c4165415982e6 0x56452b837906be 0x6be0b9817505c6))) (q (q (w 0x6cc15f894d01e1 0x5cc0ba82e30156 0x6bc08c83c91286 0x3c449d81da83e7) (w 0xeb408c81af03e6 0x7c1e480b91286 0xbc014804505c6 0x2e61248372803f)) (q (w 0x26c12d864b0249 0x315c0d982c3057e 0x1dfc18d834d01ea 0x5344e989b706f2) (w 0x98a078c2e30c8e 0x28442b6807307d2 0x237c08186571446 0x16b42d388b5121e)))) (q (q (w 0x1ce194812b15e2 0x315c14b805707a1 0x5441bc8375048e 0xb8c15380730d12) (w 0x1b4449689430f6a 0x1bc43f3880701e2 0xbc0d6801f008a 0x1dfa039c5470052)) (q (w 0x3c43ea80730082 0x6b400f86f10fce 0x238c0148045005e 0x238a020c1ad003e) (w 0x5d40b980ab02b2 0x3c43ea82e30082 0x7c02286f10fce 0x7e014802f035a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,297137347494770285183347638311),(3,480499473145944359174848778923432426545168),(6,1026919682631073927),(9,1026919682631073931),(10,126456924520550),(11,1026919682631073939),(13,657604719695413264),(15,1425561),(21,842268248611438731),(22,1486246156249423899),(24,12483739734),(26,15571148995),(27,837757502158413910),(30,100065759379479),(31,7158165463545855164550),(36,864759854442192960),(37,7121271967153038532638),(38,1094498966882967730),(39,14020660488895653052476),(40,1026919682966642856),(41,4807475826508591366795195292188810),(51,8412526040113757683728),(52,842259452384034902),(53,111230362855973273595412528),(55,911199131335221672207444549680),(56,16242229430),(59,52174511276858908223245567086349860904),(63,76171477058505060787683359),(70,703177750965524787600633831443),(71,1491040),(74,8855464075063215849584),(75,2031858),(80,100065758928919),(82,819738700904062999),(87,8965959894120512241802),(92,1085473625686343853),(96,12214599767),(97,8634098644228005576842),(98,37782510941183409924595729),(100,1982646),(101,12013764763),(102,1139547611231649980),(103,3579078226246403088413),(109,9150639005139001606187),(111,76472970675221551136563368),(112,12215050386),(115,12886425686),(116,136905372827849),(118,1121502422705283232),(119,8966176068551893688477),(121,1121529912375025817),(126,1135035756072149085),(128,846779546229506194),(131,1094478076094898346),(132,10470252679),(134,58639839069355527435075730),(135,460560846300209164299276648479),(136,1884342),(137,6973711527561804357718),(138,16912924796),(139,1982694),(142,1085473625149415454),(160,106115557187614),(164,16241623068),(165,792372905794208187097280798752),(171,16644276252),(174,1121523314298642585),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(180,8966135534505979953305),(181,14905419600110310195234),(182,873791246241448070),(183,873793445264703622),(184,873797843311214726),(191,107214464712872),(193,1139547610761969852),(194,157783140196394),(195,10847144912192706764806),(200,9335174030111238750384),(201,828762948562706567),(203,1121530462466408600),(205,133606435250206),(206,1035923583082487942),(207,1121523312620339230),(208,1121529913448792245),(214,1425454),(224,792357796324418850233786949664),(228,103916131229862),(231,10994736881380184383498),(233,4929100957977402469016370397888576),(234,73146875104243433854066857),(242,837765199746654346),(243,343046001850658580205405522501354752573471),(244,1053937981860438154),(245,1053944578930204810),(254,16241057822),(260,68915893003518413156712602),(262,8633923006042299809964),(279,10552222210637309599775),(280,138551351525462),(290,12765583798204147130397),(296,8966144564794777501864),(297,41875712365367401910939719814084812828),(300,8855301946026721869968),(302,1121529912375124149),(303,5111783787408652626005323712716967),(304,1288158148771528736),(305,36272091640008663909163026),(309,846779546430816403),(316,8412544060560386654376),(317,616566985941803192001534238888),(318,136351522848936),(319,9187573050975391776947),(320,1139512971044724822),(321,76473745650166568704188588),(322,53332085841953),(324,7084252339176946802719),(326,1139514622124294240),(327,94904624852840169098043423),(328,517249969341432039186687935647780430217282),(330,1085473625216540847),(332,116560246309013),(341,3579078226246335963158),(342,37782510941182860168790047),(345,1032515441575152628765896966170),(356,1139535513248047272),(359,702640713216827423),(360,11806208973589042167833),(363,9335169500120178032760),(364,1080943078694838302),(385,73450656274798817295270034),(386,133605830926517),(389,1121528813870317752),(396,8855491099955487432747),(403,9335174031210683621558),(407,869297544030847121),(427,788192062968700977),(429,1080963428250927248),(435,16644980823),(450,1121502422705299616),(451,14794739153262386675778),(452,750268135301804075847271448608),(456,139104932995265),(458,16980418716),(461,6973711533059362496566),(465,76169411027718040785748122),(466,846779546028318867),(470,85771571437601),(471,3947873480190435123238),(473,1089970077414260850),(476,1040450825162637464),(480,1026919682631098536),(483,10551974491763392094230),(486,702614320642777105),(490,837755298369495067),(492,1080911193931391023),(494,282280555275775397087943393298),(495,14228807826),(496,16242073746),(505,133605831123122),(522,10201538649),(525,623992508823170533446283288606),(528,29319808829410534100279318),(532,127008761110663),(545,1121523314298642601),(546,123314123386407213708361757),(547,1040455771153162409),(550,1105966),(554,9187577528179021889626),(555,12987016787981636993041),(558,127558852468871),(565,15705358563),(567,16242262243),(582,846779546028187787),(584,13282196222757367775272),(592,8966158054153451397289),(594,157240296472607),(598,133605830836370),(608,136352327458880),(609,1734183115005916078102),(610,13429788191944845393964),(611,842273747645423646),(614,1139547611231781084),(616,139103993028781),(617,1121530463808970968),(620,75264524628591470422917293),(624,1135037413930401964),(625,1135039063399170220),(626,9039999098385983758502),(632,1139547611097211064),(634,8892141388229699272872),(638,6308998163284021731350),(641,139104060121269),(645,1121498024323154006),(649,8523269561548874842287),(650,13724918087124272185396),(656,869297544030929050),(660,9150688575525389566132),(661,5132063722038993922395282962063532),(662,1135041812513849524),(663,1135043461982617780),(674,14757935753601934344246),(678,76473745663680668939780273),(704,14351864145614343323654),(705,37783101309053563100954672),(707,14315123789751604543522),(709,15089733908562725388294),(710,15089887040847405711394),(712,1445717610041507888),(713,3514655),(714,3547451),(718,1950117466483327023),(721,3449113),(723,3416349),(724,3547421),(729,9187573042176412975271),(730,3547423),(731,14499591230488700059682),(732,14647165183078376472610),(733,14794739135668052885538),(734,14499591248083033849922),(735,1121502422637977753),(736,7158183480145334345862),(737,14647165200672710262850),(740,1139543211641364653),(741,130304678666394),(742,3481903),(744,3547439),(745,282280554095039643588122443794),(746,1982519),(748,710651031360953757292124667930),(752,86444911419898189041623068),(756,80273610948638),(761,3547457),(762,950361788171845811),(763,102816284008587),(765,1035908187906162790),(766,1089951383434608754),(768,15052993570294320398402),(769,12987642820766038949920),(772,9335079443521531822237),(773,15772033197),(775,3383643),(776,2842911),(777,3514715),(784,70424098393610353373347857),(785,1589803657770450970),(787,1139547609755197624),(788,75264598474125005106340006),(789,1139547611231748280),(792,297140974714950986839901093940),(793,9150674997646566547539),(794,3416427),(795,710652844971044110869247524896),(799,72542670448848202592682128),(803,106115020071065),(806,1099011914909311159),(811,11585118278274758623261),(812,1026919683100868776),(813,3449209),(814,86441553801713006451875865),(815,626472924476817976968210743453),(817,73753441168057331587858579),(819,29319845736439717038383130),(823,94905289007684416478355482),(827,14020088509750865256508),(828,127558852419753),(833,101167351906343),(839,1139541010403442861),(843,73148535320217816925634729),(846,810742502202212376),(852,106115020226720),(865,1121530463137489065),(869,133605831188693),(896,238046415151126),(903,864771402066083904),(905,9335151511563212128460),(907,98967590600790),(909,80273610948698),(911,80273610948704),(914,9187573055923462799573),(916,869289846577012881),(918,616566985867709920896671514656),(922,1135006073687965820),(923,73449401725068866288173190),(924,1288077324331507737),(929,1139547609419415733),(932,76473450479740094625972418),(933,72846340947973834312057026),(934,1121523315305357481),(935,1139544858761240749),(937,9039999095634050605222),(988,134156727894228),(1053,783705507583754289),(1055,3383583),(1056,2629919),(1057,1445681871819456550),(1058,1117024659184681049),(1059,10551947470165694996502),(1060,86447346525242053827764246),(1062,1589806406348177440),(1063,1292568830941724704),(1064,9187577560622870315190),(1065,133606435258599),(1066,3383599),(1069,194065950040086),(1070,2892091),(1071,8855473062466563088465),(1072,1080943081916342302),(1073,100617260703894),(1074,5111783787408652626005323712725159),(1076,828762948495417479),(1077,11806425149669892284448),(1078,14564352155),(1081,15839617219),(1082,12987016787981636935697),(1083,1884281),(1084,2031846),(1085,1288079525166710815),(1086,10551974509357860085791),(1087,9298280542513306992820),(1088,16644489303),(1089,2031798),(1090,1360145915297792047),(1091,11142671185715952746526),(1093,8965991420966902775942),(1094,15435825239),(1095,1135043461982617785),(1096,139104596893867),(1098,9187527987483609186358),(1099,1049431081818857606),(1100,1044962122311065775),(1101,1139547611231568050),(1102,176473763995670),(1104,851266649557827642),(1105,7121285487298574753916),(1106,309521584070576447957808676896),(1107,80273610948694),(1108,3514721),(1110,309514329630138468605683433504),(1111,1085473625417785504),(1112,3121473),(1113,29319845736440270149992480),(1114,3416379),(1115,2580767),(1116,707150362641645626),(1117,1134987379708313724),(1118,76169447916704787734986908),(1120,1040432131049119914),(1121,176474837868582),(1122,64080595611984007657504902),(1123,37783101309038718284587040),(1124,16980418780),(1125,16913465468),(1127,12886392896),(1128,1490974),(1129,869298093920985248),(1130,1139516820342284448),(1131,11142662183467386011695),(1133,1040432131183337622),(1135,3416445),(1136,2434136757675242939008448914014232),(1137,2031712),(1138,69823878667341090608521391),(1140,1080916691489529903),(1141,16644522042),(1142,16980418748),(1143,2031646),(1144,9187577554575019221164),(1145,1139547611231617208),(1146,869297544769192109),(1147,133606032556210),(1148,16309330098),(1149,103366643826827),(1150,29319845722916825407553568),(1152,1058448728581857446),(1153,129758144192687),(1154,133053792575552),(1155,16241918016),(1156,1085473625686343855),(1157,1139547611231699122),(1158,1094504467595583658),(1159,3416411),(1160,1094503917571162290),(1161,1139547611231748312),(1162,1121524407836917846),(1164,2031845),(1165,127558852468911),(1166,15435776087),(1167,8929061886975671803965),(1168,15503745190),(1169,2398328957551801262102),(1171,103366643761291),(1172,842269349196906635),(1173,783706608773414958),(1175,15369650290),(1176,1771099121151472033814),(1177,1121528813937426601),(1178,1982567),(1179,869297544702107818),(1180,16711983288),(1182,132505715417264),(1183,3481969),(1184,34156139337730741036646417),(1185,16912711773),(1186,15772131501),(1187,74960522106096258035064984),(1189,132503567728809),(1191,102816753819802),(1194,455616342022563348727372857480),(1195,977373487780929670),(1196,2398346971951317467168),(1197,623980117333645621126086623388),(1199,14020088509751603503133),(1203,1085473625686335657),(1204,139102986403949),(1205,869297544769151130),(1207,1134992874514653275),(1208,1139544860908855483),(1209,3579082729846030458902),(1210,1080959577744744497),(1211,8855301942176215605295),(1212,14020088508102268911676),(1213,13577366650333239574576),(1214,1116998273120706712),(1216,5111783787408652626005325860470984),(1218,874060931337305936670510252112),(1219,7084382990303103352984),(1221,1121515066820534441),(1223,74960522106096258303393944),(1224,1094477526070509718),(1225,136904701190310),(1226,1094477526070542490),(1227,139104060383445),(1228,995398333932773533),(1230,136905573990569),(1231,1292586425544015904),(1233,10551929440923711389721),(1234,1094498968359362743),(1235,828762948898046099),(1237,4611951758295341195293),(1238,1711502556964552764),(1239,11806479192865420607517),(1240,136905372475561),(1241,136905372786864),(1242,12986944727638752886807),(1243,869298094524833945),(1244,134702725243050),(1245,29319698112917294823981078),(1246,10551803340134145040406),(1247,70730683680984159992774825),(1248,29319845736440270149648410),(1249,133606435250346),(1250,1121523863249158325),(1252,7121276478999942758446),(1253,1085494518957400233),(1254,869298643206905942),(1255,1139547609419391129),(1256,12765561280206010277917),(1257,869297544769020057),(1260,1589839395724034140),(1261,129207784398987),(1262,37782510927659966457446429),(1263,10551947485558790660121),(1265,1067480117562171565),(1266,8375664084311025746090),(1267,8486331036855090659496),(1269,1139540462862344379),(1270,869295345343209638),(1271,950360688727310483),(1272,1121523315976634537),(1273,1121529911972389045),(1275,1121523315976364201),(1276,1121529913046130869),(1277,7158165463547868733606),(1278,138555110088899),(1281,136905372827879),(1282,133606502392039),(1283,1094503915490492462),(1284,101167352135815),(1285,1121530462130938039),(1287,27808651527870649867649046),(1288,940939013525403965817992208413),(1289,1121523865061171383),(1290,7158129430352400441490),(1291,7158165463547868733609),(1293,116009685147786),(1294,1288114707726852118),(1295,5132066196407620016681475903127746),(1297,12765709898993713274909),(1298,1121528814205984944),(1302,14020088509751939129436),(1303,153824247165813226898073070772647151149090),(1304,3793251322183958780422254418460703),(1305,129758144094347),(1308,1135039055009685597),(1309,2434149150677748454006948261855266),(1310,1715924790516842528),(1311,37783211944482009621430304),(1312,1134986277444886544),(1314,29319845686869884500394006),(1315,1094477525197996179),(1316,138544975421470),(1318,1135039063264878779),(1320,1094477526137757862),(1321,2434178864865468816020628893401122),(1323,1121502422705299632),(1324,16711983320),(1326,1094478076094898203),(1327,136904701657289),(1328,9187505488733100589209),(1329,1121502421899804825),(1330,1121523865061171353),(1331,11806479192865622130720),(1332,11806479192865622065184),(1333,1139547610493149365),(1335,8929070911221921120426),(1336,842273746773524627),(1337,1121529912375042229),(1338,842273747780214938),(1339,1139539913106366621),(1340,1121523865061089449),(1341,1121523315305275561),(1342,9335174030111171870889),(1344,29319845736439718850330655),(1346,1058448728716075162),(1347,8966176069101918019757),(1350,616566985867709920896671506464),(1351,1139544862049927341),(1352,10551785325185745502233),(1353,1121530462130856089),(1354,1094478076094898330),(1355,1121529911972421813),(1356,102266795909178),(1357,869297544769175725),(1358,73450729886136926427529384),(1361,56221765663822834129174559),(1364,1139544861915447469),(1367,121509726724252),(1370,114859759342597481028821024),(1371,1121529913046376658),(1374,6863008536319880331295),(1375,819754099772031030),(1377,29319808829438021958082586),(1378,133605831155925),(1379,1139513521471725722),(1380,1094503917571219669),(1381,14564352146),(1382,1139544860908757171),(1384,14564352151),(1385,1094478076094881962),(1386,869291496448458905),(1389,1099011912359174291),(1390,869295895300276381),(1394,1121529913046163637),(1397,103366643761299),(1398,96768768688263),(1399,132506990387373),(1400,1288079523354763293),(1404,873796744135131270),(1406,16616688737389691836617105506075492358),(1407,1040432681274695830),(1410,1139544860371943580),(1412,15369437304),(1413,1085473625619234989),(1414,15503999111),(1416,1098993769745629280),(1417,1121528813870399654),(1419,1139547611231699156),(1420,9335174031210683580598),(1421,8929021365024385925136),(1422,12886081569),(1423,12987070831177165439005),(1424,1491034),(1426,73147133340642768407642226),(1427,564559297937638673671957897362),(1428,837768498281513018),(1429,8412526042313250930856),(1430,98967590600734),(1432,7158183480145401471146),(1433,7158183480145401471149),(1434,9335169527061367193780),(1436,864790096045736000),(1437,58035339234529919429312576),(1440,102816283992218),(1441,133606435250342),(1442,1094503917638443174),(1443,102816753819818),(1444,101716571013289),(1445,76473487157030168680571050),(1446,14832787602),(1450,138548934877277),(1451,1139547611231781052),(1452,9335151511563211866284),(1453,626471413208682846405227020459),(1454,7195099482442733838508),(1455,129207784399023),(1456,1121502421899878560),(1457,1630427866926506026),(1458,1053911039865626654),(1459,36574175493945280184918033),(1460,7158165463547197448330),(1462,9187577558973266985127),(1466,128655344107691),(1469,1139516821147680944),(1470,1139547610761617589),(1472,136905372410025),(1473,1121521114201645228),(1474,9335174003719671251113),(1476,942110),(1477,1982494),(1478,1884190),(1479,1139544860908757149),(1483,13355929156955920621615),(1485,1094503917571219657),(1486,1121523315976298665),(1487,125906430140503),(1488,16644243545),(1490,869295345208991904),(1491,869295345141883040),(1492,1103483076057931942),(1493,1053925882802675799),(1494,1089954680358510679),(1495,1139516820946280621),(1496,96768768655499),(1497,53332286881817),(1498,8929061902373466046630),(1499,132503836164269),(1500,869298643206905886),(1501,1121502422503882782),(1502,129208119345182),(1503,136905372336297),(1504,127555698098265),(1505,1139531664621674667),(1507,16711983256),(1508,14564303000),(1509,9298276039463032750258),(1511,8744810635517526139046),(1512,869298094457921712),(1513,564558995521729838427049132200),(1514,13356005721448725102634),(1515,101167352037511),(1516,75264635363083714307678375),(1517,75264635363083714307678358),(1518,127005875363945),(1519,134156727894237),(1520,828762948898177171),(1521,1094475876803190950),(1523,1116991675178483832),(1524,309519165923789311318398599185),(1525,942176),(1526,1982560),(1527,139104395591853),(1528,85772310077578),(1529,10201784466),(1530,995384038738034832),(1531,96218073235608),(1532,68915893012529460567990440),(1533,846779546229465235),(1534,70729281732942006387622062),(1535,6789226075723660451986),(1537,76171477315281164759933111),(1542,124806650757288),(1543,8412557571359201657000),(1544,564559297457987292910505246854),(1545,869297544769167533),(1546,869298094524981417),(1547,1121502422705234089),(1548,8670843516337842946223),(1549,1094498966211616915),(1550,12987016787981905428497),(1552,1288112508703596570),(1553,68915671624569631903293594),(1554,68915893003520062491336849),(1555,869298093920854161),(1556,6936818042713054355603),(1557,842274297670353043),(1558,1094477526137757831),(1564,12349530247),(1566,828762948696760467),(1568,1040432681274720431),(1569,69823878640316744065187990),(1570,977369639960068230),(1571,12214657054),(1573,623997044361371742119478616244),(1574,5111783787408689352836095596200105),(1575,132506654736553),(1577,133606165790750),(1579,98967590600800),(1580,1139516821147631786),(1581,85768014356507),(1582,6862891406993494630427),(1583,126456052383911),(1584,102264782405655),(1585,79167052046361),(1586,32342123247851515010088991),(1588,1035926881885814886),(1589,1139516820946329760),(1594,11806425149670160719904),(1596,1135039063398908045),(1597,1121502422369714342),(1598,1103488573884522677),(1599,16443154528),(1603,869298093920878737),(1605,56826413437437686773571754),(1607,869298093786661009),(1609,991322),(1610,122408351372412926619615298),(1613,2398346976348357255194),(1615,106390084321065885076029457),(1616,238046415151130),(1622,127008761110703),(1624,129207850680375),(1627,1121530463808970936),(1629,9187573052624927580329),(1634,1121523312620339286),(1635,1085466478122491990),(1637,1288061931168718877),(1640,309514329630138465305336471574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1494014c1970af5 0x1a92020c353005f 0x1a6a022c13b026a 0x332039c13b028e) (w 0x2ce2055c517032e 0x13342bd820506a6 0x228454a40f18a2e 0x199c54080dd0eea)) (q (w 0x3c428b86c28233 0x46429a84330f4e 0x159429f89070f3e 0x28c20884210d92) (w 0x1b9c35280450f2a 0x3c6105801f0f2e 0x20bc349885b10e9 0x118208cc4110a76))) (q (q (w 0x24fc30c846300de 0xf4c09185b1107e 0x1be08c86850fbe 0xf4c10983890e2d) (w 0x1a143ef8181031e 0x1bc04d80a30586 0x82c00f80ab022e 0x14ec35c406f8442)) (q (w 0x2ac0a7806f0d56 0x13c452b83750082 0xd44105801f05ca 0x93416d8be68083) (w 0x53c1bb8375048e 0x147c4b38be680df 0x20c42be857b09ae 0x189422f88750866)))) (q (q (q (w 0x1bc34a81230b6a 0x1be1a880a30a6a 0x91c12682db0781 0xa041bb8375020e) (w 0x1c5a08cc351029e 0x15ec26b851f12ce 0x21d421987df0afa 0x29743bd412588be)) (q (w 0x18942da887b0242 0x1f4c08c8685024a 0xd4404b891900de 0x1be105801f1742) (w 0x46600b8c0d0605 0x5c009800d0e35 0x1aac29a86ba824b 0x7c020806f0257))) (q (q (w 0x2ac37d40418416 0x1bb4477853b05ca 0x82c00f804100df 0x91c34e404186a2) (w 0x2ae09c81350ce2 0xdd40dd82db00de 0xd44020812706ee 0x2ed2020c20b003e)) (q (w 0x5660c7849b0c56 0x31ec161827517e5 0x56408b851716da 0x13c406f833d0696) (w 0xbc13c41af85ca 0xdd40a9824d048e 0xbe17281af14ae 0x6be3fa84210db5))))) (q (q (q (q (w 0x14d436684210fa5 0x28c35d41af835e 0x33c3e941db8a6a 0x2e840d781db0d9a) (w 0xe54105801f005e 0x33e5f882c0805f 0x54c612831511f6 0xba0d7c37306ea)) (q (w 0x56437a402f8082 0xb940a0834b01be 0x1bb4477806f0a7e 0xe54105801f005e) (w 0x4bc34c402f8082 0x4fc35f406f826a 0xbc037c06f0d36 0xbe105801f0082))) (q (q (w 0x252020c47f0969 0xbc07840959022 0x37e0a78c8e805f 0x1d0a078c7eb0249) (w 0xf0462c412585be 0x7ce345806683b7 0x8764e181ff1409 0x37e59680df0ce9)) (q (w 0x1f92127c87b11dd 0x20fc30c845f0872 0x48a127c77b049e 0x23ba12ac87b18c2) (w 0x20e2127c24f00fe 0x93a140c6bd083e 0x93e105801f1742 0x21ec3bd42a985ca)))) (q (q (q (w 0xac631285b511de 0x1f4a15ac94308be 0xb9447782b780fe 0x28c1e342a98552) (w 0x1bbc356877d0d9e 0x7c3e986250b6a 0xb4e30182cb8416 0x4fc0a280df0d7d)) (q (w 0x49c1bb80ab0d36 0x82c00f82db0552 0x1dec43d86ec81bf 0x18a45f486f88553) (w 0x72c1078181057e 0x1bec37a819b0dee 0x19d4208853b0a7e 0x95437f869b0dca))) (q (q (w 0x18942e885b50552 0x884127820b003e 0x9ec14d8278841f 0x282c50989390492) (w 0x327c20387df04f7 0x1bb43f28685018a 0x11a44f340c58ef6 0x92439a89f904d2)) (q (w 0x14ec41980fd106e 0x29043c7845718ca 0x82c22f84391492 0x327c33840fd8442) (w 0x104413d86b70d7a 0x83c06280fd080e 0x316105801f049e 0x1bbc35687390fa5)))))) (q (q (q (q (q (w 0x7c31285b501fb 0x146c22a420f8416 0x1fc29d87f30a7e 0x115c3f8824904f2) (w 0x1ab434387d30822 0x31410786ef0fd6 0x49c105801f029e 0x31606f837306ea)) (q (w 0x1a6a0f3c94303cd 0x54a107c10f0822 0xdd41b980c500da 0x1b6105801f01be) (w 0x117c52084571471 0x20c61c80b4818b 0x6cc16182bf01bf 0x7c03682e106e6))) (q (q (w 0x3dc086406d8416 0x3c4086cc0f14ea 0x10440a780c50492 0x1ec435687d3035e) (w 0xc0e1b983750fd6 0x20743e8810d0e69 0x101c13d8ba0821b 0x924086843908be)) (q (w 0x10443f2410d86e6 0x30e40b1427b8d7a 0x3e4505852d0716 0x101c5d0827104e6) (w 0x95c06288f512d6 0xdd40a9810d06b6 0x7c036830306e6 0x2e7c3ec410d8416)))) (q (q (q (w 0x53c4b781af08be 0x7c1ba8303021a 0x1fd2086c06d0416 0x10e446543039926) (w 0x2e8422f8303061f 0x82c00f810d05ca 0x82c00f80fc821b 0x3dc5ff82c081fb)) (q (w 0x1a72192ca7504ca 0x92438b811d0e72 0xcae09086ec823b 0x3741958121098d) (w 0x47412b88f512d6 0x82c00f8153064a 0x1b4c4ef87d8823b 0x53c0d786f30d62))) (q (q (w 0xdd41b980fd023a 0x3f62da820b003e 0x37418a8273012d 0x3f417288ef0242) (w 0x1b408686250b6a 0x2944625809681fb 0xb841b981b3037a 0x1b603680fd02ea)) (q (w 0x2cb40a282470ce9 0xb6c17080ab0d36 0x1b4093837506ee 0x1bba036c20b003e) (w 0x106c37c40fd83ce 0x12ec0a480fd0842 0x157c65b8407090a 0x94a086c9431416))))) (q (q (q (q (w 0x117c16582b10842 0x142408688ef1742 0x2d4008808503ca 0xb044f38a090136) (w 0xa5c15181c91286 0x82c00f81790692 0x2ec081410d80da 0x1b341ea8847023b)) (q (w 0x7c10786ab0ef6 0x2ecc34d41af8416 0x15b433685a9035e 0x9ec50586370a1e) (w 0x82c00f845f080e 0x1b320d7c06d0636 0x1c543d5877b000e 0x7c08786ab0fca))) (q (q (w 0xf9c13140078416 0x28444e88657011a 0x1a6c37286bf0ada 0x183c46f80070dfe) (w 0x186430d85a90b2a 0x54c03281af0c4a 0x8044a180fd06f2 0x151c49c8279069a)) (q (w 0xc6c105801f054e 0xb4a003c10d00da 0x2732032c0f1069a 0x43c15a407f80fe) (w 0x2e84032807f1286 0x434003806591de 0x1e036820b003e 0x112c20f88a51029)))) (q (q (q (w 0x12043698b090c9a 0x9e439a869d181a 0x1c19b833b0672 0x1b418d820b003e) (w 0x82c00f8064800f 0x1fe29883b280cb 0xce46068be71806 0x1c16d82e500ca)) (q (w 0x4d434e400780da 0x1bc1a48bb9069a 0x1b4105801f000e 0x9340a78b60800f) (w 0x2364d880c480cb 0x3f6126814f06f1 0x1044051885b0189 0x1bbc35687d31362))) (q (q (w 0x18da062c20b003e 0x1864046827b0872 0x314c37a408d907e 0x14fc1e9858303fa) (w 0x29244d882d90df2 0xaa412a86ff0cea 0x82c00f80c5011a 0x23bc12782b6811b)) (q (w 0xc6c19d80fd011a 0x23600382e100da 0x6cc0de8a511895 0x45a062c2e102ea) (w 0x1b0c5b6810d94a2 0x25ca087c56d0a1e 0x1ab43e980a30822 0x6be4a1820b003e))))))) (q (q (q (q (q (q (w 0x2f043a681b90219 0x1b72086c2e1080e 0x43c35e87e513be 0x189430d85b511be) (w 0x250c0d7810d08be 0xc6c105801f1362 0x2341af814105c2 0x1b4003817302ea)) (q (w 0x25c2508878821b 0x1b4046835f021a 0x1c170817302ea 0x4e40a2869a80db) (w 0x19d409a8670811b 0x1bc07e808d811a 0x7c00382e100da 0xb8445740078416))) (q (q (w 0x43648e87d280db 0x1aca087c53f1049 0x14d441841458822 0x267c4d141af8fbe) (w 0x1e5c11880f50872 0x1143ba86a50f52 0x7c01780070dce 0x10443ca41e58416)) (q (w 0xbc00386a503ca 0x29d20f2c20b003e 0x189436485b5143a 0x1044051845f0842) (w 0x1ea402487970f2a 0x1c37380450d4a 0x79e105801f005e 0x268a024c0490f51)))) (q (q (q (w 0xd0c18a81fd81ba 0x189436482730b6a 0x28c22f8421120a 0x1243ca87970822) (w 0x1b9c02281e71672 0x1c105801f0d4a 0x1b0a024c1e5005e 0xba40c789f70ea6)) (q (w 0x14d429f87a70f3e 0xbc0038049120e 0x1e01780070f2a 0x242a017cb090cb1) (w 0x128c21340498cb2 0x79631588f3158a 0xda0f3c0211321 0x3d43fb4037829e))) (q (q (w 0x53c394420f8f1e 0x14c429988208463 0x94e29c8834849f 0x1e3441c89ab0db5) (w 0xaa60ba869684ab 0x93c129c2531045 0xad61328bfc8563 0xade17081751899)) (q (w 0x304205cc34f0171 0xb2e009817f001a 0x2aa2169c74f16b1 0x145c5b642d9869e) (w 0x279c0d98372864b 0x6cc6074331857e 0x23b45bd82c10586 0x57c63d4355867a))))) (q (q (q (q (w 0x1964006815f802e 0x191c1a6801302fe 0x1a2c323806686b3 0x95a033c139059e) (w 0x2c44d342578406 0x26f442386ce859f 0x63c0de848886bb 0xe5e1b180068713)) (q (w 0x1f7a1d5c5331015 0x1f721d8c6b70822 0x14fc3ef43b59756 0x14fc36643bd903e) (w 0x10443bd43bf8daa 0x104436643c78d46 0x81c63c43c98d32 0xf461058976840f))) (q (q (w 0x2921eac5431961 0x3e401540a5854e 0xde01b80e68057 0x1121f1c08317f5) (w 0xe4415b40ab8156 0xfa623a8a3a856f 0x5621f5c2770cc5 0x5ec26c415985d2)) (q (w 0xff61728c4a87f7 0x97a1ffc93910c9 0x5d40ac425f9272 0x92e12583fa82b3) (w 0xf021fdc14313b9 0x19640ed441783fe 0x106e0758ac283b7 0x31aa210c24d1749)))) (q (q (q (w 0x12fc3ff442585b6 0x10f61c08504885f 0x10fe40285311005 0xbc006801302bd) (w 0x151c19b80c502fe 0x31610082e51272 0x57e0ba81bd07f9 0x144a0bfc27102c5)) (q (w 0x1bc2224c1951242 0xf361d68689079a 0x6b412186a909e9 0xd34469406d80da) (w 0x113e09486d08897 0xdca0eac17503a9 0xc1a1a6c34d046a 0x2b72228c32901c6))) (q (q (w 0xc0c3445385b6 0x56c2db85d30b8a 0x11cc23b8b968007 0x7c414381a30006) (w 0x22141478309042a 0x22d431a85cd0396 0xe07a85ad0b62 0x141a0adc8870ded)) (q (w 0x15e4606847f0cb2 0xd2c5e841a385b2 0xa1e5ba821e83e3 0xde2147c2e11655) (w 0x85c18942d98476 0x7441e04217857e 0x85e607821688ab 0x144c1388265164d)))))) (q (q (q (q (q (w 0x1b9a22cc195057e 0xc4222dc04500e6 0x28f433b43118636 0x9c40b044678872) (w 0x12b2236c317062a 0x210c1b5447184e6 0xa2614486e688e7 0xa240a1813b0d7d)) (q (w 0xa261a3846c8287 0x34606a895701a1 0x87a06ac0db0611 0x22c4f743098312) (w 0x11d614d8acc8117 0x1e7223bc0871835 0x13ca24ac6f30276 0x230a24bc47d08fe))) (q (q (w 0xf2253c86b0452 0x11ec020403d814a 0x36414f80988083 0x3d4216409981a6) (w 0x1bc2052c8470c22 0x23604686af18c6 0x1b9a06cc34901d9 0x3b636486a50252)) (q (w 0x134a14fc1330d31 0x36462b44a98a36 0x12de5b286f88957 0x131e17a898b16c1) (w 0x200214fc12d053d 0xbcc16c442f885e 0x1b4409686f08997 0x2aba096c1430f32)))) (q (q (q (w 0xeac40c4143871a 0x49c643808c8757 0x1a6c09e86be89b3 0x31d2076c0ed053e) (w 0x74432c413d9162 0x123439b429f84da 0xc5c14f831489bb 0x11c07b8160853f)) (q (w 0x59226fc107152a 0x62c4c944e981ee 0x3dc0b083128317 0x123624684dd1116) (w 0x201a07cc0f909d1 0x4f44bc442f885e 0xae0158012827b 0xda4110831b1661))) (q (q (w 0x4ec37144dd86da 0x6ec2a644e98ec6 0x126606804889e3 0x13d654a8047020d) (w 0x10f212ac2550df9 0xf4371443d8706 0x9a4017403d8142 0x1ee428d82508143)) (q (w 0x15844c385088a0b 0x2caa283c51907e2 0x3172286c2f505de 0x29ba288c11f108e) (w 0x14765bd833d05de 0x147417788ed08a9 0x11565bd833d170a 0x13b428ec1f507d1))))) (q (q (q (q (w 0xccc2b6452789de 0x106420e86008a5b 0x153628981ac8a97 0x1546163854f8442) (w 0x1536110822b0a99 0xdac63a855106d1 0x69414588e08aa3 0x84c1b5836d03ea)) (q (w 0x24fc2e685eb09d6 0x7d611485b1107e 0x15822a9c2d50b19 0x1e922b5c2df1752) (w 0x17543b783970452 0x10041ee457f9006 0x24fc03543dd87ca 0xc5a035c11f0b62))) (q (q (w 0xd1c53d83b31786 0x10cc21c8837139e 0xf962ea876f1006 0x13bc14581b10a39) (w 0x24fc1b6836b09da 0x1184312861f0be6 0x1b642df87a507ca 0x37407a80e50f16)) (q (w 0x153409c872b00d6 0xc2c41783d30f92 0x200c2ea876f05d6 0x1ae08b86930fe6) (w 0xd621f2c56b1769 0x1e9436c89b70842 0x2054093813b025e 0x17543b782eb1006)))) (q (q (q (w 0x298c47281ac86b3 0x10860a88385072e 0x13b61b58c750a9d 0x273c3c58a69106d) (w 0x8dc11e83b3181e 0x65428982bf0442 0x10843d282eb0f92 0x20542ea876f1006)) (q (w 0xa2c1e585268a3b 0x7d443581a7000a 0x14743a8857f1262 0x20fc49f85eb09da) (w 0x204c3e481230b62 0xbac185882f0e56 0x200c21087a506b2 0x1ac40a85d50ede))) (q (q (w 0x14d429f86fb080e 0x200c2048411081a 0xd9c5d681170806 0xf92035c7e1000b) (w 0x7d608b819508b2 0xa6c09386210abd 0x2c6c4728bb5070a 0x144c22c82bf0442)) (q (w 0x6b43e48815032a 0x1e941728803072e 0x101c08b85d50ede 0x1f2440a81f48617) (w 0xb944018397035a 0xc2c2ea876f0f4a 0x144c08b41f5812e 0x20bc121809705ca)))))))) (q (q (q (q (q (q (q (w 0x1e941cb81ad03ea 0x200c2ea876f0f92 0x45c0ca8b6883eb 0x17543b787c900be) (w 0xc2c57f81168617 0x115a185c5d50ede 0x1743498233109a 0x51c16387e1175a)) (q (w 0x7d440182eb0d72 0xd6618585d50ede 0x64611c84d70321 0xecc0c88359105d) (w 0x1dbc18582e905be 0x65408b41918baa 0x7ec10f85d50ede 0xb7c1d981910402))) (q (q (w 0x17543b7830b05d2 0x27604e858a8323 0x1bec09180a30fc1 0xc2c17586b9028e) (w 0x7d440185d50ede 0x30a211cc5eb107e 0x2bb42fe435984e2 0x1e2c18d81d106b2)) (q (w 0x299c1b482210db2 0xb1c11c836d135e 0x51c17482df0766 0x1dbc18582eb0d72) (w 0x20dc0fa88030baa 0x51e04b805f0322 0x2d20c2c1850245 0x1bea008c0090022)))) (q (q (q (w 0x7d440181918276 0xc2e0c089308473 0x124c27c82210916 0x8e404d81470ea2) (w 0xd6637d8097022e 0x26c11c885b0df5 0x8e425286fa86cf 0x13140e5833487cb)) (q (w 0x18f42758c95088a 0xfa40b5858d0bce 0x6940f785bb0b72 0xdac1458931030a) (w 0x20fc49f85eb06da 0xf3c1e583e50b62 0x204c1b3846308be 0x7d4401872b0f8e))) (q (q (w 0x1429a82390136 0x51c3a8857f0df6 0x1f8449a8359105e 0x740d28afc800b) (w 0x84c10880750072 0x16d42e881230242 0xdb41b5801d8516 0xda40e283108073)) (q (w 0xb040c082c7042a 0x17f406e827114e2 0x7d402d80570242 0x1dbc00281470ea2) (w 0x1d4411386930baa 0x1fca03ac1f5028e 0x200c03a878b10fa 0x741b6407583ea))))) (q (q (q (q (w 0x17442da807511fa 0x204c22f86250be6 0x7d4401872b0f8e 0x2bba00ec1470ea2) (w 0x27dc1d9407589ae 0x132426b8a6b08de 0x1fca0b5ca030926 0x5ac0f7c8370872)) (q (w 0x17543b78117012e 0x1ac37d801d1006 0x5ae29184d2803b 0x85650182031365) (w 0x8e60e58a690989 0x51c3a8857f0425 0x17441b682c70d06 0x1dbc23186250be6))) (q (q (w 0x140fa88030baa 0x1d4400e882f0afe 0x6c41f44311828e 0x1416388d6866b) (w 0x20bc0a387510afe 0xd662ea876f003a 0x15fc0d3c1a70425 0x51c3a8801d105e)) (q (w 0x16f421a87f28427 0x84c1b3c4910c5a 0xf2c1e787c71026 0x22a422f84830622) (w 0x74417886b0be2 0x200c0fa81470ea2 0x159c2be88368427 0xf96219831b097a)))) (q (q (q (w 0x117c1f2821309d5 0xd6443585f11152 0x51c3a8857f03ea 0x84e00e882f1006) (w 0x84c32785f30295 0x1d442bf800503ea 0x1dbc00e882f028e 0x7b41f4414b8baa)) (q (w 0xa2c2758c430362 0x117c1b683e5058e 0x215445485eb0c8a 0x1cac40a814b0b9e) (w 0x140fa85d50ede 0xf3c0a387510afe 0x20bc40184830622 0x25a4275414b803a))) (q (q (w 0x21542f5836d066a 0x20bc2bf81f50e56 0x120c0a38751003a 0xecc14d857a8363) (w 0x17543b782a90582 0x22144144005800a 0x15fc002821394ee 0x163c581470ea2)) (q (w 0xb7c17482130765 0x17543b781b1000a 0xf3c0a387510afe 0x7441788030622) (w 0xc7418f891f0636 0x52c3c58323106e 0x6c6219883503ea 0x133c1d984430731)))))) (q (q (q (q (q (w 0x15ec2be85250a46 0x8440e5882914ee 0x10cc0d8864f0ba2 0x17543b787c9102a) (w 0x20bc0a387510afe 0x20dc48f831b003a 0x7d40a5878b0646 0xb542dc41b1906a)) (q (w 0x8e40ae863d0d72 0x84400284eb0c12 0x24fc1b682c7066a 0x189430f85f30ba2) (w 0xc7441b81b108be 0x1e2c48f8323063e 0x1f2440a831b0296 0x17543b7872b1026))) (q (q (w 0x51c3a8857f03ea 0xc441e583cf106a 0x7441788030906 0x12f425c8828800b) (w 0x51c3a881cb038a 0x13ac0d383e88297 0x1d442bf872b0296 0x200c18883cf028e)) (q (w 0x15fc4ac801d105e 0x17bc49f85eb10aa 0x7441781f518ea 0x13aa0aec1470ea2) (w 0x59c4ac814b06ce 0xf3c3e3881302ba 0x200c47e83110796 0x31d42f7893f0afe)))) (q (q (q (w 0x1d4400e882f03ea 0x71c4ac414b828e 0x20bc0fa857f0296 0x52e0a38751003a) (w 0x20bc0fa857f12b1 0x5760a38751003a 0x268c36c80dd158d 0x1ae437d87f313be)) (q (w 0x7bc0a3801f0fc2 0x52c3c5815d038a 0x31d447e85eb107e 0x15fc0fa8803000a) (w 0x51c3a8801d105e 0x151c04b40058906 0xe2002c06b000a 0x1408b401d8be6))) (q (q (w 0x1640181f50322 0xe6030805f02c5 0x2672035c31b12f1 0xb020a5c4070a1e) (w 0x1c3cc415d85d2 0xf5c1ed8b10800f 0x646245846a82cf 0x15840d3c29d0af5)) (q (w 0x184421841b18a4a 0x1ffc63286f0838f 0x84e5a38a6e83df 0x33211cc4930069) (w 0x29f4237428b868e 0xaa624f891313e2 0xc4607a81c710f5 0x3426a8a5f1189))))) (q (q (q (q (w 0x280c60680170026 0xaa42408525042a 0x134c0b58493006a 0xecc29c8c6882d7) (w 0x157426b8b810a4a 0xaa648984f30ac6 0x31a448585390765 0x135c18ecc0d0cb2)) (q (w 0xd66154849f092e 0xaa424f84970639 0xc7403a8182863b 0xb7c038407586b2) (w 0x1c603a85250ac2 0x33428386091609 0x158414e82df00e2 0x127c03a8525139e))) (q (q (w 0x5ac24b82a9093a 0x1eb429f87bc80e3 0x1df2038c16b00e2 0x285a03ac35d0a22) (w 0x3dc256416b85d2 0xaa622082b28307 0x2ba18ec1331345 0x47a057c273187a)) (q (w 0xa5c2844359880a 0xb8460a43678546 0xf6c10b837287b7 0x5f419b82179826) (w 0xfa60728a9087cb 0x1f4a206c33b184d 0x2b545fc442195e2 0x1aac09f87d48887)))) (q (q (q (w 0x1f5209fc6cd05e6 0x1f52142c795050a 0xdc37686cd025e 0x1f5409a86ec806f) (w 0xcdc1ba82ed0d56 0x4fa176c037024e 0x9341bb83790676 0xdc19782ed0e2e)) (q (w 0x1bb201bc285024e 0xdc34287d50272 0x4fe21c845e806f 0x44a142c2f313a5) (w 0x17400f41138686 0x1f742a1876a85db 0x6cc272855e865f 0xa744e244458376))) (q (q (w 0x2a5c044817088af 0x1f941a28b5688b3 0x19da248c4bd097e 0x44c08a813f0296) (w 0xdc018831b068e 0xb34491414b9106 0xdc00f86ab007a 0xb36376820b0ebe)) (q (w 0x10ec3f2828b0d99 0xa7a145c4330872 0x62c441449d8316 0x129608882cd035a) (w 0x45423084071309 0x1a145ab83d31282 0x285424882370406 0x8740e883a5065e))))))) (q (q (q (q (q (q (w 0xf5c54b84a50e2e 0x127406e8037085a 0x1d7c2ea82cd035a 0x1eb43ec81111106) (w 0xabc08f44a58062 0x18542f985b506da 0xc424e80dd094a 0x220c08887d9006e)) (q (w 0xb340d6875f0baa 0x29c1ee44a58dda 0xf2c072842d023e 0x52c23086cd079e) (w 0x20fc30788df1152 0x23f42f585ed0be2 0x1f5c252831b06d6 0x1bb43af853d006e))) (q (q (w 0x13e2053c7d30faa 0xc6c14f8315088a 0x331c4d9414b86d6 0xdc22f84070952) (w 0x52c1578a1c87bb 0x18942f985b506da 0x29c3ef891507ba 0x4443ec80370062)) (q (w 0x1d7c2a085d51106 0x1f5437682cd035a 0x29c14587d2814f 0x175401888830faa) (w 0x2df438b40a78ebe 0x12f425f84910fca 0xa2e56d8aca8297 0x74419c82351661)))) (q (q (q (w 0xb3617781a0855f 0x1eb4157818b0e2d 0x10e44ec813e87bb 0x12fc3ea8b21088b) (w 0x101c01b89b10fbe 0x18ac08a81110e9a 0x157c287875f0baa 0x12463ca888305ea)) (q (w 0x85408844a5814e 0x8c434244b99106 0xaac0a586cd1282 0x7c25c803d0fbe) (w 0x2c8420380370faa 0xb341ee84a50e2e 0x1d7c2ea80a70f2a 0x12e601881111106))) (q (q (w 0x1f7c31a814b095d 0x14408f8a250b5a 0xc4c06e81c503fe 0x121c23285011682) (w 0x12e42ae8a65007a 0xdc25287170672 0x29c3ca82cd0fb2 0x444441875f0baa)) (q (w 0x1c5a252c6ed0062 0x97225cc3370672 0xf7414f8a9710da 0x1bb2262c4b90fb2) (w 0x13143ea801f045e 0x52c275864f0b6a 0x1294247849b122a 0x17542a088830222))))) (q (q (q (q (w 0x29c3ca80310ebe 0x1c5c0ec89c2845f 0x444234803115ca 0x1d7c2ea822f0fba) (w 0x7c21344a59106 0x12943a68b9b0993 0x2b9442883dd0a32 0x1e5411787dd08d2)) (q (w 0x17544418111014e 0x1752053c0310ebe 0x220c24d875f10a6 0x2efc1ec422f8222) (w 0xf66110874d0f2a 0x24f43ef82290921 0xcbc24d82210992 0x29c0d6822f07b2))) (q (q (w 0x1f7a117c1111106 0x23c43ca8229189e 0xf641178ac50a32 0x29c110875f0baa) (w 0x444441849b02e6 0x220c088818b035a 0x1e541ab80a6845f 0x1d7c2ea822f098a)) (q (w 0x1f7c01881111106 0x29c11088831366 0x76457543578222 0x10c29043d987d6) (w 0x4521eec8a703ae 0x139c1e588df0522 0x29142d6841d1122 0x10ec1f482ab062e)))) (q (q (q (w 0x2459080fb01ca 0x1f5c2ab83d907ba 0x14f429b80370f56 0x8bc25c875f0baa) (w 0x1aac11886cd0dda 0x88454d82f7007a 0x1a1401887d51106 0x29c11487950456)) (q (w 0x1f4a1ecc357035a 0x16d454843dd8556 0x257c5a0866d01ba 0x157408a850f0a02) (w 0xf54197814b1226 0x1aac11783d9090e 0xf43ea83dd080e 0x220c1108a9b05ee))) (q (q (w 0x1e5437682310d9a 0x29c11586850452 0x1d7c2ea8357035a 0x1c5c66281110062) (w 0x29c11088830222 0x115c106414b845e 0xf661368179122a 0x1e5425c82ef06e5)) (q (w 0x2b941ea83d90452 0x8bc1ab81ad0296 0x17542a080a70442 0xc63af80311106) (w 0x29e4798a61032d 0xf7a0a5c1bf0915 0xc14026422f8112 0x317c10f404d84da)))))) (q (q (q (q (q (w 0x80c5ab821286af 0x5e414143d583f2 0x142456d8b4c8507 0x88427c43d992e2) (w 0x8be1f8822e87bb 0xf7e18981df08d5 0xddc1ba81bb00a1 0xfa601e89228377)) (q (w 0xa3a1f5c35b06e5 0x2692147c9fb055e 0x29440ca8a1b08d6 0x1e220eec1dd03be) (w 0x1e621f8c7f101ea 0x3141bc4045808a 0x1142062c2e5070a 0x2fe45e94385916e))) (q (q (w 0xf9616d83e4883b 0x8d40e883391915 0x42c06544579826 0x122e09b81228197) (w 0x1f92248c0511449 0x144c252c8250a7e 0x12e610082e30fa2 0x1ff2147c38b051d)) (q (w 0x6b41cb838b926a 0x2dec4c0828f098b 0xadc53d81bd0946 0x24e415e826504e6) (w 0x18a147ca130576 0xce40fc8c25124e 0xa3c32c8a9b1826 0xaec49c802104ca)))) (q (q (q (w 0x3094622863e80c7 0x196454d8c131616 0x24e4010826504e2 0x1312147c0630576) (w 0x9cc15e828f1326 0xadc6228ba6856f 0x841388063051e 0x248449a85fa80c7)) (q (w 0x9c40b182bd04e6 0x1bc4099804482c7 0x25ea099c45b0d5e 0x14ec002428f8452) (w 0x116e29d8794856f 0x58e15d8c3902c5 0x2d215dca610169 0xec440044a3803e))) (q (q (w 0x1b34199813c8763 0x24543ee87950fca 0xfe41d48426827b 0x70e2b1855f0386) (w 0xea641982290f51 0x128a24ac4950ff5 0x58c004827100be 0x54c0dc802a82c7)) (q (w 0x131617280c50586 0x276c4a182b70279 0xffc242802b0906 0x6b404682c30372) (w 0x4f600f8bc7098a 0xadc5c584210291 0xac210c5eb107e 0x4f416381bf06da))))) (q (q (q (q (w 0x13140d6800707a2 0x15c00f8bc7011a 0x4f60b1826504e6 0x4b41e8842106d9) (w 0x6b4003805707a3 0xff416382e90056 0x7c5e3813d10fe 0x15e02f826504e6)) (q (w 0x4f6174849f10fd 0x10c2e58aef062d 0x2f1c09e865903ae 0x9cc02b805f003e) (w 0x310c12f404384ca 0x75e242887e80af 0xba409e80570585 0x58c13282730cb2))) (q (q (w 0x24e41758bc680af 0x97e1cb8bec827b 0x9cc22b8421835a 0xd540318096898b) (w 0xcf4476865905c2 0x18e262826504e6 0x9cc1aac397087d 0x2c942988818899f)) (q (w 0x9cc26781ad042e 0x85e1b9826504e2 0xba138c0a30fa9 0xc22267c3b30a62) (w 0x99413984cf0476 0xc241aa81ac8613 0x13141398217061a 0xecc2988be6842f)))) (q (q (q (w 0x994139821705c2 0x2c2402b4217898a 0x18c10b854705ca 0x62413c4057898a) (w 0x8e4526406387ca 0xad40f183e302e2 0x9e40ce8937066e 0xb942a38b0900c6)) (q (w 0x85e27e8c2a83c7 0x63c1988141016a 0x31409381ad03c6 0xb0404d81811412) (w 0x2c2447a8063003e 0xb9402b8c7b0a8e 0x1c7c1cb892a818b 0xcf40f1c8fb07c6))) (q (q (w 0xb045048063018a 0xb9463d8b0911ea 0xb02062c0570a8e 0x78e02b8a0903c6) (w 0x6b40a082170945 0x9e40d98379024e 0x23d403181e3066e 0x26c15f81811412)) (q (w 0x1fa031c0570582 0x120423d807f8c9a 0x23d440c817702fa 0x18e062805700c6) (w 0x12040bd807f1031 0xb8416d80c508f6 0xdbc189407f80c6 0xb6c22b841d0782))))))))) (q (q (q (q (q (q (q (q (w 0xe5c4e441e385c2 0x85e17082db18ae 0x18ea12fc4fb04bd 0x2f2c23284af1942) (w 0x374217825f1006 0x1ffc3788127038a 0xb6c10481bb072e 0xce418981d905c2)) (q (w 0x15c03f81e3042e 0x130a12fc0c500c6 0x2fc44c8818104e2 0x23ec59a857d1332) (w 0x1abc09381ff038a 0x8240dd86f105c6 0xce418982e105b6 0x15c03f81e3042e))) (q (q (w 0x97a062c0c500c6 0x7fc1cb80c509ee 0x85c19c831303f2 0x18c02b807f03c6) (w 0x18c03f81e3035a 0x3104127405780ae 0x15e428f85030536 0x1fe5d7827880c7)) (q (w 0x236c04d812311dd 0x155424784890a02 0x18740ca85b50cb6 0x143c22f88770c4a) (w 0x2e8426c807f058e 0x18c294807f05c6 0xf6c2bc857d0866 0xb844fd406391da)))) (q (q (q (w 0x7aa03fc23b0312 0x2ec410f89fb10e6 0x31611d818905c2 0x6ee595836f04f1) (w 0xd441a580c5072a 0x18e02b8063069e 0xb840ea843d13f5 0xd2c0dd823b0312)) (q (w 0x6ee23f834f0aea 0x2540f98b670d39 0x884121824105c6 0x2f5a04acb2b04f2) (w 0x17c01f41e385b6 0x78e16d8be103c6 0x248400a85390f91 0xafc13481e3001e))) (q (q (w 0x15cc029401585b6 0x54c040807b054a 0xfc13382cf0582 0x7c410d8014807f) (w 0xf6c25e847f012a 0x5602b80630376 0x54029c9e310f1 0x19743fa401580c6)) (q (w 0x117c31285b50dfa 0x49c02b878d00c7 0x1f8c21986bb11aa 0x14c2be8ba1002a) (w 0x14e5d782e3069e 0x49c04d811f0df9 0x2bfc050825280f7 0x18942da807b0582))))) (q (q (q (q (w 0x9044188695183a 0xb6c0f881271212 0x541ed8be7084a 0x6ec062407b80a6) (w 0x147c158409585ae 0x10cc23a857b1882 0xf6c5f382db00f6 0x5402b8053012a)) (q (w 0x14c07a86fc80a7 0x1fd400a80570f1a 0x112c5f34015802a 0x18a029c453174e) (w 0x53435d87e31742 0x1fd421c8053024e 0x5441c80570f1a 0x10e454087e280a7))) (q (q (w 0x1e3400a88390fea 0x18e37e812700ae 0x1e41f384ff04c5 0xca421c841b147e) (w 0xb8c05d86ba80f3 0x26c2d482c10206 0x3ac12280a50c2a 0xd9c31987e280f7)) (q (w 0xf5c1718375117a 0x95412d807b1742 0x20e419484390dfa 0x1ee02b878d0db6) (w 0x1ec58f80790c45 0x3ac41c8329054e 0x1e602b878d0db6 0x18c03c812f0df9)))) (q (q (q (w 0x543fa80530db6 0xde412083ac80a7 0x18e037812705c6 0x114c225853318d1) (w 0x30346568127174e 0x2e9c03184530896 0x27ea03cc1ad024e 0x62417081d513fa)) (q (w 0x21ec596407b8476 0x107c22f86250b6a 0x22641d540958d3a 0x254171827908fa) (w 0x2ca439a8c0d0872 0x310443c409580f6 0xd8c29881f504d2 0x1e404a82db00a6))) (q (q (w 0x15c0d6801500a6 0x14c29a877a812b 0x1bb2050c057035a 0x15a441240bb8a6a) (w 0x152427b84bd13c6 0x20fc46f861908be 0x8d405d887b0b5a 0x54435940bb8a66)) (q (w 0x7145ea40eb90be 0x119442282810d6a 0x32b410e82e3043e 0x107c0758513032a) (w 0x18d430c846108be 0x8d443d85ad107e 0x14c40a389fd0a66 0x1bb400a80530176)))))) (q (q (q (q (q (w 0x5418780530a6a 0x20942ec887a8177 0x65415c81470dea 0x7ec10f85310a66) (w 0xddc5aa8c5b0636 0x28405d844b06f2 0x5403c8095046a 0x18a03cc1ad00a6)) (q (w 0xc0a031c1270896 0x12e204ac20b00f2 0x1744a181530c6e 0x18c18d8379069a) (w 0x8d452b82e5175e 0x332c37f40a1812a 0x284a05dc78f0dba 0xaf420380d7112e))) (q (q (w 0x14640b48a3f0532 0x2f641ff846b0a1e 0x250c0a984f7128a 0x87c0ca80bb00ba) (w 0xc6c0fd820500c6 0x2ebc1a683790326 0x5e402b82e514ae 0x254050823502e6)) (q (w 0x250c4d68bd880c7 0x332c2d688df09ee 0x201c36881270de2 0xde44fd831b040a) (w 0xb9452b8baf069a 0x18c3bf87b5046a 0x18e03188e300ae 0x2565b6824309ed)))) (q (q (q (w 0xd9c2358a331435 0xb0404a843f060a 0xa5c0e482a31882 0x15c0628c5705b6) (w 0x14fc3ea409580c6 0x9a462080a18ffa 0x211c3f340bb8716 0x1b443238bf281d7)) (q (w 0x3ac2d688b508a2 0x26c2bc86f1100e 0x2bfc5f0825b0536 0x49c05d81951882) (w 0x315c16d809506ea 0x15c3bf8063018a 0xc6c1a4804e812b 0xb6c0f88373100e))) (q (q (w 0xb3c02f871e809f 0x1fc62b82db10d2 0x46a05dc0630f6a 0x2042718207078a) (w 0x54c05a803f0126 0x13c1b880bb0022 0x18446f8095097a 0x1bc404d80eb0b5a)) (q (w 0x1fc62b82db024e 0x15c3bf80630f6a 0x1b440b38a22807f 0x7c41a482a3100e) (w 0xfc12182951212 0x315c16d87e70faa 0x243c03187b500fe 0x1bc404d80eb0b5a))))) (q (q (q (q (w 0x17402b877f024e 0x1ff42998804807f 0x72415188e516da 0x82c036837906ea) (w 0x1fc62b82db0ff6 0xe2a027c0630f6a 0xfc1608aff04d2 0x1fc62b82db009e)) (q (w 0xac201fc0630f6a 0xa5414d826917b6 0x13e16d82c115fe 0x24e01f887700a5) (w 0x24d44f98ad114e5 0xa204ac093009e 0xa60928525018e 0x217c37a8cd10fd9))) (q (q (w 0xa404a8785104a 0xdc412182410126 0x26c16d803f00ae 0x1b3a014c127009e) (w 0xd7441f8619163e 0x1f4c3fb840f0dde 0x14c03c81270efa 0xd2401f820b00ae)) (q (w 0x26c01481f106e6 0x2fda029c2db009e 0x13c0298a0b018e 0xa41b982a30692) (w 0x17c0b8402985b6 0x6544908be110d2 0x2fca029c2db0052 0x654027805317c2)))) (q (q (q (w 0x24a014c2db0052 0x72415188e516da 0xa4036837906ea 0x18c105817d05b6) (w 0xb9409e82788053 0x3c2027c02900c6 0x2e9c105804f00f2 0x14e01f80630052)) (q (w 0x5403c807b01e1 0xfc031820b00ae 0x53405a40158052 0xd7c0c982c30032) (w 0x624062807f0376 0xb9402783db0476 0x18c0148053002a 0x132453c401580ae))) (q (q (w 0x138c0dc838d0726 0x2d404189b1057e 0xa61728015003e 0x109c1c6893d09c5) (w 0x29e42af83fd0a32 0x7c01482c30372 0x151c5848279002a 0xebc3bf402985ca)) (q (w 0x140425a83970ffe 0x6040dc855f07fa 0x6b40ae82c304b6 0xc6c1728057002a) (w 0x13e1cb80a0807f 0x2d404182bf031e 0x7c0d68029007e 0x542a38b0904f2))))))) (q (q (q (q (q (q (w 0x13a014c2e506e6 0xa40c681c30936 0x9e400a801f035a 0xa617285471612) (w 0x14041cb83890141 0x6f40af89ed0abe 0x540d680290366 0xb942a38b0904f2)) (q (w 0x31ec06f82c28053 0xfe1728015003e 0xfc19280150841 0x9e4014839102b2) (w 0xb942a38b0900ae 0xfe13888468053 0x49c046824706f1 0xc1c2f18593007e))) (q (q (w 0x1f9c37886af01ea 0x543bf82e5003e 0x182c0f7403f80ae 0xb941ba8221024e) (w 0x15c00a81ad0efe 0x1f9c014831b14ae 0x20ec0468930809f 0x12d448681d680a7)) (q (w 0x16b445a866f0ffe 0x81407189bd100e 0x1b44093834f03f6 0x91c118837906e6) (w 0x1dfc00f81ad00a6 0x5cc4f3880100ae 0x26c15f8181002a 0x13c01f825b0582)))) (q (q (q (w 0xfe37882e50052 0xfc1248bb706e5 0x6b41cb802905ca 0xe5c4714029802a) (w 0xa600a81ad0052 0x32dc4f3826917d9 0xb6c0ba8c7f11c6 0x6b41cb80150052)) (q (w 0xd64511403f802a 0x13e307883f01ca 0x15bc027819b096d 0xadc2f585ed11be) (w 0x11c06740538882 0x1b1c54a810704e6 0x31d41638a690636 0x159436b81c10452))) (q (q (w 0x57420b8490808f 0x13d40848bf108b2 0x1b1c1398a95020e 0x8e4369831b0646) (w 0x18c1ee836a80c7 0x2274023c0470926 0x1b2435f86db0146 0x3b41df86c50d32)) (q (w 0x18e29a82b70a86 0x1bd4199872d00a5 0x17ac02786fd0dce 0x14e22085350a7e) (w 0x23443758551033d 0x1c12036c36b0442 0x16ec38887270aa2 0x143c28a8cb70ca2))))) (q (q (q (q (w 0x15bc0fb83ed08f2 0x414081852d156a 0x39402785a50cca 0x14d429d854300da) (w 0xdac0d482c70882 0x294a036c9af0666 0x2ad4111807987da 0x19940d681030a5a)) (q (w 0x39402785130b4a 0x1dc440b872f0f9a 0x14ec2a1806d0dfa 0x88416384410a6a) (w 0x26bc199836b0352 0x15bc0fb807880db 0x414081852d156a 0x39402785a50cca))) (q (q (w 0x1b439186f51012 0xccc4d7836b0352 0x110429a853f0a76 0x28c01380be80db) (w 0xb1c17584070d4a 0x12fc3d18cb709a6 0x19442dd8a050f42 0x12f428785150c62)) (q (w 0x7dc1e183ed0526 0x414081856f0ada 0x1e4438687a70882 0x1e8a013c0e50f36) (w 0x289428787a1145a 0x105c028850908d2 0x1164044847702ba 0x13d408480fb17e2)))) (q (q (q (w 0x1dd41398107152a 0x1994013831b0652 0x1e7c02785a10b4a 0x1d643ce87930dce) (w 0x1104029806d0f4e 0x14ec15b854301fe 0x1e8a013c5350a7e 0x13e25e84bf1406)) (q (w 0x12f40278a050f41 0x1e7c29a87a7056e 0x874128404f8a7e 0xadc23489f713f2) (w 0x150c3ac85350f4e 0x14e29f879f0f3a 0x41a036c2ad0f31 0xb7c08c8b3b0686))) (q (q (w 0x1e740ca8a5105d2 0x7145b184ac80f3 0x9cc54a810701ee 0xba4250407b856e) (w 0x83419f8b3880ff 0x16d40fe86a48127 0x1ec616863b05d6 0x24c1a18a9509be)) (q (w 0x1dd4139807900fe 0x13c02987a100da 0x1d643c986e70f3e 0xadc2a187a70d92) (w 0x13e01385350a7e 0x12b40b2819903cd 0x13d454a80f704e6 0x2fc2029c343056e)))))) (q (q (q (q (q (w 0x3082036c8db0bee 0xbac2f582c1107e 0x1b40d68063008e 0x14c35f83a301ba) (w 0x5e402780270aca 0x60a029c2b704e6 0xd0c5438a9508d6 0x18e15b8273077e)) (q (w 0x66417f80b31321 0x1f341a184df185a 0x14d403180530db6 0x5cc0bc82b7004e) (w 0x18942da848a80a7 0x8543b64063993e 0x108c17d406380c6 0x92c28c8725196e))) (q (q (w 0xb2036c17302f2 0x10ac21684bf0c0a 0x102420082910b86 0x118422f83cb079e) (w 0x14ec30a86250cda 0x150c3b2875b0a6a 0x1db4380802d8872 0xadc031867b00da)) (q (w 0x44429a87710dc6 0x14c3b1804f0eba 0x89400e40638a86 0xa7c55a8587035a) (w 0x3742f988df0b02 0x2704312861b0076 0x2b420289b51166 0x10e403180a90806)))) (q (q (q (w 0x5cc15b804f0ec6 0x1d6c37181ed02f6 0x1b141a187650e0a 0xee013854300a6) (w 0xa3c275839f0669 0x61c00081cf097e 0x16dc2dc85c50b8e 0x614498832d034a)) (q (w 0x24fc114886b18ea 0x48c41f85eb0b62 0x2b945ce82508003 0x237c035849c80a7) (w 0x4844da80dd0c36 0x10e401685b50246 0x14d43b882b70ec6 0x18e2a187670222))) (q (q (w 0x146c54b828b0951 0x13e411f8abf0736 0x1dac031876d112a 0x14fc15b805308d2) (w 0x1d9c08885350ee2 0xbc41f440538a86 0x18e28d8cb7058e 0x88403186790231)) (q (w 0x1dc4371849309f2 0x44415b87670a6a 0xb43b140638a86 0x18c3b68229003a) (w 0x1d94382875b0dc6 0x1b8c02981ad0a86 0xb62a186c50a86 0x22c447815d0a09))))) (q (q (q (q (w 0x12b41f98481010a 0x14e139864d134a 0xa8c36b8cb70db5 0xf04114829d067e) (w 0xc6c0c0818f08e6 0x17ac0234063838a 0x48c0ca883f035a 0x26c1df86bf0db6)) (q (w 0x14d461682c101f2 0x3e2023c2b704e6 0x2e0c41186db0332 0x14c29a853f008e) (w 0x3e2023c2b70aca 0x26445c186db0042 0x14c29a804714a2 0x1bf2023c2b70aca))) (q (q (w 0x2e0c04d8369113a 0x1ae5288991058e 0x1b60da894f0781 0x6b426180630de9) (w 0x1b416081dd0136 0xc6c0e2806b0302 0x11ec0238a95132a 0xec016827300a6)) (q (w 0x159429a853f056e 0x3032013c04f004e 0x2e0c0c784850342 0x2f8c4c98118805b) (w 0xee0168b830f06 0x11e2a182bf0ead 0x88427587010c9d 0x40d640538a26)))) (q (q (q (w 0x150c3ab848f00a6 0x1b943bc853f0f0a 0x7b43c085350e12 0x32dc3c4809b0abe) (w 0x14fc3c285350f1a 0x32dc3c484bf0586 0x150c3ab80470a02 0x11a43c385350f1a)) (q (w 0x11e29f8785056e 0x1dfc21c83c712e5 0xec02382eb18c2 0x1e3415b85430eae) (w 0x14fc3c286e50a6a 0x1e22023c04f004e 0x13c1638215094e 0xadc29a878d0076))) (q (q (w 0x11c0ca81ad0302 0x9c3c285430eae 0x150c00040538a7e 0x1e0429a87090a7e) (w 0x9fc1604001835a 0x150c3ab80010136 0xadc29a878d0dca 0x410a87888003)) (q (w 0x11c0ca848500a6 0x13c15b803b03da 0x14fc3c285430eae 0x601385350f1a) (w 0xee16f851b196d 0x272c01d82151651 0x14fc2438784808f 0x13ac00e864e80a7)))))))) (q (q (q (q (q (q (w 0x8a43c087770e12 0x8743c340638f12 0x32b40d6406b897e 0x1e24372806b00c6) (w 0x126c594848f008e 0x27e429f878500a6 0x150c3ab85350f1a 0x13c0138001056e)) (q (w 0x1bd415687fc8003 0x8e43e240278a7e 0x1db444a84f8808f 0x144a023c0470a26) (w 0x6b402387710f9a 0x11e110822d0446 0x14fc08680271049 0x14e28b82d2804f))) (q (q (w 0x18fa031c3851379 0x59a035c3790366 0x4a403180a504b6 0x28c3f386d11286) (w 0x53c1f54063900e 0x1e616d834908a6 0x2c142bd862711c5 0x1f5403c80630696)) (q (w 0x1dfc3578c7f0de2 0x6b400f839705b6 0x15c01f80150052 0xa60b182c2802b) (w 0x23da011c02303cd 0x26540fd806d181a 0xfe14e81b504e6 0x1bbc35f82a90dfd)))) (q (q (q (w 0x17ac2f6883f0242 0x48415485ac80af 0x1b9c36487970f52 0x269202bc05706d2) (w 0x18e0b081650702 0x2a52036c10707c6 0x9cc16082c5007e 0x1e60bc8b4a807f)) (q (w 0xba4014c029057d 0x13d4036407b831a 0x1fe23f841680db 0x1c2049c01f05fd) (w 0xdc19540958722 0x2a610083d4814b 0x11aa023c483008d 0xcf41ec40ad8936))) (q (q (w 0x3160da814a8177 0x31e1a283411819 0xe642bd83c516ad 0x145c24d8499018e) (w 0x37e063857a819f 0x38e19e88ed03b5 0x1e12072c23516b9 0xb12075c53f004e)) (q (w 0x3c622381b50a02 0x3fe037844f0d5d 0x1232081c14d0895 0x22b43734105868e) (w 0x42637786e50dfe 0x5446d80930581 0x46e54785768127 0x14ba092c01f0119))))) (q (q (q (q (w 0x112c092412987f2 0x1332092c1270462 0x19d20a3c0cd040a 0x42437386f90466) (w 0x52e0aa89548213 0x8ec0b989bf08d5 0xcdc56d810082a3 0x147c5c7410184da)) (q (w 0x23432383cc82bf 0x58e058803882c3 0x12ea0b3caff1882 0x1d2a0b4c4b500fe) (w 0x54018417187ee 0x132c58e40e781ce 0x8fc5df4183824e 0x146c4fc8850830b))) (q (q (w 0x224043889a830f 0x60e0c1808c810f 0x63611b823d1659 0xb0a0c9c5171339) (w 0xa2078c18f01e2 0x14d43e6419b831e 0x2bc42f0419f8f5a 0x69615081a68343)) (q (w 0x69e0ef83830975 0x64c52c829d0091 0x1132024c0cd11e6 0x222c54241bb800e) (w 0x1260a380488383 0x2e120e1c33715a5 0x2ec0e1865909e2 0x145c05340bb8a2e)))) (q (q (q (w 0x2b245cd8398814f 0x16602c888a8393 0x5438780150375 0x73e00a81328377) (w 0x1a0eac0f50861 0x89c00e41d7802a 0x34e1f780d283b7 0x1eec391880903b5)) (q (w 0x5458e41db8d1a 0x11bc214811683bb 0x11c408b41e39322 0x2c0f181990186) (w 0x303a061c0210012 0x11f416182c5037e 0x8400a82c312fa 0x66422e8061003e))) (q (q (w 0x37415b80a483c7 0xf442f58c23107e 0xb1c4ba81d906da 0x1ec01484931706) (w 0x2d0c214847d03c6 0x6ec00a819908ba 0x6b40ee80090016 0x2fc2052c0c300c2)) (q (w 0x2a1c4c889950686 0xb7c00681d9022e 0x76603d80090052 0xb7c07d80ef0595) (w 0x2c0048c2d007e 0x76408b802500f6 0x30c0528879027a 0x7a03dc05b004b)))))) (q (q (w 0xc7435b40a580c2 0x1172061c6f907e2 0xc06140ef8926 0xa9c03080a5035a) (w 0x14ec004800b0376 0x2d0c41387890a7e 0x1fc407382b70332 0x3bc37c80ef00f6)) (q (w 0x9840e58c608007 0x2154108815b0246 0xb1c43585eb107e 0x6ec03d82291872) (w 0x6645a180090016 0x2940e78061035a 0x1ec07382b70006 0x7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112724291507142688),(1,136904701304967),(2,1982578),(3,105565397712943),(6,1026919682631073927),(8,10201784459),(9,1026919682631073931),(10,1581239),(11,1026919682631073939),(13,657604719695413264),(14,8782530966338704686193726175051807),(15,1425561),(17,133603213631623),(18,102816619298951),(19,1135033555773513760),(20,102816686727334),(21,8412557569709195894923),(22,75264598429086809742213287),(23,6789212565475876470904),(24,1491030),(26,15571148995),(27,704545),(28,106664641814674),(29,9187573055923462529205),(30,12215058455),(31,1094477526070411414),(32,1925349),(33,9298280512273448853643),(34,864774695634083871),(35,69822255025031652990918701),(36,1139547611231650008),(37,7121271967153038532638),(38,133605830910133),(39,7084112724291507191840),(40,1026919682966642856),(41,76473745663680669208248497),(43,5111768917014320726635280261709850),(44,73449401720560870023635082),(49,73449143448125039587704966),(50,1121502421430018193),(51,477896845173195353846318374943),(52,842259452384034902),(53,72542670448848202525573264),(54,8965964399369407094918),(55,85772108308513),(56,1139547611097399488),(57,83569393803297),(58,10552375365456609140758),(59,52174511276858908223245567086349860904),(60,9335142475223409205418),(61,12550856839),(63,130304208887976),(67,1139547611231117459),(69,116010826260627),(70,10201727009),(71,1491040),(73,74961924036126762446684310),(74,139104932995288),(75,2031858),(76,534854175943384603354314457224),(78,1012654900665982928595003195398),(80,1884256),(82,1253511),(83,626472924476817991812691542200),(84,76473745411448850015985837),(85,54408192786748712834834463),(86,1121524965713928361),(87,8965959894120512315530),(92,1139543209829400749),(93,42041886288400676874919353235249922218),(96,12214599767),(98,15503663273),(99,1139535512979595432),(100,1982646),(101,121508048674971),(102,1139547611231649980),(103,42041886288398561291628534474988863675),(104,455612715245090992391564951686),(105,64383085141138172070232200),(106,6369290704535133481679323430084634),(108,1121502422235349149),(109,9150639005139001606187),(111,9335151504415446753448),(112,12215050386),(113,9334921798841533825192),(114,878308042290372783),(115,1523798),(116,136905372827849),(117,1135033562417520672),(118,105563586494497),(120,9039999097833006637206),(121,1121529912375025817),(124,1022419930287661190),(126,869295894494945425),(127,85772107784223),(128,9003105588795135139996),(129,869290946961055897),(130,76473524082046261934661766),(131,1094478076094898346),(132,5111761489374380108235957267071006),(134,1884250),(135,138553901154391),(136,1884342),(137,851283145185796182),(138,16912924796),(139,1982694),(140,1094500065857601704),(141,139104597278893),(142,5760432135305116150217077826986007),(146,106114483200033),(148,1135043461982658740),(149,16644243480),(150,12886179873),(153,12886147105),(159,12987070831177367224352),(160,106115557187614),(161,14832705692),(162,8486186877131357364311),(163,1139547611231649965),(164,16241623068),(165,3894678260242995697281561525354632),(168,8634098649726839021737),(171,16644276252),(172,9335174024610325127337),(174,1121496924475957398),(175,1139544311152943261),(176,106115019964449),(177,7158160957749150818455),(178,124804368777350),(179,8523269561548874834073),(180,129207784341672),(181,9187352347652193116329),(182,873791246241448070),(183,873793445264703622),(184,72846340947973834647601346),(191,7158178974346951868550),(193,96218610008097),(194,136905372328105),(195,1121529913650462901),(197,136904701239465),(198,810745251450986526),(200,128658431565990),(201,1139547611231617193),(203,1121530462466408600),(205,1040434330609311913),(206,1035923583082487942),(207,2031811),(208,86444911419900391755874335),(209,626471413319574983329378107560),(210,139102986379445),(211,129205704024239),(214,1425454),(215,16644964464),(216,1139547609688113333),(224,601709890642776143012215996550),(225,1094480824873951402),(227,1292583126337929242),(228,73450914551760238665105602),(231,12282167329),(233,4929100957977402469016370397888576),(234,12765556771658043711519),(235,12281446447),(237,1072125592568888855367812120607),(242,76473745663672969271255192),(244,1053937981860438154),(247,70725702632177963859566624),(262,8633923006042299809964),(263,1135009369000501275),(265,8929070911222122463402),(266,136905372786861),(270,133606435250349),(279,14832787611),(280,106114483200145),(299,8855504605810728960144),(300,8855301946026721869968),(302,1121529912375124149),(309,846779546430816403),(317,1134990677303369817),(318,136351522848936),(321,9335174029561348718773),(322,869297543762387097),(323,8633913992795529773222),(324,626456299680560257235109888134),(326,1139514622124294240),(335,73450656103665879947215002),(340,1032515441575152628214060523546),(341,3579078226246335963158),(342,37782510941182860168790047),(343,873804443132747949),(345,1032515441575152628765896966170),(349,616563056342643179739413627014),(356,1139535513248047272),(357,1026919682631073959),(358,1121529913448865973),(360,11806208973589042167833),(364,869295894897696928),(374,1253521),(385,2031706),(389,6161428719241775013910),(392,3357676757270472687647),(396,8855491099955487432747),(402,76473745663680668939780263),(403,9335174031210683621558),(407,15704965226),(427,8486322025807343861928),(429,1080963428250927248),(435,133604757184693),(451,14794739153262386675778),(452,1040455771018895529),(456,139104932995265),(465,76169411027718040785748122),(466,846779546028318867),(468,9298239982621621100591),(472,131951596798041),(474,128653061865561),(476,1040450825162637464),(478,16108011632),(483,837753100084912186),(484,702645111263797276),(486,10470162465),(495,8486524694388450672815),(496,16242073746),(509,4612122915974116999197),(518,869297544165040273),(522,10201538649),(532,127008761110663),(542,16376553667),(545,564558995558641340972977619097),(546,37783211994024354503131168),(548,1040432681274704047),(549,869290946961080477),(554,626472924439766858985140256943),(557,12885844032),(563,37783211944481459865616416),(565,15705358563),(566,58639839069354975732777094),(567,16242262243),(569,19647258394225192691089440),(571,133605830647955),(586,15369502753),(587,1974501),(593,95667646251142),(594,16913318012),(596,9187573055923462799541),(597,75262753488934623635546208),(598,133605830836370),(603,1080992561818869790),(608,136352327458880),(611,1121515067424448672),(613,869290946692645017),(616,139103993028781),(622,792340264944765192415425789984),(623,73449401725068868234485894),(624,1135037413930401964),(625,1135039063399170220),(628,100059920646177),(632,76473745663680668939722921),(634,1094478076094898315),(638,6308998163284021731350),(645,1121498024323154006),(646,75264044855604722401665196),(656,869297544030929050),(661,5132063722038993922395282962063532),(674,14757935753601934344246),(677,123314123386405014953541657),(680,792351447766887042228163149856),(681,1012665177679264893948108488729),(710,15089887040847405711394),(712,1445717610041507888),(718,1950117466483327023),(721,3449113),(723,3416349),(729,9187573042176412975271),(730,3547423),(735,1121502422637977753),(736,7158183480145334345862),(740,1139543211641364653),(742,3481903),(756,80273610948638),(761,3547457),(762,950361788171845811),(763,102816284008587),(768,15052993570294320398402),(772,9335079443521531822237),(773,15772033197),(777,3514715),(789,1139547611231748280),(803,106115020071065),(806,1099011914909311159),(815,626472924476817976968210743453),(839,1139541010403442861),(846,810742502202212376),(865,1121530463137489065),(869,133605831188693),(896,238046415151126),(903,864771402066083904),(905,9335151511563212128460),(907,98967590600790),(911,80273610948704),(918,616566985867709920896671514656),(922,1135006073687965820),(932,76473450479740094625972418),(934,1121523315305357481),(988,134156727894228),(1053,783705507583754289),(1055,3383583),(1056,2629919),(1059,10551947470165694996502),(1060,86447346525242053827764246),(1063,1292568830941724704),(1066,3383599),(1069,194065950040086),(1070,2892091),(1071,8855473062466563088465),(1072,1080943081916342302),(1073,100617260703894),(1077,11806425149669892284448),(1081,15839617219),(1083,1884281),(1084,2031846),(1087,9298280542513306992820),(1088,16644489303),(1089,2031798),(1093,8965991420966902775942),(1094,15435825239),(1096,139104596893867),(1100,1044962122311065775),(1101,1139547611231568050),(1102,176473763995670),(1105,7121285487298574753916),(1108,3514721),(1113,29319845736440270149992480),(1114,3416379),(1116,707150362641645626),(1117,1134987379708313724),(1120,1040432131049119914),(1123,37783101309038718284587040),(1124,16980418780),(1125,16913465468),(1127,12886392896),(1128,1490974),(1133,1040432131183337622),(1135,3416445),(1137,2031712),(1140,1080916691489529903),(1141,16644522042),(1142,16980418748),(1143,2031646),(1145,1139547611231617208),(1148,16309330098),(1152,1058448728581857446),(1153,129758144192687),(1155,16241918016),(1158,1094504467595583658),(1160,1094503917571162290),(1165,127558852468911),(1168,15503745190),(1169,2398328957551801262102),(1172,842269349196906635),(1175,15369650290),(1177,1121528813937426601),(1183,3481969),(1185,16912711773),(1186,15772131501),(1187,74960522106096258035064984),(1189,132503567728809),(1191,102816753819802),(1197,623980117333645621126086623388),(1223,74960522106096258303393944),(1224,1094477526070509718),(1226,1094477526070542490),(1227,139104060383445),(1230,136905573990569),(1233,10551929440923711389721),(1234,1094498968359362743),(1240,136905372475561),(1241,136905372786864),(1244,134702725243050),(1245,29319698112917294823981078),(1266,8375664084311025746090),(1269,1139540462862344379),(1272,1121523315976634537),(1273,1121529911972389045),(1275,1121523315976364201),(1276,1121529913046130869),(1278,138555110088899),(1283,1094503915490492462),(1287,27808651527870649867649046),(1295,5132066196407620016681475903127746),(1298,1121528814205984944),(1302,14020088509751939129436),(1303,153824247165813226898073070772647151149090),(1304,3793251322183958780422254418460703),(1315,1094477525197996179),(1320,1094477526137757862),(1327,136904701657289),(1329,1121502421899804825),(1331,11806479192865622130720),(1332,11806479192865622065184),(1333,1139547610493149365),(1337,1121529912375042229),(1338,842273747780214938),(1339,1139539913106366621),(1340,1121523865061089449),(1341,1121523315305275561),(1344,29319845736439718850330655),(1346,1058448728716075162),(1350,616566985867709920896671506464),(1353,1121530462130856089),(1354,1094478076094898330),(1355,1121529911972421813),(1356,102266795909178),(1358,73450729886136926427529384),(1361,56221765663822834129174559),(1371,1121529913046376658),(1374,6863008536319880331295),(1375,819754099772031030),(1378,133605831155925),(1381,14564352146),(1397,103366643761299),(1404,873796744135131270),(1407,1040432681274695830),(1414,15503999111),(1417,1121528813870399654),(1419,1139547611231699156),(1420,9335174031210683580598),(1422,12886081569),(1424,1491034),(1430,98967590600734),(1433,7158183480145401471149),(1436,864790096045736000),(1440,102816283992218),(1442,1094503917638443174),(1444,101716571013289),(1451,1139547611231781052),(1452,9335151511563211866284),(1453,626471413208682846405227020459),(1455,129207784399023),(1462,9187577558973266985127),(1469,1139516821147680944),(1473,1121521114201645228),(1476,942110),(1478,1884190),(1483,13355929156955920621615),(1486,1121523315976298665),(1488,16644243545),(1501,1121502422503882782),(1502,129208119345182),(1508,14564303000),(1509,9298276039463032750258),(1511,8744810635517526139046),(1518,127005875363945),(1519,134156727894237),(1524,309519165923789311318398599185),(1525,942176),(1527,139104395591853),(1528,85772310077578),(1529,10201784466),(1530,995384038738034832),(1531,96218073235608),(1542,124806650757288),(1545,869297544769167533),(1547,1121502422705234089),(1548,8670843516337842946223),(1557,842274297670353043),(1558,1094477526137757831),(1564,12349530247),(1568,1040432681274720431),(1569,69823878640316744065187990),(1571,12214657054),(1579,98967590600800),(1588,1035926881885814886),(1594,11806425149670160719904),(1598,1103488573884522677),(1613,2398346976348357255194),(1622,127008761110703),(1627,1121530463808970936),(1629,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1af437f820f1345 0x30e07580e68013 0x2940e7807b0006 0x135c2ad84f281d7) (w 0xba400680eb00e2 0x30e424b801505be 0x18940ed86f480e3 0xc038885f08c6)) (q (w 0x39c052814480e3 0x1c601280710006 0x1c429f802501cd 0x1840d680a100b6) (w 0x1840d681d70006 0xc05281ce8007 0x961fa80d28007 0x12b40448085007d))) (q (q (w 0x96202dc273134a 0x3034589407182ea 0x127c49940a18596 0x34e2218376814b) (w 0xa1a075c1df1371 0x152a077c1730372 0x8044f2409d813a 0x65410f8c410626)) (q (w 0x5402f870e827b 0xa842848906828b 0x514042860b1672 0x540ca821f1692) (w 0x241a0a2c8db1882 0x78438780851222 0x8400a88db028a 0x54483402191b6)))) (q (q (q (w 0x2c340df81d2828b 0x65400a8449043e 0x2ce4101890c82b7 0x9a40ad81bd00a2) (w 0x543ce8b4508d2 0x1cec0a28021032a 0x11bc6564021802a 0x8600a80210e76)) (q (w 0x5427783d30f31 0x1ea4027879680a3 0x1e9c03f81fb16ae 0x13e00a8b390a6a) (w 0x87c1108bdd00a1 0x1e9c17482df009e 0x1e5462081950a6a 0x4c409185b1127e))) (q (q (w 0x236c04d80b10d4a 0x18402f870f04ea 0x5439d86e70042 0xba410a80a0809f) (w 0x13c3d184c10076 0x1c3c13a8c410f2a 0x1cec3ce806100be 0x5433f8021002a)) (q (w 0x8600a873b00ba 0x1aba01dc1950051 0x19434e404f80e6 0x194055837680a3) (w 0x36434e40ab824e 0x2d6206cc0650462 0x143444141238a56 0xcf41b988ed055e))))) (q (q (q (q (w 0x150c3ae4131802a 0x4c609880150062 0x38c0e1851f16b5 0x4c4121823b046a) (w 0x69c01c4131867a 0x2d640ef831315d6 0x26e20a2c243067a 0x8ec07181450432)) (q (w 0x6940858bf6828b 0xddc4a580e3129e 0x159419e83731146 0x115410981df0246) (w 0x4c40a28373002a 0x74403c40e3867a 0x1e600a813101c6 0x251a064c0150191))) (q (q (w 0x5444881f90a2e 0x2a44c740e3867a 0xcf400a837506ee 0x95c4a340a982f2) (w 0xcf400a89eb019a 0x1e400f410b82e6 0x91c5fa810a8247 0x2a403c8b7b0172)) (q (w 0x32409180e30a42 0xbf406580cc80f3 0x1e4290817302f2 0x48c07183130152) (w 0x1e600a833d0192 0xc9c58c84b30175 0x5428b8b5716b2 0xe4403c833d11da)))) (q (q (q (w 0x5444180c900f3 0x2e609a86e28153 0x1205dc33b02a5 0xd2c141405380a6) (w 0x32e44d80048193 0x282071ca470009 0x2ce2050c2150952 0x843cf410b847a)) (q (w 0x1e54467853f000e 0x29c00f82fa8247 0x15e410184db1666 0xe0c60680c701be) (w 0xba03cc07908f6 0xbe2a3823b05ee 0xbe017810b1639 0x2c743c9805500b1))) (q (q (w 0x49c0178a6300ab 0x144338402f84da 0x9b4017804501fe 0x11422580fe805f) (w 0x3941574051824e 0x14402a817b01a6 0x4ec1368127005e 0x2aa017c139026a)) (q (w 0x11407f86710676 0x4d409c802f003e 0x9cc468826d0276 0x11602786a4805f) (w 0xf32027c05d1639 0x13c53185bf0482 0x1034046404f824e 0x13e027813300de)))))) (q (q (q (q (q (w 0x832028c01f0265 0x144037833b024a 0xbe017804f003e 0x36409a8bbb0095) (w 0x1bc046812500ca 0x4cc00f804b824e 0x12c099404f803e 0x90403386e280a3)) (q (w 0x5453184cb046a 0x15601b8543024e 0x48c01b854309d1 0x166027805100aa) (w 0x1124134818d1639 0x1641758b8d1882 0x13c02a81230276 0x9a40c6404f80a2))) (q (q (w 0xc2028cc410892 0x25a02ac0e700b6 0x61a02cc87908d2 0x9a4002406788d2) (w 0x34e13680048157 0x1206cc26f0009 0x147c00240e58a36 0x4c628480048217)) (q (w 0x1209ac4690009 0x13ec23741459116 0x61e280800482b7 0xf820c6c5170009) (w 0x9cc002419989f6 0x70e28c80048377 0x120e9c2770009 0x16cc00241d784ea)))) (q (q (q (w 0x76e4c8800483b3 0x120eec9f30009 0x1b2c00241e1940e 0x79e3dc800483c7) (w 0x120f5ca730009 0x2b1400241f1953a 0x7d65e5800483e7 0x120fbcc2d0009)) (q (w 0x41c00241fb8c9a 0x7f65288004820f 0x12101cb570009 0x18ac002420793fa) (w 0x82e54b80048413 0x12066c0cd0009 0x197c002421391e6 0x8664fc8004842f))) (q (q (w 0x1210dc4ad0009 0xc9c00242238566 0x89e65d8004844b 0x45a04bc4fb012d) (w 0x13ec0a4411789f6 0x87610e80048293 0x120f2c1e50009 0x68c002422d864a)) (q (w 0x8c623b80048347 0x12119c4f50009 0xa7c002423589be 0x8e62788004846f) (w 0x1211ec9950009 0x2c5c00241198232 0x90e21e80048483 0x12122c25d0009))))) (q (q (q (q (w 0x2bc002404d809a 0x91e1668004815f 0x12124ca950009 0xb4002424b86ce) (w 0x93e5ef8004805b 0x12128c4fb10fd 0xaa400240cf819e 0x18e031800484a7)) (q (w 0x1201fc03f0009 0x15c002406d80da 0x8e011800480af 0x1212ac8f90009) (w 0x51c0024257956e 0x21e0438004828f 0x12082c1050009 0x3c4002415f82be))) (q (q (w 0x406080800481e3 0x120c9c1930009 0x72400240a7814e 0x12602480048393) (w 0x120e0c1c10009 0x284002405b80b6 0x3ce07980048143 0x1203cc0790009)) (q (w 0x144002402f805e 0x13e027800480a3 0x1202ac0550009 0xf3c517400580ce) (w 0x1a8405c876280cf 0x1b8c09787628173 0x132c55f412f8d8a 0x13a43ac86470896)))) (q (q (q (w 0x2e40978127003e 0x4be09a8b5e8173 0x2c720b0c1611639 0x4e400d425985da) (w 0x14ec01b401b8e3e 0x1be03786f08273 0x96e63a82290b21 0x3062010c0070041)) (q (w 0x2264405425d834e 0x9542fa892e84bf 0x2a04596425582fa 0x1f644648433092a) (w 0x5ec0bb817d0fd6 0x1d9a130c7830ff6 0x97e29e853904be 0x97a131c53b0fb1))) (q (q (w 0x1f6212fc47d08f6 0x5f40bb8c690a7e 0x226412a426582f6 0x11f423d825f04ca) (w 0x6b424a88c684ab 0x1cd4020880d04aa 0x5dc59c878304c2 0x125c408817b02fa)) (q (w 0x11ec13181fa8083 0x1f62020c0410902 0x1040bbc7670a86 0x10400a81768083) (w 0x3c00c80b48083 0x211c07a81c6801f 0x5ee0428bf282ef 0x2cc0b28af90435))))))) (q (q (q (q (q (q (w 0x2141c0819902f6 0x4402f801e8167 0x5dc3bf40b38166 0x35447541658fce) (w 0x5de42487a681ab 0x216059808501c1 0x1a9200dc01b0bd1 0xed41e3827b118e)) (q (w 0xe62059c3b10822 0x10400b40e18082 0x4e0208012802f 0x287a006c0410019) (w 0x1043a4417b8082 0x666020860882fb 0x85a0e3c0411885 0x10411b41fb8082))) (q (q (w 0xae020802a842f 0x33a08cc0410231 0x10415d40cf8082 0x5c60208170846f) (w 0x722053c041014d 0x10405041c98082 0x28600a808e8083 0x1672067c0cf08d5)) (q (w 0x2e5c400863b0452 0x2e0c3cc81ad09ae 0x150c3b180151236 0xfdc3ea824108ca) (w 0x1ffc0c682090aba 0x9560668203097a 0x2f3c190825b0359 0x54175879901da)))) (q (q (q (w 0x30436884bd0efe 0x1f5405381e3090a 0x2004029819901c2 0x95424784930932) (w 0x80c1e2877f0f6a 0x5462340a7819a 0x150c3d540e18dea 0xdf41bd81d481db)) (q (w 0x1a9a0ccc6130dd2 0x1d6c20384111526 0x7cc0f341d581da 0x95607c836083c7) (w 0x22cc0ae843301bd 0x63406581d5010a 0x6ec3d7837d06f6 0x1ba409d805b0f56))) (q (q (w 0x3b43ad80150f22 0x43e740df8f66 0x1ecc374813b01be 0x1ebc00a87910f56) (w 0x37e076875b0602 0x1eac06f85350f95 0xc4409b868081bf 0xdf41bd805d0dd2)) (q (w 0x1ddc3d780150f22 0x4de076875b01be 0x72c25881990c71 0x37c3bb837f06f6) (w 0x27dc0b440df8f5e 0x37c3df81350432 0x14fc3dd81370e7a 0x1d6c3d585350f96))))) (q (q (q (q (w 0x14ec3d540df81da 0xcfc13540df81be 0x126c174825081db 0x47c4208368826f) (w 0x3dc07c821a82bb 0x482011c0230376 0x61c15f4121909e 0xba44fb818f0d86)) (q (w 0xb620b4cb21021a 0x934046419985ea 0x4cc09382f506f2 0x7c02e81828397) (w 0x33c07741838396 0x108c12181e7037a 0xbe40c9818d0412 0x3be0fe80c2819f))) (q (q (w 0x11ac061805b0221 0x7c0c180cf0316 0x97412a81c0819f 0x5cc0ba81a716be) (w 0x42643081088317 0x89c0c1818b0185 0x15c422f88068317 0x237c30c84070a1e)) (q (w 0x20fc0ec8b6d097a 0x68448089030b5a 0x53418d835f1286 0x298c1b980e10062) (w 0x5cc0ba818b002a 0x89c17c818302d2 0x61402f8061019e 0x5ac08840e1803e)))) (q (q (q (w 0x89c070818d0486 0xc4a070c01f019e 0x17c0c381c104aa 0x69c0ef8b5f00c2) (w 0x6f411c855f0186 0x89c070823f0476 0x5cc0ba801f019e 0x43a067c2f90306)) (q (w 0x442013c0270002 0x21cc0e480e1802a 0x26c45e4817309c6 0x1d34070410f819e) (w 0x894088410f821e 0xaaa087c015021e 0x1d343b186c5080e 0xf40a081110a86))) (q (q (w 0x5a412680fd06e6 0x33c00a803105ea 0x70c1dc81108283 0x131c03581bd0abe) (w 0xbd400a815306f2 0x1ae0a080cf1362 0x157c0c384870221 0xcec1b9820d037a)) (q (w 0xbd400a817300d6 0x2ec60b406b821e 0x33c0a0806b0332 0x5445ce811080d7) (w 0x7bc3bf40bb802a 0x2fa20a0c8011076 0x19ec3b684070456 0x150c08a832f0e9a)))))) (q (q (q (q (q (w 0x2ec0d681410222 0x2ee4d880150062 0x2ec12680fd12b5 0x5a40b9817500d6) (w 0x1ae08782f50306 0x6345e481970e25 0x26c4087806b0326 0x822035c0cf05ea)) (q (w 0x33c06281e5015a 0x2ee0f98240815b 0x64c05d80ad08d5 0x3161748110815b) (w 0x2f240c682430392 0x3f60c980ad019e 0x444003825b0779 0x8b4247821f03c2))) (q (q (w 0x12cc18d80fd0412 0xfdc4cb80cd097a 0x2ec0358183071e 0x2b40be81c90472) (w 0x63412180cf1792 0x31410440cd8326 0x7240668427074e 0x6345e48243015a)) (q (w 0x442056c0cf0326 0x90c0678bc90392 0x6d40df81910ab2 0x1d8a062c55903c6) (w 0xc42a18115027e 0x109c074876c819b 0x1dac28781c3145a 0x126c0e4855f09c2)))) (q (q (q (w 0x4fc30d811111be 0x1d8c3ae87730872 0x150c5e4840702e6 0x60c0b48031018a) (w 0x1292062c0ad019e 0x20c11b40e9815a 0x63c0788003057e 0x1f4407480838d86)) (q (w 0xba40678bc9015a 0xd404140e9818a 0x30a01ac2e90936 0xd405681830376) (w 0x20e06280cf1792 0x71423388e908e5 0x30c18a8c2b0636 0x13e4040850f000e))) (q (q (w 0x3c11b855f035a 0x6040dc81b30312 0xc04182bf10c6 0x2b4035818302d2) (w 0xd407482e9080e 0x1e0678bc9018a 0xba453d81d901dd 0x1c056818302e6)) (q (w 0xd62a186a0801f 0x452035c13513e1 0x442040c0ad001e 0x1db425f832f00d6) (w 0x143c20884450a86 0xc401a8031133a 0x33c003800f014a 0x3040b480810306))))) (q (q (q (q (w 0x20ca003c00f0062 0x7a40ff82030002 0x8cc02d8107026a 0x14ec2a181af0eda) (w 0x1e2418d87df06c6 0x20603d823480d7 0xb04098822f0349 0x462041c10b0156)) (q (w 0x29611a833f0686 0x203c03b885d027d 0x6b463a83190166 0x8840d480470892) (w 0xa9c5338a69058e 0x11e1918301002a 0x17b446f84b70add 0xc8c5408a8d008e))) (q (q (w 0x48c02784390a8e 0x2a0437e8047802a 0x10e407385350aca 0x13e00a802100e6) (w 0x13c4758cb70f11 0x143c16382430aa2 0x1cc21c856d06d2 0x18942f980150042)) (q (w 0x2027c61b11be 0x1cc073804f0646 0x1aa027c0150042 0x26cc0e881ad10d6) (w 0xdb411083011706 0x2040ab406b858e 0x41c12480af00d6 0xe0c18d83330466)))) (q (q (q (w 0x13e40d7406b80b6 0x7f45a08485005a 0x1544163822101ba 0x1ac1b4836b0446) (w 0x13c0dd805b0706 0x10e4312861b0be6 0xb600a802100e6 0x15143558419070d)) (q (w 0x13e06f84150fae 0x159402780470001 0xf2c1ce8483054e 0x101c00380410762) (w 0xb4230845f1742 0x10e400a802100e6 0x29e40dc80288043 0xb1c64d402d85d2))) (q (q (w 0x11e06f86008083 0x19a00ec0df0039 0x37c04e404f81be 0x8e011823c80cf) (w 0x39a034c06901cd 0x3fc037406b8226 0x1ce1c880c880df 0x77416f808b1595)) (q (w 0xba439a407783d6 0x1ea409d88068103 0x37402b408b802a 0x1040f840578636) (w 0x482020c0150f52 0xb1c4658a250752 0xea204ec0150f52 0x20fc2f5836b09ee)))))))) (q (q (q (q (q (q (q (w 0x274160809b023e 0x8041d180dd0082 0x5e40b98343040a 0x6b400a87a90376) (w 0x21409840418636 0xb040c787350546 0x20204ec1bb03fa 0x8a040c8cb053a)) (q (w 0x26c0ba836109fa 0xb0404e8181033a 0x10404081fd03ee 0x8e0d680150376) (w 0x6ec0fb806d0581 0x232c001806c8083 0x604518406d8046 0x104163806d03b6))) (q (q (w 0x6b40118107038a 0x8e00a87a90376 0x29405182ab0db9 0xbac17486bd04f6) (w 0x1f943fb87d11196 0x9a020c80700f6 0x1fdc3f280411882 0x1bfc01181bb002a)) (q (w 0x8c04586fe8047 0x7e410083168047 0x564174819a804f 0x6b2036c1370083) (w 0x39409840818452 0x4c00d408b81b2 0x1634023400d801a 0xb7c63e85608027)))) (q (q (q (w 0x6e01880e70f5a 0x63404ec53b0d55 0x2b6357827b1742 0x26740d8811b0d39) (w 0x10cc540869a815f 0x1abc13d80ad015e 0x1aac3518ba1080e 0xddc0d180528167)) (q (w 0x11412283910592 0x2bc127899d024e 0xb7c03f8106818b 0x253c117820a80ff) (w 0x31c2bc807f00f2 0x2674059807f849e 0x2bc04e86ad018a 0x2b42b086af04f6))) (q (q (w 0x5fa056c4071742 0x12c02240438086 0xab400a8000815f 0x1aac01a86ab0d36) (w 0x2bc05686af0d5a 0x39a056c6af1742 0x39a057c7ad0b82 0xc2c01440b389a2)) (q (w 0xc05781ad0452 0x543ca80e7068a 0xac14440298062 0xa41638922818b) (w 0x2bc0d682291712 0x543ca80e7068a 0xc4001801b0e2e 0x19c0e682108053))))) (q (q (q (q (w 0x215445484610796 0x2f443585eb0be2 0x1f5c38a8029013e 0x2bc0d682291712) (w 0x543ca80e7068a 0x2cc1da80950762 0x6c38b80310006 0x2b420884071742)) (q (w 0x15f426d817a8053 0x56c52f80290866 0x1eb408b80950166 0x6c38b80e7068a) (w 0x101c5d080ad0822 0xc403480c48053 0x9ea033c7ad01ce 0x47408f40298052))) (q (q (w 0x17ac2f6883f0b4e 0xccc39683b10aa2 0x2d0406e80690792 0x45c5c480030086) (w 0x1e543d680e71742 0x10e42b28031002a 0xa405684110fa6 0x101c5d0801b0e2e)) (q (w 0x39c01680ad0822 0x2e8420384110062 0x6e09c8beb015a 0xa6109818d00fd) (w 0xb40f58717028e 0x47a04fc03101ce 0x17b42d68369017a 0x2941e4833304a6)))) (q (q (q (w 0x1eb401b86ed0006 0x2d0406e80150f2a 0x6ec01681eb0e2e 0x27c13d80e70062) (w 0x10443e984071742 0x299a016c01b015a 0x11c403858d05aa 0x10cc1db82d10092)) (q (w 0x20fc50781650bd6 0x28c42380f50802 0x104c3fc871d080e 0x1bc43bf87e70816) (w 0x101c0f58c5703da 0x1f5400a8799000e 0xb45d080ad0036 0xde01687d50182))) (q (q (w 0x27e146868f0405 0xc043f380010fa9 0x315c04f8807002a 0xdc0dd840703d6) (w 0xb45d0801b000e 0xa601480488037 0x6e016801b011d 0x150c05c4037839e)) (q (w 0xb400d87d5006e 0xb61a382348037 0x218c160808305fd 0x1b34155809b007e) (w 0x16401087e5005a 0x6c376807b10ee 0x1543d687e3002a 0x25c07381bb0fa6)))))) (q (q (q (q (q (w 0xafc0eb84a2806f 0xe240c784490586 0x16453b842904fa 0x84201fc15f10f2) (w 0x6b406a80db06ca 0x31040eb80b48093 0xfc024806115fe 0x4a01fc879058e)) (q (w 0xdb418f83a10356 0xb4401f815d017e 0x22d42d185cd0bd6 0x232c2198437086a) (w 0x16c441f86db1376 0xab454085ad0b5e 0x1cbc0bb82ab01ea 0xc0c4758123102e))) (q (q (w 0x25c00a801b0a6a 0x1b6a009c0370146 0x41558023005a 0xc0400a85350606) (w 0x4c03d805b0706 0x25c00d88ef0146 0x5409988e3006e 0x572009c12b1106)) (q (w 0xac236402d8636 0x1a453a806d00d6 0xc3ea82ab0292 0xc408b80130036) (w 0x1f4c29d87ad01ce 0x50c0b840378a76 0x29ac38b80670b92 0x1eb407380950926)))) (q (q (q (w 0x71a01fc0310082 0x12607380310a16 0x8a422f801d0c49 0x1f7c36681ad0876) (w 0xc01f8067015e 0x1f5c38a801b0fa6 0x4c018804102f2 0x7607383450faa)) (q (w 0x14ec01b809b0092 0x1b3201fc013022e 0xb0403482c707f6 0xc3ea80431682) (w 0x39c01880130036 0xfc020c7e50f5a 0x116c01b809b0092 0xde00981170a76))) (q (q (w 0xaac00180a50d99 0x6c3e9800f0faa 0x1eb407380310026 0x2cc00e846a807f) (w 0xb04285805b0082 0x39c0dd803f0136 0xdc3ca80310026 0xfe03b8012803b)) (q (w 0x4d405380f50059 0x117c3f387fd0efe 0x93c16387010c4a 0x6340a38433032e) (w 0x11a016c0130036 0x13c1e7836d0aa6 0x10d416882151066 0x26ec54085eb0776))))) (q (q (q (q (w 0x24107878f107e 0x6c01087331036 0x260f680a30026 0x2bfc620801115f1) (w 0x8543f888c7035a 0x299a008c7b10006 0x1fdc00882c7113a 0x28c004877d0fde)) (q (w 0x2002004c013043a 0x20fc2f582150aa2 0x1dfc40388470646 0x30c00487b50fce) (w 0x48c01f8119005a 0x3c00e853f0146 0x2b2a004c013006e 0x4601480cb010e))) (q (q (w 0x250c000845f0fcd 0x20fc30c80110046 0x2945a080dd1346 0x6c01f80030232) (w 0xc04009800f003a 0x2402d83830376 0x2a043ab4003806e 0x57c0fd843300fe)) (q (w 0x1c3b0875d06a6 0xab4000400981ca 0xbec0cb8146801f 0x4540c680090232) (w 0x1d8c15586c5001e 0x1c2a187610036 0x28c01b80030026 0x10cc0a34003803a)))) (q (q (q (w 0x51410083128013 0x460e88929043e 0x234200ec0031711 0x20437c4023807e) (w 0xdb41108bef1182 0x117c16386250be6 0x51c4488433032e 0x6c01086ff031a)) (q (w 0x23445de86f10026 0x4c00380230232 0xc373801d0dde 0xe0998003171a) (w 0x189446885b500e9 0xd6a00ec94308be 0x28400e814f0072 0x22c098837306ea))) (q (q (w 0x109c1f7820b0496 0x90c24c849300e6 0x39412382ef000a 0xf429d8013048a) (w 0x7600d80150062 0x10cc0538aa311a1 0x2a41128147069e 0x332010c0150062)) (q (w 0x2c8400a88d110b6 0x1c00e81190042 0x54018803d0a76 0x38400d80130006) (w 0x194255401b8006 0x12c037808d024a 0x6c09380030026 0xd200dc09d0007))))))) (q (q (q (q (q (q (w 0xc00d86ab007e 0x1fc54086a2803b 0x6340a38433032e 0x1ab402286af0d56) (w 0x4c00d80070006 0x8400786bc8043 0x1ab402286af0d56 0x1a6c00e869d0006)) (q (w 0xc009801b000e 0x3c00a8034801f 0x58a001c0030d56 0x65457f8c411242) (w 0x25c001801f05d6 0x3c29d8030801f 0x4e07b80ec801f 0x59a00dc2eb0075))) (q (q (w 0x3c08b401d85d6 0x40c00b800c801f 0x49c2658161079a 0x2ac15f400d8006) (w 0x3c001819505ba 0x8655e80e6802f 0xc17880e5196d 0x14fc3c24023801e)) (q (w 0xb9c0b3402d81ce 0x75c0588092806b 0x464030805f02de 0x6544908017001e) (w 0x248401a8003003e 0x74001801f032a 0xc00f81951242 0x30a00ec879002f)))) (q (q (q (w 0x39c5408433028e 0xb403b80070232 0x22340078017003a 0x5c086801701ce) (w 0x7644080e6802f 0x2a64073402d802e 0x8c10a8118806b 0x1c2011c00f000e)) (q (w 0x157c242828705da 0x394178800503c6 0x3c011817901e6 0x1dca002c003003e) (w 0x150c1568a810012 0x4640608b21001e 0xd400380e7000a 0x4440078017005a))) (q (q (w 0x260018259002e 0x16002801791de 0x1124084820100a5 0x2ef400182eb00a2) (w 0x1459688d1001e 0x1bc4001801f0046 0x3c00b80070012 0xc12c8009171a)) (q (w 0x7c176800c800b 0x5400e40098006 0x40c08c400d800a 0x5e00780030c8e) (w 0x5c00480150041 0x14007800d000e 0x544688003003e 0x17c0314005800a))))) (q (q (q (q (w 0x1ec0ed813d0162 0xc0ca805b0376 0x144418009801e 0x342006c003003e) (w 0x24400ec05d02aa 0xbc40428acb0016 0x1c002820b01e6 0xc00f800d001e)) (q (w 0x63403c80ba8043 0x8e00780070052 0x61c5a080570625 0x4b42b1855d058e) (w 0x72014c1d1001e 0x17dc5f880fb00fa 0xb1c2af81871682 0x117c31285f309ba))) (q (q (w 0x442428029080e 0x184091812d0706 0x3c003811903a2 0x6c01080231286) (w 0x140068003003e 0x26401282568023 0x760078003016e 0x96007823101c5)) (q (w 0x740a5855903c5 0x9405b81550066 0x3c003811903a2 0xbb40028003003e) (w 0x84030801114be 0xc002801f0036 0x2b2c0794011801a 0x3c001820b0026)))) (q (q (q (w 0x22e400088ba8027 0xc04097802f00c2 0x6c011802b0062 0x7c1a183a5042e) (w 0x4400981190006 0x3c0068007000a 0x22402f80fa8003 0x11ac0758a850262)) (q (w 0x46007804d01a6 0x16c083894508d5 0x3ea009c1d1001e 0xd5c0138201074a) (w 0x4640e8801300be 0x5b200dc011001e 0x443c401d833e 0xc00d801e8043))) (q (q (w 0x84003801b800a 0xf7a010c001001e 0x3c02680d3067e 0x46400981108047) (w 0x1400080210046 0x4e0078003003e 0x11ac03080f90381 0x18400e40258706)) (q (w 0x3c009805f000e 0x7d200ec003003e 0x2c00c81d3020a 0x1c02f8025003a) (w 0x84011800f0026 0xc00f80050002 0x7c00480c08003 0x43ea80050006)))))) (q (q (q (w 0x600087d5111a 0x3c08080e50019 0x81a004c001000a 0xc60982af05ee) (w 0x2202005c0a9001e 0xc40048119000e 0xc00f800b002a 0x260028001001e)) (q (w 0x2e0018285002d 0x7c00280010012 0x4a406b40098006 0x22403e81b70262) (w 0x11ac542890117e2 0x1840b6814503ea 0x1c179823b040e 0x2402f801b0022))) (q (w 0x400580a9001e 0x1801f000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h59 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4137 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1113 82),(R u59 Z2173 59),Z3641⟩,⟨(R u65 Z443 65),Z1287,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z679,Z1447,Z2947,Z3981⟩,⟨Z917,(R u98 (R u65 Z1694 65) 98),Z3317,Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4155,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,Z2247,Z3762⟩,⟨Z518,(R u82 Z1329 82),Z2692,Z3923⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1503,Z3001,Z4004⟩,⟨Z970,(R u34 Z1812 34),Z3432,Z4074⟩⟩,⟨⟨(R u65 Z226 65),Z1216,Z2339,Z3817⟩,⟨Z592,(R (R Z1390 u95 95) u123 123),Z2757,Z3942⟩,⟨Z792,Z1533,(R u63 (R u59 Z3036 59) 63),(R Z4023 u107 107)⟩,⟨(R u82 Z1012 82),(R u34 Z1923 34),Z3496,Z4094⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1248,(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨Z620,Z1425,Z2804,(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1552,(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨Z1065,(R (R Z2116 u107 107) u109 109),Z3594,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4141,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,Z2224,Z3697⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z698,(R (R Z1471 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z948,(R u98 Z1731 98),Z3325,Z4061⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4159,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1191,Z2294,Z3774⟩,⟨Z525,(R u59 Z1345 59),Z2700,Z3927⟩,⟨Z778,Z1510,Z3013,Z4010⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z3458,Z4078⟩⟩,⟨⟨(R Z270 u2 2),Z1223,Z2344,Z3829⟩,⟨Z603,Z1395,Z2781,Z3946⟩,⟨Z797,Z1538,(R u59 Z3074 59),Z4027⟩,⟨Z1037,(R (R Z1955 u101 101) u104 104),Z3536,Z4098⟩⟩,⟨⟨(R Z377 u7 7),Z1265,Z2525,Z3875⟩,⟨Z625,Z1429,(R (R Z2880 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨(R u18 Z894 18),(R (R Z1629 u31 31) u64 64),(R (R Z3198 u61 61) u64 64),Z4044⟩,⟨Z1072,(R u34 Z2126 34),Z3613,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2230,Z3735⟩,⟨Z488,(R u18 Z1306 18),Z2671,Z3914⟩,⟨Z713,(R Z1494 u95 95),Z2966,Z3990⟩,⟨Z953,(R u98 Z1737 98),Z3335,Z4065⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,Z1200,(R (R Z2302 u47 47) u61 61),Z3800⟩,⟨Z541,(R u59 Z1356 59),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨Z782,Z1515,(R u63 (R u59 Z3019 59) 63),Z4014⟩,⟨(R u18 Z985 18),(R Z1875 u39 39),Z3464,(R Z4084 u109 109)⟩⟩,⟨⟨Z289,Z1227,(R (R Z2376 u109 109) u112 112),Z3847⟩,⟨Z612,Z1406,Z2788,(R Z3952 u112 112)⟩,⟨Z820,Z1542,(R u59 Z3081 59),Z4031⟩,⟨Z1051,Z2029,Z3543,Z4102⟩⟩,⟨⟨(R Z405 u104 104),Z1273,Z2541,Z3895⟩,⟨Z632,Z1436,Z2898,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z903 82),Z1646,(R Z3203 u64 64),Z4048⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3618,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1158 71),Z2236,Z3758⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),Z2681,Z3918⟩,⟨Z721,(R (R Z1499 u95 95) u125 125),Z2994,(R Z3997 u109 109)⟩,⟨Z963,(R u98 (R Z1745 u66 66) 98),Z3352,(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,Z2332,Z3808⟩,⟨Z565,Z1369,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3937⟩,⟨Z786,Z1528,(R u63 (R u59 Z3029 59) 63),Z4018⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z3489,Z4090⟩⟩,⟨⟨(R u71 Z332 71),Z1234,Z2446,Z3855⟩,⟨Z616,Z1418,Z2795,Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),Z1548,Z3113,Z4035⟩,⟨Z1058,Z2070,Z3582,(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z426 1),Z1282,(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨Z652,Z1440,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3977 u79 79)⟩,⟨(R u82 Z910 82),(R (R Z1657 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),Z4052⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3633,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1115 82),(R u59 Z2180 59),Z3661⟩,⟨(R u65 Z446 65),Z1288,Z2594,Z3905⟩,⟨Z694,Z1455,Z2948,Z3982⟩,⟨Z922,(R u98 (R u65 Z1695 65) 98),Z3318,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,Z2265,Z3763⟩,⟨Z519,(R u82 Z1332 82),Z2693,Z3924⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1504,Z3003,Z4005⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),Z3434,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1217,Z2341,Z3823⟩,⟨Z595,(R (R Z1392 u95 95) u123 123),Z2776,Z3943⟩,⟨Z793,Z1534,(R u63 (R u59 Z3037 59) 63),(R Z4024 u109 109)⟩,⟨Z1021,(R u34 Z1924 34),Z3498,Z4095⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1259,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨Z621,Z1426,Z2805,(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1606,(R (R Z3122 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z1069,Z2117,Z3595,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2227,Z3726⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),(R (R (R Z2645 u99 99) u119 119) u123 123),Z3911⟩,⟨Z701,(R (R Z1473 u31 31) u61 61),(R Z2963 u125 125),Z3986⟩,⟨Z950,(R u98 Z1732 98),Z3327,Z4062⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,Z1192,(R (R Z2297 u47 47) u61 61),Z3793⟩,⟨Z529,Z1349,Z2710,(R Z3929 u107 107)⟩,⟨Z779,Z1512,Z3015,Z4011⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),Z3460,(R Z4081 u107 107)⟩⟩,⟨⟨Z282,Z1224,Z2345,Z3830⟩,⟨Z604,Z1399,Z2782,Z3948⟩,⟨Z814,Z1539,(R u59 Z3075 59),Z4028⟩,⟨Z1038,Z2025,Z3538,Z4099⟩⟩,⟨⟨(R Z378 u7 7),Z1267,Z2537,Z3878⟩,⟨Z628,Z1430,(R (R Z2881 u55 55) u64 64),(R Z3968 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1630 u31 31) u64 64),(R (R Z3199 u61 61) u64 64),Z4045⟩,⟨Z1074,(R u34 Z2131 34),Z3614,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2232,Z3739⟩,⟨Z491,(R u18 Z1308 18),Z2678,Z3915⟩,⟨Z718,(R (R Z1495 u95 95) u125 125),Z2972,Z3992⟩,⟨Z960,(R u98 Z1739 98),Z3337,Z4066⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,Z2329,Z3801⟩,⟨Z546,(R u59 Z1357 59),Z2733,Z3934⟩,⟨Z783,Z1516,(R u63 (R u59 Z3023 59) 63),Z4015⟩,⟨(R u82 Z997 82),Z1905,Z3465,(R Z4085 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1228,(R (R Z2377 u109 109) u112 112),Z3848⟩,⟨Z613,Z1407,Z2789,Z3954⟩,⟨(R (R Z825 u79 79) u112 112),Z1545,Z3091,Z4032⟩,⟨Z1052,Z2031,Z3553,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u1 Z414 1),Z1274,(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z633,Z1437,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3974 u79 79)⟩,⟨(R u82 Z906 82),(R (R Z1654 u95 95) u128 128),Z3220,Z4049⟩,⟨(R u18 Z1093 18),(R u98 Z2151 98),Z3619,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4151,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u71 Z1161 71),Z2240,Z3759⟩,⟨Z512,(R u82 Z1323 82),Z2682,(R Z3919 u79 79)⟩,⟨Z722,Z1500,Z2995,(R Z3998 u109 109)⟩,⟨Z964,Z1799,Z3375,Z4071⟩⟩,⟨⟨(R u1 Z212 1),Z1213,Z2333,Z3809⟩,⟨Z569,Z1370,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3938⟩,⟨Z787,Z1529,(R u63 (R u59 Z3030 59) 63),Z4019⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),Z3491,Z4091⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1235,Z2450,Z3860⟩,⟨Z617,Z1421,Z2799,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),Z1549,Z3117,Z4036⟩,⟨Z1059,Z2076,Z3586,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z434 65),Z1283,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨(R (R Z666 u79 79) u109 109),Z1441,Z2912,(R Z3978 u79 79)⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),Z3635,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4139 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1120 82),(R u59 Z2186 59),Z3665⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),Z2624,(R Z3907 u107 107)⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z934,(R u34 Z1720 34),Z3319,Z4059⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2269,Z3764⟩,⟨Z522,Z1337,Z2696,Z3925⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1507,Z3004,Z4006⟩,⟨(R u18 Z972 18),(R u34 Z1814 34),Z3451,Z4076⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1218,Z2342,Z3826⟩,⟨Z596,(R (R Z1393 u95 95) u123 123),Z2778,Z3944⟩,⟨Z795,Z1535,(R u59 Z3042 59),(R Z4025 u112 112)⟩,⟨Z1023,(R u98 Z1948 98),Z3500,Z4096⟩⟩,⟨⟨Z353,Z1262,Z2488,Z3873⟩,⟨Z622,Z1427,Z2859,(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1617,Z3177,Z4042⟩,⟨Z1070,(R u34 Z2119 34),Z3596,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1150 u7 7) u31 31),Z2228,Z3730⟩,⟨Z460,(R u18 Z1302 18),(R (R (R Z2646 u99 99) u119 119) u123 123),Z3912⟩,⟨Z707,Z1478,(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨Z951,(R u98 Z1735 98),Z3328,Z4063⟩⟩,⟨⟨⟨Z184,Z4161,Z184,Z184⟩,Z1197,(R (R Z2299 u47 47) u61 61),Z3794⟩,⟨Z530,(R u59 Z1350 59),(R (R Z2721 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨Z780,Z1513,Z3016,Z4012⟩,⟨(R u18 Z983 18),(R (R Z1850 u99 99) u104 104),Z3462,(R Z4082 u107 107)⟩⟩,⟨⟨Z287,Z1225,Z2374,Z3831⟩,⟨Z608,Z1400,Z2783,(R Z3950 u107 107)⟩,⟨Z815,Z1540,(R u59 Z3079 59),Z4029⟩,⟨Z1039,Z2026,Z3540,Z4100⟩⟩,⟨⟨(R u71 Z387 71),Z1268,Z2538,Z3879⟩,⟨Z630,Z1432,(R (R Z2883 u55 55) u64 64),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 Z901 82),(R (R Z1631 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),Z4046⟩,⟨Z1076,(R u34 Z2137 34),Z3615,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4148,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2233,Z3741⟩,⟨Z497,(R u82 Z1316 82),Z2679,Z3916⟩,⟨Z719,(R (R Z1496 u95 95) u125 125),Z2989,(R Z3995 u107 107)⟩,⟨Z961,(R u98 Z1740 98),Z3339,(R Z4068 u107 107)⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1210,Z2330,Z3803⟩,⟨(R (R Z560 u79 79) u107 107),(R u59 Z1361 59),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3935⟩,⟨Z784,Z1525,(R u63 (R u59 Z3024 59) 63),Z4016⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z3467,(R Z4086 u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z1229,(R (R Z2378 u109 109) u112 112),Z3849⟩,⟨Z614,Z1411,Z2793,Z3955⟩,⟨(R (R Z827 u79 79) u112 112),Z1546,(R Z3097 u64 64),Z4033⟩,⟨Z1053,(R Z2034 u39 39),Z3561,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z417 1),Z1277,(R u34 (R u18 Z2557 18) 34),(R Z3897 u79 79)⟩,⟨Z634,Z1438,(R (R Z2907 u119 119) u128 128),(R Z3975 u79 79)⟩,⟨(R u82 Z907 82),(R (R Z1655 u95 95) u128 128),Z3221,Z4050⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3620,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u71 Z1167 71),Z2241,Z3760⟩,⟨Z513,(R u82 Z1325 82),Z2690,Z3921⟩,⟨Z723,Z1501,Z2997,(R Z3999 u112 112)⟩,⟨Z966,(R u34 Z1810 34),Z3395,Z4072⟩⟩,⟨⟨(R u1 Z213 1),Z1214,Z2335,Z3813⟩,⟨Z575,Z1381,Z2753,Z3939⟩,⟨Z789,Z1530,(R u63 (R u59 Z3031 59) 63),Z4020⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z3493,Z4092⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1236,(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z618,Z1423,Z2800,Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),Z1550,(R (R Z3118 u123 123) u128 128),Z4037⟩,⟨Z1063,Z2088,Z3589,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z437 65),Z1285,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨(R (R Z670 u79 79) u109 109),Z1444,(R u59 Z2914 59),(R Z3979 u79 79)⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),(R Z4055 u109 109)⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3637,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4140 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),Z2223,Z3690⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),(R (R (R Z2641 u99 99) u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z697,(R (R Z1470 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z941,(R u34 (R Z1729 u2 2) 34),Z3321,Z4060⟩⟩,⟨⟨⟨Z161,Z4158,Z161,Z161⟩,Z1190,(R (R Z2271 u107 107) u112 112),Z3765⟩,⟨Z524,Z1341,Z2699,Z3926⟩,⟨Z777,Z1509,Z3007,Z4009⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),Z3452,Z4077⟩⟩,⟨⟨(R u65 Z237 65),Z1222,Z2343,Z3827⟩,⟨Z598,Z1394,Z2779,Z3945⟩,⟨Z796,Z1536,Z3071,Z4026⟩,⟨Z1025,(R u98 Z1950 98),Z3521,Z4097⟩⟩,⟨⟨(R Z374 u7 7),Z1264,Z2512,Z3874⟩,⟨Z624,Z1428,Z2875,(R Z3966 u79 79)⟩,⟨(R u18 Z891 18),(R (R Z1628 u31 31) u64 64),Z3197,Z4043⟩,⟨Z1071,(R u34 Z2125 34),Z3602,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1151 u31 31) u55 55),Z2229,Z3733⟩,⟨Z486,(R u18 Z1303 18),Z2647,Z3913⟩,⟨Z710,Z1481,Z2965,Z3988⟩,⟨Z952,(R u98 Z1736 98),Z3333,Z4064⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,Z1199,(R (R Z2300 u47 47) u61 61),Z3799⟩,⟨Z531,(R u59 Z1351 59),(R (R Z2722 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨Z781,Z1514,Z3017,Z4013⟩,⟨(R u18 Z984 18),(R Z1874 u39 39),Z3463,(R Z4083 u109 109)⟩⟩,⟨⟨Z288,Z1226,Z2375,Z3832⟩,⟨Z610,Z1401,Z2787,(R Z3951 u109 109)⟩,⟨Z817,Z1541,(R u59 Z3080 59),Z4030⟩,⟨Z1048,Z2028,Z3542,Z4101⟩⟩,⟨⟨Z396,Z1271,Z2539,Z3881⟩,⟨Z631,Z1433,(R (R Z2884 u55 55) u64 64),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z902 82),Z1643,(R (R Z3201 u61 61) u64 64),Z4047⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3617,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2235,Z3756⟩,⟨Z498,(R u82 Z1319 82),Z2680,Z3917⟩,⟨Z720,(R (R Z1497 u95 95) u125 125),Z2992,(R Z3996 u107 107)⟩,⟨Z962,(R u98 Z1742 98),Z3341,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4166,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1211,Z2331,Z3806⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1362 u31 31),(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨Z785,Z1527,(R u63 (R u59 Z3025 59) 63),Z4017⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z3488,Z4088⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1231,(R (R Z2379 u109 109) u112 112),Z3854⟩,⟨Z615,Z1412,Z2794,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),Z1547,Z3112,Z4034⟩,⟨Z1057,Z2064,Z3575,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z423 1),Z1280,(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨Z650,Z1439,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3976 u79 79)⟩,⟨(R u82 Z909 82),(R (R Z1656 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z4051⟩,⟨(R u18 Z1095 18),(R u98 Z2154 98),Z3632,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),Z2242,Z3761⟩,⟨Z517,(R u82 Z1328 82),Z2691,Z3922⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,Z2998,(R Z4000 u112 112)⟩,⟨Z967,(R u34 Z1811 34),Z3397,Z4073⟩⟩,⟨⟨(R u65 Z225 65),Z1215,Z2337,Z3816⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),Z2755,(R Z3940 u79 79)⟩,⟨Z790,Z1532,(R u63 (R u59 Z3035 59) 63),Z4021⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),Z3495,Z4093⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1247,(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨Z619,Z1424,Z2802,(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1551,(R (R Z3119 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z1064,(R (R Z2112 u107 107) u109 109),Z3591,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z440 65),Z1286,(R u98 (R u82 Z2586 82) 98),Z3903⟩,⟨Z671,Z1446,Z2922,(R Z3980 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),(R Z4056 u112 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3639,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
