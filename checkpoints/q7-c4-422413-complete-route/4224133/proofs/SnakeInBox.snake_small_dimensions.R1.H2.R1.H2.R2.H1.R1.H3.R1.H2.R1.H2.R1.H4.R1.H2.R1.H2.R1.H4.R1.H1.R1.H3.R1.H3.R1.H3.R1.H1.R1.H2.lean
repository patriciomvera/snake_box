import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2014705 : Store4 := (node (node (node (node (node (lf 155655) (lf 8120639541) (lf 132506789404873) (lf 1982578)) (node (lf 114910844559497) (lf 7047094345) (lf 1135043461982617780) (lf 114910844559497)) (node (lf 1946378251) (lf 132505178546321) (lf 3547567) (lf 1946378251)) (node (lf 11879653513) (lf 136903761928345) (lf 3162467) (lf 11879653513))) (node (node (lf 13355786375) (lf 1414197357230506010) (lf 1639378441399271468) (lf 13355786375)) (node (lf 10403111059) (lf 1486237360156401674) (lf 136905641238713) (lf 10403111059)) (node (lf 86322065875085) (lf 981902380739747986) (lf 3309861) (lf 86322065875085)) (node (lf 15906349229) (lf 1810525) (lf 3449251) (lf 15906349229))) (node (node (lf 2885804043) (lf 1548465) (lf 111225898279995991730552880) (lf 2885804043)) (node (lf 204823) (lf 14832771277) (lf 114852675792889672658419804) (lf 204823)) (node (lf 157232310435854) (lf 16443416725) (lf 3547567) (lf 157232310435854)) (node (lf 16174686381) (lf 139103053717661) (lf 85771570872336) (lf 16174686381))) (node (node (lf 1140973575) (lf 127007486189767) (lf 2007157) (lf 1140973575)) (node (lf 101715094462613) (lf 1712209) (lf 8658067569) (lf 101715094462613)) (node (lf 1482925) (lf 5973401673) (lf 3359063) (lf 1482925)) (node (lf 7852204085) (lf 1892455) (lf 126457662455886) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 12416622745) (lf 128108608430249) (lf 136355683172466)) (node (lf 7674638256168252850316) (lf 14564270279) (lf 991351) (lf 7674638256168252850316)) (node (lf 221203) (lf 1728595) (lf 3375385) (lf 221203)) (node (lf 8560118009301034123400) (lf 1794139) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 8389107765) (lf 131957301805228) (lf 11208417415)) (node (lf 14161240211) (lf 120410416439435) (lf 136904768684216) (lf 14161240211)) (node (lf 103914386137229) (lf 6241820755) (lf 3522863) (lf 103914386137229)) (node (lf 2886000655) (lf 6241869853) (lf 3375485) (lf 2886000655))) (node (node (lf 13624254603) (lf 696393) (lf 132506990739632) (lf 13624254603)) (node (lf 188423) (lf 15906480269) (lf 139104664395965) (lf 188423)) (node (lf 270361) (lf 12618104419557713690646) (lf 3260741) (lf 270361)) (node (lf 16174686353) (lf 1135028616763703452) (lf 1179664) (lf 16174686353))) (node (node (lf 5301723147) (lf 127008023109831) (lf 68727597867093) (lf 5301723147)) (node (lf 119309428007063) (lf 5436465169) (lf 1056881) (lf 119309428007063)) (node (lf 319495) (lf 8120901717) (lf 3211609) (lf 319495)) (node (lf 12685090997) (lf 108203214782563847118569510) (lf 126458199326806) (lf 12685090997)))) (node (node (node (lf 2617319431) (lf 16711622825) (lf 136904835670185) (lf 2617319431)) (node (lf 3422724115) (lf 15638077641) (lf 974951) (lf 3422724115)) (node (lf 120407060603027) (lf 12470512453668838203410) (lf 3359007) (lf 120407060603027)) (node (lf 1409195) (lf 121510733439179) (lf 3506545) (lf 1409195))) (node (node (lf 110511187370119) (lf 12685058205) (lf 925807) (lf 110511187370119)) (node (lf 86321931657363) (lf 1679437) (lf 1024123) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 14564368595) (lf 3506487) (lf 6936696433977169445004)) (node (lf 1360147563826987022) (lf 6241755165) (lf 3359103) (lf 1360147563826987022))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 64329148424243) (lf 7453250302387237781643)) (node (lf 83573018345606) (lf 12322920481182758551566) (lf 139104597278908) (lf 83573018345606)) (node (lf 2214797329) (lf 119311441649815) (lf 3211591) (lf 2214797329)) (node (lf 7717953587) (lf 1585337443753328672) (lf 113259898847256) (lf 7717953587))) (node (node (lf 113809185431687) (lf 963883583378350214) (lf 136905641320661) (lf 113809185431687)) (node (lf 119309428007049) (lf 5436416017) (lf 3260675) (lf 119309428007049)) (node (lf 1384489) (lf 8120901657) (lf 3244381) (lf 1384489)) (node (lf 16443154581) (lf 127558852821158) (lf 1785946) (lf 16443154581)))) (node (node (node (lf 4765048839) (lf 3422904347) (lf 1941613) (lf 4765048839)) (node (lf 5570453523) (lf 15638012041) (lf 113643749955258445950943288) (lf 5570453523)) (node (lf 119857237680266) (lf 133605361361107) (lf 3490079) (lf 119857237680266)) (node (lf 7315267629) (lf 990912328639266970) (lf 3309941) (lf 7315267629))) (node (node (lf 900812294115631238) (lf 16980091037) (lf 1974385) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 7315628109) (lf 2072701) (lf 954862087519248530)) (node (lf 8117414157133615890572) (lf 14832836821) (lf 3359035) (lf 8117414157133615890572)) (node (lf 7583703085) (lf 121510733455517) (lf 3473791) (lf 7583703085))) (node (node (lf 95118293082253) (lf 12027664488512367419398) (lf 134156727894226) (lf 95118293082253)) (node (lf 1253401) (lf 936862535504150670) (lf 1007727) (lf 1253401)) (node (lf 10805780625) (lf 118761685827734) (lf 3490127) (lf 10805780625)) (node (lf 16241811602) (lf 23757373539) (lf 119857237147676) (lf 16241811602))) (node (node (lf 97316511015053) (lf 5436416071) (lf 139104933028053) (lf 97316511015053)) (node (lf 7969822190145161576584) (lf 132505178595529) (lf 3350935) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 136903762043081) (lf 3440993) (lf 11879653543)) (node (lf 1396180759429398550) (lf 1908841) (lf 131956831289446) (lf 1396180759429398550))))) (node (node (node (node (lf 141838208024582) (lf 8120639529) (lf 132506789404841) (lf 2031736)) (node (lf 6493974569610265067656) (lf 5436416009) (lf 8121147507) (lf 6493974569610265067656)) (node (lf 237595) (lf 1080978823360118928) (lf 3383707) (lf 237595)) (node (lf 15637815465) (lf 1117012018962530504) (lf 3424615) (lf 15637815465))) (node (node (lf 10134610055) (lf 1414197356559417370) (lf 139104396091597) (lf 10134610055)) (node (lf 12013723795) (lf 120410416455883) (lf 136905574121688) (lf 12013723795)) (node (lf 103914386186389) (lf 1089988771796639890) (lf 3326245) (lf 103914386186389)) (node (lf 15906218125) (lf 6241869909) (lf 3539321) (lf 15906218125))) (node (node (lf 5033287691) (lf 1515697) (lf 132507057856689) (lf 5033287691)) (node (lf 5838675991) (lf 15906513101) (lf 114852675792889672658288700) (lf 5838675991)) (node (lf 157231907782670) (lf 9003002018649834406036) (lf 3178821) (lf 157231907782670)) (node (lf 11879653521) (lf 139103053652125) (lf 113259361976336) (lf 11879653521))) (node (node (lf 139279) (lf 113812943986823) (lf 68727597867123) (lf 139279)) (node (lf 119307280507029) (lf 5436465229) (lf 1056893) (lf 119307280507029)) (node (lf 12081004712) (lf 8120901719) (lf 3424599) (lf 12081004712)) (node (lf 12416622771) (lf 57731273252903) (lf 1687630) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 16711622837) (lf 136905372803273) (lf 138555109113976)) (node (lf 7674638256168252850312) (lf 15638012103) (lf 7986896983) (lf 7674638256168252850312)) (node (lf 221195) (lf 63227757764691) (lf 3424537) (lf 221195)) (node (lf 1400875) (lf 12765696388745191374874) (lf 3375473) (lf 1400875))) (node (node (lf 13355901063) (lf 4094009373) (lf 138554371571884) (lf 13355901063)) (node (lf 29139004497941) (lf 119860593524939) (lf 1121530463204868280) (lf 29139004497941)) (node (lf 121506572181645) (lf 6241853525) (lf 3359031) (lf 121506572181645)) (node (lf 7449436199) (lf 8389369941) (lf 3391869) (lf 7449436199))) (node (node (lf 10403045515) (lf 178126521466952) (lf 132506990543024) (lf 10403045515)) (node (lf 712727) (lf 8707854109071898132620) (lf 139104127525053) (lf 712727)) (node (lf 270353) (lf 12618104419007622332438) (lf 3293509) (lf 270353)) (node (lf 1080961228892078224) (lf 1135028616763637916) (lf 131951059927056) (lf 1080961228892078224))) (node (node (lf 122887) (lf 118211393151111) (lf 68727597867061) (lf 122887)) (node (lf 101715094446217) (lf 7583965261) (lf 3162371) (lf 101715094446217)) (node (lf 843815) (lf 5973385241) (lf 3359067) (lf 843815)) (node (lf 16443187381) (lf 108203214782563297027211302) (lf 1753174) (lf 16443187381)))) (node (node (node (lf 1543626759) (lf 16711622809) (lf 1080992019110232232) (lf 1543626759)) (node (lf 5570224147) (lf 14027399305) (lf 974935) (lf 5570224147)) (node (lf 120407060603019) (lf 120410953392339) (lf 3408159) (lf 120407060603019)) (node (lf 1417261) (lf 121510733439131) (lf 3359091) (lf 1417261))) (node (node (lf 92919001391241) (lf 16980091061) (lf 7449927759) (lf 92919001391241)) (node (lf 99516339658901) (lf 5436448843) (lf 8255332443) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 3522871) (lf 8117288054694580748428)) (node (lf 1360147563826954254) (lf 8389369885) (lf 3383707) (lf 1360147563826954254))) (node (node (lf 86321394720907) (lf 14228750536) (lf 111830139851395719213236274) (lf 86321394720907)) (node (lf 117657945956498) (lf 12322920481182758518798) (lf 139104060407996) (lf 117657945956498)) (node (lf 88521223381137) (lf 118211661586583) (lf 3342667) (lf 88521223381137)) (node (lf 417811) (lf 1585337443753263136) (lf 1245208) (lf 417811))) (node (node (lf 79174434898054) (lf 1035941177416278150) (lf 136905641320629) (lf 79174434898054)) (node (lf 6789122479188201341064) (lf 7583965201) (lf 3285391) (lf 6789122479188201341064)) (node (lf 3825541159) (lf 103972048106303450790821912) (lf 3318163) (lf 3825541159)) (node (lf 9002857885867424759956) (lf 1044962122311188646) (lf 131956025983066) (lf 9002857885867424759956)))) (node (node (node (lf 9597689991) (lf 8254808091) (lf 68727060930637) (lf 9597689991)) (node (lf 10134659219) (lf 8560262142083443769480) (lf 113643749955258445950812216) (lf 10134659219)) (node (lf 119857170497674) (lf 133605361377491) (lf 3522847) (lf 119857170497674)) (node (lf 7315365933) (lf 120960977617050) (lf 3252619) (lf 7315365933))) (node (node (lf 900812294652502150) (lf 139100905971869) (lf 62129856946257) (lf 900812294652502150)) (node (lf 1237015) (lf 14027432139) (lf 68727732084845) (lf 1237015)) (node (lf 2214780943) (lf 16443449557) (lf 3391803) (lf 2214780943)) (node (lf 7583703081) (lf 139103053766861) (lf 3506559) (lf 7583703081))) (node (node (lf 112710479126669) (lf 12027736546106405347334) (lf 134156727894194) (lf 112710479126669)) (node (lf 84628054252200188107210772) (lf 114363102478478) (lf 974959) (lf 84628054252200188107210772)) (node (lf 160532187676712) (lf 118211594469526) (lf 3539279) (lf 160532187676712)) (node (lf 1482805) (lf 23757471843) (lf 1277980) (lf 1482805))) (node (node (lf 97316511015049) (lf 7047028807) (lf 139104933028021) (lf 97316511015049)) (node (lf 7969822190145161560200) (lf 114912858284177) (lf 3449251) (lf 7969822190145161560200)) (node (lf 12416524455) (lf 119311441666201) (lf 3490145) (lf 12416524455)) (node (lf 1396180759429300246) (lf 66528037642343) (lf 136354877866086) (lf 1396180759429300246))))) (node (node (node (node (lf 1138823) (lf 8120639513) (lf 136904835915977) (lf 2064508)) (node (lf 7674566190327676371080) (lf 7047028745) (lf 8121147495) (lf 7674566190327676371080)) (node (lf 6107144219) (lf 1080978823360086160) (lf 3178773) (lf 6107144219)) (node (lf 15637881001) (lf 977398781112287384) (lf 3309929) (lf 15637881001))) (node (node (lf 11208351879) (lf 1548349) (lf 139104396091565) (lf 11208351879)) (node (lf 14161207443) (lf 113813212455051) (lf 136905574121656) (lf 14161207443)) (node (lf 103914386186381) (lf 1089990970819895442) (lf 3457327) (lf 103914386186381)) (node (lf 3288686631) (lf 6241869901) (lf 3187075) (lf 3288686631))) (node (node (lf 9597722763) (lf 12685090977) (lf 132507057660081) (lf 9597722763)) (node (lf 5838675991) (lf 15906611405) (lf 114852675792889672121417788) (lf 5838675991)) (node (lf 1318945) (lf 1761367) (lf 3195205) (lf 1318945)) (node (lf 16174686377) (lf 1135028616763703500) (lf 119856431841296) (lf 16174686377))) (node (node (lf 5301739535) (lf 127008023060679) (lf 66528306159669) (lf 5301739535)) (node (lf 101715094462601) (lf 5436465225) (lf 8658034801) (lf 101715094462601)) (node (lf 1368103) (lf 5973401625) (lf 3490135) (lf 1368103)) (node (lf 12685058227) (lf 108203214782563847118798918) (lf 131955220676686) (lf 12685058227)))) (node (node (node (lf 1105927) (lf 136901614280857) (lf 136905372803241) (lf 1105927)) (node (lf 7674638256168252833928) (lf 13490512009) (lf 974963) (lf 7674638256168252833928)) (node (lf 6107127819) (lf 63228026216531) (lf 3490073) (lf 6107127819)) (node (lf 368683) (lf 12765696388745191309338) (lf 3457393) (lf 368683))) (node (node (lf 13356032135) (lf 8389107757) (lf 7584211047) (lf 13356032135)) (node (lf 46731190542357) (lf 113263389532298) (lf 8389615731) (lf 46731190542357)) (node (lf 121508719730837) (lf 7852499029) (lf 3408183) (lf 121508719730837)) (node (lf 7449403407) (lf 6241820701) (lf 3416479) (lf 7449403407))) (node (node (lf 13624270987) (lf 1679561) (lf 132506722107568) (lf 13624270987)) (node (lf 118207768879251) (lf 44535523139599) (lf 139104597410012) (lf 118207768879251)) (node (lf 2214830105) (lf 119311441748167) (lf 3342661) (lf 2214830105)) (node (lf 1466419) (lf 6241853521) (lf 136349106503696) (lf 1466419))) (node (node (lf 647183) (lf 127007486173319) (lf 13724936101522781667380) (lf 647183)) (node (lf 119307280490633) (lf 5436448785) (lf 3187075) (lf 119307280490633)) (node (lf 11275657350) (lf 8120901705) (lf 3391835) (lf 11275657350)) (node (lf 12685058197) (lf 128108608643271) (lf 136353804124246) (lf 12685058197)))) (node (node (node (lf 2617368583) (lf 136901614182553) (lf 1117020816129196200) (lf 2617368583)) (node (lf 3422773267) (lf 15638143177) (lf 2039929) (lf 3422773267)) (node (lf 85772310036618) (lf 133605092925651) (lf 3440927) (lf 85772310036618)) (node (lf 4094009387) (lf 121510733373595) (lf 3391859) (lf 4094009387))) (node (node (lf 110511187435657) (lf 12684992669) (lf 909415) (lf 110511187435657)) (node (lf 117108525703317) (lf 6241787981) (lf 1007731) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 16443416787) (lf 3211577) (lf 8117414157133615939732)) (node (lf 1360147563424301070) (lf 105181121517887267174711324) (lf 3408255) (lf 1360147563424301070))) (node (node (lf 95118293049483) (lf 1630279) (lf 111830139851395168316571698) (lf 95118293049483)) (node (lf 117657945956486) (lf 12322920480632667160590) (lf 1056891) (lf 117657945956486)) (node (lf 10805813401) (lf 118761685926086) (lf 3359055) (lf 10805813401)) (node (lf 942131) (lf 1585337443484827680) (lf 131951596797976) (lf 942131))) (node (node (lf 113259362508938) (lf 1035945575462789254) (lf 139104664576213) (lf 113259362508938)) (node (lf 7969714099905612644488) (lf 132505178595533) (lf 3293443) (lf 7969714099905612644488)) (node (lf 7046897705) (lf 136903762043093) (lf 3375457) (lf 7046897705)) (node (lf 7986372631) (lf 127558852591782) (lf 136354072559706) (lf 7986372631)))) (node (node (node (lf 10134560903) (lf 1414197357230571562) (lf 68727060930605) (lf 10134560903)) (node (lf 10403094675) (lf 1663051) (lf 113643749955258445145505848) (lf 10403094675)) (node (lf 51129237069845) (lf 133605092909203) (lf 3178789) (lf 51129237069845)) (node (lf 11879686315) (lf 120960977551514) (lf 3375481) (lf 11879686315))) (node (node (lf 1138699) (lf 139100905906333) (lf 62129856913489) (lf 1138699)) (node (lf 1677910035) (lf 14832738507) (lf 68727329366109) (lf 1677910035)) (node (lf 157232310468630) (lf 16443482325) (lf 3522875) (lf 157232310468630)) (node (lf 7583703057) (lf 121510733389981) (lf 3539327) (lf 7583703057))) (node (node (lf 918828891648401546) (lf 12027736550504451858438) (lf 134156727763122) (lf 918828891648401546)) (node (lf 84628054252200188107210760) (lf 114363102445710) (lf 1720445434587955310) (lf 84628054252200188107210760)) (node (lf 1417385) (lf 1777753) (lf 3162451) (lf 1417385)) (node (lf 7852171315) (lf 1884387) (lf 131951865233436) (lf 7852171315))) (node (node (lf 97316510998665) (lf 4899528713) (lf 1135043461982863572) (lf 97316510998665)) (node (lf 1269787) (lf 132505178595473) (lf 3482023) (lf 1269787)) (node (lf 11342766217) (lf 136903762043033) (lf 3514795) (lf 11342766217)) (node (lf 1396180759026647062) (lf 13282160193960348811304) (lf 138553901154406) (lf 1396180759026647062))))) (node (node (node (node (lf 1204359) (lf 11511308765289616048152) (lf 136904835915945) (lf 136355548954736)) (node (lf 7674638247921714299016) (lf 14027399367) (lf 8121147479) (lf 7674638247921714299016)) (node (lf 6107144219) (lf 1080978823225868432) (lf 3277077) (lf 6107144219)) (node (lf 15637749897) (lf 1117012018828214424) (lf 3244397) (lf 15637749897))) (node (node (lf 13355835527) (lf 4094074909) (lf 138554573168812) (lf 13355835527)) (node (lf 12013756563) (lf 120410282221707) (lf 136905573990584) (lf 12013756563)) (node (lf 103914654638221) (lf 5973385299) (lf 3506479) (lf 103914654638221)) (node (lf 3288686607) (lf 8389369947) (lf 3219847) (lf 3288686607))) (node (node (lf 10403029131) (lf 103366442483872) (lf 132506990739664) (lf 10403029131)) (node (lf 188435) (lf 14832738445) (lf 139104664527037) (lf 188435)) (node (lf 270365) (lf 12618104419557713788950) (lf 3227973) (lf 270365)) (node (lf 132503030800529) (lf 995415378645057692) (lf 126453501706256) (lf 132503030800529))) (node (node (lf 5301739535) (lf 118210990497927) (lf 68727329415253) (lf 5301739535)) (node (lf 119307280507017) (lf 7583965263) (lf 1056889) (lf 119307280507017)) (node (lf 335911) (lf 66526426882073) (lf 3539287) (lf 335911)) (node (lf 16443154611) (lf 108203214782563847118798886) (lf 136353267253326) (lf 16443154611)))) (node (node (node (lf 1006706695) (lf 12416524441) (lf 132506789159081) (lf 1006706695)) (node (lf 1812111379) (lf 14564335817) (lf 7986798679) (lf 1812111379)) (node (lf 745499) (lf 12470512451469814947858) (lf 3522841) (lf 745499)) (node (lf 352267) (lf 12765696388194831515674) (lf 3482023) (lf 352267))) (node (node (lf 84122371432583) (lf 8389107741) (lf 7584211023) (lf 84122371432583)) (node (lf 10182981059645553156114) (lf 119860459298954) (lf 8389615707) (lf 10182981059645553156114)) (node (lf 121508719730829) (lf 6241820693) (lf 3424567) (lf 121508719730829)) (node (lf 1360147563826987046) (lf 8389369933) (lf 3539325) (lf 1360147563826987046))) (node (node (lf 13624369291) (lf 1745097) (lf 1990771) (lf 13624369291)) (node (lf 118207768879239) (lf 44535523106831) (lf 139104597409980) (lf 118207768879239)) (node (lf 2214830097) (lf 119311441748119) (lf 3162439) (lf 2214830097)) (node (lf 434227) (lf 1585337443753328720) (lf 85772107743256) (lf 434227))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 139104933028083) (lf 113809185431691)) (node (lf 119309428007061) (lf 7583965257) (lf 3195139) (lf 119309428007061)) (node (lf 15436406918) (lf 5973286937) (lf 3490139) (lf 15436406918)) (node (lf 16443220149) (lf 127558852821190) (lf 126458467762266) (lf 16443220149)))) (node (node (node (lf 4764852231) (lf 1116994424494424216) (lf 1117024664621220008) (lf 4764852231)) (node (lf 5570256915) (lf 14564270217) (lf 113643749955258445950943320) (lf 5570256915)) (node (lf 119857237680274) (lf 118211795902611) (lf 3473695) (lf 119857237680274)) (node (lf 7315234859) (lf 120960977617098) (lf 3506547) (lf 7315234859))) (node (node (lf 110512261243017) (lf 16980091053) (lf 909391) (lf 110512261243017)) (node (lf 954862087250813074) (lf 7315529805) (lf 1007707) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 14295916693) (lf 3277113) (lf 8117414157133615939724)) (node (lf 1450033) (lf 139103053766869) (lf 3441023) (lf 1450033))) (node (node (lf 112710479093899) (lf 56630687948871) (lf 134706483716307) (lf 112710479093899)) (node (lf 117657878806662) (lf 114363102478534) (lf 1007735) (lf 117657878806662)) (node (lf 10805813393) (lf 118761685926038) (lf 3440975) (lf 10805813393)) (node (lf 12081062034) (lf 1859683) (lf 113260167282716) (lf 12081062034))) (node (node (lf 113259362508934) (lf 1646665) (lf 139104664576181) (lf 113259362508934)) (node (lf 7969822190145161576596) (lf 114912858316945) (lf 3326211) (lf 7969822190145161576596)) (node (lf 7046766601) (lf 119311441764505) (lf 3408225) (lf 7046766601)) (node (lf 1396180759429398566) (lf 127008761233574) (lf 1884262) (lf 1396180759429398566)))) (node (node (node (lf 11208302727) (lf 1414197357230571546) (lf 68726792233005) (lf 11208302727)) (node (lf 14161191059) (lf 50033081294923) (lf 136905641238745) (lf 14161191059)) (node (lf 51131384569877) (lf 133605361344659) (lf 3195173) (lf 51131384569877)) (node (lf 15906250925) (lf 120410617757850) (lf 3424633) (lf 15906250925))) (node (node (lf 1812062219) (lf 1548473) (lf 111225898279995991999184976) (lf 1812062219)) (node (lf 1677910023) (lf 15906480331) (lf 68727329235005) (lf 1677910023)) (node (lf 157232310468622) (lf 14832803989) (lf 3350935) (lf 157232310468622)) (node (lf 11879686289) (lf 139103053766813) (lf 83572547584016) (lf 11879686289))) (node (node (lf 1171471) (lf 118211393167559) (lf 133605831098546) (lf 1171471)) (node (lf 84122774184073) (lf 113813011087502) (lf 8658067577) (lf 84122774184073)) (node (lf 1482921) (lf 5973401685) (lf 3277139) (lf 1482921)) (node (lf 4094107701) (lf 1982691) (lf 119860592590926) (lf 4094107701))) (node (node (lf 114910844559501) (lf 5973352521) (lf 1117027414004367540) (lf 114910844559501)) (node (lf 1946378259) (lf 132505178579089) (lf 3514795) (lf 1946378259)) (node (lf 15637749927) (lf 136903762026649) (lf 3539297) (lf 15637749927)) (node (lf 1515577) (lf 136905372803303) (lf 1966192) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1836216842f0bc1 0xb6a307c28f04a5 0x17e2308c2df050e 0x6c2309c4350862) (w 0x16cc288461580c6 0x181c1b885d48a23 0x18662d0859e8c2f 0x94a30dc28f070d)) (q (w 0x16842bc461d86f6 0x126c1ea859f8b3e 0xfec24284968c3f 0x188e28885748c43) (w 0x16c426e46258282 0x16cc2ba46278a06 0x18ae2d985b08c53 0x18be26e862d8aea))) (q (q (w 0x16cc29c463187aa 0x18ae315859c8a73 0xb72319c17f082d 0xaec30746358046) (w 0x94a31cc2dd0c6f 0x94a17dc2f705f6 0x140428d463b854a 0x151c2cd85868c7b)) (q (w 0x1372210c24b0842 0x14042de45878b76 0x145a28dc51b09ba 0xd6231fc5250b1e) (w 0x43c09f4641819e 0x124c24485ec8c87 0x18e631c82de8bdb 0x17ee24484910bf5)))) (q (q (q (w 0x1916143828f06b1 0x191e0a480c10281 0x4da324c1e303ad 0xdf4254464b8472) (w 0x193e237845c8c9b 0x13ce27985490495 0x128a2a4c20902c5 0x83c07d46518816)) (q (w 0x140e28185a88ca7 0x156232ac57d0af5 0x8cc0b145598afa 0x13ee27d852e8caf) (w 0x15aa297c62307a5 0x16b429d456b8b66 0xb5a32cc5130a77 0x16dc26e465b84d2))) (q (q (w 0x152610785488b6f 0xd5230ec3770c39 0x13f4292465d8636 0x46400481168cbf) (w 0x4662d9852a822f 0x14c2295c1cd043d 0x14640fd866189fe 0x158e2d085628cc7)) (q (w 0x199e1a486658a2a 0x16742b0c5b30ac1 0x19ae27d85148cd3 0x35a336c4890bcd) (w 0x163c2dc466f8142 0x14960d984dd0a4a 0x94a294c5010a51 0x15842ba458f8776))))) (q (q (q (q (w 0x19c62d685aa8b73 0x129a28cc4ff0a31 0x169c28f467386fa 0xf4a28fc15b0a6a) (w 0x130a27fc4ff0af6 0x150c1254535895a 0x10c421a83fc8ceb 0x56c27c85228cef)) (q (w 0x148e23784a689f3 0x116a28fc51f040d 0x16cc2aa467988de 0x16b42b645558aea) (w 0x19ee23784a28b67 0x7b419f812d0171 0x19f625b85f083db 0xe5a2abc5a10aad))) (q (q (w 0xfec1f4467f8552 0x1a061de813287d3 0x18fe0d9863f0281 0xc5e1bb831706ad) (w 0x1a0e0bc817f0899 0x16ea342c42d0bfd 0x146c0a045bb8afa 0x13a427386068d0f)) (q (w 0xa3c14a844c8d13 0x13f627e858c8d17 0x85a2c6c4310bfd 0x10aa10bc15d02c2) (w 0x1a3622684490586 0x164a347c5ad0a59 0x167424e45038a06 0x1a462d284ea8b27)))) (q (q (q (w 0x1a4e0ad80030a3a 0x165234ac3710935 0x13ac00145958b5a 0xa1c13a44eb89da) (w 0x1a5e01582dc89db 0xb6a34cc46308a5 0x94a276c2df09da 0x140429e469b85f2)) (q (w 0x14f6102849a8a03 0x134234ac2050d29 0x163a34ec461044a 0x1a7e1cb858f876e) (w 0x1332350c1e709a1 0x87a351c4d303de 0xcd419146a583aa 0x1aa617c82dc8d4f))) (q (q (w 0x1572222c4450851 0x1aae2a1855d8b4a 0x160a356c31b073d 0x9a416f46af8b42) (w 0x1ace19c82528d63 0x105235ac25f05ad 0x1ade223844b0306 0x15b235cc33b04a5)) (q (w 0x1a442a1468f8d1e 0x1a4a2a1c24b0006 0x12020e7c1cf03a6 0x7be26481d383de) (w 0x1a4602a82350261 0xf2a138c28904e1 0xf521e4c3c904a2 0x15f42c843cb85e6)))))) (q (q (q (q (q (w 0x1aee18d83568b23 0x1162320c61d0c81 0xd941e846bd867a 0x61425346bf89aa) (w 0xa241ab41858946 0x19941a346c186b6 0x1b1626b86c3827a 0x4f4363c62307a1)) (q (w 0xe7c15e839a8d93 0x1a5624486948d97 0x144a366c0c30279 0x18ac24d46cf8b5a) (w 0x18bc1e8462b89ba 0x1b462d985b48c5f 0x7541c5868f03f1 0xfd2347c4b7061a))) (q (q (w 0x1332369c291050e 0x13c15646d58342 0x502156c39b072e 0x10aa36bc1f90cd6) (w 0x71422446d9858a 0x84146803a8db7 0x1b761ff844c8043 0x1b7e1a485b907a9)) (q (w 0x15b2370c10f0279 0x67c36c456d8d9e 0xf52367c44d088e 0x40c09e46238c46) (w 0x22400d803a8dc7 0x9a41ad401b811a 0x13c02582da8077 0x15ee2c8857a8dcb)))) (q (q (q (w 0x7e22c8c6610ac9 0x188c09e46618cd6 0x32c333813c8dcf 0x13742dd85648ccf) (w 0x16d426e45bb8692 0x1bae1d3862e8dd3 0x13742d585ad0b69 0x153412545ab8982)) (q (w 0x16b601780f28a9b 0xf3a2dac4af0dd5 0x15922d8c5b10c52 0x32c2dd45658afa) (w 0x1bae28085bc8c53 0x14ca376c4dd0446 0x7e42de85338a82 0xac1ab46ef89ba))) (q (q (w 0x9c16b46f186aa 0x14cc0fe46f385b6 0x1bc413983548deb 0x1bde065813c84e7) (w 0x11b42a585730b31 0x158c1a346f98496 0x151c12546fb8af2 0xfbc31983f68a8f)) (q (w 0x1bf61ff84a28c67 0x9b41fb802505b9 0x1bfe23784cc84db 0x92a380c10f0719) (w 0x12bc26e454b8a96 0x6660cc84208e07 0x92a210c5b109b9 0x1aae18885b18d56))))) (q (q (q (q (w 0x13722b7c57d0add 0x32c0fc46eb8dd6 0xd0e05a83428e0b 0x160a375c6eb043d) (w 0x18b41e945578aae 0xe2a2c1c3a70e06 0xd52316c4dd0da2 0x19409f46d184d2)) (q (w 0x7be19e81ee80cb 0xc5a310c4e50c41 0x139c34a4317819a 0xf2e27483ca8d2b) (w 0x1a3a314c4930c51 0x13d4001468f8916 0x13de27b800289eb 0xa277c4ef0005))) (q (q (w 0x14740ad400389e2 0x56e290815a89e3 0x1372125c5450495 0x168428544dd8b7a) (w 0x14362be850c8a17 0x1602287c5410a1d 0x16942a7451d8b4a 0x13be2d384ee8a43)) (q (w 0x151a125c5a70495 0x162400145418b36 0x13d62b984f48007 0x13da2a2c5730a95) (w 0xb0c22244f78a7e 0x14fe27185b4888b 0x11322a3c4e30b05 0x10ac0cf815d082a)))) (q (q (q (w 0x153e162844a8a97 0x15ce24d8669068d 0x1af22bec4230d6d 0xcd422f45818666) (w 0x134157458388b6 0x11340cf842a8b13 0x684214442b888e 0x11c437e459b89a2)) (q (w 0x16962d986e88b43 0x11722d3c1c102c5 0x16f60e685b58612 0x146a35ec3ff0d9d) (w 0x30e06186cd0d8a 0x1b362c385190279 0x58a2b9c0c50ae5 0x1c0e10586cf8422))) (q (q (w 0xd1a383c33509a1 0x940054709818a 0x15ce10285728e17 0x58a386c0a10015) (w 0x166c266470f8462 0x1c4618483568b37 0x972389c02706b5 0x16c4187425d8aa2)) (q (w 0x10bc1738420861f 0x16c60ba83fc8843 0x1c561e083c304a5 0xd0e23a83150685) (w 0xd641aa80a50649 0x99420083ee8e2f 0x112c14884488e33 0x1c760e4844c8e37))))))) (q (q (q (q (q (q (w 0x125c24e81e108d9 0x125c2d8849a8e3f 0x1c86052800a8b63 0xed2391c1c302c5) (w 0x6621dac5410ae2 0xfec21f84410572 0xae612a83588333 0x2a2a0c26506a9)) (q (w 0x1bec1e845718046 0x1c96297813c8df7 0x10fa393c0cd0015 0x99438b441b8836) (w 0x2ec3884729849e 0x3ec04d80b88e57 0xee4129409b81f2 0x13fc2c343b9877a))) (q (q (w 0xfbc016816c877b 0xcc431b402d87e2 0xde41ba825289ff 0xe041bf82528e5b) (w 0xce4160860e86ff 0x1cbe0f481628c1f 0xe6a398c2130951 0x13dc2a947338222)) (q (w 0x1cd623d81628aa7 0x11740f180a703ad 0xafc1cb41e3894a 0xeec37f4737858a) (w 0x1cee05d835a8e73 0x1cf618d87370e59 0x1ce239fc2c104a5 0xa8239cc72d0e7a)))) (q (q (q (w 0x16404142a18aa6 0x94c21186fe8aa7 0x9ac31a83588e7b 0xcd619a82528c6b) (w 0x1c223a0c47904a5 0x118c29a470986ca 0x167e2cf83d08a6b 0x195a3a1c24b0aa1)) (q (w 0x93c1e34745846e 0x114622881f88e8f 0x1aca3a4c0cb0281 0x29c1cd474b857a) (w 0x1d3e15f84468e9b 0x1ad234dc2f50d35 0x7140b146b585f2 0x196c2c482dc8ea3))) (q (q (w 0x9441c1458984d2 0x32c3704753849a 0x152e15f854a8eab 0x10aa0f2c1e503ad) (w 0x152c35b474f8e9e 0x1d5e2a285988a97 0xc92399c31f0e65 0x29436847598662)) (q (w 0x18ca3adc26906b2 0x165a319c3ef052a 0x85425445978aca 0x15ec220475d880e) (w 0x1d7e13182dc8af7 0x133a3b0c30d068d 0x127c1298745058a 0x127e19c8295081a))))) (q (q (q (q (w 0x134c26884230e81 0x1d06205840d0e8a 0x13423b1c0c10dad 0x7043a8476588ee) (w 0x1d9e28082208ea3 0x111e12982c5088d 0x12a23b4c4250e05 0x127c3a0476b8422)) (q (w 0x1d060cf84ce893f 0x1c823b6c1070715 0x42c27b47218052 0x12dc380476f8212) (w 0xcec19884588e03 0xf7c0f1839a8ee3 0xe5a0f1c3ff07de 0x1c7a3b9c39d0152))) (q (q (w 0x8d4387471f8eae 0x4dc04e81388eaf 0x61c14c801a8eeb 0x122c3b0401b811a) (w 0x1dde13082528ec3 0x1c6135807105b9 0xe62135c58f0735 0xb5c16f860f0096)) (q (w 0x1c841ac43998552 0x28c005477986aa 0xe74199873e8ef7 0x79c0eb473f873e) (w 0xd623bec45f08b2 0x117a27fc2dd09fe 0x79c22f477f8636 0x1a4a0f3c31b08b2)))) (q (q (q (w 0x75c22f4195832a 0x5b20f3c31b03ce 0x5fe1f783f702fe 0xfda1f7c29507e9) (w 0xa1c39f469384d2 0x94a3c0c2df05b6 0x9a40bf478384ca 0x133c16283c68f0b)) (q (w 0x754229478789a2 0x9663a182588f13 0x7da3c5c59508a5 0x13fc01d478d83aa) (w 0xfd227fc2690d62 0xa2c1ac478f84d2 0x82c0b14791852a 0xae61ae82b88f27))) (q (q (w 0x1e56012802707ed 0x1aa23cbc3330645 0x1c1c135426384c6 0xfba1dbc24f076e) (w 0xa2413a426184c2 0x1b403185c284eb 0x1aa6036868687df 0x1c1e0658493068d)) (q (w 0xf423ccc05b0119 0x32c36b479b8766 0x167e2cf849a8daf 0x17923cec3330641) (w 0x133a3cfc2e905e6 0xb1421447a188de 0x16d23d1c4d1099e 0x121431345b588c2)))))) (q (q (q (q (q (w 0xb042c783c68f4b 0xc123d3c33d0e2a 0xf4a181c303049a 0xd407a430585ce) (w 0x91a3d5c1590f53 0x134a3d6c17b02f2 0x11223d3c4cf0f4e 0xfb41aa47af87fe)) (q (w 0x1ece02781148f63 0x94a3b6c4b70ed9 0xd9c2b943018602 0x105e14884168ae7) (w 0x1ed62f583650ba5 0x16723dbc40d0d19 0x1e96310842d0f4a 0x3ea391c1bf0e45))) (q (q (w 0xb0c35c47b98166 0xa3c30787a709a2 0xdfc10687b88d73 0x11160cf8444841b) (w 0xd0a29ac4df0a69 0x124c384434386ee 0xc1627483048e13 0x1eda2b9c4930ae5)) (q (w 0x13943d247b782ba 0x108627484208f4b 0x1da0ccc42d0331 0x35203ac075000a) (w 0xd0a03bc0d3000e 0x13940cc40d38782 0x13c1ca82ae81ab 0x160c240845a8333)))) (q (q (q (w 0xe5601187128687 0x160e00280070229 0x180a389c3a10735 0x1bc23ddc5f707f6) (w 0x12c00547bd8636 0xd6c14486b28f7f 0x165c22947c186ae 0x1c4e18487128b2f)) (q (w 0x14d2310c6690c41 0x16d426145038a06 0x15bc2d485b58716 0x19a625785870c4e) (w 0x7e23e1c2110949 0x1f0c3c947c583aa 0x1b542684793894a 0x1f0e0b585e08dab))) (q (q (w 0x1f1e25284c70891 0x1ae625486b90899 0x112a3e4c1c5081a 0x11e412984230f4e) (w 0x108c24f84a68847 0x1292211c6b90816 0x17da221c4cf0886 0x40c2ec4479886a)) (q (w 0x1ae609f8643093f 0xb2221c4430845 0x1cd4221402d87fe 0x108e21181c10f92) (w 0x11bc25244438e8a 0x71420687c68e6b 0x127a211c4230886 0x1da42114443821e))))) (q (q (q (q (w 0x1c0e3818422893f 0x108c26784a10891 0x127c38182370382 0x53c0a685be8847) (w 0x11c02e414f8bb6 0x18c202ec139026a 0xbf4226449f89ce 0x1b2c3e0839a8943)) (q (w 0xa5432e47038636 0xa3c32e428b8516 0x1b43124769850e 0x1040ca47c7860a) (w 0x2a0cac1b3035e 0x101c3b541af819e 0x1f2619d847c8ed7 0x4d4098805b0789))) (q (q (w 0x1e2618687888f97 0x1f360d9816b0bed 0x15e23e7c4370bc5 0x18c09f47d18a16) (w 0x15123eac10f0fa7 0xbac20d47d78756 0xebc1d5854c8837 0x1f5e1d787d68fb3)) (q (w 0x1f6e101820109f1 0x1f7603782a905b5 0x13723efc10b09d5 0x16cc2da47678ece) (w 0x1f5c0ad45b58ce2 0x1f8606484ea8faf 0x138c08783a70e49 0x1f8e1d4876c8e4b)))) (q (q (q (w 0x1a923f2c16503ed 0x11bc26846a5896a 0x1fa60e484a08fcf 0x7de101816703ed) (w 0x50a3efc1090fbd 0x31c3f041f583ea 0x5a40b381ce8fc3 0xf3a0c7c18d031e)) (q (w 0x14741ec47eb86da 0x11d426843d989e2 0xfce1ef83f28fdb 0x12c41d3810f0b69) (w 0x1fbe258810f0a56 0x92e125856906e5 0x133a180c2ff0601 0x1e9a0f4c1eb03d2))) (q (q (w 0x190a0f5c44b0e36 0x39c042437380da 0xe9c36387d4899f 0x12bc2f8456989c6) (w 0x182c1d385f48d8f 0x114e18684528e37 0x12823d3c43504b5 0x12bc2da44a18806)) (q (w 0x32c33086f6895f 0x19862b087068b6b 0x1722354c4370d51 0xa6401c479f8f3e) (w 0x1b1e36386048533 0x178621b84350bc1 0xe12082c1050d91 0x129c2528339052a)))))))) (q (q (q (q (q (q (q (w 0x1fc603681408d93 0x14923f9c4b30c01 0x1496248843502d6 0x1792082c3a90209) (w 0x2e23fac4370862 0xc1204ec09d0682 0x1b321a0c2e70af6 0x114a2bdc10f096e)) (q (w 0x1baa229c4db09b2 0xffc25447f7839a 0x16cc159838c8ff3 0xace1d286e9077a) (w 0x4da3f9c7f30be1 0x8ec09a47fb80b2 0x71c250423b8166 0x12340ea86ea838f))) (q (q (w 0x1bae17287ea8943 0x17a624984910bd1 0x112622481a10d19 0x1fae30283a70be1) (w 0x1802252c4730949 0x139c30147fd896a 0x17fc21186028fff 0x139c27188018c0a)) (q (w 0x1f542e4480389d2 0x1b40a386b88fab 0x17d2402c5df0bb2 0x52c2e448078912) (w 0x51c0a585c09013 0x58411987a28b83 0x200627388009017 0x20362ff81bd0b91)))) (q (q (q (w 0x170a407c4890c15 0x1282408c5e5037a 0x51c37144a1896a 0x1f563ea85f09027) (w 0x17fa40ac1470bb5 0x52c2e6481789d2 0x15a60a585688b9b 0x173a40cc14b0e49)) (q (w 0x179a2e7c149028e 0xc4240dc5d106e2 0x96c1a440018002 0x185a40ec4db086a) (w 0xf441e9881b05ce 0x52c0a485be8c2f 0x177c03385c48b7f 0x19c0de81b280cf))) (q (q (w 0x19e3fa85f30b8a 0x177240dc2e70bfd 0x91a0a6c5d5029a 0x96a40fc157037e) (w 0x1b5432b47438e86 0xe1232bc46f0fce 0x1cd429187710822 0x1dc6196871e870b)) (q (w 0x18c2410c4b10c09 0xaf4028482385ce 0x209e3ab8246904b 0x172240fc235103d) (w 0xafc225482980c6 0xbf40e485890cb6 0x20b616083c49057 0x4f4031810f0b89))))) (q (q (q (q (w 0x9a41ac482f8282 0x164e31385929063 0x177a3a0c7410f45 0xfec2c94833896e) (w 0x20de1348638906b 0x4d2350c2330d41 0x100c346483982ae 0x1dc2346c15d038a)) (q (w 0x1e942ce82eb05de 0x1214313849f0c5e 0xd4413842eb87f6 0x55441342718056) (w 0x1b8c37085d885df 0xb8416e879e87f7 0x66615e8198893f 0x1e3204ec1f10139))) (q (q (w 0x12343e241f1891a 0x106e270841a8ee3 0x1baa0fbc48903ed 0x124c38246eb89ce) (w 0x12ce25987888e0b 0x187a1a0c42f0681 0x10dc40e461f89ce 0x12ce24984b28f13)) (q (w 0xd0236bc4930dad 0x124c2da434189d2 0x199e24986668b6b 0x4123c6c4790f99) (w 0x138c3f74105828e 0x17e421985e48f8b 0x10b441a45e58c1a 0xf9c00c82588c1b)))) (q (q (q (w 0x87c2de876c8033 0xe5a12cc5390ad6 0x40c10f43e78636 0x15041294539845e) (w 0x15ae1ae87108a83 0x21a2dec4b70bdd 0x1bea093c08b024e 0xe7c1ce83090742)) (q (w 0x2c40a980f28df7 0x1f3618a845c8e23 0xe6a3f7c1530261 0x12dc2f9481d877e) (w 0x20d601a8084904f 0x15bc317856b0715 0x15ae36680bb0b0e 0x94417a857d04a5))) (q (q (w 0x20ee34d82d68afb 0x20f6027804b09d9 0x20fe05380a908bd 0x1f323eec2fd0fb9) (w 0x13416e47cd88ea 0x210e15383969083 0x211615486e50739 0xab23adc75b0015)) (q (w 0xc5436848439086 0x1a0c00f816c908f 0x7e20083f50536 0x100632d82bd0b11) (w 0x19722c4c02507e9 0x5e43db46838f06 0x5e601683ff07e2 0x2da1f8c2af05bd)))))) (q (q (q (q (q (w 0xaf4155409f813e 0x9c0118358816f 0x137c2708606804f 0xe2e087838a8557) (w 0x180a26fc6e10ada 0x1fdc33444e18912 0x14ec29584ae8c0f 0x93c1e244af8a26)) (q (w 0x11cc37e452b849a 0xba429780648cd3 0x190c166870080cb 0x1ba42a3863d0b66) (w 0xb042a7452f89ba 0x1af42d0882c8a9f 0x179c244856a8f6f 0x15ae1d086c7021e))) (q (q (w 0xe842b584e10a5d 0x192422e452f8d8e 0x91c1e28317067a 0x17242e981c90a9e) (w 0x16cc112838b0612 0x1b1c1d086e90c0e 0x52c270856b821e 0x14be29781450292)) (q (w 0x1942a781c90b91 0x19608783a10bc6 0x15ac0e484910b8d 0xf742c083c50a9e) (w 0x1940a58149028a 0x1edc1ee8581078a 0x153a032c4e30a5e 0x1942f8456b8392)))) (q (q (q (w 0x50a032c6050f9e 0xc3c04985e780da 0x1c041c58369053e 0x180c21086eb021e) (w 0x16cc32a85e30bfe 0x137437485870c7a 0xaac363844f068a 0x1941d084e10fea)) (q (w 0xc740eb429f8be2 0x17440a486168557 0x181e24885f68ba3 0x190a30bc0a30c91) (w 0x55c1f7810f095e 0x14ec3e244af828a 0x16fc1b985130dd7 0xb04163801a86e7))) (q (q (w 0xccc3d885808037 0x90c1b9801b078a 0x6e25384a30426 0x43c03681f5043d) (w 0x16a431e85010c4e 0x6c23084c30b5e 0x178c1e484af0fea 0x1c9200dc3a10d8e)) (q (w 0xd5c05d85e31036 0x144c2d9838b0612 0x5140ab83ef0c86 0x524060872482af) (w 0x178c2ff85d305ce 0x1f1a0fac4a70426 0xd02163c1490182 0xfe40db85c90296))))) (q (q (q (q (w 0x84c3988247103e 0x17fc0b182c70ba6 0x55c0fa84730bc6 0x1b1c1d0801b044a) (w 0xa7c03283c90ed6 0x116c10582aa8037 0x1ba20abc4a708b2 0x17941c585b30c0e)) (q (w 0x6c29582730612 0x138c03286c70742 0x14ba00dc6050be2 0x10842ff406589c6) (w 0xd742f1806509c2 0x1961d086c70036 0x52c2e281c90895 0x201c210862f0be6))) (q (q (w 0x1b1c1d080650bbe 0xf1416282c106ba 0x1f3c00d84e30672 0x16fc303862e80cb) (w 0xb041d086bd0ad6 0xb1c2e941f58f9e 0xe842f181f50bfe 0xce41e2835d0d8e)) (q (w 0x6c032837d09c6 0x10840a485d48037 0x12442f740658c5e 0x6e00d860483eb) (w 0x1ba42d9876d0bb5 0x7e132801e853f 0x189a133c2670c81 0x175a155c67d09c2)))) (q (q (q (w 0x1c521a0c5df0fc6 0x28c22f401f803e 0xe2a1b9c3570efa 0xf741b943c58cfa) (w 0xf1418483c98a82 0x1fd433e86e90b66 0x6c1e183c109c2 0x24c371445b8742)) (q (w 0x1ae2187c5d7061e 0x9fc193830f059a 0xe341e983d10566 0x16cc28c8655078a) (w 0x43c33e86e90b0e 0xc3e331813c859b 0xe2a1c6c24d0e8d 0x12dc26f44af896e))) (q (q (w 0x2014273851a89bf 0xb32295c5f5100e 0x1f3c295844f09c2 0x8cc12342cd8cfa) (w 0x1f3418b864903ae 0x173c0e4854f078e 0x200416681450b82 0x10e425c83a1068a)) (q (w 0x3340eb43178036 0x194a1e3c35708ba 0x2e43c387450066 0x173c1e3831d0666) (w 0xd1416681450b82 0xc5c40586890742 0x15041ee40b98036 0xb36127824d08b2))))))) (q (q (q (q (q (q (w 0x3440b681550f59 0x7c32286d30052 0x17c200fc23907ba 0x19f42c3856f078a) (w 0x7c38c85fb078b 0x12e41d084391002 0xb3418e83090f9e 0x7e05c801b0e2a)) (q (w 0x7c05c868908b5 0x1d442a7401f8be2 0x7c23b847504a6 0xd0205cc38d0036) (w 0x176a166c66d0b4a 0x13842c385191026 0x19f41ab80bb0d12 0x138414f43418f9e))) (q (q (w 0x51c182429f8d12 0x15d414f85d90be6 0xd0418482cd0556 0x1f3c33e83a10d12) (w 0x1ffc1e240b98172 0xa7e3e787190bf6 0xe2c2d984e10dd1 0x115c14f85f10d12)) (q (w 0x19f41d083c90612 0x1c541e184750f9e 0x7e00f801b0172 0x2e60eb86490f71) (w 0xfb4129833306a9 0x1e841ee82c5080a 0x128c0c281570e8a 0x7e00d801f08de)))) (q (q (q (w 0x51c2eb84210bb9 0x13843fa84b70c5e 0xd741d083170d12 0x1c742df4157803e) (w 0xd741d084e10c5e 0xa5430d87cf096e 0x12e44008339070e 0x187400d8439003e)) (q (w 0x7c0ab801b0786 0x195403285d0853f 0x1fd425b84e10b0e 0xf0c30e829f0d12) (w 0x7c1ae83a102ae 0x962032c5f10036 0x19f42ba85db020e 0xf3c173814c820f))) (q (q (w 0x41c40b85e307a2 0x5362038792820f 0xd741d08423020d 0xce43c3822506fa) (w 0x7c032801b08de 0x1cd420381f4820f 0x17cc0b184210422 0x177c211880b046e)) (q (w 0xd741d08787020e 0x194237801f0672 0x6c38a867d0036 0x6e00f806506f2) (w 0x182200fc16b0bf1 0x1cf2032c489091a 0xd2a083c46f0ca2 0x18c0a041578cca))))) (q (q (q (q (w 0xa7e151865a84b3 0x4ca155c0270eb5 0xdbc2a642cd80a6 0x102c19a431786d6) (w 0xb4a19ac4a9094e 0xe941e9434180da 0x1e4420942e385c6 0xdae081813e8697)) (q (w 0xdbe3f882e70c45 0xe1e19480970a85 0x23e197808f0a85 0x3ea197c55507a5) (w 0x2321c5c1330c1e 0x50a1c6c0f50c1e 0x3b404643c58a36 0xf1e02d80ed8266))) (q (q (w 0x18521e4c017070d 0xb62205c431037a 0x40c2da44398332 0x15b41c7445b83aa) (w 0x156c31e813e871f 0x66c0cb82208947 0xc2407e86c2832f 0x66e15f8737073a)) (q (w 0x882251c4a305a1 0x141f842218cb2 0x12a61d083d287e3 0x1ba2295c3650df5) (w 0xe9c1e8452f8f16 0x48401180f48a83 0x3d6017808d0116 0x232090c4030899)))) (q (q (q (w 0x17aa17fc05b05fe 0x82c25245558926 0x12961bf85228417 0xb6c16e82a30eed) (w 0xb9c1ea455b85f6 0x58423d87a28ad7 0xe4c054832082c3 0xc7c385447b8666)) (q (w 0x15b639f839f0da6 0x1cc22e833d05f5 0x15b41c9800b014e 0x160a039c2d705be) (w 0x1cc01286d30772 0x9616b82df0ada 0x1ce29385190e91 0x16fa293c80d0365))) (q (q (w 0x149c039814501f2 0x16340b2816d02f6 0x35c17c82930da6 0x183c356873f0bd6) (w 0x14004806f0096 0xb7c02f82d7004a 0xc9c0218542804b 0xacc3b687010126)) (q (w 0x146409f80130ade 0x9fc08186cd0b0e 0x1532021c3bd0c5e 0x16ea039c35f06c2) (w 0x208a049c43304ae 0xbc433a417b885e 0xa243a5425785da 0xe6a159c2db05ba)))))) (q (q (q (q (q (w 0x17ca176c3970f66 0x132c36c42f1821e 0x1bd426e42f98342 0x12340ea86ec885f) (w 0x150e32c85388867 0x15b61a485910ee1 0x1ea22c0c0c10af5 0x102414d458382a6)) (q (w 0x3dc14b86b28813 0x18c31f429781e6 0x16960ac808c8b23 0x16ce06581570e91) (w 0xd1a2cbc597068d 0x16dc2b1862f0e26 0x146e28d86428b77 0xd942e2c0c50691))) (q (q (w 0x1756002883c8ba3 0x175e16f82bb05b9 0xf422a1c5430dc5 0xc6422e45d986c6) (w 0x156c2e445f388ea 0x17c031806d0bc6 0xf42304c3dd0cfa 0x1a2c08346158742)) (q (w 0xb0c222842904a6 0x11bc37f85f30daa 0x41e33e88210ffa 0x19f441085f30ff9) (w 0x166c18088088c37 0x19822cdc2c31042 0x126c156859d0612 0x91c2e481ff05f6)))) (q (q (q (w 0x166c23084c70296 0x94c3b485eb06c6 0x135c26a82c3088a 0x180c33e81450ffa) (w 0x83c04d44459042 0x1d1411c85d30137 0x166e41081450292 0x15cc17d83090559)) (q (w 0x19f426a85d3029e 0x5143a282390136 0x94c149828f1042 0x1ff412987690bd6) (w 0x118426986a30cfa 0x1d1204dc821099a 0x174c410859b0066 0x202430184d50ae6))) (q (q (w 0xe5c2f583830612 0x26c12682bb07ce 0x1a8c26984cd08c2 0x19f441087fd088a) (w 0xefc083861b0c06 0x19f441081470bb6 0x70c10782468137 0x16940758138820f)) (q (w 0x58c0df81a3103e 0x134c2688477020e 0x20841df87fd0472 0x51c2ed81450cfa) (w 0x5242e9414f9012 0x26e04d814f0527 0x41a0a7c46f08b1 0x12c429c410782b2))))) (q (q (q (q (w 0x1116271879a8707 0x15021a0c4370681 0x124c2e8445989c6 0x14e6274856a899b) (w 0x1a621f4c42d07d1 0x19fc421442d8906 0xab633f82ac8a83 0x16ca133c24d04cd)) (q (w 0x12c42a1456b8926 0x150e242860c8963 0x15b22b9c4e70b3d 0x54c07a456d8916) (w 0x24e247809281eb 0xf1a1b7c4e906dd 0xb140cd43c782a6 0xb1624283e88337))) (q (q (w 0x150a1f4c4ad0859 0x13a40bd442d89ca 0xff41b7825a82f7 0xc4404c81fd07c6) (w 0x19d42c2855f0a42 0xec4194854509e6 0x14f204cc27b07a2 0x134213dc4d709aa)) (q (w 0x5321f1c4d50c2a 0x11bc32b83dd0daa 0x53641087fd0cf2 0x133413e80910d55) (w 0x158406e80db03f2 0x168c2ce850f0a66 0x15cc24d82b50652 0x117410284610c3e)))) (q (q (q (w 0x113c26b84d50c06 0x19f41c4809b0ffa 0x2461848365018a 0x129213ec3090c9e) (w 0x1ff4109814d0776 0x1c1a1fec67d1042 0xf542ba856104fa 0x26c3fe84d506ca)) (q (w 0x182422f427d9042 0xc2422e84750ffa 0x18f42b087490e0e 0xd8c1ea857f0aea) (w 0x9f42e983fd0c06 0x26c3fe84d505c2 0x14cc382427d9042 0x1c1c06185670436))) (q (q (w 0x135c26c84d50122 0x1bea048c4950136 0x117426883930722 0x26c3fe84d709aa) (w 0x127a061c3631042 0x10940d182550112 0x15843a4834900be 0x168c2ce84d30c7a)) (q (w 0x187c2b9849b0742 0x174c2a480c308c2 0x135c26a83630122 0x32c33e88210136) (w 0x90c11f81ff04fa 0xe4c1c8852a8437 0x53411fc45d0ba6 0x86c301846f0426))))))))) (q (q (q (q (q (q (q (q (w 0x19f43fe84d709aa 0x86e04d88210196 0x11bc0a683fd0d91 0x176a1c8c8210ffa) (w 0x15d41f182390206 0xc2438386c50ac2 0xd8c3fe80cb08ba 0x208410d83910c06)) (q (w 0x2a1c9c3450136 0x9b618f845704da 0x284129803701e5 0xe5c176809d0546) (w 0x18842fb409d8736 0x274184826d0e0e 0x17fc1b785e3108a 0x132426382410896))) (q (q (w 0x19f43fe87450472 0x276065836308c2 0x17fc03186250795 0x41c0e2826d8b92) (w 0x6fc0e0826c8797 0x27412383cb02c6 0x32c1b187fd08ee 0x2461028090813b)) (q (w 0xd8c1c9809d0ba6 0x17cc10d83910c06 0x26c3fe867d04fa 0x15ca04ec3451042) (w 0x1184061421b86c6 0x26c26b86030436 0x7fc33e83a10196 0x8fa061c09d048a)))) (q (q (q (w 0x1354061846f0426 0x32c04d87fd09ae 0x1b8a061c8210cfa 0xd8c1e8857f0c7a) (w 0x176c06183910c06 0x26c26a83a1077e 0x32c33e83451042 0x1bdc07e839a8187)) (q (w 0x404c421b8cfa 0x95c2ae849b02ea 0xd241e883d5075a 0x158c2ba84970e0e) (w 0x1454288861909f6 0x5542e485db0436 0x113c26b84d502b2 0x32c33e83890ffa))) (q (q (w 0xd8c048400186c6 0x246061814d0c06 0x1841d684eb04ad 0x15d43a483d107aa) (w 0x3fc2b385610c7a 0x135436283470202 0x2030c0cb09ae 0x184184845d08c2)) (q (w 0x5640aa85c90bb6 0x1ff41b180910ba6 0x534301809d0136 0xa9c38640018186) (w 0x994341826b0d3e 0x1ef432e835707ba 0x20843e6831b0efe 0x1863fe80010bd6))))) (q (q (q (q (w 0x17fa038c2fb00e1 0x90422685e30a72 0x1a7c26986370546 0x18741bd83bb0e6e) (w 0x9ec24b85d307f2 0x145428886190aea 0x135c26a8609027e 0x11843fe835d0636)) (q (w 0xc6c3bf806108ba 0x20843e6809b0cfa 0x2463fe80010bd6 0x208418d864f0c05) (w 0x2663fe80010bd6 0x1de2048c0910cfa 0x1e541348005106e 0xd5204ec7850d26))) (q (q (w 0x135c2b940c388ae 0xe841ae80990136 0x18404880fd0736 0x19f418d845d08c2) (w 0x26e3fe80010bd6 0x187404d82050ba5 0xc6c03080990d96 0x17ac04880fd0cfa)) (q (w 0x1d92000c7fd0002 0xf741c240618466 0x26630b845c8123 0x46c08b80470271) (w 0x1224102862a8137 0x40608785de81ff 0x151a08bc04b0235 0x5362ef85c30296)))) (q (q (q (w 0x10a0bac4910bf9 0x12dc28d40438752 0x8ce28c813e8437 0x120211fc3410bc5) (w 0x68437f42418676 0x33438841a18fce 0x26e04d8134848b 0x95e1ce8797073d)) (q (w 0x22404381530041 0xb4c2ab82c48043 0x9ae1bf8730810f 0x111a136c4231041) (w 0x19f213ec3390c1e 0x158438443418b1e 0x1f021c2c6bf0aea 0x185c1c285eb0636))) (q (q (w 0xd0412680010742 0x1ff433e85db028e 0x1cd414586c8870b 0x1f941fa428b88de) (w 0x19ec2bf82890a66 0xf742f584050d7e 0xe14184814f0f82 0x174c14581ff0c2e)) (q (w 0xd0412683a109ae 0x176c0a38001039a 0x53a144c7fd0cfa 0x75c202831f07ba) (w 0x58414483810cf6 0xd04136867d0002 0xefc33e414f8ffa 0x7a4367414f829e)))))) (q (q (q (q (q (w 0x53e0a782370996 0x53c39a82950a45 0x53e41087fd0682 0xdfc15f877303ad) (w 0x1a840b181850dfe 0x53c33e81a10002 0x5863fe882108de 0x1ce439a84070121)) (q (w 0x43508163030a 0x11bc0a7867d0342 0x8440b087fd1042 0x68400086a102c6) (w 0x246410814f0ffa 0x53e04884b70be9 0x97c34d88410d69 0x616237818482c3))) (q (q (w 0x12ca090c1c50241 0x165429d86a50d3a 0xb74026875a83d3 0xf92108c6350cb6) (w 0x11441a340198032 0x1b72136c5610232 0x1cba144c7af0586 0x6163f38523030a)) (q (w 0x169a145c3c10fd9 0x138c2d542958d1a 0xc7e141808e8587 0x6121a0c31b0729) (w 0x61c14c41858342 0x118c0ea84528343 0xba40a886308533 0xe0603185ca82a3)))) (q (q (q (w 0x11721c2c0230d2d 0x169a0f7c1e503de 0x1cf41ff868d0416 0xffc1ba837904fa) (w 0xa1c061871886f3 0xa52061c42b04a6 0xa1e1ff867b0cd2 0x168437e867b0185)) (q (w 0x30e1ff82890e5a 0x18040618379050d 0x180c24985eb091a 0x175c12940c38912) (w 0xa26200801a850f 0xa2434d860f108d 0x26425342898036 0x30e06186068133))) (q (q (w 0xc54238809906ad 0xde606086e08133 0x1a4a143c269050d 0x3043f8439182ca) (w 0xe8c172854c8727 0xb8c18b862f0c62 0x3b218bc5870caa 0xcbc16840ed82a6)) (q (w 0xe7c1cd829d0742 0x15d42548396865f 0x4fc2518511053a 0xdaa197c32f01fa) (w 0x17121c1c3830cb2 0x43c0a1436786ce 0x1ff424184dc872b 0x93c0b043978c02))))) (q (q (q (q (w 0xeee134821082c3 0xf061d183a50ce9 0xf2e396809904a5 0x18021f1c3bf0c95) (w 0x1bac30043e58efe 0x100627383d487fb 0xf7a203c1190a11 0x82e1ff81790416)) (q (w 0x87a0e7c1cf0439 0xe520e8c22703a2 0x8cc2c3421d80da 0x87e401843700da) (w 0x10ba113c7bb0bfd 0x10cc24681d50352 0x1b42f141a99006 0xc6e18d86008467))) (q (q (w 0x18021cac4730c01 0x113c23e442b88ba 0x10de227847e885f 0x18021efc44f07bd) (w 0x113c192444788ae 0xf5640183d4864b 0x126a1e8c80307a1 0x200c24e444b9006)) (q (w 0x11464018498889b 0x180218ac3150c01 0x113c19143198632 0xc7618e86008647) (w 0x130221fc803087d 0x200c26244539006 0xf4e40183d288af 0x130a1e7c803079d)))) (q (q (q (w 0x113c0ec445d9006 0x117e238860083b3 0x1a1a220c8030881 0x1ab4300446f9006) (w 0x11ce22786a688e3 0x18ba23ac8030dbd 0x200c37744779006 0x11fe37f860088fb)) (q (w 0x18a2241c8030dcd 0x113c38b44859006 0x12462d08600891f 0x16c224bc8030c4d) (w 0x34c30044999006 0x126e40184dc81a7 0x1ba224ec8030b6d 0x200c2c3449f9006))) (q (q (w 0x129640186cc8947 0x1802254c44f0e51 0x1ccc30044ad8cba 0x79e0f386008967) (w 0x1c7a260c8030c61 0xd0c30044c39006 0xef640183bc8687 0x1802262c7030c01)) (q (w 0x148c30044c78fce 0x41640181048993 0x1aa2265c8030a49 0x200c3b344cd9006) (w 0x128640184a089ab 0x164a175c80305d5 0x200c2bd44d79006 0x137641f860089b3))))))) (q (q (q (q (q (q (w 0x1802032c44f00c9 0xdcc300401b8036 0xf9e1f3860086e7 0x18b2271c6830c01) (w 0x200c17144e59006 0xfce22783f285c7 0x1602219c8030865 0x200c04944e79006)) (q (w 0x9601286008127 0x1762021c8030085 0x200c2dd44e99006 0xf1640183c489d7) (w 0x1d62287c44f0f91 0x113c3f9451b889e 0x149622787fc8a47 0x95a295c8030a5d))) (q (q (w 0x1843004257889e 0x3fe40180fe80c3 0x180210dc8030435 0xa2c30042898512) (w 0x7be0f786008517 0x180218bc803062d 0x2643004185830a 0x14be35d86008133)) (q (w 0x18020a8c80302a1 0x200c19743418682 0x113c4018396865f 0xf2e1e58600872f) (w 0x1782227c3ef0a4d 0x36a29cc7f507fe 0x174c0fd8371080e 0x46c09b44078c06)))) (q (q (q (w 0x158c24e411b8eea 0xa5a29ec48b0ec2 0x126a2a1c251067e 0x19400d454d8c7a) (w 0xeec2f645578bda 0x12f41de455d8bf6 0x7040f544bb8976 0x8de11b81eb884a)) (q (w 0xf4a212c0630995 0x107c22b44bd8aea 0x152401780fa883f 0x15ee0c380fa8acf) (w 0x5fa2c0c3630859 0xf122c3c0050f06 0x166e21885938352 0x167e1e786550945))) (q (q (w 0x6ca2cdc48d0b35 0x1f8427881670376 0x13120b3c4310276 0x79c1f284dd0146) (w 0xa6628182988377 0x14f21f2c5b90801 0x6f421244dd8a46 0x58431d883a884b)) (q (w 0x1bc17d82d88a07 0x1b84087838e8a7b 0x1b4c18c8252871f 0xfdc1c285d707be) (w 0x13c09943f78046 0x54c16645a18092 0xdfc109833482a7 0xc8c127830700ee))))) (q (q (q (q (w 0xac01185d7070a 0x12aa166c0a501ae 0x56407d43078426 0xbf41838413042a) (w 0x11cc1278337059a 0xdfc1c2801d0646 0xac01185d700ee 0x1722166c0a501ae)) (q (w 0xa44135425984b2 0x1dc166831904a6 0x8c01583850bae 0xd1a135c0a501ae) (w 0xa46301836307ca 0xb842f583090176 0x17a405280d7070a 0x1dc2166c80904d6))) (q (q (w 0xa440a280fb03fe 0xc64292849b0a66 0xbec3098331066e 0x17a413582cd05fa) (w 0x1dc2f583090176 0x35c1c282e1003a 0xac01483f7014a 0x164200ec0a501ae)) (q (w 0x17242fb816b037a 0xac1f840778bfe 0xc8412880d70046 0x4ca00ec0a5003a) (w 0x2942b8402b82aa 0x33c2df8258837b 0x6f416c82fb0016 0x123430984a30a32)))) (q (q (q (w 0x29405d87210d26 0x20ec18d83df0a4a 0x9ae00e83530626 0x1494148c4250b91) (w 0xe040a58140859b 0x18c23743078b96 0xb34031c5c70296 0x128c28c814b860e)) (q (w 0x14f42c68785091a 0x2ec41d826b000a 0xf7c292831306a6 0x52a135c01d0636) (w 0x184c25185190176 0x1c843498525091a 0xc6c1ef826b0552 0xe14005414b803a))) (q (q (w 0xc4c052814b0d36 0x52e00e826b0552 0x52c17d81bd05b9 0x9ac154831306a6) (w 0x1b4c143414b803a 0xd3c10887210556 0x1e140b741bd86a6 0xa600e83df0052)) (q (w 0x54e417815307f5 0x4cc2d0804505bd 0x4ce0d48142808b 0x54c0a280450886) (w 0x11407e8132808b 0x34423c84a30a32 0x29433e80bb000a 0xd4c2478333066e)))))) (q (q (q (q (q (w 0x1a4c246814b069e 0xa61ef801d0052 0xabc005802305bd 0xd3c1a9848f04a2) (w 0x52c0528029003a 0x11626f81f48053 0xc241d084df0be1 0x15fc31e882e8267)) (q (w 0x84417082fb07a6 0x50e18a8309008a 0x11020a9c14b0be1 0xfe42ff84db101a) (w 0x17c29381650f1e 0x17ea0d4c4db0d62 0xe9c0d48175030a 0x145c14e84fd0cbe))) (q (q (w 0x14f20d4c6e1071e 0x54c1c781a9053a 0xc54281867d0612 0x52c01481330286) (w 0x2ec00e834f06a6 0x6141d3817482a7 0xb841dd855d03ea 0xa4099814302a6)) (q (w 0x741a783530296 0x17c16e41338176 0x2ec1dd861308de 0x153441741438cfa) (w 0x4cc0a182fb0b1a 0x52c33e834f0176 0xd4c01483150a06 0xbec4044133803a)))) (q (q (q (w 0x4cc00e8029062a 0x18c14883068287 0x54e30984a30a32 0xa94024883504a5) (w 0x54c0d4c06f0a7a 0xd3c05d81430776 0xc54281814b0cfa 0x34400e83530052)) (q (w 0x4cc0a280a5000a 0x54e17d81a88287 0x129c22387850c0d 0x50c24485cd0426) (w 0x344099814502a6 0xd4c1a780a5000a 0x4ce00e8029062a 0x50e00580cf0b7d))) (q (q (w 0xe9c1d0818502e9 0x128c2fd81f5008a 0x2ec23c882f0a32 0x52c1a783090cfa) (w 0x50c0148315037a 0x1c4052801d0266 0x2c00e8029062a 0xc8200ec133014a)) (q (w 0x75a014c2510546 0x11600088210d42 0x18e2038c2f3003d 0xe7a099c35106ee) (w 0xd520a1c2a90226 0x43c1e2414b803a 0x148c24684790be2 0xf741b9415380be))))) (q (q (q (q (w 0x1b440a1815302eb 0x171c40c85fc82a7 0x5ac1f541a98bde 0x6a421a849d0d5e) (w 0x34c1eb85fb0d8e 0x7f204cc3730132 0x18c069c16b03aa 0x148c246849d09f6)) (q (w 0xbf404c847900c7 0x54c16d82e10d36 0x26612a86d10286 0x17bc2fc810f0b35) (w 0x127427d80d30a46 0x184c05d848d0a46 0x35c00e81430da2 0x2e421540d3800a))) (q (q (w 0xcfc06f80b30902 0x5d205cc1370262 0x2ec04c80d381a6 0x3440a5801d0da2) (w 0x34a04cc00501ae 0x1406b801d0da2 0x58c2bd86da81a7 0x8c411a82f90a92)) (q (w 0x94c05a81310056 0xa9402480d302c2 0x3440aa8099009e 0x7ba04cc00501ae) (w 0xe2c32d861300c6 0x50c0aa81310056 0x4ca069c057054a 0x140c29e80d30096)))) (q (q (q (w 0x39c30e8377054a 0xd4407180e906fa 0x35c05d801d0132 0x10aa04cc00501a2) (w 0x26c11c81e503a6 0x1c3c04d40d38036 0x21404182c10386 0x44c0258057103e)) (q (w 0x8e411a84268287 0xf3a0a5c09b0596 0x128c32a814b0742 0x1e7c18185fb0bca) (w 0xf7c319414b8a46 0x5863fa84a082a7 0xd7406981530295 0x50c089804f00ae))) (q (q (w 0x18741bb837d02aa 0x1e7c3fa859e81a7 0xdf42ab83a106ba 0x1a0411c86c70056) (w 0x187402b81550262 0x50c0e185a48287 0xe2c118823502c6 0x187402b80d30262)) (q (w 0xd3c07180e901ce 0x3440aa80d704e2 0xb4a069c099000a 0x58425181010ab2) (w 0x95424687f507de 0xcc3cf80e386aa 0x15240b1832501f6 0x8e411a801b0d8e)))))))) (q (q (q (q (q (q (q (w 0x4c401582250462 0x55412880570d02 0xfcc2f280628057 0x38e07180bb06a6) (w 0x1564169814d0c09 0x1c92073c6c70946 0x122440788070b9a 0x1fd412a83ef01ce)) (q (w 0x94c071831506aa 0x26405d80d70056 0x1406880d30e62 0xee415640e38d8e) (w 0x8e43cf80e30626 0x6041298247044a 0xdc019818702fa 0x264069802b02aa))) (q (q (w 0x1406880e501ae 0xefc21781f28057 0x6a01bc4ad03b2 0x14c0e540e3864a) (w 0xbbc3ab813100aa 0x3440aa80e50056 0x1a442a4402b800a 0x3440aa802b01f6)) (q (w 0x18a015c0d3000a 0x14a424d40e78952 0xf7c2c3848d0f1a 0x79c27183dc81d3) (w 0x2dc1f1882101d2 0x1fd41f78051057a 0x67440f8075026e 0x55412381b700aa)))) (q (q (q (w 0x12439880b8816f 0x55418d8471103a 0x149415380e88093 0x3a6095839c8173) (w 0x3a4080c19100a1 0x6dc05a80490172 0x2cc0b187f50306 0x1260aa80e1048e)) (q (w 0x4da032c73100c9 0x94a05cc057104a 0x6c40c580b901ce 0x148c032849b0a52) (w 0x6ca032c1550176 0x156429482d30f86 0x21a05cc4a30936 0x209c0a7883302d6))) (q (q (w 0x9942fd80b90b7a 0x1e7c129829b04aa 0x4dc39880570606 0xfbc02480650036) (w 0x41c0c180750fea 0x91c0db80b702c6 0x34c04c815501ae 0x2d405980df01c2)) (q (w 0x12600280d10056 0xd4c05c839b0d8d 0x193414d85fb04aa 0x102a032c1b70306) (w 0x1e342e4801f034a 0x126c29483ef089e 0x62420885fb0fea 0x8e4002816f00ca))))) (q (q (q (q (w 0xc0c1f787f50eae 0x994204401f8f3e 0x7e1818757003e 0x532032c2a70201) (w 0x128c2ac860505a2 0x644028829d09c2 0x1e7c1f787f500ea 0x87403340518ed6)) (q (w 0x126c40885190a52 0x181c265816b0946 0x94c03280510352 0xfbc3cf8001003e) (w 0x8e405d80750fea 0x2d40948757046a 0x35c04c80d301be 0x4b400280d101c2))) (q (q (w 0x7e02481e50056 0x1460fe82190369 0x11040d281b9039d 0x5940b4818907f2) (w 0x14041e282f100a2 0x126c27d858b0a52 0x1fd40b8849d092e 0x146170822509c2)) (q (w 0x16a430287eb08b9 0x19cc3038461092e 0xe743fa80510eba 0x1694000805f009a) (w 0x4a400f81c30106 0x8e40f28757025a 0x38406f8049044a 0x35c01e80bb0056)))) (q (q (q (w 0x26400280d102aa 0xfbc1e2401f81a6 0x1b1c270802b8fea 0x3ec01981870e62) (w 0x8d43ab81230a92 0x44c07e81550472 0x13639884e08093 0x134015c67d0055)) (q (w 0x41c1238183009b 0x14607e8155041e 0x26c00d85230789 0xaa033c0bb01c2) (w 0x44c05d809901fa 0x1ee40b1402b803e 0x554123881f0102 0x3941218082810f))) (q (q (w 0x1fd411983c4816f 0xd404d87150d8e 0x21c0b180850166 0x55401580b7103e) (w 0x144023804b01fa 0x34c00f81130092 0x2ec00280d10132 0xb2c20283ca8057)) (q (w 0x207c181804d09c2 0x26c0598163033e 0x91c24686070036 0x155c04d404d82aa) (w 0x44c0aa80e10426 0x264069801f0092 0xac05d800501a2 0x124028802b009a)))))) (q (q (q (q (q (w 0x3f40278113008e 0x35c05d80d3003e 0x7e04c800501a2 0x1122015c40d0c99) (w 0x83c0e282470472 0xcdc07d404782aa 0x12630e825304e6 0xd0c031811300c9)) (q (w 0x15c17f807507ba 0x103c0c385e10092 0x8e401580470806 0x83c0e281d7048e) (w 0xae0aa815f02ba 0x4e41ef81130035 0x105402b817f0262 0x9c41be861d06f6))) (q (q (w 0x2cc00281a10f72 0x9f402b8138808f 0x1401c87b90c3a 0xdc07140398166) (w 0x17407d828d06aa 0xe4126824f06f6 0x58c05980470c9a 0x55417781c90382)) (q (w 0x1f3c03340378eae 0x12c089808307de 0x70402a813101fa 0xdc07080e50a92) (w 0x7c061802b0eae 0x35c06881550132 0x6bc00fc0bb000a 0x36c18f80dc8057)))) (q (q (q (w 0xd3413a4037856a 0x1b4400e88308073 0x4d2024c72d008f 0x196a026c3b90222) (w 0x4fa028c0470c1e 0x4f202ac069021a 0x19c422940578442 0xe941d186f880bb)) (q (w 0x9a424285ea80c7 0x1a7c410406584aa 0x29c137800b009e 0xc6c26286c106b6) (w 0x1faa027c67d0002 0xf52033c3a1030a 0x1f841e0406986ca 0x11dc28c82e500aa))) (q (q (w 0x97203ac4a30982 0xb4416a84ef05ca 0x128c23785590192 0x7e4335813c810b) (w 0x2660a385dc810f 0x19c4215846108b9 0x1b8c2588513039a 0x120205bc22f0196)) (q (w 0x18a05cc33d0e2a 0xf4422c81dd0502 0x18642ba844b089a 0x120c04385150a22) (w 0x12dc02140d1827a 0x7e004801e8087 0xd9a069c0e30f39 0xe2426e40df890e))))) (q (q (q (q (w 0x39614a83dc81c7 0x10a073c4230415 0xcc41cc4043828e 0x3a613480470a06) (w 0x40602f806f0a4d 0x43606581570ded 0xb62096c2a90f01 0xe0a0a1c2750c1e)) (q (w 0x18142ed81d51052 0x4b40378808828f 0xb5c17083bc8297 0x14423c8525091a) (w 0xaa4238839d0742 0x1c42e4414d8296 0x4b403783bd0202 0x149424d85290296))) (q (q (w 0xaa4238848d08f2 0x1e340db854e80e3 0x11e4292849b0a52 0x97c1298071091a) (w 0xe741d08051029a 0xaa4238812d00be 0x146154839f0626 0x1c623c80cb00ed)) (q (w 0x20ec03bc2550ad5 0x4b4037805f00e2 0xc2402885eb0296 0xaa41cf839d0666) (w 0x1bc03b802480df 0x17ac0a5812d00be 0xc24028800904ae 0x96154839f073a)))) (q (q (q (w 0x1722028c5110979 0x1be25185190fa6 0x13b40dd84b5091a 0xaa400287dd0b82) (w 0x94025811301fa 0x1ba038c47907ba 0x6ec2ea406f896a 0x9407e806f00ef)) (q (w 0x17a2037c47907ba 0x1da080c48d0376 0x180a03bc02507ba 0x41c0fb834b0c9a) (w 0x69c0ff8225032a 0x7c40ea84a103a2 0x176c2e9816b0866 0x17ac06380c10bee))) (q (q (w 0x2ec09f80130196 0x146429485330a02 0x12d4251849b094a 0x44c07e806f00ee) (w 0xf74080807108f2 0x12d42cd4013804a 0x6e40e8816680df 0x1bc09d878d0bb6)) (q (w 0x12d424d85290a02 0x404009809900ee 0xf41ee847900e2 0x4e012811301fa) (w 0x9408987dd0b81 0x3f425a8592807b 0xf404c84310926 0x1ac42f580cb0226))))))) (q (q (q (q (q (q (w 0x9402582a90026 0x150c324842a807b 0x156c18c8541067a 0x44c00485c10b9e) (w 0x1402586b10cde 0x4c01282a9028a 0x32c2524005807a 0xb6c07e869b0b1a)) (q (w 0xaa400986b10bd6 0xf600280250096 0xe8430280b70bb5 0xf418c869f0a82) (w 0x1ac42f586110226 0x9415480050096 0x1ac42aa403d8026 0x4c01282a90096))) (q (q (w 0x180c1b1866680df 0x3f4037803d0122 0xb7c12a86b10bd6 0x9402582a90026) (w 0xc24086403d800a 0x95430880fd0d3e 0x17ac245800505be 0x12c15480130d62)) (q (w 0x51a037c025007a 0x32c252858d0fba 0x44c07e84b500de 0x17ac01e848b000a) (w 0x12c15480130d62 0xc6c1cd4005804a 0x10b415c82c48027 0x9e415a8386804b)))) (q (q (q (w 0x1a423b803f002e 0x15d40a486470dee 0x3141a38519092e 0x115a01ec4a30aca) (w 0x23a037c22d032e 0xf54141800f074a 0x195406e80db07a2 0x21c01f85310a1a)) (q (w 0x3040a4876303f2 0x8541bf80fa801f 0xe9c028864280e3 0x2f427b831680a3) (w 0x146402a84cd017e 0xda433a40778946 0x146402a87e100ea 0x85c40f40558946))) (q (q (w 0x26600f800a811f 0x1fd42518559047d 0x1cfc28d835b04aa 0x23417082f70576) (w 0xdec30e805b05fe 0x2de24685250066 0x17d41e783fd0aed 0xf3a05ec71b0c16)) (q (w 0x122424b85750fd6 0x2dc36387f5017a 0xbdc15d83010e7e 0xdf41bd861d05c2) (w 0x7b409480ed06ba 0x3cc09180f9016a 0x89411c82450056 0x70c0838033041e))))) (q (q (q (q (w 0x94a05bc1450526 0x20c045805b0c8a 0x26c05a80eb01c2 0x3bc013408b848e) (w 0x9e02c800b0272 0x58a05ec0b70ead 0x2f41238209016e 0x9a05fc293028a)) (q (w 0xbc13385530772 0x191404640278016 0x4dc09883b901d6 0x164013801f0226) (w 0x2f41238293017e 0xdec3d54027828a 0x9c06680b1009a 0x9e0a28293017a))) (q (q (w 0xe3405480f106ad 0x58c02c811b0fde 0x2600480cd0162 0x16c3e581170041) (w 0x34c129871505f6 0xd5c1ac85830666 0x183c3cc40218136 0x26c010861d01e2)) (q (w 0x34c17d808c8043 0x1fec0b1409b8256 0xd5c04d808b022e 0x8405a80ef01d6) (w 0xac12382090012 0xa4c12382090012 0x1d5c01380b7028a 0x33c2d64009816e)))) (q (q (q (w 0x143c159801a8043 0x4c41e180a703e6 0xdf430e804d0eea 0xd403d807d0102) (w 0x2cc066824501ee 0x183c372801a804f 0x76428781f28037 0xdec08987150036)) (q (w 0x3dc098813906fa 0x9c005801f00a6 0x58c10480b30042 0x6fc05b81450526) (w 0x205405b87570012 0x9405d81fa8013 0x163c176401b82d6 0x12b42978265019a))) (q (q (w 0x4cc02340218636 0x33404c402589fe 0x260048808804f 0x112015c1730a3d) (w 0x208433e83bf0966 0xe2a01ac525102a 0x13605887110142 0x1082011c02301ad)) (q (w 0x178c2ff839d0fd6 0x48c17d83010c6e 0x3cc1ae860f016a 0x234026802301f2) (w 0x242aa80350106 0x83c0e180330472 0x51411a823102c6 0x1fac14c80e2809b)))))) (q (q (q (q (q (w 0x2061cd842b0be2 0x49c14782530662 0x242f581e50046 0x70c11c8605044a) (w 0xd7411a823102c6 0x29404040838176 0x180c12080830146 0x3cc038835d0176)) (q (w 0x4a4092805b01f6 0x83c019804d025e 0x8c411a860502c6 0x17ac0a282250472) (w 0x9842f140338012 0x1e9412984210bee 0x20e4230833b0742 0x28c050816d03e6))) (q (q (w 0x242aa8035000e 0x2cc07981c90bfe 0x83430187b906ba 0x514104824700fa) (w 0xcc083805902c6 0x1d7c2f1400780b6 0xe8419c842104a6 0xd740048555006a)) (q (w 0x1c616e85e2809b 0x13409a80fd0bce 0xd2412a80070016 0xd7405d85190aca) (w 0x16343dc80f30946 0x72403c807d0bfe 0x824059824700fe 0x14c02d805902c6)))) (q (q (q (w 0x155401a85eb028a 0x1e01981070012 0x10e2011c023099d 0xbc03d814300ca) (w 0x7242c6802301e6 0x35c07b40238332 0x178a017c81f0ace 0xd7430780230842)) (q (w 0x1fbc09c83a1005e 0x58c0e480b30bfe 0xd40a2881f048e 0xcc08380090aaa) (w 0x3c42d24023800e 0x3d43df402f8c1e 0x1dc4215404d8112 0x11840ff86490196))) (q (q (w 0x15e429986190896 0x13417083cf0afe 0x4e41d0847b005e 0x1c2aa81450fde) (w 0x84c301836303fe 0x58c0df80090bd6 0xcc08380230412 0x9542c4800a809b)) (q (w 0x156409b82d30096 0x108425185f70742 0x17fc20b87f50b02 0xb8417d83010bc6) (w 0x3ac2a9808d00be 0xd8c0df804d016a 0x84c104860302c6 0x17ac0a2802303fe))))) (q (q (w 0x41c0048555006a 0x2e2011c0070066 0x6fc017842b0b06 0x84c104868f02c6) (w 0x11ec1d0810703fe 0xe52017c7ef01fa 0x1d4c0f9858d01c6 0x3dc0b181c906ba)) (q (w 0xbc40f8247052e 0x29c05085f10196 0x2c43ba87ef0222 0xcc08380070046) (w 0xa4c00485eb028a 0xf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1458299),(1,220453289410566),(2,14698537099),(3,10537279521),(7,4353841477343815024665),(9,990912328974418034),(12,487303957775044286251988678998708871331912),(13,7261870225915919302384290370478136),(14,14161666199),(15,10537328779),(16,626467483425131963946061996146),(18,1040449725315358862),(19,968360241816330374),(20,7896156836882275721362),(21,4427475311459307937816),(22,1121528813870399656),(27,381131705011954687059855483829009095147526),(28,1035947225468428422),(29,1040449725517127830),(30,36876591425291928644149273),(33,64878568759325),(34,14765146235),(35,127008090284239),(36,1121523315238363340),(39,1040449721489907826),(40,562999986569347086),(42,20273181399469107002956750037153218583),(43,4501275793054664704022),(46,15385147574505182167132),(48,139102986346610),(49,37481017459628243369394228),(51,1121516168479129693),(52,1585314902959194137),(55,114859537981685091000492058),(56,114362498007118),(57,224306345467980),(58,302093036956004990802045698071),(59,36876591425293577374400537),(66,166077403401673419843770144353258269949962),(67,4353683830464525320214),(69,299484708714494570243826455710904442036366),(71,1116987825881022609),(72,2039931),(73,4501469473131100495894),(78,1040455773166665935),(79,954879131560116373),(97,1974391),(104,2454463750348867033828395898322966),(106,7464233779847732961745848897241160),(111,1540297598853234713),(114,1135039612483698865),(115,136905372786869),(116,8892371095452879806603),(127,4501550553319099531289),(130,50033684881430),(131,103365435662481),(134,4353823459647710035994),(140,3383607),(144,132506654998697),(168,36876591425291928106901521),(173,222104838832168),(188,1135044011470151906),(189,4501537040869473509408),(194,1139547609688113266),(199,3422904359),(205,586849774873590694610796281878),(221,124259512541298),(227,1085494517682217105),(232,11585104780669613219866),(241,616567892931486965282325020870),(244,126039851738181534543962138),(245,139104395690157),(251,170432422887465),(269,531485235276414990),(271,549504031027101722),(275,136355549855849),(283,16980517037),(285,76472675473257231524511897),(293,36271058496239748084465688),(300,157239826710550),(305,1085481323139809415),(310,1022574140078458814216863678486),(317,13872505552711988215833),(324,8892371096552592826482),(325,1139527816330846322),(335,8523382168583667310797),(336,3320756248072293531654),(353,37783433399999681927151708),(355,62128581632025),(369,1585317101915709472),(373,2515320884796605175315110803734560),(386,1585329197416046624),(391,4353683823867455553558),(396,120410819158130),(397,120410953375858),(398,118211661160562),(407,66196436751851850104569870),(416,986406525491798130),(437,157232310493198),(439,508955141706350614),(441,1017932277471658098),(444,157236269940761),(456,1040455773166624807),(457,157235464634393),(459,237502632714350),(474,37480131907821365445066780),(475,1139531116543705242),(478,4501537039220474511392),(483,4462667441652123926058495919726737),(484,230281935322067132098109628426),(488,193520221224992),(490,193519952724000),(492,459421591307386920),(495,1859699),(499,990912328974811250),(500,13651153631026661179442),(512,1585333595194130464),(515,614064203020377796126059970580),(525,13577366650333441097805),(527,114852565098897936226943021),(529,16980582641),(534,4501550551669362327608),(537,549502383840116762),(539,1117027411990839411),(543,13577312605488510992464),(546,1585335794216992797),(547,134705409843314),(550,13872496543862660726840),(552,13872496543863466164280),(556,1585335794418778144),(557,517961789661773853),(558,14020088513050675216444),(559,136905641074802),(567,4501537039216447504398),(570,35666558697445686279143446),(571,4501537039220474576928),(572,1884271),(574,4501537039218058346518),(575,1139547610761887858),(577,396360749821411350),(578,549499633585020998),(584,9187564043225643262066),(587,227057339383918),(588,7627077364375673550625158113984584),(589,237502699847790),(590,230905630081134),(591,228706606825582),(592,63229301063706),(593,235303676592238),(594,4501537039216447537174),(599,190221686366290),(601,990912325082046578),(605,37783285821540194021146656),(608,4501537039220206075936),(609,62476231120299055858678230929751244872),(611,1139547609687883890),(612,1139547609419415666),(614,549504031027101718),(618,4501537039218326716442),(619,36876702141797263689318456),(620,531485235276414998),(623,414381199000338454),(624,2031735),(626,36876591425294127935930394),(627,531485235276415001),(628,1585333595462623264),(629,4442229025608407145261045605728278),(631,216055242899462),(632,213308745809960),(633,220457719136328),(634,222652312666118),(636,224853617901608),(637,3449143),(640,3547451),(645,3449113),(646,3514649),(648,3383583),(652,3514655),(654,3187043),(655,4427475311459307946008),(656,3187015),(658,1007731),(661,36876591452328371358941234),(663,986407080079573106),(665,3547447),(666,14020088512500852293692),(668,136904835711087),(669,3416379),(671,4612217503662664777760),(672,120960977617035),(674,222656742391880),(675,4612217503662664712224),(677,76171477306276165937881288),(682,1753207),(688,3383639),(689,3449175),(690,3514711),(692,68725584363537),(694,4243147501553859362838),(695,3514715),(697,36574359997412068204937248),(702,76473708761179823164465352),(710,1966191),(711,139103053766856),(714,3416435),(715,2474746160557867057792241581309974),(730,391843957262516250),(747,113813212414094),(752,15436726383),(771,1884279),(780,3449209),(782,119311441690777),(783,36574359997409868644810784),(798,3547423),(801,157236269940750),(803,19193339918),(810,3514721),(813,1040449725382910154),(819,396364600662294554),(824,3416445),(825,1121530462063755417),(826,213310893555784),(827,1621356895795740712),(830,1785979),(834,16107036775),(838,138554640228521),(842,206716307144729),(845,132505379938511),(850,172631043571738),(855,3449191),(859,9150670557827942711496),(865,35666558697446783240585238),(874,139104597278893),(875,391843957262516238),(878,1121528813870252208),(881,157232310493206),(888,118761685926023),(889,114363102478471),(891,157236001505306),(892,37481017459623294560436276),(898,170430141235250),(899,188022394642514),(913,12081045649),(914,562999986569347094),(915,968358042658750598),(917,118761684885527),(920,136904768684185),(923,130306826453197),(925,118211594469399),(928,1139544862250991793),(929,30830707804499984368852998),(932,157236001505294),(934,990912328639078547),(935,1135039612819472587),(938,157236270391328),(951,27447746566),(952,170432020283414),(957,98416425255046),(964,846849518421072249273056411654),(967,1044962121573064870),(970,127008760782983),(978,4501550553319300980824),(979,12027777078503051681798),(986,14362542169),(999,1687663),(1000,2892057),(1002,157244793684000),(1003,4612104892778641981480),(1004,224308761436232),(1005,224858248519724),(1007,26105569286),(1008,26105536522),(1012,132506722099345),(1013,16913219677),(1016,157235464634390),(1020,1121528813870317752),(1028,1179681),(1033,19193372694),(1034,1277985),(1038,1139531116342124698),(1040,2064507),(1045,8892371094903123992721),(1052,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014705,get4 s2014705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2022004c46b0fad 0x1fe2003c815000e 0x17ac1b186030426 0xd743e78479008e) (w 0x10743ed84508047 0x35421f84bb0fb2 0x1c301822706da 0xbe19585ff0bee)) (q (w 0x1442f8831b065d 0x17fc173800700da 0x1fe430285e30067 0xdf410984c9008e) (w 0x1234303855509c2 0x14e4019403589b6 0x1cc402387f90bc6 0xdf410984c90c0a))) (q (q (w 0x92c19384ae8067 0xb0c13f82b70ade 0x1c29f85470946 0x19c23c803501b2) (w 0xf740dd85f10cfa 0xd1426486050066 0x19cc230837d092a 0x1cac27240338426)) (q (w 0x11c23c404b894a 0x1361be87310a72 0x1b8c005801f0bb5 0x14637880bb019a) (w 0x754295830906ae 0x149402684a30a32 0x84c33984610066 0xce01a800706fa)))) (q (q (q (w 0x9e1ab86f1004d 0x13440e483bf0fa9 0x13611c82470e82 0xfa4295860508c2) (w 0x18f40aa80270612 0x149424f8595072e 0x7dc278405383aa 0x744020822b0fc2)) (q (w 0xdac08184330942 0xf62020c1d51026 0x7ac2ff81f70036 0x18142328193047a) (w 0xfa4295845502c6 0xc240ff820f0412 0x1042ed802700a6 0x14cc31e800703aa))) (q (q (w 0xcc30183970a02 0x1274357849f0b2a 0x11e400dc525006a 0x14c02387ce80a7) (w 0x324150401b8036 0x1d4084810b010a 0x1f3c10f806d099a 0xd4003809d0bc6)) (q (w 0xd741ef8525068a 0x6c30e82b106ee 0x1cdc3f5405387c2 0xb5c21a82c30072) (w 0x152c20c84630de6 0x15f417a86b70c0a 0x14940198603006a 0x17dc00d837b0c3a))))) (q (q (q (q (w 0x3f41e3403980a6 0x172410f85db0392 0xb8417483a10082 0x11dc31e85330a02) (w 0x178c2f083970982 0x180c01a80070072 0x18741ae85250066 0x176a01cc0530036)) (q (w 0x17240ac804d0082 0x14cc28082f30c0a 0x118423181ff0c7a 0x1e9421683970982) (w 0x17dc01c85ff0d0a 0x180c01a800700a6 0x6c1ae85250066 0x11dc0dd87ea8037))) (q (q (w 0xd423c8039800e 0x176a020c3dd0036 0x17c408383a90472 0x1840b181bb0faa) (w 0x128c23b85190742 0x1c0208237086a 0x17dc1ee801b006a 0xe8411c808a8083)) (q (w 0x86c25785db00be 0x724184831d0086 0x1f541b985f102b2 0x6c01a80070376) (w 0x10d425185190ade 0xd742fb83dd006a 0x8c02540438082 0x6ec2f887eb021e)))) (q (q (q (w 0x1c020835d0086 0x1061ee801b006a 0x6c02081bb0cf9 0x1b4197404187ba) (w 0xb9c01783048087 0x19d428e83db0032 0xe420d836d06d2 0x180c1a280070c0a)) (q (w 0x15d411385ff07ba 0x1abc24b859d0b16 0x662fb8685093a 0xd7402583cd005d) (w 0x162c2ce84b905d6 0x19f408784970032 0x17fc34281bb0be2 0x1c1ee85f70082))) (q (q (w 0x6c0198603006a 0x136417180548033 0x452017c4970aea 0x4c2a08027019a) (w 0xbc2f8831b0a5e 0x11c2f183050742 0x180c003835d06da 0x15d400c801b0066)) (q (w 0x17c2013c035092e 0x187402f82a30c86 0x178c02380250cb6 0x9c260817b05c2) (w 0x128c28c8019000e 0x1840b14027806a 0xfb439d4041846e 0xf9c07e874f094a)))))) (q (q (q (q (q (w 0xe43f5831b0026 0xb841d081210082 0xd400384c108ee 0x14ba009c0190036) (w 0xbc2f8831b00a2 0xd741b680470bc6 0x146401385ff0026 0x180c01a80070946)) (q (w 0x4e00c801b0066 0xec07483410e4d 0x163418d87cf004a 0x1042b48604804b) (w 0x18742e482f50242 0x17c4023882b06ba 0x1f3c00c801b0512 0x6c00980250b1a))) (q (q (w 0xdec01040138032 0x1dec022801f0b1e 0x13c41080cf019a 0x6c00980010cfa) (w 0x10f424c40138032 0x134430184610986 0x151411c8585098e 0xca41d087eb074a)) (q (w 0x9e41a383d108b2 0x199c30c85630aea 0x43c28a85110906 0x4142ed875509b2) (w 0x17ac0658035000e 0x17200cc5f10026 0x136439285130876 0x17fc30280cb0eaa)))) (q (q (q (w 0x19c3fc84c908c2 0xd8c3018213094e 0x1c1f0801906ba 0x17c400985eb006a) (w 0x6423c84d88033 0x17ac0658035000e 0x1faa00cc5f10026 0x137c28983a103d2)) (q (w 0x641868755021e 0x32c00385f10cfa 0x7f200cc0130bd6 0x14ec27d82230356) (w 0x1bdc25285130a2a 0x17ac0658035000e 0x6e0ea85250026 0xb2421b84230851))) (q (q (w 0x134c26880b50346 0x8e411d8135026e 0x3f408185db02aa 0x8ac015401b8036) (w 0x1a940e881fd09d2 0x144429d84fb0aea 0x204c22d85130a2a 0xe841df85db0206)) (q (w 0xd406c80070036 0x6400985eb0196 0xaa00dc1d50a4a 0x1bc0fe84e90452) (w 0x19c427d85750d4a 0x144c28a85110a76 0x75406586f70b6a 0x8b420f84f2803f))))) (q (q (q (q (w 0x86103851f0a6e 0x840ef81e108b9 0x5cc1af83610043 0x1dc40fe84e907a2) (w 0x144433884fb0aea 0x960ea85130a2a 0xc2c233835f0b2d 0xae0d681fc804f)) (q (w 0xf4423b857f0a66 0x32c01a800706c2 0x125a017c0130bd6 0x16bc2d485330056) (w 0x163401684788067 0x5cc0fe85330936 0xf7c301802102e2 0x943a48033005e))) (q (q (w 0x6c302802701b2 0x17ac065852503aa 0x8600380350026 0x56c0fe801509e9) (w 0x14d42bf822d0a66 0x8427482030402 0x42c01287490066 0x181406c801f0212)) (q (w 0x32c29281d50036 0x1c01a80130bd6 0x16340bc8478802b 0x14c432a84e90c06) (w 0x1c00a870508fa 0x14940ea801b07be 0xd400985eb0196 0x1cc035876e802b)))) (q (q (q (w 0xf2200fc0130bd6 0x1c1c010c3d504f2 0x1b5c01f80cb0ada 0x14c432a85650b6a) (w 0x16d400f81d50e0a 0x17ac0ea80070dae 0x181400a83af0026 0x7c37b40258036)) (q (w 0x7e00985eb000e 0x13ec013c02b0945 0x75400f85150a32 0x4c2f580cb0a4a) (w 0x181400a83af006a 0xb84038402b8036 0xd241ea8255059e 0x145428885630aea))) (q (q (w 0x9a016c05f000e 0x841a440278a62 0x9c2b286550e0e 0xac01686f70216) (w 0x17ac0658035000e 0xebc0ea85250026 0x8600d8605002a 0x1cc1a4827907a9)) (q (w 0x13e2013c3af0fb2 0x1dbc352822d0452 0x7f40b9802702d2 0x14ec27d85630aea) (w 0x1d2428985150a22 0x181400a80250042 0xd400381d50036 0x5600985eb0196))))))) (q (q (q (q (q (q (w 0x148425287a70219 0x9dc3ec86750ede 0xa40058253001a 0xe742f183090552) (w 0x2d405884cd0736 0x32c01a8007026a 0xeac1d780130bd6 0xecc2ed882102aa)) (q (w 0x6e25c80190742 0x1f641ae876f0d85 0x34018827701f2 0xaa4014800b04a6) (w 0x178c1848319003a 0x1334259839b073a 0xe842f580cb000e 0x58c10783b30bb6))) (q (q (w 0xd400d82350462 0x176c41081550026 0x12e400c80150766 0x199c13c87428037) (w 0x133421a80230906 0x1294005800d0b1a 0x6c07e81130222 0xebc1d585db1042)) (q (w 0xd400384b90766 0x6400985eb0196 0xb840908040801b 0x120c00dc58d08f2) (w 0x32c01a8007094a 0xe8400a80130bd6 0x98a00ec00d0c0a 0x111c2c684790f2a)))) (q (q (q (w 0x7407e881d09d6 0x13342f180050016 0x12cc0cd804504a6 0x134c0658035000e) (w 0xd8c145801909a2 0x5411c84c70c06 0x17ac1d0800d0c0a 0x1d3402240058026)) (q (w 0xd1c00e83090002 0x40c1d08019006a 0x176c40985150ac6 0x4c2f580cb000a) (w 0xd8c0c28602800b 0x34302800506ba 0x5400985eb0742 0x2e011858c800b))) (q (q (w 0xb0c28c82b7003d 0x2084251846f077a 0x140658035000e 0x84c25384610c0a) (w 0x4c2f583630c06 0x7f2005c00b06ba 0x13ac0b58001039a 0x9243f8878904b6)) (q (w 0xc2a8855f0622 0x5c07e809709de 0x1bdc1a38349007e 0x18f429985610e92) (w 0x1c1e8857f0aea 0x4c2f580cb006a 0x1400c80150712 0x84c264800a8007))))) (q (q (q (q (w 0x4c2f583630c06 0xe001835d002a 0x11fa002c03d0909 0xa7c32d87eb057e) (w 0xf441ea83a105c2 0x3040a085110aea 0x175c04e805f07be 0x9a4024835d06ea)) (q (w 0xc2e98007008e 0x174c00384e68017 0x181c23c85f10006 0x3040fe400d8016) (w 0x126c29981bb03aa 0x11e40b5800d0122 0x2c1ee85f70c0e 0x174a005c0030ba6))) (q (q (w 0x1ed42aa85eb000a 0x1f52002c0030016 0x15fc12a81e30c7a 0x124422f83390662) (w 0xb8434d806908ea 0xf7c07287e90dba 0x108c0bc80e707fe 0x244002858d08f2)) (q (w 0x3143da8555000e 0xc2e9800b0bd6 0x2e31e8258800b 0xb8407387230db9) (w 0x13042fb85c90bfe 0x314049815102f6 0x1c2f585550f6a 0x1f3c2f180030ba6)))) (q (q (q (w 0x14641c9400d800a 0xc2e980070946 0x24400287cf0bc6 0x17fc17380428027) (w 0x4c24680c30636 0x178c0038091001a 0x19a006c0050f9e 0x1c163836f06ba)) (q (w 0x30400680050bc6 0x30c2ff80030ba6 0x17c433e8077091a 0x142f187cf001a) (w 0x1600185d3000e 0x3c08781d501a1 0x81427080070182 0x174c002860306e2))) (q (q (w 0x12fc1da400d8006 0xf441968281056a 0x18642ba8695089a 0x1454288800100ae) (w 0xc3c09e81cd031e 0xdc41028483010e 0x23c12c400f8182 0x168c346863d02c6)) (q (w 0x3fc34a858d08f2 0x143018371000e 0x4e00185d30182 0x101c28481ad092d) (w 0x1f7c28280af01b6 0x814270800700d6 0x304002860306e2 0x5608480030ba6)))))) (q (q (q (q (q (w 0x10041e88011006d 0x13ec2ba80dd03f6 0x81428a85110a16 0x11a400a401186e2) (w 0x1814410801308d6 0x42c00881410bb6 0x180c270800d001e 0xc2e980c1000a)) (q (w 0x27c41c4013800e 0x8e440e83bf076e 0x42c00882590026 0x180c003800f01fa) (w 0x17c42ed800509c2 0xc2e980c1001a 0x11f404a84d4801b 0x141c0c68677015e))) (q (q (w 0x13cc0048585097e 0xcb40bb8545076a 0x1a542268283056a 0x36c06e840107a2) (w 0x81428485750b3a 0x6b4323400986e2 0x144408c849703f6 0x138400383890012)) (q (w 0x174c0028603040a 0x2600681db0006 0x174c003851106f1 0x3e00485f10006) (w 0x7542c2867708f9 0xe8c03181770a8a 0x1a542268285056a 0x374200845907a2)))) (q (q (q (w 0x3c28485750b3a 0x138400380090be2 0x143018371040a 0x340ed80030ba6) (w 0x20841df80608013 0x22007c5250cfa 0x176c006800f0182 0x174a004c0030ba6)) (q (w 0x1be2006c0030182 0x2b40558285056a 0xf44222827b089a 0x167406d80dd0802) (w 0x14c408c850d0caa 0x429281cd03f2 0x11f2000c371040a 0x166433b846d03ba))) (q (q (w 0x372007c5450b0a 0xa0414283d50fa2 0x71c005400f801e 0x163423c87cf0b46) (w 0x5c400784d7089a 0x81423086d502c6 0x1384006800106e2 0xc2e980050c06)) (q (w 0x1841d883ad000e 0x241d986050742 0x3fc00d861e8017 0xe841d986050016) (w 0x340008371040a 0x1430184e10012 0x2e00380030ba6 0xfd42f5825501bd))))) (q (q (q (w 0x11340b283f90f1e 0x14cc2b0861903f6 0x1f3c2bf85750af2 0x2c23b83d108f2) (w 0x340008371040a 0x1430184e10012 0x2e00380030ba6 0x9b40fd83910bd5)) (q (w 0x1f3c2bf85750a66 0x11dc1e8857308f2 0x340008371040a 0x1430184e10012) (w 0xf7c00380030ba6 0x47c35240018016 0x143429d80db023a 0x43b885310a5a))) (w 0xdc4004800d0016 0x174c0028603040a 0x70006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h95 h96 h112 h117
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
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
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u27 := (R (R (R Z4045 u53 53) u91 91) u117 117)
  have u29 := (R (R (R Z4060 u53 53) u93 93) u117 117)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2014705 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1398 27),Z2679,(R (R Z4159 u53 53) u117 117)⟩,⟨Z398,(R u34 Z1811 34),(R Z3017 u114 114),Z398⟩,⟨(R u15 Z620 15),Z2056,Z3339,(R u15 Z620 15)⟩,⟨(R u82 Z1008 82),Z2269,Z3765,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u29 Z1471 29) u31 31),(R (R Z2778 u50 50) u53 53),(R u65 Z118 65)⟩,⟨(R u65 Z443 65),(R (R Z1877 u33 33) u53 53),Z3112,(R u65 Z443 65)⟩,⟨Z702,(R Z2112 u97 97),Z3495,Z702⟩,⟨(R u82 Z1120 82),Z2329,Z3861,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u95 Z1634 95) 96),Z2884,(R u1 Z206 1)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 Z1942 98),Z3198,(R u27 (R u15 Z518 15) 27)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z2163 98),Z3620,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u96 Z1223 96),Z2374,Z3896,(R u96 Z1223 96)⟩⟩,⟨⟨(R u15 Z305 15),Z1778,Z2965,(R u15 Z305 15)⟩,⟨Z594,Z2011,(R u63 Z3266 63),Z594⟩,⟨(R u82 Z910 82),(R u48 Z2228 48),Z3716,(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),Z2594,Z4108,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1432 96),Z2683,Z4165⟩,⟨Z403,(R u98 Z1827 98),(R u63 (R u27 Z3025 27) 63),Z403⟩,⟨(R u29 (R u15 Z630 15) 29),Z2064,Z3432,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1021,Z2276,Z3823,Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1507 29),(R (R Z2802 u114 114) u117 117),(R u65 Z128 65)⟩,⟨(R u65 Z450 65),Z1893,(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨Z714,(R u34 Z2122 34),Z3543,Z714⟩,⟨(R u23 Z1141 23),(R u48 Z2333 48),Z3873,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1720 34),(R (R Z2907 u119 119) u128 128),(R u65 Z227 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u98 Z1950 98),Z3222,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z2195 u47 47),Z3637,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u96 Z1228 96),(R Z2378 u112 112),(R (R Z3913 u53 53) u117 117),(R u96 Z1228 96)⟩⟩,⟨⟨(R u15 Z315 15),Z1789,Z2977,(R u15 Z315 15)⟩,⟨Z601,(R u48 Z2020 48),(R u63 (R u48 Z3272 48) 63),Z601⟩,⟨(R u27 (R u23 Z934 23) 27),(R u48 Z2235 48),Z3726,(R u27 (R u23 Z934 23) 27)⟩,⟨(R u82 Z1325 82),Z2619,Z4118,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1438 96),Z2693,(R u1 Z91 1)⟩,⟨(R u1 Z414 1),(R u98 Z1837 98),(R u63 (R u27 Z3036 27) 63),(R u1 Z414 1)⟩,⟨Z651,(R Z2089 u33 33),Z3460,Z651⟩,⟨(R (R (R (R Z1071 u81 81) u87 87) u93 93) u117 117),Z2307,Z3831,(R (R (R (R Z1071 u81 81) u87 87) u93 93) u117 117)⟩⟩,⟨⟨Z176,(R u96 Z1538 96),(R u63 (R u23 Z2815 23) 63),Z176⟩,⟨Z486,Z1905,(R u63 (R u29 Z3128 29) 63),Z486⟩,⟨Z718,(R u98 Z2145 98),Z3578,Z718⟩,⟨(R (R u23 Z1153 23) u31 31),(R u48 Z2344 48),Z3880,(R (R u23 Z1153 23) u31 31)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),Z2922,Z244⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1982 u47 47),(R (R Z3226 u125 125) u128 128),(R (R Z559 u79 79) u91 91)⟩,⟨(R u48 Z795 48),Z2205,Z3644,(R u48 Z795 48)⟩,⟨(R u29 Z1242 29),(R u48 (R Z2458 u47 47) 48),Z3928,(R u29 Z1242 29)⟩⟩,⟨⟨Z333,(R Z1794 u97 97),Z2994,Z333⟩,⟨Z611,(R u48 Z2029 48),Z3323,Z611⟩,⟨Z970,(R u48 Z2242 48),Z3745,Z970⟩,⟨(R u82 Z1334 82),(R (R Z2642 u119 119) u123 123),(R (R Z4128 u53 53) u117 117),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u29 Z1464 29),Z2753,(R u1 Z104 1)⟩,⟨(R u1 Z426 1),(R u98 Z1841 98),Z3093,(R u1 Z426 1)⟩,⟨(R (R Z668 u79 79) u93 93),Z2096,Z3465,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z1089 18),(R Z2324 u111 111),Z3848,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1542 96),Z2859,(R Z190 u66 66)⟩,⟨(R Z510 u66 66),(R u34 Z1922 34),Z3177,(R Z510 u66 66)⟩,⟨Z723,(R u98 Z2154 98),Z3589,Z723⟩,⟨(R u23 Z1186 23),Z2362,Z3884,(R u23 Z1186 23)⟩⟩,⟨⟨Z287,(R Z1768 u33 33),(R (R Z2959 u123 123) u125 125),Z287⟩,⟨Z565,(R Z2006 u111 111),(R u63 Z3238 63),Z565⟩,⟨(R u96 Z820 96),(R (R Z2221 u111 111) u123 123),Z3686,(R u96 Z820 96)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3951,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z382,(R u34 Z1800 34),Z3003,Z382⟩,⟨Z616,Z2043,Z3328,Z616⟩,⟨(R u82 Z997 82),Z2257,Z3760,(R u82 Z997 82)⟩,⟨(R (R u27 Z1364 27) u31 31),Z2647,Z4154,(R (R u27 Z1364 27) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 Z1403 27),Z2680,(R (R Z4160 u53 53) u117 117)⟩,⟨Z400,(R u34 Z1812 34),(R u63 Z3019 63),Z400⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z2061 u112 112),Z3341,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1009 82),(R Z2270 u112 112),Z3787,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R u29 Z1473 29) u31 31),Z2793,(R u65 Z125 65)⟩,⟨(R u65 Z446 65),Z1880,(R (R Z3118 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z703,(R Z2114 u97 97),Z3496,Z703⟩,⟨(R u82 Z1121 82),(R u48 Z2330 48),Z3864,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u95 Z1637 95) 96),Z2898,(R u1 Z207 1)⟩,⟨(R u15 Z519 15),(R u98 Z1943 98),Z3200,(R u15 Z519 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2166,Z3632,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u96 Z1225 96),Z2375,Z3906,(R u96 Z1225 96)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1779,Z2966,(R u23 (R u15 Z308 15) 23)⟩,⟨Z595,(R u48 Z2013 48),(R u63 (R u48 Z3267 48) 63),Z595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2229 48),Z3719,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),Z2604,(R (R Z4109 u53 53) u117 117),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1433 96),Z2690,Z4167⟩,⟨Z404,(R u98 Z1828 98),(R u63 Z3030 63),Z404⟩,⟨(R u29 (R u15 Z632 15) 29),Z2067,Z3434,(R u29 (R u15 Z632 15) 29)⟩,⟨Z1023,(R Z2299 u47 47),Z3826,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1508 29),(R (R Z2804 u114 114) u117 117),(R u65 Z129 65)⟩,⟨Z471,(R (R Z1899 u97 97) u117 117),(R Z3123 u128 128),Z471⟩,⟨Z715,(R u34 Z2128 34),Z3572,Z715⟩,⟨(R u23 Z1142 23),(R u48 Z2341 48),Z3874,(R u23 Z1142 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2909 u119 119) u128 128),(R u65 Z231 65)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1955,Z3223,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u48 (R u15 Z786 15) 48),(R Z2196 u47 47),Z3639,(R u48 (R u15 Z786 15) 48)⟩,⟨(R Z1231 u87 87),(R Z2379 u112 112),Z3914,(R Z1231 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1790,Z2978,(R u23 (R u15 Z317 15) 23)⟩,⟨Z605,(R u48 Z2025 48),Z3317,Z605⟩,⟨(R u27 (R u23 Z935 23) 27),(R u48 Z2236 48),Z3733,(R u27 (R u23 Z935 23) 27)⟩,⟨(R u82 Z1329 82),Z2620,(R (R Z4119 u53 53) u117 117),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1439 96),(R Z2696 u114 114),(R u1 Z99 1)⟩,⟨(R u1 Z421 1),(R u98 Z1838 98),(R u63 (R u27 Z3037 27) 63),(R u1 Z421 1)⟩,⟨Z653,Z2091,Z3462,Z653⟩,⟨Z1076,Z2309,Z3833,Z1076⟩⟩,⟨⟨Z184,(R u96 Z1539 96),(R u63 Z2823 63),Z184⟩,⟨Z497,(R u34 Z1906 34),(R u63 Z3136 63),Z497⟩,⟨Z719,(R u98 Z2148 98),Z3579,Z719⟩,⟨(R (R u23 Z1154 23) u31 31),(R u48 Z2345 48),Z3881,(R (R u23 Z1154 23) u31 31)⟩⟩,⟨⟨Z275,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2935,Z275⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1983 u47 47),(R (R Z3227 u125 125) u128 128),(R (R Z561 u79 79) u91 91)⟩,⟨Z814,Z2211,Z3670,Z814⟩,⟨(R u29 (R u27 Z1247 27) 29),(R u48 (R Z2459 u47 47) 48),(R (R Z3935 u53 53) u117 117),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1795 u97 97),Z2995,(R (R Z347 u79 79) u87 87)⟩,⟨Z612,(R u48 Z2031 48),Z3324,Z612⟩,⟨(R u18 Z972 18),Z2247,Z3756,(R u18 Z972 18)⟩,⟨Z1337,(R Z2644 u123 123),Z4129,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u29 Z1466 29),Z2767,(R u65 Z115 65)⟩,⟨(R u65 Z434 65),Z1850,Z3094,(R u65 Z434 65)⟩,⟨(R (R Z670 u79 79) u93 93),Z2102,Z3467,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1545,Z2862,(R Z191 u66 66)⟩,⟨Z512,(R u98 Z1932 98),Z3182,Z512⟩,⟨(R u15 Z729 15),(R u98 Z2157 98),Z3591,(R u15 Z729 15)⟩,⟨(R u23 Z1189 23),Z2363,Z3885,(R u23 Z1189 23)⟩⟩,⟨⟨Z288,(R Z1769 u33 33),(R (R Z2960 u123 123) u125 125),Z288⟩,⟨Z588,(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63),Z588⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2222 u111 111) u123 123),Z3688,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1288,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R (R Z3956 u53 53) u117 117),Z1288⟩⟩,⟨⟨Z385,(R u34 Z1802 34),Z3004,Z385⟩,⟨Z617,Z2044,Z3333,Z617⟩,⟨(R u82 Z998 82),Z2258,Z3762,(R u82 Z998 82)⟩,⟨(R (R u27 Z1366 27) u31 31),Z2652,Z4156,(R (R u27 Z1366 27) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1404 27),Z2681,(R (R Z4161 u53 53) u117 117)⟩,⟨Z401,(R u34 Z1815 34),(R u63 Z3023 63),Z401⟩,⟨(R u15 Z622 15),(R Z2062 u112 112),Z3412,(R u15 Z622 15)⟩,⟨(R u82 Z1011 82),(R Z2271 u112 112),Z3799,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,Z2794,(R u65 Z126 65)⟩,⟨(R u65 Z447 65),Z1882,(R (R Z3119 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z705,(R Z2115 u97 97),Z3540,Z705⟩,⟨(R u23 Z1130 23),(R u48 Z2331 48),Z3866,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1644 96),Z2901,(R u65 Z221 65)⟩,⟨(R u27 Z522 27),(R u98 Z1948 98),Z3201,(R u27 Z522 27)⟩,⟨Z777,Z2170,Z3633,Z777⟩,⟨(R u96 Z1226 96),(R Z2376 u112 112),Z3908,(R u96 Z1226 96)⟩⟩,⟨⟨(R u15 Z309 15),Z1780,Z2969,(R u15 Z309 15)⟩,⟨Z599,(R u48 Z2016 48),(R u63 Z3269 63),Z599⟩,⟨Z917,(R u48 Z2230 48),Z3722,Z917⟩,⟨(R u82 Z1319 82),Z2615,Z4110,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z88,Z1436,Z2691,Z88⟩,⟨Z405,(R u98 Z1829 98),(R u63 (R u27 Z3031 27) 63),Z405⟩,⟨(R u15 Z633 15),Z2076,Z3437,(R u15 Z633 15)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R Z2300 u47 47),Z3829,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1509 29),(R u63 Z2811 63),(R u65 Z130 65)⟩,⟨Z472,(R (R Z1901 u97 97) u117 117),(R u63 Z3125 63),Z472⟩,⟨Z716,(R u34 Z2134 34),Z3574,Z716⟩,⟨(R u23 Z1148 23),(R u48 Z2342 48),Z3875,(R u23 Z1148 23)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),(R u65 Z233 65)⟩,⟨Z542,Z1962,(R (R Z3224 u125 125) u128 128),Z542⟩,⟨(R u48 Z790 48),Z2198,Z3641,(R u48 Z790 48)⟩,⟨Z1235,(R u48 Z2446 48),Z3916,Z1235⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z1791,(R Z2990 u50 50),(R u23 (R u15 Z320 15) 23)⟩,⟨Z606,(R u48 Z2026 48),Z3318,Z606⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u48 Z2240 48),Z3735,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1331 82),Z2623,Z4122,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1440,(R Z2697 u114 114),(R u1 Z100 1)⟩,⟨(R u1 Z423 1),(R u98 Z1839 98),Z3071,(R u1 Z423 1)⟩,⟨(R (R Z665 u79 79) u93 93),Z2093,Z3463,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1081 18),Z2311,Z3835,(R u18 Z1081 18)⟩⟩,⟨⟨Z185,(R u96 Z1540 96),(R u63 (R u23 Z2824 23) 63),Z185⟩,⟨Z498,(R u34 Z1916 34),(R u63 (R u29 Z3137 29) 63),Z498⟩,⟨Z720,(R u98 Z2151 98),Z3582,Z720⟩,⟨(R (R u23 Z1155 23) u31 31),Z2354,Z3882,(R (R u23 Z1155 23) u31 31)⟩⟩,⟨⟨Z281,Z1746,Z2938,Z281⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1984 u47 47),(R u63 Z3232 63),(R (R Z563 u79 79) u91 91)⟩,⟨(R u96 Z815 96),(R (R Z2217 u111 111) u123 123),Z3680,(R u96 Z815 96)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R u48 (R Z2460 u47 47) 48),Z3936,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z1796 u97 97),Z2997,(R (R Z350 u79 79) u87 87)⟩,⟨Z613,Z2040,Z3325,Z613⟩,⟨(R u18 Z985 18),Z2252,Z3758,(R u18 Z985 18)⟩,⟨(R u27 Z1357 27),(R (R Z2645 u119 119) u123 123),Z4131,(R u27 Z1357 27)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u29 Z1469 29) u31 31),Z2768,(R u65 Z116 65)⟩,⟨(R u65 Z437 65),Z1852,Z3096,(R u65 Z437 65)⟩,⟨Z678,Z2106,Z3488,Z678⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3858,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1546,Z2865,Z194⟩,⟨(R u15 Z513 15),(R u98 Z1936 98),Z3194,(R u15 Z513 15)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z2160 98),Z3596,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u23 Z1192 23),Z2364,Z3886,(R u23 Z1192 23)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1770 u33 33),(R (R Z2961 u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z590,(R (R Z2009 u111 111) u119 119),(R u63 (R (R Z3247 u31 31) u47 47) 63),Z590⟩,⟨(R u82 Z906 82),Z2223,Z3697,(R u82 Z906 82)⟩,⟨(R u18 Z1297 18),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3957,(R u18 Z1297 18)⟩⟩,⟨⟨Z391,(R u34 Z1803 34),(R Z3012 u114 114),Z391⟩,⟨Z618,Z2047,Z3335,Z618⟩,⟨(R u82 Z999 82),Z2259,Z3763,(R u82 Z999 82)⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z2670 u50 50),Z4157,(R (R u27 Z1367 27) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1420 u32 32),Z2682,Z4163⟩,⟨Z402,(R u98 Z1826 98),(R u63 Z3024 63),Z402⟩,⟨(R u29 Z628 29),(R Z2063 u112 112),Z3417,(R u29 Z628 29)⟩,⟨(R u82 Z1012 82),(R Z2275 u112 112),Z3813,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1506 29),(R (R Z2801 u114 114) u117 117),(R u65 Z127 65)⟩,⟨(R u65 Z449 65),Z1887,(R (R Z3120 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z711,(R u34 Z2119 34),Z3542,Z711⟩,⟨(R u23 Z1132 23),(R u48 Z2332 48),Z3868,(R u23 Z1132 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u96 Z1658 96) u128 128),(R (R Z2906 u119 119) u128 128),(R u65 Z225 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u98 Z1949 98),Z3221,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z2193 u47 47),Z3635,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1227,(R Z2377 u112 112),Z3912,Z1227⟩⟩,⟨⟨(R u23 Z310 23),Z1781,Z2971,(R u23 Z310 23)⟩,⟨Z600,(R u48 Z2019 48),(R u63 (R u48 Z3270 48) 63),Z600⟩,⟨(R u27 (R u23 Z922 23) 27),Z2233,Z3724,(R u27 (R u23 Z922 23) 27)⟩,⟨(R u82 Z1323 82),Z2616,Z4112,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1437 96),Z2692,(R u1 Z89 1)⟩,⟨(R u1 Z411 1),(R u98 Z1836 98),(R u63 Z3035 63),(R u1 Z411 1)⟩,⟨(R u29 (R u15 Z634 15) 29),(R Z2088 u33 33),Z3439,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2302 u47 47),Z3830,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z172,(R u29 Z1510 29),(R u63 Z2814 63),Z172⟩,⟨(R Z484 u2 2),(R (R Z1903 u97 97) u117 117),(R u63 Z3127 63),(R Z484 u2 2)⟩,⟨Z717,(R u34 Z2135 34),Z3575,Z717⟩,⟨(R (R u23 Z1151 23) u31 31),(R u48 Z2343 48),Z3879,(R (R u23 Z1151 23) u31 31)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z2912,(R u65 Z238 65)⟩,⟨Z547,Z1965,(R (R Z3225 u125 125) u128 128),Z547⟩,⟨(R u48 Z792 48),Z2200,Z3642,(R u48 Z792 48)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u48 (R Z2456 u47 47) 48),Z3918,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z330,Z1792,Z2992,Z330⟩,⟨Z607,(R u48 Z2028 48),Z3319,Z607⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u48 Z2241 48),Z3739,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1332 82),(R (R Z2641 u119 119) u123 123),Z4127,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1444 u91 91),(R Z2699 u114 114),(R u1 Z101 1)⟩,⟨(R u1 Z424 1),(R u98 Z1840 98),Z3092,(R u1 Z424 1)⟩,⟨(R (R Z667 u79 79) u93 93),Z2094,Z3464,(R (R Z667 u79 79) u93 93)⟩,⟨(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3840,(R u18 Z1083 18)⟩⟩,⟨⟨Z187,(R u96 Z1541 96),(R u63 (R u23 Z2826 23) 63),Z187⟩,⟨(R Z509 u66 66),(R u34 Z1917 34),(R u63 (R u29 Z3140 29) 63),(R Z509 u66 66)⟩,⟨Z721,(R u98 Z2152 98),Z3585,Z721⟩,⟨Z1182,Z2361,Z3883,Z1182⟩⟩,⟨⟨Z282,Z1763,Z2946,Z282⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z2005 u111 111) u119 119),(R u63 Z3237 63),(R (R Z564 u79 79) u91 91)⟩,⟨(R u96 Z817 96),(R (R Z2219 u111 111) u123 123),Z3683,(R u96 Z817 96)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2488,Z3949,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z1799,Z2998,(R (R Z351 u79 79) u87 87)⟩,⟨Z614,Z2041,Z3327,Z614⟩,⟨(R u18 Z986 18),Z2253,Z3759,(R u18 Z986 18)⟩,⟨(R (R u27 Z1363 27) u31 31),(R (R Z2646 u119 119) u123 123),(R (R Z4153 u53 53) u117 117),(R (R u27 Z1363 27) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u29 Z1470 29) u31 31),Z2773,(R u65 Z117 65)⟩,⟨(R u65 Z441 65),Z1854,Z3111,(R u65 Z441 65)⟩,⟨Z690,Z2109,Z3489,Z690⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z3860,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u95 Z1633 95) 96),Z2880,(R u1 Z205 1)⟩,⟨(R u15 Z517 15),(R u98 Z1937 98),Z3196,(R u15 Z517 15)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z2161 98),Z3613,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u96 Z1222 96),Z2365,Z3895,(R u96 Z1222 96)⟩⟩,⟨⟨Z300,Z1777,(R (R Z2964 u123 123) u125 125),Z300⟩,⟨Z593,(R (R Z2010 u111 111) u119 119),(R u63 Z3265 63),Z593⟩,⟨(R u82 Z907 82),(R u48 Z2224 48),Z3703,(R u82 Z907 82)⟩,⟨(R u18 Z1299 18),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4104,(R u18 Z1299 18)⟩⟩,⟨⟨Z395,(R u34 Z1810 34),(R Z3015 u114 114),Z395⟩,⟨(R u15 Z619 15),Z2053,Z3337,(R u15 Z619 15)⟩,⟨(R u82 Z1000 82),Z2265,Z3764,(R u82 Z1000 82)⟩,⟨Z1394,Z2678,(R (R Z4158 u53 53) u117 117),Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
