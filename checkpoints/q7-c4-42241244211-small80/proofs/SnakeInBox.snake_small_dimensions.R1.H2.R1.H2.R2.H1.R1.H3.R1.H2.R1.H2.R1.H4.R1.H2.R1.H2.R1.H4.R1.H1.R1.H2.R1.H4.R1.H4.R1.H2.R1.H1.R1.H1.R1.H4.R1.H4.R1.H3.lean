import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 129205167055019) (lf 62127843434573) (lf 3277117)) (node (lf 3288473609) (lf 8855301943827497320592) (lf 193520556703776) (lf 3424633)) (node (lf 7895918115861830975622) (lf 66524279021593) (lf 132507057873069) (lf 10603487262)) (node (lf 105563922038928) (lf 106115489988768) (lf 942187) (lf 13087719478))) (node (node (node (lf 319495) (lf 16108003440) (lf 319495) (lf 319495)) (lf 11611234445) (lf 63227757748243) (lf 3293515)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 2007269) (lf 102264245534736)) (node (lf 17044376608779) (lf 9150449853405433594024) (lf 1085497268139327664) (lf 133051511095326)) (node (lf 1876137) (lf 1630279) (lf 3350935) (lf 12483035194))) (node (node (lf 110511187435657) (lf 1450033) (lf 14564384979) (lf 3375457)) (node (lf 29139004497941) (lf 12416622741) (lf 1908841) (lf 95667712540696)) (node (lf 1288047087694594070) (lf 103366643826858) (lf 1099011914909499570) (lf 14362632278)) (node (lf 127005338427527) (lf 8486466157489704943750) (lf 3473695) (lf 131954281152576))) (node (node (lf 11543904397) (lf 106114751783081) (lf 66526963769417) (lf 3211625)) (node (lf 87421443301523) (lf 12282388647) (lf 7315742819) (lf 1335324)) (node (lf 18143888220177) (lf 12685107381) (lf 1892567) (lf 105564793733166)) (node (lf 11879653513) (lf 12175328511995280900106) (lf 3440943) (lf 16241279043)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 8633913991695816810658) (lf 62127843434513) (lf 3440961)) (node (lf 792721505079361672) (lf 32439284441139) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 7896026205551422750854) (lf 106115288719513) (lf 1974385) (lf 102265185058846)) (node (lf 417827) (lf 614467) (lf 2007277) (lf 12214640694))) (node (node (node (lf 11208302727) (lf 16644874360) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 14430134419) (lf 3457359)) (node (lf 82814444134824463330082835) (lf 3825639475) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 102815008776339) (lf 1531963) (lf 7852679219) (lf 12214255651)) (node (lf 1026919682631073954) (lf 98530627489893313900199942) (lf 3547567) (lf 128655343566906))) (node (node (lf 106507) (lf 62125695688745) (lf 14430134423) (lf 3514795)) (node (lf 17044108140563) (lf 16443154581) (lf 108807456308923179341512744) (lf 10201096216)) (node (lf 10738720922) (lf 102816283967642) (lf 13724904574675183108148) (lf 15435874339)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 3195173) (lf 13826023502))) (node (node (lf 5301854225) (lf 132504104607919) (lf 136903762043033) (lf 3375473)) (node (lf 100615985504407) (lf 35737953558581) (lf 7181459499) (lf 12885426204)) (node (lf 53328528777233) (lf 864795044787683500) (lf 2039929) (lf 117659421818926)) (node (lf 8560118009301034123400) (lf 15772246155) (lf 3162419) (lf 117661569302606)))) (node (node (node (node (lf 1597579) (lf 15704342624) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 132505178595529) (lf 3547567)) (node (lf 936845490254913672) (lf 63225610002451) (lf 8929278099347788546210) (lf 3416479)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1657386792259289136) (lf 113260301500446)) (node (lf 1466531) (lf 1663171) (lf 3162371) (lf 131953610063926))) (node (node (node (lf 891803995751907463) (lf 136354877866086) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288719399) (lf 7852466261) (lf 3293523)) (node (lf 14161191059) (lf 4094074901) (lf 128108608643239) (lf 126453501706256)) (node (lf 12550660251) (lf 3959840811) (lf 7718199347) (lf 12885426211)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 3293463) (lf 12885450816))) (node (node (lf 11476770955) (lf 35737416605713) (lf 53332287348821) (lf 3260771)) (node (lf 30238650327059) (lf 30239992635415) (lf 136905372803273) (lf 10201333784)) (node (lf 18144022470681) (lf 35738222026781) (lf 1117027414004498612) (lf 16107044899)) (node (lf 3825606697) (lf 14564335817) (lf 3326245) (lf 1597536))) (node (node (lf 5301985291) (lf 132503030833297) (lf 1728715) (lf 3506545)) (node (lf 118209782161559) (lf 66524816023607) (lf 129758144512202) (lf 14362001436)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 1693419988130136120) (lf 126455514972206)) (node (lf 32438747488267) (lf 1695823) (lf 3359031) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 15436914790) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 114912791167120) (lf 3211591)) (node (lf 3422724115) (lf 133603213615283) (lf 958565) (lf 86871082516496)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 132506990739664) (lf 15369224222)) (node (lf 1384611) (lf 11953940565911115726914) (lf 3260675) (lf 12482797626))) (node (node (node (lf 110510650499207) (lf 133057014022256) (lf 110510650499207) (lf 110510650499207)) (lf 96768768688294) (lf 1540279456911474758) (lf 3473751)) (node (lf 12013756563) (lf 12685058227) (lf 15504007367) (lf 136349106503696)) (node (lf 10478020867438799962132) (lf 103916399648939) (lf 134706483585203) (lf 1597603)) (node (lf 100616656707719) (lf 118211393151111) (lf 3391773) (lf 12885688384))) (node (node (lf 13624500363) (lf 62126769446929) (lf 53332287348761) (lf 3424615)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 35736342749209) (lf 11658617006051033448476) (lf 2039991) (lf 16643981347)) (node (lf 12416524455) (lf 15638012041) (lf 3162411) (lf 15704342595))) (node (node (lf 5301985311) (lf 132504104607889) (lf 14094516378) (lf 3309941)) (node (lf 100615985488007) (lf 66524816023605) (lf 129207784521898) (lf 15704342556)) (node (lf 106113677861009) (lf 106115557105825) (lf 16712016057) (lf 136351119769646)) (node (lf 129204361732267) (lf 13960339658) (lf 3506487) (lf 136353267253326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 44535523155985) (lf 3350935)) (node (lf 5436219409) (lf 8855301943827497287824) (lf 1585320401054597152) (lf 3449251)) (node (lf 7896026205551489900690) (lf 106115288719541) (lf 15906726061) (lf 10940039198)) (node (lf 1335331) (lf 106115221553312) (lf 942139) (lf 113261912113206))) (node (node (node (lf 581639) (lf 16241279077) (lf 581639) (lf 581639)) (lf 15906218155) (lf 12470512451469814947906) (lf 3342667)) (node (lf 3422773267) (lf 8929043885775664726162) (lf 1892455) (lf 105562780467216)) (node (lf 32437673631771) (lf 9150449853405433594008) (lf 1990771) (lf 136350046027806)) (node (lf 1482925) (lf 56630687948871) (lf 3449251) (lf 12483076154))) (node (node (lf 110512261177481) (lf 35737416622125) (lf 14564384967) (lf 3440993)) (node (lf 10201768082) (lf 16443187381) (lf 66528037642343) (lf 100065759117336)) (node (lf 88521357615255) (lf 103366643826842) (lf 2007157) (lf 786467)) (node (lf 6715398561535624495238) (lf 1646665) (lf 3490079) (lf 133053792796736))) (node (node (lf 2080514059) (lf 97318524493969) (lf 66526963769369) (lf 3244397)) (node (lf 100615582834835) (lf 12282388631) (lf 7315742795) (lf 11677319196)) (node (lf 35736342732825) (lf 12685107373) (lf 1892535) (lf 11677491246)) (node (lf 15637815465) (lf 15772278987) (lf 3457327) (lf 16241942642)))) (node (node (node (node (lf 1597575) (lf 827488) (lf 1597575) (lf 1597575)) (lf 8633859947400709554314) (lf 62128917192781) (lf 3473729)) (node (lf 936836693155217544) (lf 63225610018867) (lf 133606435250403) (lf 3219847)) (node (lf 1253401) (lf 136902151184567) (lf 1657386792527921232) (lf 105563719991326)) (node (lf 811043) (lf 680003) (lf 2007229) (lf 15369420854))) (node (node (node (lf 11208417415) (lf 128658296356966) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16309182611) (lf 3490127)) (node (lf 10134659219) (lf 4094074931) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 10671579283) (lf 4094124083) (lf 64329148424243) (lf 12215148598)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 3211529) (lf 131953878499386))) (node (node (lf 221195) (lf 35737416622097) (lf 14430036119) (lf 3539297)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 132506789404873) (lf 13087473688)) (node (lf 10738720918) (lf 1548349) (lf 16712114419) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 14564270279) (lf 3227941) (lf 14362001475))) (node (node (lf 5301985297) (lf 132503030849681) (lf 136903761928345) (lf 3441009)) (node (lf 118208171548823) (lf 66524279136309) (lf 130307900334251) (lf 548892)) (node (lf 53330676293661) (lf 1581121) (lf 66528306077753) (lf 11677728814)) (node (lf 1400875) (lf 1053955576127045770) (lf 3277107) (lf 13825212494)))) (node (node (node (node (lf 1335443) (lf 16107044960) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 114912858284177) (lf 3178821)) (node (lf 7674638256168252833928) (lf 92487031319405306755432466) (lf 827491) (lf 3383707)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 132507057856689) (lf 117658348077086)) (node (lf 1859747) (lf 1728707) (lf 3187075) (lf 133053121708086))) (node (node (node (lf 22541666230281) (lf 131957099724906) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417126) (lf 5973385237) (lf 3342675)) (node (lf 10403111059) (lf 7852236853) (lf 15638257863) (lf 128652524994576)) (node (lf 12550627475) (lf 3959840795) (lf 13651113095330339110962) (lf 12886237248)) (node (lf 100617059377319) (lf 118210990497927) (lf 3424537) (lf 13087801408))) (node (node (lf 13624254603) (lf 62126769446957) (lf 66526426882133) (lf 3309923)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 136905372803241) (lf 15369175064)) (node (lf 18144022470673) (lf 33539064438813) (lf 2040051) (lf 16107462768)) (node (lf 3288670217) (lf 15638077641) (lf 3162407) (lf 1876163))) (node (node (lf 3154370567) (lf 106114751733905) (lf 1728667) (lf 3539313)) (node (lf 100615985488019) (lf 66524279136297) (lf 129758144512170) (lf 786460)) (node (lf 88521357598865) (lf 1441187618913386528) (lf 1693419987324829752) (lf 128654538260526)) (node (lf 58827026554891) (lf 1504246261309063238) (lf 3408183) (lf 128656685744206)))) (node (node (node (node (lf 73735) (lf 15704342629) (lf 73735) (lf 73735)) (lf 7315365933) (lf 131955422724240) (lf 3293511)) (node (lf 5570207763) (lf 102816619585683) (lf 1876195) (lf 10939924496)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 132506990739632) (lf 126454441230366)) (node (lf 1482915) (lf 1646787) (lf 3285391) (lf 13087752250))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 11812593834) (lf 1540279456911474710) (lf 3490135)) (node (lf 14161240211) (lf 12148170901) (lf 15504007335) (lf 10200776728)) (node (lf 10478020867438799962124) (lf 103916399648923) (lf 16309313715) (lf 13825064995)) (node (lf 127004935774343) (lf 127007486173319) (lf 3522845) (lf 15369502784))) (node (node (lf 909820593553113227) (lf 106114751783085) (lf 66526426882121) (lf 3457383)) (node (lf 47832447049751) (lf 101717107957927) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 53328528793625) (lf 106115557187765) (lf 1990887) (lf 16644333688)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 3309867) (lf 15705071722))) (node (node (lf 1187857) (lf 7084346957107568115856) (lf 193520556769360) (lf 3342709)) (node (lf 118208171532423) (lf 35737953443865) (lf 1941613) (lf 16107044892)) (node (lf 88521290481808) (lf 106115288670369) (lf 16711884985) (lf 102266795671606)) (node (lf 102815948431499) (lf 13960339654) (lf 3522871) (lf 14362083414))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 62128917192783) (lf 3375425)) (node (lf 97317584773257) (lf 8855301943827363070096) (lf 1585320401054597152) (lf 3506553)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 16175177901) (lf 95668115193886)) (node (lf 319523) (lf 1597507) (lf 876603) (lf 117659958689846))) (node (node (node (lf 4764917767) (lf 16242221170) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 12470512450370236071954) (lf 3359055)) (node (lf 5570256915) (lf 8929061901273685835922) (lf 57731273252903) (lf 9664225296)) (node (lf 32437673615379) (lf 9150418326558640242840) (lf 7852679267) (lf 11677319203)) (node (lf 1876141) (lf 47834057990151) (lf 3482023) (lf 15369453626))) (node (node (lf 110512261243017) (lf 62125695688749) (lf 14564384919) (lf 3473761)) (node (lf 12080816274) (lf 12685058197) (lf 62129454243913) (lf 102264782405656)) (node (lf 87971601793174) (lf 103366643761306) (lf 66528306159701) (lf 1335392)) (node (lf 8486322024707362447522) (lf 7047028807) (lf 3522847) (lf 136352327729216))) (node (node (lf 3154255883) (lf 132503030849705) (lf 136903762043081) (lf 3342701)) (node (lf 118207768879251) (lf 828762948696850582) (lf 7315742763) (lf 12214255644)) (node (lf 53328528777241) (lf 12953559221) (lf 1761463) (lf 13087653934)) (node (lf 15637881001) (lf 13893197963) (lf 3506479) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 1876064) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 62128917192777) (lf 3506497)) (node (lf 936845489248239752) (lf 32439284424723) (lf 8634112179769926238370) (lf 3244411)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 1657386792527921200) (lf 10603749406)) (node (lf 1368227) (lf 811075) (lf 1941693) (lf 126456051843126))) (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 1089988771729391762) (lf 3539279)) (node (lf 10403094675) (lf 7852171315) (lf 1612345298024710182) (lf 9664462864)) (node (lf 102815008776331) (lf 4094124075) (lf 7718330451) (lf 12482723875)) (node (lf 56628540203047) (lf 118211393167559) (lf 3391763) (lf 133053390143546))) (node (node (lf 352267) (lf 62126769446959) (lf 972895731106496662) (lf 3162467)) (node (lf 47830836387863) (lf 1499191) (lf 132506789404841) (lf 113259898847256)) (node (lf 10671571094) (lf 35738222026805) (lf 16443662517) (lf 15704342563)) (node (lf 1384489) (lf 15638012103) (lf 3260709) (lf 14362894422))) (node (node (lf 3154370571) (lf 106114751766673) (lf 136354006221000) (lf 3457393)) (node (lf 100615582834823) (lf 35737953558569) (lf 130307900137643) (lf 1597468)) (node (lf 53328528744465) (lf 35738222010417) (lf 1693419988130267224) (lf 11677769774)) (node (lf 32438747504683) (lf 7315497035) (lf 3309875) (lf 13825253454)))) (node (node (node (node (lf 1597587) (lf 16241279072) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 132505178595473) (lf 3293509)) (node (lf 1204243) (lf 102816619602099) (lf 860261) (lf 83572547584016)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 132507057660081) (lf 10603986974)) (node (lf 434221) (lf 1859779) (lf 3195139) (lf 136351656640566))) (node (node (node (lf 9740205152083120300038) (lf 133056611369066) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524510375) (lf 7852433429) (lf 3359063)) (node (lf 12013723795) (lf 7852171285) (lf 15638257831) (lf 131951059927056)) (node (lf 12550627467) (lf 3959775259) (lf 16443662563) (lf 1597475)) (node (lf 96218610196615) (lf 127007083520135) (lf 3490073) (lf 113262583201856))) (node (node (lf 11476885643) (lf 35737416572945) (lf 53332287348809) (lf 3342691)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 132506789159081) (lf 126454038577176)) (node (lf 35736342749213) (lf 35738221977629) (lf 2040039) (lf 16241279011)) (node (lf 7046832169) (lf 15638143177) (lf 3211559) (lf 15435874371))) (node (node (lf 5301854215) (lf 132504104607913) (lf 1663131) (lf 3359091)) (node (lf 118208171532435) (lf 66524279136281) (lf 129758144315562) (lf 1875996)) (node (lf 106113677910169) (lf 1441187618644951072) (lf 16712114409) (lf 131953073193006)) (node (lf 90068884532266470469812234) (lf 114363102478534) (lf 3424567) (lf 131955220676686)))) (node (node (node (node (lf 4764803079) (lf 15705350250) (lf 4764803079) (lf 4764803079)) (lf 11879686315) (lf 1728595) (lf 3342663)) (node (lf 1812127763) (lf 133603213631667) (lf 1908965) (lf 95667175669776)) (node (lf 1269787) (lf 136902151184537) (lf 132506990543024) (lf 128653464518686)) (node (lf 1417385) (lf 1876169) (lf 3293443) (lf 113262180548666))) (node (node (node (lf 110511187370119) (lf 136355683172466) (lf 110511187370119) (lf 110511187370119)) (lf 11812593830) (lf 1540279456911376406) (lf 3539287)) (node (lf 14161436819) (lf 16443154611) (lf 15503777959) (lf 86871619387416)) (node (lf 1302559) (lf 103916399583387) (lf 16309182643) (lf 13825761358)) (node (lf 100617059360903) (lf 7896134315035445444742) (lf 3359007) (lf 126456722931776))) (node (node (lf 9664831626) (lf 97318524526737) (lf 66526426882073) (lf 3506535)) (node (lf 47832446984199) (lf 12416639155) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 53328528793617) (lf 106115557187757) (lf 1990871) (lf 100067235512366)) (node (lf 15637749927) (lf 1663051) (lf 3359023) (lf 16107044931))) (node (node (lf 3288473613) (lf 8855301943827497320616) (lf 1585320401054597152) (lf 3252619)) (node (lf 118209782210711) (lf 66524816023593) (lf 13429720636300764741676) (lf 16241279004)) (node (lf 105563922088088) (lf 106115490054320) (lf 136905641238713) (lf 105565330604086)) (node (lf 129205167038635) (lf 13893189830) (lf 3391803) (lf 14362124374))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 53331750412305) (lf 3408193)) (node (lf 114910844690577) (lf 1466419) (lf 1859683) (lf 3539321)) (node (lf 7896026205551489900678) (lf 106115288719529) (lf 1080994218402152620) (lf 100066161770526)) (node (lf 352291) (lf 581699) (lf 207815348928570) (lf 12214599734))) (node (node (node (lf 10134560903) (lf 16643981413) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 16309215443) (lf 3440975)) (node (lf 5570453523) (lf 1482805) (lf 1612345848116297798) (lf 13087408144)) (node (lf 32437673615371) (lf 9150449853405433495704) (lf 7852679251) (lf 11678277678)) (node (lf 1876149) (lf 56630151012359) (lf 3514795) (lf 126456320278586))) (node (node (lf 1138699) (lf 35737416622121) (lf 118211661586583) (lf 3490145)) (node (lf 1237015) (lf 16443220149) (lf 66528037642281) (lf 105563317338136)) (node (lf 87971601793174) (lf 846779546229620890) (lf 66528306159669) (lf 1876131)) (node (lf 8486285992611741450374) (lf 4899528713) (lf 3178789) (lf 13825065027))) (node (node (lf 3154370577) (lf 106114751783057) (lf 119311441666201) (lf 3285391)) (node (lf 87421443301511) (lf 1515577) (lf 7181459531) (lf 12482723868)) (node (lf 35736342732817) (lf 12953559213) (lf 1117025763931635894) (lf 113261375242286)) (node (lf 15637749897) (lf 129206509461643) (lf 3522863) (lf 16644595832)))) (node (node (node (node (lf 1335435) (lf 15435874400) (lf 1335435) (lf 1335435)) (lf 8633913991695749628042) (lf 62128917192721) (lf 3522881)) (node (lf 936845490254913676) (lf 63225878470707) (lf 8929260084949279064226) (lf 3342715)) (node (lf 84628054252200188107210760) (lf 136901614297257) (lf 1657386792527724592) (lf 13087522846)) (node (lf 1400995) (lf 1630403) (lf 16376496316) (lf 128655075131446))) (node (node (node (lf 13356032135) (lf 133056342933606) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 7852433491) (lf 3277139)) (node (lf 12013707411) (lf 7852204085) (lf 15638257891) (lf 15369109520)) (node (lf 10671579275) (lf 4094124059) (lf 7718330419) (lf 12483584058)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 3162391) (lf 136351925076026))) (node (node (lf 614411) (lf 62125695688721) (lf 1777753) (lf 3228003)) (node (lf 47832447000599) (lf 31339772698647) (lf 136904835915977) (lf 117657945423896)) (node (lf 1318945) (lf 35738222026797) (lf 16712114357) (lf 15704809578)) (node (lf 3288670247) (lf 13490512009) (lf 3309861) (lf 786499))) (node (node (lf 5301854219) (lf 132504104607917) (lf 119311374549144) (lf 3482023)) (node (lf 118207768879239) (lf 35737953558553) (lf 129207851638955) (lf 13825064988)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 1693419988130267192) (lf 15369355310)) (node (lf 58827026571307) (lf 7315529805) (lf 3326259) (lf 15369617486)))) (node (node (node (node (lf 873787397950750854) (lf 16643981408) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 132505178546321) (lf 3342661)) (node (lf 1812111379) (lf 102816485367955) (lf 893029) (lf 9663905808)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 132506789224625) (lf 10604027934)) (node (lf 10773348927599370633250) (lf 696397) (lf 3227907) (lf 105565599039546))) (node (node (node (lf 84122371432583) (lf 136355146301546) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688294) (lf 1761367) (lf 3424599)) (node (lf 14161207443) (lf 12416622771) (lf 128108608413863) (lf 133050571571216)) (node (lf 837756402512576650) (lf 11584825526706189451290) (lf 16443662515) (lf 1335363)) (node (lf 127005338443943) (lf 127008023109831) (lf 3522841) (lf 117660629778496))) (node (node (lf 13624369291) (lf 62126769446953) (lf 66526963769431) (lf 3359079)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 136904835670185) (lf 128653061865496)) (node (lf 53328528793629) (lf 35738221912093) (lf 2040023) (lf 16241680498)) (node (lf 11879653543) (lf 14564270217) (lf 3309863) (lf 15436636262))) (node (node (lf 5301985287) (lf 132503030800529) (lf 14161633435) (lf 3277173)) (node (lf 118209782145171) (lf 35737953542169) (lf 1062978719843958954) (lf 15435874332)) (node (lf 106113677910161) (lf 106115557171377) (lf 16712114361) (lf 133052584837166)) (node (lf 102816082665643) (lf 114363102478534) (lf 3473719) (lf 133054732320846)))) (node (node (node (node (lf 188423) (lf 16107044965) (lf 188423) (lf 188423)) (lf 12684992683) (lf 47834460741651) (lf 3244363)) (node (lf 3422740499) (lf 133603213598867) (lf 1941733) (lf 100065222246416)) (node (lf 17044376608787) (lf 136901614182553) (lf 132506722107568) (lf 131951999451166)) (node (lf 1482921) (lf 15302459586) (lf 3326211) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 11745444006) (lf 1540278906820018198) (lf 3318163)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 1044962122311188646) (lf 10939990040)) (node (lf 2080595991) (lf 102816351084699) (lf 133605898215603) (lf 14362001443)) (node (lf 127005875364007) (lf 8486466154191170060422) (lf 3440927) (lf 128655746220096))) (node (node (lf 11543879818) (lf 132503030849709) (lf 66526963769429) (lf 3539303)) (node (lf 84023517438318590189256710) (lf 100617327796375) (lf 1925227) (lf 10603446300)) (node (lf 53330676293663) (lf 12953559227) (lf 1990839) (lf 102266258800686)) (node (lf 12416589993) (lf 58829174317131) (lf 3408175) (lf 16107724912))) (node (node (lf 5435957261) (lf 8855234388183685070992) (lf 193520556769312) (lf 3375481)) (node (lf 118209782145159) (lf 66524816023577) (lf 16175177963) (lf 16643981340)) (node (lf 105563922088080) (lf 106115490054304) (lf 1121530463204868280) (lf 12214362166)) (node (lf 102816082649227) (lf 1712209) (lf 3522875) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe356824f0ed5 0x1d8224bc49709f9 0x1a8a420c24f04b2 0x2106420869d049a) (w 0x129a421c40507e5 0x12a2422c387071a 0xe7a423c1850316 0xffc1fc484987a2)) (q (w 0xff41e483f89097 0x213e03386b0909b 0x16f2428c6930cad 0x214e30285bd8d26) (w 0x1a0c2f048558282 0x203c261881690af 0x216e23186d490b3 0x1b6242ec6930c09))) (q (q (w 0x217e41d881308c6 0xdd4307c5a90c1d 0x196434185be90c3 0x20c442d880e90c7) (w 0x2196341868090b7 0xdd42b788678c12 0x1a04341866a90d3 0x119e233839e90d7)) (q (w 0x190a436c6930bb9 0x120c437c6810d06 0x120a439c57110e3 0x130c2b6487582be) (w 0x21e62de864090ef 0x15c243dc6930cfd 0x1902340c5a30d02 0x214433f487d8d26)))) (q (q (q (w 0x1c7c207869890ff 0x220e2d2865a9103 0x1772427c84f0e35 0x21ec2f845dd90ba) (w 0xe441ca84f090bb 0x22161dc83fc90f7 0x19a2443c84907f5 0x104c1cf48898d26)) (q (w 0x223643785709117 0x198a2e2c5a90b89 0x65c27e85cb0cfa 0x172e100823e89fb) (w 0xfea331c1ad0465 0x21b4334488f87fe 0x224e12683749123 0x52244ac3510df5))) (q (q (w 0x52a44bc14b0166 0x5b4241489981ce 0xa7c00b489b881e 0x1a242f4489d8322) (w 0x227e07e814c8bd3 0x195a450c2f105a5 0x228e28586579112 0x21ae2b9886b0a19)) (q (w 0xa82452c25f0475 0x88c2c748a7856e 0x13fc28c48a9843e 0x1bbc1f186f89157) (w 0x22be27f84f0915b 0x52a458c3130351 0x3ac0a348b381d6 0x5a45ac7050ed2))))) (q (q (q (q (w 0x44245bc7cd0e82 0x192432348b9861a 0x120445ec60d1177 0x18a63378628917f) (w 0x18aa337c2750705 0x168c2fa462b8c92 0x230e43c84809183 0xdca2fec6910bf9)) (q (w 0x1ccc00b48c5917e 0x1f4400b47338f66 0x1cbc00b48c78e8a 0xedc1fa472f8f36) (w 0x22c618c88b09193 0x5222f1c5a50bc5 0x5409b48cb82ea 0x1d1c00b41378022))) (q (q (w 0x233634985f08e8f 0x1812467c8670ae1 0x234e16b88d1919a 0xb5c46ac5a70bf1) (w 0x1a0c31b48d78b86 0x10f446cc5bf0c6f 0x18d6349863491b7 0x23042df48dd8cfe)) (q (w 0x2386059810891bf 0x1cae3c0872b002d 0x238e18480e90221 0xe022f3c5a90bcd) (w 0x2022472c36704b6 0x239e3db878505e2 0x1e1c3c284570f29 0x23ae31a864091d3)))) (q (q (q (w 0x205a2d3c5a70b85 0x170e3c387b905e2 0x6a2476c12d0291 0x166c2f548ef84b6) (w 0x6a22cdc5cd0526 0xe622f5c7ff0e82 0x6441a047418c26 0x12842c748f1831e)) (q (w 0x23c445888f3893e 0x23c61b383809163 0x16860cb85a10ba1 0x51a2e8c1ff047d) (w 0x23de09488f581c2 0xd02477c26111dd 0x23e61ae837d043a 0xd0a471c17511c5))) (q (q (w 0x22f41b948fb86be 0x23fe098814c91fb 0x24063b581ff118d 0x532481c2010471) (w 0x80427a4905825a 0x2426134837c920f 0x1892485c12b028d 0x243e320890d8d26)) (q (w 0x12aa488c3ad07f5 0x23c22d1c5a30cb2 0x20343b581a911de 0x220c31c47458e8a) (w 0x17d642b85f491df 0x215e1b3826f0701 0xefa478c2c50189 0x2ac47843bf871e)))))) (q (q (q (q (q (w 0x1e9c1a886f69227 0x1bf41a887ac922b 0x246626184aa922f 0x1c9e3938765002d) (w 0x5a48dc0ad0189 0x31239ec7c90e7a 0x6340e3491d8576 0x146c1e984da838f)) (q (w 0x98411e491f8a3a 0x1bda491c1b31243 0x24963d3871b0246 0x249e1ad82950681) (w 0x24a61e883d50a3d 0x1de2495c5a50cd9 0xc8a496c76908ae 0xc92191c327033e))) (q (q (w 0xdd2193c19d0346 0x90411e492f8496 0x24ce28d88129263 0x53233ac6930ce9) (w 0x7640e2469381d6 0xee61dc8030926b 0xd0249bc4670899 0x24ee0f58939850e)) (q (w 0x24f62b0855d105d 0x24fe400855b100d 0xafc1a1493d927a 0x4c40a44941856e) (w 0x25160fb823a9287 0x16424a3c1df0bd5 0xc2e389498d12 0x7bc0f9894b832e)))) (q (q (q (w 0x2536231857083e7 0x201a4a7c34b0685 0x20224a8c5530aae 0x254e4a8883d0aba) (w 0x25563c2855f100d 0x25542b2855d0f25 0x164c2c8800292ab 0x164e1e483be8b23)) (q (w 0x231a4abc02d07f5 0x21742b949598256 0x164c1fc495b85ae 0x874106459387fa) (w 0x8fa4aec23f047a 0x25744afc18d031e 0xbbc17886dc92bb 0x7160c681c492c3))) (q (q (w 0x1d744b1c2f10ec1 0x259e208839e92cb 0x15c22d4c5a90bfd 0x155c3fc45ff85ea) (w 0xf8c27849698fd2 0x253617a894c92d7 0x22124b6c0f50299 0x21c44a6496f87c6)) (q (w 0x31c0a6487188c6 0x25ce079814c92e3 0x123a4bac1ad0959 0x17da4bbc1930936) (w 0x15c27c49798b4a 0x13ec279497b80aa 0x1b424bfc1eb12fb 0xb342e182f502ea))))) (q (q (q (q (w 0xf8c1fe4981902e 0x261617883749307 0x1216242886f0ae5 0x13ca4c3c4c30ae5) (w 0x2224312498989fe 0x16962d2860a8c4b 0x8ea444c02f0479 0x7841dc498b8402)) (q (w 0x169433643b983ae 0x130c20785108b4b 0x263605b814c8cdb 0x1e124c7c2f10e15) (w 0x13c24c8c5590aae 0xbc43f349938b1a 0x1540a449958f66 0x15542a9848e932f))) (q (q (w 0x157c2b1848e9333 0x4cc21484789337 0x267e05b8146933b 0xdc44d0c8d105a9) (w 0x119c072844c9347 0x19c35649a5802a 0xe7a4d4c715134f 0xf941fe89ab875a)) (q (w 0xe3c4d549ad8022 0x89411d49af87fa 0x75c11d49b1843e 0x75c01581c89367) (w 0x8fa4dac23b047e 0x196a4dbc95d00aa 0x112423c465b92f2 0x163a4dcc14d12f3)))) (q (q (q (w 0x5d436749bb8a86 0x26f616688e705ea 0xfea4dfc30706f9 0x104c0c049c18822) (w 0x271628a85069387 0x14624e3c2630479 0x4c41a449c98996 0xe441c984789397)) (q (w 0x103c2618484939b 0x27462a18570939f 0x11e24e9c4c1094d 0x92c35a49d587c6) (w 0x275e117824d0eea 0x5324ecc2f50f89 0x1ac35149db8056 0x277e213847893bb))) (q (q (w 0xff232cc6830cb1 0xeb41fa43b7876e 0x278e095814c93c3 0x136a4f2c06b0f69) (w 0x136e28c851d03c6 0xe7a2fac5f50465 0x11742b849e78796 0xa0c0ce828093d3)) (q (w 0xa0e14383488503 0xfe24f5c8cd0cd1 0x196c16b49ed80ae 0x150c2b749ef8956) (w 0x27ce101823e93e3 0x5a4fac3e908f1 0xb5235fc6cb0d7e 0xafc1c046cb9182))))))) (q (q (q (q (q (q (w 0x252430949f78706 0xdfa309c3990006 0x229e45382a10572 0x2526144828d1295) (w 0xc920ccc199002d 0x27e61c0837f03be 0xd224fdc12f0291 0xd741a249fd853a)) (q (w 0x17d62fa82d893ff 0xe7a246c49b0919 0x11fa500c1a10086 0x103c24148fd91fa) (w 0x281632486709407 0x27d62c089f50ee5 0x11fa503c3e307e9 0x23441ba4a0988b2))) (q (q (w 0x1a7a506c2d51417 0x65a507c75d00ce 0xab4294859b8b36 0x50446c843a9423) (w 0x284e43c847e91b3 0x43a50ac0cd0281 0x123a019c0330602 0x1542180c55d0ac2)) (q (w 0xdc2247c2bd0a72 0x4c41a14a17919e 0x11e427783489433 0x9d428d4a1b8262) (w 0x287e487847a943b 0x10f4510c8eb0905 0x904260851e9447 0x289617f83750ae6)))) (q (q (q (w 0x289e15e82c70681 0x502514c8790905 0x118c2424a2b8246 0x26cc11f44858986) (w 0x28b60b9814a9367 0x142a323ca050c8d 0x13e2262c4c5081a 0x5cc0a24a0587d2)) (q (w 0x120c48783f2828b 0x235646a863a945f 0xb52518c28705a9 0x28a40a04a3391be) (w 0x28d6202850a9453 0x36c46dc8db0281 0x27f610289fc946f 0x71a51cc46308fd))) (q (q (w 0x55c3714a3b83ae 0x185e30b8398947b 0x28fe08e8a3d0281 0x17c2520c0f10d81) (w 0x21f623f85f190fa 0x228c2534a4385aa 0x33c0b78a229147 0x130c20288a2948b)) (q (w 0x18ee324863a9147 0x522523c35f0ebd 0x18442fd4a49829e 0x142c323847a8bf7) (w 0x147c0f283829497 0x18942854a4d84ea 0xdf2312c4051086 0x10142874a4f84ea))))) (q (q (q (q (w 0x1dbc3b2839e94a3 0x295606d814094a7 0x129a52bc3810ec1 0x18dc21d4a598986) (w 0xf9c1fc4a5b8c86 0x10f4475847a94bb 0xe6630a839894bf 0x11ec30ac86f0ad9)) (q (w 0xdc2530c58f0a86 0x5ac3714a6392ca 0x299e0a4870494cb 0x210a534c13508f1) (w 0x56c5114a1f943e 0x36c16a4a6b819a 0x298e531876094db 0x1dd2537c0e90295))) (q (q (w 0x2902538c77114b2 0x29063b0896505fe 0x29ce2b9886706e1 0x259253ac3dd09e1) (w 0x130428d4a47948e 0x5c41ba85730482 0x287a53bc76112ca 0xf8c3b383a3080a)) (q (w 0x51a50fc47907ba 0x210a53cc0b9016a 0xbbc1ba4a7b8746 0x25de1ca897694fb) (w 0x123248ec0af1239 0x6340e1448d8326 0x72e0c681ca8387 0x12422a8c4a10aa1)))) (q (q (q (w 0xe3c1e044918326 0xef61c783bc8783 0x81a151c1910545 0x63c1044207831e) (w 0x8360c7820c8413 0x10b2105c18f0415 0x6340e4442d8726 0xa960c882a48393)) (q (w 0x83a150c1910541 0x127c283420f831e 0xfae1c883ea8a0f 0x137226cc49d09b1) (w 0x63449a44dd893a 0x26660c98998926b 0x123a4cdc1931335 0x64c180448f8942))) (q (q (w 0x132624a84c88603 0xf822a4c4990a91 0x61c0fa43e18712 0xa4e0c4829283eb) (w 0x10920d7c185035d 0xe2c21144258716 0x6c60c281b08847 0xea21d5c3870755)) (q (w 0x62c24443a9870e 0x271624f89c48913 0x2022458c35f1161 0x257c4da49bd937a) (w 0x229e0c888a692bf 0x7ca4dac4991421 0x116452241f3830e 0x16762ce80029423)))))) (q (q (q (q (q (w 0xa2cfc59f0005 0x165c00145958b2a 0xe2cc80028b2f 0x65a054c5ad0151) (w 0x17240cb45998b8e 0x171e2e681968b5b 0x161a0cbc5cf032d 0x1a3c2c345c98d1a)) (q (w 0x16e634885b88b0f 0x16ca054c6910151 0x19242da45b38d06 0x16de30885b68b6b) (w 0x19322ddc6110b75 0x1a242d745cd8d12 0x173e34485d28b5f 0x16522e9c6890bb1))) (q (q (w 0x1a2c2d645958d16 0x176633e864e8b5b 0x19422cbc67d0b2d 0x199c00146118cce) (w 0x171e33385c68007 0x186a2d8c63f0b61 0x18fc310461b8c7e 0x18c631f86308c43)) (q (w 0xe622cec63f0b39 0x180c2f743998c7e 0x167e301859e8bdf 0x5a0c6c18d002d) (w 0x64c00b419b8336 0x60e0c180168327 0x5a0c7c18f002d 0x1cdc00b41918322)))) (q (q (q (w 0x18fe38180168c07 0x5a324c74b002d 0x1d4c00b464d8eae 0x194637080168c9f) (w 0x5a333c75b002d 0x1a6c00b467d8e9e 0x2600481a8802f 0x6a2007c00f0351)) (q (w 0x1ce40d440138026 0x124c1c684888353 0x124e3e987468913 0x1242341c3950919) (w 0xe544cc44918936 0x1a2e1ca899a8d13 0x64a180c3950601 0x1cd40c14193872a))) (q (q (w 0x180e1c286028307 0x18fa0d4c7d30351 0x1f5c324463f8e1e 0x19363f1864c8c93) (w 0x1942327c7df0c9d 0x1f9c33346518dda 0x19f63ed867c8ccf 0x26d200bc6a7002d)) (q (w 0x114c1cc468d8312 0x240c8439988b6 0xd441b8468f801e 0x1a6e02a820a8d23) (w 0xd241a1821f0415 0x1bb600680bb0dc3 0xdcc381c5a50a1d 0x1cde2ce85ec8e6b))))) (q (q (q (q (w 0x1ce62b888dd0875 0x16823a3c59f0ca9 0x3ec0a5474b83aa 0xdd443385728e9f) (w 0x146412084c10ea7 0x2439347578a3a 0x9bc3adc00f0026 0xdfc1c083190626)) (q (w 0x33446c47d38ede 0x1ce606787388faf 0x1dbc18a831b0eb5 0x266627d84f090cf) (w 0x52a4cdc0cf0875 0xbd439c49b5818e 0x16b433084c88e73 0x16b607c814a8993))) (q (q (w 0x1f5c2df85270d01 0xe844c14661942a 0x269407787268d03 0x29fe1208510948b) (w 0x2a06173856b0706 0xe0c1bf822504fd 0x19fc54085729507 0x2a0633f856d0cd2)) (q (w 0x2a16137835d0701 0x146a543c11d0281 0x16942884a898a02 0x1dbc3ad4a8b86ea) (w 0x2a360b588fc8eb7 0x1d6a547c8eb0871 0xc643ad4a91943a 0xd9c549c3650706)))) (q (q (q (w 0x299412087610702 0x101426184810a22 0x2a5e0b78370952b 0x131c28881d10add) (w 0x2a660b286e2898f 0x2a6e1e683c90a31 0x2a7628e83d30a35 0x152254fc2c9022d)) (q (w 0x2a862b68573055e 0xfcc027801f0b3d 0x10f405084249547 0x2a4c3e94aa58872) (w 0x5a43b0869d04f2 0x2a64360814f02d6 0x109455186329527 0x28621c843d0142))) (q (q (w 0x2a9e1b282730eb5 0xf82554c2790705 0x2a42555c3f3009e 0x89447e876106ca) (w 0xe7a548c2410696 0x11fa556c8ab0996 0x2ac61b88aaf917a 0x2a6c522ca450899)) (q (w 0x11c43b78765073e 0x15844bb84f107d2 0x11c2c84ab389fe 0x1d7c09a89f4956b) (w 0x149c43b49f58b06 0x190c31a88650872 0x2a8c3114ab78c82 0xaf42a84ab99556)))))))) (q (q (q (q (q (q (q (w 0x101455687749577 0x2ab63b7876507fe 0x4740988a550e09 0x1d6c15e8343157b) (w 0x2a4450e826f0b1e 0x105c34e816914ee 0x22ac30785c510ca 0x2a74371864b0c86)) (q (w 0x13fc1cf847b0996 0x29de3ae876f0eca 0x53407380e10e4d 0x175c0d84abf8262) (w 0xe942ce84c705b2 0x48408f85270a62 0x55c52a843b087a 0xe96392876301b6))) (q (q (w 0x160c3af89f5157d 0x131c4c6842c898f 0x1ddc2c1875f0262 0x2afe293843a898f) (w 0x131c36080cf129a 0x24ac43283a50e0a 0x190c2e285fb0c6a 0x1b8c32586410c8a)) (q (w 0x2ab453b877508f6 0x1de425185630eba 0x160c3af892d0ed2 0xe963bb85810ee6) (w 0xd84263c4750685 0x13c43ad829514ef 0x13fc28e827704e2 0x101420387750d3a)))) (q (q (q (w 0x29d2556c97707fe 0x29d63ba83f309fe 0x11ec3208ab7121a 0x25dc2b383a3155a) (w 0x1d7c3b983a50ee2 0x1de43bb85830b02 0x5021d2c92d0ed2 0xd7c1a24aad8b8a)) (q (w 0x2236446847a956f 0x1c140ab8a1314a9 0xd0a560c11d0262 0x296c23f4ac38b16) (w 0x2b162ad83a494b7 0x82a540c4c31501 0x10bc43b4ac780b2 0x18d443280a10872))) (q (q (w 0x11ec3208643121a 0x2a32564c3a3080a 0xd942c74acb86a2 0x9bc13a875b0a9a) (w 0x2a741208acb0ec2 0x2b362c2877309fe 0xffc42889d31155 0x274e23f8a2f0c82)) (q (w 0x274c0a7815714cd 0x137c2e485d90912 0x1c9456487750746 0x2a4428d49d38ec6) (w 0xd8c3ad8a9309aa 0xd241a282990b1a 0xf744e983eb00b2 0x2b343af8ac108f2))))) (q (q (q (q (w 0x157c3ae839f0dc6 0x1dd41f8876f0eca 0x148c56287711592 0x1de43b4892d074a) (w 0x14624e9c7630e4a 0x295a533c4db09aa 0x5ac3af836304e2 0xe7c3718acd1526)) (q (w 0x1dd40a784070d3a 0x190c564847f08f6 0x274c20e84390c6e 0x148c56287710746) (w 0x1d8c3b78765074a 0x24b43b487790e4a 0x274e15c82a2874b 0x2a461a48a57868a))) (q (q (w 0x19ec24b83971541 0x74415785a10cca 0x144443b85730432 0x1914321892b10ca) (w 0xabe261847b1496 0x1dda461c8c30281 0x1d5a550c5830aba 0x11343b08a411526)) (q (w 0x1a741ea827904e2 0x2a741ff84071156 0x22aa520c4ff1536 0xb521eac3d107aa) (w 0x31c43882f50a52 0x2a4c2b2875d089a 0x15844bb84f303fa 0x290423d864b0bf6)))) (q (q (q (w 0x1dcc1ea84ff1536 0x25da438c7770b02 0x21c423884f10ac2 0x1b8c3bc8aa10ebe) (w 0xf5455986c109fe 0x1dcc3b2876f073e 0x118c1d287770b02 0x1de41ea8ab30d82)) (q (w 0xe7c2c08773074a 0x21c63b2876f0eee 0x173c1af8963035d 0x7441d3859914c2) (w 0x29c4254821909f6 0x151c288850b0ae6 0x1dc443b84c30a4a 0x1014392876d0ac2))) (q (q (w 0x214449588650eea 0x11ec32086450c86 0xe9e3ba840503a3 0x2a522e7c76f1489) (w 0x19143348481029e 0xf744218629121a 0xecc393813308f2 0x15843b885cf0742)) (q (w 0xe9c22784630d82 0xe9e3ba840513ea 0x1dd420281d10eed 0x53c0ab88b483a3) (w 0x130c4cc850a8b9f 0x24ac2b0877112ee 0x10dc2e784810c8a 0x11cc0e884630d82)))))) (q (q (q (q (q (w 0x1dd420283a708e2 0x1dcc1cf86e310e2 0x1dbc3b287770b02 0x1de41d28aa10ebe) (w 0x10e20e8c3a50aba 0x107421c43a58746 0x173e05e86ec874f 0x13ac2a046ed885a)) (q (w 0x244c08d472788e6 0x312438c37f0232 0x46608c811b0156 0x19ea08dc1d10ed5) (w 0x134445541d18b42 0x22d61ff84050eea 0x287a489c2790a39 0xd124b1c3a3074e))) (q (q (w 0x38421649f58b1a 0x116423c86c1029a 0x1da453d896307ba 0x29d24b1c635121a) (w 0x155c3b489630746 0x25dc3b88131121a 0x22d42c1875f0aaa 0x1dcc3b2876f073e)) (q (w 0x12024b1c7770b02 0x258c3208a1f9492 0x1dcc098839f116a 0x1c142c185810ebe) (w 0x1ddc08d876f0eca 0x34c21f49638ed6 0x11ac1cf44218842 0x29162aa811a9483)))) (q (q (q (w 0x1d843608a110eb9 0xc3e433831f061e 0xd041a280b90545 0x1344285877490cf) (w 0x25043ad4a718982 0x36c2bf830f147e 0x13c43ae85890a06 0x2aac1f68a710ab2)) (q (w 0x1bc03a859f0c46 0xe8c1f9842107ba 0x29143b887250ec6 0x18d4486864b0b8a) (w 0x1204322892b0c82 0xe7c45a86e302ae 0x46c3b987650ede 0xc3c2ab8768861f))) (q (q (w 0x258c3b58a4512ee 0x1ddc2c085830ebe 0x15543b8430f8236 0x1b043b48a6b0746) (w 0xe7c45a846b08ca 0x16043b9830f089e 0x1dbc3b2876b12c6 0x522187c7770236)) (q (w 0xf744cc442188ea 0x22d60a7814a88cb 0x5024b1c8bd0905 0x4c41a249998196) (w 0x2916282858e947f 0x46e08d8553061d 0x1662187c35d06f9 0xfe22e6c4890b9a))))) (q (q (q (q (w 0x88c1034a6b87c6 0x29d6281858e94e3 0x143a4cdc4591335 0x941d54a938c8e) (w 0x11b254ac43b0872 0xebc1fa4aa187aa 0x2b06437847e9567 0x2a9a3adc3650eb5)) (q (w 0x2a9e1c1837f04da 0x25aa3adc3670eb5 0x5e4553496b89fe 0x94c12b85a0954f) (w 0x2b261af8340958b 0x1b8a295c52b05a9 0x2a9c4b246e382d2 0x29343ad496585ce))) (q (q (w 0xf241fe47d38fa6 0x1dcc1f183f914a6 0x46c3b387770b02 0x2b361e683fa954f) (w 0xdfc1c0826d1161 0x28f43824acf86be 0x28f60a780c70296 0x2782568c3cd07e9)) (q (w 0xf541cf49e18822 0x2446208891087ab 0x2872569c2b90541 0xa7c1a44ad5899a) (w 0xbd44b286c095af 0xe8421e49658eba 0x22ec23f83fb147a 0x15cc33f86850c6a)))) (q (q (q (w 0xffc207869d12ca 0x1da42af811b0ece 0x1dd4261855d125a 0x154c3bc855b0ee2) (w 0x1614523857292cb 0x13ec3218a6110ca 0x259452582af08f6 0x1c943b687750986)) (q (w 0x156c3b8855f0a46 0x154c3bc855d125a 0x294c54d89c0855f 0x22a4105472589fe) (w 0x1db61a183450a6e 0x1dc61a5835f14c5 0xf943b88abd0ed9 0x1d7c1cf841107f2))) (q (q (w 0x192c2c2860f0b8a 0x157c3ae876f08fe 0x1de42ae892d0ed2 0x1c943b987650aa6) (w 0x1c9608d8767055e 0x10543e98a650ec1 0x2a6436086e30d3a 0x2a9c1578725029e)) (q (w 0x46e3b5811b0ece 0x142c157c6470905 0x1b0622b84828d3b 0x120c371c3a1111d) (w 0xeec1fd4725887a 0x185630a84828ebf 0x14423b7c2b30add 0x103c50187718c8e))))))) (q (q (q (q (q (q (w 0x1dd607981468ee7 0xdfa3e9c0c711fd 0x15342c7475b8eb6 0x24b6161837e911f) (w 0x280a4b2c2c30b1d 0x129a51ec40f1526 0x3ec0a64a478912 0x1494270848894a7)) (q (w 0x298e0ff834494c3 0x11e2532c1310ef5 0x1e52549c3e30856 0x8041a44a9985fe) (w 0x2af6035875c954f 0x8f256cc055031d 0x8141a44adb84ce 0x2b7e03c878295bb))) (q (q (w 0x2ac2570c0790e0d 0x1d72571c46305fe 0x49c2cf4ae580f2 0x91c2cc4ae7824a) (w 0x4c423c4ae98486 0xd1415c834895d7 0x4c007872a95db 0x8ea577c0090f16)) (q (w 0x8041a24af184d6 0x2bd64bb84f895e7 0x4ac57bc0e10299 0x26cc0e4823e95f3) (w 0x2bf6017823e95f7 0x2bfe24685410acd 0x1522580c2990681 0x4a439541d183a2)))) (q (q (q (w 0x1e2c5774b03825a 0x2c1618c838295df 0x4bc3954b0784e6 0x1c1c0a4814b01c2) (w 0x1b940b281570d86 0xc4c1bf4b09829e 0x1c1c0ab86e49617 0x2c26584814f1132)) (q (w 0x1b0c586c1650dc9 0xd0a584cb09161f 0x279c1fd4b11853e 0x2c26584878693cf) (w 0x118c22c89910f29 0x93426187529627 0x12f625e81c88ea7 0x21fe2b9887f0955))) (q (q (w 0x112c0824b158986 0x7740e44b17805a 0x2c6e43288769633 0x1e0a58ec1770705) (w 0x6dc11c4b1f80d6 0xd1405c83409643 0x2c96112851c9647 0x1522593c3af073d)) (q (w 0x142a33cc2ad0cf2 0x18ac20083f307da 0x100642886690cba 0xd1a594c1690dbd) (w 0x10441fa4b2b8b1a 0x2cbe15e82a2965b 0x247a32bc6570951 0x278a598c19d04be))))) (q (q (q (q (w 0x234c1ba4b3381ea 0x2cd605a819091a7 0x252a485c0f51215 0x7fc5484b378426) (w 0x2cee134823a9673 0x2cf60c7818d047d 0x2cfe1c7839107f9 0xdca469c2ef11a5)) (q (w 0x25625a0c35102ce 0x29c42784959825e 0xf241cf4a7189f2 0x13e25a1c3fd07f2) (w 0x7ac1414b4587c6 0x1662141c23305b2 0x93453e45d38ba6 0x2d1e2ee823294fb))) (q (q (w 0xb4a5a4c26f061d 0x1ab25a5c605119a 0x10b423c4b4d80d6 0x2636095898c969f) (w 0x2d4607c80f3116d 0x4125a9c42d14d1 0x5325aac005001a 0x8a42834b5196a2)) (q (w 0x2d661be8b578b1e 0x27025adc1ad101d 0x6ac11949c18762 0x279e42489e696bb) (w 0x1ad25afc4d10a31 0x1a625b0c7f500d6 0x1aa25b1c06b00f2 0x2d8e5b1871100ce)))) (q (q (q (w 0x1c5234ec4050d39 0x2d6c3c34b6580f2 0x2d9e06d843a96b7 0x1e7438881230ddd) (w 0x140628084f296d3 0x189a5b5c24d0f69 0x168e1d18a7b0b46 0x2db63da80790e15)) (q (w 0x10e4296c52d094d 0x2dbe1d1863510a2 0x2dc635b82670f85 0x209400780090c99) (w 0x98412d800896e7 0x98412d868e96eb 0x3c004872e96ef 0x4ac47a4b798f4a))) (q (q (w 0x63c0c6823891eb 0x2dee0d4800f0012 0x2de219ec33d0475 0x4b41a24b798026) (w 0x2dee0098b7a96fb 0x1c64004800f0c7d 0x163a5bfc7190026 0x4c3994b818aa2)) (q (w 0x7dc0ff80091707 0x3c5c14b858f76 0x11325c1c7bb0012 0x4a40a64b878852) (w 0x2b042b84b8981c2 0x2e2e22b87b69583 0x2e36094812d0e65 0x11e25c7c9b10689)))))) (q (q (q (q (q (w 0xe8c3db4b91817a 0xafc1a04b938f7a 0xd8c2818b80972b 0x2e661b18866972f) (w 0x13ca598c5051661 0x2e760fc8b9b8a06 0x8f25c7c1f7171d 0x2e860ef8b9f83b2)) (q (w 0x1fd25cac2b71729 0x12125d1c407081e 0x1ac3ce4ba5881e 0x2ea60b68ba4974f) (w 0x1a3a5d5c4ff0a35 0x2eb640e86b304ba 0x63a5d7c3eb08f1 0x4c44e68a531666))) (q (q (w 0xa8c1a14b3383fe 0x2ece59a814c9763 0x294a5d8c9411761 0xa8c1a44bb58262) (w 0x2ee62a5858e976f 0x4425ddc05f0111 0x39c01d8bbd818a 0x2f061ad837e977f)) (q (w 0x2f0e2c782010a0d 0xd025e2c2c3172a 0x6d411e4bc786c2 0x2f2e0e0823e9793) (w 0x172a5e6c20109f1 0x156c57f4bcf8056 0x2f4e22c8a5e97a3 0x267e006899f175d)))) (q (q (q (w 0x12325eac31b0705 0x2c8c2a082010ab6 0x2ee00a8b110176 0xb0c246c5070b1d) (w 0xd6c5e2837e9623 0x2f5e2398540978b 0x2f66231816d1479 0x8da5edc1c10479)) (q (w 0xac11e4bdd836a 0x99412f8b7e97bf 0x2f8e202848097c3 0x9345f2c4c30a19) (w 0x9c413b8b7e97cf 0x2fae1af837c97d3 0x163a5f6c96716c5 0x1c825f7c54f06c2))) (q (q (w 0x1c742a98bf18b02 0x15fa5f9cbef09fe 0x146428f858903be 0x160438e4bf589a6) (w 0x1c3c42488ab17ef 0x1c125fcc4d30e32 0x1c3c5f48be117da 0x2eac5fb47058e32)) (q (w 0x1c845fc8bf50e0a 0x2faa382c4d30aa6 0x9d45f54be18636 0x2fd65fb872097db) (w 0x1c165f9870516fd 0x154c5f9c5830e41 0x163a382c7050e12 0x105c1cf4bf789fe))))) (q (q (q (q (w 0x1ce622e873897f3 0x1b125fdc25b0475 0x1b3a5fec7af08ba 0x1b0a5ffc6c30aca) (w 0x1372600c79508ba 0x11743684c0387a6 0x116440b4c0588ae 0x1b3a603cc050dba)) (q (w 0x1af2604c7fb08c6 0xc1c1c14c0b88c6 0x4bc0c64c0d84c2 0x30244044c0f8256) (w 0x11643f44c11980e 0x159445b4c138d9a 0x204422c86d6982b 0x1b6c22c8814982f))) (q (q (w 0x96c1b3837c9833 0x15945c587c49837 0x7e411d4b8b8ab2 0x1c8c22b8712983b) (w 0x8ea60fc5590aca 0x156c3904c218406 0x78c0ee823c9847 0x26660a8899883bb)) (q (w 0x2cd2612c3a31445 0x309e1a1834503fe 0x2bba614c201144d 0x1e0a615c27504de) (w 0x17a616c791080a 0x283c383405380a6 0x30c62028482985f 0x30ce1a8816b1189)))) (q (q (q (w 0x30d607080e70e55 0x1a22248c3950921 0x126c34546898936 0xc0624d83008d17) (w 0x2c1a4e2c2291389 0xbc25e4b0782f2 0x30166028c08897b 0x30d2604c391073d)) (q (w 0x4c3474c3581d2 0x19e629486788d1f 0x28b261bc41116bd 0x6945984c3981ce) (w 0x2d4644f8b509663 0x2c9a5cbc1a3172d 0x68c5e24b27871e 0x2efe0cf8bbe978b))) (q (q (w 0x2eb24cfc12b133d 0x1c0834bad8fb6 0x6a434741038206 0x2ee14f80ba820f) (w 0x2efa347c00d1671 0x5bc5714b39800e 0x2efe111850695c7 0x30ee0bb81790205)) (q (w 0x2de255dc5371575 0xac0a547a58f4a 0x25964b2837e96f3 0xdf261ec3e31685) (w 0x12dc58c4c3f864e 0xd941be44b7805e 0x31064918b7b0606 0xdf2621c8510955))))))))) (q (q (q (q (q (q (q (q (w 0x311e5bd8c458606 0x12aa624c20d0475 0x6ac11e4c4b8746 0x310e2608c42989b) (w 0x313e24e849f0a35 0x1ba2628c0590b25 0x303c0a44c5382ca 0x315e1b28b7e98ab)) (q (w 0x81a62cc0e9028d 0x316e27984f100b2 0x2cf21bbc3770b1d 0x1faa62ec0f301f2) (w 0x2132204c6ad0812 0x130c41e4c5f87c6 0x130c41b4c61905e 0x4c59e4c639056))) (q (q (w 0x6a45ba8c65801e 0x199a5bac25b04c2 0x20a4004800f0026 0x141f3859298cf) (w 0x31ae23a84f098d3 0xd0a452c1f71149 0x1a6c1a14c6d8166 0xd6c0d1892718df)) (q (w 0x26fe13a89be98e3 0x8b2639c5511489 0xb6c1a0405d80ba 0x4c0c942db846e) (w 0x31d624d8009001e 0x63263bc295020d 0x8d41be4c798026 0x180211ac35b124e)))) (q (q (q (w 0x13042bf45c78b8e 0x222644483fc8c03 0x31ee18d826106f9 0x2b4263ecc010f09) (w 0x15ba568c4d907a6 0x2e441a14c7f8986 0xde411d4b918266 0xd6c1398b7e9903)) (q (w 0x320e1bf838306ba 0xd02642c3e914d1 0x2b1430b4c87853a 0x2c460d18b109913) (w 0xd740fe8c87172d 0x322e2a8848c990f 0x323664582291701 0x320a647c24f0d31))) (q (q (w 0xe8c3884c8382f2 0x2861d180a09923 0xbd422e80cf12b5 0x324e14782d492b7) (w 0x1afa64ac3610685 0x24369800f0026 0x2433e4c978da6 0x326640e8013001e)) (q (w 0x63a64dc1f71645 0x1cf264ec0130012 0x1fbc009800f0012 0x1fc40d68782993f) (w 0x1e742c287f29943 0x3296035873c9947 0x2c27f89c507ea 0xe4400a8011071e))))) (q (q (q (q (w 0x5400b858f0eca 0x3262653c00b0022 0xb2c654c7a50b0a 0x532152c2a50186) (w 0x2ecc09582cb0156 0x1c00680130256 0x1645a740ab854a 0x28fc098820b001a)) (q (w 0x2052055c17b0156 0x2aa152c58108fe 0x154c2ab85591482 0x127c27f85130afe) (w 0x24241bf8ca70b1e 0xdf41378279149e 0x26242c08c988157 0x3c0048b73031e))) (q (q (w 0x153c63a81a90026 0x293c05584a10a96 0x1e92055c37d04de 0x2dcc1af8a4f8b06) (w 0xd7c1b38a4e9767 0x19c3824ca786ca 0xd942a98bb29957 0x32aa5d9c0ab06ce)) (q (w 0x1abc3ad846f11ea 0x15fc13c837904d2 0xe74250849d189e 0xd9c2ab8bb30026) (w 0x20d2237c0ab06ca 0x1eb23adc5850b06 0x1d6e3ad87a90b02 0x134c2a98bab06be)))) (q (q (q (w 0x2ae23782750156 0x1cba237cba70d41 0x1e925d3c64d0b06 0x63c65383410b0a) (w 0x2464c81a916e6 0x141400781070026 0xc6c18a849f09fe 0x146a5d9c5530156)) (q (w 0x15e42bb8bb306ee 0xd7c2c740ab8156 0x15e605e8bae86ef 0x1fda02ec20f00b9) (w 0x1ea25d9c6b700d6 0x20ba653c5830b02 0x1b3a655c7a70b06 0x27ba656c0db0196))) (q (q (w 0x2446349ef835a 0x5a657c00f0026 0x1a52658c65102d2 0x3122659c16902ca) (w 0x3343c24c49800a 0x5a656ccad0d86 0x20346574cb5801e 0x4c0048648995f)) (q (w 0xdfa65bc819001e 0x4c5b94cb986ca 0x1e540d6883096e7 0x32f603387229977) (w 0x105428f4cbf8d72 0x1e7c06d877a9983 0xb5a661c55d0abe 0x13459b4cc581b6)))))) (q (q (q (q (q (w 0x48c4cc4b378466 0x33260bb8380998f 0x12a2665c2011365 0x333e2b78ccd8a4a) (w 0x1faa5cdc1fd1735 0x2d343f54cd180f2 0x196e32d84a8969b 0x1faa669c1eb0465)) (q (w 0x9341b94b6596ca 0x335e073814c99ab 0x3366177815906e1 0x27466dc28d05b1) (w 0x394077818e813b 0x17be2f7867a99bb 0x21064eb88410f81 0xe0213ec1df04f9))) (q (q (w 0xc7c64f4cdf84ce 0x268453e4ce1862e 0x9b41c04ce385de 0x244e27f891299cb) (w 0x1c4a673c23b0235 0x1da4674c6ab00ce 0x33b61ff8a6a99d7 0x19ea026c04d03e9)) (q (w 0x1341194cef958a 0x97413185ea809b 0x33ce0d585ca99e3 0x33d617982eb0b41) (w 0x1fa267bc1bf0b95 0xffc2028cf994d6 0x33f65e488b699f7 0x17aa67fc3e507f1)))) (q (q (q (w 0x8ea680c26504be 0x57c3fd4d038482 0x25f6243897c9a0b 0x8ec5ef8055116d) (w 0x19b43554d078166 0x9041348267100a 0x342618c85ea8cdb 0x1bc2685c1b70479)) (q (w 0x154c4734d0d82ae 0xbbc4d08cd89a1f 0x26863c286cf195a 0x242266cc0d70b21) (w 0x2eaa15cc2b9056e 0x22ec2404d11899a 0x34562c288029a27 0x130c49e4d1789fe))) (q (q (w 0x130c68588009a33 0x33ec68c850a9a17 0x182c2c2892b1006 0x148c40488e706e2) (w 0x140c68a4d198f6e 0x32262058c889a37 0x345268ec26b02fd 0x347e227887519f6)) (q (w 0x3486261855b1001 0x12420684330c25 0x102c47e80d101ae 0x1f2c3fd8a2b117e) (w 0x18142de873f0ffa 0x16e409181390276 0x20141a883730c0e 0x1edc3c28d1d0273))))) (q (q (q (q (w 0x9043cf87130de2 0x4ec03f8c328867 0xd441b986070b72 0x9043cf81230ff6) (w 0x1fe389826b0d56 0x28ac0638d1f0229 0x22ec30285bd0ff6 0x20141a883730c1a)) (q (w 0xda415f82c500fe 0x1bc42198241044a 0x1fe3cf87b70e26 0x17ac2a68d170b1d) (w 0x1fc09c825f04ca 0x1bc43db87850482 0xda203fc79f0e26 0x2a741cf41399362))) (q (q (w 0x1ffc2dcc58d0867 0x154c68c46078f9a 0x33ec240461389f6 0x161430688031176) (w 0x345e2a588e706e2 0x4ea68cccfb1865 0x35c2dd85910092 0x1204461864b01a2)) (q (w 0x95c129859919f6 0x1cfc3fe87cb1a32 0x3454153812306a2 0x1bc43fd81390f0a) (w 0x20143cf87130f6e 0x10ca024c07f0c0e 0x161440180d789fe 0x163a09cc7cd0ffe)))) (q (q (q (w 0x1bc41a887fb0c26 0xd443fd8d170f6e 0x4e440287b70de2 0x12603f879f0092) (w 0x26842de83330281 0x1c4c65683710c0a 0x1fe3c286cf05de 0x5042df832b0d95)) (q (w 0xbbc03f832f0273 0x1b3c3898cad0f0a 0x1263cf87b70092 0x201a03fc0410121) (w 0x184e3cf86078b06 0x154c30340498092 0x1c4c68280488d97 0x341c0a440498f6e))) (q (q (w 0x154c40449a18296 0x2a6c25984da9a0b 0x101c28c87e907f6 0x1ffc3fd8c3307fe) (w 0x160c17889528967 0x1204325860f06e2 0x14741ff87fb02d6 0x5cc4d04d078de2)) (q (w 0x22ec240840f0d56 0x2b8c1b886cf0c1a 0x26863db880911ce 0x257268bc58312a1) (w 0x12f427f823f00b2 0x345c3cf87b70966 0x101c3f483fb07f2 0xffc13582650d56))))))) (q (q (q (q (q (q (w 0x1e7c37887fb1866 0xfe2259c2410f6e 0x345c60844218842 0x1aac3f4842102e6) (w 0x12cc402840f080a 0x1fec6198acb07fe 0x1edc3cf86f10092 0x12d458c44218482)) (q (w 0x141411e851f1892 0x120468383ff09fe 0xdc4402860d1176 0x1e143fd816b1342) (w 0x1e7c37883510092 0x345c47384210f6e 0x106c1fc40498f3e 0x24fa259c84d0843))) (q (q (w 0x24ac336893f8b06 0x1bc40b484810c8a 0x99c35587fb081e 0x1e7c4048269100a) (w 0x344c338466d8092 0x346c2f549a18ff6 0x31262c1893c9633 0x1212582c1751609)) (q (w 0x1ffc2194d07880a 0x1f43554d198f9a 0x32b42dd8b070276 0x120446185110c96) (w 0x24f467d84c31342 0x48c2c285831006 0x201440487fb1a1a 0x16342f586f11a32)))) (q (q (q (w 0x1e7c1a5836506ce 0x1bc203ec0490cda 0x11fc32585c5198e 0x1fec3c286cf1822) (w 0x1ffc28284328277 0x34842b745bb8f9a 0x163c43285430aa2 0x2c6420784810c86)) (q (w 0x17ac35585bb100a 0x4ec189831902f2 0x1f41c0837d05ce 0x19b4024879f1a1a) (w 0x201203ec8090ff6 0x15cc2608a1d1a16 0x59423f864310ca 0x2c143678c1105ea))) (q (q (w 0xd9c2c685eb0de2 0x4ee40487fb06ca 0x16ee3cf8bab1a29 0x16ec40284c3127d) (w 0x190c43285730982 0x5d44de8c1108fe 0x1c4c09d8381029e 0x1e143cf87fb00fa)) (q (w 0x12633688090092 0x12203ec553100d 0x17aa024c79f1a2e 0x1e43f4413b86ce) (w 0x16bc00f80de8b77 0xb5c144828d15d2 0xe7a2d7c1ad05a6 0x19c355466d9252))))) (q (q (q (q (w 0x24fe13c8cc09253 0x166424481d50951 0x1cc2cf85910caa 0x26860d6823300da) (w 0x12a250ec0d119b1 0x39c3674ae98912 0x4bc16b88b705ea 0x52c0a480c70166)) (q (w 0x330618a837e9633 0xcc44d082430465 0x21444508289051a 0x160c302886d119a) (w 0x6b40af83710b0a 0x8cc57185ae9343 0x6b4302886d119a 0x1cfc3fd87cb1342))) (q (q (w 0x5ac37845af8ffa 0xcc445049a186e2 0x268430285af119a 0x1edc3fd880911ce) (w 0x16722d7c785035a 0x1b2c2d749a1803e 0x16be3cf80490ed2 0x16be2d78c490f3d)) (q (w 0x6b45f389eb1141 0x16bc1a886f093d7 0x1c4a2d7c7b70f3e 0x17ac3788123160a) (w 0x1c4a582c36506ce 0x474063813f029a 0x4ee1b2813a9893 0x1ffc12280d71009)))) (q (q (q (w 0x2c62663c2410f9a 0x19438986ab02ee 0x13fc48f406580da 0x25240e68249100a) (w 0x7c1208cc700ca 0x1ffc3fe87cb0466 0x6b425188090e7e 0x201413a8baa803f)) (q (w 0x1d1a0e6c4c10986 0x12a42558489004a 0x17ac27f888e8e8f 0x130c0e688050276) (w 0x184433b85488277 0x15bc2b9848908be 0x9bc5d541cd8952 0x1304261813b100a))) (q (q (w 0x219432c81cc8277 0x6b400f82d68c23 0x220c33f81cc803f 0x178400f85f7119a) (w 0x6b440188090c22 0x26f458c401f8512 0x252403986118e26 0x1f2c1198065198e)) (q (w 0x2024179873f0ffa 0x8c032859c8cef 0x12a425584890ca6 0x1f2c33b85e10cb2) (w 0x7c14681ad0e7e 0x200c403813b0662 0x1fec2d785850b06 0x20243cf80490ed2)))))) (q (q (q (q (q (w 0x331c2e646778f0a 0x178c44182330952 0x7c17986770bee 0x1cfc3fe82890662) (w 0x1da43c281ad0ff6 0x160c403813b0092 0x20243cf85851006 0x3324355401f8b5e)) (q (w 0x2c1403587130513 0x8c12083a915ce 0x1cfc3e583370466 0x51c23b84f88b9b) (w 0xa84389854102ea 0x31c3a3809501a2 0x201c401873f0f96 0x1e140d684a9090e))) (q (q (w 0x167233bc0490ed2 0xcd433b80230152 0x108c2e681eb03e2 0x194c32a861b0c62) (w 0x304422f82a7056a 0x734244854308c2 0x12a4255856f0ae6 0x178c44185fd0cfe)) (q (w 0xb4c2fb85f3119a 0x6b43fd873f0f96 0x4ec02487690f0a 0x16144018583100e) (w 0x7c2d788090f3e 0xb6462483368153 0x12a432f85fb0b52 0x331c67a86550912)))) (q (q (q (w 0x200c39f87fd0466 0x16c406f42b5835a 0x12243a38653024e 0x12a4255809d004a) (w 0x230432c833705b2 0xad42ef85e10bfa 0xbd40d6873f0f96 0xb6450e8610804b)) (q (w 0x1224254865f0bf6 0x7b467a85990caa 0xbac179802503e2 0x6b409d801f0152) (w 0x1e1439f87fd0f96 0x20242d780490ed2 0x160c40385851006 0x1e7c2c1893d0f3e))) (q (q (w 0x1cc036859c803f 0x1e7c365801e804b 0x137c09d8ae8803f 0x5d40a5409d8a46) (w 0x2a606380d10e26 0x73206fc3530de1 0x2334441867f0ede 0x26820e6c2d30bee)) (q (w 0x17ec16c80650152 0x65c32a809d0cbe 0xbac1798cf50d9e 0x4ec06f81cd05ea) (w 0x1cfc3fe87cb035a 0x24f440388030f0a 0x16bc3fd80490ed2 0x160c2c2801f0656))))) (q (q (q (q (w 0x160c4038d050f3e 0x13fc28e401f8f3e 0x19665687128093 0x29ba04ec06b0d55) (w 0x9c42f540a9829e 0xafc2c740df84ee 0x160c4aa413b8586 0x7c16681cd8f3e)) (q (w 0x7c607188b683db 0x152215ac4171391 0xcd62b785730862 0xcde26584170a3d) (w 0xdc21a9c54d0bd5 0xbc4372442385e2 0x117e39b82928863 0x1c2a230c24b1309))) (q (q (w 0x237c66244cb80ce 0x9744a245a994aa 0x16c61ff808c8b5f 0xdd40d589310235) (w 0xe1c1c5843e8b9b 0x17ce100811a8bbf 0x6ac118823d0235 0x28c22f42318482)) (q (w 0x9541ba40a38312 0x36c5198a5488bf 0xd662e383588bfb 0x25d22e3c0790235) (w 0x2e3c08d46118746 0x1b2e31a8b668cef 0x1ad239bc0670d69 0x1d1e5d186a9080a)))) (q (q (q (w 0x1ada3b7c4571425 0x1a43fb48df80d2 0x17c62f882d49263 0x1fe24c2c0790fed) (w 0x19c35c49a180f2 0xbbc06789a295cf 0x2c1613b851e95d3 0x1fd258ccadf0e0d)) (q (w 0x2a643614ba380f2 0x27643634a9992c2 0x33c35e49d992c2 0x1402624c437195a) (w 0x2794351450183fa 0x331e03586b693cb 0x327266cc0790e41 0x45a64ec1a9001e))) (q (q (w 0x32ba682c03f063e 0x65a685c36306c2 0xdcc17e82f906ae 0x28a686c24d1126) (w 0x150c5604d15855a 0x1fcc2c087f69a2f 0x31be63783409a33 0x2dca68dc0791a31)) (q (w 0x34762c08b73904a 0x347e35c82f10d3d 0x34861b983710496 0xfaa691c0790e3d) (w 0x20e2692c05909da 0x34a64198d278b02 0x2942695c07917e9 0xfa427a4a51849a)))))))) (q (q (q (q (q (q (q (w 0x34be01b808c9a5b 0x2072698c0790e79 0x1e45bf4d338b02 0x34de2c0867c9a6b) (w 0x16044194d398c9a 0x29443238be29a77 0x2f8c3238a349a7b 0x35061268b6c9a7f)) (q (w 0x1dc6202877117c5 0x350e5f188bd1125 0x1c226a2c045022d 0x35263ce8d4780f2) (w 0x352e22b82f11561 0x46a6a6c0790f39 0x12542b64d479a8e 0x234466244998932))) (q (q (w 0x353e0af837511a3 0x32526a8c3ff1185 0x1cf26a9c00f18ee 0x20826aac1350266) (w 0x4c65a4d57989e 0xd2c1164cb58012 0x35662c187f6845b 0x2c0088015174d)) (q (w 0x356e45d847e974f 0x1a5a6aec2ab0145 0x18fa6afc16b02e2 0x24ec4504d6181c6) (w 0x243431a80a09277 0x312e0d68c4a8143 0x358e17884570ae5 0xd0a6b2c3a30959)))) (q (q (q (w 0x10c437f4d678532 0x1e0c17887f88863 0x2bbc1788c669ad3 0x35b622b8ab09ad7) (w 0x3c00480130ca1 0x35c60b58ab09adf 0x3c00480130c9d 0x35d60b586ee9ae7)) (q (w 0xe54008839114e1 0x35e60ab86e89aef 0x35ee3df85810f85 0x32726bec5830f2d) (w 0x55c3734d7f843a 0x360e2c088029b03 0xd9c6394d85900e 0x362603c871a9b0f))) (q (q (w 0x362e40885811029 0x363641980ab106d 0x1e9c3d58c7f0f5d 0xd9c1b28c749b1f) (w 0xd9c1b28ca89b23 0x1ebc2c288369b27 0x1c742c287089b2b 0x55c0ae86969b2f)) (q (w 0x68c1b2848c9b33 0x348e69187f49b37 0x1e72647cc8f0e3d 0x16143c74d479a8e) (w 0xd945854d9d8ef6 0x20442c287a09617 0x67c0d1827e9b3f 0x2aa60bc8aa89b43))))) (q (q (q (q (w 0x2ca66cc8b290d31 0x316a6ccc1571455 0x54c3794da3893e 0xe441f4819882a7) (w 0x1c8c22b87729b4b 0x323c38f86990e26 0x68c2a6848c9b4f 0x36ae1ae8ce49b53)) (q (w 0x36b60af815b0d8d 0x36be0af816f0d79 0x1aea6d8c0670d29 0x1b7a6d9c15b02ae) (w 0x36ce6d986bd02ca 0x5ea6dac4ff15a9 0x36de1bf837d04f2 0x35ca6dcc64108fd))) (q (q (w 0x19045044d739042 0x1e743778d990b7a 0x20b26ccc0cd00f2 0x118c3fc4dbb8746) (w 0x2fcc3844dbd8d9a 0x370623187ae9b7f 0x2b226e1c26d1991 0x1abc65a4dc5993a)) (q (w 0x1aec0b68696996b 0x5946b746979966 0xd9c6e14cb3992e 0x371e26187bc9b87) (w 0x217a6e0cdc10d89 0x11fc2408dbd080a 0x19be183866e90bf 0x372636681650ddd)))) (q (q (q (w 0x372e36c81650df5 0x32cc64b81650de9 0x1fd45d487f09967 0x373636687f90d52) (w 0x1fc26e7c0790f69 0x160c6a64dd180f2 0x16143d54d4d930a 0x9b40bd4dd39066)) (q (w 0x361a6eac37f06fa 0x13fc62d4d878346 0x158c6c3897718b7 0x36660ad8d989baf) (w 0xf8c6eccc6914e1 0x8bc2b1868b0eb6 0x157c6cc8ddb886e 0x32741818db69b33))) (q (q (w 0x2ac6c38c770682 0x2c6a6dbc35f11e6 0x28543eb85bf0a4e 0x1fe463b8343023a) (w 0x15641af88f3172e 0x158c03c87f10fea 0x157c4c2845902b6 0x36642af8db71a36)) (q (w 0x21c5354a158216 0x31141bf827f1a37 0x2e5c27c8c9d0606 0x23cc1f185590d16) (w 0x31c46454ddd86be 0x377e1af88f318ee 0x2e0416e8bbf0681 0x15646ef81a31baa)))))) (q (q (q (q (q (w 0x8bc6db8a151bba 0x36642af835f0216 0x1e9c2c2882a85bb 0x157c6ed8d4c942b) (w 0x3666139817a9a9b 0x35341af8beb06fe 0xb7608582dd060e 0x2a1a6a6c11d1185)) (q (w 0xffc4644a878b8a 0x37561fd8b629193 0x376e3fb84070d6d 0x37862b285591011) (w 0x13e2638c29518e1 0x150c5224de3840a 0x6a40048c789bcb 0xc1c5f64c79801e))) (q (q (w 0x1d6a6dbcdb71bcf 0x1a2c6c38db718b6 0x2ac085822f0abe 0x37ae2318de09bd3) (w 0x221a53ac36714e9 0x154453a4ded8722 0x37c65278b729bdf 0x157c16e85650c25)) (q (w 0xb342b281cc9be7 0xb742b285ba839b 0x1aac1398ddc9beb 0x8bc5f582410ee6) (w 0xc1c2f54df7900a 0x36145cb8df70606 0x378440088050986 0x37ac2b185650ab2)))) (q (q (q (w 0x37a46f9855f1bea 0x2fca16ec15b05ba 0xb745cbc7090abe 0x120c5b7864097e7) (w 0x37743888b6f880a 0x9cc6ef85650e26 0x130c3b9869904da 0x2fac12085590e46)) (q (w 0xd7c1bf814f0e42 0x2fcc2af8db70e3e 0x158c38d822f0216 0x36de16e8c1f05ba) (w 0x321c38e855f17e1 0xc0c185830716fe 0xb7616e8bf31b6e 0xff25f8c22904fd))) (q (q (w 0xf8c5b14bf39bda 0x103c12785109b6f 0x15946ec4ddf8986 0x1ae26ecc56307c6) (w 0x1dca6f0c7f900d2 0x160c6a44de9849e 0x25dc1178dd9130a 0x157c3ad855f0ac6)) (q (w 0x115c4944985972e 0x37ae0c784f89bb3 0x31aa6b7c6f51add 0x32746388ded89fe) (w 0x2d2463b8ac90686 0x2e025a4c35f11e6 0x2d246d08bf10ab2 0x8bc2af856312ee))))) (q (q (q (q (w 0x37ce4c2835f17d6 0x120a6dbcdb709f1 0x143c33888bb1bb2 0x13b45b187371096) (w 0x323427d8ae71b6e 0x25dc2b285591702 0x67c13a855f0ac6 0x53c5f582411be6)) (q (w 0x19c64c2835f06fe 0x31c403c8ddd0d99 0x9b41398c970abe 0xdfc338817904f2) (w 0xd7c16e822f17d6 0x160436d4671930a 0x321c36b855f0e6f 0xc241858307192e))) (q (q (w 0x261416e86710606 0x19c61848c828617 0x158c13a89771691 0x15946d3484b97d6) (w 0x1c6c2ac87230986 0x2ca4425871f0ac6 0x1af4184855f0ce2 0x8bc16e89850616)) (q (w 0x1b6422c880485bb 0x19c660b88028617 0x212e36284590f3d 0x1fe24c2c997040d) (w 0x17a4cbc6b900d6 0xb2448d422b8456 0x2106117884095cf 0x2c425a4c2cd1891)))) (q (q (q (w 0xd7c6c94b11857e 0x31260558d86982f 0x31b2641c1a31bdd 0x313c48f4c6d816a) (w 0x31ce0d18c72923f 0xd120c4c1891291 0x5d4459494988ea 0x8d618182349167)) (q (w 0x41a336cc4f0cd9 0x249c2798341093e 0x3e4079818e990f 0x2eba6c9c14d1b0f) (w 0x4c444f4da7885a 0xd0c171814c9b6f 0xb7409882dd06be 0x37761118c9c9bb3))) (q (q (w 0x32326e2c1071b89 0x130c3b94def9b42 0x1a846fac24f1be7 0x37de3d587a70f5e) (w 0x20e441e8ddf105d 0x19142c1892b0d6e 0x375c2b18df708fe 0x37643ad8dd7845e)) (q (w 0x5d46088177029e 0x37643ad4df785ba 0x37ee0d3839e9bf3 0x51a6feca6f1821) (w 0x1a5c47180e91236 0xd941c1827303c2 0x9cc6eb48e386fe 0x37646fc8c831be2))))))) (q (q (q (q (q (q (w 0xd9416e8dfd0706 0x32ca6ebcdf706fe 0xd946eb88e314de 0x320c6fb82dd06fe) (w 0xc0c6f842dd9bf2 0x320c16e88e3860e 0x311216ecdd91bf2 0xb72537c3651b42)) (q (w 0x87410542dd8ab2 0x37661818cb89baf 0xb762b2855f05b9 0x3cc1718add118d) (w 0x1e82079c14301f2 0x379c6574df78b06 0x31c61af8c7318e2 0x28fc21684ed08f1))) (q (q (w 0x3cc172829b0262 0x2fac6f78bf103ae 0x2e0427d886b05ce 0x5d4603881706be) (w 0x5dc41f8a6f0ff6 0x37dc2b1881310b2 0xa5450c40f3902a 0xd7c63884ff1702)) (q (w 0x8bc40a80f31bee 0x1c6a079c55f05ba 0x160c384483f9922 0x3cc16e871490d7) (w 0x29be16e8d8a81e7 0x3cc03c8c3d0fd5 0xb743e8880d14de 0x29be2c186a081e7)))) (q (q (q (w 0x160c3624c718d6e 0x1b126c5c6db1923 0x3ca6f3c6d70b0a 0x2f02079c5590abe) (w 0x2ff43cf4def8606 0x37e66fb881497fb 0x3cc1bf835f05ba 0x377463b8ac89bfb)) (q (w 0x23cc5c08c8d0a06 0x37f418383811bf2 0x37fe0798dd905ba 0x37fc1af83671be1) (w 0x3cc6ec8dfd060e 0x215c16e8cae9bfb 0x3cc6fe8dd90cde 0x177c3e540f38ab2))) (q (q (w 0x200c22e86d68cdf 0x3ce2af80f29bfb 0x240a6ffc2610235 0xa6c0c849038366) (w 0x380e07682e49c03 0x1e82643c201190d 0x1b523cfc79f08ae 0x2c6a702c80108ba)) (q (w 0x54c38a4b1b88ae 0x46a0a9cb290d5a 0x54437940f381e6 0x20b412786b082a3) (w 0x307612d8c1c9c0f 0x3ca704c0690e41 0x377416d40f38aca 0x2fac62283071702))))) (q (q (q (q (w 0x31161af88f305b7 0x325411a814305c9 0x96c1308c8d18ee 0xd7c4798c4506f6) (w 0x3116133817a8287 0x199c00b84571be5 0x22dc480864f0c92 0x53c1178c4501da)) (q (w 0x7fc13382410286 0x8d417280b3124e 0x31dc6468c9506f6 0x23cc079826104b6) (w 0xd7c47982db06be 0x984481414381e6 0x8d61af8c83190e 0x50c1c08def1919))) (q (q (w 0x25dc11a835f0aca 0x2cc4623414381e6 0x50a11ac9bf04d2 0x23cc07982350abe) (w 0x8d63ad814386be 0x23216dc5851021 0x37cc3d349018086 0x1dca481c7af0f56)) (q (w 0x240c2c1883918c2 0xd944918df09207 0x240c120892386fa 0x3044481cc1b18e2) (w 0x3cc0a7817702ea 0x249e0a18df90286 0x37641c182611be1 0x3cc60d8143124e)))) (q (q (q (w 0x2e9435749278abe 0x319c5bd8cb7195e 0x8d46418c971ae6 0xc2418182e701e6) (w 0xdec0bb814f060e 0x2dca4dfc55f124e 0x23943d285830abe 0x249c1818307137e)) (q (w 0x32ba181c0f30286 0xc1e2f58c6708ae 0x248a3d2c5830f4d 0x8d4641817b04ce) (w 0x238c0a180f30606 0x8d611a8c830286 0x20e4181c5830f55 0x3cc4818df891c7))) (q (q (w 0x53c11a81790612 0x115c40942358286 0x1eba184c83b100a 0x248e41e89038b06) (w 0x248c22b86070f3d 0x50c11a86079bf2 0xe8c2028a22846b 0x26fe3d0879d124f)) (q (w 0x16143f989271021 0x1e7c3d74927937e 0x311603486a0937f 0x2ff46ca85851bf9) (w 0x8d62af823497fb 0x37c2623c2610705 0x3cc4728c0d0286 0x15942af82351bb2)))))) (q (q (q (q (q (w 0x2cc46278c408287 0x3ce0a180f304d2 0x3ca0a1c36719c9 0x7dc64e40f38ac6) (w 0x303617f8752846b 0x1924399864f0d7e 0x36b46d7870a9883 0x71e0ed81c6990f)) (q (w 0x32360a78943190d 0x15ca64bcd410465 0x183c43288931b8e 0x3396241864b0c86) (w 0x35063cb816f0d89 0x23da6d7c05907f1 0x5ac37d4dd982e6 0x382e1f185929bdf))) (q (q (w 0x38361a283631aa5 0x1efa707cb3f1679 0x2d4c1f48e118b02 0x3842709c55f0f86) (w 0x104c1fb4e15840a 0xf9423c8447073e 0x27d64fa84f49c2f 0x16043df8e1507d2)) (q (w 0x4d4399855f0f86 0xf8c4c94e198e66 0x4cc37083431c37 0x15943db8b6f0f6a) (w 0x1f0c70c800d0536 0x1ef4261855f12ee 0x52270cc6c708c6 0x38640a78c87171a)))) (q (q (q (w 0x38c70987329c33 0x31a47084e1381e2 0x130c3db8b6f0f6a 0x45a708c7c30f7a) (w 0xc3401f846711e2 0x384470a83451c1a 0x384c3d987bb0e66 0x1ef42618de90d46)) (q (w 0x386c3da4e118f86 0x1b841a187b716de 0x3844006829b0aca 0x130c2af87c312ee) (w 0x1cca708c7bd0236 0x384670881350266 0x354e70681fb1aa5 0x1c2a5c5cb8b1c21))) (q (q (w 0x53c62c8d799af2 0x2e365c68d789c1b 0x3cc70c8b8b1c1a 0x37a417f86949717) (w 0x213e42784c30ea6 0x1b34706c0111c2d 0xbfc36986bd00f2 0x38343f84e118ea6)) (q (w 0x384440c871b00f2 0x160436b4819909e 0x384612688fc909f 0xd2c1a28205109d) (w 0x1d4c17f86db1c22 0x160452e882a909f 0x33941ff84050fe2 0x213c36a882f05fe))))) (q (q (q (q (w 0x2e2c08d80f30abe 0x33961a588fc909f 0x213c620829b0686 0x46c5c5824d01e6) (w 0x4d40998c40909f 0x213e08d80f3109e 0x3832620c4631b61 0x310403c8dbd0da6)) (q (w 0x118c5ff4c418d7a 0x213e166884f08ae 0x2ffe0b5816f0d75 0x28ba427cb8b109e) (w 0x15945a94db18746 0xd12709c00d00b2 0x9342af8e1319ca 0x63a709c11b1716))) (q (q (w 0x38561a283430536 0x93470989cd19ca 0x4d4672c11b1716 0x1cf47058d369c27) (w 0x30542b2864d16de 0x4cc32484c30abe 0x20925b7cce51c26 0xfa46c24ce59a66)) (q (w 0x157c2b2800d16a6 0x7c2699cb6f08ae 0x21b45ae41f181e2 0xdcc186860505ca) (w 0xd2c1b181eb193a 0x38541a48c950ffe 0x305400a829b0aca 0x2e2c1268d3303e2)))) (q (q (q (w 0x2dbc22b884f0236 0x4d40998c1483e3 0x7c65b7845703e2 0x53c4278c590dbd) (w 0x2e2c0f8815f02d6 0x2d7609686de909f 0x19425b7c0e91ac1 0x2d7436f8c158252)) (q (w 0x7c40b5815f109e 0x81469d41f19716 0xd141a58ae2909f 0x1b642af8839109e) (w 0x213e0f880f30f82 0x2d765a983e51745 0x3c4074855f0e3e 0x2d725c5c00d0236))) (q (q (w 0x46c2af8565001a 0x213c5c5814d0e3e 0x2d1c1b9484f83e2 0xe8c2d88a2e968f) (w 0x264c1ee83e30fea 0x71c02f8b4713ae 0xb9434581ab1476 0x2b8c36c830d01c6)) (q (w 0xd2c1b181eb193a 0xd2464a88050612 0xa6c2b28e150dc2 0x46c427864f002a) (w 0x20b441080f30f82 0x4cc32741c783e2 0x71c4ebc135109f 0x7c43e08def03e2)))))))))) (q (q (q (q (q (w 0x2e4c51141c781e6 0x1efc63487b5080a 0x7b406387970b0a 0x2b2c35d41f181fa) (w 0x9343a982ff0d8a 0x1e9c56586f69477 0x30440f8824d1476 0x71c08d80f301fa)) (q (w 0x1a8c7068b6c83e3 0x1b1c26184631bd2 0x310251dc7bb0f7a 0x40451d881908c6) (w 0x3408d80f303e2 0x11e420e8a5a8203 0x285422b892683e3 0x115c0f883e907ca))) (q (q (w 0x31c08080f103da 0xabc28840f1838e 0x15746348b6c8203 0x16142c187bf0f86) (w 0x2a3c0f642af8f2e 0x10741d089df08fe 0x297423c83f70eb6 0x2b2c377481987ca)) (q (w 0xffc20288190f3a 0x2066261824d0202 0x73251dcd590f39 0x46c40c8a8f88ae) (w 0x2b2e48a88fc9033 0xabc40c8a8f049a 0x46c07980f1029a 0x16143df40f1838e)))) (q (q (q (w 0x20665248d78855f 0x5ac0af81490dbd 0x3cc078814f1032 0x3cc4b9873281e3) (w 0x1efc54987c29033 0x20645b685850b06 0x3cc39987970236 0x29c240cc0f1038e)) (q (w 0x25dc3ad8a9387c6 0x157c3fb4b5d8abe 0x2d745c5c79d0b06 0x130c1268101080a) (w 0x2e8e547811b16bb 0x71c5d18a8f1595 0x46c40c824d01e2 0x18fc5b781469747))) (q (q (w 0x1dd436f4b6f8d7e 0x5ac0af816f16de 0x3c440c8ba3029e 0x160c2af87c281e3) (w 0x59436347758f2e 0x53c0a586e901d2 0x10141fc8b8a9033 0x934261810107fe)) (q (w 0x46c0e3877500ae 0x93456580f101e6 0x3cc08d81c70eea 0x2b2a078c1c7151e) (w 0x2a3c08d824d16ba 0x3cc0e3877501e2 0x52c07486ba81e3 0x5ac0af816f0dbe))))) (q (q (q (q (w 0x3cc3ba80f1029e 0x157c41c40f1838e 0x71c565c7ab0b06 0x34745d640f181e2) (w 0x172c11b807b04c6 0xd841b182df0302 0x7fc2af8c270692 0x28520e3c00d0022)) (q (w 0x7c41f483e5124e 0x3a460881c703da 0x53444f8149018e 0x354a074c0f101e6) (w 0x172c27981b3093e 0x26cc6a941c783fe 0x25dc0e38ce516bb 0x2dbe0ff8349053a))) (q (q (w 0xdd41598cef0669 0x249a5c5c56f06e2 0x249e0f883e907ca 0x94c2548a6117c9) (w 0x16642ea8655035e 0x16542cf82fd05f2 0x126443b85730b22 0x24ac4328845108e)) (q (w 0x1904322864310a2 0x249c06c80d30986 0xb340e6847f008e 0x157c4174047845e) (w 0x7363d38583035f 0x11e3ba8b97008e 0x11a24cc2031409 0x3cc0748b6f151e)))) (q (q (w 0x27b43f8404781e2 0x1d6a074c3ff080a 0x195c28645d58abe 0x13d427c84fb090e) (w 0x8fc12081ab0baa 0x15402b84c30476 0x195e0788047026a 0x13ec48a82410e69)) (w 0x285407484f50476 0x15409a86570f7a 0x3c4079804700ae 0x8f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,117660227911766),(18,14942159963120948469778),(25,693282995252667918627511648273),(35,41210936217145000017240463316699848736),(36,132506923434160),(38,747805852612901954708832616486),(41,13624508557),(46,4787228079226556281432398797865098),(50,7896026205551489368087),(62,136903559888982),(63,7674750854956036858001),(78,963849490866495535),(80,68623707732133345900019043124610875426),(81,282270278373146871828672757766),(84,100615985504289),(85,16712081601),(93,9003105586046356021395),(107,1085496718114963632),(111,8892294512816187121750),(120,614090803521052022405155725409),(121,16644579511),(128,34155991763778153507848224),(129,963870386419859607),(131,1026919683100868776),(140,7969822201140747640968),(141,1425454),(155,107214867251355),(156,151046518514938761147261861910),(157,15839207605),(161,106114483224721),(162,716157013416132753),(168,52778772979737),(169,10604380193),(193,80273610948643),(196,2028404386284037923462673126735878),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(203,14905419600110310195234),(204,873791246241448070),(205,873797843311214726),(212,107214464712872),(215,126456119050342),(216,10847144907794660253702),(225,819750800968704134),(226,1035927981531660455),(227,71032730672954528108855435),(228,1035927981128999046),(229,1035927981531652230),(230,126456320942182),(232,289712427268365146958739079202),(238,15637799081),(246,14362820694),(248,61056435924611024069853206),(249,2170465435547780508135207559380998),(250,10994736881380184383498),(259,837765199746654346),(260,1053944579064430763),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(277,15905955978),(278,8707655931444491026493),(280,401447),(282,8412557569709665771688),(318,8855301948225745174700),(320,1080969475564880016),(321,6288294749438710112992674367979542),(324,64684652639368610373615632),(329,11289920815357093109778),(336,837769598330101906),(337,1089971177462849682),(338,1585400116922744864),(343,128655745876027),(346,1085497268072161425),(348,1085473625216540847),(365,15704260667),(366,106115153797167),(384,1859799),(385,131953878524016),(387,9150548929847785488473),(388,1117024663345430617),(389,8855401009271242760281),(391,869297544769175725),(401,1116998273120780440),(403,1116994424628682904),(410,113652751966364216383176756),(411,1085494517279621265),(414,851283145722814619),(425,9039999088486419595350),(428,247606446115881701997610811420),(443,134156257861819),(460,122408203798455938494070850),(466,12618036865563303231567),(467,1540347076943732806),(468,12027664488512367419398),(469,12027736546106405347334),(475,127008023109834),(476,7933032294136094572679),(478,963883583378350214),(479,1035945575462789254),(480,1035945575865442438),(490,1085496718115152066),(496,1486246156249423882),(501,128656686538890),(512,13245271208861257801798),(516,927820695659610193),(528,1080977723580022928),(529,11806461178467179749408),(530,1522279351851835410),(534,133055269986450),(536,1116992767508553756),(537,1085497267870777520),(559,11806208971938969419793),(560,96718529974000387191210001),(562,129207783759947),(563,1026940026482081945),(567,927843787483856943),(578,299615645461932312132019552281),(580,194621209395299),(582,1099010266178748588),(583,136355885244595),(584,16242262243),(585,125903880405126),(587,1639370194860736556),(588,129207784300683),(601,131955288522896),(603,128106460790951),(606,109413622153383),(610,13577312604388663763017),(611,111613048217778),(612,2271889873848535090615370251567138),(613,864777994169081873),(620,1080992019110232232),(621,74962293209726508034818248),(622,1117024664621220008),(638,269902968788123804504984715298),(640,1085496717980688557),(643,131957302050988),(661,93696068076206599713513494),(662,13208386727914704101446),(676,1675403390463148084),(680,136355885498548),(700,8634004066435935133834),(707,224308023345210),(712,14351864145614343323654),(713,1035945575932575878),(714,14499438098204019736582),(715,14647012050793696149510),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(721,279805884750272098667825020966),(722,3023169),(723,3514655),(724,26296202859673312393682970),(726,100616052662407),(727,102816082665617),(728,792713258406576209),(729,3449113),(730,3514649),(731,3547417),(732,1085492867542524080),(733,963883575726694431),(734,3383583),(737,1116998272918749241),(738,3547423),(739,11677589535),(740,217710953578554),(741,129205167055014),(742,11806208971939305021472),(743,1053958323832209555),(744,102816082608267),(745,11031603344631304355874),(746,15704998071),(748,3252579),(750,2629935),(751,188022327369750),(753,3481903),(755,3547439),(756,3186995),(757,963869287847886934),(759,3055923),(760,1589801458478759958),(761,129205167022126),(762,16624574910307145563291670),(765,3547447),(766,26296202859679909463449626),(767,13872496542762075086873),(768,1121530462130864233),(769,80273610948675),(771,1117025762857664601),(775,3547457),(776,108202661326189092844003375),(777,133055269781590),(778,36574286156395326617550880),(779,15052993570294320398402),(781,3318087),(784,3318091),(786,34156139369260888311283782),(788,3481935),(789,3514703),(792,3318099),(794,3383639),(795,3449175),(797,3514711),(799,711649014735487006),(803,3023201),(804,1035908187906162790),(806,1089951383434608754),(807,1080944184179867760),(808,80273610948636),(812,3449191),(813,1400676665629884454),(816,2454456314850465775970684909076505),(817,11142297321521979711530),(819,1116972981198831736),(822,132505715359920),(823,188030850195478),(824,1053959970750283865),(826,3383667),(827,102815948292142),(828,222109201236019),(830,1053922586415644778),(832,15772278855),(833,15705358563),(836,2040035),(837,1859767),(838,4316799350066922192914),(839,8929066404873044705419),(840,11806208973589243494429),(841,118208171557017),(843,83572548182049),(845,1053937981860438171),(846,34156139369260888915304480),(863,684627416971264024),(864,12987052816778589241376),(869,15237406969485557424159),(880,8633918497494601515146),(881,13892198471),(886,8929278091650133352622),(897,1445717610041311280),(898,1121528809910419486),(914,871613158451873708387380494358),(915,73753441181594518749012123),(917,819735405792378934),(919,837749804301860922),(921,864771402066083904),(922,34156139261156903793066016),(923,133051108384792),(924,4464634531228745654297),(926,927821796849270862),(928,14315123807345938333762),(930,7121253952754528550958),(931,1080977169931051089),(933,123616539322239865447612450),(935,118208238706823),(937,299615645461891771489036132384),(939,596758433233301074223644999712),(941,16242262202),(943,127007553347719),(950,73450877464594764394610826),(951,1292599620019085344),(952,4169432588351221137440),(953,34155991763778151360233489),(954,105565600014400),(975,963872582959571002),(978,126456320385126),(1001,12550660119),(1003,26599578134303431016529945),(1036,7084373970453961113633),(1055,8486430102296889712670),(1056,1080969473349263407),(1057,12322934001327489499206),(1060,125358889902274),(1061,7896044216647773003834),(1062,13893189833),(1063,8855279413732316332144),(1064,3383655),(1065,2629919),(1066,1445673074652561430),(1067,132504104575136),(1068,1117019159009239136),(1069,1117019161626460249),(1070,3088695),(1071,106394622792125097779666976),(1072,1950094376537817120),(1073,2941215),(1074,3449209),(1075,8929070911221921120426),(1076,36574286156377732283760672),(1077,102265185525790),(1078,3383599),(1079,3088737),(1080,7969862735736417230984),(1081,36574286124865180886564896),(1082,12986944725439260139551),(1083,13872496542763753201752),(1084,2892063),(1085,15839617219),(1086,170980568399904),(1087,36573843430029008950460454),(1088,8855148803293056737310),(1089,3481959),(1090,118211393175687),(1091,1026940025945243842),(1092,932356185352691847),(1093,1026935627898699921),(1094,4464634536726706651192),(1095,133606502006965),(1096,3023151),(1097,11806425149669892284448),(1098,1080925487582650427),(1099,10738720915),(1100,87971601784967),(1101,12987016787981636935697),(1102,8965991420966902775942),(1103,118209782210714),(1104,11437526296992653131814),(1105,299615645646426784365235789894),(1106,132503701938349),(1107,7121280982050149761170),(1108,16375980203),(1109,132506923630800),(1110,111607544397852),(1111,132506923581642),(1112,869297544836251801),(1113,118210453299353),(1114,10671538209),(1115,963850593868234838),(1116,55314591967526261657600136),(1117,3514721),(1118,2892097),(1119,176478126473248),(1120,3449143),(1121,3579028655864109285398),(1122,3579028674007997480992),(1123,80273610948704),(1124,1040449725315760209),(1125,106113543651481),(1126,3383607),(1127,1445722008624758840),(1128,11843201539279130247199),(1129,19647073926779507122053142),(1130,2810167),(1131,1292563883072208918),(1132,26599578134303431016529942),(1133,26599578080260235488083990),(1134,3088727),(1135,1089950282311917599),(1136,7896026205551691227270),(1137,133057014612080),(1138,106114617548960),(1139,9150548936445525671993),(1140,1117010367546597430),(1141,2892119),(1142,102815075917963),(1143,2941271),(1144,12684796050),(1145,1876156),(1146,87971601784979),(1147,842261101920067731),(1148,869297544769192109),(1149,106115422896282),(1150,3579064702805016444960),(1151,12550660246),(1152,7674750854956640772236),(1153,136351925076083),(1154,102815008735371),(1155,1062978718233223343),(1156,1085473625686343855),(1157,118208238706835),(1158,3383631),(1159,2892111),(1160,132505581248713),(1161,1085496716772778129),(1162,1035930175722233917),(1163,1089973372055986237),(1164,13208413754460270542886),(1165,12080865429),(1166,1466517),(1167,9150670557827942449320),(1168,106114617516198),(1169,136355683713144),(1170,1035930179480633371),(1172,963849490866233375),(1173,3481969),(1174,1103488024195801248),(1175,11806208971939372072977),(1176,1089984367171985425),(1177,1062977067220336736),(1178,1035929631336022183),(1179,68916704763850344484774038),(1180,103366643761203),(1181,767579650770084912868771586086),(1182,7651246166),(1183,1085495067438227601),(1184,102816753819802),(1185,12550668447),(1186,102816149790893),(1187,7896039728446677811286),(1188,111613048217770),(1189,2028404384168011861222355525255174),(1190,13872496542762679066649),(1191,102816283836477),(1192,16711041110),(1193,8053997654),(1194,7651115062),(1195,114363102060679),(1196,87421577379936),(1197,4464580488031405129753),(1198,1053944579131490442),(1199,1035927981598785687),(1200,1116976274834137143),(1201,1445708812606111776),(1202,1062955627549466784),(1203,1085492868549304514),(1204,113257751429198),(1205,132506923581647),(1206,118208171557011),(1207,129207046365319),(1208,10671570967),(1209,100615985512595),(1210,13208332681418425950255),(1211,16242229475),(1212,118211057238167),(1213,129207784136843),(1214,129204025663587),(1215,129207783759915),(1216,9150310227517561577527),(1217,15772278982),(1218,6862972516324592582815),(1219,13872496541113814548536),(1220,132506923581610),(1221,129205167063215),(1222,14161272979),(1223,7084261359569871495198),(1224,16710811702),(1225,129207784521917),(1226,1116999922856960055),(1227,1117005966950203439),(1228,10551785325185745502233),(1229,12618009843415447429145),(1230,118211057508499),(1231,1053955573241077907),(1232,1117005965338992671),(1233,19647258430258388293386262),(1234,8412683686993449918611),(1235,79171280035871),(1236,86871083057199),(1237,1026938926433624258),(1238,125358755668107),(1239,125358755668170),(1240,12685009069),(1241,11745444009),(1242,10738720791),(1243,1053944579131490459),(1244,118211057279130),(1245,15839232117),(1246,74961296747737513472761911),(1247,1117010367815032890),(1248,132505044328583),(1249,7711671378447263080600),(1250,130307833077937),(1251,96218610188433),(1252,1085497268072218825),(1253,102816283967647),(1254,1597594),(1255,299615645461932316530066063377),(1256,1693488158186602552),(1257,1089975025887764626),(1258,129206710821018),(1259,1080966725309087856),(1260,1116998270905163831),(1261,91819892490375),(1262,864770298594459695),(1263,133605092835482),(1264,1085485721589465289),(1265,10671538323),(1266,927847086018789423),(1267,125358889885890),(1268,13872496542762007986201),(1269,299615645646426766220475121711),(1270,114363102093451),(1271,31435871654542306642878486),(1272,1693488158186733624),(1273,129204361674891),(1274,1058456975657222298),(1275,106115020226720),(1276,74960522106096258303393944),(1277,10738720907),(1278,8966176068551893532811),(1279,869297544030929050),(1280,106663970480265),(1281,12987016787981636993041),(1283,129206576603334),(1284,1585320400987095065),(1285,1400655221998616608),(1286,19647110851799450076315670),(1287,819750799357165599),(1288,29319661219450040407744537),(1289,157786428866592),(1290,128658297012326),(1291,36574286084320138514333728),(1292,103366643826847),(1293,8670992147220174094495),(1294,117570471175457090184601610),(1295,1585354490344382544),(1296,1544788004408262688),(1297,29319698144468883111936022),(1298,7626978365443625745080110658355225),(1299,134702725243050),(1300,29319698112917294823981078),(1301,10551803340134145040406),(1302,87421443293329),(1303,29319698112943136233275424),(1304,1396214294534086678),(1305,1292563883072307222),(1306,13577312604388730871887),(1307,26599578080272879938953242),(1308,1585333595797717017),(1309,133054732910670),(1310,34156139337730741036646417),(1311,103366643761311),(1312,1121521666105032857),(1313,29319698004843549425926166),(1314,134156593365165),(1315,108211921663782136115421254),(1316,10671570977),(1317,4169450606599229603920),(1318,1085481872358973600),(1319,837768498281513075),(1320,111225344855148633803726895),(1321,118208171556999),(1322,10551929453568162258970),(1323,73146911988722182323912850),(1324,13208413754460270772294),(1325,3579064714901120614422),(1326,129206576603275),(1327,3579064714900986707990),(1329,846779546028163211),(1330,819742553758187574),(1331,74962293209726508034818217),(1332,115462278439051),(1333,15772287183),(1334,11437373169657520209951),(1335,102264246001680),(1336,8670987639222433071242),(1337,36573843362462369485094944),(1338,134156190752941),(1339,111612981059762),(1340,98417029406867),(1341,100949475365906288218857546),(1342,96718234826095207838384153),(1343,1657421977235554384),(1344,1020120928945452853645846184016),(1345,72542670448848202592682128),(1346,1085473625619144864),(1347,1950143852950315030),(1348,1085496718383251629),(1349,34155991687204313848217632),(1350,3579064702805016444957),(1351,837770144125821017),(1352,8929066404872709161106),(1353,8670987641971212140682),(1354,846849518089030855946956030024),(1355,11806353092076122865689),(1356,1116992773347090489),(1357,132506990485703),(1358,132506990485680),(1359,74054676273597726984421512),(1360,1117025214511390934),(1361,8296332496021207130562548075782162),(1362,103375628089503363965288518),(1363,1058448728716075162),(1364,1085473625417654417),(1365,100957481266335730660638790),(1366,1950076232918056982),(1367,176478126538784),(1368,3579064702805016510496),(1369,1040445877025063113),(1370,14352192925980401221638),(1371,106115422830746),(1372,55497418957532510145617503549334413330),(1373,16645005491),(1374,819750794995089425),(1375,12618099930801560543254),(1376,4464634536726706454560),(1377,134702725218458),(1378,123616834470152191827386402),(1379,1053953924913266859),(1380,106115422896298),(1381,131953879081072),(1382,128107064975561),(1383,869297543158374545),(1384,8855486620551492485288),(1385,851282596369686674),(1386,1085497268072095913),(1387,1094477525197996179),(1388,873792346357121158),(1389,106114617491601),(1390,1058448728715903115),(1391,927841582420713503),(1392,819741998902067247),(1393,544988885588344857),(1394,819750794995089439),(1395,16442941589),(1396,26296534923593984359268377),(1397,115462278439071),(1398,102816485294234),(1399,819754099772031030),(1400,132502896590993),(1401,1058449279075868826),(1402,1090000317876617386),(1403,87421510426771),(1404,10671562899),(1405,1035927981598785670),(1406,109413152407687),(1407,5030641767175432444328564204421298),(1408,1094478076094881962),(1409,6899902026121131114550),(1410,1085495067505139857),(1411,106114214731921),(1412,12214255649),(1413,106115020095641),(1414,819708462119526425),(1415,819738701575143457),(1416,131957100322997),(1417,819708464468508697),(1418,36574175471422335722389542),(1419,896316391606640786),(1420,927841589400092719),(1421,127243907148985244444270679),(1422,869295894964723857),(1423,927841582420713489),(1424,1040428282691272873),(1425,103366643761299),(1426,1085497266528559277),(1427,127008895525063),(1428,86871083065377),(1429,1067455927970775194),(1430,1085481323207401670),(1431,1103514961828012178),(1432,1117025214175502509),(1433,968376735967305887),(1434,873796744135131270),(1435,3367548648892260790728930442054176270729756678),(1436,6789163015433742393479),(1437,132504104591530),(1438,873794544776331398),(1439,1695939),(1440,11806208973588706598929),(1441,125358218756290),(1442,129207784562858),(1443,19647258394225192691089440),(1444,711652309847171095),(1445,1445686270402904102),(1446,113259362123823),(1447,1089988771125084306),(1448,824246153319104598),(1449,8929188013058905227403),(1450,963870386017198219),(1451,1099010266178748593),(1452,9003092100536644108472),(1453,1035927976296177703),(1454,68915671624572380816556171),(1455,1121528814205796553),(1456,1080977169931173935),(1457,113260302041135),(1458,113260301647919),(1459,12617969311018801094687),(1460,927843788423544859),(1461,7600923311624432263215),(1462,927847086958313519),(1464,8929021365024385925136),(1465,1089970077414260850),(1466,1026926829993599151),(1467,564559297937638673671957897362),(1468,91819959640199),(1469,8412526042313250930856),(1470,846779545692659851),(1471,810742502202261534),(1472,1117025764334076084),(1473,864790096045736000),(1474,58035339234529919429312576),(1475,972895730300797075),(1476,102815008759955),(1477,511837851423376692210632527136391405256736),(1478,58035339121917383789772833),(1479,102816082665626),(1480,111063292403859),(1481,8486466149785069477952),(1482,102816753819818),(1484,8929066404873380405418),(1485,129207784399021),(1486,129207784300717),(1487,101716638163113),(1488,12416573609),(1490,299615645461932298936269348881),(1491,16241942714),(1492,36574175471427282584936465),(1493,132506923630768),(1495,1053957775351300234),(1496,73146948904731627220058258),(1497,1089984369185931311),(1498,118210050646151),(1499,73146911988722732079726738),(1500,136905507045564),(1501,6494028621052332032136),(1502,55617229250799540561395848),(1503,131957302050987),(1504,869297544769216672),(1505,73753330280427306270163115),(1506,8855306452925152616608),(1507,102816485359786),(1508,96768768680071),(1509,127005338452103),(1510,1058470170803527855),(1511,1058448728514551943),(1512,5030641769895663112414069523923122),(1513,3579060207452397182998),(1514,1121502421899878560),(1515,1099011914909237403),(1516,36574175493945280184918033),(1517,127005405601927),(1518,792729753094529159),(1519,96768768532615),(1520,1121502422638133417),(1521,1585329197751590944),(1522,13577348635934797389872),(1523,111225640025577860217970735),(1524,8892141388778314014750),(1525,106115422945456),(1526,1085473625619234985),(1527,136905036882101),(1528,8855504605810728960144),(1529,125358889885894),(1530,133056611729438),(1531,134156593750204),(1532,1085492868549197969),(1533,106114617548970),(1534,9150639020532969963609),(1535,83569393803297),(1536,9150404799260976144438),(1537,1117024664621293736),(1538,117657945710681),(1539,136349643120727),(1540,15302484168),(1541,5829855740962542395422),(1542,299615645461891771488432029721),(1543,873790147602374790),(1544,136353804386393),(1545,7896134288640320413774),(1546,6899798441129537486876),(1547,128655814009000),(1548,1089954680358510679),(1549,106115221545133),(1550,129205569708205),(1551,824245599737683998),(1552,129204428857483),(1553,127004197142558),(1554,255044967790932805512935505942),(1555,58639839069350577686372486),(1556,1103511113872875695),(1557,8892199938323725557814),(1558,8855364996965891448886),(1559,819750800297426998),(1560,12987016787981637378080),(1561,3579028674007930372125),(1562,716156463526002742),(1563,1121528814205788361),(1564,87421443252359),(1565,7896075758342134489233),(1566,129207918780610),(1567,74960522106096258035064984),(1569,1860114746121437222),(1570,837748700830187551),(1571,869295894897696928),(1572,133057081778349),(1573,108202698242195238399959087),(1574,11812593703),(1575,16175112368),(1576,8486466158037581258886),(1577,864744459064320025),(1578,873790147669516422),(1579,7121294487350735519774),(1580,824246703410593945),(1581,8892389113697733558444),(1582,7158160955549053804682),(1583,15772278985),(1584,9150675058121249792105),(1585,9150639029324163661929),(1586,68915929865478614002499718),(1587,1116991675178483832),(1588,1058472370632253579),(1589,129758144512155),(1590,103366643605651),(1591,8633923006042299809964),(1592,133053390389264),(1593,1117025764669620397),(1594,124806650757288),(1595,8412557571359201657000),(1596,1026919682631073959),(1597,1121502422705234089),(1598,9150548930945954291766),(1599,13872496542763753201720),(1600,869298643676774561),(1601,1117025764267008173),(1602,129206710657163),(1603,864778000075071521),(1604,153824247165813226898073070772647151149090),(1605,74962330121231250302075052),(1606,864793942993674273),(1607,8855148803289835233310),(1608,102264782872600),(1609,11437499272096421175318),(1610,102816485359770),(1611,747778050492341194612722188326),(1612,1053941280395296874),(1613,846779546028318867),(1614,1026919682631098536),(1615,927840490828922958),(1616,8486430115490425069607),(1617,128656686399566),(1618,7600716159789226647569),(1619,15704998003),(1620,1053944579467083944),(1621,133056343523430),(1622,963870386016215063),(1623,98967590600800),(1624,5387097863744826122273),(1625,6641602578040524382241),(1626,810742502202146832),(1627,1035926881885814886),(1628,106115221594272),(1629,9150620988537844391975),(1630,1116979577059926033),(1631,1116979578671136815),(1632,1121502422705283232),(1633,1094476967924981783),(1634,11437373169657520111647),(1635,1089950282311917615),(1636,869298093987979409),(1637,129205167055017),(1638,13208395741161340067878),(1639,931039112868091513011654033446),(1640,113256140496927),(1641,1360181098931675174),(1642,11806425149670160719904),(1643,87421510426759),(1644,1089957978893312047),(1645,11437247068317056942099),(1646,7932973744041330139274),(1647,869298093920878737),(1648,9187406391946964574286),(1649,279794095952431733781381193750),(1650,16242262245),(1651,11812552750),(1652,963857191340261423),(1653,963865988373282902),(1654,15772278865),(1656,7896017208799139078230),(1657,129205167054887),(1658,123617129618052973334986786),(1659,1058472918575931567),(1660,1058463574135586894),(1661,8670933547092663779409),(1662,64684025391519459930357846),(1663,13960339595),(1664,8892294512816187367510),(1665,11745443889),(1666,75263602025642968384438417),(1667,299615645461932311582263738393),(1668,64684652625860011387723862),(1669,103916399558752),(1670,67132504457827065467285634022837059613),(1671,8966081495708430155833),(1672,1085496718316142761),(1673,235851754373152),(1674,289712426013869455805281026054),(1675,9039449585004812107808),(1676,133056612122702),(1677,1058459723765129361),(1678,1089970077414260843),(1679,9150404794861318774800),(1680,792356585258722879859044245536),(1681,1080977170870698031),(1682,130305953980587),(1683,133057014005867),(1684,133057015005296),(1685,1089999763287957551),(1686,129758144053387),(1687,7674638252319962136711),(1688,7600716159789226647583),(1690,6641602578040926887983),(1692,1089999762483134598),(1693,131957099749488),(1694,34156139337725794375295008),(1695,4169450606599229530144),(1696,7084387477404552478753),(1697,34155733428283682287116320),(1698,65289410679062857111486612),(1699,927843789497942074),(1700,927843788423381039),(1701,36573585103541737923993632),(1702,5718927555996428787734),(1703,240186664156269352916145717279),(1704,7711175889568714145814),(1705,8412557571358463312011),(1706,927844337978490958),(1707,15369371760),(1709,235851754438688),(1710,282270278483854357868694290438),(1711,79171347292193),(1713,113643491624268673533354039),(1714,13208332681419566997542),(1715,1094478076094881946),(1716,9150512902143969075257),(1717,74960116241692341310070841),(1718,36573585103541737924001824),(1719,98967590600732),(1720,3579064702805016510493),(1721,1080962878159519856),(1722,927794854787293217),(1723,129205704016046),(1724,864777996383813665),(1725,133056612008000),(1726,105565599457344),(1727,1026919682966642856),(1728,837722860897443871),(1729,128657222688854),(1730,133056612188246),(1731,7158160953350030549130),(1732,1035914782559559727),(1733,133053390454808),(1734,1053948423730757738),(1735,931005871798895159290219675704),(1736,124807523311784),(1737,7158160953350030573706),(1738,136355146842232),(1739,128655343992862),(1740,7121240442505469870232),(1741,1099010266178789557),(1742,128655344189494),(1743,15704997984),(1744,1080963428250927248),(1745,8671001163215454716076),(1746,1058457524204880006),(1747,73148646126795141430788234),(1748,1094506666551378101),(1749,869297544030847121),(1750,864774697848676383),(1751,114363102224523),(1752,255044967790932805512935850016),(1753,86871619936289),(1754,1085496718316282025),(1755,118210050842783),(1756,226505905602592),(1757,8855473044873370263623),(1758,9150512885652569923662),(1759,133053390503966),(1760,9150422813660022513722),(1761,106114483216529),(1762,8412584595156056244392),(1763,8486367031562886520896),(1764,927825092632231969),(1765,1080947480969617441),(1766,5030631862445306618696730487144504),(1767,927847080649941023),(1768,1035941170838364191),(1769,131957100331120),(1770,936857584748593199),(1771,1053939631262097546),(1772,842260551761551505),(1773,8929151952371149709393),(1774,1067478468093370536),(1775,111225640025575111036100625),(1776,1117005966950203423),(1777,1058470170803527819),(1778,132503769030773),(1779,128655343943704),(1780,34155991763778151293124625),(1781,71032730740514567887077510),(1782,132506923581595),(1784,1089973376486047912),(1785,299615645461932316529529192465),(1786,299615645461932316529462083601),(1787,12483190880),(1788,16241868896),(1789,13423362229),(1790,8634040080387332194393),(1791,106114751733806),(1792,7158178974346951868550),(1793,6789226075724599992455),(1794,8486466127797655748697),(1795,8855473062466562695215),(1796,1089957978893312017),(1797,1058472370632253574),(1799,932341339932147846),(1800,34155733468816079201886240),(1802,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80402bc29b0691 0x6440c7834881d3 0x157c3264657939a 0x195c422c72f0b06) (w 0x1cde39b86d6908f 0x29ca493c0e315c6 0xa6c49382e505ce 0x32740d98d7b08ae)) (q (w 0xd8c2af8d8519ca 0x38541a48c950696 0x249e00a829b01d2 0xe8c34e8465145d) (w 0x160c3ce4465880a 0x382c2328a3a940b 0x17542af8a6192ee 0x130c49381ed08ae))) (q (q (w 0x20ac2c081ae8bab 0x15942ea81cd01d2 0x11c07880f3108e 0x13e41f18d54835f) (w 0x160433e820108ca 0x22dc22b855f0c9a 0x159442284c30326 0x29840f644658c92)) (q (w 0x130c2af85650eb6 0x119409981cd151e 0x11e0788047035e 0x6be0b5815f0dbd) (w 0x2ffc40c41cd9af2 0x11c054c1cd0152 0x71c69d404781e6 0xd2414e89771072)))) (q (q (q (w 0x349a0e3cacb03fe 0x193c07488330abe 0x11c07881c71596 0x3c44eb8aca81e3) (w 0xfa441b4047808e 0x157c41e8b530b02 0x30843bc40f1801a 0x10146198241049a)) (q (w 0x365437f8c690ff2 0x3c63e280f10f5e 0x22ec7058be30ff1 0x82c12683730c1a) (w 0x20f20e3c3490ef2 0x3a441b85810abe 0xd2c1a4821f038e 0x199c3f38e150536))) (q (q (w 0x20ec07987c501e2 0x243c53d41c7808e 0xf741f187f917c6 0x3654491842b08f2) (w 0x20240788667038e 0x3cc02388311076 0x4d433340f18aca 0x3c607880470266)) (q (w 0x11c078855f1245 0x3c40b586fe81e3 0x11e07980470f8a 0xd2427c83910321) (w 0xb92078c0e90402 0xbf422f41c781c6 0x262410f8c72853b 0x6cc11c445f98b6))))) (q (q (q (q (w 0x345a9446584ca 0x38523bcc0590bab 0xfa45a9481994c6 0xd12074c0e901e2) (w 0x21164e68e150ef2 0x26241028d8711fd 0x243e0c886e0908f 0x248e4b384d50a3d)) (q (w 0x904493cc4f0b71 0x45a4ebc34b11fa 0x1ed2530c3cb079e 0x16043594a639726) (w 0x92c29084170d6e 0xd2c2c688fd0482 0x1646a9834509aa 0xa6c32b4a8f99ca))) (q (q (w 0x15946c246578dc2 0xe7c32b8a8f08ae 0x2a3e08d8ce51af6 0x307a5b7c9d716d9) (w 0x21145b784570b76 0x2a3c2b2884707c6 0x25dc4e680f308f2 0x20aa2ddc11b008e)) (q (w 0x34aa423c82f0b02 0x2d4c4f08d19113e 0x339432b85cf073e 0x11c408d89cd008e) (w 0x16ec23888af0b76 0x1d6a2ddc977008e 0x25dc02385bb08be 0x206422b89d68b77)))) (q (q (q (w 0x3cc3ad8d7b1b0a 0x11c2dd8565139a 0x2fc0718d8a8caf 0x21942b882c905fe) (w 0x190c2a18abb0aa2 0x11c44eb847f0b1e 0x13c4303818f0eea 0x13fc4c480e90932)) (q (w 0x25dc2dd85650cae 0x38e4e6804701e6 0x3a626a8a0107b5 0x38a164c96707e9) (w 0xe440c740e38abe 0x13fc4c4897b09e2 0x38c09981351a72 0x37b43ad804712ee))) (q (q (w 0x38e071804712ee 0x19f42ddc5850e5d 0x38e2af80e28caf 0x2e34096816b1829) (w 0x275e0b586508eeb 0x27863cb85830f85 0x2a607180f30151 0x357c37481690d45)) (q (w 0x280620a8cfe81c7 0x25da547c0f90299 0xf8c4c18a710776 0xeec4c14b53800a) (w 0x1c7c60686bc96df 0x126c0d28da2971b 0x4cc14d86e09727 0xe3c1c883f4972f)))))) (q (q (q (q (q (w 0x127424f85189747 0xb8e1718348893b 0x2a2a5d6c3e50ba9 0xb9c3004a8b84b2) (w 0x1965a480648c03 0x5a5a4c26f1939 0x3ac5164bff994a 0x307e22e86cc982b)) (q (w 0x3272620cb550299 0x13541a18c9506c6 0xe74455845f1312 0x244113805e873b) (w 0x7fc57d408b8116 0x31a62a988668123 0x329624d849f09e1 0x33be36281630dcd))) (q (q (w 0x46a693c9d90ef9 0x57c3df4d3395b6 0x5c43544d379022 0x1a8a69dc7eb0f6a) (w 0x3ec59a4d5384d6 0x311e18c8c469aab 0x1c526acc241189d 0x7343dc86f302aa)) (q (w 0x235e46b81409ac3 0x2a7219bc26b066d 0x101438f4d7989fe 0xbe42cc4da38e22) (w 0x382e126836e9bdf 0x1f026bacd750f69 0x2a641ba4895912a 0x384e237811a9c1b)))) (q (q (q (w 0x385e35881ad0d3d 0xd0c14c81f7020d 0x22743704e19868a 0x38761328bc89c37) (w 0x29f2632c00918c9 0x1e0c366816f155e 0x387e3f587b50fea 0x63a710c8bb17c5)) (q (w 0x9046694e2383fe 0x20b40d6879099a7 0x31161358c449c4b 0xdd2270c4e117c9) (w 0x35d43f54d039a06 0x1bec0b588129aeb 0x38a613b8b629c4f 0x22c26e6cdcd0fd5))) (q (q (w 0xd7c4848269128a 0x2d2613a8b48928b 0x8ec14c8261020d 0xd7c47982011592) (w 0xb7e16f823e9c57 0x19665680650e0d 0x1c3a656c3a3087d 0x4dc4e64e2d80f2)) (q (w 0x38b671687c8826f 0x219a717c59316c5 0x38c65f5835f062a 0x38c418a88f30469) (w 0x8d65f5835f17c2 0x1c825eac24117a9 0xf9432648df91be 0x2223afc3f90ebe))))) (q (q (q (q (w 0x22fc1ba408982fa 0x38ce53587f69c63 0x38d63fb83a107f5 0x502592c5051649) (w 0x25e064810d012e 0x32607380e10c99 0x1bf40b286db13f6 0xc4c5b94e37829e)) (q (w 0xe0c71dc3191c73 0x38fe0ab86fc9c7b 0x1c8271bce370e42 0x38dc0a78e3f0296) (w 0x1adc03587769c6f 0x2b760968adc9c7f 0x2052720c14f13f5 0x32c4aa4e379c6e))) (q (q (w 0x258e20289629c87 0x391641287e3073d 0x15262a485ef0525 0x17be1e883cb140d) (w 0x31dc5e34e459c8a 0x2eba5e3c82516e6 0xb7a723c133016e 0xb8411f42df83fe)) (q (w 0x392e46e89e89c93 0x7fc5c789b3001d 0x393e2ad87bc9c9b 0x1cca728c47507ed) (w 0x17f2729c0fb01ea 0x354c3b04e558246 0x354e38287228ec3 0x834628c00518a1)))) (q (q (q (w 0x3146628820a9caf 0x396618f83171939 0x147a72dcb9510cd 0x134c2bf84d303be) (w 0x397e18b857e9cbb 0xf944f68daf00b5 0x8fe11f811a80b7 0x2f423bcc7790415)) (q (w 0x1df25e8c5410d16 0x349a730c6c7019e 0x15f41ed4a999532 0x3402c8bb68afb) (w 0x349e43d87da976f 0x5e0088015002d 0x3262104c7790411 0x162472e47799a3a))) (q (q (w 0xe7a009c49d0026 0x34e424e8d1d9382 0x154c1fc83e50026 0x25043ad401389fe) (w 0x4ac1cf84d10afe 0x13fc2a9849d0336 0x127468e80130a9e 0x30dc1cf401399fe)) (q (w 0x347624e839e99ff 0x154c2c48e5d0ef1 0x2fa69cc4ff0a0a 0x2fe1fc847108ea) (w 0x10b44f683e508f1 0xc5c08180bf0336 0x153c2bf82b70582 0x347426889c11a72))))))) (q (q (q (q (q (q (w 0x155c67f85050026 0x2e8c24e85530ab2 0x2fe0d2839e8027 0x1de2160cb3f12cd) (w 0x21d422c8737063e 0x36141b8860d1176 0x23123bcc2e71af6 0x313c1a581710482)) (q (w 0x1eec40688f30d5e 0xb061ff84150582 0x1abe27f887b073d 0xe7a009c2c10025) (w 0x1792160c7ef0f92 0x328411988759a26 0x1fac69d82010ece 0x9041ff8bf90f3a))) (q (q (w 0x7ac6bc8b5f0b06 0x154c4c482c10fee 0x1a2427f87ef0f92 0xb062aa80130ab2) (w 0xb04462c5531a31 0x387c3b340138026 0x13cc67082011826 0x135c2ac85570afe)) (q (w 0x163c1b18c9f0fd6 0x1f241cf8bef0026 0x341436649ed8fde 0x2cbc05780b50e8e) (w 0x35d41a184811412 0x22ec2c584750fd6 0x328412682330bca 0x13c40f582010ece)))) (q (q (q (w 0x327c2ac896909e6 0x4c3fa87b50ad2 0x160c3ce89ed17de 0x25a646285530fee) (w 0x7f41b1894909ed 0x1fdc2c1879d12d2 0x13e24b4c8c50aa6 0x2e8e1a289ed88ea)) (q (w 0x3386065815911a5 0x1fdc2c18ba30f39 0x23144b4858d0aa6 0xdd4300850c9a27) (w 0x3282286c6050cd2 0x143443682330ab2 0x1d9c12685891aea 0x13ec68981eb0402))) (q (q (w 0x1fdc2c1879d12d2 0x4c3fa87b50aa6 0x14362aa8689118a 0x10ea300cd690f69) (w 0x14723b3c45d019a 0x157c68748c5882a 0x158c2aa88e692d3 0x347624087fa9a27)) (q (w 0x2c842588a890bd5 0x8e61008d010472 0x7c166899101e5 0x1fec0b286f08963) (w 0xdfc18989918d9e 0x2a26258814f06b6 0x9cc1c183191321 0x12c46d58a890bd6))))) (q (q (q (q (w 0x5ac3fd44b1829e 0x12c637884b10f6e 0x1fec35581690de1 0x23b445b44b18962) (w 0xec07688b89323 0x2a265e4811a9173 0x2fea590cc410415 0xd742f54bfb83ee)) (q (w 0x28cc4cc435d86b6 0x1b3c3c2871300ca 0x28ce03487129333 0x3382620c1d70b95) (w 0xd741bf4d39849a 0x1b3c3e988d286bb 0x2642469c24d0962 0x26465c481731872))) (q (q (w 0x154c30788e71125 0x22dc5d684810c96 0x1fa4098814d01ce 0x2644355840f00d6) (w 0x12c41b588d31712 0x7c3b48785035a 0x179c2fd828291a7 0xa0c32584808507)) (q (w 0x5dc355824f081e 0x4c40a68149018e 0x9cc1ae49918962 0x234c4c887b686bb) (w 0x1da43c281ad003e 0xb4c0ca829291a7 0x181443688cd009a 0xea20cac24d1126)))) (q (q (q (w 0x13a427284ad098a 0xf8c2918af48753 0x18641d48803032a 0x942ca85db0bda) (w 0x8cc16b81eb01a2 0x21b446688511256 0x1cfc44986050c16 0x6b425184b10f96)) (q (w 0x1e43f4807300da 0x222c5354195849a 0x148c6c287ff0f9a 0x1edc0ca88e700fa) (w 0x1fa467487850652 0x1da4469871300f2 0xd741c1407d803e 0x361468d8bea86bb))) (q (q (w 0x1fa417a89530a46 0xd740bc86cf00f2 0x2fac6698ab68753 0xb5c08e85f70bc6) (w 0x5e403283a911ae 0x1c4c674807d06ba 0x6b4258801f11a6 0x1f63fd87690f0a)) (q (w 0x2f621d4c943003d 0x13164048b8109f6 0x1b3c1208da10aaa 0x5d45f5835f0d56) (w 0x20042ad850902ee 0xea400f87fb00fa 0x38c467d8d8489d3 0x9342588555137a)))))) (q (q (q (q (q (w 0xea427487b70ed2 0x1f4400855b0f0a 0x176e67584e98ff6 0x21c6c2807919f1) (w 0x156c2ed835d17d6 0x1f44008769003e 0x1fea1aec4e90e26 0xa8a2edc4b117c6)) (q (w 0x222c55945ed817a 0xe7c2ed87e907c6 0x1ffc3e6864b1b0a 0x183c68988928bb7) (w 0x2004258855b0bb6 0x1da41ae87b700fa 0xd76207848080fb 0x1da4274807d19d1))) (q (q (w 0x13a62078e3080fb 0xb9c12686ab0ff6 0x1866258876900fa 0xea40b985550645) (w 0x186403e836b1002 0x7ac14389ca8647 0xc8c0d6823305a6 0x2334436824d0f0a)) (q (w 0x1f417388930c0a 0xc8e00f84b10ed2 0x224c307855b0bb5 0x12c43b4807d05ce) (w 0x6543c243a98c32 0x1f4173801f0652 0xeec45b41958ed2 0x6541d488008777)))) (q (q (q (w 0x65619187130ff6 0xc8e45881791b55 0x2e021d4c9290ed1 0x33a22edce5b0446) (w 0x11fc3fd43238646 0x29ac5df8bb91822 0x47445d8ab71116 0xb5c46b87e90bf2)) (q (w 0xc8c03283a900f2 0x1f342ad8801035a 0x14243ff87850962 0xd7c03e82e70ed2) (w 0x4f400f81950f6e 0x159c5c883ba8647 0x2eb410483e31306 0x1da400f80790fd2))) (q (q (w 0x1f41918e5b064e 0x7c0ca87b706be 0xea60fe8d84864f 0xc9c18d8315193a) (w 0x1f41918e5b0ffe 0x7c0ca87b706be 0xc4c2ed88b0864f 0x1f41918327063a)) (q (w 0x7c0ca87b706be 0x1edc0ba89428647 0xc8c389801f032a 0x1fec5d286aa864f) (w 0x366a1ddc4b102ee 0x2e5416189410e4e 0xeec4fc82b70276 0xb9c284855b1002))))) (q (q (q (q (w 0x2024367801f06be 0x90412782888c33 0x2f6427d813a849f 0x332435587fb098a) (w 0x2502144c80906be 0xa240ef8d7f0262 0x1f43ff86191cb6 0x1c4c12783270d9e)) (q (w 0x1edc00f835f0646 0x396a127c769032a 0xa2610e82291772 0xd7c5dc83a91cb5) (w 0xc6c18a85eb003e 0xc9c1118a3e864f 0x93c18d83150bd6 0x1edc1af83230e26))) (q (q (w 0x1f603e801f032a 0x34220cac9990de1 0xaac2cd424f8626 0x15bc343860f06e2) (w 0x94e12b82530d1a 0x214449584e10951 0x94c1ba86050c16 0x27c2a988090986)) (q (w 0x201c258873f0ffa 0x130c4f8848c8647 0x20041918802864f 0x12a44be8be48647) (w 0x130c428892b04a6 0x340c4a986050c16 0xb5c04f83230402 0x12c4194880105a6)))) (q (q (q (w 0x340a04fc7fd0e7e 0x7dc19342538402 0xd2c2848d0312a6 0x181433f825306e2) (w 0x2004258809f119a 0x1e14403855b12d2 0x27e3db801f00fa 0x2522191c68909e5)) (q (w 0x8ec0eb85eb06c2 0x80434484f90b96 0x8041918503003e 0x239c291807d1b0a) (w 0x24e2193c09f003e 0x23346c282d30402 0x18141298d848753 0x27c29183270962))) (q (q (w 0x131600f807d0f6e 0xd842f58c410475 0x36141d4820106c6 0x7c03e8785098a) (w 0x27e193809f0a46 0x1ffc63d81311c31 0x1b3c4de83ba864f 0xc9c4a1880902ea)) (q (w 0x23945e28946864f 0x2d5a1d4c37f0702 0x22c21a9c25b06a6 0xd4e1a9837d17f6) (w 0xd4c130831906f9 0xc9c03d83a902f6 0x30444c3407b8a12 0x386433f831b1012)))))))) (q (q (q (q (q (q (q (w 0x235c16b811d119a 0x1c4c0bc82e700ca 0x99c6648cdf06fa 0x20043ff87850962) (w 0x7c03e88070ab6 0x1aaa193c09f1b06 0x20043c2832700f6 0x7c03e88070ab6)) (q (w 0x7c1af809f1b06 0x2fec715407b813e 0x7c04f807d00f6 0x70409a88b6864f) (w 0x8045798b230b96 0xd4c4bb89ec86a7 0x804193835f15e6 0x7c03e809f00f6))) (q (q (w 0x27e27d837680f7 0x6ac00f85cb00f9 0x2ab4343432780f6 0xb9c127856f00ca) (w 0x130c64e826106fa 0x123440485430a9a 0x14243ff84b10aa6 0xc9c2ad88010e26)) (q (w 0x1f400f834103ee 0xa645bb8236849f 0x1f34127833f0172 0x6ac00f807d0ffe) (w 0xc9c6c2811d00f6 0x8dc098801e846f 0x1ffc4908e18846f 0x1f411b807b0356)))) (q (q (q (w 0x31ec64e4237803e 0x7dc24682bd1916 0xc9c11b8d84849f 0x123211bc01f06be) (w 0x1f2193c1a30a9e 0x90403d81ab047a 0x8dc3db84b106ea 0x2d5c1b08cf086a7)) (q (w 0x1fec1ae86ab047a 0x1824432856f0a86 0x6ac28484b106a6 0x156c40084c300f6) (w 0x7c03e84df1b0a 0x183c4328b8a86a7 0x130c1a9864b0c86 0x1edc258873f0ffa))) (q (q (w 0x36142ad88010b02 0x16044a9823709be 0x8dc26f8d851a1e 0x8dc2e58802846f) (w 0x7c03e807b0356 0xd84513858e80f7 0x8de100898880fb 0x13221a9c13b1701)) (q (w 0x8dc6c243a983aa 0xeee03d8805003e 0x1f2262c5130475 0x25dc11c820109fe) (w 0x201400f83bb0922 0x22ec68e423980f6 0x1edc1ff83730c1a 0x2b541a588ab0482))))) (q (q (q (q (w 0x17ac43384cd1a22 0x25dc258807d1732 0x201424884ff003e 0x9ec6bc43bb80f6) (w 0x21a2264c39f17f2 0x147428c82410982 0x202447384c909c3 0x12c43e685eb0a9e)) (q (w 0x163c2a187b70ffe 0x132603d880509fe 0x1aac03589670fd1 0x1f3426682771156) (w 0x166e4bb84910ffe 0x7c2f583610991 0x13242cd8d108993 0x1ec40282390ed2))) (q (q (w 0x7c1dd81fd12ee 0x286c51943bb8922 0x1ffc3e689670fd2 0x166c25785188b37) (w 0x9e464a86ab08e6 0xd4c5c08beb057a 0xeec055835f06ee 0x2014248801f09fe)) (q (w 0x33a21ddc97700f6 0x2fe404e459b8262 0x13fc27883e30fd2 0x20143ff87cd1b0a) (w 0xeec11c876900f6 0x11d415e839c813b 0x13245f78377073e 0x7f427881e30bd6)))) (q (q (q (w 0x262427f80491156 0x1ec40287ff0f9a 0x27400f83bb0472 0x334c4c4409d9b0a) (w 0x13fc34d42398092 0xe7609d8b951282 0xeee10580551641 0x1e4674893f0fd1)) (q (w 0xc643b483bb0e26 0xd7c1be81e51756 0x1ec4028275003e 0x9d45cf837c8777) (w 0x28fc0ca461986be 0xd041438345023a 0x18641dd801f06be 0x9d41be82e70632))) (q (q (w 0x201400f835f0bd6 0x156c48f419580f6 0x2740ce850504de 0xeee03d88050156) (w 0x13fc30cc47317a1 0xa642a68c9506ee 0x1f3405583bb032a 0x7c04e807b100a)) (q (w 0xa6430c8e18832b 0x7fc67e43bb833e 0xeec2f58d010476 0x1f342c780bb09fe) (w 0x162421940bb8ffe 0x1f3405d854d1a02 0x201400f809d0ffe 0x2ee04e855300f6)))))) (q (q (q (q (q (w 0x163428e83ff1a39 0x239c1b8860d1176 0x1edc04e84b10aa6 0xd84680834b032a) (w 0x2ec03d8805003e 0x1fec45f84608177 0x13841ff8bf90d56 0xeee3ff84b10f9a)) (q (w 0x904219cbf90a3d 0x186623083750d56 0x202447385890775 0x20143c285430a96) (w 0x6543db809d00f6 0x1862367c0bb0ed2 0x18663ff84b10f9a 0x1db41a28daf0fd1))) (q (q (w 0x37c355859b080e 0x1fec24083ff0a3e 0x135430c860d1176 0x1ffc25887cd073e) (w 0xbc43b4858f09fe 0x299a06fc52312a6 0x1fec240855b07fe 0x15a43ff84b10b1a)) (q (w 0xd2c1b8860d1176 0x1ec402809d01be 0x1edc258801f0f0a 0x2742918953032a) (w 0x2742f586cf1a1e 0xd0206fc0bb032a 0xd842648c950d36 0x27406f819f0532)))) (q (q (q (w 0x2ee05d8195003e 0x1da440488e70775 0x29144528bb90a86 0x1e1405d83630a0a) (w 0x7c04e807b100a 0x1e4a00fc1950f6e 0x2c2423f407b8b02 0x1df45f3875c813b)) (q (w 0x2d64111823b09f6 0xb9c2468b570b1e 0x21942b685730a86 0x130c32286431256) (w 0x185a04ec09d0f22 0x1e3205dc45108aa 0x289206fc795130e 0x2a920cac6050cfe))) (q (q (w 0x18cc21c842f0a4e 0x2a9c0158b348777 0x160c3c944518b96 0xdfc0ef8d7e88ab) (w 0x27145ef44c98702 0xfec1fe84ed0eda 0x18d421e83a30f06 0x1e342c7847f0c82)) (q (w 0x13240a7855b0a6e 0x2adc063878b0532 0x2cd43c38459005a 0xd7c1a18d55003e) (w 0x166e61a86c30f02 0x68c59082b916ad 0x114427f8da08c2f 0x2cbc5f5858f0c2e))))) (q (q (q (q (w 0x166c6aa8bb10546 0xd0c05a8ab70f02 0x2c7c3ae459b86be 0x166c02c81ff07fa) (w 0x2adc1a180b5162e 0x5d40bb869f06be 0x3d4347872a8b37 0x257a30bc55d01f6)) (q (w 0x18660ff868f0ab6 0x154c34dc58b17a1 0x2cd439580b700f6 0x11443c78617184e) (w 0x1e04581814d0c32 0x156c24884be80f7 0x5342cd81808d57 0x2572367c149010e))) (q (q (w 0x2f7c4ab86cf1306 0x5344ed80e7005a 0x154c47446cf800a 0x1e2c1cf46f18f26) (w 0x1c9e1f1884d0f02 0x1b3e36781311b3a 0x1c9c367807b1b39 0x10f42a18e4a80f7)) (q (w 0x1e5463e8a9915fe 0x1b3e00f86c30f02 0x2412393c0591371 0x156c3c646198c32) (w 0x1da63c9873f8746 0x23fa3b6c5830ef5 0x2bcc55389d3016a 0x26345d747858262)))) (q (q (q (w 0x4c434787851b4e 0x10dc29185830ef6 0x391c6d3478580f6 0x4c447f868f08a2) (w 0x1cac62a89f288a3 0x1ff63c088f51132 0x3ec0a6858314c9 0x5323ffc785003e)) (q (w 0x160c3bd8b030c2e 0x185e3c2801f0ffe 0x31c2cd80b70d9d 0x8040a48b89029a) (w 0x154c0948ad7053e 0x156c3c683a30aba 0x255403d87830f26 0x17c046459b8c2e))) (q (q (w 0x7fc11e872b0052 0x1e442d78af104d6 0xffc20384050d3e 0x166c3c3807b0f06) (w 0x31c5248a228b37 0x1e1c2cd813111fe 0xe8c2ae855311d2 0x1e0c3c9855b0f1a)) (q (w 0x166e30b895500f6 0x288c0a787fd161d 0x23a42cd87871b3a 0x1e341d1855d0aa6) (w 0x1ec3c187930ab6 0x122367c61712aa 0x101434f879104d6 0x367436783ff080e))))))) (q (q (q (q (q (q (w 0x166c3c3807b0f06 0x6540d58c428d9f 0x1b0c3be823d0a3e 0x53c0b9817704d6) (w 0x10140a5869f0f22 0x1e543c383ff080e 0xe8c2ae855311d2 0x1e0c3c9855b0f1a)) (q (w 0x31c30b895500f6 0x107c55c41958d9e 0x18d40508439072e 0x120c3208585121a) (w 0x65445a841f8746 0x166c3bd86cf018e 0x156c2a9878d11d2 0x185c3c989550aba))) (q (q (w 0x1dfc03d87830f0e 0xac44a5407b8e52 0x4340e9801b042e 0x6e0878375012e) (w 0xdc412882551bdd 0xf2c604419586e6 0x193a128c3f907f6 0x1f7c40c8b23026a)) (q (w 0x7fc42742b1837a 0x6f43ef88190562 0xd841b18d728563 0x34a2158c1b30562) (w 0xac6158855f0b96 0xdc22cdcb111915 0x21541b8401b8036 0x1ebc17887968c2f)))) (q (q (q (w 0x20f417888928d9f 0x1ee23c2c7930f86 0x81452b47df9b5a 0x29b438a47fd95ba) (w 0x206629b8ac28fff 0x163a427c55901e5 0x20541a088558a6e 0x8742c285810f42)) (q (w 0x21a640882250452 0x22d60ce8505123d 0xe04173814f11ad 0x27ac06d87b917d6) (w 0x28fc143811d0e2a 0x13ec1118341068a 0x234e0d6819d1a16 0x239e173837d0b85))) (q (q (w 0x163c45488d319cd 0x203c3c3819d1a16 0x1dac0d68cc491a7 0x1a1c0fb87150bf6) (w 0x20642b783410262 0x239c46985430a6e 0x1fec45a881310b2 0x15743c38817101e)) (q (w 0x157c68585530ab6 0x16142c087a1102a 0x1dae408819d10d2 0x12fa434c24d0465) (w 0xbd435c48b5876a 0x74c01a48d38d2a 0xddc2758ac8806b 0x156c29a853b0d06))))) (q (q (q (q (w 0xb061ea82c083a7 0x294229dca6b0eb5 0xcb433145a58b4a 0xcb630785e706e6) (w 0x13e21a6c34d032d 0x5f21f3c3e70406 0x17c047808d0082 0x173c5d7408f873e)) (q (w 0x2eca473c00d0266 0x10dc721490582ee 0x16962d28cd49243 0x22aa494c03d022d) (w 0x45a49cc04903c6 0x155c21680b70162 0x2c60228a41063e 0xb761bb82dd165d))) (q (q (w 0x22824a3c58d1645 0x14424aec2f11416 0x67c5e3495f98c2 0x35e435749698346) (w 0x4541eb839e92fb 0x8145be41158222 0x264668b8bf6931b 0x1ce629485310e71)) (q (w 0x177653e85dd10d1 0x15c24ccc2ef05ad 0x26f653684570a52 0x274e32f8687199d) (w 0x41a049c1790125 0x5643ef49db84be 0x56664386d10e2a 0x88604682210415)))) (q (q (q (w 0x1f7e38f824d0e15 0x1fd24f5c30b1025 0x102440949ed96d6 0x80427944098e8e) (w 0x27ce1348c4e93e3 0x3272505c0d30281 0x10f2519c1d91282 0x294622c8a49819e)) (q (w 0x2d0a52bc35f1291 0x2dd415e834308ea 0x2fec100848d047a 0x316436b4a6586be) (w 0x53c0aa81630e3a 0xc44520892894cf 0x4cc4e0864c8623 0x2aec1cf82c70686))) (q (q (w 0x2fd2163c7e30aa2 0x4c435b8aa580d2 0x2aec54e834304d6 0x33942c5839f0b12) (w 0x2ab668c875b0fc6 0x259c1638daf144d 0x339455687e30aa2 0x9945b942c78eb6)) (q (w 0x16244528a9d0aa3 0x153c452c7e3073e 0xb1e3ad8ce5058e 0x289e28285510a3d) (w 0xe7c2688cff12ce 0x289c5af4aad8fc6 0x29443c94a2789a2 0x15644a887370746)))))) (q (q (q (q (q (w 0x7dc2aa8e59108e 0xb9c30786351a06 0x12042bf864b0c82 0x346451383ff1092) (w 0xe7c268875b155a 0x1bf40b587e319ca 0x289e0558d7b102a 0xc5c1d18a110e6d)) (q (w 0x15fc4a88847155b 0xffc42485550026 0x153c40a80ab1af6 0xe7c26885590f26) (w 0x2ab2559c7e319ca 0x15fc4238951080e 0x2ac6bd85550026 0x15643c9854f102a))) (q (q (w 0x1f8c672839f09a2 0x192c1778860955b 0x113c52082a50e6e 0x90413586b7155a) (w 0x15643c98ab30a3e 0x33941cf84d1106a 0x205437e816b0fc6 0x289a430c0ab1af6)) (q (w 0x1d6c6728861114a 0x34642088e3490c3 0x2fd406d8069087a 0x159c19b86b70f26) (w 0x18d43f18ce5073e 0x361422b847f0c82 0x38dc40a8861107a 0xd8c2a885b8866f)))) (q (q (q (w 0x2a922a8c7e306c2 0x2e4415183430262 0x259c35b8d1907d6 0x13540ff851f17f2) (w 0xe7c5b9886704ca 0x1d6c2a88c730fc6 0x290a452c86119ca 0x1cdc4ec84631242)) (q (w 0xa1c15d82b91252 0x113423983431762 0x20f45fa83370766 0x20543f1839f10c2) (w 0x33943ad85511c6e 0x114219bc8a50f26 0x22245ef83371666 0x7fc3368b910c9a))) (q (q (w 0x1f8c67285510476 0x27040c843378eb6 0x11d41f58343052e 0xe7c11d81ff066e) (w 0x33943ad85510fc6 0x10a44d24337914a 0x1b6c00f819b075a 0x118c22b805b1382)) (q (w 0x22ec24082a51bb6 0x18417883750c1a 0x9a413589c51af6 0x1e4c45283370482) (w 0x1f8c1cf883d106a 0x21846398e37102a 0xb1c67285510b1e 0x380c36d405b8eb6))))) (q (q (q (q (w 0xdd463b8a2505ce 0x31cc1208265138a 0xb1c67285510b1e 0x2a40de884f1af6) (w 0x2194325860f0ac6 0x255422b847f0c86 0x20f43ad805b059a 0x8f471b881510c2)) (q (w 0x16c2b180a9037a 0x16e430883d102a 0x2e62030c4571029 0x16c2e3419b8346) (w 0x1044566851e858f 0x33941cf82c71a32 0x1c9c10543378fc6 0x1c840988a3f0412))) (q (q (w 0x33942dc8c73066e 0xcde02d87e30eb6 0x2a7451f85050411 0x11461cf85b90aae) (w 0x1f8c33680790025 0xcdc2288bf50156 0x46c3f1875b19ca 0xebc6fd433780b6)) (q (w 0x1e4c67081ad108e 0x375c6bd8b7312d2 0x9e4138827707f6 0x19c35b84151402) (w 0x1f8c3ad82c71a32 0x16c19b82410236 0x36140d68d4e858f 0xbc41d783ad108e)))) (q (q (q (w 0x46c3f1883d1bf6 0x290400943af80b6 0x25a43c983af08a3 0xfec6eb8d7b16e6) (w 0x9e41388277102a 0x346435b84151402 0x1d6c672807900ce 0xcdc120811b0fc6)) (q (w 0xb1e16386db00b6 0xebe0558ce508a1 0x2eba030c0610549 0x2a437680051382) (w 0x1d6c09885630aca 0xfac02c8a9088a3 0x2c9c1fd455191ce 0x1bb423c85510822))) (q (q (w 0x4c448884118ace 0xe7c40a883d08a2 0x1c843ad87e319ca 0x26e2336c05b058e) (w 0x1144208866d0aa2 0xb1c3908131107a 0x33941cf805b0eb6 0x28fa228c8150fc6)) (q (w 0x33fc5d6858d1bae 0x155c37684790aa2 0x1c8409884510ab2 0x1d6c6728337058e) (w 0x193202dc05b0fc6 0x115c43b42c7826a 0xec444583fa866f 0x1e40338d190d6e))))))))) (q (q (q (q (q (q (q (q (w 0xdf2228c7e319ca 0x8d61af823506a6 0xffc20283fb1a31 0x38dc02d8839090a) (w 0x2efc0cd85068cdb 0x19b617a866c8ddb 0xd4c5c08a9f0b1d 0x2dcc0da80308e4f)) (q (w 0x3bc393836106c6 0x19b436d803d08ce 0x33944a88953102a 0x114408d86ed0fc6) (w 0x7c1d9875b00b6 0x369a336c93d059a 0x141f884051a9a 0x1de42bf4861800e))) (q (q (w 0x2e3c1a5835f0b16 0xffc1e984750686 0xec41fd888707fa 0x38dc41c88611a32) (w 0x10dc3f1881501b6 0x2fbc1518ce50cda 0x16c228811b0dda 0x1de616680070eb6)) (q (w 0xf4c430875f1a31 0x159c0e088b5102a 0x19b421b80db0ef2 0x124416684510236) (w 0x1c71b805b1072 0x211c2738a5888a3 0xc41d083b5145e 0x46c36d81bd007a)))) (q (q (q (w 0x218403c80c7019a 0x16c41c8d19080a 0x1904428881508ae 0x156441e8d8500c2) (w 0x20d471b84510f26 0x9041ff895e819b 0x6f411e83fb0ac6 0x9408f8a0a876b)) (q (w 0xec41da811b1a1a 0x183c2e2892b019a 0x18437e864b0c8a 0x20d441187e10eaa) (w 0x361471b805b1072 0x15640798d7b107a 0x1e4c2b284510f26 0x4c454740cd88a2))) (q (q (w 0x82c0d182a281e7 0xed600380050dc2 0x255c0158a651385 0x5340a48da70192) (w 0x3cc54883b51666 0x339406687210262 0x1402d87e30eb6 0x1f8c672839f000e)) (q (w 0x11465cb864c819b 0x16c0668563008d 0xb1a273c559102a 0xd8c5b942c78266) (w 0x15d426b858f0cdb 0xd7402086b68ebf 0x179436d88bb022e 0x2c8c0f586630bba))))) (q (q (q (q (w 0x6b4126857f0b16 0x1de65a588928bbb 0xbbc2ee8a410db5 0x20543af877905ce) (w 0xe7c42386ed035a 0xa1c14b8b35015e 0x1f8c67286e10aaa 0x8bc71b805b1072)) (q (w 0x1d6c16384e70f26 0xd1a2eec0cd0c9a 0x17521a3c36303f6 0x141c5f78557176e) (w 0x177427380cd058e 0xd1a3afc75b00b6 0x343af81a30546 0x1d6c06682c70bba))) (q (q (w 0x1394331434789ce 0x24f2272c24d17ce 0x139471b883500c2 0x1834436892b1176) (w 0x20f43c286050c16 0xdac2738793068e 0x38dc02d8839106a 0x22a42bb85da868f)) (q (w 0x82c6eb8297061e 0x2adc117864d08a2 0xd1c3e1835f0686 0x11463ad80cd058e) (w 0x12342c482dd1029 0xd0c228800d03f6 0xd1c3e1835f156e 0x1d6c06682c700b6)))) (q (q (q (w 0x1a3c0ff8b5c83f7 0x46c06682c719ca 0x2ea16ec75b03f6 0x10e421f83df1546) (w 0x1904486863507e6 0xd1e2028be30746 0x11c41a385931a31 0x208c3f08755083a)) (q (w 0x38dc02d8839106a 0x33416e864d012a 0xd1e4238d85102a 0x96435b84131201) (w 0x2dcc1b9805f0482 0xd0c64a834b06c6 0x2fbc1318d7e87bf 0x16bc3768afb011e))) (q (q (w 0xffc35b85591bb2 0x12041ae883d1832 0x1f8c6728061054a 0x38dc02d8839106a) (w 0x205432681fb0236 0x1d6c06682dd1b0a 0x2dcc6a286da88a3 0x2e3c4f382e705de)) (q (w 0x5343c98bf514da 0x2cd414d8297015e 0x183c2fd83df050e 0xd1c5d784510c96) (w 0xb1c71b805b1072 0xe7c06682dd0c9a 0x35ec6c287e319ca 0xd1e3ad81fb0236)))))) (q (q (q (q (q (w 0x150c1b8834b0b1d 0xbc43258ac10c1e 0x1bb441e806108ae 0xd1c2b185550f26) (w 0x38dc02d88351b0a 0x1866bd88150eb6 0x118c2b9886f0549 0x255439b89d918c2)) (q (w 0xeb44d2895112a6 0x10dc2148561175e 0x33941cf881500c2 0x16c41c88350fc6) (w 0x19343ad82c71c6e 0xd0a030c0cd05ba 0x93e1af8ab7049e 0xb1c0fd811b00c2))) (q (q (w 0x16c3ad8ce5019a 0x1863258be280b7 0x16044198be31021 0x1aca066c64b00b6) (w 0x12041ff8407160a 0x192c02d858109a6 0x160464c80cd1022 0x2f8c41940cd80b6)) (q (w 0x9c435941fb948a 0xffc20384d10a42 0x16245f184811066 0x20440fd87db073e) (w 0x16043ad8ce506c6 0x397a0fdc64b00b6 0x282423f86d7089e 0xc9c1cf84d11022)))) (q (q (q (w 0x7ec06683610a9e 0x16043ed875b19ca 0x11fa066c64b00b6 0x160440881fb88ae) (w 0x192c0fd42a580b6 0x334152883685bb 0x336325805b0b02 0x2afa193c00d172d)) (q (w 0x149c3eb43478c6a 0x4745fa82ff142e 0xb8c07c87371bfa 0xd7c6bd834b01da) (w 0x16042ac88370eb6 0x3e62b28d8500b6 0xec01883b1073d 0x37f42938a1685c7))) (q (q (w 0xdc430286350ece 0x2fd4171873705fe 0xb9419d8da7029a 0x35ec1a58ce501f2) (w 0x36142ac883706be 0x6640dc85650412 0xd8c64c83270fb6 0x1d6c1b0805b0b02)) (q (w 0x5540988bf481f3 0x1be41af8d7b14ce 0xb8e3ad805b0b02 0x3e400280a91021) (w 0x156441b856305c6 0x204207cc05b0b02 0x1f4c5fa432795c6 0x149c19dc7670876))))) (q (q (q (q (w 0x1d6c6c28dfd13d2 0xf7e39b805b0b02 0x182431a88650aca 0x1cdc0b183710c0a) (w 0xd2c07c82e7061a 0xd8c64c835f1af6 0x20dc3ad86f906c2 0x3e602d85810ab2)) (q (w 0x39220e3c29b038d 0x66407682e50672 0x17440d9830d038e 0x326407c81b30fb6) (w 0xd8402d858106c6 0x18d419d40f98eb6 0x285c1b885270c0a 0x3e439b8dfd05fe))) (q (q (w 0xd2c17185651b0a 0x20dc3ad835f1af6 0x3e602d85810ab2 0x33c29886710875) (w 0x18d40858d8515d2 0x1e3c17783710c0a 0x160437c816301f2 0xd7c6bd834b00b6)) (q (w 0x20da0d9c5570eb6 0x16c2c081b3064e 0x1d6c1af8d7b0696 0xd2c6b888108367) (w 0x1d6c37c835f1af6 0x20dc178805b0b02 0x1e3c3ad835f1af6 0x71e02d858101f2)))) (q (q (q (w 0x34645d783a3074d 0xe7c209808c85c7 0x1a3c01f82e300be 0x90412c833d0d66) (w 0x1904307863506e6 0x35ec1a587db0c96 0xd841b18c9906be 0x71c2ab8d8501f2)) (q (w 0x33943ad81b30dae 0x11fc02d85811066 0xd7c6bd86f902d6 0x211c3ad805b0b02) (w 0x16e2171c1c70aaa 0x1f6c67282e304ca 0x1d6c1b083631932 0x2fd2171c05b0b02))) (q (q (w 0xe8c08e8131146e 0x155447388471522 0x155c1f88d850412 0x3e43c787db075e) (w 0x1be40b58363038e 0xb8c3ad835f1af6 0x16c2c081b30dae 0x71c7088832838f)) (q (w 0xd2c0b582e30236 0x1d6c37c835f1af6 0x1604408805b0b02 0x134c28f41c780b6) (w 0x2b1420580ba85c7 0x206c1ff82e31066 0x361205dc7d90e9a 0x15542b0883708ae))))))) (q (q (q (q (q (q (w 0xb8e0e3805b0b02 0x26ac193c4710899 0x15fa19dc56719ba 0xebe18f83a78b16) (w 0x7fc5a182e30676 0x33943f989b303ba 0xd841b18c990fb6 0x16040d986d701f2)) (q (w 0x1d6c0e3844f00b6 0x32640ee83ae85c7 0x6cc36b836106c6 0x16043ad81c7089e) (w 0x10cc419433b80b6 0x183445d81dd17c6 0xcec41b82f106e2 0x35ec1a587db19ca))) (q (q (w 0x98c07c878f06be 0x326417180690d66 0xd8402d858106c6 0x16c2c088110eb6) (w 0x2e24073819885c7 0x2fd4098868f029a 0xd8c64c87db05c6 0x6cc36b80f906c2)) (q (w 0xb8e3ad805b0b02 0xcee37c816b1021 0x19c5fa81310d25 0x115c00f82e30236) (w 0x71c19d80f91022 0x16c2c081b30dae 0xebe3ad835f1af6 0x51609880eb0289)))) (q (q (q (w 0x31448e800d0dc1 0x173c4d589a48817 0x111c1ed441391ce 0x2340ef81e3022e) (w 0xe7c534848107fe 0x2a443708051176e 0x1f6c20584130546 0x204422b801f05c6)) (q (w 0xbc41b8860d1176 0x113c19d80f90f1e 0x35ec1a58ce5038e 0xebc359803f06be) (w 0x1d6c1b083631932 0x16c2c081b30dae 0x17c2d8848080a3 0x1e406387f30772))) (q (q (w 0x4cc09a81410cfa 0xcec171811b023a 0x326401f835f1af6 0x1b5c3ad836106c6) (w 0x14402d85810366 0xebc359814517ea 0x181430685bd1176 0xbc422b8371003e)) (q (w 0x204407c878f0696 0x6cc36b81c70676 0x16043ad835f1af6 0x155c41b403f80b6) (w 0x16043ed839e80a3 0xe9a07ccce500b6 0x20dc18f80f909ae 0x1b5c0e3844f007e))))) (q (q (q (q (w 0xd841b18c990366 0xfe02d85810eb6 0x1cdc6fe82ff0cc1 0x2fd408e805b0b02) (w 0x3e66c2875b0262 0x20dc07c83051c05 0x31bc0de85650ab2 0x4d4099867d0346)) (q (w 0x16043ad803f0686 0xc3417241b380b6 0xe7a0dcc0ed0372 0x22a45c08ae70622) (w 0x3b40dc8c991bba 0x4cc33e83410fb6 0x20da0dcc343026a 0xd0c2ac856501f2))) (q (q (w 0x160401f81b30372 0x6ce672875b00b6 0x322a0dcc559106d 0x3774111820b1c3a) (w 0x2e040028ce5068a 0x71e01f875b052a 0x20dc0e3856501f1 0x15640d9805b0b02)) (q (w 0x71e2ac81c681f3 0x46c5f386470549 0x31cc11488330476 0x16c2c08837007e) (w 0x2cb43f942e389f6 0xe7c23a83a10746 0x3394292856b094e 0xb9602d85810fb6)))) (q (q (q (w 0x9dc0bf80c51171 0xb942b684c103d2 0xb8c64c8c8b0076 0x19642b182e1108e) (w 0xcfc14d836b10ca 0x2e0441b8d85038e 0x160407c82e70ab2 0x1d6c0d9829500b6)) (q (w 0x190c15242e1807e 0x16042ac883705c2 0x1aca170cd8500b6 0x90404183ff1a5e) (w 0x182432183750906 0x940de811a8107 0x85c0ea81970062 0xf4307837506e2))) (q (q (w 0xe7c32583a101a6 0x151c152843911b2 0x18dc2b885730a4e 0x2e04115808310ca) (w 0x1d3440d8ce5106e 0x16c2c087db0fb2 0x15640768005007e 0x16c2c0881105c2)) (q (w 0x71c08e80f9052a 0x4f43ad8d850366 0x204422b81b88107 0x361402d85810106) (w 0x71c0988bf50aca 0x2112041c75b0366 0x20c33e81350aca 0x16043ad81b30536)))))) (q (q (q (q (q (w 0x2fd2041c03f00b6 0x20c0a789431a6e 0x16043ad884f1af6 0x1424376408380b6) (w 0x171a076c75b0106 0x270468c808f04d6 0x3b44198a4517f2 0x4d433e836b007e)) (q (w 0x1d6c0988bf50266 0x16043ed8ce5073e 0x1bb2076c58900b6 0x1a43f983b10592) (w 0x19f404180ed0d66 0x4c45fa8133026a 0x1f6c672839f0eb6 0x3b602d858108ea))) (q (q (w 0x3e61d8888b1ca1 0x1b5c00f83b3126d 0x1f6c06380cb01b6 0x15f408b41b38f1e) (w 0x1134338803d0e4e 0x15ba0dcc44f0b1e 0x20cc268883705e2 0x39442608d19080a)) (q (w 0x1e3c0dc802707b6 0x3b42c78ae70a86 0x219446183ff007e 0x190423f844f0b7e) (w 0x11cc0d981410b7a 0x4d433e87db073e 0x47467280830266 0x4c45fa86f902aa)))) (q (q (q (w 0x16c2c088110eb6 0x36140668d1881db 0x171407683b30762 0xe7c23981b30282) (w 0x2fd437c867d02aa 0x4740998131026a 0x16043ed875b19ca 0x23a066c08300b6)) (q (w 0xed4639826b029a 0x1acc0028557068a 0xffc20284071066 0xfc1b580830eb6) (w 0x160440887db19ca 0x1c6d38d1900b6 0x3832076c005019a 0x20dc49488a10462))) (q (q (w 0xa1c48e85570882 0xe7c3c783431762 0x369c5d787db19ca 0x20c0668005000e) (w 0x17ec307875b007e 0x5ac07684810c96 0x16c2c086f91022 0x3346d38baf0892)) (q (w 0x163a076c007000a 0x6e61a186ed165e 0x1d6c00380ed1382 0xe7c01f80cd0106) (w 0x16c2c087db19ca 0x844105834481db 0x2e245fa8025032e 0xbbc17682e90dae))))) (q (q (q (q (w 0x1e3c3ec874d1036 0x25401f80cd0106 0x3b43ad8bad0cfa 0x71e08d805b0b02) (w 0x211c4de8555106d 0x18240d688cd10ca 0x1e3c1ba8d4f0c0a 0x1be4408816b0106)) (q (w 0x84608d805b0b02 0x23c41985051189 0x222c1088241049a 0x33945fa80670d66) (w 0x2eb46c2836b0fb6 0x46c02d85810eb6 0x31b40a6408f838e 0x90405d8836838f))) (q (q (w 0x11fc240837508ae 0x23341aa88bb0c0a 0x5ac53689a30bf2 0x351436b40bb81b6) (w 0x326405d82e705de 0xa1c057829713ce 0x23c6138c9b0686 0x2eb433e81c717ea)) (q (w 0x1e3c01f875b1b0a 0x33941cf80cd0106 0x160437c88110fb6 0xc9a047c0ed00b6) (w 0xe7c1d6884d110e 0xf94636867c8177 0x1d6c04780bb109a 0x1f6c672839f007e)))) (q (q (q (w 0x23e076805b0b02 0x1a3c1a185790cf9 0x34640e38d2a8177 0x3b404780bb0236) (w 0x160401f8083019a 0xd0a0e3c75b00b6 0x8463ad803f019a 0x51423f84630e6d)) (q (w 0x17e43598bf51176 0x2574450824b00f2 0x346437c881102d6 0x158442381ad050e) (w 0x84433e85510baa 0x23c05d811b038e 0x1d6c01f80cd01da 0x16c2c080830f1e))) (q (q (w 0x19f42a885d500a2 0x3b404780bb038e 0xfc02d85810eb6 0x1132028c0cd0106) (w 0x363417383df079a 0x2514134851f17be 0xfc37685091212 0x230c1ff80510f7e)) (q (w 0x113c2df863710ca 0x5042de864108fe 0x1f6c1cf84730366 0x20c09981350cfa) (w 0x2fd40ab811d19ca 0x204437c875b0262 0x1d1a047c05b0b02 0x8d413482671686)))))))) (q (q (q (q (q (w 0x1efc01f8c6f011e 0x6cc461847500a2 0x19f43ed839f08e6 0x33940418133026a) (w 0x1d6c0988bf502ae 0x16c2c086f91022 0x101c68c408f823a 0x2fac13c86b307f2)) (q (w 0x23c59782b71b36 0x6cc0ab88c307fe 0x11cc23a8bf50cfa 0x4740998131026a) (w 0x1443df80830eb6 0x20443ed8ce5073e 0x68c02d85810df2 0x101c43a86628177))) (q (q (w 0x26b42b08d19108e 0x1acc208811b0416 0x9e40a782b90156 0x2fac1bf81b90482) (w 0xd0c4a081eb052e 0xfc0d180bb156e 0x1443df80830f1e 0x1f6c672839f0eb6)) (q (w 0x2ee02d85811022 0x1bb46ee8b491245 0x375c2bb830e819b 0x2e0461b824f0416) (w 0x2e441f580cd06ee 0xe7c1a182a3001a 0x339404188670fb6 0x1443df803f0176)))) (q (q (q (w 0x3363ad805b0b02 0x10140bd80f90fe5 0x230c4198353063a 0x6cc62488f90446) (w 0xcfc5fa867d011e 0x4cc098813508e6 0x13240a780cd023a 0xe7c40880bb10ce)) (q (w 0x339404180510f7e 0x16c2c087db0eb6 0x127c6ee403f807e 0x16e157879680a3) (w 0x7b422b82db137d 0xd946d440838ad2 0x1a842c286b2811f 0x3362828dd28177))) (q (q (w 0x2ea076c0670175 0xfa07ccca300d2 0x156c50a41b38abe 0x71e2a9803e8373) (w 0x195a108c41d0d95 0x1be2118cc3913f6 0x8c211ac6e70b0a 0x5946f3823191ea)) (q (w 0x55c6cb81690176 0x93e6cf8235029e 0x53c1af89431ac1 0x337c0a18c6e854b) (w 0xa944a181531ac2 0x4a152c24f029e 0x156463440138156 0xae624e84da855f))))) (q (q (q (w 0xea20d4c1a918c9 0x68c1ce42db892a 0xb0605582c085c3 0x2c2144c2250511) (w 0x4b472640b18342 0xb9600687fc85c7 0x30f2054c5690151 0xe6c05843058022)) (q (w 0x3a620b80e88163 0x46a186c55d003d 0x8468a430f97b6 0x12c6628a6d0ae2) (w 0xc9e2ad803e8623 0x7c219dc8190a81 0x130c727439d818e 0x1f1413285730f82))) (q (q (w 0x183c33f8371170a 0x304421d863d0c6a 0x10dc152803f047a 0x2a641a58349192a) (w 0x10741a1835f0366 0x10dc01f881917a2 0x534015800b018e 0x10dc082803f0aa6)) (q (w 0x1a6a1d3c14d0366 0x5341d38015016e 0xd0c01f8553086e 0x10d404c8548874f) (w 0x17fc08682d5055a 0x16dc22e80cf05ea 0x18d433f863d0bf6 0x133)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,136905372663886),(11,107212048482320),(13,239478555724302879372056982676053456799775627191435274),(15,14362787926),(18,14942159963120948469778),(25,693282995252667918627511648273),(26,9740205157030922625030),(31,1982698),(35,9150666050926625734753),(36,132506923434160),(38,747805852612901954708832616486),(40,130304208887976),(41,13624508557),(43,842273747041992851),(45,128655746875456),(46,4787228079226556281432398797865098),(48,1945617167941230624),(50,963870386419859479),(61,100067303481398),(62,129754922918058),(63,7674750854956036858001),(65,1053959973032108121),(68,58034933307068459888246920),(69,936836693155201160),(71,1094506666551419061),(72,8486344547104015343750),(73,62871263855890825760309384),(75,708186330525489717430808944659),(76,849263441162063704976221536281),(78,4868357717641015141438580857700406),(79,134153372131437),(80,68623707732133345900019043124610875426),(81,282270278373146871828672757766),(84,1035928528602734689),(85,16712081601),(88,9187568535829147361433),(93,128655343878160),(95,13423362221),(100,8928940288138948984946),(102,1067481767030923376),(107,1085496718114963632),(111,931005871429744064899861381174),(113,105562780737569),(116,72845750530553640075468945),(118,1053944577050140703),(120,581900129672843494267743715462),(121,102816619421831),(124,1053955574985785375),(128,34155991763778153507848224),(129,963870386419859607),(131,1026919683100868776),(138,68915929883484764899557524),(140,7969822201140747640968),(141,1425454),(155,13087752350),(156,151046518514938761147261861910),(157,15839207605),(161,106114483224721),(162,968376734893416593),(168,52778772979737),(169,10604380193),(172,105563720712225),(193,80273610948643),(196,2028404386284037923462673126735878),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,7870367244415686452791706793541649),(203,14905419600110310195234),(204,873791246241448070),(205,1089973926376087722),(212,1026919682832433320),(215,86867928686625),(216,10847144907794660253702),(217,1917111),(220,133606367772774),(225,819750800968704134),(226,1035927981531660455),(227,2040042),(228,1035927981128999046),(229,1035927981531652230),(230,105563720261665),(232,289712427268365146958739079202),(233,133605898068155),(238,15637799081),(246,14362820694),(248,61056435924611024069853206),(249,2170465435547780508135207559380998),(250,10994736881380184383498),(253,1585333595798167584),(259,837765199746654346),(260,8929278091647650201771),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(264,15237960912789815353375),(272,579418809022215563668775583880),(277,15905955978),(278,8707655931444491026493),(280,8633913983998362853521),(282,15704997916),(283,1085496717980688559),(284,91282791770018201899229222),(287,11409866798),(295,15704997921),(296,125358889894095),(297,96722736381154319414001696),(318,8855301948225745174700),(320,1080969475564880016),(321,1072112596985051201050039861270),(324,9187320823554715820205),(329,11289920815357093109778),(334,11806461178465904492561),(336,837769598330101906),(337,1089971177462849682),(338,15704932385),(343,1121499673859096746),(344,1080966727188471920),(346,1085497268072161425),(348,9150670557827942711496),(352,9187564045425471668302),(355,1089973924563828850),(356,8892357578056055439554),(365,277330306866150144393750085666),(366,1945621565987807264),(367,6899906540717217079435),(368,1085470326950109358),(369,8412557569709665673355),(370,73148682898672905106964619),(384,1859799),(385,131953878524016),(386,129207918780555),(387,9150548929847785488473),(388,1117024663345430617),(389,8855401009271242760281),(390,16308944982),(391,127005405274158),(392,4192962067565624963148821973904522993954185243),(401,136905037275306),(403,1917159),(406,1072087206259336866963938205728),(410,113652751966364216383176756),(411,113643491678320666228826199),(413,8966135548799899549850),(414,851283145722814619),(419,15237537589268316872726),(422,1000285777286429109445917474850),(425,1117025764334076089),(428,247606446115881701997610811420),(430,1585329197751205905),(443,134156257861819),(460,122408203798455938494070850),(462,61056436167810351817744416),(466,12618036865563303231567),(467,579412462235454060163608281175),(469,12027736546106405347334),(475,127008023109834),(477,15054083459546891345990),(478,963883583378350214),(479,1035945575462789254),(480,1035945575865442438),(490,1085496718115152066),(496,1486246156249423882),(499,1058470171138973835),(512,13245271208861257801798),(516,131955220938833),(527,1271282688770091462077457424766480533688680471),(528,1080977723580022928),(529,11806461178467179749408),(530,1522279351851835410),(534,133055269986450),(536,1116992767508553756),(554,133053121257526),(559,74962330125735402235445422),(560,96718529974000387191210001),(562,1085468127255675049),(563,1026940026482081945),(567,927843787483856943),(578,299615645461932312132019552281),(580,194621209395299),(582,1099010266178748588),(583,136355885244595),(584,16242262243),(585,125903880405126),(587,1639370194860736556),(588,129207784300683),(600,14362001441),(601,131955288522896),(603,128106460790951),(606,109413622153383),(610,1085497817961980074),(611,111613048217778),(612,8412584595705812050080),(613,864777994169081873),(620,1080992019110232232),(622,1117024664621220008),(624,596758433233301089616807788576),(628,34155733365228339164610577),(638,269902968788123804504984715298),(640,1085496717980688557),(643,131957302050988),(646,1121515068297052238),(661,93696068076206599713513494),(662,13208386727914704101446),(669,133054867300538),(707,224308023345210),(712,14351864145614343323654),(714,14499438098204019736582),(715,14647012050793696149510),(716,14315123789751604543522),(717,74962330121231250302116012),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(721,279805884750272098667825020966),(722,279807093454649707523289243680),(723,3514655),(724,26296202859673312393682970),(726,100616052662407),(729,3449113),(730,3514649),(731,3547417),(733,837749804301860971),(734,3383583),(737,1116998272918749241),(738,3547423),(739,11677589535),(740,217710953578554),(741,129205167055014),(742,11806208971939305021472),(745,11031603344631304355874),(746,1089988771125354635),(748,3252579),(751,188022327369750),(753,3481903),(755,3547439),(756,3186995),(757,963869287847886934),(758,1089987120515678387),(759,129207180583113),(760,1589801458478759958),(761,129205167022126),(762,16624574910307145563291670),(765,3547447),(766,26296202859679909463449626),(767,13872496542762075086873),(768,9150512907648506642489),(769,80273610948675),(771,1117025762857664601),(775,3547457),(776,108202661326189092844003375),(777,133055269781590),(778,36574286156395326617550880),(779,19647258430245742634549270),(780,6899902034917492736139),(781,3318087),(784,3318091),(786,34156139369260888311283782),(788,3481935),(789,3514703),(792,3318099),(794,3383639),(795,3449175),(797,3514711),(799,711649014735487006),(803,3023201),(804,1035908187906162790),(806,1089951383434608754),(807,1080944184179867760),(808,80273610948636),(811,1053944577185104006),(812,3449191),(813,1400676665629884454),(817,11142297321521979711530),(819,1116972981198831736),(822,8929075414821414174834),(823,188030850195478),(826,3383667),(827,102815948292142),(828,222109201236019),(830,1053922586415644778),(832,15772278855),(833,15705358563),(836,2040035),(837,1859767),(838,4316799350066922192914),(839,8929066404873044705419),(840,11806208973589243494429),(843,83572548182049),(846,34156139369260888915304480),(853,1053969871657287846),(855,132506923598024),(863,684627416971264024),(864,12987052816778589241376),(869,15237406969485557424159),(871,9150449853946866901047),(880,8633918497494601515146),(881,13892198471),(888,963870383466553398),(897,1445717610041311280),(898,1121528809910419486),(914,871613158451873708387380494358),(917,819735405792378934),(919,837749804301860922),(921,864771402066083904),(922,34156139261156903793066016),(924,4464630027627306311705),(926,927821796849270862),(927,8965937322789081505846),(928,14315123807345938333762),(930,7121253952754528550958),(933,123616539322239865447612450),(935,118208238706823),(937,299615645461891771489036132384),(939,596758433233301074223644999712),(944,8892195431967533416464),(948,6715128301021855014966),(949,15704891488),(950,102266796138550),(951,1292599620019085344),(952,4169432588351221137440),(953,34155991763778151360233489),(954,58035339139943329654644769),(956,279794095989347741577211330592),(975,963872582959571002),(978,126456320385126),(1001,12550660119),(1007,8855301933373747224606),(1023,93697580623654449999962162),(1036,134706483388570),(1055,8486430102296889712670),(1056,1080969473349263407),(1057,12322934001327489499206),(1060,125358889902274),(1061,7896044216647773003834),(1062,13893189833),(1063,1581239),(1064,3383655),(1065,2629919),(1066,133606502006963),(1067,132504104575136),(1068,1117019159009239136),(1069,1117019161626460249),(1070,3088695),(1071,106394622792125097779666976),(1073,2941215),(1074,3449209),(1075,8929070911221921120426),(1076,11142342363015744405542),(1077,102265185525790),(1078,3383599),(1080,7969862735736417230984),(1081,36574286124865180886564896),(1083,13872496542763753201752),(1084,2892063),(1085,15839617219),(1086,170980568399904),(1087,36573843430029008950460454),(1088,8855148803293056737310),(1089,3481959),(1090,118211393175687),(1093,1026935627898699921),(1094,4464634536726706651192),(1095,133606502006965),(1096,3023151),(1097,11806425149669892284448),(1098,1080969471201878075),(1099,10738720915),(1100,87971601784967),(1101,12987016787981636935697),(1102,8965991420966902775942),(1103,118209782210714),(1104,11437526296992653131814),(1105,299615645646426784365235789894),(1107,7121280982050149761170),(1108,16375980203),(1109,132506923630800),(1110,111607544397852),(1111,132506923581642),(1112,869297544836251801),(1113,118210453299353),(1114,8560329705973458714759),(1115,963850593868234838),(1117,3514721),(1118,2892097),(1119,176478126473248),(1120,3449143),(1121,3579028655864109285398),(1123,80273610948704),(1124,1040449725315760209),(1125,106113543651481),(1126,3383607),(1127,1445722008624758840),(1128,11843201539279130247199),(1129,9150269686871960772624),(1130,2810167),(1131,16926990787607296603275286),(1132,26599578134303431016529942),(1133,26599578080260235488083990),(1134,3088727),(1135,1089957980906864719),(1136,7896026205551691227270),(1137,133057014612080),(1138,106114617548960),(1139,1053955575053140115),(1140,1117010367546597430),(1141,2892119),(1142,102815075917963),(1143,2941271),(1144,12684796050),(1145,1876156),(1146,87971601784979),(1147,842261101920067731),(1148,869297544769192109),(1149,106115422896282),(1150,3579064702805016444960),(1151,12550660246),(1153,136351925076083),(1154,73147613014526682844774447),(1155,1062978718233223343),(1157,118208238706835),(1158,3383631),(1159,579414578187675272742492520582),(1161,1085496716772778129),(1162,1035930175722233917),(1163,1089973372055986237),(1164,13208413754460270542886),(1165,12080865429),(1166,1466517),(1167,9150670557827942449320),(1170,1035930179480633371),(1171,132504171815088),(1172,65289410679054060817121415),(1173,3481969),(1174,1103488024195801248),(1175,11806208971939372072977),(1176,1089984367171985425),(1177,1062977067220336736),(1178,1035929631336022183),(1180,132506923434153),(1181,767579650770084912868771586086),(1183,1085495067438227601),(1184,102816753819802),(1185,12550668447),(1187,130304678641811),(1188,111613048217770),(1189,2028404384168011861222355525255174),(1190,13872496542762679066649),(1191,102816283836477),(1192,16711041110),(1194,7651115062),(1195,114363102060679),(1196,87421577379936),(1197,4464580488031405129753),(1198,36572404367797585294180384),(1199,911198831244116011604052148272),(1200,1116976274834137143),(1201,11843318655411645177888),(1202,1062955627549466784),(1203,1085492868549304514),(1205,132506923581647),(1206,118208171557011),(1207,129207046365319),(1208,10671570967),(1209,100615985512595),(1210,13208332681418425950255),(1211,16242229475),(1212,118211057238167),(1213,129207784136843),(1214,132506923598000),(1215,129207783759915),(1216,9150310227517561577527),(1217,15772278982),(1218,6862972516324592582815),(1219,13872496541113814548536),(1220,132506923581610),(1221,129205167063215),(1222,1058449279075737739),(1223,7084261359569871495198),(1224,596758130263976412567315087392),(1225,129207784521917),(1226,1116999922856960055),(1227,1117005966950203439),(1228,11437274089914821189654),(1229,12618009843415447429145),(1230,118211057508499),(1231,1053955573241077907),(1232,1117005965338992671),(1233,19647258430258388293386262),(1235,79171280035871),(1236,86871083057199),(1239,125358755668170),(1240,12685009069),(1241,11745444009),(1242,10738720791),(1243,1053944579131490459),(1245,15839232117),(1247,1117010367815032890),(1248,132505044328583),(1251,96218610188433),(1252,1085497268072218825),(1253,102816283967647),(1254,1597594),(1255,299615645461932316530066063377),(1256,1693488158186602552),(1257,130568453148416927244681254),(1258,129206710821018),(1259,5387070839945555353633),(1261,72846193157825370428661928),(1262,864770298594459695),(1263,133605092835482),(1264,133053793386560),(1265,10671538323),(1266,927847086018789423),(1269,1080981568514555993),(1270,8855365002462174257199),(1271,31435871654542306642878486),(1272,1062978719843836079),(1273,132506520658095),(1274,1058456975657222298),(1275,106115020226720),(1276,74960522106096258303393944),(1277,10738720907),(1278,8966176068551893532811),(1279,869297544030929050),(1281,12987016787981636993041),(1282,113262180851790),(1283,129206576603334),(1284,1585320400987095065),(1286,19647110851799450076315670),(1287,819750799357165599),(1288,29319661219450040407744537),(1289,157786428866592),(1290,128658297012326),(1291,36574286084320138514333728),(1292,103366643826847),(1293,8670992147220174094495),(1294,117570471175457090184601610),(1295,1585354490344382544),(1296,1544788004408262688),(1297,29319698144468883111936022),(1300,29319698112917294823981078),(1301,10551803340134145040406),(1302,87421443293329),(1303,29319698112943136233275424),(1304,1396214294534086678),(1305,68915671633577930871070874),(1306,13577312604388730871887),(1307,26599578080272879938953242),(1308,1585333595797717017),(1309,133054732910670),(1310,34156139337730741036646417),(1311,103366643761311),(1312,1121521666105032857),(1313,29319698004843549425926166),(1314,134156593365165),(1315,108211921663782136115421254),(1316,12617969311017995788313),(1317,4169450606599229603920),(1318,1085481872358973600),(1319,837768498281513075),(1320,12618009843414642122777),(1321,118208171556999),(1322,10551929453568162258970),(1323,111613383762090),(1324,13208413754460270772294),(1325,3579064714901120614422),(1326,129206576603275),(1327,3579064714900986707990),(1328,7416487435122425118868),(1329,8486466157489234174016),(1333,15772287183),(1334,11437373169657520209951),(1335,102264246001680),(1336,8670987639222433071242),(1337,36573843362462369485094944),(1338,134156190752941),(1339,111612981059762),(1340,98417029406867),(1341,100949475365906288218857546),(1342,96718234826095207838384153),(1343,1657421977235554384),(1344,1020120928945452853645846184016),(1345,72542670448848202592682128),(1346,1085473625619144864),(1347,1950143852950315030),(1348,96768365748270),(1349,34155991687204313848086545),(1350,3579064702805016444957),(1351,100615985512583),(1352,8929066404872709161106),(1353,8670987641971212140682),(1354,846849518089030855946956030024),(1355,11806353092076122865689),(1356,1116998272919207993),(1357,132506990485703),(1358,132506990485680),(1360,1117025214511390934),(1361,8296332496021207130562548075782162),(1363,1058448728716075162),(1364,1085473625417654417),(1365,100957481266335730660638790),(1367,176478126538784),(1368,3579064702805016510496),(1370,14352192925980401221638),(1371,106115422830746),(1373,16645005491),(1374,819750794995089425),(1376,4464634536726706454560),(1378,123616834470152191827386402),(1379,1053953924913266859),(1380,106115422896298),(1381,131953879081072),(1383,869297543158374545),(1384,8855486620551492485288),(1385,851282596369686674),(1388,873792346357121158),(1389,106114617491601),(1390,1058448728715944075),(1391,927841582420713503),(1392,819741998902067247),(1393,544988885588344857),(1394,819750794995089439),(1396,26296534923593984359268377),(1397,115462278439071),(1398,102816485294234),(1399,819754099772031030),(1400,132502896590993),(1401,1058449279075868826),(1403,87421510426771),(1404,10671562899),(1405,1035927981598785670),(1406,109413152407687),(1408,1094478076094881962),(1411,106114214731921),(1412,12214255649),(1413,106115020095641),(1414,819708462119526425),(1416,131957100322997),(1417,819708464468508697),(1418,36574175471422335722389542),(1419,896316391606640786),(1420,927841589400092719),(1421,127243907148985244444270679),(1422,869295894964723857),(1423,927841582420713489),(1424,4746613740603850056077746822660248),(1425,103366643761299),(1426,132505111339181),(1428,86871083065377),(1429,1067455927970775194),(1431,1103514961828012178),(1432,1117025214175502509),(1434,873796744135131270),(1435,3367548648892260790728930442054176270729756678),(1436,6789163015433742393479),(1437,132504104591530),(1438,873794544776331398),(1439,1695939),(1440,11806208973588706598929),(1441,125358218756290),(1442,129207784562858),(1443,19647258394225192691089440),(1444,8892357570357997478059),(1446,113259362123823),(1447,1089988771125084306),(1448,824246153319104598),(1449,8929282591399792197767),(1450,963870386017198219),(1452,9003092100536644108472),(1453,1035927976296177703),(1456,1080977169931173935),(1457,113260302041135),(1458,113260301647919),(1459,12617969311018801094687),(1460,927843788423544859),(1462,927847086958313519),(1463,129208120107143),(1464,8929021365024385925136),(1465,1089970077414260850),(1468,91819959640199),(1469,8412526042313250930856),(1471,810742502202261534),(1472,1117025764334076084),(1473,864790096045736000),(1475,972895730300797075),(1478,39880044870635198900265773264640671774),(1479,102816082665626),(1480,111063292403859),(1481,129207985717422),(1482,102816753819818),(1485,129207784399021),(1486,129207784300717),(1487,101716638163113),(1488,12416573609),(1489,1058470169864003754),(1491,16241942714),(1492,36574175471427282584936465),(1493,132506923630768),(1495,1053957775351300234),(1497,1089984369185931311),(1498,118210050646151),(1500,136905507045564),(1501,6494028621052332032136),(1502,55617229250799540561395848),(1504,869297544769216672),(1505,73753330280427306270163115),(1508,96768768680071),(1509,127005338452103),(1510,1058470170803527855),(1511,1058448728514551943),(1512,614092012926716688527108096178),(1513,3579060207452397182998),(1514,1121502421430042673),(1515,1099011914909237403),(1518,792729753094529159),(1519,96768768532615),(1520,1121502422638133417),(1521,1585329197751590944),(1522,13577348635934797389872),(1524,8892141388778314014750),(1525,106115422945456),(1526,1085473625619234985),(1527,136905036882101),(1528,8855504605810728960144),(1529,125358889885894),(1531,134156593750204),(1532,1085492868549197969),(1533,106115422871725),(1534,9150639020532969963609),(1535,7600716163088030679087),(1536,9150404799260976144438),(1537,1117024664621293736),(1538,117657945710681),(1539,136349643120727),(1541,5829855740962542395422),(1542,299615645461891771488432029721),(1543,873790147602374790),(1544,136353804386393),(1545,7896134288640320413774),(1546,118208171548817),(1547,128655814009000),(1548,1089954680358510679),(1549,106115221545133),(1550,129205569708205),(1551,7600743172038122463310),(1552,129204428857483),(1553,127004197142558),(1554,255044967790932805512935505942),(1556,1103511113872875695),(1557,8892199938323725557814),(1558,8855364996965891448886),(1559,819750800297426998),(1560,12987016787981637378080),(1561,3579028674007930372125),(1564,87421443252359),(1565,7896075758342134489233),(1566,129207918780610),(1567,74960522106096258035064984),(1570,72844643617810174343331871),(1571,869290946692645017),(1573,108202698242195238399959087),(1574,11812593703),(1576,70730646913613844503167147),(1577,864744459064320025),(1579,7121294487350735519774),(1581,8892389113697733558444),(1582,7158160955549053804682),(1583,15772278985),(1585,9150639029324163661929),(1587,1116991675178483832),(1589,129758144512155),(1590,103366643605651),(1591,8633923006042299809964),(1592,133053390389264),(1593,1117025764669620397),(1594,124806650757288),(1595,8412557571359201657000),(1596,1026919682631073959),(1598,9150548930945954291766),(1599,13872496542763753201720),(1600,869298643676774561),(1601,1117025764267008173),(1602,129206710657163),(1604,153824247165813226898073070772647151149090),(1605,74962330121231250302075052),(1606,864793942993674273),(1607,8855148803289835233310),(1608,102264782872600),(1609,11437499272096421175318),(1610,102816485359770),(1611,747778050492341194612722188326),(1614,1026919682631098536),(1615,927840490828922958),(1616,8486430115490425069607),(1617,128656686399566),(1618,15772459210),(1619,15704998003),(1620,1053944579467083944),(1621,133056343523430),(1622,12618036865013211848726),(1623,98967590600800),(1624,5387097863744826122273),(1625,6641602578040524382241),(1626,810742502202146832),(1627,1035926881885814886),(1628,106115221594272),(1629,9150620988537844391975),(1630,1116979577059926033),(1631,1116979578671136815),(1632,1121502422705283232),(1633,1094476967924981783),(1634,11437373169657520111647),(1635,1089950282311917615),(1637,129205167055017),(1638,13208395741161340067878),(1640,113256140496927),(1642,11806425149670160719904),(1643,87421510426759),(1644,1089957978893312047),(1645,11437247068317056942099),(1647,869298093920878737),(1648,2398324453952576544793),(1649,279794095952431733781381193750),(1651,11812552750),(1654,15772278865),(1655,837753097937174561),(1657,129205167054887),(1658,123617129618052973334986786),(1659,1058472918575931567),(1666,75263602025642968384438417),(1667,299615645461932311582263738393),(1672,1085496718316142761),(1675,9039449585004812107808),(1679,9150404794861318774800),(1680,792356585258722879859044245536),(1681,1080977170870698031),(1682,130305953980587),(1683,15839289450),(1686,129758144053387),(1688,7600716159789226647583),(1689,106114013339694),(1690,6641602578040926887983),(1692,34154552728566677006180377),(1694,34156139337725794375295008),(1695,4169450606599229530144),(1696,7084387477404552478753),(1697,34155733428283682287116320),(1699,927843789497942074),(1700,927843788423381039),(1701,36573585103541737923993632),(1703,240186664156269352916145717279),(1704,7711175889568714145814),(1705,1085462078800461854),(1707,15369371760),(1708,16175112241),(1709,235851754438688),(1710,282270278483854357868694290438),(1711,79171347292193),(1712,12886196257),(1713,113643491624268673533354039),(1714,13208332681419566997542),(1715,1094478076094881946),(1716,9150512902143969075257),(1717,74960116241692341310070841),(1718,36573585103541737924001824),(1719,98967590600732),(1721,1080962878159519856),(1722,113262583201825),(1723,129205704016046),(1724,132506923376816),(1726,105565599457344),(1727,1026919682966642856),(1728,837722860897443871),(1731,7158160953350030549130),(1732,1035914782559559727),(1733,133053390454808),(1735,931005871798895159290219675704),(1736,124807523311784),(1737,7158160953350030573706),(1738,136355146842232),(1739,128655343992862),(1740,7121240442505469870232),(1741,1099010266178789557),(1742,128655344189494),(1743,15704997984),(1744,1080963428250927248),(1745,8855364983771751915550),(1746,1058457524204880006),(1749,869297544030847121),(1752,255044967790932805512935850016),(1753,86871619936289),(1754,1085496718316282025),(1755,118210050842783),(1756,226505905602592),(1757,8855473044873370263623),(1758,9150512885652569923662),(1759,133053390503966),(1760,9150422813660022513722),(1761,106114483216529),(1762,8412584595156056244392),(1763,8486367031562886520896),(1764,927825092632231969),(1765,1080947480969617441),(1766,614090803521155593102628077624),(1767,927847080649941023),(1768,1035941170838364191),(1769,131957100331120),(1770,936857584748593199),(1771,1053939631262097546),(1773,8929151952371149709393),(1775,111225640025575111036100625),(1776,1117005966950203423),(1777,1058470170803527819),(1778,132503769030773),(1779,128655343943704),(1780,34155991763778151293124625),(1781,71032730740514567887077510),(1782,132506923581595),(1784,1089973376486047912),(1785,299615645461932316529529192465),(1786,299615645461932316529462083601),(1787,12483190880),(1788,16241868896),(1789,13423362229),(1791,106114751733806),(1792,7158178974346951868550),(1794,8486466127797655748697),(1795,8855473062466562695215),(1796,1089957978893312017),(1797,11806425149670160793647),(1798,96723215973969593341706272),(1799,932341339932147846),(1801,927843789497827386),(1802,58639839069354975732777094),(1803,8486322008206566809616),(1804,73450656103665879947215002),(1805,601709588411321238805166506118),(1806,132502896582791),(1808,1932106369059119136),(1809,7158178969948368552070),(1810,8855473083357954695207),(1811,131948912058401),(1812,8892258482369363951663),(1814,113262785183791),(1815,69521130744118721045905455),(1817,1090000316399501390),(1819,16241279009),(1820,73147133363158017295720562),(1821,8929093428119875035250),(1822,73147133322625620112515186),(1823,1089966776999886927),(1824,10671448097),(1826,1090000317004243058),(1833,7932964730244871307328),(1834,215419400557778545337688121373),(1835,70730646913613845308473515),(1836,9187505471138766872729),(1837,8929070911222122463402),(1840,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c821d3c131074d 0x4c450c834906c6 0xe9e21b81b3074e 0xea622b855b1975) (w 0x6b41d4855b101d 0x233431a82d70876 0x7c21d7c3710c0a 0xed63e287b908ae)) (q (w 0x7c412583a9168d 0x92e1d789811a3e 0x18d412588e90875 0x154c1da8d210c0a) (w 0x2bac0638173083a 0x1b8402c814d0292 0xa940d9803f0236 0xd7c1a583a7086e))) (q (q (w 0x4c41a481eb1432 0x335c57b818e8497 0x27341a4824b03fe 0x367a125c3a70262) (w 0xea622783a788fe 0x39c00380c5022e 0x77c1ba860d1176 0xf2c01843af8482)) (q (w 0x2ce40ec80e708da 0xe9a089c0e70226 0x46c230860d1176 0x5cc04180bb17ba) (w 0x8341d780c50226 0x1c00282a5033a 0x6cc6ce8d9505e2 0x17450180cc8227)))) (q (q (q (w 0x2ec230860d1176 0x140b98d9f0106 0x1c5de822f1b2a 0x22ec1d4405d81ce) (w 0xdc4062860d022e 0x2c546e940cd8696 0x328c50a8b310746 0xc41fd81ab0382)) (q (w 0x45c2368a6107a2 0x1c21b80c50106 0x15c21d4cd9501ce 0x5cc22782811bca) (w 0x21940628111022e 0x17412083750c12 0x32a406683a90236 0x10dc15281130642))) (q (q (w 0xbc4073800706d6 0x6cc1258d9d1b2a 0xec05f8ca880bb 0x92c005805d007a) (w 0x69c005839e8077 0x1cb41d182da807b 0x1a4421c857306ae 0x18d4432837106ea)) (q (w 0x192c32086430c1e 0x27046518235074e 0x1761e182a70a12 0xdd4449824119cd) (w 0x1746e98d9f155e 0x8345e8841d007a 0x20c01d81a30a9a 0xa9401f8d9505e2))))) (q (q (q (q (w 0x92c0d98d9d086e 0xfc2a9800b000a 0xf61778ac08077 0x17ec1b8832b05a9) (w 0x10ec31e80990c1e 0xf42a18bd1083a 0x71c6ca8bfd1b3e 0xec6f380cf05de)) (q (w 0xa9401f85230016 0x6cc1258d9d086e 0xf631a8db88077 0x166202ec45714b5) (w 0x1cb439780bf956a 0x1d3405f867c819b 0x2ea05fc0cd0b0a 0x8d2066c255145a))) (q (q (w 0x16143d1411386aa 0x16143cc42559036 0x2aba16dc7d90503 0x33405f43a788ae) (w 0xe9c1b88375042e 0x6e205fc2db04aa 0xb4c21c8573094a 0xab4466863510ca)) (q (w 0xdc450b86050c12 0x3746f380bf0226 0x17406380cf01aa 0xbc401f841d0856) (w 0xe542a040bf88ae 0x2fc68b80cd97a2 0x10dc152803f08ae 0x36746ca82f10076)))) (q (q (q (w 0x92c6cf81b30496 0x266a01dc03f0aa6 0x92c6ce82a5007a 0x345a05fc4590366) (w 0xfc6ca80cd05ea 0x6cc6ce8437054a 0x154c089c41d08b2 0x2fe125803f017e)) (q (w 0x6e618c83131951 0x9d408d8df51ba5 0xdfc1c18c17188e 0x215c4e78dd2855b) (w 0x285415682e70372 0x71c6ca84570ab6 0x379c0ba82310176 0x16c152803f017e))) (q (q (w 0x92c6cf824b0076 0xb9c2c5837e8077 0x1074066854310e6 0x120c320863516ce) (w 0xffc0e38d9508ae 0x365c21b82a5007e 0x367c0d98d9d0076 0x2ec6f98dd2817f)) (q (w 0x305c120827304ea 0x256a0dcc37f0706 0x92e0d682318986 0x293408d8de71ba6) (w 0x156c50a8ba10632 0xab601f85531b2a 0x32a43b981430175 0x6e46e98b110986)))))) (q (q (q (q (q (w 0x156c50a85531b2a 0x305c1c08241007e 0x9e4076811a874f 0x305c1c083a704d2) (w 0x365422b81b9055a 0xfc2ad8553142a 0x36746cb8d9f017e 0x2fe01d82a50366)) (q (w 0x31bc2a682691b35 0x23cc1c0821d0992 0xfc05f835f1592 0xd0c0e98bd6817f) (w 0x115c56040ed86be 0x9845cf8bea8373 0x2b244798c6f193a 0xd7c01f80ed0a9a))) (q (q (w 0x1e5465d85a8855b 0x46c3b581b90e46 0xab447c81f705ce 0x3b42a1854b0ab6) (w 0xd7c5648343023a 0xec15281b3007e 0x129403381b0855b 0x175c16c856d0176)) (q (w 0x1674051854302f2 0xbac17980cd1bce 0x1cb420e81130046 0x10f4090811f0622) (w 0x219452a8a2b16ce 0x190c2e285fb0c6a 0x115c23f864b0c82 0x367c11a81c71b2a)))) (q (q (q (w 0x10dc152803f0a46 0x365c06d82db017e 0x6cc1568d9d0076 0x107402e8d9e8177) (w 0xec6cb80db054a 0x20a02ec1b31b3a 0xaac4a540bf886e 0x2940258023030a)) (q (w 0x2d9c21e8217039e 0xdd452a82d705aa 0x183c2e285fb0c6a 0x285c2b886870cfe) (w 0x1740668543017e 0xa9401f856905e2 0x16c16d8255086e 0xec6cb80db0176))) (q (q (w 0x365202ec1b31b3a 0x17601f805d0aa6 0x2fe1b1836118e9 0x44e08d8c511341) (w 0x6c603489c70d71 0x6d40d88b430ff1 0x319c08981ff031e 0xd0c64a834906c6)) (q (w 0xe4c21b847308e2 0x10ac01d87231052 0x71c02e803f0ab6 0x205c6a883f48227) (w 0x20a41cf84750762 0x6c6391811d0fce 0x95654e826b1bad 0x2f8c034883b0d72))))) (q (q (q (q (w 0x162c2c48341102e 0xfc2a987f9054a 0x16f432081b1073e 0x4d40998a550cce) (w 0x33406d8819023a 0x20a439187950fce 0x6cc01f81130aa6 0x17401d8437054a)) (q (w 0x26540dc88c68227 0x15a41cf800b0f02 0x1a7a0d8c133026a 0x1e1c034809d04aa) (w 0x2762b4878d11d2 0x90426084c31265 0x203c2e183750ade 0x181432081fb0f72))) (q (q (w 0x29542df85bd10ca 0x162c2c48341013a 0x2ec15281b30362 0x4742ad84a10a86) (w 0x10dc0668819026a 0x17401f81130ad2 0xbc40dc8714813b 0x6cc04e87070e16)) (q (w 0x150c05d803b054a 0x44c2b48437019a 0x263c383409d807e 0x1df406d83b48363) (w 0x1c2c6b6871484ab 0x203c06d8cac855b 0x18d445d81fb0f0e 0x952175c6050c1a)))) (q (q (q (w 0x15a415682eb06e2 0x6cc01f855b129e 0x17405d803b054a 0x11c4239841d0226) (w 0x1cfc21c4255813a 0x7c432080db0c6a 0x170c0d8845703f6 0xa940d9803f04aa)) (q (w 0x44c2b480bb0076 0x2742388473083a 0x95640c80cc813b 0x29545b3811d083a) (w 0x192c32085c50c6a 0xfc3dc845703f6 0x15a402e8437054a 0x2ec0d9877d0226))) (q (q (w 0xbae25283aa855b 0xbae17580a7087d 0xfc238847504a9 0x44c21b856900ba) (w 0x1e043c1839f109a 0xbce04e81b30f16 0x18f43e785fb0621 0x11c45b388d903e2)) (q (w 0x150c066841d08e6 0xa9401f85230ae2 0x15a402e8329086e 0xab417982f101b6) (w 0x8c6ae43118226 0x29b4337843d0096 0x17ec31a837114aa 0x1a1c33f860f0b8a))))))) (q (q (q (q (q (q (w 0xa9401f85230622 0x36c02e8329086e 0x44c15682f305e2 0x12c01080a28623) (w 0x29546628a6d06aa 0x183c2e285fb06e2 0x213423882548043 0xa9401f8a55023a)) (q (w 0xbcc2b4805d086e 0x115c3e8880d073e 0xbaa12ac1130622 0x17a419a82930002) (w 0x16842cc861b0cf6 0x73c1558357032e 0x3314536837106ea 0x16fc2de88c10c0a))) (q (q (w 0x1a1c12a82f101b6 0x1d0c37980210c7a 0x115c22d880b0f9e 0xa9401f85230622) (w 0xbc404e805d0652 0x608982ad05e6 0x1bbc0fd80210c95 0xbc400087c70fd6)) (q (w 0xfc29182ad05e6 0x44c02e8329054a 0xa9416e4001813a 0x1a3445041978226) (w 0x10ec54a80d5094a 0x18741dd841d078a 0x7542a185a1019a 0x18d443285730ae2)))) (q (q (q (w 0xd540fd86410c86 0x1741948437007e 0x1c5c38087070ad2 0x85c2fd8457013a) (w 0x65c307837106ea 0x44c00081b10e16 0xa940d9803b0176 0xec00086df0e2a)) (q (w 0xee17a8ac08003 0xfc0d980010619 0xd7c4798dc480bb 0x36cc0a886d0813b) (w 0x1c5451c87228177 0x1b1417f87ae8227 0x65e0d8872282a3 0x20ea0d8c6cf0ef5))) (q (q (w 0x73e3c887c105e2 0x1f020eac2ff0909 0x1ef43e286c71a0e 0x2ea210bc7b90f6a) (w 0x1c7c34c825585ea 0x1c6c38387230d7a 0x2e3439142938e2a 0x36f460642a58e36)) (q (w 0x1fc43fa86cd0ff2 0xab617a8d068557 0x268a175c26513b5 0x14427c42f385e2) (w 0x4ac399405189e2 0x36ec3fa430d825e 0x10f40678d8a8623 0x1dea19ac44f1482))))) (q (q (q (q (w 0x210c47143a788aa 0xf5431c8df90c52 0xe441ee83a7066a 0xfc1f18a3b0746) (w 0x32ac2ac8557003e 0x6946f843a98aaa 0x35021d5c1a70342 0x288c287814f17aa)) (q (w 0x18e420280cf1256 0x290419a8df91b16 0xe9c227879b0f56 0xea427884ff09f6) (w 0xe8c01f86890756 0x32ac2ac8557003e 0x190461843af8aaa 0x38dc19a8df90c6a))) (q (q (w 0xcd62c187e31072 0x32ac22783a3075e 0x155c00f83a70aaa 0xea427884ff0ab2) (w 0xebe01f86890756 0x39142c1879b1091 0xeac1d4803f07f2 0x1e5c0a78cb8876b)) (q (w 0x10140678a111446 0x1eac5208df91b16 0xe9c2bd844f0f36 0x7c1d184f109fe) (w 0x155465585590aae 0xed451d83af00a2 0xeac1d4803f0d12 0xed451d83a3066a)))) (q (q (q (w 0xe9c00f84f109fe 0x1a242ab83a91956 0xeac01f85550ab2 0x2c2c3cb4335889e) (w 0x1b9c0b2816b1b16 0xea60a78e370b06 0xf3469f8a071475 0xebe01f84c107a6)) (q (w 0x1eb442585310875 0x2a5c3e143b58c26 0xb541da8c930656 0x190430785fb0c6a) (w 0x362c0678a090c96 0x15fc1738315062e 0x2fdc27d88e3075e 0xeac01f839f0b1e))) (q (q (w 0x15641d3854f174e 0xea42ab8613066a 0x4c1f18ad0862f 0x67c19a803f1476) (w 0x13441cf40138aaa 0x2aac1f68734875f 0x19543108a7b158a 0x214425384890ca6)) (q (w 0xed620283a3121a 0xed41dcc64117c5 0x137c3aa88230f86 0x14b421f43b5807e) (w 0x31c1dc863510a2 0x1e5c5088d8b022e 0x10141ec83b50b06 0xe8c1d788e309b2)))))) (q (q (q (q (q (w 0xafc2bf84c10026 0xc5c1a58365058a 0x67c5d383ab0752 0x15641d3854f054e) (w 0x184c2aa8cab066a 0xe7a009cdf90aae 0x13ca153cba70756 0x37c428185751152)) (q (w 0xa9c26784d712ee 0x2f4a153c013007e 0x287c64b4317819e 0x18b448685e70c82) (w 0x1441ee847514f6 0x1ac63843a9880a 0xdf40d683a8875f 0x15dc65583a70c26))) (q (q (w 0x15542ac86890aae 0x35fc0f588e31476 0x7e408d88a90756 0x4c6f8821f1bf2) (w 0xfc1cf8c5f007e 0x37e20fcc3ab174e 0xf8c51d83dd14f6 0x7e419143a9807e)) (q (w 0x4c01f8df10a06 0x38dc2c18cee83f3 0x10ec2988916876b 0x17ec31a8a9705aa) (w 0x282432586410c1e 0x155c30980cf08b2 0x362c4f083b51bf2 0xe9c173831f0636)))) (q (q (q (w 0x46218dc1f90ab2 0x2f8c6c5814f008a 0x10141d18641062e 0xf8c1d48a3b121a) (w 0xfc2c48df909e2 0x6d60da811a808b 0x32ac3098045073d 0x15fc2aa86890aae)) (q (w 0x7e42ac83a70636 0xcd41d588e3054e 0x316a022c013174e 0xc8c6bf821d04ca) (w 0x13fc1cf8a9d0d12 0xeac5d38013008a 0x33c36a4013807e 0x1161d2843b0f1a))) (q (q (w 0x1bcc3dc81670d59 0x10143da40e381c6 0x10143d541678f82 0x4e2a9801283f3) (w 0x10143f88be50ff1 0x23ac1d242a78a1e 0x15740f6431b9862 0x12dc1fd431f88ae)) (q (w 0x37e63e80de8647 0x205a19ac28700b9 0xa6426443a782d6 0x2f021d4c343068a) (w 0x35466d43b5862a 0x2334295843a8773 0xa6402e43c38c6a 0x5ac36343c5807e))))) (q (q (q (q (w 0x1bca1e5c6bb0da2 0x17f438a416382c6 0x159454c43d18f0e 0x1f143de86c71a0e) (w 0xe7a1e9c9e1191a 0x22ac3e043d58bde 0xfae18084f887bf 0x2bc444c80e115b1)) (q (w 0x9ea1f6ca2d0292 0x2a9a1fac0491272 0x130c1ef440b913a 0x26ec2b643df8982) (w 0x178464e886506c2 0x8e44c484ff1272 0x33342b642399736 0x28d2208c8650cb2))) (q (q (w 0x17843358c9712fe 0x27741e981450822 0x1ee41ef82390f82 0xc043dd803f13c2) (w 0x15743e185570f8a 0x1df42b087bd035a 0x23fa11cc7b50aca 0x81464b83d39ca6)) (q (w 0x142c27d84f303d6 0x15843de81ad0602 0x278401f85650efa 0xf4c5b643df8aba) (w 0xf4e3e08989040a 0x10442f0866b07be 0x6b42ab87c50602 0x15943be85610f7a)))) (q (q (q (w 0x278401f823907fe 0xf4a11cc55d0f86 0xfc4f082390986 0x1ef42ab87c50602) (w 0xfa11cc55d0ac2 0x1ecc3dd83d3987a 0x10465b683df8aba 0x51436384630f71)) (q (w 0x1f144ee89e10472 0x1ed4208855d0aae 0xd6c6b3414587be 0xf7e1ad8b008473) (w 0x25dc278849f1685 0x2c2af83e316de 0x8866eb82208823 0x10462af8411007d))) (q (q (w 0x200441886c1101d 0xdc4120822c8827 0x694654422d86ea 0x32944b344338342) (w 0x46a21ac3e307f2 0x934080443f9366 0x110659f818e8203 0x111e1f18ca50609)) (q (w 0x13e40c9813300ad 0x3854345899280af 0x10441f18447139a 0x1102228c55f007e) (w 0x111c02b84510266 0x10442af803f07c6 0xeac5d38c3c80af 0x15e2af8057007e)))))))) (q (q (q (q (q (q (q (w 0x1cbc2c28b450cf9 0x22ec0fd43ab8326 0x114631a84388883 0x115605b80b313a9) (w 0x1372048c0050121 0x224a0f3c3d903ce 0x256c40b446192c6 0x7b2236c7870da2)) (q (w 0x18c421244739336 0xb5405384858cf2 0x192c2fd80cf1336 0x29da053c6410c6a) (w 0xd7c1bb8b81057a 0x247a24ac03f09fe 0x9a40eecbab03ba 0x13c41f48495040e))) (q (q (w 0x155c64184ff1312 0x81e01f83010ac2 0x53224ac2011795 0x275401f449d816a) (w 0xfc61e87f6894b 0x12de3f1882500f2 0x33b43fb44cf8eee 0x134e66084c889a3)) (q (w 0x4c40a48c3d1209 0x1ddc3f18825007e 0x1f8c41283d289b3 0x1c8226dc7f707a7) (w 0x12de3bb84d9096e 0x13663bb83f11209 0x2ce46d2858d09e9 0x38ec1bf83651be2)))) (q (q (q (w 0xfc0098c8311ea 0x29e21780a689cb 0x158431a88071336 0x30c4439882f0c82) (w 0x118c71b8405055a 0x12bc2b344e785ea 0x9e4103845f1756 0x1b6c66384e71072)) (q (w 0x320c26c898509ca 0x1ddc01f8013107a 0x336425b884f0f26 0x2a4a103c8150eee) (w 0x12e44c14305860a 0x12dc412830512ee 0x81e01f82070fee 0x12de47a89fb0c99))) (q (q (w 0x22ec2418c3109a1 0x1ddc449860d007e 0x81c3e182ff02de 0xd2c5fb44d188c6) (w 0x2b0457184d98a86 0x118c2688839007e 0x1f0c36d816f05fe 0x2fe402442ff840e)) (q (w 0x1f8c41283750482 0xfc10387c302de 0xbbc2ac879289a3 0x134610387c309a2) (w 0x34f410d85a10b0d 0xbdc3c980570fee 0x224c53e8cd505f6 0x192c30784d11072))))) (q (q (q (q (w 0x1ddc411875508fe 0x137c10387c302de 0xbde0098329007e 0x1b6c17b8c1912a1) (w 0x24ba17bc2ff107a 0x1f0c0b782ef117e 0x1e4c6768777040e 0x1b6c3fb803f00ae)) (q (w 0xbdc71f82f70d6e 0x115c21e42f7902a 0x2c9463942fb8746 0x30e425b42ff87ea) (w 0x133c39082f702e6 0x12de3bb8bb307eb 0x263409880c90299 0x81c3e1834b122e))) (q (q (w 0x326267872105ee 0x20e406488bf19a9 0x209425b803f12ce 0xffc71b88150fc6) (w 0x3263bb82070f86 0x1adc01f806b1c65 0x326064877707ea 0x311c1bf88e51c71)) (q (w 0x25da103c0c902ea 0x139c41e42f78976 0xf8c25943f58026 0x80452b8bcc8967) (w 0xfbe1f784fc896f 0x3455382df1521 0x2a9a16fc0c903fe 0x1f8c3268b350166)))) (q (q (q (w 0xb7c059c0c9179e 0x25ec17b85ca85bf 0xfc06480b305be 0xb7e17a82d68167) (w 0x19b217bc45d1491 0x209406b44cf86c2 0x376a06bc03f0fc6 0x2a6c61983ff140e)) (q (w 0x1f0c1cf88150dfa 0x35c120826904d6 0x1f8c412803f09fe 0x14ec3fb44d18192) (w 0x1bf461983ff080a 0x134441c8329102a 0x12ca272c2410f86 0x1394268803f04ce))) (q (q (w 0xbd405344e78192 0x1b6c403894d1336 0x1a439082070ac2 0x15a44af84e70fee) (w 0xd9442787930482 0x103c130825b16e6 0x191449586410c6a 0x20541ae864310ca)) (q (w 0xdac5b884d11072 0x20f2053c0c909ca 0x29e19480a70026 0x2dca103c201007d) (w 0x98c5b944d19996 0x2a212ec0c904ba 0x6fc05444e58ac6 0xc8c11e41bf837a)))))) (q (q (q (q (q (w 0x262c06443238a3e 0x5e40ba88de89cf 0x320c1fa86db1c7a 0x35c41c84e70026) (w 0x213c3c983d30fee 0x101445f43d3807e 0x1a44178895487eb 0x136a273c4371c6e)) (q (w 0x1bf441e84e707ea 0x1f0c71b87ad0026 0x17b44ea44db87a6 0x136a273c03f00ae) (w 0x136e064803f1316 0x35e26d80d71071 0x1e4a26dce3703f5 0x1a4411e82f1037e))) (q (q (w 0x38dc26d864b0c1e 0x20f437e87ad0192 0x201c1e987c30026 0x32401f898b01ae) (w 0x35c1b0825c81af 0x67c1ad828487a7 0x32428484d1044a 0x35c1e98225007e)) (q (w 0x20e413284ce850b 0xa1606b80c9050a 0x219c35b84111261 0x2bcc16380d704ba) (w 0x8041428a3f0e42 0xb621adc0c9007e 0x29542df88c119e6 0xd6c14a879301b6)))) (q (q (q (w 0xd04143811d1c6e 0x2bcc1008a3f0e42 0xd6e064803f050a 0xa141008a3f1c11) (w 0x45a1e9c0c9007e 0x257436d883d08d2 0x172c0d5802919c2 0xfc71b80c916e2)) (q (w 0xaec3c980b30482 0x1adc12e8295172a 0x201c4b787f707a6 0xb1c143872106b6) (w 0xa145798341147e 0x35c01f80c90402 0x35c71b80a68167 0x1c92053c0b30f5a))) (q (q (w 0x16fc2de86370c82 0x29e05388148167 0x29a064c55d007d 0x154c05340d78ab6) (w 0xa161b583ca84bb 0x1afa14ac55d014d 0x36cc4fd874f1216 0xd72163c6d1029e)) (q (w 0x1534076435b8c82 0x28cc0ec833f013a 0x8ec11e835f11e6 0xd761af837d17f6) (w 0x2741ef854d1785 0xd74134826104b6 0xe445e6425b86be 0x4d4579435d872a))))) (q (q (q (q (w 0x12540c843d386be 0xd7425b897707a6 0x123410083411646 0x646134825b06be) (w 0x64415e8c2900b9 0x396a0c8c261013a 0x6441be884f040e 0x66a0c8c35f04b6)) (q (w 0x213c12d819103ee 0x81e5a6811a8323 0x213c0cd81fd007d 0x8742a58c3e84b7) (w 0x9861af884f1152 0xdfc1c0828913f1 0xa260d1835f109e 0x23cc0ba81310751))) (q (q (w 0x1c8a1e9c25b06be 0xf440dc87950bfa 0x1ae40ae881687bf 0x217453644118e46) (w 0x57422b869f0ae2 0x115c446415d934e 0x10440ae87151102 0x163c143854307be)) (q (w 0xc74114811d0682 0xea46d584c905ce 0x7c1bf8381150a 0x96c0d1835f11e6) (w 0xf4c0c8884f0236 0xea62fe8a0e82bb 0x46c00f81b91351 0x5e40a783d30322)))) (q (q (q (w 0xf7e42782e702ba 0x323c34c8a3d0e3d 0x4741e884570752 0x22a427d828713fe) (w 0x150c1bb8a4501da 0x96c1af801f07be 0xf4c0c8884f0236 0xb9c0ae8179029e)) (q (w 0x64408d831d197e 0x5760ae817907a6 0x23e45f5822910a9 0x57612d835f02ba) (w 0x2fac1368a3f02f5 0x96c0ae82610512 0x154c192422986be 0x574114819d0346))) (q (q (w 0x2f820aec84f04b6 0x574114c09d1b32 0x154c42788670992 0x96e2a7835f11e6) (w 0x219c15184ed1721 0x12341bb884f0aa6 0x2ac1af815d04b6 0x13b419f8b4e84c3)) (q (w 0x9b452b84f884db 0x1a242a98261052e 0x57412d848d06ee 0x30a130c0ab06be) (w 0xc5416540c3815a 0xd0426980c30452 0x23cc12d82610686 0x2862061c15d06be))))))) (q (q (q (q (q (q (w 0x13b4575422986be 0xddc42788670bda 0x96e055835f091a 0x2fac1bf817717e1) (w 0x8a412d819f056e 0x8a6055835f06ee 0x2864597833f0939 0x30c114854f10ce)) (q (w 0x5740c8835f109e 0x36845f540c38aa6 0xd7c42788671cb6 0x1c8c125871a8453) (w 0x96e35e87070e3e 0x159a04fc543013d 0x27e416182b701da 0x30c1af884f06fe))) (q (q (w 0x1b34650823084c3 0x1fd43c187f10ff2 0x153414c80ec8463 0xa2659f8c3c84db) (w 0x203c40984c308d9 0xa22161c81716b6 0x1e4118835f11e6 0x30c0c8811b04b6)) (q (w 0x11e2144c84f003e 0x50408e8ab7158e 0x123c23f864b0b8a 0x30441af8289091a) (w 0xb0c0ae8261029e 0x64408d825b00ca 0xa26427801f0186 0xd0c08e8a130281)))) (q (q (q (w 0xd7c032825b0512 0xb0c130814f1822 0x7c06181910236 0xf94105425b909e) (w 0x4c451f81f107c6 0x53c608815d06be 0x64408d82c304c2 0x96c427801f0186)) (q (w 0x1b6406787908513 0x1a546ef86d48597 0x377c34f43158dba 0xc5406787950f1a) (w 0x96c3e98288864b 0xc9619282ca8513 0x381c2ff809f054d 0xe8c18a878d1062))) (q (q (w 0x21941928a230622 0x120c32286431256 0x5dc14482310812 0x7c08d82c304b6) (w 0x9840a78c11109e 0x19204fc1910186 0x96e42782318fa6 0x20440f980810cc5)) (q (w 0x9b404e827512fa 0x1ab406080330ace 0xd7c47981770de6 0x1f3c405880f02ba) (w 0x1e1c17a810f021a 0xce0a78817109e 0x7ac2d580350cc5 0x12c0338ab70b2a))))) (q (q (q (q (w 0xcc38a88d7023a 0x10ec04d83c7003a 0x18ec086810f087a 0x17dc2fc85e30b6a) (w 0x1e1c36882f505ae 0x2d6c40787430f9e 0x27c08d814f102e 0x7c0618c1104c2)) (q (w 0x7612d8191109e 0xdf40f282e10139 0xce1af8279127e 0x9d404e826d0acd) (w 0x57442782e717d6 0x147c1ff847c806b 0x27413a837d03ca 0xd7c427856704da))) (q (q (w 0x17e445d808182ba 0x53c0d6803505ae 0x30c608809f0236 0x98400e825b0322) (w 0xa1c2a180ec806b 0x17ec43282d5129a 0x20432586430ace 0xd441882f5109e)) (q (w 0x3044130809f029e 0xd600e825b0186 0xb5c04e82e717d9 0x192c2b385fb04da) (w 0x96c0a7815d0102 0xd436a81ad003a 0x3044130809f0236 0xd60c8884f0186)))) (q (q (q (w 0x27c0ae803302f5 0x1c1c56f819104c2 0x213c01a81910236 0xe8c2038a228103) (w 0x25f46288a3e8183 0x1e0c2b3826d1856 0x2040bb869f0182 0x96c00e80350f1a)) (q (w 0x3044130814f013e 0x6441af88f3003e 0x7642780c302ba 0x28fc0f883e30411) (w 0x6441af855b0262 0x7400f8c0102ba 0x30bc01ac0c3109e 0x1b0c0c8869f02da))) (q (q (w 0x1232040c84f0f06 0x27e6378c8b057a 0x2ce08e80b30281 0x156c04f83e303e2) (w 0x30041af80350e0e 0xcc061801d003e 0x6440ae87830102 0x213c3618b0d109e)) (q (w 0x213c118884f0f0e 0x4c45c88b4e8067 0x6444278abc806b 0x206427869f0066) (w 0x27e44a0813115c1 0xcc061835f06fe 0x43e0c8884f0eba 0x204087817715c1)))))) (q (q (q (q (q (w 0x644427875d0066 0x10f41d086aa8067 0xa1c16a85f90c76 0x166a040cd1118de) (w 0x43e637848d0a6e 0x295435e87390e45 0xb541438343023a 0x10f431e85c50bf6)) (q (w 0xd4c27584bf0742 0x43c2ad80a71cb6 0xb9c0ec81e50102 0x213c1af827306fa) (w 0x1af43208112821f 0x5b621e8a370c6a 0x17e435e88bb0225 0x232089c2d711ae))) (q (q (w 0x6ac25f8c0303ce 0x17c0b683a10226 0x4ec08e805509d6 0xb9c1bd8941172a) (w 0x44e04e8177029e 0x13e46f18b91031d 0x5b46928a5682db 0xfec25a84af0062)) (q (w 0x13b452b416d86be 0x21c61d816c83cb 0x27c0898beb010a 0xe6c04e826d06be) (w 0x19408784dd079a 0xcc0a781771822 0x6440ae80c3003a 0x13c20b6c84f003e)))) (q (q (q (w 0xaf41a18475095e 0x9b404f816d0b1e 0x3044032810f013a 0x7c019814f02ee) (w 0x6440ae80c3109e 0x2d3a0b6c01d06be 0x27413688fb052e 0x64c25f41e782ba)) (q (w 0x14c416c81ab0062 0x16fc1d088d91182 0x4d4099814111b6 0x213c00f81e7023a) (w 0x9b40538c110066 0x740ae80c3013a 0x163c15e84c683cf 0x79a0f2c35f03ca))) (q (q (w 0x2fac0428c3b02da 0x9b404f81e50226 0x194087809d06be 0x74019814f1822) (w 0x213c00f81910186 0x1902042c17702ba 0x5b643984830786 0x1c5417a8a6b1b46)) (q (w 0x21c04286bd0e46 0xd7c04f811317d6 0x43c04e826d014e 0x53c0bb8c1100ca) (w 0x644061801d0066 0x2160ae884f003e 0x21413c82e106f9 0x3044032810f013a))))) (q (q (q (q (w 0x6441af801f02ee 0x7442780c302ba 0x5ec042c14f0066 0x43e1e18db8810f) (w 0xaf410484ed06ed 0x21c50c8a3f006a 0x5740c8835f04da 0xb9c0ec8080810f)) (q (w 0x27413a84cd06fa 0x6441af801f010e 0x74019884f02ba 0xc9a040c0c31822) (w 0x2862043c2751a22 0x2741e28bf7057a 0xd7c0408065010e 0x20600e884f02ba))) (q (q (w 0xd42768abb0b1d 0x27c114817b1432 0x30c0ae819106be 0x742ad8081010a) (w 0x11fc2b988168103 0x12fc43286410982 0xe842df85bd0356 0x2ec51b8a5511ae)) (q (w 0x5940878ac0810b 0x1af439187150dbe 0x7c50c8065010a 0xadc1738033003a) (w 0x13ac08e826d014e 0x250402a83811bae 0x27e4608813b172a 0x2041bf80c3109e)))) (q (q (q (w 0x13c200ec19106be 0x2d8a019c4ff03ca 0x70c0058dfb1382 0x46c0eb809d04fe) (w 0x5d40bc8beb109e 0xd7c0ae88b106fe 0x37ea040c01d0322 0x21625f838f116a)) (q (w 0x2144708a61073d 0x1f428984bf071e 0xcc637833f0576 0x9d404e826d0ace) (w 0x2fac479884f0156 0x22c41bf808102ea 0x740c8835f02ba 0x13b421083bc8067))) (q (q (w 0x159c04f8867097e 0x46c20d8dd480fb 0x1f603e855b077e 0x13b453083fd16c5) (w 0x25ec0cc8b23015a 0x46c03e839b0a0e 0x13b4717407d91c2 0x155415780551bae)) (q (w 0x78c6d0811b00fa 0x16242bf405584fe 0x9fc0f188f31482 0x6441af837f02f2) (w 0x57400e88b117d6 0x159c45a839e80fb 0x2c1af88f3109e 0x2142c480ec810b))))))))) (q (q (q (q (q (q (q (q (w 0x1f413f81e3067e 0x5d404080550016 0xcc4278beb02f2 0xd7c0ae88b106fe) (w 0xd7c5d1801d0322 0x123429b809e810b 0x2c03e808518de 0x5e45f5884f00aa)) (q (w 0x22c41bf808102ea 0x740c8835f02ba 0x14dc59740338066 0x31ac63740558172) (w 0x213c019858f00aa 0xce0c8835f02ba 0x36840f282c916c5 0x2fac08d88f31702))) (q (q (w 0x22c41bf817502f2 0x740c8835f02ba 0x13fc275822880ab 0x1a244bb84b900aa) (w 0xcc1ca81d30922 0x574458837f02f2 0xce00e819106be 0x139a02ace170be9)) (q (w 0x198c5b1871b0ab6 0x1c7c38a835b10da 0x23ec42787070d32 0x27a03ecab703d6) (w 0x156c2aa85ed13aa 0x1a7c06d8b6300aa 0x46c1af884f00ce 0x23ec1438ab703d6)))) (q (q (q (w 0x90408d8da100fa 0xaf45fb820880ab 0x23ec02a8b4904da 0x5e40ba8033156e) (w 0x22c45f5837f029e 0x23cc0c8815d003a 0x76427801f06be 0x29a019c2791639)) (q (w 0x26c463340558a6a 0x1f64d98aed068a 0x1c02e889d007d 0x218c2564081801a) (w 0x21e6318832810b 0x352403581770d41 0xed4009409f8f3a 0x27c2ab801c815b))) (q (q (w 0x2b605380ad0b06 0x2d8c0a481311475 0x2d8c0a48131075e 0x30e4c8803e8173) (w 0x1ab4469869508c6 0x3b6427806b0d3e 0x36f436682f50185 0x5d407687830fd6)) (q (w 0x265c05c814f06f2 0x213c1178b631b42 0x17ec4e940b9815a 0x32843f882d70986) (w 0xbd451d801d0ac2 0x1c443fc86cd0196 0x30e42780a70fea 0x36fc076c5610039))))) (q (q (q (q (w 0x1c8c35e82ad0e36 0x2c6406180790e3e 0x1c8a061cb65109e 0x5e4061410f9816) (w 0x9e4056814f02ee 0x109c05340ad8172 0x30e2af80a68173 0x29a089c299014d)) (q (w 0x122c053415d8a82 0x64644e80a682f7 0xa8a0e1c53f014d 0x148c21641d38a46) (w 0x79621580a683c7 0x29a0f3c53d014d 0x148c2b342098a72 0x8c629b80a68453))) (q (q (w 0x29a12dc29f014d 0x148c4bb426193be 0x9fe4fe80a684db 0x31ca144c5230d1d) (w 0x2ee405342998a46 0xa8e2918b80853f 0x219a157ccc3014d 0x148c64142b78a46)) (q (w 0xb86291845e8577 0x181a18ac52316a5 0x148c2ea43258a46 0xd6e70c80a686a7) (w 0x29a1bdce1b014d 0x206405340cd819a 0xb9629182e486fb 0x2a42058c5230161)))) (q (q (q (w 0x148c01f43818a46 0xcee19d80a6807f 0x2d3a0cdc5230335 0xc7c053439b8a46) (w 0xea62918ba6863f 0xbfa11cc239014d 0x102c05342ff8a46 0xed629184a4875f)) (q (w 0xd21dec52309cd 0x223c05340358a46 0x23e04780a6877f 0x1a8a053c5230159) (w 0x14544c540ad9a3e 0x2e45d743c793e2 0xd741c083ae8173 0x159439543d38402))) (q (q (w 0xf7c098896c87bf 0x16344f843df976a 0xebc579856104da 0x4c45da80150102) (w 0xf4c01f80b88817 0xf7c166840b1c1e 0x186205cc131176a 0x2e609880b9113e)) (q (w 0x16002820315f5 0x28ba1e9c40d1911 0x55c38e43df880a 0x94c08d440b8df2) (w 0xf561ea803e881b 0x6e215fc2bf0641 0xc863d787a10362 0x185430084070159)))))) (q (q (q (q (q (w 0x1382208c4570372 0x130420887b90b86 0x1a0c50389970a32 0x2792208ca9b1392) (w 0x46c07181b905e2 0x10444b38997169a 0x163c2a18295003e 0x97c11280e30236)) (q (w 0xb3454e827104de 0x10460d2839f0a0a 0x23341438a3f0ffd 0x8b430280011b3e) (w 0x8b616687b90b86 0x2b402d8a3f0995 0x46c11681b905e2 0x28fc65e422d859a))) (q (q (w 0x1ae441b85850f5e 0x26242c78543045a 0x89411380e30236 0x9c4137825f1afe) (w 0x14140d2819d0346 0x1414166801f153a 0xa5420881a5073e 0x5741b18ad2844f)) (q (w 0x541c98395148a 0x349c2c2879a82bb 0x26546b081b8845b 0x150c116801d15d6) (w 0x1f4414a801f02ba 0x89c1c983910fce 0x57612e8505059a 0x9b401f85010025)))) (q (q (q (w 0xfa113c55502ba 0xd8c1368b3105c2 0x8b60ae82270532 0x13ca138c03f02b9) (w 0x8b428d8271095e 0x89c14c8225043e 0x1bfa10fc50502ba 0x1e82112c7c5074e)) (q (w 0x89e3cb86e702d6 0x1bd2116c26912f9 0x9c6406871902ae 0x2fe41cf80410125) (w 0x5402f804184f2 0x54c13880bb001a 0x35844278b09043e 0x1c540208db28127))) (q (q (w 0x87c138805f0126 0x35840a9884f1612 0x3a020c015001a 0xe7a007c3130632) (w 0x1c546d98bf900fe 0x54c13c82710e1e 0xe0a03fcd61029e 0x55c328400f801e)) (q (w 0xdc5dd4093918e 0x1fc05d800f0126 0x213c13c8b09043e 0x53c6b0815304e2) (w 0x4f405d400f8082 0x1fe0b781628083 0xf2c03f8c530f71 0x2ee6d9871480ff))))) (q (q (q (q (w 0x740b1c5830dcd 0x242c328429982ca 0x53c4fd82990e9e 0x59403f80410176) (w 0xe9e00e8df68533 0x231a208c29900fe 0x10443a789fb1216 0x10405d814f0532)) (q (w 0xb1c00e8c908533 0x1bca14cc07f0532 0x1a5c35686d102c2 0xa6445983a682c3) (w 0x32d40b48d6e858f 0x9442c1846e874f 0x38465880111092 0x46c0a7891b0222))) (q (q (w 0x311c0f088710292 0xd941d381a11672 0xdfc1c1836706be 0x54c1638299029e) (w 0x5a4350411181c6 0xaec01f42518dce 0xc6418e8313074e 0x38c0a982c70222)) (q (w 0x24c38741118532 0xb1e0058011002a 0x23946238365195d 0x55c6fb431399be) (w 0x2b3c0b1814f159e 0x311c62b4163829e 0x21aa18eccdf11ca 0x53c6b08acf02c6)))) (q (q (q (w 0x1bda088c1110532 0x58e40787bd02d6 0x1014050842f0749 0x4c47440a18c6a) (w 0x1904474845086cf 0xe5c2128be304ba 0x13c311863307c2 0x1dfc39488431546)) (q (w 0x137c14a801f1612 0xd9c618437f880a 0x2c241bf890d0c82 0x9ac5724367852a) (w 0xffc20380490d3e 0x1e3412e88e9083e 0x1ca41b3879101ae 0x34c3bd8b090efe))) (q (q (w 0xd9e3c38295003e 0xd9a1bfc0d70f19 0xd9e14a801f0ed2 0x1cca096c12d0511) (w 0x304c3f5428993ae 0x4a45768c78872f 0xd744f8818d093e 0x70425d803f0402)) (q (w 0x172c2b1812d036e 0x1cba094c11b007e 0x2082096c12b025e 0x356441041b793e6) (w 0xf8661c8d34874b 0x124a05cc0b90235 0xe9c47a89fb1872 0x69c0a78cb304e2))))))) (q (q (q (q (q (q (w 0x9c640681a50342 0xf743f78a7b036d 0x10cc02883e31726 0x17ac23f8641121a) (w 0x97414a8cb7060e 0x68424d81a701ae 0x9c4527880d034a 0x6de0d281a1034e)) (q (w 0x9c6120824d1aad 0x6940d381b706d1 0x6de24f84a10b1e 0xda62f58d4b0f15) (w 0x97414a80c31052 0x163c37a816b0696 0x2e0c406849f0942 0x69c0d081b7013a))) (q (q (w 0x2a21d3c581034a 0x46c0358cb507c2 0x1441f187ef13e2 0x1b4c24d83a7103a) (w 0x12842c7834b15c6 0x2745c1880d093e 0x69c0d081a5036e 0x350c1d28b4687c3)) (q (w 0xf843c58d6b035a 0x1bd40b5834b196e 0x69404e8b83101a 0x27c408d84f303d6) (w 0x207402883e30fde 0x126c0d081a7074e 0x127c250858f036e 0x15841b443a59052)))) (q (q (q (w 0xd2c41483a50ac6 0x12842c786f502d6 0x2745c1880d093e 0x6940d381a1036e) (w 0x6b41388b4686d3 0x15542ac8cb70f16 0x27c40f5811b06d2 0x5ac1d3881d09e6)) (q (w 0x6dc04e8b830dea 0x126c0d3858f0696 0x127c0d284a10342 0x8540fa41a1901a) (w 0x69e46e8572834b 0x1720dbc6690a21 0x424016898303ce 0x260c01f8057016e))) (q (q (w 0x15c05b8109005a 0x64c27c41098892 0x259c4ab41f5831e 0xffc51042718342) (w 0x41460889570876 0x2dc20e80c7003e 0xcd416a410580ae 0x17ec08287871302)) (q (w 0x31c608843b0c7a 0x15c00f8109083a 0x11dc0a481e304ba 0x112408480b707c6) (w 0x63c4e585ba820b 0xf8c1c98b350cfa 0x41405b80e707ca 0x6841c98b430212))))) (q (q (q (q (w 0x2cd44e583aa820b 0x42405b8393031e 0x53c23b8148816f 0x2dc01683fd020a) (w 0x390408240b78212 0x203a05bc0b70212 0x41642d871b1452 0x119a084c1a1073d)) (q (w 0x6844d741e38342 0xe7e0d08bf286d3 0x2122004c1a10011 0x68452043a58342) (w 0xeae0d08b42874f 0x259a083c1a1020d 0x6845bd43e18342 0x106e0d08c768823))) (q (q (w 0xb2220ec1a11939 0x6841ad42c98342 0x10860d08bf886b7 0x6a2213c1a11cb1) (w 0x68435741a98342 0xb8e0d082e28857 0x452216c1a11afd 0x68444541158342)) (q (w 0xb060d082c08867 0x30f2175c1a105d5 0x68418244498342 0x11460d0897c860b) (w 0xf52116c1a10459 0x33c16f41a18342 0x1f2c06d866e85bf 0xc9e26f832687ab)))) (q (q (q (w 0x1d8a22fc0670d49 0x904228446780f2 0x11b6178837508d3 0x10d2237c58301ad) (w 0x5ac3e74477870a 0x18f4307846d0dd6 0x1f941c583870872 0x743d887cb0aaa)) (q (w 0x1f6423787990ac2 0x115c3e74327864e 0x15543f2832708fb 0x22aa193c5610f96) (w 0xfcc25383ff0982 0xe1c31c86291106 0x1f92245c38d0712 0x10e43e7845704ba))) (q (q (w 0x1f1c1c3838b0916 0xc9c3ea87cb08ee 0x123e00987e488ef 0x160c23bc29508ed) (w 0x124411b87988923 0x11de193847704da 0xf1a248c5830f31 0x11a411943c784da)) (q (w 0x1f1a119c7990662 0xe1c1ff83f30892 0x1c32249c3850712 0x29ac3e3807911fe) (w 0x31c32e862b0926 0x17ec169823305ae 0xe34256865f0bce 0x11dc3b181ad070e)))))) (q (q (q (q (q (w 0x1f92119c3270faa 0x9a43d882f10582 0x1a243f244939316 0x9a44f887b105e2) (w 0x8ee100823b098a 0xb3c33783c70529 0xfcc3138659095a 0x122c11d88ab07fe)) (q (w 0x8cc1c68389070e 0x1b2211dc3270faa 0xbc417a87b11552 0x26d433742cf85ce) (w 0x1ec21e3cc1502e6 0xf1c36482ef0066 0x1e4035870d0d4a 0x12b432e863b05ce))) (q (q (w 0xe1c1c68763035a 0xb02019c3270faa 0x226430143c7870a 0x1ec4364817511ee) (w 0xf1c3f282f105ea 0x117a245c7c714ba 0x1c341e387e5059e 0x8cc3b180330916)) (q (w 0x1bac0b48480859f 0xffc20a86a50f9e 0x1f1c32e88bb059e 0xe340d684ad0066) (w 0xc9c3ea8763070e 0x8ec24942cf8466 0x8ee1198385059e 0x1a92167c2f1091d)))) (q (q (q (w 0xfcc1ff806b1226 0xae21e3c389070e 0xf841f182c91536 0x1ec427f83c70f8e) (w 0x197431582cf0026 0x11dc3b181ad095a 0xe141c382330476 0x8ce19387d5071a)) (q (w 0xbac10f8bc90011 0x17401f83c50322 0xb340488233070a 0x2611982db064e) (w 0x9d43f282f10f61 0x42426a851f04ba 0x41c01987c707c2 0xf14143821f05a6))) (q (q (w 0x12b432f85fb00ba 0x1d8c14081ad0b02 0x1f5411987d90012 0xe341c28387064e) (w 0xce52c87e48013 0xe1c06b825d0faa 0x18144288091871a 0x1bac3e7816b06e6)) (q (w 0x41e00487dd0696 0x6b44ae816b0ed5 0x1f543f286eb091a 0x41c06b825d0462) (w 0x93402e803f050e 0x137c00487dd0f62 0xe341c38974820f 0x57e0af87ce8463))))) (q (q (q (q (w 0x220c11885610fa9 0x181431a83d50c16 0x1f74126815f06ea 0x158401a415f8012) (w 0x6b42c787d509da 0xa1c0a787791576 0x1c3451f8a191286 0xbc400487dd02be)) (q (w 0x15841ea40358fca 0x214411887d50c6a 0xb442b0866e8467 0x1c344e581eb10d2) (w 0xe3429982870466 0x21b400487dd0716 0x8c43ea86750c6a 0x57c386423390a2))) (q (q (w 0x14a416a80c711fe 0xdbc30288cd0466 0x1f9417880350696 0xd600487dd049a) (w 0x42403c8c5f0f8d 0x57e3868763070a 0x8c432f89710505 0x4c42aa87d5035a)) (q (w 0x1ec4126803502be 0x41c3ec80090fba 0x41e12e80358ec6 0x382c331834b1275) (w 0x197c30785e70bf6 0xe341c381ad14b2 0xbc400487dd049a 0x57c06b87d482bf)))) (q (q (q (w 0x1d8c3d881070fca 0x210c3e74035806a 0x57e1c48387020f 0xf8c5c8896f0c05) (w 0xa542c087d9088e 0x8ce01a801d06be 0x1f5431386590461 0x243ee80ed02be)) (q (w 0x1d8c01a82330f8e 0x57e2c18294806b 0x10e2118c0350f32 0x1f2c1c5838708fa) (w 0x18e431481068467 0x4c3f282330477 0x1f741c483870462 0xc12118c0350012))) (q (q (w 0x11243ec417b82f6 0x1f1c01a83850502 0x97401940358462 0x31c2ef86391106) (w 0x1f541c68387029a 0xa543e580090fba 0x296447782328067 0xe341c380130fca)) (q (w 0x4c4118c0090fba 0xce14a87d50066 0xf5431c88830121 0x1f7414a80330e1a) (w 0xf8c5e640338012 0x9b42488035007e 0xa5411840918066 0x8c63ea87990b06)))))))) (q (q (q (q (q (w 0xe241c3862b020d 0x2443e380090fba 0xcc2e5803e8123 0x24432e84ad0356) (w 0xe341c387d50462 0x8ec1ea4033806a 0xe241c381290e1a 0xcc11780090fba)) (q (w 0x158401a82cd0336 0x1e6401f82010066 0x180a004c0350b06 0x15844838353128e) (w 0x243e38bcb07c6 0x160c01f87990402 0xcc06b8033006a 0x24061877e8013))) (q (q (w 0xe1c01e84388067 0x213c3d8816b0716 0x1f9201ac0090efe 0xd422b803d8ab2) (w 0x1e6201ac0090efe 0x1dfc01985831b6e 0x1bac01a87cb0012 0x228c01e40358f9e)) (q (w 0x27c411b84fb0fba 0x1f1c01f838d070e 0x1e64004877f00ae 0x1f1c23380330b06) (w 0x1dfc01a870d00ae 0x1f5413687cf0012 0x33dc01f403d8066 0xcc2c18799007a)))) (q (q (q (w 0x1f1c23380090efe 0x1dfc01a870d00ae 0x4cc0c640098012 0x6f424c835d01e2) (w 0xbec55183ba8067 0x37dc1928405066e 0x2144315863b0cfe 0x130c1d184ab0cba)) (q (w 0x2542b2890303da 0x1cb43978013140a 0x160c0d581bd0066 0x24251826d0932) (w 0xc6c2938614806b 0x89c01ec4050986 0x240c2c18df7064a 0x213c50281ed0026))) (q (q (w 0xd601a85cb0aca 0x1eaa048c4210a39 0x160c01f80350562 0xe0204ac7a500ae) (w 0x9b2078c03f0402 0x172c2e341078ac2 0x11fc29485f08253 0x32c0ad81bd9582)) (q (w 0x33d433240cb85ea 0x41c170415b892e 0x350a083c013007e 0x35f42c18df7044e) (w 0x35f43508c3902a2 0x281404f830300d6 0xfc08d8315020e 0x23fc0a6812d0026))))) (q (q (q (w 0x324204fc14b0b06 0x3054083c7a5055a 0x96411e86a10382 0x35f40d883750482) (w 0x160c1fa85650eda 0x25bc50280131206 0x22cc0834151807e 0x4c48181510ac2)) (q (w 0x25bc50285650eda 0x23fc2c187a1007e 0x37b2083c14b029e 0x27c08387ab0602) (w 0xfc47f814d025a 0x9ac0ee409f8b06 0xf8c50280690d42 0x13fc2b08301115e))) (q (q (w 0x41e01f80130b06 0x4241d283c90899 0x1cbc0ed8429011a 0x160c1318bc9047a) (w 0xc045ce805f0752 0x12f42264151807e 0x1b1412081e3047a 0x4446fb82ad0ee2)) (q (w 0x1a4350815108e2 0xea427883e3140a 0x130c18085650eda 0x240c01f85610f4a) (w 0x1c2408383030026 0xa8c583013e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,14794586003383372562438),(2,1058472368484507787),(4,67),(7,16174530593),(9,2039994),(11,107212048482320),(13,239478555724302879372056982676053456799775627191435274),(14,14362878139),(15,14362787926),(16,589388002770738417019819339684221330645021),(18,14942159963120948469778),(25,8670987630975894544551),(26,71031992785172779143929959),(29,36574286124865179208646681),(30,2454456322406842629050850762940448),(31,1917043),(32,10200817695),(34,846820506821127387566534443087),(35,9150666050926625734753),(36,132506923434160),(38,747805852612901954708832616486),(40,1058470170803470504),(41,13624508557),(42,16443531378),(43,1695927),(45,128655746875456),(46,1917106),(48,1945617167941230624),(50,963870386419859479),(61,100067303481398),(62,9150427329908933083256),(63,12886147105),(64,128655881101459),(65,1053959973032108121),(66,1292589724481404966),(67,9150666053128802877545),(68,58034933307068459888246920),(69,936836693155201160),(71,1080992566382862450),(72,1085497265588928657),(73,657601420891267103),(74,8855473085561743728755),(75,708186330525489717430808944659),(76,849263441162063704976221536281),(78,869297544500707496),(79,118208171524211),(80,562165912425303196434723913719253702295586),(81,282270278373146871828672757766),(83,62266800968614704522879023),(84,1035928528602734689),(85,16712081601),(86,9150449851753615007760),(88,9187428918740993122419),(89,512554025718722215586522456086),(91,14161666199),(92,118210050646062),(93,86871619411998),(95,124807254859944),(96,255044967790932804960025493521),(97,1499250),(100,1917143),(101,36574249231377031789535257),(102,74962403881174953736159346),(107,1892466),(111,7626800098753644282063944331755574),(113,12886081569),(116,72845750530553640075468945),(118,15503728827),(120,6899902034917157126259),(121,102816619421831),(124,1053955574985785375),(128,279805884528870633537433624608),(129,963870386419859607),(130,5030607081881863684452776625258518),(131,8892299019714214912031),(132,1638594),(135,9150296712870456139806),(136,10604142625),(137,102816485367922),(138,7158165450901941305492),(140,7969822201140747640968),(141,1425454),(148,1058448727909982239),(150,837756952268292154),(155,13087752350),(156,151046518514938761147261861910),(157,15839207605),(161,106114483224721),(162,118210385412143),(168,71334556294980564440662131),(169,10604380193),(172,105563720712225),(173,2454441465010640245104871907622946),(174,132502761914423),(175,1761339),(176,10201727009),(177,126456722931745),(179,8855365002463449587776),(182,20106906153538239719257918478580187158),(189,8671010159969348993138),(193,80273610948643),(196,2028404386284037923462673126735878),(198,873790146729820294),(199,873792345753075846),(200,7158178972145177116786),(201,124804368777350),(202,7870367244415686452791706793541649),(203,9150449851754554531870),(204,873791246241448070),(205,842273197487636595),(208,119310904737907),(210,10994750418568285085706),(211,1544801199621603384),(212,98967791960232),(215,86867928686625),(216,9150449853955188408377),(217,1917111),(218,92919940833326),(219,1855545175863590960),(220,4464634536726639345696),(222,299616249703440644971239309334),(223,824254950284402785),(225,124808731189362),(226,1035927981531660455),(227,2040042),(228,1035927981128999046),(229,1035927981531652230),(230,105563720261665),(231,9150666030035837517881),(232,289712427268365146958739079202),(233,819754100241612915),(234,299615645461932312132623532057),(241,119311441608857),(242,14161174642),(243,14161436786),(246,14362820694),(248,61056435924611024069853206),(249,2170465435547780508135207559380998),(250,8670879548430645018758),(252,8855274878243026100282),(253,1585333595798167584),(259,113261375783008),(260,134704335839346),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(264,15237960912789815353375),(267,5030631862445306798845111413702688),(271,16174653495),(272,70729835076710823032340616),(274,136352327729185),(275,105565598990369),(276,1117019165787865203),(277,15905955978),(278,132506923311279),(282,15704997916),(283,1085496717980688559),(284,869297544567668850),(287,11409866798),(293,36574175471421784959868953),(295,15704997921),(296,837748702038147105),(297,96722736381154319414001696),(298,36574175471427282517827601),(301,102816350888050),(302,2039922),(304,118211057238130),(310,15436898419),(312,1085481322670121095),(318,8855301948225745174700),(319,8670811988389457387634),(322,83567246057496),(324,7084207325725359611937),(329,614090803521047510010643480606),(330,1761394),(332,10201489441),(334,11806461178465904492561),(335,136905036890226),(336,837769598330101906),(337,1117022462577901683),(338,41210936217137444710276021427191939102),(339,911198830801286066893874798640),(341,41210936217151951820151936521968410656),(342,299615645461932311582196629529),(343,837732206746263575),(344,1080966727188471920),(346,1085497268072161425),(347,6936818044912748806259),(348,9150670557827942711496),(349,1117021913157574771),(351,9150449855604658192552),(352,1121528814138572878),(353,614090803521047506708350033967),(355,13087522849),(357,8855256894083166822423),(366,1945621565987807264),(367,11437526309087280939033),(368,74962293205220706565341299),(369,842272098110136459),(370,71031291804385585078034547),(373,1085466478256726191),(377,36572404390318332344270870),(379,12618117929805699014681),(381,103367622153040725921095702),(383,614091105937086966688518373491),(384,1859799),(385,131953878524016),(386,1058470171139063982),(387,9150548929847785488473),(388,1117024663345430617),(389,8855401009271242760281),(390,864778550032515136),(391,127005405274158),(392,8855473096552094556231),(393,7121231430357875826784),(395,3579060207452397428761),(398,58337127877494468089356318),(399,837736058795597913),(400,614076294787898632879999500320),(401,8892267506062165672111),(402,1117010367815245913),(406,1072087206259336866963938205728),(410,1916979),(411,113643491678320666228826199),(413,8338874180054748971122),(414,851283145722814619),(419,15237537589268316872726),(422,1000285777286429109445917474850),(428,247606446115881701997610811420),(429,6936818041063652671602),(430,129205704024239),(435,581888040229869106081342677015),(436,14430101706),(443,134156257861819),(445,579414578187675272741955616882),(446,134702725021810),(447,100063209373750),(448,6899902032168378056819),(459,963883580156223566),(460,122408203798455938494070850),(461,963881381267652723),(462,61056436167810351817744416),(463,14564319430),(466,14564335810),(467,136903761871001),(468,13087752307),(469,13893189826),(471,581890458266250536891381235826),(474,115462613713011),(475,127008023109834),(476,11437373171306787553299),(477,15054083459546891345990),(478,932344090925940851),(479,129754990026866),(480,1035945575865442438),(481,1022573837773095336522956595222),(482,15705006261),(485,105563317084184),(488,450657930411919904025178538010),(489,18777373921608059924054163248659177506),(495,34155733468823776722993184),(496,132505178595522),(499,1058470171138973835),(501,129207046324394),(502,72844938756699913473695889),(503,269902968788146322503121567778),(506,1445717609303105568),(512,13245271208861257801798),(516,131955220938833),(517,1053929181337624609),(518,96722736381093845670412320),(520,810744701695393960),(521,106394622747093496196890656),(525,842273747646120104),(526,98967590625448),(527,1271282688770091462077457424766480533688680471),(528,132505178488977),(529,11806461178467179749408),(530,1522279351851835410),(531,1121498023584948377),(533,16175161544),(534,98967926169768),(536,1116992767508553756),(537,114912858226833),(538,132506923425986),(543,11409891374),(544,1932110767105695776),(548,15772278978),(552,16175161520),(554,129206509035667),(560,279803768576604373966018437152),(562,1085468127255675049),(564,16175161393),(566,96722957958226299228446752),(567,1892411),(569,103371053621237204633706521),(578,4317051569790614134802),(580,194621209395299),(582,1099010266178748588),(590,98416962257043),(600,14362001441),(601,131957167612048),(620,132506922688573),(626,100614307520609),(628,34155733365228339164610577),(640,1085496717980688557),(646,1121515068297052238),(661,93696068076206599713513494),(707,224308023345210),(712,14351864145614343323654),(715,14647012050793696149510),(716,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(721,279805884750272098667825020966),(722,279807093454649707523289243680),(723,3514655),(726,100616052662407),(729,3449113),(730,3514649),(731,3547417),(734,3383583),(737,1116998272918749241),(738,3547423),(739,11677589535),(740,217710953578554),(741,129205167055014),(742,11806208971939305021472),(745,11031603344631304355874),(748,3252579),(753,3481903),(761,129205167022126),(765,3547447),(766,26296202859679909463449626),(767,13872496542762075086873),(768,9150512907648506642489),(775,3547457),(776,108202661326189092844003375),(779,19647258430245742634549270),(786,34156139369260888311283782),(789,3514703),(794,3383639),(795,3449175),(797,3514711),(799,711649014735487006),(803,3023201),(804,1035908187906162790),(807,1080944184179867760),(811,1053944577185104006),(812,3449191),(813,1400676665629884454),(817,11142297321521979711530),(819,1116972981198831736),(827,102815948292142),(828,222109201236019),(830,1053922586415644778),(832,15772278855),(833,15705358563),(836,2040035),(840,11806208973589243494429),(846,34156139369260888915304480),(864,12987052816778589241376),(869,15237406969485557424159),(881,13892198471),(888,963870383466553398),(897,1445717610041311280),(898,1121528809910419486),(917,819735405792378934),(919,837749804301860922),(926,927821796849270862),(928,14315123807345938333762),(930,7121253952754528550958),(933,123616539322239865447612450),(937,299615645461891771489036132384),(939,596758433233301074223644999712),(944,8892195431967533416464),(950,102266796138550),(951,1292599620019085344),(954,58035339139943329654644769),(956,279794095989347741577211330592),(975,963872582959571002),(978,126456320385126),(1007,8855301933373747224606),(1055,8486430102296889712670),(1056,1080969473349263407),(1061,7896044216647773003834),(1063,1581239),(1064,3383655),(1065,2629919),(1067,132504104575136),(1068,1117019159009239136),(1070,3088695),(1071,106394622792125097779666976),(1074,3449209),(1076,11142342363015744405542),(1077,102265185525790),(1078,3383599),(1081,36574286124865180886564896),(1083,13872496542763753201752),(1084,2892063),(1085,15839617219),(1086,170980568399904),(1087,36573843430029008950460454),(1090,118211393175687),(1096,3023151),(1097,11806425149669892284448),(1098,1080969471201878075),(1099,10738720915),(1100,87971601784967),(1101,12987016787981636935697),(1103,118209782210714),(1104,11437526296992653131814),(1105,299615645646426784365235789894),(1107,7121280982050149761170),(1109,132506923630800),(1110,111607544397852),(1111,132506923581642),(1114,8560329705973458714759),(1115,963850593868234838),(1117,3514721),(1118,2892097),(1120,3449143),(1121,3579028655864109285398),(1123,80273610948704),(1124,1040449725315760209),(1125,106113543651481),(1126,3383607),(1127,1445722008624758840),(1128,11843201539279130247199),(1130,2810167),(1131,16926990787607296603275286),(1133,26599578080260235488083990),(1138,106114617548960),(1139,1053955575053140115),(1140,1117010367546597430),(1142,102815075917963),(1144,12684796050),(1146,87971601784979),(1147,842261101920067731),(1149,106115422896282),(1150,3579064702805016444960),(1151,12550660246),(1153,136351925076083),(1155,1062978718233223343),(1158,3383631),(1159,579414578187675272742492520582),(1162,1035930175722233917),(1164,13208413754460270542886),(1166,1466517),(1170,1035930179480633371),(1171,132504171815088),(1172,65289410679054060817121415),(1173,3481969),(1174,1103488024195801248),(1178,1035929631336022183),(1180,132506923434153),(1183,1085495067438227601),(1184,102816753819802),(1185,12550668447),(1187,130304678641811),(1188,111613048217770),(1190,13872496542762679066649),(1196,87421577379936),(1197,4464580488031405129753),(1198,36572404367797585294180384),(1200,1116976274834137143),(1202,1062955627549466784),(1205,132506923581647),(1206,118208171557011),(1207,129207046365319),(1209,100615985512595),(1210,13208332681418425950255),(1212,118211057238167),(1216,9150310227517561577527),(1217,15772278982),(1219,13872496541113814548536),(1220,132506923581610),(1222,1058449279075737739),(1226,1116999922856960055),(1227,1117005966950203439),(1228,11437274089914821189654),(1230,118211057508499),(1231,1053955573241077907),(1233,19647258430258388293386262),(1243,1053944579131490459),(1247,1117010367815032890),(1248,132505044328583),(1253,102816283967647),(1254,1597594),(1256,1693488158186602552),(1258,129206710821018),(1265,10671538323),(1266,927847086018789423),(1269,1080981568514555993),(1270,8855365002462174257199),(1271,31435871654542306642878486),(1272,1062978719843836079),(1274,1058456975657222298),(1275,106115020226720),(1277,10738720907),(1282,113262180851790),(1283,129206576603334),(1284,1585320400987095065),(1286,19647110851799450076315670),(1290,128658297012326),(1293,8670992147220174094495),(1294,117570471175457090184601610),(1297,29319698144468883111936022),(1300,29319698112917294823981078),(1301,10551803340134145040406),(1302,87421443293329),(1303,29319698112943136233275424),(1304,1396214294534086678),(1306,13577312604388730871887),(1311,103366643761311),(1313,29319698004843549425926166),(1315,108211921663782136115421254),(1317,4169450606599229603920),(1319,837768498281513075),(1320,12618009843414642122777),(1321,118208171556999),(1322,10551929453568162258970),(1323,111613383762090),(1327,3579064714900986707990),(1329,8486466157489234174016),(1333,15772287183),(1334,11437373169657520209951),(1335,102264246001680),(1336,8670987639222433071242),(1337,36573843362462369485094944),(1338,134156190752941),(1340,98417029406867),(1341,100949475365906288218857546),(1342,96718234826095207838384153),(1343,1657421977235554384),(1344,1020120928945452853645846184016),(1345,72542670448848202592682128),(1347,1950143852950315030),(1348,96768365748270),(1349,34155991687204313848086545),(1350,3579064702805016444957),(1351,100615985512583),(1356,1116998272919207993),(1360,1117025214511390934),(1363,1058448728716075162),(1365,100957481266335730660638790),(1367,176478126538784),(1368,3579064702805016510496),(1371,106115422830746),(1373,16645005491),(1378,123616834470152191827386402),(1381,131953879081072),(1389,106114617491601),(1390,1058448728715944075),(1391,927841582420713503),(1393,544988885588344857),(1396,26296534923593984359268377),(1397,115462278439071),(1398,102816485294234),(1399,819754099772031030),(1400,132502896590993),(1401,1058449279075868826),(1404,10671562899),(1405,1035927981598785670),(1406,109413152407687),(1411,106114214731921),(1412,12214255649),(1413,106115020095641),(1417,819708464468508697),(1419,896316391606640786),(1420,927841589400092719),(1421,127243907148985244444270679),(1423,927841582420713489),(1428,86871083065377),(1429,1067455927970775194),(1434,873796744135131270),(1435,3367548648892260790728930442054176270729756678),(1436,6789163015433742393479),(1437,132504104591530),(1438,873794544776331398),(1439,1695939),(1440,11806208973588706598929),(1442,129207784562858),(1443,19647258394225192691089440),(1446,113259362123823),(1448,824246153319104598),(1450,963870386017198219),(1452,9003092100536644108472),(1453,1035927976296177703),(1456,1080977169931173935),(1457,113260302041135),(1458,113260301647919),(1459,12617969311018801094687),(1460,927843788423544859),(1462,927847086958313519),(1468,91819959640199),(1471,810742502202261534),(1475,972895730300797075),(1479,102816082665626),(1480,111063292403859),(1485,129207784399021),(1488,12416573609),(1492,36574175471427282584936465),(1495,1053957775351300234),(1509,127005338452103),(1510,1058470170803527855),(1511,1058448728514551943),(1519,96768768532615),(1521,1585329197751590944),(1522,13577348635934797389872),(1524,8892141388778314014750),(1525,106115422945456),(1527,136905036882101),(1531,134156593750204),(1535,7600716163088030679087),(1538,117657945710681),(1539,136349643120727),(1543,873790147602374790),(1544,136353804386393),(1549,106115221545133),(1550,129205569708205),(1551,7600743172038122463310),(1552,129204428857483),(1553,127004197142558),(1554,255044967790932805512935505942),(1558,8855364996965891448886),(1560,12987016787981637378080),(1564,87421443252359),(1570,72844643617810174343331871),(1571,869290946692645017),(1573,108202698242195238399959087),(1574,11812593703),(1581,8892389113697733558444),(1582,7158160955549053804682),(1590,103366643605651),(1594,124806650757288),(1598,9150548930945954291766),(1599,13872496542763753201720),(1600,869298643676774561),(1602,129206710657163),(1608,102264782872600),(1610,102816485359770),(1615,927840490828922958),(1616,8486430115490425069607),(1619,15704998003),(1623,98967590600800),(1627,1035926881885814886),(1629,9150620988537844391975),(1637,129205167055017),(1640,113256140496927),(1642,11806425149670160719904),(1643,87421510426759),(1647,869298093920878737),(1648,2398324453952576544793),(1649,279794095952431733781381193750),(1651,11812552750),(1654,15772278865),(1666,75263602025642968384438417),(1680,792356585258722879859044245536),(1681,1080977170870698031),(1682,130305953980587),(1683,15839289450),(1686,129758144053387),(1688,7600716159789226647583),(1689,106114013339694),(1692,34154552728566677006180377),(1694,34156139337725794375295008),(1695,4169450606599229530144),(1699,927843789497942074),(1700,927843788423381039),(1701,36573585103541737923993632),(1703,240186664156269352916145717279),(1705,1085462078800461854),(1709,235851754438688),(1711,79171347292193),(1712,12886196257),(1713,113643491624268673533354039),(1714,13208332681419566997542),(1716,9150512902143969075257),(1721,1080962878159519856),(1722,113262583201825),(1723,129205704016046),(1724,132506923376816),(1726,105565599457344),(1728,837722860897443871),(1731,7158160953350030549130),(1732,1035914782559559727),(1735,931005871798895159290219675704),(1736,124807523311784),(1737,7158160953350030573706),(1738,136355146842232),(1739,128655343992862),(1742,128655344189494),(1743,15704997984),(1745,8855364983771751915550),(1746,1058457524204880006),(1752,255044967790932805512935850016),(1753,86871619936289),(1754,1085496718316282025),(1760,9150422813660022513722),(1761,106114483216529),(1763,8486367031562886520896),(1764,927825092632231969),(1765,1080947480969617441),(1766,614090803521155593102628077624),(1767,927847080649941023),(1768,1035941170838364191),(1769,131957100331120),(1776,1117005966950203423),(1779,128655343943704),(1780,34155991763778151293124625),(1781,71032730740514567887077510),(1782,132506923581595),(1787,12483190880),(1791,106114751733806),(1792,7158178974346951868550),(1794,8486466127797655748697),(1797,11806425149670160793647),(1798,96723215973969593341706272),(1799,932341339932147846),(1801,927843789497827386),(1806,132502896582791),(1808,1932106369059119136),(1809,7158178969948368552070),(1810,8855473083357954695207),(1811,131948912058401),(1812,8892258482369363951663),(1814,113262785183791),(1824,10671448097),(1834,215419400557778545337688121373),(1835,70730646913613845308473515),(1840,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28140888d3f1bed 0x76c1f1836883b7 0x1e94261815109f6 0xfc00989030ac2) (w 0x27c38481070606 0xedc13641078b06 0x46c6a483e3060a 0x41c0a8c583007e)) (q (w 0x2fac0444107813e 0xc449a81c503ae 0x3c408d8b630113 0x29c04e40f1800e) (w 0x22c046817d04e6 0x72204ec05f16c6 0x46c053c5cb1996 0xf5c078809d03b7))) (q (q (w 0x27c22681e3074a 0x42423a856507c6 0x2e6c02f84710722 0xfc083856104da) (w 0x6b46c48ca081e3 0xd0c0f5834b168e 0x51408b891d0692 0x2340bc824104fa)) (q (w 0x2d8c58c809d0116 0xf3445580a70236 0x110c1d983cf0792 0x424088805f01e2) (w 0x9b42b28b9b08ea 0xe44083809f0ac2 0xa9202fc03f07c6 0x9b2053c2ab00f2)))) (q (q (q (w 0x172c59e8bcd0382 0x2c1d240f186ba 0x31408b80888383 0x75c115808d0382) (w 0x159449a81c5033e 0x22145b1826d09e2 0x2674078811b013e 0xbc01f810700be)) (q (w 0x5f404540298052 0xa62b080288113 0x22e00583b30211 0x22c01880390211) (w 0x22145b1800b0052 0x2674078811b013e 0xa601f810700be 0x1e439e8b3f1bd5))) (q (q (w 0x46c01481930c7e 0x41c02f899d01e2 0x7d2014c03f013e 0x4a439e4039933a) (w 0x13ca02fc63f031a 0x1e4087408b9656 0x112c07482ab014e 0x10742b08557088a)) (q (w 0x4241af836116da 0x31b4062cb6316ca 0x4cc0728b9b0116 0x2a9c088811b0602) (w 0xe41f1805f0266 0xe6014803f166a 0xd7459f8d310ec9 0xfc01c80150e1e))))) (q (q (q (q (w 0x27340c783808073 0xe407e80f50262 0x118c06540398052 0x1c246488df700bf) (w 0x3d4072808b8eda 0x4c481872f01ee 0xa401c80cb8b06 0x29c46b810e8073)) (q (w 0x6b458c8b6d1532 0x2c642b08557020a 0x47407f80c716ca 0xb44c18b651b66) (w 0x3ec01f8bcf0236 0xffc014803901de 0xfc23a83ea814f 0x22420b80a681cb))) (q (q (w 0x46c5b180ef004e 0xb44c180fb179e 0x2c084803f0052 0xab439140898072) (w 0x414388871f0d7a 0x2741ff84171186 0x2d942ab808901da 0x2c06381090222)) (q (w 0x3fc58c80ef004e 0x3ec5e7811b16c6 0xa401c802d1306 0xfc07281fd023a) (w 0xe0427689788113 0x22401480ff000e 0xd0a04ec039007e 0x7f4062858f1576)))) (q (q (q (w 0x3fc00383810aae 0x46c016898301de 0xfc044800b179e 0xa401c80fb0222) (w 0x22c481402d813a 0x3ec077802d0026 0x160c014803901fe 0x54410183ea8053)) (q (w 0xb601f802907d2 0xbd46fb8dc10379 0x31c64882990eda 0x4bc04f80eb113e) (w 0x160c0098903005a 0x4d44fa402d8052 0xa41f4802d040a 0x2bb40d44029807e))) (q (q (w 0xb61008ccb171e 0x98201ccd230235 0x5c4274408987c6 0x27dc5d081a88117) (w 0x232c44c812c813b 0x29e0ba8898813f 0x6140c58d650e91 0x295408e802c818b)) (q (w 0xb2c4f581f081cb 0x204a074c813086e 0x4cc18140eb83f6 0x3c60998aca81df) (w 0x4c32080eb1075 0xa544028a550b7a 0x4ac38f8133023a 0x3be07780f10f22)))))) (q (q (q (q (q (w 0x1bec38f81571025 0x3be09580ef01e3 0x1bec078876f1455 0x36c41d87ab1026) (w 0x3c614a88050e3e 0xc445288af90db1 0x7946e989d501ae 0x18d414a880501de)) (q (w 0x20ec40281fb0c82 0x1e4414a881301e2 0x372c40940f58026 0x3d40a780f111ea) (w 0x30c3c88013059a 0x275450d803881e3 0x1c0c8833b154e 0x3bc0f280f1002a))) (q (q (w 0x35c3414039801a 0x1c0c880390676 0x3bc0f280f1002a 0x21742b84039801a) (w 0x3d6181803881e3 0x3d414b83bd0071 0xa401c40f781de 0x2adc692837681fb)) (q (w 0x46c24e8d2281ff 0x1a2441d410581de 0xd2c2c68d4b09e6 0x3412083caf30402) (w 0x352c36c883b074e 0x66c1a58d7315d2 0x163a087c791056e 0xa1c08783391a4a)))) (q (q (q (w 0x1f04409816b08f2 0x46c03586b50df6 0x204c3e0816b020e 0x3f4402801d0df6) (w 0x1e4407b87f5175e 0x2f407a829b052e 0x5400380af166a 0x3d601c80ef001a)) (q (w 0xf6c36c83ff062d 0x9040f4857b084e 0xc440e58e25168e 0x155426b87910782) (w 0x7ac402811b0ab2 0x352c272879081ef 0x10c07b883b01fb 0x32540fe834b1ae6))) (q (q (w 0x1c40283490686 0x1ac35a87c10212 0x204553811b1026 0x3bc1da87f5002a) (w 0x11e407f80290072 0x3bc07a8039076a 0x2c42ac80e88087 0xd2c23880fd1076)) (q (w 0x10a44028039000e 0x204c07780150212 0xd0c64a81fd1ae6 0x743e080f50692) (w 0x20407780430852 0x389c3e04043802a 0x3d4077804311f6 0x112405e805c8087))))) (q (q (q (q (w 0xe407783b5002a 0x2bcc01f40bd820a 0xd0c0778039017a 0x162c02140bd81de) (w 0xe601c8303017a 0x7ca021c1ad05bd 0x241cc40bd8012 0x3be004859681d3)) (q (w 0x1672001c0090005 0x242cf40f58012 0x3f6004874081ef 0x2cda07fc0090b21) (w 0x2401241058012 0x41e0048a1c804b 0x28a087c0090311 0x2400d40a38012))) (q (q (w 0x45e004841e8037 0xf4a010c0090041 0x2405041298012 0x28601783f68013) (w 0x229a020c0410175 0x1dd40e640bb909e 0xf9400883aa82a3 0x5f6224803e82e3)) (q (w 0xb620c4c0bb0001 0x55c3d0418d8522 0x3f20cdc5830dce 0x14ac2b840fd81fe) (w 0xf64018419f85e2 0x7062b081ec837b 0x72e3fc82f50d99 0x28b20eecb791c1d)))) (q (q (q (w 0x31d402841e381c2 0x35c1d4818e80a3 0x7343b78a5483d3 0x3b445b87e7023a) (w 0x231c2b08555139a 0xe441c98aeb0c7e 0x158c39581e9031e 0x7a6538820e839b)) (q (w 0x46c1c98aeb1c59 0x64c0c7839103d2 0x2cfc3e441e987e2 0x7a60c781e903e7) (w 0x22da0f9c1f3031d 0x1cac13089950bfa 0x30c12e8287067e 0x19f41c8858100ba))) (q (q (w 0xb1c0f4818f06ba 0x27320fac18f0c7e 0x7d60c781f5023a 0x8f40e481d917d5) (w 0x1a9c0fa884f04ce 0x7a40f9863f00d2 0x34fa0e4c18f039a 0x231c27d864f0986)) (q (w 0x4c43d88af0fce 0x64c16381c90cae 0x19240f9818f0722 0x115c52541c9839a) (w 0xa5420284c3116e 0x22bc3f384fb0c9e 0xea432b801310f6 0x19240f983910326))))))) (q (q (q (q (q (q (w 0xe441c981c915d6 0x63c3e8818f039a 0x1b6418882f68393 0x7661018d2c839b) (w 0x1b120f4c8cf06e9 0xee3d78dc10076 0x1c2203ac07501fd 0x36d413641f39b02)) (q (w 0x102c40841f598b6 0x80e01482948403 0x1c22107caf10235 0x46a0aac6e702aa) (w 0x5546be422b84d6 0x39c36b41558b06 0x4c40b2867d028e 0x53c12d86f91c82))) (q (q (w 0x2ea118c03f00ba 0x53c118823394f2 0x1be2100c20100ba 0x5ae10087bf02d6) (w 0x80647b88ed0cf9 0x5d402e88f50175 0x29c10042318652 0x29e0ba82310f52)) (q (w 0x20da100c2e713a1 0x20ca118c45704ba 0xfec41b83e110ee 0x1f6c1d187f304ba) (w 0x35c415423b8742 0x10bc32188650476 0x12c001862f084a 0xfc21e80230e9a)))) (q (q (q (w 0x192c2e28a55014a 0x11fc32086350876 0x213c3c780db02d6 0x32440180a70e3a) (w 0x324401803f0462 0x17ec51880cc8007 0x11fc0dc864b0a86 0x33c06488028047)) (q (w 0xc36b884f0f1e 0x1741438a42814b 0x294053c46305ea 0xc36b81c7106e) (w 0xe0b5884f0f1e 0x46a052c25f0235 0xd1c32040c983ee 0x21aa066ca090372))) (q (q (w 0x17e6fb876d00be 0x288a0dcc3ff0ead 0x39408d41f7822e 0x94c42980e48463) (w 0xb408d40e58236 0x18dc0cf843a805b 0x379a0cfc8651182 0xd408d423b803a)) (q (w 0x169c302801a806b 0x1814236401b8b6a 0x8c1088640847b 0x24613580908047) (w 0x84606d83670f05 0x94e5f181fb0ff1 0x3de24480f70ca9 0x1e0a037c06f020d))))) (q (q (q (q (w 0x41e3da87f908da 0x65414e834f0699 0x17f207ac0ff01ea 0x15844df40ff85e2) (w 0x70606d81c0832b 0x42212dc2f70d8d 0xad4084425f9af2 0x48408f807484e7)) (q (w 0x1d403788c280eb 0xd5c1aa82570b32 0x67a037c42306ea 0x7ec321876d01b6) (w 0x1d62b081ed08ae 0x15840f68e550de5 0x1e843c385c3051e 0x35c2b1890300ea))) (q (q (w 0x55203ac0d71afa 0x1d606b8075027a 0x4863d781fb0f41 0x9f60fd82531075) (w 0x1d42140c29503d9 0x7ea0c2c18510d2 0x8e06d84570046 0xb843ce8c4508a1)) (q (w 0xfc2c1807504da 0x1d4136896a8507 0x48c37f42838506 0xa0e141803e851f) (w 0x25609e80951a8d 0x2543bd81b100dd 0x1e7420286e707ea 0x1eac39687a31206)))) (q (q (q (w 0x22a037c0750506 0x1124037408b84b2 0x37dc2c1813d026e 0x86c1f7406f807e) (w 0xbf41b68be50a22 0x35f204ac4c305f2 0x86e061806f80de 0x115c202813f1445)) (q (w 0x2abc23680228507 0x7b43d787a108ae 0x8437342918ef6 0x130c3d08d630d0e) (w 0x1dec0d882910f56 0x1e9c14a81ed0436 0x8603780750f5e 0x2da437d83a30505))) (q (q (w 0xa02148c13d124a 0x1b944d1829781b6 0xccc197821b0862 0x8603780210246) (w 0xae214cc40f1515 0x18c07a429b879a 0x13fc14d88aa80c7 0x9ae135845081eb)) (q (w 0xf7a09cc1390c2d 0x46a14dc69d09c6 0x1e46f080918122 0x4f409b8d9509fe) (w 0xbec3c3429d87e2 0xfc423682110f1a 0xa540f685bf0c6e 0x1d403785bd0c0a)))))) (q (q (q (q (q (w 0x367c06d82fa854b 0x7b41528a151b3a 0x1d42df8637052a 0x84414042a580de) (w 0x367215bc3f100de 0x50415b82c7852e 0x84037829d054a 0x3d4503429d8436)) (q (w 0x36543fc82a587c2 0xa961528106856f 0x1746ce828701fd 0xadc14a81ed054a) (w 0x1d409e806f026e 0x7b421a821081ff 0xa9609e8137052a 0x18142de8141058e))) (q (q (w 0x84037829d01fe 0x9f440b40ff8436 0x16f432083f101fe 0x20b214ec0210282) (w 0xade22b82fb1862 0x1e843c385c30271 0x18dc320829d056e 0x8440a085bf0b7a)) (q (w 0x1d41f8829503da 0x3fc037821b0042 0x4dc22487f8853b 0x84409c42c7827a) (w 0x1bc3c1879d0c02 0xdd41598ac48423 0x1eac2c38d8f0846 0x1e8c396877b0362)))) (q (q (q (w 0x16f430285bf10ca 0x19040fd87868593 0x4e2167c1410b7a 0x50416482cf05e2) (w 0x4e626f806f00ea 0x1a7a164cced0d81 0x183c0318a6b0866 0x1ca43c382c90c96)) (q (w 0x36c069877b0f12 0x7b4108813901b2 0x8414e82c7052a 0x4f403781370436) (w 0x17f40f6406381fe 0x367414a828705e2 0x1a42069cd9500ba 0x18c06940d98c1e))) (q (q (w 0x8603780210436 0xa52031cc210235 0x1f9c22440d380de 0x50408e81f081ff) (w 0x1e5c09186e8826f 0x18dc17d82808273 0x86c15281410b7e 0x1d43de87c50272)) (q (w 0x843da87b900de 0x7b453182828273 0x28a2108c2950f6a 0x7b208bc457022e) (w 0x59c108811701a6 0x1bc3da81390f82 0x1ef43e287970e62 0x1be01087b900ea))))) (q (q (q (q (w 0x8403787b30891 0x3582010c02100b6 0x2c6a010c021027a 0x115c334866b0012) (w 0x34e12b837480df 0x34a09cc1f90f39 0x4c01040d385da 0x316c10e845083f3)) (q (w 0x108402442119312 0x99c58584108437 0x29bc0bc8c4711ca 0x213c034805f1922) (w 0x160c2e387af027a 0x17e00980d7140a 0xb2409bc879026d 0x240c01f832507c6))) (q (q (w 0x7042b081ed1bee 0x213c3b6801300be 0x7062c2800280bf 0x367a02fc05f01ad) (w 0x115c09b41c18382 0x1fe209bc3e30592 0x99c0a9421d983e 0x17a12bc14f0706)) (q (w 0x5ac408405f8336 0x17e02f80d682d7 0x3282001c0031021 0x914087419b80f2) (w 0x2bf457d410f8492 0x311c65b424587fa 0xa0e6238c9e8493 0x17c37f81370521)))) (q (q (q (w 0x7b406d81ed0026 0x48c2c181c1052a 0x213c09186f30dca 0x7b407f827c8523) (w 0x19040f6801303f6 0xa540f68a550b7a 0x30140bc831281ff 0x1a41d186ad11b6)) (q (w 0xa7422487ea853b 0x205c14a81ed01b6 0x17c07f87d1101e 0x30b408b40ff8026) (w 0x1e540f684490f06 0x1e043948787052a 0x4c14880ff0f1a 0x70402f884f0b06))) (q (q (w 0x43e087866281ff 0x22b207bc18b01ed 0x45e26f826100f2 0x3dc16c84c30cb5) (w 0x348c3f88ca10ff2 0x62e09e807900e6 0x7b40c58137051d 0x48c08e8013022e)) (q (w 0x49c092813f0666 0x2d9208bc4df0b06 0x4744e681170892 0x160c14b4117827a) (w 0x1fc43f6810e8247 0x1cc0368d230662 0x3282087c2d900f2 0x4f40878cbb056e)))))))) (q (q (q (q (q (q (q (w 0x178c2df86371182 0x5042de86410b82 0x32ec34084ac821f 0xc1409b84871062) (w 0x46c0af81ed021e 0x5042df86590026 0x1b414680f6821f 0x216416c84a900e6)) (q (w 0x160c407881316b6 0x16fc4608659021e 0x213c08b81230282 0x3fc08d81c109be) (w 0xfe207bc01300be 0x2b7c087c3e30866 0x130c4748de90d3e 0x1e1c3c88795052a))) (q (q (w 0x4c07b878d0f02 0x213c07f811b0b06 0x10207bc1c100be 0x95c4fb84110632) (w 0x30740a98267029e 0x2cfc22440ff827a 0x55c03c86ef022f 0x70407b80ff0236)) (q (w 0x48c08b8b648247 0x70407b80ff0236 0x105419140f7827a 0x3dc11681c081ff) (w 0x36441df8c748247 0x84412f827504de 0x35dc2c1812589fe 0x3de07b81c10246)))) (q (q (q (w 0x28e16b82a90145 0x19c260893f0d41 0x1cc05182d88247 0x2e1a025c04b035a) (w 0x42439781a1075a 0x1e6c13683e712de 0x36c0f682950147 0x213c3bd805f018e)) (q (w 0x25bc065412781ee 0xf9c09b81ed0146 0x28e00987af04da 0x49c05181370501) (w 0x3dc00987af0f42 0xa40f640a380be 0x213c07b877b01b6 0x8a2065c0f7055e))) (q (q (w 0x17c42781278052 0x26fc612413f8026 0x32c09f829503da 0x1e84051879d0272) (w 0x3dc009805f0f4e 0x2d641068c80827f 0xb9c55d8c1b022a 0x36c05380230476)) (q (w 0x7b400680b5015e 0x17404782950542 0x1dec3cd813f007e 0x4c3d787a1109e) (w 0x9b4182402381ee 0x224543865e811f 0x4dc24381ed0952 0x12c0a04089860a))))) (q (q (q (q (w 0x222057c5c50bf6 0x4c3d787a1011e 0x2263d3811b035a 0x130c09e80cb1a92) (w 0x46c00987af0f56 0x1e9c427877b0046 0x48205ac05f01ee 0x7b406d80af0c96)) (q (w 0x46c05a803f052a 0x1dec02f87a70046 0x7cc009884f01ee 0x8e07b87a1027a) (w 0x3dc42782970ef5 0x23e02f80a3011e 0x46c04781230111 0x213c3bd805f0146))) (q (q (w 0x8a044c02301ee 0x4f40448d47045a 0x1e8409e81f301ee 0x1b8c360408981ee) (w 0x2bc31e864b087a 0x1e9c72b8b3b0236 0x8c10f87af0f42 0x7b406d8013137e)) (q (w 0x17c044803f052a 0x23e42780f70ef6 0x2bc16c8c4d0235 0xbec13c863d0bf6) (w 0x1e9c047879d01f2 0x8c00987af0f42 0x7b406d805d050e 0x17c044803f052a)))) (q (q (q (w 0x7cc42780f70ef6 0x8e09e80f70f42 0xbd402fc1a705ed 0x72c10e89868113) (w 0x23e3fa87f10ff2 0xff458b80e71c1d 0x28e08d814b112e 0x2d60958455028d)) (q (w 0x22640a58b171305 0x8bc18280b50326 0x5c442783e30146 0x225c0ee89b68147) (w 0x11246cb40b58292 0x8cc02e40cb8046 0x32e06580f78146 0xb84134809d0705))) (q (q (w 0x8c435409d8156 0x193c44c86d881f3 0x2c1c70941158072 0x32445858a4f188e) (w 0xc0c48182bb055a 0x4c50285830f4a 0x272091cdf70196 0x9b4091809d843e)) (q (w 0x4de44c86668247 0x149c2ff809f1921 0x160c0a580c70876 0x1904321863510ca) (w 0xc0c48183251862 0x7b42aa80f9140a 0x37dc06581230ac2 0x31d44968bf6813f)))))) (q (q (q (q (q (w 0x87c6da809d1b22 0x4bc1f4839a813b 0x27404f413d801a 0x7da04ec03f0246) (w 0xa540f6883f08ae 0x1c6c38887090e02 0x27e0118da31846 0x1c5404f80130e45)) (q (w 0x48e011809d0196 0x15413a8d9117ed 0x5741168c5b04be 0x1d12091c09d0246) (w 0x2c2c141413f988e 0x37340d58ada8283 0x50436681cb12b6 0x1fe43f884c3183a))) (q (q (w 0x2c2c64f41418fea 0x1aa43668dc3160e 0x46c6508de912b6 0xa540f684570282) (w 0x1fc43fa87f90986 0x2419b4153909e 0x2c2c124400988ae 0xb5404d848482af)) (q (w 0xbd404dc42f021a 0x1b5402280cf0bfe 0x3140048157021b 0x17ec31a885110ca) (w 0x192c32086430b6e 0x57622b884f1862 0xac0608adb0d69 0x45432780cf0296)))) (q (q (q (w 0x30740ae8039105a 0xae22b884f000a 0x36940a5812f0739 0x23d418c8b390332) (w 0x29d41008a828183 0x2c2c0608cb70286 0x314004810d08ae 0x17ec31a885110ca)) (q (w 0x192c32086430b6e 0xac22b884f1862 0x18f42fd80428013 0x30e40e686d90183) (w 0x7dc20489fb0c9e 0x1eac3a8882d0622 0xac08d80090072 0x54c14a81ed08ae))) (q (q (w 0x26065809d0246 0xc1a015c005026d 0x1ac35c8dc3160e 0x2c2c47a802b0236) (w 0x7b41d181f71822 0x1d6441d8405052a 0x213c00487af1062 0x32c04e812302a6)) (q (w 0x436117813e8013 0x81c6e18b07195d 0x222086cb0b021a 0xe8c08686d1180a) (w 0x205c42c829503da 0x24409880f0fd6 0x4c091809d0196 0x492004c09d01ae))))) (q (q (q (q (w 0x2740048089845a 0x2760118d968013 0x101461c89fb0c9d 0x2ec02e41238812) (w 0x24065809d133e 0x2ee427807a8013 0x496004884f0ed9 0x7b41d186f103ed)) (q (w 0x1e1c394877b052a 0x49406b884f0f1a 0x32c3c18787185a 0x2bba065c84f0012) (w 0xb840fa8d9112ca 0x215c27f80890176 0x213c01187070156 0x246ce80090196))) (q (q (w 0xe5427c4009909e 0x2c00881c90722 0x70400480cb802a 0x3702092c0090f36) (w 0x11ca09bc84b0aae 0x15c43d285270ac2 0xbd431a88651752 0x4c48186410c86)) (q (w 0x1b1435081371136 0x5dc0ba85830f56 0x253209bc12501f2 0x1b340e580cf0786) (w 0x4de09b8df6827f 0x54e09281790965 0x1c3c611810f0525 0x1e9a0aec023109e)))) (q (q (q (w 0x1b1435087af04aa 0x4940bb84b282bf 0x9740a9813702ba 0x27c3914153826e) (w 0x27e09b81530046 0x25320aec3a303ed 0x20c417a80cf0136 0x3140ae80450daa)) (q (w 0x18d44288865011e 0x190432185b70bf6 0x7b460884830c96 0x57c047c295008b) (w 0x5dc2048175109e 0x4dc0a98125013e 0x26c04787aa8137 0x27c0ba81770812))) (q (q (w 0x4dc0a98125109e 0x26e09b80d70026 0x17a04fc7d10891 0xa540f68c110746) (w 0x5d4368809f1b9a 0x1c544c0881702ee 0x204c42c880f0046 0x49404d825d01ae)) (q (w 0x27e04e809b826e 0x5d404d81c102bd 0x374c092809f02ee 0x4dc06b409f8136) (w 0x367a04fc013013e 0x22204dc09f0136 0x8c384870f0b06 0x21ac611409f8136))))))) (q (q (q (q (q (q (w 0x4de1168210818b 0x1545fb8379124d 0x349c0a9c13704da 0x49404d84df09fe) (w 0x150c2c1803a82bf 0x36d409b8d9117ee 0x35c09281750156 0xee04f809b02be)) (q (w 0x33c0f6409d813a 0x36546f380a7052a 0xec04d80ab007e 0xee092809d02ea) (w 0x2766cf87d102a5 0xec04e846f0f41 0x312a01dc1250136 0x130c36c409b8986))) (q (q (w 0x130c0e640438086 0x27e133811a813b 0x46a055c22f0389 0x8bc105412584ca) (w 0x54e117827a826f 0x46a0afc1ff0235 0x241c08d417984c6 0x64e57d811a8317)) (q (w 0x46a0cccb3d0235 0x104408d41a18b96 0x71662e811a834f 0xc120e5cbdf0235) (w 0x119408d41dd845e 0x7d6117890e83e7 0x46a0ffc22f0421 0x337c08d420186b6)))) (q (q (q (w 0x82e117837a840f 0x46a0d4c1a90235 0x311c08d420d85c6 0x1ee03d811a8423) (w 0x46a10ec2b10235 0x8dc08d422d93e2 0x8de11788e68467 0x46a11dce1d0235)) (q (w 0xbac08d4249867a 0x95e11782fe84ab 0x46a131c3ed0235 0x8bc1104265875e) (w 0x1f603e811a8443 0x46a133c35d0235 0x388c08d41bf837e 0x9be18e811a84d3))) (q (q (w 0x46a002c0050235 0xcc08d42759796 0x7660ec811a8067 0x46a13ccc1d0235) (w 0x8bc0bd40bb8176 0x5060a0811a82f7 0x46a07fc0ff0235 0xac08d422f84d6)) (q (w 0x2d605a811a8057 0x46a122c2450235 0x80c258411b82ae 0x2c1c0a1805082af) (w 0x53c0208b291616 0xec011871507c6 0x21fc200815a80a3 0x2ca413781ad1896))))) (q (q (q (q (w 0x28d428882190082 0x1c4441f8da300de 0x1c5c380814f00a2 0x130c0ab845709be) (w 0x3e438d87230e3e 0x10601d80230e2a 0x4c020800f0075 0x3e01187090382)) (q (w 0x3c01d814f0145 0x6d41b281a68083 0x34cc103809f181e 0x1bc53f40518292) (w 0x4540c184c3034e 0x84444c8b0b021a 0x1408588f50056 0x32c0288409109e))) (q (q (w 0x1440b0811b04f2 0x8a413c8157029e 0x5040658203109e 0x3c01d8157029e) (w 0x26c327402b8082 0x30e45838c9f0cce 0x370c4fd88f51616 0x21440918a8080a3)) (q (w 0x327c333864f060e 0x30e4583810d00a2 0x370c4fd88f51616 0x1be0638a5e80a3) (w 0x52a04dc12b028e 0x372c1d1840500de 0xb0c0a781571b92 0x53c42780511822)))) (q (q (q (w 0x3c01d81570406 0x23d444c8bfe80a3 0x5840a789fb029e 0x104007803b00a2) (w 0x30e4324402b8056 0x1bda020c9fb11ea 0x1bda028c6d502ca 0x14402086b102d2)) (q (w 0xec0a7802b101e 0x8a4044402b801e 0x80c42784ff1a4e 0xae009802b09be) (w 0x622020c1710169 0x55c0a780f7133e 0x3e015800f0076 0x1cba015c023018a))) (q (q (w 0x59464888f51872 0x160c6fb82510dce 0xec101814f027a 0xae015800f01ae) (w 0xe01585810005 0xe00180d7001d 0x1e54261876d06fd 0x1e4458986891bd2)) (q (w 0x1a7c3c3843503ba 0x240ba86c302ee 0x1c1c05d8b090f02 0x2c7c001884f0046) (w 0x240bb869f0176 0x8c3838b090f02 0x1614001884f0f1e 0xe42780030ef6)))))) (q (q (q (q (q (w 0x15cc34288bb08f5 0xa5438940098986 0x45c6d1800908ae 0x1c8c38a871f10d6) (w 0xc01081970e36 0x84435400f859a 0x6bc38a40238006 0x7ec00f402b8e16)) (q (w 0x22ec38a82950077 0x8c015846d0c1a 0x1c8c38582cd001e 0x35f2007c0030042) (w 0xb34093402b8006 0x1d4c14a89be80a3 0xc16681b10f2e 0xa543db406f8f5e))) (q (q (w 0x59c3da831f02ba 0x1e5c39887bd0f72 0x3840cc40898006 0x1b143508a2d1872) (w 0x4e426181d50532 0x1734450409f8f4e 0xcac051c60f0bf6 0x115c6b18a730d0e)) (q (w 0xbc41668295003e 0x1bda05dc4c3016b 0xa54209864b01b2 0x45c3f8840500a2) (w 0x224178809f0176 0xb3400280cb00a2 0x29ca04fc00f022e 0x2be460886f306a2)))) (q (q (q (w 0x2a2c35640bb8332 0x304402f40c58812 0x2ea02fc7fb0da2 0xe8c062805f1872) (w 0x1fac42c82950ff6 0xbc404f87a1101e 0xb3400280cb0112 0x27e0078051022e)) (q (w 0x18f430786910df5 0x5742048c39013a 0x2d418f8295003e 0xe441687f50c9e) (w 0x27c3d588130ea2 0x45c028808905e2 0x27600782cd000a 0x52c03f80e70511))) (q (q (w 0x59c53184570136 0x80c0a780030f72 0x23d40cc409b82ae 0x53c0b782851132) (w 0x38451680e2813f 0xe8c02f8899118e 0x203c40987eb10b2 0x55c04d82f1013e)) (q (w 0xc04e814f0406 0x3c1668005022e 0x2be4047405f8196 0x205c3fc84050cce) (w 0x14408b80051076 0x17c3d782cd001e 0x30e404586b8811f 0x1f140478295008a))))) (q (q (q (q (w 0x205c3fc84050006 0x3c02881171076 0x11602f87af059a 0x2d02045caf90ccd) (w 0x1ae437f825907ea 0x1144b0808b1872 0x1ebc00782cd000a 0x45c3fc80030f8a)) (q (w 0x89402f883b102e 0x572022c00300be 0xcc43bc405f88ae 0x9340d6806f0cc6) (w 0x23e449860510da 0x1fc420282950825 0x224c30688bb011e 0x26e022811700a2))) (q (q (w 0x20b402188d50399 0x57443f84091872 0xc7c14a801f0746 0x1d443d582f10c9e) (w 0xb34712882d0072 0x352c00f40438fea 0x4bc1f48261112a 0xc04d87ab0086)) (q (w 0x14404482f1001e 0x10e1668045022e 0x10c407808f1025 0x45c028808905e2) (w 0x3bc30f4043808a 0x17ec3158aab0772 0x1dc32f865d0802 0x6b42d18919009e)))) (q (q (q (w 0x59c3da8a630986 0x1cc43de87b90f82 0x2282027c0030f2e 0x1e7470580778656) (w 0x1a1c1d1860f0bf6 0x130c0d68d6310fe 0x58a044c45705e2 0x224713408f8006)) (q (w 0x80c0ab804f011e 0x137c08b80450086 0x114c22d80fc8113 0x35406e80710802) (w 0xe8c4f78c4b10fe 0x204c5ad87eb10b2 0x2243a1880b101e 0x80c0ab804f05e2))) (q (q (w 0x45c26f82cd0086 0xcb40304043808a 0x93441887f90f5e 0x89400187c51076) (w 0x45c0228043102e 0x32c21a40438006 0x122027c043008b 0x7dc1ff84070ec2)) (q (w 0x1ee43da8a6308ae 0xc3cb87310f7a 0x115c0dc86c08093 0xafc478892880c3) (w 0x8ec073810917ee 0x2be445788c700aa 0x2a8406583f307ba 0x15614a801f0746))))))))) (q (q (q (q (q (q (q (q (w 0x3a42608653148d 0xffc20188ab0eae 0xe8c17b86d100aa 0x202c40787eb0d5a) (w 0x18d442888bb00c2 0x8bc302860d121a 0x13c02482f108da 0x1427f84df0006)) (q (w 0x3c0218295003e 0x38a024c2cd00a2 0x13fc02480cb0122 0x357a024c0030086) (w 0x53c0b7828504c6 0xb14494810880ab 0x39c0d483bf0276 0x574603808b0476))) (q (q (w 0x1fe404886b9080e 0x1d644188055008a 0x1243d787c5102e 0x1414a801f1542) (w 0x14400782cd0006 0x10c06584ff043e 0x1844220865c800b 0x1143da8145003e)) (q (w 0xc3de87c50f72 0x140ff8487059a 0x14414a40498086 0x203c30887ea80ab) (w 0x13c02a801f00c2 0x181430688511176 0x13fc166846d05e2 0x10c00281ff090e)))) (q (q (q (w 0x197c30840558092 0xa54120801f065a 0x20c402287f904be 0xb3402480550f5e) (w 0x7fc24380cb00a2 0xc32024c043000a 0x3d415c80ab037a 0x108413b81471156)) (q (w 0xbec35180c704be 0x184432e863b00d6 0x1f143dc80450f6a 0x3c16680030f7a) (w 0x7fc24380cb09fe 0x55c0a78043000a 0x13642b8400f8092 0x2144307867f06de))) (q (q (w 0x9046ba86110cbe 0x23c12f82f102ae 0x55c065800308ae 0xdba022c1ff090e) (w 0x90430785fb00ee 0x1fac308825f0cbe 0x1143d0880f16b6 0x32c16682f1009e)) (q (w 0x10c00281ff090e 0x894007804902ae 0x96a002c0030092 0xa5400f400f94c6) (w 0x1600980048087 0x3fa022c003044d 0x1e6c22440498456 0x31c066404f8b06))))) (q (q (q (q (w 0x5346088c91003e 0x66409681e30ac2 0x9645378063061e 0x1c241fa83750482) (w 0x1e5c0d887ab0f3a 0x1d43cd87a10f5e 0x1402785830006 0x1584002404f859a)) (q (w 0x1562c1804480a3 0x22f4030404f809e 0x11b203ac01f00c7 0x158403a406380c6) (w 0x6c416684ff08da 0xb343d087af0f2e 0x160c0278003000a 0x232400f404f80aa))) (q (q (w 0x65416483e30906 0x1ebc3d083f50f3a 0x67a03bc60d1176 0x1dc4494089819e) (w 0xb343cb81b10f56 0x160c0018005009e 0x1d2027c583008a 0x1e8427f846d00a2)) (q (w 0xc16687af0362 0x154015804f0b06 0x13e0b98b548057 0xac06b4051829a) (w 0x1554002402b800a 0xae65380058056 0x7c6b180a30d0d 0xac50a84c3052a)))) (q (q (q (w 0xa1c6ca87ab0f2e 0xb340d8800500ba 0x1e8406b80030026 0x35c3d340558056) (w 0xac3d5805500de 0x1be1fa8cd480ab 0xd2c14f84fb1a79 0x4c02a406f80de)) (q (w 0xd4411a4045808a 0x5ac14a808314e6 0x36542c282f1010e 0xac022800500b6) (w 0x4c01580d70006 0x1560b98148808b 0x16e001800500b5 0x1400180211b2d))) (q (q (w 0x91423a8cd680eb 0x12472b81810326 0x1416680030082 0x15ca020c045043e) (w 0x21941ba83bb0e96 0xd5c159860f0c6a 0xc8432586410c86 0x1e741d181211a96)) (q (w 0x1e9c4df86e70082 0x1e8c3d781b10f42 0x35c02d80030e5a 0xac03a8295003e) (w 0xd446a54041859a 0x7c0028d9f046a 0x140208d95059a 0x93c015829500b6)))))) (q (q (q (q (q (w 0x11042fc402b800a 0xa540d6801f1142 0xac02d82cd142a 0x1741438ca71b3e) (w 0x329c06b402b800a 0x146ca802b000a 0xac002824e8057 0x7bc1218662800b)) (q (w 0x1600980048057 0x8c002805700f5 0x1406187068083 0x104010c0030042) (w 0x114061807a808b 0x3672020c041000a 0x143b64045800a 0x10600980408093))) (q (q (w 0x5c40e289e30331 0x7e4383405b967e 0x23a46f4869e80eb 0x1e040208787021e) (w 0xa543ca84c31612 0x1e443c68049000a 0x15c0228057000a 0x1e0421a8d9c80ef)) (q (w 0x1de02b8077000a 0x1dc020804902f5 0x4c02b804500ae 0x1162ac80748083) (w 0x8400280030046 0x860028003008a 0x281401e85630f4d 0x1044818583064a)))) (q (q (q (w 0xc0c024856503da 0x1ea011cdf70026 0x8c0618021000a 0x1d60118294808b) (w 0x1e340ae806f11d1 0x1dec3948783185a 0x10400280030efa 0x1d40f680450046)) (q (w 0x1ef402f87c480df 0x1e5c39887b502ce 0x40202fc0410006 0x115c2618c390812) (w 0x1de3fc82ab0fe2 0x1e7c3d384c30201 0x30e44cb407b8f5e 0x1d62041c4571822))) (q (q (w 0x20c0ae81010986 0x245466a4083880a 0x20c209864b0c1e 0x17c03b840500f6) (w 0x1040228023008e 0x84037807503da 0x10601180d70026 0x1043c880230185)) (q (w 0x30c3c34041800a 0x8e01180050082 0x106011800302a9 0x10400280c31611) (w 0x25640a440418046 0x1040a785ad008e 0x158c00280231612 0x8e00280231612))))) (q (q (q (q (w 0x10603c8a7b0e29 0x532011c0130045 0x26240ec8d8708ea 0x8c01084ff115e) (w 0x11605488c68043 0x329c024826d0041 0x9b40ff80228043 0x122010cca70042)) (q (w 0x2a32010c0210ac6 0x23a46ce825f0482 0xd443c38023052a 0x1dec001877d0dca) (w 0x30a001c021000a 0xe00980030042 0x2c05480130fcd 0x1f4400180050f02))) (q (q (w 0x143c085630006 0x1619480038006 0x298a009ca570005 0x371c3da86250052) (w 0x4c3e087c50f72 0x13e427d83dd07c6 0xc2f9826d045a 0xc14a801c8027)) (q (w 0x21440b381b68043 0xbc12084a91306 0x339c0ed84890356 0x1ef42ec84c3047e) (w 0x17243e087c50f72 0xc2f984df0042 0x682009c013000a 0x213c3e287b9037e)))) (q (q (q (w 0x4a2009c0030026 0xa9c28585470a8a 0x182c432892b18fe 0x1fac20684c30c12) (w 0x1fd43fc873b0fda 0x9b411684fb1ad2 0xa400f40238006 0x130c31283a3005f)) (q (w 0xbe072802e8093 0xdac3c8871f039e 0x170c017405f8006 0x358402487870e2a) (w 0x8c2017c00306d6 0xa433988090b8a 0x339c20282410a1e 0xbc3ca8723102e))) (q (q (w 0xf741f1805f0046 0x358411684fb09f2 0x4c1b585f304da 0xfd420640238006) (w 0x1fc4407802f85e2 0x17c011878d1062 0x9b427c83e31ac2 0xc009836b0be6)) (q (w 0x17cc1f182448047 0xa543f440498006 0x18043c1871101ca 0x126001804906d6) (w 0x10e45183a30085 0x1c7c0e780e51009 0xc1b58791052a 0x7c22b8db080bf))))))) (q (q (q (q (q (q (w 0x13ec0c583dd052a 0x10e0018043080a 0x170c14a80e5003d 0xc1b587870e2a) (w 0xe8c042823080df 0x8fc14a81ab003e 0x17cc02187950e46 0x20c2021c00300be)) (q (w 0x1bc021878d005e 0x1764244804900be 0xdac26f85c91ac2 0x1400180230026) (w 0x9b401981a08027 0x4c06180030026 0xc23a83808027 0x8b427c8003128e))) (q (q (w 0x8e00185f304da 0x4a016c02d0005 0x4c2ac802304ba 0x8e08980028027) (w 0xa017c3610005 0x814001403383fa 0x1262f980028087 0xa02fc1910005)) (q (w 0x4cc001406f826a 0x1de098800280eb 0xa03dc33f0005 0xd1400140838682) (w 0x21e1a18002810b 0xa045c3490005 0x57c001408f8192 0x26e1af80028123)))) (q (q (q (w 0xa04ec3390005 0x9fc001409f86c6 0x2a655b80028147 0xa05aca3f0005) (w 0x19dc00140bb97d6 0x3265f78002818b 0xa065c9410005 0x321400140d58836)) (q (w 0x376636800281b3 0x132070cb910005 0x3254001404d800a 0x3a6002835881cb) (w 0xa077c9490005 0x80400140f583ea 0x3e6105800281ef 0xa07ecadd0005))) (q (q (w 0x250c00140ff841a 0x43610e80028217 0xa087c37d0005 0x8dc00141138466) (w 0x46e1728002822b 0xa090c98d0005 0x2fc001412395d6 0x3ce0798002817f)) (q (w 0xa094c2490005 0x1404001412b8702 0x2660028098825b 0xa097c33b0005) (w 0x8e40014131878a 0x4d647d80028267 0xa09cc2650005 0x204001401d803a))))) (q (q (q (q (w 0x1f603e80028103 0xa09dcaed0005 0x272c001414184ce 0x5160a880028287) (w 0xa0a3c8ff0005 0x140d2414b84d2 0x2e605c800282a3 0xa076c0ed0005)) (q (w 0x1402540039c02 0x1600280ae8097 0x314057c43f0351 0x4c01f413b8276) (w 0xe7c08c810282ab 0x4240bf83b10062 0xa540bc81df03c2 0x72420e8a89036a))) (q (q (w 0x4c01080810262 0x206048808f02aa 0x52c02f81e5025d 0x4cc20e8dff1512) (w 0x1232081c091011e 0x1ec04e8baf0412 0x244040808f00ba 0x3ba040c01302aa)) (q (w 0x4c412280af013e 0xa52047c0810026 0x1904129409f82aa 0x29542fe85bd039e) (w 0x130c1d1829a815f 0x1e343c1878f11d2 0x3be00f87910f2a 0x368c0cb84570011)))) (q (q (q (w 0x2638f871b0e46 0x1ed40b38a63145d 0xd2c0f882f307ba 0x47403e808508ae) (w 0x3bc00480af01b6 0x1f600f805d050e 0xf441a5811d0109 0x1ee42e180db05e6)) (q (w 0x1f43c38715102e 0x97400f805d050e 0x554009809f003a 0x358203ec08f0102) (w 0x1f603e8203003a 0x1f2040c2030039 0x172009c0130366 0x12401f407d8092))) (q (q (w 0x3dc12a8a88811f 0x274047805f0046 0x4c048807d00f6 0x4c136811280f7) (w 0x24605f898880fb 0x20c0458129024a 0x8c12a8ce68117 0x4c03e808b013b)) (q (w 0x22e01f807d80f6 0x1f4045809d00b9 0x20a009c01300f6 0x339c05280d50122) (w 0x1260d9804903e6 0x8a2022c0450ccd 0x60203dc0130172 0x6a40e58cd702f2)))))) (q (q (q (q (q (w 0x2dc097802300be 0x5240a680c50206 0xb434181710276 0x8e009807b00ee) (w 0x4c40f380ff175d 0x1dc016807700ba 0x8e011801300f6 0x256203dc09905ed)) (q (w 0x28c09c407d828a 0x11c40781b3006a 0x1dc02d8049021a 0x8e011801301e6) (w 0x4e00980770059 0x4e00981c70045 0x1f12011c0df0f21 0xd2c042400f801e))) (q (q (w 0x4c04780d6805b 0xdc2023c13b006b 0x9d40cc404991a2 0xd4023807500de) (w 0x13b407040138026 0x4c1518223026e 0x74c2ab800d0136 0xd60548135003a)) (q (w 0x1802023cb6d0025 0x174c026405b80f2 0x5f45b6404d8426 0x1b3203ac013006a) (w 0x1e4224850d08d6 0x4c0d68d390212 0x20c0be8dd08107 0x1d401f8127006a)))) (q (q (q (w 0x5f458c40838026 0x102041c0830026 0x275423c871107ba 0x1af42ab80b1003e) (w 0x18ac3028a7d0212 0x198c5bf85e510da 0xfc09381eb0066 0x1c1c38d8075049a)) (q (w 0x1c52020c0130106 0x198c2f288bb17c6 0x25d2045c013049a 0x1de4302852f10a2) (w 0x542047c1ad1126 0x1692048c2150ba6 0xbb438a8091005a 0x20fc045808f05d2))) (q (q (w 0x1c440148071003e 0x1c6c3838041168a 0x1d404187010e2e 0x4c136803f0b02) (w 0xf8c2ab839a8083 0x4c01c81271a46 0xb4a020c03f0082 0x10203ac28b05d2)) (q (w 0xb0201ac0351ac2 0xfc009812700f2 0x10438281268083 0x9b401a803f025a) (w 0x106068818c806b 0x4c03c84490fe1 0x32c05d40838e36 0x181403c81068117))))) (q (q (q (q (w 0xaf4331813510da 0x2fdc21a81eb0192 0x4c017898909fe 0x8f4385409b807e) (w 0xaf4331813510da 0xbc4c48bf703d6 0x68c009809b1aa6 0xe9c286402f807e)) (q (w 0x1b343f58d4f0c02 0x743fa87b51a72 0xa403c8449003e 0x26e00981ad007e) (w 0x32427d8d3d0e29 0x20fc385808f032e 0x112400f801d0e22 0xbc04d871f0052))) (q (q (w 0xd401f80830026 0x114401f402f84da 0x1e422489ec8107 0xd401f80830116) (w 0x20e01782410026 0x20c04584510fbd 0xd4009802f0482 0x112458c402f807e)) (q (w 0xfc0178013006b 0xa400e402f8222 0x1d402081048107 0x1cec66a824d01a6) (w 0x348c5b68ca10fda 0x178c302807900e6 0x16fc2e085bd1182 0x474009801f14aa)))) (q (q (q (w 0xbc6f680830892 0x3352020c02904da 0x9340698869009a 0x198c448850e809b) (w 0x13c40f583ff09f6 0x1ce1f18b4514d6 0x21a402680910e05 0x38842f2404d849a)) (q (w 0xba438a8da3009a 0x7c41f808f05da 0x1cc388802900e2 0x1c2c6f6871f049a) (w 0x1c5c38d81ad0106 0x9b400980410e02 0x4c01a84df005e 0x61c0c28730805f))) (q (q (w 0xbe017803e806b 0x158438980610e29 0x22ec27f80ed0e16 0x354c0cb846d0c1a) (w 0x3b4385821f0e0a 0x1b02020c02f007e 0x183445d87151b46 0x1c2c0cb87231126)) (q (w 0x1c7c07680290e26 0x155401780130082 0x10601f8117005e 0x1361f4804309e9) (w 0x4c5b182b50855 0x18601f84ff005e 0x36c0cf84570fd5 0xa41ba801f0c12)))))))) (q (q (q (q (q (q (w 0x2db44f687f90c02 0x10401780ed00f2 0x1b2a038c01300c2 0x29f467186050a62) (w 0x113c1d380db0d9a 0x348c014850d003e 0x184038807916da 0x10401780ed0026)) (q (w 0xbc08b803e805f 0x10658c8012805f 0xbe01f8117005e 0xb7c22e82f501e1) (w 0x1c603c801280c3 0x212039c563005d 0x10c037804d0b1a 0x1be2ac802e809b))) (q (q (w 0x1edc01ec4570079 0x1f043da87c50f72 0x191c13e40758f7a 0xb743078cd5012a) (w 0x1fe43f484570ea6 0x1fc43f6873b0fd6 0x1d426f801300e2 0xbc0098d23109e)) (q (w 0x1be037802900e6 0x1c4c2ac803d0e45 0x1cc38d802f0052 0x1c54037871f0e22) (w 0x39201ec03f00de 0x38a464f806f81aa 0x4b40388ded08a2 0x1cc136803d005e)))) (q (q (q (w 0x2fa203ac03f0026 0x11445b1827700de 0x4c03a802f1bda 0xf4039826d025a) (w 0x35840178057007e 0x63c095402f8102 0x2d442ab801e807b 0xfc026802f00ee)) (q (w 0x15e44f802e809b 0x4c0a4805101e9 0x59c22c8a2280a3 0x1ee453186c71cc2) (w 0x3884650406f886e 0xdcc5a3860d16b6 0x50c1a581eb00e7 0x4c1268b3501ba))) (q (q (w 0xe40f1806f029a 0x46c2aa804d007a 0x9340394075805e 0xc2c1778ab080e7) (w 0x1cc40986d90f22 0x3240e980870696 0xe6c03781eb1a4a 0x1d40038c390256)) (q (w 0x13421b802f0026 0xbc01f80770aaa 0xf457c8180809b 0x602037c02f0292) (w 0x46c0a4806f19ae 0x1dc026803f005e 0xf2026c559005e 0x522039c11b12da))))) (q (q (q (q (w 0xba027c14d009e 0x5f4026407380e6 0x53c0a4802e809b 0x1360178077009a) (w 0xbc01e811b007d 0x2a641e18872807b 0x190403781e31cc2 0x59c3e286c108ae)) (q (w 0x13401787b90efa 0x219409f4075801a 0x181430487f90f06 0x301c54c8e0d08c2) (w 0x2243684081849a 0x20430488170f0e 0x1d41268c071c1a 0xbc57c8039009a))) (q (q (w 0x25b400f40398026 0xe6017803d0072 0x7c6088a9902d9 0x53406380fb01ce) (w 0x1ee43be81670f8a 0x1d466b808080eb 0x31c603819e8103 0x1ac356814d1872)) (q (w 0x170c3c388930c12 0x7c04087eb102e 0x13403a80130052 0xe203ac02f0072) (w 0x1b62040c02f14a6 0x20e41d82cb019a 0xc240418c3916c1 0x204c0e78081003e)))) (q (q (q (w 0x13401c801300ea 0xbc03b817d005e 0xc6c981428073 0xfc0178029027a) (w 0xe40178a8f0072 0xa62b180448007 0xe01780770005 0xc0a7810b005d)) (q (w 0x32844cc86cc8007 0x39413b842c8073 0xbc59a81430436 0x4c08a814d001a) (w 0xc006806f005e 0x32449c842c801b 0x86c27f89890842 0x36006803c808b))) (q (q (w 0x1a2402281810291 0x3466b802f0006 0x294c017403d805e 0x10640dd88b4808b) (w 0x9cc12b81530a2e 0xc00984510452 0xe6c27684ef0066 0x3402280070256)) (q (w 0x15c001c03f007a 0x15644b98028800f 0xbc003813d151e 0xfc224803f0006) (w 0x1ca001c02f00ee 0xfc001801d109e 0x1dc001801d008a 0x1e12e8003805e)))))) (q (q (q (q (w 0xa52006c0030185 0xc06b401d8006 0xaac2308d228053 0x56454c82170586) (w 0x7400f8c1101ae 0xbe00380030026 0x20fc391809914a1 0xce35e87150e0e)) (q (w 0x1aa43fc84210ead 0x2db4019806700f2 0x7400f8c110052 0x4c0ac802f09fe) (w 0x30c0038a990006 0xbbc3c1402f8006 0x304007403d8d9a 0x338a007c6c70f7a))) (q (q (w 0x1b400d4045866a 0xe5c01c85f9119a 0x1cec3668783007a 0x7403280710fda) (w 0x11c0ac80130052 0x1c1406b80328037 0x194022871f043e 0x1af4383801d003e)) (q (w 0xc0ac80470036 0xbc0d98013005e 0x1f1406b800e8037 0xc00e801f000e) (w 0x3e006877d0026 0x217a017c16f0795 0xce449860d1176 0x1b64188807b1075)))) (q (q (w 0xb0c00180330f22 0x35c161802f0026 0x1c54c801d003e 0xbe009800f0006) (w 0x1e1c40b8b5b05bd 0x181447e88cd0da2 0x9045fb8e0d0696 0x4c12f810f00fe)) (w 0x304400f800f0006 0xbc003801d0052 0x19c01b00ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932439),(1,1589363),(2,1072090532207275337998464704534),(3,2040002),(4,41210936217151953296274312369671954462),(6,1589431),(7,927848188752363584),(9,1589294),(11,107212048482320),(13,927848188752412824),(14,1761474),(15,14362787926),(16,1581170),(17,7626800101776549271042559341690934),(18,1823983689890258962),(20,1892546),(21,91277847448042775972798509),(22,11409768509),(23,8855365003569337385112),(25,8670897562832241868952),(26,1360219041746509859),(29,12987471698275460718624),(31,1917043),(32,927848188081324086),(33,15771984011),(35,927848188752412736),(36,215421214094086426219935694879),(37,767557282543071790373213003798),(39,7896026206101379883147),(40,4746613744230922604270671822463110),(41,13624508557),(42,87421510426769),(45,74961001739456565005901855),(46,1917106),(47,873796743262683250),(48,4464634531226933575705),(49,40047780603555444514679510182492823584),(50,963870386419859479),(56,13019766815),(59,1302683),(61,36574212292842992492085273),(62,864778550032515105),(63,12886147105),(73,657601420891267103),(75,708186330525489717430808944659),(76,103669853657478479409840153),(80,936862535503896711),(83,70726624996401047004192790),(85,1035927981128998959),(86,9150449851753615007760),(89,512554025718722215586522456086),(90,12617859231),(94,264949393471234821048244518918),(97,1499250),(108,15772303499),(113,12886081569),(116,30225396227354094496661532),(117,12987588758330063642656),(119,41210936227062727977239881172329611296),(124,70729318477786623937232943),(126,129204562944139),(128,279805884528870633537433624608),(132,1638594),(133,1310879),(138,128656686080047),(144,129205234032779),(145,14094516383),(155,1053936882281431087),(160,15772180526),(163,1302678),(172,105563720712225),(184,1695883),(203,9150449851754554531870),(205,8486430115488344629279),(217,1917111),(225,124808731189362),(228,94018043199622),(232,289712427268365146958739079202),(243,14161436786),(244,36574286084320138245832736),(248,61056435924611024069853206),(263,132502560841774),(271,16174653495),(272,70729835063185730029289519),(293,36574175471421784959868953),(312,1085481322670121095),(330,1761394),(353,614090803521047506708350033967),(366,1945621565987807264),(377,36572404390318332344270870),(528,132505178488977),(538,132506923425986),(548,15772278978),(564,16175161393),(723,3514655),(729,3449113),(734,3383583),(768,9150512907648506642489),(794,3383639),(807,1080944184179867760),(828,222109201236019),(937,299615645461891771489036132384),(956,279794095989347741577211330592),(1056,1080969473349263407),(1074,3449209),(1076,11142342363015744405542),(1078,3383599),(1086,170980568399904),(1097,11806425149669892284448),(1104,11437526296992653131814),(1117,3514721),(1120,3449143),(1121,3579028655864109285398),(1126,3383607),(1140,1117010367546597430),(1150,3579064702805016444960),(1171,132504171815088),(1198,36572404367797585294180384),(1248,132505044328583),(1266,927847086018789423),(1286,19647110851799450076315670),(1321,118208171556999),(1322,10551929453568162258970),(1334,11437373169657520209951),(1356,1116998272919207993),(1367,176478126538784),(1393,544988885588344857),(1396,26296534923593984359268377),(1404,10671562899),(1420,927841589400092719),(1446,113259362123823),(1456,1080977169931173935),(1458,113260301647919),(1459,12617969311018801094687),(1495,1053957775351300234),(1535,7600716163088030679087),(1544,136353804386393),(1564,87421443252359),(1598,9150548930945954291766),(1616,8486430115490425069607),(1629,9150620988537844391975),(1640,113256140496927),(1642,11806425149670160719904),(1643,87421510426759),(1648,2398324453952576544793),(1680,792356585258722879859044245536),(1681,1080977170870698031),(1703,240186664156269352916145717279),(1709,235851754438688),(1712,12886196257),(1767,927847080649941023),(1780,34155991763778151293124625),(1794,8486466127797655748697),(1810,8855473083357954695207),(1814,113262785183791),(1840,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xd2c05a8059026d 0x4c0678ae903e2 0xe6000828700ee 0x1b540d6887d05a5) (w 0x414380130072 0x203c1d1807a8073 0xe436887eb102e 0x304400f821f0006)) (q (w 0x74019807f0052 0x3c01780071532 0x9c11040398036 0x13c0288421028e) (w 0xd2c08580b50302 0x1b0c3c3879515c6 0x3c03b81150072 0xcc0098007005e))) (q (q (w 0x36006801b003a 0x92c3e2400f8892 0x1b1c3be87c10f7a 0x25c01286788037) (w 0x1c6c36a843b085e 0x32ec0d68e0503d2 0xd401182d505ae 0x233431a88650b66)) (q (w 0x181430485bd10da 0x6c032824d1126 0x1c8a011c01f1532 0x13fc383871500c6) (w 0x10bc15981d0804b 0x184121824716ce 0x3384024845d0132 0x207c3a8883b1c4a)))) (q (q (q (w 0x8c38f87910db2 0xa40038a990036 0x30c00e801f0026 0x270402f401b8006) (w 0x4240b880030002 0x30c007801b003e 0x56400e8003001a 0x5c4529805e8003)) (q (w 0x6e001805d00ee 0x7c73080a70f71 0x1df4363800f052a 0x1c3e280030186) (w 0x30446ad82c28047 0x51c06382d50bf2 0x6c00f805d050e 0x1c54c80010026))) (q (q (w 0xc00680c30052 0x9c407c4027801e 0x4c03b8171028e 0xc0068001005f) (w 0x1d4a013c027001e 0x4c3c8801b18fa 0x3c0118a990002 0x9c3ca80290f1a)) (q (w 0xc00680c3000e 0x6c001802e8037 0x360068001001e 0x340a7810b0001) (w 0x3600180208003 0x66c6a740018002 0x6e6918012801f 0x11c126805b001d))))) (q (q (q (q (w 0x8600f801316ca 0x6c01080090e29 0x1c014801d003e 0x2622480131632) (w 0x1c43008469001d 0x7400f80131b9e 0x334401480070012 0x65c012400f8026)) (q (w 0x7400f800f0e16 0x4c58c80070012 0xc0618009086a 0x169c0258a548013) (w 0x4c2f085e51182 0x22007c0db0006 0x1416e40099ac2 0x1ee43e287bd000b))) (q (q (w 0x6e06d80030026 0x1fc43fc80050fd5 0x36c001801300f2 0x3a408f80bc800b) (w 0xac4348a5519aa 0x233400785a70c0a 0xb6417682e90bf2 0x20dc41d8cbb0ef2)) (q (w 0x4c41388310eb2 0x3e02e828701b6 0x17e412688bb01d5 0x3c1788a6d141a) (w 0x17414380db0026 0x864e08108801f 0x17402f8019001e 0x6c00281710006)))) (q (q (q (w 0xa4004801d003e 0x3e0208005800e 0x4c557802d19a9 0x14c04640198166) (w 0x2ac05081d7033a 0x6e00080370026 0x31c01883b10211 0xdc110801b0032)) (q (w 0x4046f483ff0d3e 0x1e1c00080130986 0x23a400f878d0f2a 0xc02e805f052a) (w 0x843c8401982e2 0xa402e805f0032 0x14003877d0012 0x1600781710006))) (q (q (w 0x17e445d801d0075 0xa438d81ad1142 0x1c1c009805d050e 0x1c54391870b0012) (w 0x240d98007000a 0x31c50640059ac2 0x1ac0a3869f015a 0x26126805d050e)) (q (w 0x1dc0b88cd701f1 0x3e00080030026 0x1dc00cc0550001 0x2be45ff401b800a) (w 0x13da010c0130002 0xfa402181c30b1a 0x8e07e812101b2 0x8c01080e7028d)))))) (q (q (q (q (w 0x6c00280010006 0x2572011c4490043 0x3bc00487f91942 0xa541438b4d16c2) (w 0x1400189e500ba 0x8c00d88410052 0x8c0078013000e 0x1f400c4009800a)) (q (w 0x1400080091872 0xb62000c00901c6 0x23a422b88cd1976 0x7c69088fd0c0a) (w 0x1e1c17988168013 0x249c06382410012 0x16405a814d0696 0x1dc0f38baf0246))) (q (q (w 0x279400080050006 0xa400d8007003a 0x8402e82870026 0x400784490003) (w 0x30c00d80e3000a 0x2c000c00d0006 0x161c980008007 0x2003c38f0001)) (q (w 0x5400040098022 0x361c880008017 0x24001800b0391 0x467168000801f) (w 0x230c06d82950f99 0x11e43c0811d0126 0x1f440a0803f0366 0x2c0018001000a)))) (q (q (w 0x1f44202800d0012 0x44387864f0f92 0x2c00180090002 0x26002800d0246) (w 0x1a4716820f002d 0x3c00487c90e1e 0x11e403b80030002 0x1c1fe8005001a)) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h59 h61 h95 h109 h110 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1064,Z2014,Z3602⟩,⟨(R u7 Z359 7),Z1232,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3860⟩,⟨Z560,Z1414,Z2783,Z3961⟩,⟨(R (R Z829 u78 78) u112 112),(R (R Z1656 u95 95) u128 128),(R u63 (R u61 Z3135 61) 63),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4146,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1108 82),Z2080,Z3668⟩,⟨(R u1 Z421 1),Z1282,(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨Z620,Z1442,(R Z2911 u128 128),Z3978⟩,⟨(R u82 Z909 82),Z1746,Z3328,(R Z4056 u112 112)⟩⟩,⟨⟨Z185,Z1182,(R u123 Z2199 123),Z3758⟩,⟨Z471,(R u82 Z1328 82),Z2647,Z3922⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R Z2963 u125 125),Z3996⟩,⟨Z962,Z1798,Z3464,Z4075⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),Z1213,Z2240,Z3794⟩,⟨Z539,(R u123 Z1382 123),(R u61 Z2705 61),(R Z3942 u78 78)⟩,⟨Z788,(R u126 Z1533 126),(R u127 (R u123 Z3061 123) 127),Z4019⟩,⟨(R u82 Z1008 82),(R Z1877 u45 45),Z3539,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1071,Z2021,Z3616⟩,⟨(R Z400 u71 71),Z1236,Z2513,Z3866⟩,⟨Z564,Z1426,Z2859,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R u126 (R u110 Z3220 110) 126),Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u109 Z2103 109),Z3684⟩,⟨Z429,(R u18 Z1290 18),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z656,Z1447,(R u61 Z2919 61),Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),Z1768,Z3339,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1189,(R u123 Z2212 123),Z3763⟩,⟨Z513,(R u82 Z1334 82),Z2670,Z3926⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R Z2990 u62 62),Z4005⟩,⟨Z967,(R u98 Z1826 98),Z3489,Z4080⟩⟩,⟨⟨(R u7 Z309 7),Z1217,Z2259,Z3826⟩,⟨Z544,Z1395,(R u61 Z2718 61),(R Z3946 u78 78)⟩,⟨Z792,(R Z1547 u78 78),Z3071,Z4023⟩,⟨Z1021,(R u109 Z1898 109),Z3553,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,Z2043,Z3620⟩,⟨(R Z404 u71 71),Z1251,Z2539,Z3875⟩,⟨Z612,Z1430,(R (R Z2884 u55 55) u64 64),Z3969⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1692 65) 98),Z3317,Z4046⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4156,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u7 Z1135 7),(R u34 Z2131 34),Z3704⟩,⟨(R u65 Z441 65),(R u18 Z1305 18),Z2624,Z3912⟩,⟨(R u109 Z660 109),(R u61 Z1465 61),(R u61 Z2931 61),Z3987⟩,⟨Z940,Z1779,Z3428,Z4065⟩⟩,⟨⟨(R u65 Z226 65),Z1196,Z2224,Z3771⟩,⟨Z524,Z1355,Z2690,(R Z3931 u112 112)⟩,⟨Z778,Z1503,(R Z3015 u106 106),Z4009⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z3496,(R Z4086 u112 112)⟩⟩,⟨⟨(R u7 Z316 7),Z1224,(R u110 (R u109 Z2307 109) 110),Z3831⟩,⟨Z548,Z1401,(R (R Z2747 u119 119) u125 125),(R Z3950 u78 78)⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4028⟩,⟨Z1037,Z1958,Z3572,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R u18 Z1089 18),(R (R Z2059 u102 102) u112 112),Z3644⟩,⟨(R u1 Z414 1),Z1268,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨Z616,Z1437,(R (R Z2906 u119 119) u128 128),Z3974⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z3323,Z4051⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3721⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R u123 Z2634 123),Z3916⟩,⟨(R Z694 u46 46),Z1478,Z2948,Z3992⟩,⟨Z951,Z1790,Z3452,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1202,Z2230,Z3787⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2696,Z3936⟩,⟨Z783,(R Z1525 u62 62),(R u127 (R u123 Z3051 123) 127),Z4013⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z3517,Z4093⟩⟩,⟨⟨(R u7 Z320 7),Z1228,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3848⟩,⟨Z555,Z1407,(R (R Z2752 u119 119) u125 125),(R Z3956 u78 78)⟩,⟨Z820,Z1646,(R u123 Z3106 123),Z4032⟩,⟨Z1053,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3578,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,Z2015,Z3613⟩,⟨(R u7 Z363 7),Z1233,(R (R Z2460 u47 47) u64 64),Z3861⟩,⟨Z561,Z1421,(R u126 Z2788 126),Z3962⟩,⟨Z830,(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3137 61) 63),Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4147,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1109 82),(R Z2085 u45 45),Z3670⟩,⟨(R u1 Z423 1),Z1285,Z2594,Z3903⟩,⟨Z621,Z1443,Z2912,Z3979⟩,⟨(R u82 Z910 82),Z1763,Z3333,Z4057⟩⟩,⟨⟨Z186,Z1184,(R u123 Z2204 123),Z3760⟩,⟨(R (R (R Z507 u66 66) u78 78) u106 106),(R u82 Z1329 82),Z2652,Z3923⟩,⟨Z751,(R (R Z1496 u95 95) u125 125),Z2965,(R Z3999 u112 112)⟩,⟨Z964,Z1799,Z3465,Z4076⟩⟩,⟨⟨(R u7 Z302 7),Z1214,Z2242,Z3813⟩,⟨Z541,(R u123 Z1383 123),(R u61 Z2708 61),(R Z3943 u78 78)⟩,⟨Z789,(R u126 Z1535 126),(R u127 (R u123 Z3062 123) 127),Z4020⟩,⟨(R u82 Z1009 82),(R u109 Z1892 109),Z3540,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4133 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1072,Z2025,Z3617⟩,⟨(R Z401 u71 71),Z1239,Z2525,Z3868⟩,⟨Z565,Z1427,(R (R Z2880 u55 55) u64 64),Z3966⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R u126 (R u110 Z3222 110) 126),Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u109 Z2109 109),Z3686⟩,⟨(R u65 Z434 65),(R u18 Z1293 18),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R u109 Z657 109),(R u61 Z1454 61),Z2922,Z3984⟩,⟨Z917,Z1769,Z3352,Z4061⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1190,(R u123 Z2216 123),Z3764⟩,⟨Z518,Z1337,Z2679,Z3927⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1500,(R u126 Z2992 126),Z4006⟩,⟨Z969,(R u98 Z1827 98),Z3491,Z4081⟩⟩,⟨⟨(R u7 Z310 7),Z1218,Z2269,Z3828⟩,⟨Z545,Z1398,Z2733,(R Z3947 u78 78)⟩,⟨Z793,Z1606,Z3086,(R Z4025 u112 112)⟩,⟨Z1023,(R Z1901 u102 102),Z3559,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4137 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z2044,Z3632⟩,⟨Z405,Z1260,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z613,Z1432,Z2898,Z3970⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1694 65) 98),Z3318,Z4047⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3706⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R u123 Z2628 123),Z3913⟩,⟨(R u109 Z663 109),(R u61 Z1466 61),(R Z2936 u59 59),Z3988⟩,⟨Z948,Z1781,Z3434,Z4066⟩⟩,⟨⟨(R u65 Z227 65),Z1197,Z2226,Z3773⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2691,Z3933⟩,⟨Z779,Z1508,(R u127 (R u123 Z3045 123) 127),Z4010⟩,⟨(R u18 Z982 18),(R u98 Z1837 98),Z3498,Z4090⟩⟩,⟨⟨(R u7 Z317 7),Z1225,(R u110 (R u109 Z2309 109) 110),Z3832⟩,⟨Z550,Z1403,(R (R Z2748 u119 119) u125 125),(R (R Z3952 u78 78) u112 112)⟩,⟨Z808,(R (R Z1630 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z4029⟩,⟨Z1039,(R (R Z1979 u47 47) u55 55),Z3574,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4143,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1094 18),(R (R Z2063 u102 102) u112 112),Z3649⟩,⟨(R u1 Z415 1),Z1273,(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨Z617,Z1438,(R (R Z2907 u119 119) u128 128),Z3975⟩,⟨(R u82 Z903 82),(R u98 Z1730 98),Z3324,Z4052⟩⟩,⟨⟨⟨Z175,Z4163,Z175,Z175⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3722⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R u123 Z2635 123),(R Z3918 u78 78)⟩,⟨(R Z695 u46 46),Z1479,(R u123 Z2953 123),Z3993⟩,⟨Z953,Z1791,Z3458,Z4072⟩⟩,⟨⟨(R Z244 u71 71),Z1210,Z2231,Z3789⟩,⟨Z531,Z1369,Z2697,Z3937⟩,⟨Z784,Z1527,(R u127 (R u123 Z3055 123) 127),Z4014⟩,⟨(R u82 Z999 82),Z1850,Z3524,Z4094⟩⟩,⟨⟨Z353,Z1229,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3849⟩,⟨Z556,Z1411,Z2753,(R Z3957 u78 78)⟩,⟨(R (R Z825 u78 78) u112 112),Z1649,(R u123 Z3107 123),Z4034⟩,⟨Z1057,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3579,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2019,Z3614⟩,⟨Z396,Z1234,(R (R Z2461 u46 46) u64 64),Z3863⟩,⟨Z562,Z1423,(R u126 Z2794 126),Z3963⟩,⟨(R u18 (R u1 Z833 1) 18),Z1659,(R u63 (R u61 Z3139 61) 63),Z4039⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R Z2089 u45 45),Z3680⟩,⟨(R u1 Z424 1),Z1287,Z2604,Z3904⟩,⟨Z630,Z1444,(R u61 Z2917 61),Z3981⟩,⟨(R u82 Z912 82),Z1764,Z3335,Z4058⟩⟩,⟨⟨Z187,Z1186,(R u123 Z2206 123),Z3761⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R u82 Z1331 82),Z2653,Z3924⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z1497 u95 95) u125 125),Z2968,(R Z4000 u112 112)⟩,⟨Z965,(R u34 Z1802 34),Z3467,Z4077⟩⟩,⟨⟨(R u7 Z303 7),Z1215,Z2257,Z3817⟩,⟨Z542,(R Z1388 u95 95),(R u61 Z2709 61),(R Z3944 u78 78)⟩,⟨Z790,(R u126 Z1539 126),(R u127 (R u123 Z3063 123) 127),Z4021⟩,⟨(R u82 Z1011 82),(R u109 Z1893 109),Z3542,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,Z2028,Z3618⟩,⟨(R Z402 u71 71),Z1247,Z2537,Z3869⟩,⟨Z588,Z1428,(R (R Z2881 u55 55) u64 64),Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R u126 (R u110 Z3223 110) 126),Z4044⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R Z2114 u106 106),Z3688⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z658,(R u61 Z1456 61),(R u61 Z2929 61),Z3985⟩,⟨Z935,Z1777,Z3403,Z4062⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1191,(R Z2218 u111 111),Z3765⟩,⟨Z519,Z1341,Z2680,Z3928⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1501,(R u126 Z2998 126),Z4007⟩,⟨Z970,(R u98 Z1828 98),Z3493,Z4082⟩⟩,⟨⟨(R u7 Z314 7),Z1222,(R (R Z2270 u106 106) u112 112),Z3829⟩,⟨Z546,Z1399,Z2736,(R Z3948 u78 78)⟩,⟨Z795,Z1617,(R (R Z3092 u59 59) u64 64),Z4026⟩,⟨Z1025,(R u34 Z1911 34),Z3560,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),Z2047,Z3639⟩,⟨Z406,Z1262,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z614,Z1433,Z2901,(R Z3972 u112 112)⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1695 65) 98),Z3319,Z4048⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4159,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1156,(R u34 Z2137 34),Z3716⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),(R u123 Z2629 123),Z3914⟩,⟨(R u109 Z664 109),(R u61 Z1467 61),(R u123 Z2940 123),Z3990⟩,⟨Z949,Z1782,Z3437,Z4067⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2228,Z3774⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2692,Z3934⟩,⟨Z780,Z1512,(R u127 (R u123 Z3049 123) 127),Z4011⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),Z3500,Z4091⟩⟩,⟨⟨(R u7 Z318 7),Z1226,(R u110 (R u109 Z2311 109) 110),Z3833⟩,⟨Z551,Z1404,(R (R Z2750 u119 119) u125 125),(R Z3954 u78 78)⟩,⟨Z809,(R (R Z1631 u31 31) u64 64),(R u123 Z3099 123),Z4030⟩,⟨Z1048,(R (R Z2005 u111 111) u119 119),Z3575,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1103 82),Z2064,Z3651⟩,⟨(R u1 Z417 1),Z1274,(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨Z618,Z1439,(R (R Z2909 u119 119) u128 128),Z3976⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z3325,Z4053⟩⟩,⟨⟨⟨Z176,Z4165,Z176,Z176⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3724⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u123 Z2640 123),Z3919⟩,⟨Z724,Z1481,(R u123 Z2954 123),Z3994⟩,⟨Z960,Z1794,Z3460,Z4073⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1211,Z2233,Z3791⟩,⟨Z532,(R u123 Z1371 123),Z2699,Z3938⟩,⟨Z786,Z1528,(R u127 (R u123 Z3056 123) 127),Z4017⟩,⟨(R u82 Z1000 82),Z1852,Z3536,Z4095⟩⟩,⟨⟨(R u7 Z356 7),Z1230,(R (R Z2457 u46 46) u47 47),Z3854⟩,⟨Z557,Z1412,(R Z2778 u62 62),(R Z3958 u78 78)⟩,⟨(R (R Z826 u78 78) u112 112),(R (R Z1654 u95 95) u128 128),Z3112,Z4035⟩,⟨Z1058,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3591,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z2020,Z3615⟩,⟨Z399,Z1235,Z2488,Z3864⟩,⟨Z563,Z1425,(R Z2802 u102 102),Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R u109 Z2102 109),Z3683⟩,⟨(R u1 Z426 1),Z1288,(R (R Z2615 u55 55) u59 59),Z3905⟩,⟨Z632,Z1445,(R u61 Z2918 61),Z3982⟩,⟨(R u82 Z914 82),Z1765,Z3337,Z4059⟩⟩,⟨⟨Z194,Z1187,Z2211,Z3762⟩,⟨Z512,(R u82 Z1332 82),Z2665,Z3925⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1498 u125 125),Z2969,Z4004⟩,⟨Z966,(R u34 Z1803 34),Z3488,Z4079⟩⟩,⟨⟨(R u7 Z308 7),Z1216,Z2258,Z3823⟩,⟨Z543,Z1394,(R u61 Z2717 61),(R Z3945 u78 78)⟩,⟨Z791,(R u126 Z1541 126),(R u123 Z3068 123),Z4022⟩,⟨(R u82 Z1012 82),Z1894,Z3543,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1075,Z2031,Z3619⟩,⟨(R Z403 u71 71),Z1248,Z2538,Z3872⟩,⟨Z590,Z1429,(R (R Z2883 u55 55) u64 64),Z3968⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1689 65) 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u34 Z2125 34),Z3703⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u123 Z2622 123),Z3911⟩,⟨(R u109 Z659 109),(R u61 Z1457 61),(R u61 Z2930 61),Z3986⟩,⟨Z938,Z1778,Z3422,Z4063⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1192,Z2223,Z3769⟩,⟨Z522,Z1349,Z2681,Z3929⟩,⟨Z777,Z1502,(R u126 Z3004 126),Z4008⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),Z3495,(R Z4085 u112 112)⟩⟩,⟨⟨(R u7 Z315 7),Z1223,(R (R Z2271 u106 106) u112 112),Z3830⟩,⟨Z547,Z1400,Z2745,(R Z3949 u78 78)⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4027⟩,⟨Z1027,(R u34 Z1917 34),Z3561,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4139 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),Z2056,Z3641⟩,⟨(R u1 Z411 1),Z1267,(R u34 (R u18 Z2560 18) 34),(R Z3896 u78 78)⟩,⟨Z615,Z1436,Z2904,Z3973⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1723 34),Z3321,Z4050⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,(R (R Z1176 u71 71) u95 95),Z2170,Z3719⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2630,Z3915⟩,⟨(R Z665 u78 78),(R Z1468 u31 31),(R u123 Z2942 123),Z3991⟩,⟨Z950,Z1789,Z3439,Z4068⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2229,Z3784⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2693,Z3935⟩,⟨Z781,Z1514,(R u127 (R u123 Z3050 123) 127),Z4012⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),Z3505,Z4092⟩⟩,⟨⟨(R u7 Z319 7),Z1227,(R u109 Z2320 109),Z3847⟩,⟨Z554,Z1406,(R Z2751 u125 125),(R Z3955 u78 78)⟩,⟨Z811,Z1643,(R u123 Z3101 123),Z4031⟩,⟨Z1051,(R (R Z2006 u71 71) u111 111),Z3577,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1107 82),Z2068,Z3665⟩,⟨(R u1 Z420 1),Z1280,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨Z619,Z1440,(R (R Z2910 u119 119) u128 128),Z3977⟩,⟨(R u82 Z907 82),(R (R (R u98 (R Z1745 u66 66) 98) u102 102) u106 106),Z3327,Z4054⟩⟩,⟨⟨Z184,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨Z455,(R u82 Z1325 82),(R Z2643 u119 119),Z3921⟩,⟨(R u7 Z735 7),Z1490,Z2958,Z3995⟩,⟨Z961,Z1796,Z3463,Z4074⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1212,Z2235,Z3792⟩,⟨Z534,Z1381,Z2700,(R Z3940 u78 78)⟩,⟨Z787,(R u126 Z1530 126),(R u127 (R u123 Z3057 123) 127),Z4018⟩,⟨(R u82 Z1007 82),Z1855,Z3538,Z4096⟩⟩,⟨⟨(R u7 Z357 7),Z1231,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3858⟩,⟨Z558,Z1413,(R u126 Z2781 126),(R Z3959 u78 78)⟩,⟨(R (R Z827 u78 78) u112 112),(R (R Z1655 u95 95) u128 128),(R Z3123 u128 128),Z4036⟩,⟨Z1063,Z2011,Z3596,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
