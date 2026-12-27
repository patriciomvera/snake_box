import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2536742 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133050571571216) (lf 141838208024582) (lf 141838208024582)) (lf 7181131819) (lf 53331750363153) (lf 16175136944)) (node (node (lf 5301854223) (lf 128656685744206) (lf 5301854223) (lf 5301854223)) (lf 133603213615283) (lf 1777753) (lf 139104664527037)) (node (lf 17044376608787) (lf 12550758555) (lf 9298167940976811344076) (lf 3359031)) (node (lf 10671546511) (lf 15638012041) (lf 132506789404873) (lf 3539297))) (node (node (node (lf 10134610055) (lf 2064508) (lf 10134610055) (lf 10134610055)) (lf 11068532859376786292748) (lf 118211795902611) (lf 133605831098546)) (node (node (lf 82209907429036952849072136) (lf 136354475212896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443154611) (lf 1008925627905638600) (lf 3350935)) (node (lf 102815008792731) (lf 21475295280) (lf 1843297) (lf 3506497)) (node (lf 123705863954577) (lf 129206375243915) (lf 1630362445917470762) (lf 3178861))) (node (node (node (lf 5033287691) (lf 119857371365406) (lf 5033287691) (lf 5033287691)) (lf 166029074677774) (lf 6241853525) (lf 139104664576213)) (node (lf 5570453523) (lf 12416639155) (lf 120960977617050) (lf 3391773)) (node (lf 1286173) (lf 56630687948871) (lf 194620672491619) (lf 3457359)) (node (lf 6912532487) (lf 7315628109) (lf 62129722712109) (lf 3309941))) (node (node (node (lf 9887797121271134789642) (lf 136351656640566) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 131953275011240) (lf 48934106587159) (lf 1693419988130136120)) (node (lf 30238650327047) (lf 11511308765289750364200) (lf 123709890978005) (lf 3211559)) (node (lf 18144022454295) (lf 963883583378350214) (lf 127008828350631) (lf 3359067)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 132507057627309) (lf 3408255)))) (node (node (node (node (lf 9799024774) (lf 1294366) (lf 9799024774) (lf 9799024774)) (lf 102815948431499) (lf 50033618231379) (lf 63228563054643)) (node (node (lf 87420906365063) (lf 138552290541646) (lf 87420906365063) (lf 87420906365063)) (lf 133603213598867) (lf 66526963769431) (lf 139104597409980)) (node (lf 50031738724379) (lf 103916399599773) (lf 9298154428528259072156) (lf 3522871)) (node (lf 2214846493) (lf 58829979623499) (lf 136905372803273) (lf 3342691))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 6493974569610265067656) (lf 133056342933606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058197) (lf 51133398278219) (lf 3547567)) (node (lf 102814874558603) (lf 175925618933792) (lf 53332287299617) (lf 3195205)) (node (lf 123156108132496) (lf 129207314768011) (lf 130307900334251) (lf 3285391))) (node (node (node (lf 9597722763) (lf 131951999451166) (lf 9597722763) (lf 9597722763)) (lf 401449) (lf 7852433429) (lf 139104933028021)) (node (lf 14161207443) (lf 12416639127) (lf 53332555817045) (lf 3440927)) (node (lf 121506840682651) (lf 12027664488512367419398) (lf 15705358563) (lf 3211601)) (node (lf 127004935774343) (lf 13758980237) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 12617996333166656897046) (lf 136904835801273)) (node (lf 10256777044238822162438) (lf 1531963) (lf 139103053766869) (lf 3326251)) (node (lf 86441664234464075638292494) (lf 5436416071) (lf 127008761233574) (lf 3490139)) (node (lf 15637749927) (lf 113813011087502) (lf 1974385) (lf 3539327)))) (node (node (node (node (lf 2617368583) (lf 1753174) (lf 2617368583) (lf 2617368583)) (lf 102266125508746) (lf 63228026216531) (lf 1666395090623021106)) (node (node (lf 113810124955783) (lf 128657491050586) (lf 113810124955783) (lf 113810124955783)) (lf 1089973376486105234) (lf 12691900403601495457864) (lf 3162371)) (node (lf 50029859659787) (lf 139100905906333) (lf 6510338127) (lf 3473723)) (node (lf 6509830175) (lf 12175256455500821782538) (lf 1080992019110232232) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 128653330300956) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 1089990970954121427) (lf 68727597867061)) (node (node (lf 792721505079378056) (lf 133056611369066) (lf 792721505079378056) (lf 792721505079378056)) (lf 31339772796967) (lf 12765570287955625000986) (lf 3244303)) (node (lf 120407194820747) (lf 1679561) (lf 12986944728738332016672) (lf 3162439)) (node (lf 1482925) (lf 1053962173263995018) (lf 129758144512170) (lf 3482023))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 3288702993) (lf 14295916693) (lf 1135041812513849524)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 68725718605909) (lf 3293473)) (node (lf 121508719763613) (lf 127007486189767) (lf 57731273482279) (lf 3293523)) (node (lf 126455112851590) (lf 1062970472097464460) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 131953878499386) (lf 43432789811215) (lf 43432789811215)) (lf 32439284424723) (lf 119311441748119) (lf 1121530463204868280)) (node (lf 118209782210711) (lf 172627285327898) (lf 139103053766813) (lf 3440943)) (node (lf 10551960965571011592206) (lf 7047094345) (lf 66527500755017) (lf 3244381)) (node (lf 12416524425) (lf 53331750412365) (lf 1657386792527921232) (lf 100065222246416)))) (node (node (node (node (lf 9597689991) (lf 1917034) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 12470512451469814947858) (lf 133605898215603)) (node (node (lf 927828394254614662) (lf 138553095848026) (lf 927828394254614662) (lf 927828394254614662)) (lf 3825639445) (lf 136904298930391) (lf 3260675)) (node (lf 85231410240267290920763402) (lf 1532063) (lf 6376087583) (lf 3375425)) (node (lf 6509830161) (lf 129206509478091) (lf 59930565173323) (lf 3359083))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 2886000655) (lf 1744981) (lf 13724936103172250435636)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828646) (lf 121510733439131) (lf 3162395)) (node (lf 8043492070650799079562) (lf 1630279) (lf 15101296800) (lf 3244363)) (node (lf 6912548903) (lf 7315497035) (lf 129207784521898) (lf 3424627))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 7583703057) (lf 14832803989) (lf 66528305946681)) (node (lf 1237015) (lf 3825655849) (lf 68725987057693) (lf 3260709)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 1612345848116297766) (lf 3424599)) (node (lf 2751782921) (lf 44535523106831) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 5301723147) (lf 117661569302606) (lf 5301723147) (lf 5301723147)) (lf 11289668611578937106450) (lf 118761685926038) (lf 208915598835820)) (node (lf 963870386419851410) (lf 103916399648939) (lf 123709890863261) (lf 3162419)) (node (lf 88521357582479) (lf 15638012103) (lf 13282160193960348811304) (lf 3408225)) (node (lf 3959791659) (lf 53331750412305) (lf 132507057856689) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 7181000715) (lf 62128917192721) (lf 132506990739632)) (node (node (lf 81605370651179753903570950) (lf 131955220676686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133602810945683) (lf 53332287348821) (lf 139104664395965)) (node (lf 17044376608779) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3408183)) (node (lf 720663361889681550) (lf 1044953874296258696) (lf 132506789404841) (lf 3162467))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 133605361361107) (lf 2007157)) (node (node (lf 97316511015053) (lf 138553498501216) (lf 97316511015053) (lf 97316511015053)) (lf 12685090997) (lf 1117012018962530504) (lf 3449251)) (node (lf 120407194837147) (lf 21475295264) (lf 53332555800657) (lf 3522881)) (node (lf 123705863938193) (lf 129207314800843) (lf 1630362445917274154) (lf 3244397))) (node (node (node (lf 2885902347) (lf 123155906297886) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 7852466261) (lf 139104664576181)) (node (lf 14161191059) (lf 101717107957927) (lf 120960977551514) (lf 3490077)) (node (lf 51129237069837) (lf 47834057990151) (lf 194621209362531) (lf 3490127)) (node (lf 56628540137479) (lf 7315496973) (lf 68726792478797) (lf 3342709))) (node (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (lf 131953275011216) (lf 48934106488855) (lf 1693419987324829752)) (node (lf 47830836371463) (lf 136901614297269) (lf 123709890977997) (lf 3162411)) (node (lf 18144022454287) (lf 1035941177416278150) (lf 127558852821190) (lf 3391835)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 1080994218401956012) (lf 3441023)))) (node (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 63227757764691) (lf 1666395641519816786)) (node (node (lf 113809185431687) (lf 119861129461846) (lf 113809185431687) (lf 113809185431687)) (lf 837769598330101906) (lf 66526426882121) (lf 139104597278908)) (node (lf 32437673615379) (lf 139100906021037) (lf 9298167940976408625308) (lf 3211577)) (node (lf 53328528793629) (lf 58829979639883) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 120410953375891) (lf 68727329415253)) (node (node (lf 720655664502898824) (lf 136354877866086) (lf 720655664502898824) (lf 720655664502898824)) (lf 16443220149) (lf 51133398212635) (lf 3383707)) (node (lf 120407060603019) (lf 630857) (lf 12986944728738600517712) (lf 3227973)) (node (lf 160532187676712) (lf 1053962173398221003) (lf 130307900137643) (lf 3375473))) (node (node (node (lf 10403029131) (lf 133051511095326) (lf 10403029131) (lf 10403029131)) (lf 401425) (lf 14564368595) (lf 139104664330421)) (node (lf 12013756563) (lf 12282388647) (lf 53332555817037) (lf 3473695)) (node (lf 103914386186389) (lf 12027736546106405347334) (lf 16242229475) (lf 3244369)) (node (lf 127005875298439) (lf 15906611405) (lf 13429734148749316948012) (lf 3449251))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 12617996333166656798742) (lf 136905574121688)) (node (lf 118208171532435) (lf 32439015923739) (lf 121510733455517) (lf 3391789)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 1908841) (lf 3539291)) (node (lf 12416589993) (lf 13893189774) (lf 62129722695729) (lf 1179664)))) (node (node (node (node (lf 4764852231) (lf 1785946) (lf 4764852231) (lf 4764852231)) (lf 128655344107691) (lf 50033618214931) (lf 134706483716307)) (node (node (lf 711647915559436422) (lf 131956025983066) (lf 711647915559436422) (lf 711647915559436422)) (lf 1482805) (lf 123709622509781) (lf 3187075)) (node (lf 50031738740763) (lf 851282596235411612) (lf 6510338079) (lf 3506491)) (node (lf 2214830097) (lf 12175328513094859710474) (lf 1117020816129196200) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 131951865233436) (lf 110512261177481) (lf 110512261177481)) (lf 3288686631) (lf 981902380739747986) (lf 66528305913909)) (node (node (lf 792721505079361672) (lf 136355146301546) (lf 792721505079361672) (lf 792721505079361672)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3490065)) (node (lf 120409073868947) (lf 1745097) (lf 15101296856) (lf 3211591)) (node (lf 12081004712) (lf 1679437) (lf 1062978719843958954) (lf 3506545))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 7583703085) (lf 14832836821) (lf 1135043461982617780)) (node (lf 99516339626131) (lf 828762948696850582) (lf 68725718605853) (lf 3178789)) (node (lf 121508719730829) (lf 113812943986823) (lf 57731273252903) (lf 3342675)) (node (lf 1384489) (lf 1695823) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 5301739535) (lf 133053390143546) (lf 5301739535) (lf 5301739535)) (lf 63225878470707) (lf 119311441649815) (lf 136904768684216)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 139103322218709) (lf 3457327)) (node (lf 88521357615255) (lf 7047159881) (lf 66527500754985) (lf 3293533)) (node (lf 15637881001) (lf 53331750412361) (lf 1657386792527921200) (lf 102264245534736)))) (node (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (lf 3288702989) (lf 12470512453668838203410) (lf 134156727894226)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 136903762043081) (lf 3285391)) (node (lf 85232590831888008332066826) (lf 1499295) (lf 6376054863) (lf 3408193)) (node (lf 10625756950164884652048) (lf 113813212455051) (lf 59930564976683) (lf 3391851))) (node (node (node (lf 1812045835) (lf 100066161770526) (lf 1812045835) (lf 1812045835)) (lf 166029477363750) (lf 5973385299) (lf 139104933028083)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 120410684874907) (lf 3244315)) (node (lf 8043618172539944263826) (lf 47834058006599) (lf 15101264032) (lf 3293515)) (node (lf 56628540153895) (lf 6241787981) (lf 1941613) (lf 3506547))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 9003002018649834406036) (lf 66527500640313)) (node (lf 30238650327059) (lf 8120639543) (lf 105180088500219139439820828) (lf 3309861)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 1612345848116068390) (lf 3490135)) (node (lf 7046766631) (lf 43435743043599) (lf 130307900154029) (lf 3539325))) (node (node (node (lf 2080497671) (lf 119860592590926) (lf 2080497671) (lf 2080497671)) (lf 11289920813158069854226) (lf 972895731106496662) (lf 208915598835804)) (node (lf 963870385950048390) (lf 103916399648923) (lf 139103322218653) (lf 3277107)) (node (lf 10805829783) (lf 13490512009) (lf 13282196222757367775272) (lf 3440993)) (node (lf 7181017131) (lf 62127843434513) (lf 16175169768) (lf 126453501706256))))) (node (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 101553901283135817486237712) (lf 1990771)) (node (node (lf 87420906365067) (lf 133054732320846) (lf 87420906365067) (lf 87420906365067)) (lf 133603213631667) (lf 66526426882133) (lf 139104127525053)) (node (lf 32437673631771) (lf 103916399665309) (lf 9298167940976811344028) (lf 3424567)) (node (lf 1318945) (lf 1663051) (lf 136904835915977) (lf 3260771))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 120410819158163) (lf 68727597867123)) (node (node (lf 88520417992841) (lf 128658296356966) (lf 88520417992841) (lf 88520417992841)) (lf 12416622741) (lf 1117015867454554312) (lf 3482023)) (node (lf 102814874558611) (lf 21475229728) (lf 53332555800609) (lf 3547567)) (node (lf 88521290514576) (lf 120410416439435) (lf 1630361895557480490) (lf 3309933))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 401453) (lf 5973385237) (lf 134706483601589)) (node (lf 10403111059) (lf 101717107957911) (lf 120410617757850) (lf 3359007)) (node (lf 10478164982626875818004) (lf 56630151012359) (lf 194621209395299) (lf 3539279)) (node (lf 10847144912192706764806) (lf 14832738507) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 113262180548666) (lf 95118293082253) (lf 95118293082253)) (lf 131953274978448) (lf 47834326425623) (lf 136905641238745)) (node (lf 47832447049751) (lf 136901614297257) (lf 139103322218715) (lf 3195179)) (node (lf 18144022421519) (lf 1035945575462789254) (lf 127558852821158) (lf 3440987)) (node (lf 12416524455) (lf 113813078204559) (lf 1135037413930401964) (lf 3473791)))) (node (node (node (node (lf 2617319431) (lf 1523770) (lf 2617319431) (lf 2617319431)) (lf 129204227498123) (lf 63228026200147) (lf 1666395641519816754)) (node (node (lf 113810124972175) (lf 123159932829786) (lf 113810124972175) (lf 113810124972175)) (lf 1089973376620331187) (lf 66526963769429) (lf 139104060407996)) (node (lf 50029859659795) (lf 139100906021021) (lf 6510338139) (lf 3359035)) (node (lf 2214846481) (lf 50033081278475) (lf 132506789159081) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 133605092909203) (lf 68727329415221)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154581) (lf 50033349713947) (lf 3211529)) (node (lf 120409073885339) (lf 696393) (lf 12986944728738600517664) (lf 3293509)) (node (lf 1417385) (lf 981897982156300426) (lf 129207851638955) (lf 3408241))) (node (node (node (lf 11476770955) (lf 136350046027806) (lf 11476770955) (lf 11476770955)) (lf 925745) (lf 14832804051) (lf 1135043461982863540)) (node (lf 14161240211) (lf 12282388631) (lf 68725987057755) (lf 3490079)) (node (lf 121506572230797) (lf 12027736550504451858438) (lf 16242262243) (lf 3260753)) (node (lf 100066833784966) (lf 14832738445) (lf 13429788191944845393964) (lf 3187075))) (node (node (node (lf 43431850270727) (lf 126456320278586) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 12617996332616565440534) (lf 136905574121656)) (node (lf 118209782145171) (lf 172627285393450) (lf 139103053766861) (lf 3359023)) (node (lf 10551960966121102983182) (lf 7047028807) (lf 66528037642343) (lf 3178845)) (node (lf 11879653513) (lf 13893157006) (lf 62129722499121) (lf 85771570872336)))) (node (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 128654404575370) (lf 63227757748243) (lf 134706483716275)) (node (node (lf 927828394321764490) (lf 133055537627226) (lf 927828394321764490) (lf 927828394321764490)) (lf 3825639475) (lf 136903762043093) (lf 3195139)) (node (lf 50031738707987) (lf 1135011022429913260) (lf 6376087639) (lf 3522875)) (node (lf 53328528777233) (lf 12175328519691929477130) (lf 1117024664621220008) (lf 3309929))) (node (node (node (lf 92368641532038) (lf 133051376877596) (lf 92368641532038) (lf 92368641532038)) (lf 3288686607) (lf 1089988771796639890) (lf 13724918087124272185396)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3522833)) (node (lf 120409073868939) (lf 1745101) (lf 123709823844512) (lf 3342663)) (node (lf 1368103) (lf 5436448843) (lf 129758144315562) (lf 3539313))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 3288670225) (lf 16443449557) (lf 2039929)) (node (lf 117108525670547) (lf 1515577) (lf 68725987057749) (lf 3195173)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 56631493189671) (lf 3359063)) (node (lf 3288670247) (lf 44535523139655) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 2080497675) (lf 136351925076026) (lf 2080497675) (lf 2080497675)) (lf 63225610002451) (lf 118211661586583) (lf 2072701)) (node (lf 819742003734659206) (lf 12685107379) (lf 123709890928797) (lf 3506479)) (node (lf 88521357615247) (lf 5973286921) (lf 66528037642313) (lf 3318163)) (node (lf 15637749897) (lf 62127843434569) (lf 1657386792527724592) (lf 113259361976336)))) (node (node (node (node (lf 11208302727) (lf 1982578) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 120410953392339) (lf 134156727894194)) (node (node (lf 44533509398543) (lf 128657893703776) (lf 44533509398543) (lf 44533509398543)) (lf 12416622771) (lf 136904298930389) (lf 3293443)) (node (lf 87421711769747) (lf 12483739806) (lf 6376054815) (lf 3440961)) (node (lf 88521357631633) (lf 129207314784459) (lf 58830516477995) (lf 3457387))) (node (node (node (lf 1812062219) (lf 102265185058846) (lf 1812062219) (lf 1812062219)) (lf 166029477363726) (lf 6241820755) (lf 136905641320661)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 120960977617098) (lf 3293467)) (node (lf 8043618172539944263818) (lf 56630151028807) (lf 1859683) (lf 3342667)) (node (lf 3691307015) (lf 7315529805) (lf 68727060930667) (lf 3178869))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 1761367) (lf 1693419988130267224)) (node (lf 47830836371475) (lf 8120639541) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 1612345298024710182) (lf 3539287)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 139104396091597) (lf 3359103))) (node (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 11289920815357093109778) (lf 118761685827734) (lf 208915598770268)) (node (lf 963870386419851398) (lf 12550824107) (lf 139103053717661) (lf 3309875)) (node (lf 10805829775) (lf 15638143177) (lf 13282196226605859799080) (lf 3490145)) (node (lf 58827831877675) (lf 53331750395921) (lf 132506990739632) (lf 128652524994576))))) (node (node (node (node (node (lf 1204363) (lf 1277980) (lf 1204363) (lf 1204363)) (lf 10994736881380184383498) (lf 1728595) (lf 64329148424243)) (node (node (lf 113809185431691) (lf 136353267253326) (lf 113809185431691) (lf 113809185431691)) (lf 133602945163411) (lf 53332287348809) (lf 139104597410012)) (node (lf 50029859676187) (lf 139100906021045) (lf 9298167940976811278492) (lf 3506487)) (node (lf 18144022470673) (lf 50033081294923) (lf 136904835915945) (lf 3309923))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 133604958691475) (lf 66528306159701)) (node (node (lf 97317584773263) (lf 131956831289446) (lf 97317584773263) (lf 97317584773263)) (lf 16443187381) (lf 1794139) (lf 3514795)) (node (lf 120407060603027) (lf 175925618933792) (lf 53332555735073) (lf 3178821)) (node (lf 123156108132508) (lf 129206509461643) (lf 130307900334283) (lf 3342701))) (node (node (node (lf 5033517067) (lf 128653464518686) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 7852499029) (lf 139104933028053)) (node (lf 12013723795) (lf 12416639143) (lf 1810525) (lf 3408159)) (node (lf 10478164982626875817996) (lf 56630687883271) (lf 133606435250403) (lf 3178833)) (node (lf 127005875314855) (lf 15906480331) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 12617996333166656897094) (lf 136905641238713)) (node (lf 47832446984199) (lf 101717040857256) (lf 123709890977949) (lf 3309867)) (node (lf 17044242358287) (lf 1646665) (lf 127558852591782) (lf 3473755)) (node (lf 11342766217) (lf 13893189830) (lf 1135039063399170220) (lf 3506559)))) (node (node (node (node (lf 1543626759) (lf 1687630) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 63227623530515) (lf 1666395641519685682)) (node (node (lf 113810124955787) (lf 126458467762266) (lf 113810124955787) (lf 113810124955787)) (lf 1089971177462849682) (lf 66526963769417) (lf 3129438)) (node (lf 32437673615371) (lf 139100905971869) (lf 6510338135) (lf 3391803)) (node (lf 53328528793617) (lf 58829979607051) (lf 136904835670185) (lf 3457383))) (node (node (node (lf 1188989886728839174) (lf 126454307012636) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15906349229) (lf 133605361344659) (lf 68727597867093)) (node (node (lf 792721505079378060) (lf 131957099724906) (lf 792721505079378060) (lf 792721505079378060)) (lf 1499191) (lf 12765570287955625001034) (lf 3326221)) (node (lf 120407194820755) (lf 178126521466952) (lf 12986944728738600452128) (lf 3342661)) (node (lf 1482921) (lf 1053955576194228362) (lf 129758144512202) (lf 3457393))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (lf 7583703057) (lf 16443416787) (lf 1117027414004367540)) (node (lf 14161436819) (lf 100617327796375) (lf 53332555816989) (lf 3522847)) (node (lf 121506840682637) (lf 118211393167559) (lf 1892455) (lf 3162451)) (node (lf 126456052383911) (lf 15906480269) (lf 13429788193594314162220) (lf 3219847))) (node (node (node (lf 2080514063) (lf 128655343566906) (lf 2080514063) (lf 2080514063)) (lf 63225475784723) (lf 119311441748167) (lf 136905573990584)) (node (lf 118208171532423) (lf 172627285393434) (lf 121510733389981) (lf 3408175)) (node (lf 10551960966121102950414) (lf 5973352521) (lf 62129454243913) (lf 3195229)) (node (lf 15637815465) (lf 113813011087502) (lf 62129454063665) (lf 86871082516496)))) (node (node (node (node (lf 4764917767) (lf 1884262) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 63228026183699) (lf 134706483585203)) (node (node (lf 927828394321764486) (lf 136354072559706) (lf 927828394321764486) (lf 927828394321764486)) (lf 7852171315) (lf 123709622509769) (lf 3227907)) (node (lf 50031738707979) (lf 1532087) (lf 6376087631) (lf 3350935)) (node (lf 6509830173) (lf 120410416455883) (lf 1925227) (lf 3342697))) (node (node (node (lf 109962438189190) (lf 136349911810076) (lf 109962438189190) (lf 109962438189190)) (lf 3288653839) (lf 1089990970819895442) (lf 13724936101522781667380)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 121510733439179) (lf 3277079)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 123709823844512) (lf 3162443)) (node (lf 3691323431) (lf 6241755211) (lf 1062978719843958954) (lf 3391859))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 7583703081) (lf 16443482325) (lf 66528306077785)) (node (lf 116560313360530) (lf 3825655861) (lf 68725987057741) (lf 3227941)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 1612345848116297798) (lf 3408215)) (node (lf 3825541159) (lf 44535523139599) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 43432789794827) (lf 138550948364346) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 118761685926086) (lf 1711436585663037532)) (node (lf 963857191810515078) (lf 12685107371) (lf 139103322218701) (lf 3522863)) (node (lf 10805829787) (lf 14564270279) (lf 66528037642281) (lf 3375457)) (node (lf 1400875) (lf 62128917192783) (lf 1657386792259289136) (lf 119856431841296)))) (node (node (node (node (lf 13355786375) (lf 2031736) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 133605092925651) (lf 134156727763122)) (node (node (lf 82209907429036952849072140) (lf 131956428636256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058227) (lf 136904298930377) (lf 3326211)) (node (lf 87421711769739) (lf 3825606689) (lf 6375989279) (lf 3473729)) (node (lf 123705863954589) (lf 120410282221707) (lf 1630362445917470794) (lf 3506539))) (node (node (node (lf 2885804043) (lf 113260301500446) (lf 2885804043) (lf 2885804043)) (lf 166029477330958) (lf 7852433491) (lf 136905641320629)) (node (node (lf 5570256915) (lf 138555109113976) (lf 5570256915) (lf 5570256915)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3375389)) (node (lf 8043618172539877081226) (lf 56630687899719) (lf 63229100089443) (lf 3359055)) (node (lf 6912663591) (lf 5436448781) (lf 62129722712141) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 131953610063926) (lf 24740957921293) (lf 24740957921293)) (lf 97318323159184) (lf 48934106587207) (lf 1693419988130267192)) (node (lf 47832446984211) (lf 8120639529) (lf 105181121531399715324264476) (lf 3162407)) (node (lf 1302559) (lf 127008023044231) (lf 128108608643271) (lf 3211609)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 5301723143) (lf 126457662455886) (lf 5301723143) (lf 5301723143)) (lf 133602945179827) (lf 118211594469526) (lf 139104664527069)) (node (lf 1269787) (lf 12550824091) (lf 139103053652125) (lf 3326259)) (node (lf 10671579287) (lf 14564270217) (lf 136905372803303) (lf 3514795)) (node (lf 3959775243) (lf 62128917192777) (lf 16175169712) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf72460c24f0ff1 0x8f2461c3f70a22 0x1f7c3c548c580de 0x1b163ef86c48f17) (w 0x1f2c37848c78e32 0x226c2b688a08de3 0x232e3ef87189193 0x644466c11302d5)) (q (w 0x225c42688750a1a 0x1c8e3548722919f 0x1b3419386a70e41 0x234e3e587c891a3) (w 0x44c43548d58e3a 0x23662a3856291af 0x1bb246dc42d0011 0x1f2c3bd48dd8fbe))) (q (q (w 0x144c29847c98f92 0x15b432e48df8322 0x238e010800891c3 0x1a3a472c6c50eed) (w 0x1f1a473c6ab0fba 0x1f7c3bb48e98fbe 0x23b63ef87dc91d7 0x14c4477c68f0eee)) (q (w 0x1c363ef870c91e3 0x15743c7c6a50f1d 0x23b647687c691e7 0x1bb247ac8e10d1e) (w 0x23a438046ed9196 0x23de1d184bc91d3 0xfb247cc1e90b29 0x15400448fb8042)))) (q (q (q (w 0x23fe3ef87aa91fb 0x1aa436749018fba 0x1cac3e287a29207 0x1aca2e6c32f0b9a) (w 0x24163d986b38efe 0x16ba483c1bf0475 0x23743d549098c26 0x243612683269217)) (q (w 0x1fa2487c7e70d1d 0x1b3e367868f0d52 0x244637987b10d95 0x5b2489c33907d9) (w 0x245e0c889158226 0x20f448cc2010479 0x6440c687f89237 0x247e32d85f6923b))) (q (q (w 0x1be2490c2890011 0x9ec36986f98f9a 0xb6c15c49238356 0x249e1538652924b) (w 0xa2a494c91102d9 0x89c344492b853a 0x1c3438c492d844a 0x1a6c36c81aa925f)) (q (w 0x24ce2e885fa9263 0x1de249ac63b0c3d 0x19aa49bc7d30faa 0x1dfc3be49398b12) (w 0x14bc49ec7211277 0x1d063d88740927f 0x1dfc3a149418fca 0x1c124a1c6f50e87))))) (q (q (q (q (w 0x239429746a38d46 0x5a62898169128b 0x251e3e987d50e35 0x4ac0044949864a) (w 0x4a4004494b824e 0x1f7c3b0494d824a 0x1c4a4a8c777129f 0x1f5438749538d4e)) (q (w 0x1da24abc6c712ab 0x1a84397495392a6 0xf9a4acc6dd065e 0x1f8c347495b86b2) (w 0x13dc27983368fc7 0x13b41cb84c292bb 0x2586214847692bf 0x8fc4b1c6a50de5))) (q (q (w 0x23c00449658e3e 0x25a646e87d092cf 0x4ee09e80070275 0x4f609781310011) (w 0x1982380c7df0e01 0x99c177496b91aa 0xaf4353870692db 0x139429c496f8d9a)) (q (w 0x1d663e5875892e3 0x1f7c3aa49738d92 0x25d635186c88eab 0x1a3c37987b10fc9) (w 0x1bda4bbc23f0de7 0x25e611f86f78d52 0x21824bdc4ed066d 0x215642c88550912)))) (q (q (q (w 0x1f4a4bec7550eed 0x1a9c366497f8faa 0x216416d88a09303 0x1c2c3e786d49307) (w 0x1df4297470b8356 0x1a9c37a49858d4e 0x1bea353c6cd047e 0x1a6e36c827d0d36)) (q (w 0x1b72366c727065d 0x1cbc350c1ab0d42 0x130a14cc32f0532 0x32426046d9874a) (w 0x261e31d866e8dbb 0xfba36ac6d50355 0x23743bb498988ea 0x24f4192498b847e))) (q (q (w 0x263e2158478931b 0x224c8c0cb0011 0x18ec30e4993874a 0x265e288880e932b) (w 0xc924ccc5470b61 0x1f7c39f499b92ca 0x1d8a4cfc777133b 0x257429949a18faa)) (q (w 0x269631d866a9347 0x17fa4d3c7410d95 0x1bc438249a98bba 0xf9c02a80928de3) (w 0xf1419b470587da 0x12f24d5c53907ce 0x232c3ee49ad874a 0x156a4d7c68f064a)))))) (q (q (q (q (q (w 0x23440b749b18ada 0xb8638582e091a3 0x2272385c53f108d 0x24440b749b38a7e) (w 0x108423c49b5847e 0x78c0f48600936f 0x2114082882e9373 0x1dfc3f349bb90da)) (q (w 0x1b3e367816e8fcf 0x1eba4dec37d0c01 0x8bc2da49bf8d4a 0x1f7c3cc49c1844a) (w 0x1f7e1ae83ec8f33 0xc9a4e1c20105e1 0x259419349c58496 0x1f2c3dc49658496))) (q (q (w 0x271e2c986008f73 0x130426283c5075d 0x272e0f5825e9393 0x223a0e7c1e5039d) (w 0x25924e6c857037e 0x144c4044965837e 0x27463cc87d0939f 0x1c0a4e9c41d066d)) (q (w 0x2052381c7b70faa 0x2444b349cf939e 0x27563e3866292cf 0x3bc4ebc0eb0011) (w 0x276e11181b293b3 0xae24eec1eb0365 0x9cc10082410de2 0x277e3e686908de3)))) (q (q (q (w 0x27860d580010da6 0x19824f1c1fb0406 0x2343f949e58c4e 0x20424f3c865107a) (w 0x189442649e98a1e 0x1ede3ea87b693d7 0x20524f6c2010481 0xb6c45949e993d2)) (q (w 0x27ae4f5884e93df 0xc924f8c3850b3d 0x92c4f9c23d0dda 0x1a4c348800093eb) (w 0x1a4e4bf87ac8d23 0x183a3d6c02907d9 0x1f5437749f78c4a 0x113428546ef8e1e))) (q (q (w 0x27e616d881e8e1f 0x21d24fdc92f05e1 0x80440649fd8402 0x265e4cb881493ff) (w 0x2054500c50d1025 0x281606280089407 0x19f2354c6a90e29 0x6fc2ae47158b76)) (q (w 0x15c02c85b8940f 0x14c02a85b89413 0x283616d83269417 0x16c2507c56d0cc5) (w 0x23fc39f4a118ba2 0x1a96352871e8e7f 0x1eba47fc6230d0d 0x174434346a58d4a))))) (q (q (q (q (w 0x284e0f181d08f5f 0x12f44bdc4e912f5 0x285e22a864e942b 0x2866183830b0365) (w 0x23fe30585bb11fd 0x1c4450dc7b10f39 0x1a3415586868e23 0x1a1c155864e943b)) (q (w 0x9cc1774a1f8d1a 0x288e10085a29443 0x1c462d1871105e1 0x10d23cdc7d50f35) (w 0x1aa41764a25889e 0x28a62c085fa944f 0xae2485c90b0479 0x16ec2cf4a2b837e))) (q (q (w 0x28be1218600945b 0x1d3a518c4570d19 0x28ce393874f8f9a 0x1cda51ac5df0365) (w 0x147440447378f9a 0x28e63128888946f 0x1ffa51dc3a30989 0x19f251ec24d0496)) (q (w 0x274433e4a3f8b7a 0x290e329861c9483 0x11e41a78493066d 0xddc1b14a4588fe) (w 0x22523c47f08f2 0xd3c23e4a49819a 0x11342994a4b892e 0x292c52283370896)))) (q (q (q (w 0x293e21484c4949b 0x1e32528c5bd0be9 0x138c19b478d8f96 0x294e22983368f97) (w 0x14ca52ac34f07cd 0x7bc2c94a5789c2 0xcda2c9c5fb0bfe 0x11fa52cc493092e)) (q (w 0x67c29c4a5b86b6 0x297e24f833694bb 0xcda530c377066d 0xa9c3284a63889a) (w 0x1f2a532c66b0ce6 0x5f429d4a6789c2 0x9940d6826294d3 0x9960d682e684c7))) (q (q (w 0xb9a535c8ff0b3d 0x7cc2c84a6d853a 0x168a537c66b0cde 0x8bc2f14a719436) (w 0x17d2539c6870d16 0x25a433e490b9216 0x25a610085bd047a 0x29d640785171025)) (q (w 0x1aae35587d10cf9 0xcbc00089df0e4d 0x9a413889e093bf 0x29e6155865294ef) (w 0x187253dca4908f1 0x128c29d4a7d8a7a 0x204a53fc331066a 0x15ac3364a818a2a))))))) (q (q (q (q (q (q (w 0x203c28d88109507 0x25664ac81aa950b 0x2042543c4550d0d 0x6fc40b4a899502) (w 0x16f4269867c9517 0x2a3e06480fa951b 0x141a4c6c98d0a59 0x14c2282c505066a)) (q (w 0x1dfc3d945078806 0x2a4621484788f67 0x2a4e276839d0985 0x130454ac4570c35) (w 0xe8c1f34a978846 0x163c24d866a9533 0x19ac0f9866e9537 0x11fc1bb8478953b))) (q (q (w 0x1a6e34d81aa953f 0x22550c3cd0159 0x2562551c0ed01e6 0xb7c22483c3043e) (w 0x51c33d867d05ba 0x1afc3e88323028a 0xf14260421f8e32 0xa1431043c3898a)) (q (w 0x1afe3ea86c68893 0x23b634788ed0cc1 0x23bc2964aa58c4a 0x2a9e4d087e091df) (w 0x1334554c68f095e 0xe344ef4aab8a1a 0x41c10f4aad870e 0x126423c421f8312)))) (q (q (q (w 0x12f402c83ae955f 0x25d40b74ab18982 0x8bc0d949758576 0xa8430b864e9567) (w 0x25ae4b58322956b 0x184255bc3cb0bc9 0x1d8255cc5a505d6 0x1972355c4af0d56)) (q (w 0x167a55dc56b0c46 0xdec01b4abd8b7a 0x15fc3004abf803e 0x277631f89dc9583) (w 0x277a35fc6bf0ec5 0x297a3b1c4130812 0x41c2594a5f893a 0x8b455b4ac38716))) (q (q (w 0x1d9a55bc6010bf6 0x1694257879d0f62 0x4140b5479d8716 0x1fac0c388068f63) (w 0x2bc00c8036958b 0xd6423f4ac78166 0x2b2e26684b29593 0x2b361f680230e09)) (q (w 0x2b3e02c805107d5 0x1da4305877f0f75 0x1a7c38b873c8f77 0x16ba568c0010726) (w 0x2b561cc8ad38bae 0x18723bec7b30ef9 0x1d7c2484285850a 0x124619787290f9e))))) (q (q (q (q (w 0xffe2b783ff0be1 0x15923afc3f70be1 0x14c23d9c1c70b06 0x1f9c3ad4ad787e6) (w 0x1f8434747e78d1e 0x2b6e113821095b3 0x23ba56ec4d911dd 0x1f543f04adf899a)) (q (w 0x19dc3e9c68f0fa6 0x1cbe397832e8fc3 0x19f2570c7d10cf1 0x89c2dc4ae3928e) (w 0x23ac2954ae58bce 0x1dfc3ad47dd8fba 0x23ae00382108eb7 0x1aa43f44ae78516))) (q (q (w 0x2bae34782f315d3 0x1fa4384c7250e11 0x11e2576c68f0576 0xf9a577c4770052) (w 0x11da578c3eb004a 0xd92579caef06c6 0x17d257ac3e715e2 0x12642994af787ee)) (q (w 0x18de14d863695f3 0x14ca57dc0e502d5 0x24043474afd8796 0x1e0c3e687269203) (w 0xb940d94727865e 0x2c062b6855695ff 0x1dee3bd875908d1 0x19ca581c3850b71)))) (q (q (q (w 0x2c162c3856503ca 0x1592583c2c10c39 0x1872584c587038e 0xcba585c63f04fe) (w 0xac1b0472b8e56 0x2c3e2b18b0d8aca 0x15a2588c35d0ad1 0xa2a47cc56311f2)) (q (w 0x15fc3354b1385f2 0x2c5e01183ec962b 0x16d258cc63b0d0d 0xbca58dc1f7070a) (w 0xce423d42f38226 0x2c761cc8af488f7 0x138c25e4b1f866e 0x188c33d4b21873a))) (q (q (w 0x18fc13f861e9647 0x2c9e08984b2964b 0x186a396c72d065d 0xa843294b298a7a) (w 0x1732595c61b0c42 0x1f2432e4b2d843a 0x2cbe3e086348f93 0x155c2ae81db0af9)) (q (w 0x2cc624c8af283b7 0x6ca3eec7dd0d1d 0x10245564b338b16 0x28cc1974b358826) (w 0x1da63bf87689467 0x1a3a59bc1350989 0xc1d64ae995d2 0x1d8646587609673)))))) (q (q (q (q (q (w 0xaea465c56b0aad 0x13a43434b3b81ca 0x2cf62498af289d3 0x16c42d7805b0759) (w 0x2ba657482ee967f 0x2d0632084f30d0d 0x2d0e12e825b0365 0x2a9e3478aa70961)) (q (w 0x2d1629c84530a75 0xf725a3c95d0d0d 0x8941084b498682 0x31c00442f985f2) (w 0x2d361ac84769697 0x17ea5a7cb4b08f1 0x25043474b518afe 0x2d4e038816c9283))) (q (q (w 0x2b2a466c5191199 0x144c48b4acb8a1a 0x2b7e2868ade922f 0x25aac3311355) (w 0x1a7c000469d8d3a 0x1a5634a80008d3f 0x234bc6970001 0x1b4c0d540018d32)) (q (w 0x1b4e36b81aa8d33 0x8820d5c6db0355 0x1ca419742218dd6 0x1b5e3f4868e865f) (w 0x1b02347c7e50d1d 0x1f5411046c18faa 0x1b0e3bf86c28443 0x1e0a35ac7250d69)))) (q (q (q (w 0x1f3439846db8f9a 0x1ae63e686b88dd7 0x1b8a36fc7cd0dbd 0x1f3c3b746e38f9a) (w 0x1b963e786e48e4b 0x1b5234ac7cf0d29 0x1f3c19746d58f9e 0x1a5e3e28696865f)) (q (w 0x1caa369c7c50da5 0x1ea43c247298f8a 0x1cc63d4874c8e57 0x1af2000c7a90001) (w 0x1dd436846bd8eea 0x1cee3ba873a8da3 0x1dca3a6c7750ea1 0x1dd434e47518eea))) (q (q (w 0x1cb63ba872c8d3b 0x1ba2357c7170d5d 0x1c5c37f46e98e2e 0x1a7e38b869e8dff) (w 0x2bea38bc44f1569 0x1214396476f8a3a 0xce41f347738916 0x11b40b383e28eeb)) (q (w 0x26843ac8741096a 0x1dfe56c87e30d1e 0x271a3c1c38b1691 0x1e162f2822d035a) (w 0x42417747a98b26 0x1f36162892a8f8b 0x25623e7c3cb0bfd 0x1c623eac5710ae6))))) (q (q (q (q (w 0x1a942fa47e591ce 0x271e34e86fc8fd3 0x2bd255ac39f0985 0x17742c94afb872e) (w 0x2a562268a949693 0x2d5e30e844f0c41 0xf8c5acc9a702d9 0x2d7602a83b096b7)) (q (w 0x17925afc3ed07ce 0x2d862fd8601045a 0x2d8e07180dd0d3d 0xcec4ef4b6582de) (w 0x1a941924b678686 0x2dae4d08ad896d3 0x2ca25b6c4d31585 0x2b8c1924b29880e))) (q (q (w 0x2dc6064843296df 0x187a5b9c0cf0865 0xcd425146538ca6 0x2dde29e862096eb) (w 0x14e25bcc69f0f11 0x2df627c8b7b8346 0xc9a3f4c7e90649 0x23543314b7f8fca)) (q (w 0x90c2b58b81864e 0x1d4a5c1c5ff0bf6 0x101c30f47538d3e 0xf7a5c3c267170b) (w 0x2d6603883fb16b2 0x2dde133840716ed 0x2ada53ec26714f9 0x90c5b74b898afe)))) (q (q (q (w 0x17ec5c5c6010b76 0x138c57c4b8d8afe 0x2e46216847e971f 0x5aa5c9c35f08fd) (w 0x2ab25cac90f1302 0x1c8c1914b97882e 0x2e6e3e8867a9733 0x1aae2de838b0d55)) (q (w 0x17fa5cec7e50645 0x2e7e121867d0b76 0x12bc30585990ced 0x1d041f14ba192fe) (w 0x1f6c39183289747 0xc1b283ec8653 0x2bd45d2c3b100aa 0x1f1430384b0974f))) (q (q (w 0x231c19147c58cf6 0x2eae303867a9753 0x189426989490cf5 0x2ebe186868a975b) (w 0x179a5d8c1931759 0x2140044bb3844e 0x2ede3968794976b 0x1e925dcc5d1167d)) (q (w 0x15e23d2c5cb0e5a 0x2ef636a8bbb8f26 0x2b3c5dfcaf10011 0x171c4ac4bc18976) (w 0x4f425f4bc38b92 0x2f1e48085f0978b 0x6ca2f8c5bd0be1 0x1cd41a54bc98546)))))))) (q (q (q (q (q (q (q (w 0x191c5394bcb8d3e 0xe1407f84c2979b 0x2f463238686979f 0x11e25e9c57f161d) (w 0x4243e24bd5880e 0x1a942fb47c589a6 0x25245464bd7864e 0x41c26984b097b3)) (q (w 0x2f76155868c97b7 0x11fa3ddc7bb095d 0x15ac2fd4bdf804a 0x2f8e1e285ae97c3) (w 0x2f962cf82190b9d 0x10625f3c1971319 0x2fa61f884199466 0x14aa554c38b1551))) (q (q (w 0xfdc3ee4beb9276 0x2fb60f085788fbb 0xcda5f7c69f0e69 0x1a345f8c4fd09fe) (w 0x2fd619a84a497e7 0x2a1a3d3c6a10f4d 0x2fde50f8a8788a6 0xce45fcc40708ed)) (q (w 0x32421b4bfb895e 0x172a5fec47d08ee 0x16042b145cb8f46 0x2eea600c35517ff) (w 0xd542b14bbb865e 0x30162a38c009807 0x2caa603c3790bf5 0x3c1f14c098a8e)))) (q (q (q (w 0x16ba605c34308d6 0x18dc3314c0d8a8e 0x303e20f861a8c6f 0x303a608c1c70acd) (w 0x18dc32e4c0f8c82 0x304e1aa85668c6f 0xf7260ac6430c39 0x106a60bc3bb076e)) (q (w 0x3066233846b0176 0x2fb632e8bed0cc1 0x137260dc0c90011 0x186a3b8c7290ee2) (w 0xe742d74c1d880e 0xf240554c1f8ba6 0x2e4e0798b929843 0x1154611c3770949))) (q (q (w 0x3096076861f08fe 0x11f2613cc01066d 0xedc2cf4c298672 0x1a843cb4c2b8782) (w 0x30be0448008985b 0x14b2618c35508ed 0x159a49bc67b126e 0xd542c08a9f05a2)) (q (w 0x30d60958a4e9867 0x4d461bc3a90985 0x30ee15081b29873 0x30f62b483790ac9) (w 0x277a3bdc77b0a59 0xf1459f4c3f80ee 0x11f2620c547181a 0xcc45fa4c4386be))))) (q (q (q (q (w 0x3116603847697eb 0xaea623c37d1265 0x311c6224c4984ce 0x184c3444c458ba2) (w 0x313638c83269897 0x10d2625cc4b167d 0x2c84627c4c3019a 0x314619a84e3073a)) (q (w 0x130430f80ff12d9 0x95c16f832098a7 0x315e1a0846698ab 0x19ea62cc40708cd) (w 0x134c10f4c5b8cb2 0x18bc62a8bc2843f 0x317633e867b0c62 0x317e199835517f9))) (q (q (w 0x3186198858116c1 0x130a631c0d917a9 0x311c29d4c65870a 0x3341d784c298cf) (w 0x31a65588435000e 0x24cc59f85810a95 0x13ac19b4c6b8ba2 0xf2c5d94c6d89de)) (q (w 0x310a5d9c5af0b72 0x3bc23e4c6f81de 0x31ce39b86cc98e3 0x243a63ac35708f9) (w 0x31de1fb8985930a 0x1a1a63cc02b0399 0xe145354c7b8bba 0x29ae26084c3080e)))) (q (q (q (w 0x31e62b28c790ac5 0x31f61aa849b08f9 0x31e263fc4810cdd 0x15945828673058e) (w 0x32062e985fa858f 0x320e20a80dd08d9 0xcda642c5d30b5d 0xfc461f4c878b12)) (q (w 0x126c24a8336987f 0x176c02b82109913 0x158a645c5af0b72 0x16146014c8d8b0a) (w 0x323e0798c429807 0x324626a84830a55 0x324e2b18377161d 0x2c5464ac45714c9))) (q (q (w 0x16245324c978afe 0x298c5794c998666 0x313e62784bc9937 0x32762ec89c10d19) (w 0x19b264fc1270981 0x2b4a650c64905c6 0xc1c3454ad3873a 0x1cf2652c6491947)) (q (w 0x1ee4305473d8d3e 0x15ac2ad4ca78fc6 0x19ba655c66b1953 0xaac3284cad85c6) (w 0x124621c84908557 0x1764657c3110d19 0x32ce17286729963 0x600086b701d1)))))) (q (q (q (q (q (w 0x162c2fe81eb0ce5 0x19240d940e98ba2 0x32d6111825e8d6f 0x17da65bc3c515f1) (w 0x10345cb4b6996d2 0x2e5e2088c56881b 0x18fc65647e78fce 0x32b654e81b298af)) (q (w 0x188265ccb0518f1 0x25ec58c4cbb885e 0x32fe12d8602997b 0x12f2660c22f0d15) (w 0x2c62661c3cb078e 0xcd42504cc589da 0x330c6444cc78662 0xfdc2f84cc98852))) (q (q (w 0x18fc140861e8be3 0x32246648cc49997 0x1cf639e8394998b 0x2c64344830d0a05) (w 0x177c3444cc98c76 0xcdc2ee8b18999b 0x186c5b9861c999f 0x33462a38c0296e7)) (q (w 0x1642669c547058d 0x174c19b4cd583de 0x33661ac856299af 0x336e1f3837715e9) (w 0x84266ec44b11ed 0xe5c6274cdf85ee 0x338e1cc833699c3 0x2b4439a832b0695)))) (q (q (q (w 0x5c02280b70d3e 0x11a423384af0962 0xd6c47d847c99cb 0xccc3238a6e91f7) (w 0x33a604383ee99cf 0xe4a675c0870011 0xcda39bc6cd0e6e 0x2f3419b4ced8c8e)) (q (w 0x338619a8ce0979b 0x2f464bd8bd1066d 0x1cda47ec8fd07d9 0x31b42614737808a) (w 0x18b4135860c99df 0x119c00b834a99e3 0x175c50f4cf388d2 0x10446724cf5866e))) (q (q (w 0xccc1a78bfc99cb 0x33e602983ea99ef 0x33f61d38cfb8b72 0xf9a66ec45319b9) (w 0xe646424cff86a2 0x130c0668bc0990b 0x19ea5e0c3a311ee 0xccc2814d018c4a)) (q (w 0x94c12b86a09a07 0x15cc0dd855884a7 0x95e072816e8377 0x22682c2951245) (w 0x34260998d07826a 0x155a685c38507d5 0xd4c0044d0d8672 0x344601181cc9a1f))))) (q (q (q (q (w 0x294a597c72d165d 0xe9c1f54d13878a 0x10b407684789a2b 0x346631e861a9a2f) (w 0x4cc2624d1b883e 0xe641f54d1d885e 0x34861e385fa9a3f 0xf9a691c57f12b6)) (q (w 0x16245b04d258732 0x11e2694c3371a4f 0x15fc6694d2b885a 0x2c761988b1c99a7) (w 0xcda696c4230c35 0x34be2e88c47150e 0xfb2698c1eb0c01 0x2d761ac895b16ba))) (q (q (w 0x34ce198834f16bd 0xfac3c2c3c70f09 0x34845b04d358b26 0x1e163c285929a43) (w 0x298a69bcacf0011 0x253c6724d39878a 0x1d5629687770eaa 0xe5c2ab856b16c1)) (q (w 0x33961f683eb0672 0x34ee23f83e5097d 0x2c4269ec4250981 0x10bc64f4b118396) (w 0x72c1ae8566993f 0x350622584369a7f 0xd6423e80c91699 0x158c1be88f89a87)))) (q (q (q (w 0x1f263e485309a8b 0x287e19a85dd143d 0x732646c3511919 0xb943364d4783c6) (w 0xf1c1f34d498b0e 0x198c2f783269a97 0x24ec46987190a62 0x17be48787e311ce)) (q (w 0xfb26a6c77d0bed 0x10442344d4f86a6 0x354e08e81829aa3 0x25aa6aac41108cd) (w 0x10b423b4d578c4a 0x254c1784d59869e 0x10a41a784769ab7 0x33d64ae8cf49abb))) (q (q (w 0x2d7a6afc37716bd 0x35861988377188e 0xcda6b1c6490cdd 0x127c4ae4d6588ae) (w 0x1a226b3c53b0a72 0x1aa41784d698c86 0xcdc1e585fa9ad7 0x35be27285329adb)) (q (w 0x177434386650bf5 0x18c43178bc29ae3 0x35d608484b09ae7 0x306a6bbc54711f1) (w 0xd6c23e4c1b804e 0xefc22282989af3 0x51c0a281dd0436 0x11fc1f284c4828b))))))) (q (q (q (q (q (q (w 0x24fc19241478856 0x151c2dc421b899a 0xefe3f283208533 0x296c1ad84bb07dd) (w 0x11161ad83ec87cb 0x12ee2ba85771785 0x1a7a49fc0170d39 0xc8a6bdc10b021e)) (q (w 0xa6c33d4d7d85ba 0x92434c4d7f8646 0x27ec1924d81848a 0x434088869c93f7) (w 0x13e427a83369b07 0x173a6c3c5331b0b 0x133c5f34d89877a 0x91412481aa97cf))) (q (q (w 0x351e0118d469b17 0x186a6c6c42d1591 0x151c6c7c4550896 0x364e22584329b23) (w 0x2b426cac29f0d15 0x3044914ad18082 0x1f2e22987ca9b2f 0x366626180cd0979)) (q (w 0x2dc26cdcc8114bd 0x25442574b718896 0x115425149518a5a 0x2bc0f68abe9b3b) (w 0x15b45c04d9f8156 0xe045634b81849a 0x2b926d0c0b303ea 0xcda572cc0d0a8e)))) (q (q (q (w 0x36446498da386fa 0x18fc30e4da58a8e 0x195c33b4da78502 0x2ca65948abc8cef) (w 0x270a6d4c2290bfd 0x14640b64dab8212 0xd4419b4dad820e 0xfaa6d8c95f1b5f)) (q (w 0x22c1f64db38126 0x25ec2604db586b6 0x36e61d283e69b6f 0x19c264acc950cd5) (w 0x1b4c39c46718c46 0x182c38182bc9b77 0x19ac339862305aa 0x11dc60d847c8e07))) (q (q (w 0xcdc22984c09b7b 0x37066a0847c9b7f 0x186c6e1c2a10515 0x89c0d94dc58c42) (w 0x37262e286789b8f 0x18826e5c4290c41 0x3736214861b0542 0x10a46e6828b0c41)) (q (w 0x36fe1e18dbe9b9b 0x158c2b481e90399 0x2de65bc85449b9f 0xc92377c6ef05e1) (w 0x112c23e4dd18326 0x16926e9c35b14b6 0x7fc34e4dd58a7a 0x2b6c2d74dd79b16))))) (q (q (q (q (w 0xdf42b34adb8b72 0x11e454f8dbe9bb3 0x275e4eb88109bb7 0x275a6eec3590ad1) (w 0x24404788150a1e 0x265a6efc9cf132e 0x20426f0c9cf12ce 0x280c6f0812f028e)) (q (w 0x273c4cb88150a1e 0xf9440741479bbe 0x4c440a85110012 0x273c0a38a030306) (w 0x378619c855c9bbf 0x13126efcddf13d1 0x275c1d281311312 0xcda4c4c0ef0a1e))) (q (q (w 0x26244074de386aa 0x280c4e78ddf13d2 0x26260a388150a22 0x4bc0c180eb1021) (w 0x280c4e781471312 0x373a0a3c8150a1e 0xe8c2dc498986b2 0x273c09e881293d3)) (q (w 0x2782501c8150a1a 0x140a0dcc1c10372 0x377e34586890796 0x379614882a10cd9) (w 0x5cc50183e51401 0xf9640a8147139e 0x28061c285bb0b69 0x20e04186970d61)))) (q (q (q (w 0xe941f546b1801e 0x10ac22280091407 0x273c0bd88131bb6 0x205428683e5028e) (w 0x379e371869887cb 0x183a6f4c31b1015 0x1bdc11d4deb8f6e 0x37be13982b89bdb)) (q (w 0x8ea6f8c35907d9 0xe142d246ed8dda 0xdf41bc847c9be7 0xf961f289969beb) (w 0x8fa4cbc39f0011 0xa8c1734df780e6 0x37ee3378a9d1bf3 0x15a2155c6830555))) (q (q (w 0x11f2341c023004a 0x257c19b4dfd86aa 0x380610089f49bff 0x380e210845308f1) (w 0xf92702c24b0649 0x20440a389cf02fa 0x1c07d41478a1e 0x51c40a40fb8006)) (q (w 0x7e40ff89e0828f 0x10d6226843487cb 0x36da4e7c1bf1135 0xfb2703c3370846) (w 0x1592704cb6106f2 0x9a41764e0b8afe 0x383e1e283ea9c1b 0x14e2708c0910fbd)))))) (q (q (q (q (q (w 0xd446ec4e139a26 0x17c2e082209c2b 0xde41b2405f83f6 0x1a5437081c48443) (w 0x38661bb83649c2f 0x17ea70dc63b0509 0x17640d94e1d8b12 0x24ac14e82fd0b62)) (q (w 0x2dca70fc66f153a 0x16e434584b71912 0x186c30e82fd05ea 0x368c3364e218c76) (w 0x387c7108da39256 0x18ec30e861b019e 0xa7c58985b69c3f 0x175c3438689078a))) (q (q (w 0x176418586888b6f 0x2a74495829d0366 0x363c70f4b138cde 0x186c06785b71626) (w 0x179a2dbc63b0c3a 0xb9c0d681eb0c02 0x16c419b837d0cda 0x16dc6d182fd1b4e)) (q (w 0x363c30e861b019e 0x16c41e385b89627 0x373c23783609b47 0x1644108800319fa) (w 0x6c40d783310ba6 0x33c6d182fd0516 0x16bc1d082109c3f 0x24ac0d8866d1c3e)))) (q (q (q (w 0x2c4c6d182fd0516 0x2c4e30e861b019e 0x387e03980810fdd 0x387c41f806f0fe9) (w 0x38861fd85f69c3f 0x1b3a711c4991029 0x273c42c4e258102 0xe7427184c2939f)) (q (w 0x38a626688209c4f 0x219441f81051051 0x212408288329c57 0x4144164e2d90e2) (w 0x38c62ea85b09c5f 0x2c4c54e8a6d0cdd 0x3944ba4b138c3a 0x14ec0a485089c67))) (q (q (w 0xfdc1ef4e358a66 0x229c1a083e29c6f 0x9342f94e399106 0x289e51386d69c77) (w 0x28fa373c69d0dcd 0xca60c984d30652 0x38f630e8b57124d 0x15a271fcc3d06c1)) (q (w 0x151c2b24e418a8e 0x391622684329c87 0x1a1a518ca310c9d 0x1c5c25c8cc19982) (w 0x39262ec85b09c8f 0x220a326ca310c99 0x17f2518c3f90806 0xe2c1ee45fd8ba2))))) (q (q (q (q (w 0x39362168a469c97 0x12bc19c8ba30ecd 0x393e21083369747 0x2212728c3c714b1) (w 0x18944004a399472 0x18ec3444e53900a 0x395e29f885a9cab 0x178a38ac97f0e29)) (q (w 0x188c5c245e38796 0xcc41998508970b 0x211a72dc5391cb3 0x178c3454e5d8b7a) (w 0x2bbc07a45e38d12 0x61429d4e5f88f2 0xdd4006802e9cc3 0xbe1fb852e801b))) (q (q (w 0x398e6c78a950a65 0x934732c56d0be5 0x16344dc85649ccf 0x39ae12e81b29cd3) (w 0x2f762e88bdd0f5d 0x180a736c059026d 0xe2c2594e6f83d6 0x2ff400283629ce3)) (q (w 0x16f45e34e73886e 0x39d6187868a978f 0x2c4a73bcc891b25 0x1652583c547160e) (w 0x7ce33481f306fa 0x210273cc2010b41 0xddc46c4e7b899a 0x142194e7d86fa)))) (q (q (q (w 0xea40044e7f86c2 0x174c2c083369d03 0x3a1618b82109d07 0x11f2743c585066d) (w 0xe8c1f542d185a2 0x14fc479868e9d13 0x207c244881491e7 0x3a3620386209d17)) (q (w 0x2bca747ce8b1021 0xe4a748c47706f2 0xb346e143939b76 0x107c23c861b018e) (w 0x38226ddcb571b1e 0x162c3004dc38662 0x11dc1bc86729c13 0x12043398e8e9d27))) (q (q (w 0xc5c18d883c9d2b 0x1fbc0cc88429d2f 0x175c346491d923a 0x3a6e02780689d33) (w 0x14ea74ec4e70a71 0x2044294e9f94b2 0x1cbc03a869e9d43 0x192e32583369d47)) (q (w 0x2dc2752c4970f95 0x115c1554b7188e2 0x360ec800c8557 0x2c9a0ecc64109d1) (w 0x14546a844e98a32 0x2b0e28b8ac2964f 0x2f6a3c1c5170f05 0x147c5a94bdb8a32))))))))) (q (q (q (q (q (q (q (q (w 0x2db628b8b6c96a7 0x2452287c50f1921 0x145c5cb49158a32 0x320e28e8c82972f) (w 0x243a12bc51d04ad 0x126c7494c918a26 0x2d5619a8b549aa3 0x1e723f3c5170fcd)) (q (w 0x146c605479d8a2e 0x2bee1988afa9817 0x86a5acc51f16b1 0x14745b2421b8a1a) (w 0x1dfe28f877e96cb 0x25a3aac50d0ea9 0x3f204ac0950006 0x355204bc0f9000a))) (q (q (w 0x126c67b40f98a2a 0x35562888e3681fb 0x2f9a017c511005d 0x14443ee4be78a1a) (w 0x2aa628b8aa88fbb 0xca2635c33118d5 0x2d5c521432984b2 0x2f7e0108bde9487)) (q (w 0x38de0018005026d 0x2c32749c4c70981 0x1562586c8d90a8e 0xd042ad4ea78a7e) (w 0x3aae3c485449d53 0x3ab644483411159 0x2bfa757c36308f9 0x30f42ca4aff85c6)))) (q (q (q (w 0x294c29d4eb18aca 0x2ad2759ca7f0a72 0x84255ace0712f6 0x3ad62d885af00b6) (w 0x21f275bc33f0ec5 0x179a75cc7f907f6 0x22ca75dc5b11b46 0x1a2a75ec8a50ada)) (q (w 0x38fc2b44ebf8626 0x3b061c585a49c7f 0xf72761c44f08f1 0xe0401b4bfb97f6) (w 0xf3e1e780688703 0x19362ef864d1999 0x11da762c4f914b1 0xa407b4ec7896e))) (q (q (w 0x241648280a09d93 0x22da328c44f0ca1 0x225a765c8bb0c4a 0x14ca766c83709a6) (w 0x18944304ecf94be 0x3b4e2b6865e9da3 0x2bba76ac4290c35 0x40434f4ed78852)) (q (w 0x4b426141018206 0x4b61d48b368207 0x294259bcb230cdd 0x294a349ca3f0d26) (w 0x294623c847f06ee 0x3a4a529c35f0acd 0x1f4c6804e93880e 0x12c45c2867a8fa7))))) (q (q (q (q (w 0x239c3b487d1170b 0x3a4c3074ed9921e 0x3b6e1a0883e8c1f 0xf8a5cdc8e71735) (w 0x293a76ec90f0e86 0x8f276fc05700b6 0x20642da81f70dde 0x93c406810912d2)) (q (w 0x23440d87eb0632 0x256c1f5859300d6 0x13e440385191012 0x125c52c8d130796) (w 0x131c4098a751512 0x6fc4bc46ef8caa 0x93c2f9880b0f6a 0x1fac2b685bd0636))) (q (q (w 0x2adc035808d1036 0x202433a881707da 0x203c54c88190a3a 0x20324b4c8110a36) (w 0x27e46f449798632 0x93432a83211dc3 0x131c51f87db0e46 0x296425b8b4c9dc7)) (q (w 0x204c1ac84e307ce 0x51c28e85191022 0x3b9477188089dcb 0x350c0044ee39032) (w 0xf140478a591a87 0x51c1ac895b07da 0x3b9e77288091c22 0x3b8c40f849f14d1)))) (q (q (q (w 0x2a641f68c611036 0x139419b882106a2 0x3b9c54484e109c6 0x3b8e0a38ee51012) (w 0x14744048a69028d 0x9645b74a699022 0x68440d87eb0b7a 0x29a429d8dc3030a)) (q (w 0xcdc26383a31032 0x139441084e309c2 0x204428e8809028e 0x2dbe2de881894d3) (w 0x16ec2fd85b51036 0x7dc38d897f0cfa 0x61412589f3064a 0x1ac04687eb0a76))) (q (q (w 0x29a41f383eb06f2 0x138c2708337098e 0x20240a384e51042 0x207a534c8110a3a) (w 0x297c1bb837d12d2 0x138419b8ee314d2 0x51c272882109c6 0x296476383e692d3)) (q (w 0x138419b8969069e 0x2f624b4c14709c6 0xb9c3374a6984b2 0xfac1e28a4c97b3) (w 0x29360a3817d02f6 0x34e41d389d714a1 0x293429d4ec7878a 0x202454481470932)))))) (q (q (q (q (q (w 0x29364b488130a32 0x13e4403824b1761 0x380c2168337103a 0x1fac4eb800908f2) (w 0xfac1a7808d011e 0x14644048a8107ce 0x1bbc54488fb1026 0x51c4b48a4d103e)) (q (w 0x3b1c4eb8a4a9763 0x2a0447d8bb1074e 0x204c28c88091512 0x25a4526881f0dde) (w 0x29a43f54a81828e 0x1e140c281a11036 0x201c72c8bb10a76 0x2a0440c86751dc6))) (q (q (w 0x29340a3881f0dde 0x25a440985191012 0x2a060cf853a94d3 0x293440f86ef14d2) (w 0x204c28c8809028e 0x5e423e46ef92d2 0xd3c24b853b07da 0x2024377882112ba)) (q (w 0x25a44098a890a32 0x16e440c4179828e 0x12dc0fb82010a96 0x1cc4fa83550852) (w 0x5ec3f5847d153e 0x14ec40681850342 0xcdc28f88090632 0x20442718a5909c2)))) (q (q (q (w 0x5e453a880f0a36 0x6fc4294179828e 0x41441546ef90fe 0x27d60b6891512d3) (w 0x31e2526c0e51015 0x4144184a698afe 0x255417682ef0402 0x19b25d8c9f50d8e)) (q (w 0x8043884e038c76 0x2ede5db857c8e23 0x2232763c53f111d 0x25a2771c87d0716) (w 0x298c57749698226 0x33363338ccc9dcb 0x2042773c0731109 0x6543f54ee981ca))) (q (q (w 0x4240898822832b 0x3ba6774880a9dd7 0x2452776c9a11585 0x36b2777c23d1222) (w 0x37b436b46a78d4e 0x22aa778c1bf1bdb 0x376a779c861037e 0xdf44b04ef58852)) (q (w 0xe947484ef786f2 0x187c2af80c70012 0x115c54a8ed712c2 0x293c77b83371a26) (w 0x10a426083c31dea 0x2d6e28f8b5a9df3 0x29f277dc0e50579 0x197c49285590c46))))) (q (q (q (q (w 0x29f646986a30f1a 0x392277ec2811829 0x9341924e498416 0x3c0613882be9dff) (w 0x3c0e0eb829b0355 0x2f6a782c08110f9 0x19c2804f078d7e 0x31fa784c15902aa)) (q (w 0x6fc4524c7f8c46 0x3c2e11f891910ba 0x982571cae30641 0xb6c5bf426183d6) (w 0x3c36063847896ff 0x12ca787c34107c1 0x8b40574f119ab6 0x1bc0b64f138462))) (q (q (w 0x13543964f158226 0x1f0e12987c29e2f 0x1cba78cc03f040d 0x18d278dc4d709aa) (w 0x8fa31ac29b0f86 0x2b5a3e1c23b1e32 0x135c78b4ad7891e 0x19de33b852a9e2f)) (q (w 0x3a2278cc0bf0831 0x22c3ef4f1d80d6 0x3c860358d0a9e3f 0x16822e6c3c10b99) (w 0x2afc0564f239436 0x12342478bc2957f 0x3c9e0f18c789e4b 0x2bc2794c3a51835)))) (q (q (q (w 0x2f3c2d24f2b8746 0x2f3e386879905e2 0x1e92796c0871405 0x43c3484f2f843a) (w 0x3cce2bf866c9e63 0x135c2e5c6d30b95 0x35ae6b586d68da7 0x2e7279acafb1a51)) (q (w 0x16d2289c5130322 0x3ce62e98f378732 0x3cee2e9839d0b69 0x14ca79ec4e11a51) (w 0x9647104f3f898e 0x18845ab84329e83 0x19f42cd84b29e87 0x25fc4d08b849e8b))) (q (q (w 0x3d1e0708690970b 0x17f27a4c4190961 0x1afc56145fd8b06 0x3d362678d749e97) (w 0x180221fc43f0c71 0x188c3d746398b12 0x3d4631d868a9e9f 0x27ca7a9c67f0cd5)) (q (w 0x7fc3484f558102 0x3d6629e8e789eaf 0x15642ae836d0af9 0x3d760d882e69eb7) (w 0x17fc4de83cb066d 0x9040b382be9ebf 0x3cc60858f309ec3 0x1a627b1c5bd0be5))))))) (q (q (q (q (q (q (w 0x36c7a34f659e62 0x1e5c2a28f5a9e8f 0x123c2954f678f12 0x3dae14b867a9ed3) (w 0x14ea7b6c201144d 0x6fc6fb4f6f94be 0x14ec27c8a5e9bef 0x10fc3084f718a72)) (q (w 0x151c2db443f8c1a 0x1504314860c9ee7 0x1a727bac7870356 0x8ea7bbc07b00ea) (w 0x33c1454f7983f2 0x3df62e885fe9ef7 0x297a7bfc4531ebd 0x44c5c24f818bae))) (q (q (w 0x151c71f4f83899a 0x3e1678b8d8a9c7f 0x3e0e089896d1f05 0x16d2696c63d1a59) (w 0x27c3c223045a 0x17846434f89802a 0xbb22f0c5ff0c02 0x2f46824c878402)) (q (w 0x2ba7c5c2f105da 0xa8c3444f8d80ca 0xdf466a4f8f854e 0x2fc266ac9871c06) (w 0x261c7018f5106fa 0x3e4e13f8c149f23 0x1e9c2e74f958a8e 0x3e5e2c086008f4f)))) (q (q (q (w 0x2fca7ccc38507d1 0x1e6c2d24bf39452 0x3d6a7cdc53f15b2 0x172a7cec6a10f2e) (w 0x3e861e08f9f843a 0x26ba7d1c4a30a65 0x139c5bd4fa5849a 0x2d147af853a9f4f)) (q (w 0x20448a4f5f8a72 0xcdc52f8a569f53 0x3eae7bb8d8a94af 0x288a7d6c58d066d) (w 0x3c842d14faf8716 0x3ec652f85369e43 0x3ece41a86251071 0x225a4e3c9c704f9))) (q (q (w 0x18027dac8bf099a 0xef433e4fb78b06 0x3ee616b8d8b0e5a 0x3eee0b789110481) (w 0x271a7dec69d1b15 0x95419349c7817a 0x576026815c9f7f 0x16d27e0c4cd0cf5)) (q (w 0x184c33745db8bb6 0x3f161a08a069f87 0x2c4a7e3c2d70d31 0x176a30bc6170c32) (w 0xfdc3ff45db8416 0x26ba518ca310fea 0xdf42504fc98486 0x3f2e337866d08a6))))) (q (q (q (q (w 0x18025cdc4cd1735 0x20ea7e6c58b04ba 0x27e44054ea19d42 0x3ba677488089f9f) (w 0x2040b74fd188ba 0x3f5631d8b729fa7 0x12c279bc5d71e6d 0x32b27ebc76908c2)) (q (w 0x338c2d74cad8c76 0x25de0df89769fb3 0x10ec1da807b1d45 0x12c42598dad082e) (w 0x23bc4d0836f1206 0x133c56c89850dae 0x3f5c5ca4417820e 0x23ca751c8ef121e))) (q (q (w 0x27ca7ebc1bf0682 0x1fc27edc24b00e6 0x18027eec80305b6 0x93457b4fdf8ad6) (w 0x2bdc3be802e95ef 0xfdc6a6802e8efb 0x39ee73d884e9a9b 0x24f6017893d1219)) (q (w 0x1b327f0c6910f41 0x2fc3484fe3891a 0x1e41eb84b3095e 0x44c7514fe580fe) (w 0x3f9e0898b949d47 0x2ba2373c6e7040d 0x4244144fe984ce 0xda460c4feb90f6)))) (q (q (q (w 0x260411a89149fdb 0x44c48789af1ad6 0xc9411a82f09fdf 0x19ca389c7210e26) (w 0x39442b4ff18afe 0x96c7c6488b9116 0x3fce1da84b29f1b 0x132c56c89851342)) (q (w 0xc00281389feb 0xc002813e8273 0x3fe608988509fef 0x22ca7fdc06702ad) (w 0xed439b49fd93fa 0x3ff67a38d808e6f 0x3eda7ffc24d16fd 0x3745ca500184ba))) (q (q (w 0x400e03d8f771b06 0x401612e858d0c01 0x1b7e6c086df0389 0x8f2803c2931b15) (w 0x9cc574500983f2 0x1a5c35d8118a017 0x3da235dc0bf0233 0x10342584f6987e6)) (q (w 0x6fc754440d8966 0xb6c24486629d53 0x22042de8882a01b 0x214c16d8886a01f) (w 0x121c1f988f0a023 0x40560cb8828a027 0x405e13984110c21 0x224280cc197135d)))))) (q (q (q (q (q (w 0x1a7280dc8b5099a 0x1d8a80ec115022e 0x3f6280fc3f107e6 0x277a7ecc3370bae) (w 0x3fd439750218816 0x1ec0b281670d3e 0x3adc235502380ea 0x15c431b4eb788d2)) (q (w 0x13243e0872f0c6f 0x2b7c47790030d3e 0x1d475b816501ba 0x239c3e3848900f6) (w 0x3fca3e0c7e30eb2 0x132c477852b02c6 0x2b643bb89a10f82 0xbca3e0c48911ce))) (q (q (w 0x133c56142f38402 0x2c9c0b084b09d6f 0xe3c25a4ff38822 0x7bc4ed438f8222) (w 0x21bc75b8826a007 0x40960df8ea69d6f 0x409e4408b971149 0x2d62814c10502d9)) (q (w 0x1ff25acc38b020e 0x40ae43788471e2a 0x3c5641f8f150fe9 0x225a816c1cd1d61) (w 0x21d445988371b56 0x213408289c29b57 0x22ba817c875106e 0x213a818c8710402)))) (q (q (q (w 0x20f2819c877122a 0x1ec281ac8650102 0x1c542ff50378316 0x7dc2dd890a8e2b) (w 0x40ae81588909217 0x202281ccfcb0d15 0x3ea4404503b8322 0x203c409880d207b)) (q (w 0x20240c58806a07f 0x203c1fc87eaa083 0x65440350438a5e 0x20a426c8888832b) (w 0x411e040880ea08b 0x36b2714ce292085 0x20e444490438102 0x412e1fb881aa093))) (q (q (w 0x413e297904d901e 0x4146444900f0cf9 0x5540ad845901ad 0x363c2c784a088b3) (w 0x2e522c7ce03130e 0x3ad2829ce251c56 0xfdc47850558ba2 0x38a67148812a0af)) (q (w 0x11fa819d0331131 0x44c44c45618ac2 0x40dc403505990ee 0x351423e5037901a) (w 0x40be81788b2a0b7 0x3c564328f1510f5 0x22d282dc35920b5 0x256a82ec8770402))))) (q (q (q (q (w 0x23e45a68c5f1e52 0x2d3675883591a8a 0x1bdc120804302d9 0x1d448786d71302) (w 0x417e10785b89e53 0x21ea4eac8e713a9 0x5ac04090350226 0x308c23f506182de)) (q (w 0x15b44ea4c2388f2 0x285c761864ea0c7 0x17fc1e38b5e8c9f 0x377250bc35912b6) (w 0x91c0d54ec3959a 0x41961fb880e848f 0x419e413810710d1 0x240612789011c41))) (q (q (w 0x1bf2710c02b03a1 0x233441550699eee 0x14fc535506b8f62 0x41b62de87e094d7) (w 0x41be0e381ef0ac9 0x224a494c9290479 0x1f744075071947e 0x1cc44350739036)) (q (w 0x3b9c40050759006 0xe060fa83809dcf 0x3f42118c231079d 0x146c78743cf855e) (w 0x392e28b8e4a9e1f 0xe3a7a6c50d1e99 0x144456b438f8a32 0x19360d8864c95af)))) (q (q (q (w 0x2d6228ec51d1c65 0x147c7124187830e 0x146e28d8fd696b3 0x3fca712c5171db9) (w 0x145c7f245158a2a 0x33967448ce49c67 0x105a76ec50d1f05 0x151c30d44178a1a)) (q (w 0x14462888f689f07 0x1782738c5171ce1 0x14345cd45e184b6 0x103628b840c8a1b) (w 0x208220bc18b082d 0x238228bc5bb0cfa 0x2e6e441887f1472 0x37065ef80251b81))) (q (q (w 0x2ba47b4c1091061 0x16f444e4fd19eda 0x26843db8ba09faf 0x3f9631288209743) (w 0x39b276dcedb1089 0x188426084bd050e 0x41de08288069fe7 0x209a83cc1091071)) (q (w 0x202283dc86909a6 0x357c7594ac5958a 0x3aea53fca7f0a76 0x3f444484d5f845e) (w 0x4244474fd19eda 0x1224435507d905e 0x13647d9486790ce 0x209a7d9c67d0cf2)))))))) (q (q (q (q (q (q (q (w 0x41fe43b886b15ba 0x253c1778b871ae9 0x107c5794b878e1a 0x2c8452c8af2a103) (w 0x2f0c33c50838852 0x421e1c2805ca10b 0x377482d81e91699 0x10a425e4b4d99b2)) (q (w 0x422608282eea0b7 0x2f52618cc31066d 0x40a4427508b8902 0x3b0a814c8771072) (w 0x318419b4ec386b2 0x1fcc0378daca11b 0x2caa847c869104e 0x10a47f99091952a))) (q (q (w 0x246e48d88469fe7 0x21d25f7cbef0691 0x30a42ab509390ce 0x20643d8853f01b2) (w 0x12044038809103a 0x3bac4b488409853 0x425e0848e70a12b 0x3092847d08f1079)) (q (w 0x30962168d17050e 0x69a4c7c0ed131d 0x426605880ad00c6 0x40ea0f3c1e703a1) (w 0x115c30f509b8636 0x294428582cd213b 0x42866c589aea13f 0x3662851c8ef1e2e)))) (q (q (q (w 0x33ba852c3a31766 0x105c45450a78256 0x105e422882f111e 0x40ea6ffc34f1bfd) (w 0x1bb419250a98632 0x42ae7f388088ddb 0x42b64328fe710f5 0x130c20384c70ef5)) (q (w 0x21c68a477b898a 0x204468b8008a15f 0x2b6a858c4810912 0x426c7d250b38746) (w 0x284c0f380aca16b 0x122423c881083cf 0x281452490b78902 0x42d685a881a9493))) (q (q (w 0x40de06c90371011 0x202440688cd1025 0x2e5440450b981b2 0x107c30f50bb81b2) (w 0x42fe0c8883ea17b 0x2112860c4f10981 0x65c40350c38322 0x27604e89aea18b)) (q (w 0x20da863c2930365 0xa1c65d50c989e2 0x23bc84584b09977 0x364845c90f0ed2) (w 0x1f944e250cb972a 0xccc2258eae8fcb 0xcfc4ef4eaf886e 0x2c9c07c80e301ba))))) (q (q (q (q (w 0x433e56f8820a19b 0x428a67cc05b19f1 0x18946be865d0ae2 0x239c38c87e311a6) (w 0x434e3e08914a1a3 0x43365cb90cd107d 0x435643f8fa91089 0x14fc2d284ab1ad5)) (q (w 0x417445e901b115a 0x2b7c56c879b10ee 0x44c40444ab91de 0x435e85d880d2037) (w 0x37cc1f550d981e2 0x206481f853f0402 0x2024406891500d6 0x1e6c48789810636))) (q (q (w 0x37ce40b881d15b2 0x37ca85cc0f12171 0x32c482a4df3862e 0x20d645e88351963) (w 0x43347568cb1082d 0xc6c67e883501f2 0x131c26484cf0996 0x243c56f88ef0eb6)) (q (w 0x2044244854b0072 0x20d67578a46882f 0x152c0038cfd21b2 0x42d418b8df3082e) (w 0x32c616f8fbe882f 0x2604402809d2065 0x2764878adf11e2 0x21b4452824b1231)))) (q (q (q (w 0x302c1a38013080a 0x12a419787490ec6 0x2044235846906d2 0xe2c81a83e2868f) (w 0x302e86988468e93 0x1a443de86370d99 0x18de74b80e301ba 0x1ef645a82f3109d)) (q (w 0x260431b8f6d1815 0x1f8c4698adf121e 0x122447784cb0992 0xbcc42246378636) (w 0x99c31b886d114a 0x132c1a3831b1e86 0x1aa447788f10992 0x12243a1875b0dee))) (q (q (w 0x17a4408890f0dae 0x15243028039000e 0xe2439690a085e7 0x239c38c8d7d1556) (w 0xe265548818868f 0xcda31bc2671ed9 0x79c1694c0b9692 0x99c031806b1c7a)) (q (w 0x1ef441c809d2066 0x1aa448789810a92 0x23bc2678adf0dae 0xb4c31b902a813b) (w 0x284c0d981eb04ba 0x37d42fd86010bbe 0x203404e8f931816 0x26042a490b521ae)))))) (q (q (q (q (q (w 0x1d24432409d921e 0xd1c43b8c0b1a66 0xce4487874310de 0x3f9c05c902283cf) (w 0x26043de884f2066 0x18de36b86a9121e 0xd1c8458113108d 0x34cc6054347899a)) (q (w 0x2aa4089883f0e93 0x177c73547bda116 0x34cc60386011e2a 0x148c7258c0b1bea) (w 0x243c3a189810f7a 0x2064240847d0672 0x79c1a386371f26 0x42e485b847d080e))) (q (q (w 0x274240848d091e 0x243c4c0831b1b76 0xc5c20b82f30a92 0x16340d9409da16a) (w 0x19646c5832683cf 0x26141da867b0e5a 0x1c642668d7d1556 0x123c24688e70fa2)) (q (w 0x42e485b840705e7 0x1224408890f1302 0xd1e410831715be 0x131c3d78abb1265) (w 0x105e3f188ef11a6 0x1ef61d38cf90b69 0x42e423e8c0706c6 0x260424084891022)))) (q (q (q (w 0xd1c2e8890f082e 0x27618b809d216a 0x409c866838f107d 0x22121a3c411172e) (w 0xd1e1a3884b1f52 0x1ac07c89151095 0x22165af83eb0672 0x2044442834721a9)) (q (w 0x1ac48a8808868f 0xb54193488587d6 0x18041218a1305a6 0x33c2108c0b1bea) (w 0x435c4428835148e 0xc6c50f83b1068e 0x14b426384c90996 0x1ddc38c90b50956))) (q (q (w 0x1da43ad898111ce 0xc5c04e880d121e 0x211c4f58ba0868f 0x133484581131096) (w 0x422a31bcad90c6e 0x10840044835a036 0x20d42638a1f066e 0x20d467b903e906b)) (q (w 0x42dc203831b0c6e 0x123424788112172 0x20341a384810912 0x27485a890f1302) (w 0x1f045b24347862e 0xd042a9883f1e52 0x1e4c5f6890f1302 0xce4197872f16be))))) (q (q (q (q (w 0x119c19883670cba 0x18742038c0b0c46 0x24143862116ae 0x17a4408831b1042) (w 0x132c3028549216a 0x2b7c3bb852d0992 0x239c3e3890f0eb6 0x2caa197c09d068e)) (q (w 0x2a7a2a9c009085a 0x435c2a98c0b11b6 0x42d4197831b1b76 0xc5c1a38549013a) (w 0xcbe1a3809d2162 0x362c350806b2011 0xb7c1f6872f0e5a 0xce41b48ead05ba))) (q (q (w 0x22f443b80f9173a 0x1d6c37b84c90996 0x1b5c47788f115be 0x19322a9c489121e) (w 0x18de82a8a11044a 0x12d443b8113109d 0xc6c56d83851556 0x1da485c90b7080e)) (q (w 0x154c408890f1302 0x18dc867854b0c6e 0xcbc18b809d0a96 0x12248674553a16a) (w 0x42d44088489082e 0x154c0048c25065e 0x164a04ec09d0a42 0x2d7c1f38331078e)))) (q (q (q (w 0x27604e8812865f 0x35f43e9848f1f09 0x239c38c90d1135e 0x428c3a68fec8aa7) (w 0x26bc26a8d7d1b16 0x1c6424488f111de 0x1936487875b11ce 0x1f06508822520a9)) (q (w 0x207241ac6850bfd 0x154e41088170aa6 0x22b41928d7d1f09 0x263c74084c49097) (w 0x221624084891022 0x205c40e8a6b1031 0x284e4dc81d0917b 0x22f2535c2a11b29))) (q (q (w 0x1ee404e88ef098e 0x18dc56c879b0fc6 0xc5c85a85530a96 0x42dc27890369577) (w 0x195c6534b978982 0x207440c8c290a7e 0x243c4c0880d102e 0x25ea32bc7e30f1a)) (q (w 0xc92612c6011bea 0x40dc6128c298486 0x204418d88bd09e2 0x1ee43cd8abb0912) (w 0x1f8c56c87191302 0x42d431b88e7121e 0x2742a983170a96 0x20441a0884a8aa7))))))) (q (q (q (q (q (q (w 0x264c3268eac9097 0x129c487875b08ce 0x10bc21488110912 0x181426084c3080e) (w 0x2caa326c09d0aa6 0x3c481b854909d6 0x20442148479110a 0x243c24084891302)) (q (w 0x2742a9831711de 0x28ba326c64d098e 0x177c0d989af0b1a 0x284c16987170d0e) (w 0x36455a8b9d05aa 0x243c3ad881108d2 0x3e4c26084070852 0x122420b80090a92))) (q (q (w 0x130421784291022 0x42d404e85530c9a 0x11e40788b96882f 0x120424488110852) (w 0x131c48788ef1302 0x154c3268317082e 0x42e44084417813a 0x22622a9c489216e)) (q (w 0x12ac447889521a2 0xccc19a87a88957 0x12ac2a980cd086e 0x42d418b890f1302) (w 0x2b7441844ab882e 0x41fc6b5820120ba 0x3fc095858d8a42 0x24093858c8c9b)))) (q (q (q (w 0x163668480ff0c9a 0x42ec85b84070cad 0x4ac244881101fe 0xb5428946578262) (w 0x263c32b8008910b 0x163424084891022 0x12ae20b84ab1a12 0x12ac2a58a09082d)) (q (w 0x195e10b89228b1b 0x163452490cf1025 0x3ddc814458d882e 0x6ac2e58fb3109e) (w 0xc8c10b829505be 0xeec6b589af15d2 0x41fc38c87d11302 0x239c48788ef11e2))) (q (q (w 0x4bc09385970a42 0x282407f8009016a 0x263c00448958a96 0x225424084891022) (w 0x12ac18b858d1412 0x152c20b90b50bd2 0x163650480088957 0x21fa3c5c78b1bc1)) (q (w 0xd1c40948958716 0x42d4255854b0c6e 0x401c4d74347862e 0xda42ef83130e5a) (w 0x10e423386870d16 0x12f46278407144a 0x204400480590256 0xeec487875b098e))))) (q (q (q (q (w 0x42d420b88ef11e2 0x22f618b84ab068e 0x248e16a8a1305a5 0x22f406280cb173a) (w 0x180245ed0b5082e 0x42ec4c9cdf51f92 0x2ac420e833701fe 0x289650f813d1a6e)) (q (w 0x1a2c524c2a30625 0x177c61182d308aa 0x49c4c78bf71426 0x289406580c5019a) (w 0x148420b88ef098e 0x12ac1a388bd062e 0x264c19b48bda16a 0x11e425c841d143e))) (q (q (w 0x1224408813d2176 0x105c07f88bd0902 0x18dc2558347216a 0x42d42a584ab062e) (w 0x32c0668620868f 0x4fc567903e8957 0x105c36b89030636 0xd1c20b84ab062e)) (q (w 0x341c20b413f8a92 0x193400448bd827e 0x391c75f464d8912 0x2e7416a82d30e2e) (w 0x12f4203846901b2 0x284c00480590256 0x1f8c4778759098e 0x19342a48f930912)))) (q (q (q (w 0xd1c09f88bd1022 0x201a326d0b5082e 0x3bdc30182432032 0x12f47f9897b0cfe) (w 0x112400480590256 0x19342148ed5027a 0x152409f84ab216a 0x23b209ec417068e)) (q (w 0x212c62c413f9246 0x131c82284bd2026 0x1b5c47787590e46 0x345440884890fc6) (w 0x10a484f84bc8893 0x16d42e885d30892 0x16402880570256 0x42d420b85210012))) (q (q (w 0x16604e8347027a 0x187c85b8623027d 0x16406580c5019a 0x1661a38417216a) (w 0x20fa04ec1990fd5 0x39ec09ec8471ce2 0x426c02c413f9082 0xd1e54a850080b3)) (q (w 0x408220bc059103d 0x99c7464449882a 0x1c5e0768ef48c9b 0x297a425ccc11d7d) (w 0x257c5e648bd872e 0x264e51b88109247 0xe5c5784a138636 0x292c6e98337144b)))))) (q (q (q (q (q (w 0x28de0a38a1301e6 0x51a55dca590a65 0x147c4074b9794b2 0x28de51b851f9012) (w 0x22c47738e011001 0xc6c51b480190e6 0x8fc0398e5290e7 0x1c6446e8b9b0cc2)) (q (w 0x28f4193871d11a6 0x16d47c382109163 0x202428c8812946f 0x21ce18d88730a33) (w 0x146e9843714b5 0x30960028dc09737 0x316619885d7168d 0x18642b381f305a5))) (q (q (w 0x5e42994d079bba 0x34ce43980089a13 0xfb269bc6412179 0x2be45954d9580aa) (w 0x361e6c381a49b83 0x18826f0c9a3028d 0x51a6f9c287085a 0x393c5224e3d9a12)) (q (w 0x2e5a522c3971496 0x291c5228d9909c6 0x34cc076842b131e 0x14644c98873028e) (w 0xe9456784c2948b 0x295419b4a4b948a 0x138c52283a51326 0x29160a38a4b09c2)))) (q (q (q (w 0x147a525c39f0979 0x34f2522c519148a 0xf1c6274b97825e 0x355c4544d33866a) (w 0xc6c5224d3d915a 0x124c24b8c0a948b 0x51c6f08d578932 0xe7c09a84c29c8f)) (q (w 0x34560478d149c9f 0x15340048aa31721 0x29c18d8ec29723 0x2e4447c8539142e) (w 0x296468983971a4a 0x1546a18499092e 0x51c4ad835907da 0x147c5098a4510e6))) (q (q (w 0x11bc2a688f890e7 0x292c55848f98852 0x21ce18d88729427 0x291655883a90979) (w 0x2962525c0d90575 0x21cc4054b91872e 0x12f423783e69d03 0x14cc28f81471722)) (q (w 0x17fa28fc993028e 0x37c45ae83c71a8e 0x14624c9c95b1bba 0xe6452c45198a3e) (w 0x164c2e98a588a3f 0x14cc24b851f12b6 0x15344c98b4c9d1b 0x3a5e6ab81469327))))) (q (q (q (q (w 0x2efa756c1851705 0xf1c7564bbf9b32 0x11bc6e04ead92b6 0x3ab42a48e97065e) (w 0x2964249848115f2 0x7326e0c1470a72 0x159c1c189b9003a 0x5e428c4ead8b02)) (q (w 0xa9c0f882e68a33 0x2d72757c6730cd6 0x14625aec95b078a 0x4bc6ed4bc5978a) (w 0x11bc5e2839f0012 0x14644398dcf08e6 0xe7e0a38a590a9a 0x1bc2239c1770a31))) (q (q (w 0x6840c2880120ea 0x21d445981470a32 0x3a044fc8b830de3 0x11cc2618319078e) (w 0xe7c1af8569036a 0x146429c81850902 0xe7e0a38a590a9a 0x22aa400ce0110a1)) (q (w 0x11cc2614bc59a7a 0x217440087f09c03 0x14640d0818510e6 0x1e147004801828e) (w 0x296450f8539073e 0x1cc400439f828e 0x68443988530fe2 0x25aa400c1470a32)))) (q (q (q (w 0x61469e89651ca6 0x38060a385190342 0x380445589651005 0x51c28c81a1030a) (w 0x23e42398dda9c03 0x6140df88b091f3 0x22c60a385190342 0x2f144588ef30de1)) (q (w 0x614439880113f2 0x120428c88f90632 0x614765896a8de3 0x5dc1e384c29003) (w 0x296428c86f117ee 0x265c25f46f1828e 0x3ac077847102e6 0x51c52c85190de2))) (q (q (w 0x5ce0a38539073e 0x5cc21484731b7d 0x24920b9c1470a72 0x5cc53a439f837e) (w 0x12fe0c987ea82e7 0x14640bb8e2714b1 0x5cc0a38539028e 0x24920b9c17914ea)) (q (w 0x14cc0a3417784d6 0x51c53381730de3 0x22c6533853282e7 0x1bc60a38a670de1) (w 0x2ac20b9c17314e9 0x2a1247cc3350846 0x3f3c191417382e6 0x265e439818512d7)))))))))) (q (q (q (q (q (q (w 0x14cc4398fcf1b81 0x29d60a3817302f2 0x2f1628c817d1be1 0x36fe42f839f114d) (w 0x223c4528a8d105d 0x18741338dbf1702 0x25fc46986610c46 0x1c6438d871d0e02)) (q (w 0x2f142a48a3d064e 0x614240817314ea 0x14e47e781a1033e 0x51c0bc85330a32) (w 0x36aa53ac82110e6 0x265c38c870d0632 0x146429c819f14ea 0xfa253ac14702f2))) (q (q (w 0xf1c216846f12ce 0x296428c8b470c36 0x14cc29c8bc50a92 0x198440f4967828e) (w 0x1c7446989670c46 0x2f1474b8a3d064e 0x6140d08fcf14ea 0x5e429985390902)) (q (w 0x5cc28c8873028e 0x1ac7008e8092cf 0x259c0b9878507d6 0x1e1624088731f9e) (w 0x34f43c28b811001 0x5e429984811326 0x21cc0a381851f9e 0x14e23c2c96702e6)))) (q (q (q (w 0x51c3c2880182f2 0x16ec4c985928f0b 0x1c6c45c897f0cfa 0x200c4fc89970652) (w 0x67c0d088371d9a 0x259c0b98519028e 0x22fc4398861112e 0x51c40087851166)) (q (w 0x1c643c583e88653 0x6fc4b289c500d6 0x2fda3c2c87310be 0x229c29f8785078e) (w 0x61445b88af0ffe 0x51c28c85390342 0x1cb402f81aa8f0b 0x15d42bb89e50c52))) (q (q (w 0x198c41787fb1152 0x1c744698661141e 0x206451e83270e36 0x391c7e78785103e) (w 0x67c0d089930766 0x14e42408a59030a 0x21cc0a3895d1bc2 0xca44b381730a32)) (q (w 0xca60758d2a80bf 0x200225fc4bf100d 0x147c28c83eb02fa 0x17c71e814702e6) (w 0xfa228fc6f100bf 0x12f4261846f02ea 0x2e443e585390a32 0x147c02f8173028e))))) (q (q (q (q (w 0xec20b9ca8900bf 0x11cc260451f8006 0x38f402f84a30896 0x51c0b98a670a72) (w 0x130c0ba83ea80bf 0x3fac17841738a32 0x11ce1008fdb02eb 0x17c0a384971a11)) (q (w 0x18a612c86928aef 0x2a12378c131186d 0x8ac03445778aee 0x3a223c2c0ab0162) (w 0x5f41f6478b82fa 0x17c0bc853306ee 0x17e0a385190aee 0x17e02f8801028d))) (q (q (w 0x2a1228cc1c313c1 0x51c02f817915f2 0x1f2e6f189608aef 0x2a22439c35b18e1) (w 0x17c0a3817915f2 0x2a74536861c9153 0x22f40b948b78cde 0x15dc45481790a66)) (q (w 0xf9a02fc05f028e 0x3d0442f41738b4e 0x324a0bcc8530fe2 0x6fc37645778afe) (w 0x15940f18e088ddb 0x2002454ca690afe 0x23e202fc14700be 0x151c6e2414794ce)))) (q (q (q (w 0x7e453b480195e6 0x41e444c496583fe 0xeae1e283aa92cf 0x11f24c9d0711121) (w 0x206a012c0250042 0x1c72f4997849a 0x1b3c03887f6938b 0x211a4f2c05f1fce)) (q (w 0x283e420883f1552 0x279602f89e52159 0x29a602f81130961 0x283a536c8cd0d7e) (w 0x11dc06c840713ca 0x2adc6c283791bea 0x14ec26381850346 0x21645bf88a093cb))) (q (q (w 0xc94390893b1c52 0x1c5438d4a7580be 0x3f3c53a83230486 0x29d602f890e8e2b) (w 0x2294542c08112ed 0x2a2602f884710ba 0x2272546d0bf10f9 0x40ec40a4b818322)) (q (w 0x30de0cc87fc978b 0x211a638c1911081 0x28fc40d4d099702 0x3bac7884d2b8fa2) (w 0x3c4269ec05f0716 0xe2c6d5c05f0212 0x239c3e88a3e9b7f 0x2fac3ec4dc180be)))))) (q (q (q (q (q (w 0x17c449899307ee 0x264e02f88ee8fb3 0x2fae02f8fe91db1 0x151c1e58a950a11) (w 0x37546e24de19882 0x2aa456c84070f36 0x17c174838b0402 0x38060848bea9bab)) (q (w 0x375618d8dd51062 0x8046d58fdb0fd9 0x131c6ea4dab8716 0x1c8c73083229bab) (w 0xc6c42b86d705b6 0x375602f8dd5112e 0x1ff46ba87611c09 0x1d8602f8dab1062))) (q (q (w 0x3f6a6d5c2011b7d 0x382644887f70402 0x68457984070ec2 0x375429d8b89030a) (w 0x39644078329098e 0x41741c58f108ec3 0x1d8445a889912ce 0x17c174880f098e)) (q (w 0x162c65a47619502 0x32042c985b50bfe 0x14240d08afd078a 0x3784579844d0a76) (w 0x1d8454089679cb2 0x37567758bea8ec3 0x375269ec2011a79 0x27d2714c761098e)))) (q (q (q (w 0x25a404089c312ae 0x2244415818900be 0x1d844078e291082 0x131c69e88b49c53) (w 0x1d844078e291132 0x6cc171831c9c53 0x162c30982230cde 0x164c2d785b50bfe)) (q (w 0x142457e83c51902 0x38a46f08af3089a 0x38a63b082e91cb2 0x2faa4f2c2e913c9) (w 0x20242638e3d8226 0x2e12729c8131c8f 0x32cc3294b8592da 0xc7412f82cd035e))) (q (q (w 0x3a4460386010baa 0x29a42038a9f08ee 0x44c5a986c71342 0x394c44c884f100a) (w 0x301417484c7101e 0x14ec0d1818509ea 0x38a43b089e51b0a 0x1d8602f89ae8ca7)) (q (w 0x17947728bb51e25 0x14024d7c5ff0796 0x25224f2c3310666 0x188c2ff867b0486) (w 0x152428088b70796 0x1c5423c8b89089a 0x674263831b02f6 0x3eba38ac6530a0a))))) (q (q (q (q (w 0x17fc3fe85bb1482 0x38243b082430496 0x2ddc2574949898e 0xe2c1008c870b4a) (w 0x17c3cc894f0e1a 0xca44f289ae9483 0x2dde1218760935f 0x203c3298949135e)) (q (w 0x6644c147158e2a 0xb54311866f1fba 0x1c643e883210cf6 0x2ed661b889c9293) (w 0x29043e88b9f1291 0x3f3a4a4c4c7176a 0x19ec16a86230cde 0x2e7e38c87d10642))) (q (q (w 0x90c5cf8a411031 0x131c18d8949135e 0x1c540c2880f0ca6 0x18fc58a47159026) (w 0x26be2038aa89293 0x200204ec09d1029 0x239c5cf48018652 0x14041e585ff0486)) (q (w 0x131c18d8801089a 0x1c5432989e505d2 0x26bc579471580be 0x1c5441048019112) (w 0x2e7e61485fe8e2b 0x391a5dac6bf1ce1 0x25fc62d4c378e2a 0x17c56c88ef0a26)))) (q (q (q (w 0x90c1008f5498b7 0x6fc37982409c13 0x31c444646f380be 0x151c1e583469c53) (w 0x1c345c243479882 0x2d4a5c2c7190e36 0x251602f83f9128a 0x144c4bf82d5166d)) (q (w 0x316c44b805f15b2 0x30dc446884118e2 0x194e3298715098e 0x1c560898d5b14d1) (w 0x164a59bc53d2121 0x30de2808b538796 0x20826adc58b1965 0x3b8419146538ca6))) (q (w 0x391e02f86d70e46 0x37044234e539cc2 0x194c2638e531092 0x1aae02f86aa9ca7) (w 0x394a740c18d0fd5 0x317271ec4c71c7a 0x729cd8506ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173083187703512645638),(6,145141507874825),(18,118761685377159),(23,12987016787981905813536),(44,74961887142613322434355294),(47,95),(65,23575160368203281872273414),(74,113260302041231),(75,117659959279767),(78,15033565217),(116,9335174030111171870889),(124,12618090910408166268998),(125,117659959222411),(126,9187568539678377894089),(128,1841989291971141638),(129,990912328102273181),(140,17530531315172179787726854),(150,1058466323049701515),(156,981871590655615111),(157,981886983952629915),(158,856725236946700783730016108570),(159,7018337715373481954044633355108378),(162,47189460052425859838996917693020610586),(163,73450877631245545411035336),(174,66497856824778177679360139),(180,240188175866838093827227697166),(185,1067482319538479302),(186,94908720547991817959202858),(187,11437526324480443850790),(188,111230030769542853118722102),(195,34156102417216046910119953),(202,85771571437601),(213,222104838832168),(220,3800263490556664102922),(221,13208413748962376736809),(231,126456253825191),(236,1139544312226996437),(237,891425031574052344718489616454),(243,1085495616791281836),(249,131957033476281),(269,4612122917624391008288),(271,124523971651310819905626141),(272,1049465171377447046),(280,130302598029450),(291,1819516375354712104),(297,224857711607857),(299,10551929453568162258958),(304,131953811923116),(305,16107577488),(306,101717040857261),(322,1099011914909311159),(332,1094503917571096746),(341,134706416558269),(355,1121523866068074712),(360,972895730301067431),(368,4427475312559356477480),(377,309521583406480149955694182432),(380,103915862712458),(404,1094493471136538771),(407,74962293200719308108980422),(419,623995230714383416589069009102),(448,15637487750),(452,1053892896447152207),(455,12765628834200420605963),(457,262466865186226001313681178634),(463,1396182411850997810),(469,1053963823470985419),(479,6308692016),(481,120410617782426),(487,86867257516055),(498,2176950011520534855686),(511,13577312604388663763017),(518,856689267197407851383156326406),(523,9150620989088540139614),(524,34457559077345613054541842),(538,1089992620221554834),(543,921139219441970303187357696050),(546,118211392684167),(548,34759827421229969580310534),(556,56826155070416369027793036),(569,777492238729148988664708333585),(573,972895731106103367),(584,7858853456289592868936),(597,133605830647955),(605,37783396483989687744757812),(607,10470162465),(628,12765561280205473407007),(642,1135030266232520860),(643,106389641527148872540094481),(646,68727262158939),(647,12987070831177098764368),(648,12987052816778924777545),(649,6510018591),(650,7018560508610361091499881717309471),(651,208924122652764),(652,255032272741467601822619418634),(653,4243233078744013463607),(654,26296202859679909463449614),(655,1053962173263995015),(681,5801308951976974709837480283807776),(688,8523418197380820164758),(699,75264524642109967430238414),(710,1058470167649075334),(711,626472924476808986263375249577),(713,1117025214578606280),(731,9335174031210683580598),(741,33853944816841031007174696),(742,37480722275694266527842348),(749,1058458625931436205),(752,1121528812594897041),(753,9335151511563211866284),(759,36574175444404037701009440),(760,111225787599529900205940815),(766,9335137998015349260457),(775,111833718681875605451677746),(779,9187573052623585460403),(788,4612194984015327526929),(794,36272091640024608841080881),(795,76473708765689471985008826),(796,136905372541104),(805,1139545409590984885),(806,133605830058035),(807,9150688575523980214422),(808,1135041812513841332),(809,5111768931825248716213776148971579),(811,282266651374322594358569009170),(824,1121523865061097589),(827,63145469517485573163278127267844948048),(833,127008760782983),(839,3473502),(840,213856219643910),(841,4612194984015327526960),(842,216055242899462),(843,218254266155014),(844,213308745809960),(845,34456525915544702910005266),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,3023169),(851,27504833454818269948256270),(852,3547451),(853,37783101309053563839332431),(855,3350797),(856,23575160390722379587903498),(857,3514641),(858,3547409),(859,1139547611365474472),(860,3186971),(861,25087350714439489479065606),(862,3318043),(863,2842911),(864,3416349),(865,3514653),(866,3383583),(870,213310893555784),(871,423355959239426062),(872,3318049),(873,2535578531972398459317549885915176),(874,216057524879400),(875,3539038),(876,990912328437547147),(877,3187043),(878,990912324880752787),(879,30829600882747125929402374),(881,3186987),(882,3219755),(883,32038674240282247750041606),(884,3350827),(885,3187015),(886,463901001410494496),(887,1035941176207327271),(888,1058466873409265803),(889,56628540162062),(891,3547439),(892,3186995),(895,3350835),(896,3383607),(897,5050894460773731803735194545209366),(898,932353985121222790),(900,3547447),(901,8633787858466026315806),(902,3383611),(903,9298167940976341516444),(904,486447588594638874),(905,1927573078255288335),(906,3394610782212584718367),(907,8966104026351018393747),(913,3547457),(914,3219805),(915,195168951697480),(916,218258695880776),(917,3285347),(918,222656742391880),(919,224306009833544),(920,3285329),(923,32039633637626512138633243),(925,3318091),(926,32039854976035745423245318),(927,3023183),(928,3481935),(929,3514703),(932,5132063720829772909830683879964879),(934,3318099),(935,3187027),(936,3318109),(937,186368428949510),(938,19109802627395240610011181250073182240),(940,3449175),(941,3514711),(943,13577312604388730871887),(944,393248),(945,27506272503542194532073478),(948,3514715),(951,10551929453568162258970),(952,37480131907821365445066780),(953,1824024375511933004),(954,13893189703),(957,4442347877522810263375779480207382),(958,4169450602750603288608),(959,27506272499040244306853919),(961,100949254004974105169363023),(962,61661120461090940959932552),(965,1058466322848161951),(966,3449191),(967,3481959),(972,3383659),(973,3416427),(974,32342381650910976496230442),(978,33853944816845430664527916),(979,37480832969660159670714408),(980,76171477306278366437540040),(982,113809588076679),(983,1139544862318485724),(984,86441664356061815668711446),(985,1085494518957400233),(987,3416435),(988,3449203),(989,287236849347507371761057022026),(990,129758144356491),(992,9335137998015013822650),(993,91284894117785883143143462),(994,7708172398800109287982643586490397),(996,299616552193190518950048956448),(997,73450766923757856256327884),(998,837771247530205330),(999,132505983885488),(1001,563016481593081948),(1002,36573880323514957748928556),(1004,4868357726705855751631457938505807),(1006,508960090381549647),(1007,127007485706375),(1008,563013732344250460),(1009,3440734),(1010,51680804864017),(1011,4243215057748501389391),(1012,508966136889868320),(1024,41875347356288774215715341811900448859),(1050,1139543211708489904),(1061,9335151500564874297500),(1066,9150593984536427307062),(1075,8265105217604838694970),(1081,972895730904850567),(1090,12415934495),(1093,8043744286519219970071),(1098,8486430074260350001227),(1108,1121528813870399670),(1112,123709756735688),(1115,9187577560622266253494),(1118,9187491979034602627275),(1120,1008885488952279089),(1121,12322934001327489499206),(1122,1360113478563782673),(1123,2629919),(1124,9150621011627119288416),(1125,1612416766616289350),(1126,10551947470165694996502),(1127,708176663915671796788658708502),(1128,28411823012470417455759374),(1129,3449209),(1130,3088705),(1131,8264979067335235330075),(1132,1094503917638443206),(1133,1094492921112117382),(1134,3383599),(1135,1585320401054597151),(1136,13872496542763753201752),(1137,83022926962826),(1138,2892063),(1139,3383390),(1140,3088695),(1141,102266125508755),(1142,544999332895195192),(1143,436900847076180000),(1144,436900846807679008),(1145,4243233078744483151910),(1146,4464634545523806421080),(1147,1058466873409683663),(1148,8966171583096624423118),(1149,118761685901447),(1150,932356736584663174),(1151,111834973357709642949214290),(1152,508963938806390801),(1153,3547423),(1154,111526358554691710335696904),(1155,1360143716006101034),(1156,9039999100585275711690),(1157,8744526868602383892494),(1158,175929444204576),(1159,3506270),(1160,2482463),(1161,13892698183),(1162,10551947470165694996494),(1163,10551974509357457203214),(1164,1360145915297792014),(1165,91282533294887394091450382),(1166,123155906691105),(1167,111225640025567413313937456),(1168,1094477525801844870),(1169,5132066196407619980652129329676442),(1170,1396182408629731366),(1171,1135043461982617785),(1172,28411527837543640338743310),(1173,837771247731761298),(1174,139104596893867),(1175,2629947),(1176,220455571390504),(1177,139104396075240),(1178,1139547611231568050),(1179,37783211944483109401722912),(1180,1121530463808848073),(1181,3514721),(1182,4169401060405050540064),(1183,1823996883291488266),(1184,2744414),(1185,2744623),(1186,29319845682366284873023505),(1187,3121473),(1188,9187573055923462799541),(1189,120407060603014),(1190,102814874558598),(1191,3383643),(1192,240188780772735502628699062304),(1193,2842939),(1194,3416379),(1195,2580767),(1196,3099395317540793450536),(1197,127008023109834),(1198,139103322218696),(1199,1139531116141191322),(1200,1094495120471548102),(1201,3481903),(1202,2176963526717664985094),(1203,2810224689523265964437254589957076358163325084),(1204,981870484633411611),(1205,175938504933408),(1206,172635338530842),(1207,1292563883072208918),(1208,139103322202272),(1209,2810143),(1210,232749654376493142173167042574),(1211,463922442357047310),(1212,1302586),(1213,139103053766856),(1214,2892119),(1215,3416445),(1216,3514655),(1217,1117015865104793657),(1218,436900847076114464),(1219,1139547611231617208),(1220,8523413693780991590534),(1221,194067023839246),(1222,3579091739248066691104),(1223,986407080079843475),(1224,98416693690502),(1225,53332488683552),(1226,1139547611231699122),(1227,1966129),(1228,1094504467595583658),(1229,26390829465614),(1230,3383631),(1231,2892111),(1232,3416411),(1233,139103322177736),(1234,1139547611231748312),(1235,2744607),(1236,139104395829424),(1237,8301989710103177642144),(1238,990912328639307915),(1239,950318351422021711),(1240,13208413754460270542886),(1241,8634085096041432768608),(1242,28411527819529241829228558),(1243,972895731307430035),(1244,16174620839),(1245,8486340030308973068315),(1246,132505715417264),(1247,3481969),(1248,129206173802669),(1249,172630506692634),(1250,7969961829223346978955),(1251,34456525915544701768908806),(1252,8634062630277010899082),(1253,101716705247376),(1254,1035947773277192231),(1255,1035951071812124711),(1256,3121515),(1257,986406530055766216),(1258,544992735825428536),(1259,716155363141926998),(1260,118208171532426),(1261,98967926169768),(1262,9187582064219141841068),(1263,3099395317538511470598),(1264,1918659564040838266886),(1265,3947837442596651810822),(1266,1135030266232520905),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1273,26391097901070),(1274,708167594684214036332414230542),(1275,13651153631026661179442),(1276,16643465271),(1277,265738769112760346),(1278,1117021362931564587),(1279,12483125291),(1280,129204025663563),(1281,120410415939723),(1282,85222285721734),(1283,1612345298024710199),(1284,129207784136843),(1285,129207784038539),(1286,1441218404903419936),(1287,70730204155700334916419614),(1288,1139543212648317098),(1289,8634067138824709456011),(1290,1139531116342493384),(1291,72846414748459278966317232),(1292,139100906021032),(1293,3481963),(1294,139104060407989),(1295,9335169527061703000269),(1296,1414193508872806426),(1297,1630362445917274171),(1298,120410416455815),(1299,51681006338090),(1300,132506990731465),(1301,1396172513092231218),(1302,1630433364417462346),(1303,16175136817),(1304,1080977169931051089),(1305,186372858675272),(1306,1139543212782157992),(1307,8707921659766498533514),(1308,9298248997517256466510),(1309,1058466323049865370),(1310,16107307057),(1311,1711436585461702748),(1312,124830556474766028901572667),(1313,9298276039463032750258),(1314,8117553796213143863435),(1315,8486470663288824971398),(1316,851282596570955932),(1317,1396198901371297842),(1318,100061396852759),(1319,1094495120404332698),(1320,995413729243398294),(1321,1044962121572728967),(1322,118211393175753),(1323,1121520016971890888),(1324,123709622509772),(1325,968389382498336903),(1326,123709823377565),(1327,136904298930380),(1328,119311240364231),(1329,121510196510920),(1330,9298280542513307254996),(1331,123709890977992),(1332,12765561280206010277919),(1333,139102986346675),(1334,27808651527885493341773846),(1335,9187577558973267247304),(1336,1914089222441615402),(1337,9335151511563212128460),(1338,428),(1339,17833685210871661313736710),(1340,1135043461982617789),(1341,7969961798984629567622),(1342,1042418959786412277014991396902),(1343,74962034905763282190721184),(1344,123709554942109),(1345,136905573728361),(1346,3800452660983541137439),(1347,139104060383445),(1348,70730646769471713828266032),(1349,15435489319),(1350,1008919576832491553),(1351,963886330949066886),(1352,1094495120471548054),(1353,1139539913039519898),(1354,133605831188693),(1355,1094498968963555482),(1356,129207314800838),(1357,1121530462063894697),(1358,136905573990569),(1359,118211594494102),(1360,8154384215269987958920),(1361,118209782145162),(1362,4612231017210527285304),(1363,423388948615282714),(1364,481935743771099215),(1365,563003285842837578),(1366,27506161805062804009533446),(1367,1121520016703504534),(1368,8634067138824709456076),(1369,130304812941480),(1370,9335146996416430424203),(1371,1135039612953886941),(1372,7505387856700126030729720984199195),(1373,123709823836364),(1374,13356005721448725102666),(1375,7342596867239527432332),(1376,136905372786864),(1377,104576031414278396255133725),(1378,86871888756769),(1379,7379490355387953193100),(1380,1040449725517127830),(1381,12765709902292852490266),(1382,932353985725317264),(1383,13892804747),(1384,32039412254177976394047494),(1385,1139539913509396685),(1386,1139539913509298381),(1387,12987052816778052313120),(1388,3407966),(1389,1058470170803519626),(1390,4612122919274195189789),(1391,563003285842886688),(1392,226507784880236),(1393,563009333223686192),(1394,76171292834334579537576138),(1395,6863008549520195027115),(1396,51681006338074),(1397,423370803921633306),(1398,423369154989801494),(1399,118761685926023),(1400,13893189767),(1401,8486475169637500305608),(1402,1035945575932575944),(1403,1657386792527863887),(1404,136904298954967),(1405,1035948325181448397),(1406,130307229155533),(1407,136901614297260),(1408,13208413754460270772294),(1409,129207784259659),(1410,1121523315976634537),(1411,9187577560622870356153),(1412,1121523315976364201),(1413,1121529913046130869),(1414,73450914556265487358607560),(1415,8560329705974331457736),(1416,1040455772629557383),(1417,9187577560622870315190),(1418,1121530463808970968),(1419,113812742398087),(1420,1139547611231781084),(1421,129758143275051),(1422,1058472370632253645),(1423,8671005660219757420744),(1424,1058469622188753101),(1425,208923651973212),(1426,1121529911972389045),(1427,12618090910408166268950),(1428,896342341883292443312474710090),(1429,9298276039463033012434),(1430,37480722275689318188646449),(1431,36272091640008665385730100),(1432,75264118786712700272099528),(1433,1121528814004240556),(1434,27506272503543844001349638),(1435,9298276039462697451619),(1436,981897982156300423),(1437,11437373169657520209951),(1438,69521536631065378811396296),(1439,8707921672962785788108),(1440,1139544312227045589),(1441,132503232192657),(1442,15101239456),(1443,1139544861982859464),(1444,9335169526511208865992),(1445,98416425255046),(1446,74962330121229603585056975),(1447,7969961829223145488518),(1448,136905372827879),(1449,9150670554528803823816),(1450,1013423729370775712),(1451,133605831123122),(1452,43432857034774),(1453,23879015370781403396653070),(1454,8634116679520659103951),(1455,1053962173465329862),(1456,1135039612953886924),(1457,1842020078430904330),(1458,123623216985036756824997898),(1459,26297235985448724523532298),(1460,508963937866612768),(1461,2842718),(1462,104576695564619044209549341),(1463,128651249983597),(1464,119861331779735),(1465,9003105606939157643476),(1466,1117012018962473160),(1467,1450016),(1468,4206335084793312657414),(1469,123709823361169),(1470,123708816728209),(1471,544987235649716256),(1472,1053965465220816927),(1473,8892393559566422835232),(1474,794830952076865132583604150298),(1475,8377239354493023094520142769659930),(1476,9298280541963685781725),(1477,8892398124191428870176),(1478,9187564043219535364128),(1479,1121520016971981005),(1480,8302021240799134081227),(1481,1040449725516931207),(1482,423355959239458838),(1483,990912328840241299),(1484,29058596896),(1485,8929206034605582499975),(1486,6308692000),(1487,175938035613728),(1488,8458074324795659913752771180585042),(1489,492728548786953075409384194062),(1490,579425459663930110101102878920),(1491,70730646931632093518201032),(1492,19260702752),(1493,14020088509200773832755),(1494,37783396492986987569217565),(1495,1139544860908806301),(1496,4746623636263194523599775981625358),(1497,9298240006267967611082),(1498,10588913034053053702170),(1499,36271907132035531643879464),(1500,76473450479738995181469900),(1501,33853797224878442478633000),(1502,33853797224871843798024232),(1503,990912328437940362),(1504,129207382008015),(1505,37783101318056363772248104),(1506,15033679905),(1507,4612194984016132948048),(1508,103916265373864),(1509,30830486416546749686562822),(1510,76473745650166570851860680),(1511,124829708428950043334500394),(1512,9335174027361318961352),(1513,75264524642109967228846280),(1514,118761685434451),(1515,4169432579003828797472),(1516,9187577545775906193576),(1517,12765709898993713274909),(1518,1139543212648267957),(1519,118211594018951),(1520,16175169641),(1521,1062978719844114637),(1522,7383693401798483610300883088785451),(1523,436899197539975197),(1524,2312434881178916340665532132425746),(1525,8965680620359905665050),(1526,931039717331005828323848421448),(1527,25994783138088232987738118),(1528,139103053611165),(1529,9335137998565105172637),(1530,136354476007629),(1531,9335169527061367455961),(1532,118761685827667),(1533,57495885677360311363502085869878763594),(1534,8929206035155875692742),(1535,1085494518957547718),(1536,1085494518957662409),(1537,1121523315976626377),(1538,8966203116541158547657),(1539,132506990485703),(1540,76171477315286115515269330),(1541,9335169526511208923336),(1542,1094504467595583690),(1543,1139544311555875029),(1544,1044962120432017577),(1545,1044962121573015718),(1546,1139544311555596466),(1547,12322848430735546228806),(1548,6937420966373282454330931436748870),(1549,116009685147786),(1550,134156727894099),(1551,1085496717980950733),(1552,7564079388915934544008),(1553,9150593985088197378198),(1554,8929206034601757237383),(1555,8892371099301170544844),(1556,21476286496),(1557,1630361895557636173),(1558,198465338834984),(1559,716152614832693386),(1560,8523368657785053659340),(1561,8892371093253520957623),(1562,8966104026352293486731),(1563,5111781311225973638434198656811208),(1564,1058466873409495179),(1565,134702188298408),(1566,127008761258150),(1567,1967601729964474732045170133557254),(1568,73450951463264434129682638),(1569,1040450275608019079),(1570,9335137998014275797193),(1571,1139543212648243401),(1572,1396214294534086678),(1573,5132051339918259620950751416254652),(1574,226503153811488),(1575,8929215044004330766538),(1576,8929282601297611768013),(1577,94909679945352030904270907),(1578,175929981542441),(1579,1121529912375042229),(1580,1139544861915750605),(1581,4612231007314787958815),(1582,114859759342613427168968776),(1583,8929264583050610270409),(1584,1135039612953878729),(1585,118761684885527),(1586,120960977158219),(1587,9335137998014946812064),(1588,599233709292125307270466224332),(1589,76473487400253688167121097),(1590,121510733349021),(1591,1040450275608092807),(1592,981871586695659553),(1593,181974812164168),(1594,972895730502123655),(1595,4169401061505434771488),(1596,1044962122311057576),(1597,1139544862318362829),(1598,1121523315238314134),(1599,136901546647641),(1600,132506923630797),(1601,12618090908207934595091),(1602,1085496717980852429),(1603,172630506692658),(1604,136903762043084),(1605,8670987640872774353051),(1606,1121523315976560841),(1607,1040450275608289415),(1608,28723388447),(1609,8560329705974532849870),(1610,9298280542513307295960),(1611,76171514204273961841959128),(1612,9298280542513911234761),(1613,69521389061617488005529800),(1614,1139539913106604205),(1615,1094495670428213395),(1616,1139547610493149365),(1617,1139544860908806325),(1618,1139547609687875765),(1619,522480785271013458),(1620,1612416766616059942),(1621,108208048433055081739894822),(1622,9335174031209408135340),(1623,1139540462862180509),(1624,1441218403963764753),(1625,1121523865061089449),(1626,97318256050320),(1627,1121520016703463627),(1628,9187523510829668040886),(1629,1094498968963309715),(1630,9335174031210750632136),(1631,1085497268139040913),(1632,139104597278893),(1633,130306826453197),(1634,9335174031209609765079),(1635,123159866687693),(1636,5132066197314388150353245138157755),(1637,1121529911972421813),(1638,76473745654669618575777965),(1639,76473745663681218024734920),(1640,9187573052624927908041),(1641,9187573055923731357912),(1642,76473745663680668939780273),(1643,1085497818096500936),(1644,1044962122311327951),(1645,1035947225669820618),(1646,1058466323519676623),(1647,103915392950410),(1648,8929215044004330725581),(1649,1058462474557808840),(1650,886441239347285044121161228386),(1651,9335174029561080512725),(1652,932356186828841099),(1653,932325396946477190),(1654,1139547611365736648),(1655,986399382491603098),(1656,13651153627726985224245),(1657,6937391252185562137352696987500616),(1658,76473708765686172778922184),(1659,8929206035155875651785),(1660,13892935819),(1661,1058470171139195019),(1662,129207784562827),(1663,127007486197961),(1664,1711436585998639196),(1665,8265136760399987286172),(1666,34456489031063754745643026),(1667,330794342172799683370721218246018749218966),(1668,1053965468711075873),(1669,13892698187),(1670,1612398074985767010),(1671,932355637140144266),(1672,100066833784975),(1673,121510599155912),(1674,129206509101195),(1675,1094493471136735379),(1676,1121529913046376658),(1677,1121529913046393045),(1678,1094495119531794579),(1679,129206509478030),(1680,1135039612953886923),(1681,9187564043225576104141),(1682,129206509478086),(1683,9298280541963685560521),(1684,9298280541963685626060),(1685,1855614996261462108),(1686,1121529913046425813),(1687,1139543212648243404),(1688,132506721919145),(1689,8929291605748087439565),(1690,623996742093032377856529334414),(1691,1139544310817661106),(1692,121510196502728),(1693,544759813907237043329574289551),(1694,47758325740864593552072763),(1695,1044962121035997319),(1696,1089990971155439762),(1697,8523368657784717525126),(1698,9150666051479267909830),(1699,100067437764751),(1700,1121530463137489065),(1701,130306021105862),(1702,34155991763780352463994912),(1703,113812943519879),(1704,1121514518809747640),(1705,5903674262249538740366),(1706,12322934001327489499150),(1707,9335137995266167873751),(1708,8966090515553747280019),(1709,1121528812863414441),(1710,8966104026902922125513),(1711,76171182140359338062487722),(1712,9335137988668561154249),(1713,1139547609419415733),(1714,134705007132872),(1715,139104932864160),(1716,1139544312226742453),(1717,51681006272538),(1718,1085495068377907400),(1719,139103322202328),(1720,9335174030110165246157),(1721,37783396502006285545832488),(1722,104575551798932480008347677),(1723,74962367014719950362837190),(1724,972895730904776839),(1725,1842004685268148230),(1726,175929981050912),(1727,14020966716625668972576),(1728,26038665265),(1729,1824007878944710662),(1730,123709890822301),(1731,8302007720650778853520),(1732,13429788193594314203180),(1733,27112407089),(1734,8966158069548157419667),(1735,133605831155925),(1736,1094503917571219669),(1737,981904030141407378),(1738,113813078196363),(1739,34457448261756137867935784),(1740,120960977551507),(1741,9187564045425740357849),(1742,1117027412326662344),(1743,896304296508899468),(1744,1049435480939176076),(1745,129207784546474),(1746,73450914551754191149842636),(1747,1121529913046163637),(1748,132506990387373),(1749,3948017612972643278877),(1750,10551947455322220896270),(1751,1040448076048335047),(1752,76473081472792229632860314),(1753,7637861860511566610566),(1754,118211392708743),(1755,1139531116342476954),(1756,120410416398475),(1757,1094498968695120058),(1758,972895730300936330),(1759,32342160285471893740666909),(1760,68727060914268),(1761,9298244509316563935374),(1762,8966135548799832473746),(1763,130304208887976),(1764,1711436585663029293),(1765,1094498968963571890),(1766,73450582456316567458594962),(1767,1040455772025569414),(1768,175925081907217),(1769,968391031765778567),(1770,73448073415346282103005243),(1771,2176950014819271065606),(1772,1040450824424702118),(1773,986406529988247702),(1774,1040455773166624934),(1775,76473561110659443088392348),(1776,623995230714383414939600142492),(1777,1040449725651321031),(1778,75264561540079722029277330),(1779,164380478373928),(1780,1302582),(1781,1878064824006098994),(1782,51680268075046),(1783,11437499272096421175334),(1784,127008023109774),(1785,1094498968694874259),(1786,128107534688406),(1787,11142297334716589015057),(1788,103916265455784),(1789,1121530462130905270),(1790,1040450275608436886),(1791,76472638732920062094139546),(1792,8965680620359905665053),(1793,1139547611231748280),(1794,21475098641),(1795,9335146996416699236506),(1796,6530629330687978897439),(1797,1121528813870399654),(1798,1414162722278776874),(1799,121509928083598),(1800,127007485845639),(1801,1013429226794713248),(1802,1040450824827379878),(1803,30829600828698431366184966),(1804,1035947225669755014),(1805,9335174031210079281335),(1806,136905372827849),(1807,113260302041103),(1808,126457193234599),(1809,136903762042976),(1810,409871001766641678),(1811,1058469622188712090),(1812,1008926173902356513),(1813,7600896314770914394139),(1814,8855274911783164182555),(1815,8264843959344266731547),(1816,1085496717980573866),(1817,117580801518802893183508495),(1818,76170628652458287556034715),(1819,837756402579759239),(1820,6774919088359350094984720541106190),(1821,202317723697256),(1822,23021416411159683889095878033446935030547052453947),(1823,73450914551752541345202310),(1824,1094503917571063974),(1825,1094503917638443174),(1826,995415378779332754),(1827,16644300832),(1828,1139539913509134509),(1829,12322906976431257542726),(1830,73450730012249808406995078),(1831,990912328303599755),(1832,1067476821309317323),(1833,7708107999023008925813230722228316),(1834,1139547611231781052),(1835,8486321992267675230262),(1836,1135028616763613340),(1837,9298172442926029996188),(1838,8633787863964255625246),(1839,7969961829223346978962),(1840,15101263905),(1841,133605831221461),(1842,13577348635934797389872),(1843,1657391190910009447),(1844,1085494518957547689),(1845,1085466478122467473),(1846,7490215850328657715346),(1847,1085497268139139241),(1848,12765628834750780792858),(1849,4908912642396202648349303235002568),(1850,1139544860908757149),(1851,9187460452737296728210),(1852,1630362445917470779),(1853,9298140884736309698590),(1854,1094503917571219657),(1855,65894353330339971014918343),(1856,9663946783),(1857,8892398125847945208020),(1858,100616858067082),(1859,1121524415823773900),(1860,129207314800782),(1861,136354474958935),(1862,74962293205220159091564751),(1863,136354475982937),(1864,8597218685024632193230),(1865,120406858768467),(1866,1044958273215070297),(1868,1139539913106628796),(1869,918845935957803149),(1870,123709756276893),(1871,123709488201888),(1872,927841589400092687),(1873,240188780772735502077399400479),(1874,1013431426891849943),(1875,13208386729564038815782),(1876,13208337187767973437495),(1877,224308023345251),(1878,8892371093802672767158),(1879,1121523865061081225),(1880,9150666051479267508390),(1881,1117016417008943264),(1882,1062978719843827884),(1883,7018293135022669957784852675117087),(1884,8265069165717538734161),(1885,9298240006267967209642),(1886,9150639029324163661929),(1888,13355924648408021327914),(1890,1013431426757615773),(1891,8486484121854260568154),(1892,963879732268687506),(1895,136904298954956),(1896,9150404784419448447030),(1897,13872496542763753201720),(1898,1099011914909573335),(1899,1094495120471548039),(1901,8486430102296889712670),(1902,1032536902406527520764768772127),(1903,1094495120404078731),(1905,8265123242997524987979),(1908,117659959279639),(1909,711654509138894875),(1910,126034464712438064106168349),(1911,27505239328229385457360910),(1912,463922442357047338),(1913,1117019163639873575),(1914,1094495120403939478),(1915,1094502817254269129),(1916,1094502817254269082),(1917,11437373169657520111647),(1918,1139544311555645621),(1919,21475762208),(1920,11437247068317056942099),(1921,1819518574713471015),(1922,1008919572671356943),(1923,10588994098295986184221),(1924,41875225666782005104206695762565955729),(1925,91282533493058972573630478),(1926,972895731106341011),(1927,12322888959833724805134),(1929,1067448230181216398),(1931,1824026575072108616),(1932,34457559077345613054541851),(1933,1837537373954220104),(1934,129207314800655),(1935,127007485730951),(1936,13356375013869389955087),(1937,1914089222441812010),(1938,309521583996843517607345029160),(1939,8560329705972183736487),(1940,423359257841491979),(1941,129207314800775),(1942,120410415964299),(1943,33853944816845430664527921),(1944,1751932692720738310),(1945,1121530463808970936),(1946,5111783787106199810167836115632335),(1947,1139539912234213546),(1948,1085496716705767594),(1949,1085496717511073962),(1950,623997044324487278765983621324),(1951,15101263965),(1952,1657386792259280913),(1953,8966135553199758000274),(1954,7708172341677700133828069851226138),(1955,1751930493697449994),(1956,470969739224293079701220480315445999779858),(1957,86744375574962615928217629),(1958,12765583798204147130397),(1959,1139543212648267893),(1960,1139547611231649980),(1961,9335174027911947329752),(1963,1751932693525970950),(1964,1630427866926506043),(1965,891425031574052344718489354278),(1966,101717040799912),(1967,132506252083360),(1968,767614100285683726121861111835),(1969,13577366650333239771184),(1970,17833574498879822037737478),(1971,8276109519629990815796426610901030),(1972,8633778846318163615771),(1973,1711436584051974195),(1974,58830180802610),(1975,136904298823840),(1976,136904298463389),(1977,9335174031210683621558),(1978,8195009592078595304595239553302568),(1979,222653185146895),(1980,1360119526280503334),(1981,950361788171845811),(1982,139104396075184),(1983,132505983983792),(1984,9335174027912148689113),(1985,1099011915513651410),(1986,4612122918723365797937),(1987,129206173704365),(1988,3173083196499941277706),(1989,777460801234050365134383431720),(1990,8892109854235006476430),(1991,139104060121269),(1992,9335174031207529119901),(1993,1139544311555612853),(1994,9335147005214604058805),(1995,132506654941360),(1996,113812742193227),(1997,4243233078744483184682),(1998,7261399777570449922909246547361830),(1999,33853944816841031007215656),(2000,33853944816850376856051752),(2001,9150598491436738052296),(2002,7584071712),(2003,123709756252305),(2004,10551947481162623221791),(2005,234214120738668559),(2006,1085495617529675945),(2007,13355929156955451023419),(2008,1121520017038999712),(2010,9298276025712023183453),(2011,132506654736553),(2012,7707625162205849375140690553921585),(2013,28411306458600357314609166),(2014,234214119866187782),(2016,1711436585662947419),(2017,9187573048225874731192),(2018,13208332681419566997559),(2019,1747427995192492072),(2020,11879039008),(2021,9187577550176570228920),(2022,136905372278929),(2023,16644489273),(2024,8634058096983052607538),(2025,10551960991959693385750),(2026,76473745663672971553325268),(2027,8634085101539662078048),(2028,9335110971468507898056),(2029,43433528131601),(2031,16174678121),(2032,200662080110598),(2033,14315218390085811142728),(2034,138546586230899),(2035,3468397745861227175958),(2036,98412599402522),(2037,8043708243427744768027),(2039,423388396711575583),(2040,1121528813870317752),(2042,3579091738697572548634),(2043,981886983952621703),(2044,6863008500583537827867),(2045,66498483964537087903039633),(2046,2029376062228789387274),(2047,544997683627483168),(2048,132506654679185),(2049,128105185681579),(2050,132504641413265),(2053,517965638153986074),(2054,13872496536165609562167),(2055,8855491110951476633678),(2056,1117005969499996217),(2058,927827291655487521),(2059,111829881506892948957519927),(2061,86867525984283),(2062,1824007880823758854),(2063,240187873893867318274211004422),(2066,13208386729564038815799),(2069,5801348568476083368658189708673056),(2070,74962256293718160368271494),(2071,94909827478753528142594168),(2072,1080992565912535083),(2073,708177872841491411418101317646),(2074,927843788423381007),(2076,76473745668175471400419512),(2077,10603995169),(2078,10552249228936069210144),(2080,86871888371745),(2081,10551947481160811274269),(2082,9298086840441269624910),(2083,13824679951),(2084,708177872398634426966338699295),(2085,131947905556559),(2086,131955220553809),(2087,106394327491037603820175392),(2088,114857251103395488465649742),(2089,510087517066062494028345368598),(2090,9335137998015013798060),(2091,4169401061505166336032),(2092,9298140900131283918875),(2093,1094495670428688586),(2094,1135035761441079339),(2095,1058470170803527819),(2096,5801308950768048777618012655312918),(2097,4464621029226762141752),(2098,113257281757265),(2099,8043618171433854951451),(2100,168777115385871),(2101,708167594684214036332414230550),(2102,4612208498113751269468),(2103,1040455771018895529),(2105,1080977166776893528),(2106,1117005966950203407),(2107,85765866643483),(2109,8043618171438351753274),(2110,8486484144393913065499),(2112,73450730016758360065032392),(2113,601709891971112877298493800648),(2114,940872213068905544127873450024),(2115,6272586617478584557643),(2116,1414162721943052317),(2118,9298244509318174638284),(2119,708167595791306964464969400352),(2121,9150593984536695742522),(2122,981871590654828571),(2123,104576031414278396255363101),(2124,67706339863981644793864328),(2126,1094496219781808306),(2130,76171182131347190535807123),(2131,986399382491603083),(2132,12550152225),(2133,5829594515688929886230),(2135,129206508986507),(2137,8670987648569691291786),(2144,1139531116342124698),(2145,1035914782559707169),(2146,10469777441),(2147,11544100917),(2148,9335169515515353694236),(2149,532343536812241440017150631962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536742,get4 s2536742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a71ece3d1025 0x144462e4e978b7a 0x3a5c44e88af1166 0x25fc49d90510cfa) (w 0x1b5c56c890f0e46 0x194c71e84c700be 0x3afe5348a0e9c7b 0x1c8c4bf8e531051)) (q (w 0x131c36b8ad91c02 0x3b0e441888700be 0x1e941dc83bd17f5 0x217c16d8321043a) (w 0x44c31788490636 0x2fac33e867b06ce 0x3b0c2cb88331b0a 0x1c8c2638e011c7a))) (q (q (w 0x2b644bf89a10dae 0x17c329890f0e86 0x156c28c88248f4b 0x1724318833d0636) (w 0x15b408b81151dd6 0x2fac33e867b18ba 0x3b0c6f08c55105e 0x1c8c2638e011c7a)) (q (w 0x1e3456c897f0dae 0x17c3d286530fc6 0x1c8c2638e528a33 0x17c56c897f0dae) (w 0x213228cc5190f4a 0x20dc5f581131502 0x14662638e010a32 0x35ca3d2c05f1709)))) (q (q (q (w 0x2fee44d8b858a22 0x407442c81c31361 0x35cc0d58511067a 0x101c257839317f6) (w 0x18c408b831b15e6 0x70e02f85c70b92 0x70c41f8b851085 0x19ec40d8c550226)) (q (w 0x1b5c3918beb0cfa 0x24ec56c897f1342 0x17c3f1878d121e 0x14644f28347103e) (w 0x38f42cb8653098e 0x3a1c33541c39026 0x22ba1c9c4f509f2 0x2b644bf867d1d2e))) (q (q (w 0x25fc33e8b6f00be 0x194c263805f15b2 0x37846c283468a33 0x14660e1851919a2) (w 0x29ba0cfc19f1ee1 0x131c72c85c79646 0xc8c0c28f709647 0x19ec311866f05aa)) (q (w 0x2b644bf86d70e46 0x25fc2638b2300be 0x171a591c05f15b2 0x131c02f8ad912fe) (w 0x70c28c8b2313ca 0x40c46df41c38ca6 0x146617488af1066 0x16141aa86130ac5))))) (q (q (q (q (w 0xe4e1c98d851862 0x171e22183f3165d 0x172329c0c70f99 0x255476e4b23812a) (w 0x36825b7c6c7165f 0x157c30d4b85879a 0x39744244beb8cd6 0x31565f5847697f7)) (q (w 0x1e920e1c1c31041 0x90c40383210212 0x131c18d8f7f1f9e 0x1e942de8f6898bb) (w 0x9347e7832115c6 0x131c62e831b0a32 0x70c6f0880f0932 0x3b1440984c71baa))) (q (q (w 0x12642c945198386 0x9341df47a5892e 0x206c02f831b1f9e 0x62440343bf8932) (w 0x1e941df8dd495c7 0x131c28483cb1026 0x3b1428c81c308a6 0x279425243bf8386)) (q (w 0x14661df81c308a6 0x206a3d2cfd7113d 0x29046954c5d8fba 0x1f644464cd19032) (w 0x14645c4880f19a2 0x70c24084c7068e 0x8442da4519877e 0x12bc4a98c868fb3)))) (q (q (q (w 0x186c30e840704ce 0x29043e8867b0c46 0x254e02f889d0716 0x20643118c1d1551) (w 0x203c2a489530a1a 0x204c26383bf0a32 0x7dc778880a92a7 0x3dfc2da831b0486)) (q (w 0x131c62e805f102e 0x254c40788150902 0x14041e583c50a32 0x14660e18453077e) (w 0x20544a9d03b11dd 0xefc24084c70a32 0x224a0e1c05f0386 0x2af21dfc87b07ee))) (q (q (w 0x3ea442145198716 0x70c4104c1d911a 0x15244d78b2a8387 0xd544ae49af916a) (w 0x334629d817b08fa 0x17c5548d751061 0x11e40788dc49a57 0x26846954d738652)) (q (w 0x1fda695c05f15b2 0x34ac4aa889108e6 0x15246b9840715b2 0x14ec0c281a119a2) (w 0x13ec174880f098e 0x3ab2239c05f0386 0xd54668c56705a2 0x3648354dd58b02)))))) (q (q (q (q (q (w 0x39c4203884708f2 0x2b644d08eeb1a56 0x380602f890f1302 0x11cc730880f1026) (w 0x11ce0e184fb098e 0xc8271ec05f11cd 0x1c643e782431f9e 0x99c7e84e539c7a)) (q (w 0xc6c72985031a6e 0xe244094e5380be 0x30c4203880f1cbb 0x3a5e27e84ff098e) (w 0x394e0e184731ca6 0x203c40984c70711 0xe262a48d73080e 0x20b26b9c2e91ca6))) (q (q (w 0x24ec827889d212e 0x17c56c890f1342 0x20b2729c813101e 0x42419c88331186) (w 0x1d0c2038e7108ee 0x2b644878d2b1342 0x34ae40c805f0716 0x34ac41581971119)) (q (w 0x20a2695c80f1ca6 0x394e43e887b1e9a 0x35cc23984c71a55 0x413a695c1c31d2e) (w 0x34ac1c44d7380be 0x2b0c421438985d2 0x41044d0889d105a 0x203c02f8e0115b2)))) (q (q (q (w 0x34da700c4c71a57 0x38244d485031fd2 0x2244420819712d2 0x380443d882b111a) (w 0xe2423981c300be 0x20b40c488429c03 0x31dc4494e09a082 0x3824695887b111a)) (q (w 0xe2423984c71c02 0x13a44214d2b80be 0x2fc2700c89d1dc6 0x31c3104e979baa) (w 0x3b0e23c8ead9b8a 0x3b0c06c8553119d 0x152475f840708f2 0x260470088ef1d2e))) (q (q (w 0x131c56c890f1342 0x34ac1c4847305d2 0x38022a9c05f0386 0xe2423984c72076) (w 0x204c02f855316d6 0x24ec8278e008aa7 0x17c56c890f1342 0xe242398bc5098e)) (q (w 0x31c463b4d2b8aa6 0x34ac43d888d1126 0x131c23983890aa6 0x1c8c4b5438980be) (w 0x42aa239c05f0dae 0x12c4203847901b2 0x17c7758ad91342 0x20522a9ce47098e))))) (q (q (q (q (w 0x154c0e1896b89f6 0xf2c60785028aa7 0x204a638cc410a8e 0xcc468145538aa6) (w 0x17c7e48f7c9a07 0x243c49d904f1a57 0x154c1c4805f098e 0xfdc42445538386)) (q (w 0xb7434c4e01907e 0x31d60798c749c8f 0x2bcc5a9844d0a05 0x319c6814e9792ba) (w 0x319e2e88c411d2e 0x35d274bc53b18e1 0x257402f882d16d6 0x2dae2638af3080e))) (q (q (w 0x3a5c5b58e611a05 0x154c0c283890386 0x22325b5c1c312d6 0x154c0c28b6b0a76) (w 0x1d7c59685f696d7 0xfdc3ee856d091a 0x20dc419882f0a22 0x1eac3b48d751ca6)) (q (w 0x1484473890f0eee 0x65c4154b2d80be 0x113428183b3165a 0x3a5c6818af3080e) (w 0x165c33a84c718ce 0x70c1c48553030a 0x272596cb6b0a42 0xc3c18881b304ba)))) (q (q (q (w 0xcdc6228f7d1896 0x13f427f85210ba2 0x394e0318d9e98cf 0x3a5e7e7824d0641) (w 0x2bdc40d4ebf9036 0x239c38c8ebe9d97 0x2dac5968c670636 0x17c1c481c30aa6)) (q (w 0xe262a98b6b2076 0x152430e82c5116d 0x261c4ae85851bea 0x377a2a9c63b0cd6) (w 0xc6c4958d371bf2 0xca431d8a9d130e 0x2e1459180088653 0xf340d382e7191e))) (q (q (w 0xa8c1898229125a 0x10b422685031bbe 0x261c1d58a9d18aa 0xca409d863b0cd6) (w 0xba40e183890aa6 0x20fc69e88468277 0x2b1c70f8bb11082 0xf3418981a70452)) (q (w 0x140c6ef8267053a 0x4ec2a48c0f0c3a 0x18ec54e8987098e 0xe242a98d030652) (w 0x382402f82e90386 0xe242a982e90652 0x10b43e6413b8386 0x37d42a48e910c3a))))))) (q (q (q (q (q (q (w 0xba409d8bf10b0a 0xe2431d866b130e 0x18ec583413b8386 0x12c45cc876a8653) (w 0x1ec23e6c05f1dd6 0x1f3441588411752 0x359c06c818502f6 0x19ac263895d1bea)) (q (w 0x17c4c382d50c76 0xa8c4e083128f63 0x1ec46818ddf1a72 0x101c4c3863b05d2) (w 0x3ae45eb47b1889a 0x28c44c247cd913e 0x28f404e805f0f9a 0xa9408f815500c6))) (q (q (w 0x5ec1738009061e 0x10b416a80f101de 0x223453688429057 0x3645368808958f) (w 0x21ec49e889294db 0x36416a8ac714da 0x16246fa882b178a 0x101c3d884fb17e2)) (q (w 0x131c09d83291d22 0x19ac2b58a9d130e 0x4ee0e183890c76 0x2434194c6a51c75) (w 0x11f40138dce8713 0x1ec62a38355187a 0x17446258c45066d 0x29b624b895c9057)))) (q (q (q (w 0x29b42298d030949 0x2d4a563c1c30276 0x2b1a583cd0318e2 0x29424b5c1c312d6) (w 0x1694203853d1d5a 0x804407838b1552 0x1e6c26382e91032 0x254c18d805f15b2)) (q (w 0x17c27f8481098e 0x2b1c09d81c312d6 0x2b1c27f8d2f1026 0xc824a9c13b0386) (w 0x65c4194ac78486 0x17c47790150fba 0x22bc1268be69647 0x12048394b2d9062))) (q (q (w 0x254c09d84c716d7 0x3f3c193495392d6 0xc4c1148f7e92d7 0x2d442a48995053e) (w 0x70c31d8ddf05d2 0x126422985030796 0x5d25c2c13b12a6 0x1e043bb86a91482)) (q (w 0x412c80a41758402 0x290602f852d0a56 0x2e1452081751659 0x4ec4a98e230902) (w 0x4245c34175898e 0x2fc40ba8812965b 0x4ec4a9849b0386 0x60c0c2898c82eb))))) (q (q (q (q (w 0x97c108808500ae 0x101c5b887151012 0x6cc0fb829f0c3e 0x162c2da89c10486) (w 0x120417489331efa 0x2cb238ac05f0c76 0x1ddc4038b2d80be 0x120471187151482)) (q (w 0xf2c1e288130c76 0x114c26385031bbe 0x254c0e1863b0932 0x126c5f881750276) (w 0x4ee0e1813b12a6 0x20220baceed15b1 0x17c5ce41c395c6 0x254e18b84728e2b))) (q (q (w 0x22d44278f4b2091 0x2022520c8891072 0x20c2571cae30632 0x41c5b8c8291552) (w 0x283c56c89a10962 0x188c5944b8580be 0x2b648368aa90f36 0x274451f4b298716)) (q (w 0x296464d49d18a32 0x4ec4064b8796a6 0x2cf62268b3c9733 0x2e625cec3fb17ad) (w 0x254e5cc8ae312a6 0x2dc2571c05f1651 0x283c56c89a117b6 0x4ec4bc4b2980be)))) (q (q (q (w 0x19bc16a832292f3 0x1f445b8c67b0c46 0x12bc3b5894f0e46 0x219443788770716) (w 0x22d25d8c05f10d2 0xc6459488019002 0x204c59884070932 0x2e2459884071762)) (q (w 0x4ec24c853b030a 0x39642828953098e 0x20f4783908e9653 0x2ec64348877104e) (w 0x2f5e4148bdb107d 0xe2c4188bdb108d 0x2f5e02f84af17ae 0x21c43f983fb0c51))) (q (q (w 0xc64432886f10ee 0x3bfc40d46298342 0x101c3118c5497b7 0x253c4bf8bd70cf6) (w 0x29045ed87190e36 0x2ca409d84c70c52 0x14144a98499030a 0x28fc4a38efe97cf)) (q (w 0x226444888931897 0x61459484c717ce 0x319e02f8ad897cf 0x29045eb8c8f9342) (w 0x2cc420381850c52 0x4ec2638be71026 0x2ca428289531cb2 0x14144a984990a76)))))) (q (q (q (q (q (w 0x2114376883a8c53 0x20408389288ddb 0x1bca376c05f0dda 0x20944178a418102) (w 0x1bb640786ed1046 0x215c04081bf1335 0x1bb443d888f1082 0x90c7c3866f15fe)) (q (w 0x16bc3e781f70c26 0x2cc469c89670b6a 0x14ec0c285090796 0x39643148de1167a) (w 0x1bb628289530932 0x259e3fd81bf0fe1 0xf2c376890914dd 0x2cc459e8d390a12))) (q (q (w 0x254c24c86291bc2 0x4232282ce590a0a 0x397a314c4f509f2 0x113484e46ed9e1a) (w 0x17c4c288429213 0xf403686ba92a7 0x253c1ef84af1ce2 0xfe42978777133a)) (q (w 0x211c3f7805f0716 0x4fc2468f1880db 0x1ff209fc84d141e 0x17c4a2816d176a) (w 0x17c5da816c8d77 0x4446bf8fbc928b 0x25fc38c80bf01c2 0x239c5548b59128a)))) (q (q (q (w 0x21640408b7f15b2 0x21f444e88a11086 0x268409f4b2980be 0xfcc4778ad9027f) (w 0x254e02f895307e2 0x2aa41f1840708f5 0x106223dc05f0716 0x22cc1798419891a)) (q (w 0x3640b6810d08f6 0xdbc1f887411302 0x1a3c4878b590902 0x181422e88ef130a) (w 0x131c179c05f0102 0x11f42038ba29663 0x254a59ec05f08f2 0x181422e880f1662))) (q (q (w 0x2e6431483191652 0x2fa2594c4c70a0a 0x2d6421d80bb091e 0x22fc55488ef130a) (w 0x222445a884f1146 0x1814263845d1652 0x14145cc83190c52 0xfc409f4b2980be)) (q (w 0x23bc4c28ad9091e 0x2ca209fc05f109a 0x2ca65c48b99062e 0x25fc38c8d7f12b1) (w 0x914246848f07e2 0x261456c88e70492 0x225c42b8b7f11de 0x2e24434831700be))))) (q (q (q (q (w 0x21ec44c8629111a 0x141409d84c71652 0x42a431488149653 0x1414594813b101a) (w 0x2194554886e9653 0x2e8e554889c9663 0x2d825c0caa91701 0x17c36780d91bea)) (q (w 0x283c0d18e1f030a 0x36147628a810a76 0x2cac203850509f2 0x131c5948549152a) (w 0x2e8c17989ae9503 0x2cac2038a0f101e 0x283a179c3190a92 0xbcc18c8a8d1702))) (q (q (w 0x2cac2038b311502 0x152454a813b098e 0x349c6c242f39652 0x4c4e349af89f2) (w 0x166c2ae86f31ec2 0x2bcc2038aab0b32 0x258c240867d1afe 0x25fc38c86a30f1a)) (q (w 0x1f8c34790cb11de 0x1bbc7948ad911ce 0x220443f883f10a6 0x166602f887d1112) (w 0x217454480451ff9 0x2aa455584b116b2 0x2bcc6bf8407141e 0x25fc38c84811002)))) (q (q (q (w 0x2b6447388ef1342 0x18142cc881500be 0x216454288428b33 0x16622cdc05f1136) (w 0x26bc4f2813b098e 0x25e4594850505e6 0x141417989af178a 0x204c5cc831712f2)) (q (w 0x13e47628c3085e7 0x19dc2f8459989ea 0x1e6449d87ab0fa2 0x17c1fb85bd0f3e) (w 0x17c459b85188be3 0x1aac203859910d6 0x21bc43b887110ea 0x3ffa2f8c4c710ca))) (q (q (w 0x221c44188531cc2 0x1c64190467780be 0x22bc47382db049a 0x19dc55488b310ba) (w 0xc5c02f8407098e 0x210a2cccec50b32 0x181422e8b5912a6 0x2274571889e8cef)) (q (w 0x11ec45746ab9146 0x364040874107ee 0x19dc09f868f130a 0xc6440786ab2076) (w 0x166430284c708ba 0x4ec28282f30be2 0x114c252413f80be 0x17c42cc89e5027e)))))))) (q (q (q (q (q (q (q (w 0x4fe09d850505e6 0xe4a252c3f7115d 0xe4e27a84f90932 0x228c44e89d1113d) (w 0x17c63ce88188b33 0x19de40a86bb00d9 0x1aae3108aef1241 0x21ac12683f70d25)) (q (w 0x2194437887710e2 0x49410a83028d27 0x18541328e5f000e 0x157c18c8c550ce6) (w 0x1a4c6658477062e 0x4ec17985050726 0x1292092c13f098e 0x17c1f183e10716))) (q (q (w 0x21245fd877c84cb 0x26741328081109e 0xce440a852d0eee 0x3d422c847f030a) (w 0x129602f8481101e 0x205413289430479 0x2a8419c8a3d1c3e 0x6b40e680370ace)) (q (w 0x19940fb82150446 0xa2404c861f0606 0xc644a684a5000e 0xe4c2638317101e) (w 0x129664483cd1996 0x2ac48e8e1f0ced 0x50426380ff0292 0x211c28c88488cef)))) (q (q (q (w 0x240c3cc8fd3109e 0x205429687810eee 0x203c33b8459030a 0x11fc06c80ef0036) (w 0x1294002835f17be 0x4942408c89079a 0x14f434989e51996 0xbcc282813f0726)) (q (w 0x49602f84c70276 0xc0c0fb85f1101d 0x210a252c53d129a 0x387c481816d00da) (w 0x12c4055876b123a 0x50426380ff0292 0x3d74337451980be 0x14641818215153a))) (q (q (w 0x310c012801b101e 0x228a00dc00318de 0x40ec29645198f4a 0x20641c5859f0a32) (w 0x1d9c4a78a1b0eee 0x17c07f81210962 0xc0c0fb85f08243 0x6c240880f0242)) (q (w 0x14041e684a5062e 0x101c22686190c26 0xe4c29e8693024a 0x4ec1798505027e) (w 0xc64546401b898e 0x41443ed87231dfe 0x234403641219106 0x3640598a3d1c3e))))) (q (q (q (q (w 0xb5413081f108f2 0x40ec54e86730c26 0x131c29e85990276 0x161c0a0831900be) (w 0x131c09d86930242 0x48677f88ba80db 0x19b423781e50acd 0x48449b86230c3e)) (q (w 0x40ec29687810e46 0x12042c3831905ea 0x1b4407859900be 0xc140d9815102a6) (w 0x14f4349801b0612 0x4ec17985050726 0xf8a00dc13f098e 0x15ac19c85f30e7e))) (q (q (w 0x93404082c71b9e 0x227c42185190716 0x3532036c05f113a 0x236c3554121849a) (w 0x1ac4a08264824b 0x4940d9820900ba 0x373c5828339129a 0x369c1e6831900da)) (q (w 0x17c1c9880d101e 0xd7c6de856880db 0x203418b806d0006 0x1e043918bda80db) (w 0xc6440a903b0a5a 0x2034036805f0902 0xe4c00d8a950a02 0x141409d84c7027e)))) (q (q (q (w 0x6e40982f30756 0x21fa036c4c71661 0x221c80788831cce 0x93445741259112) (w 0x494554813f9512 0x131c18b88e70f56 0x2cac203806d0632 0xbcc00d8549152a)) (q (w 0x1b6409805f0276 0x99c16a8a4b1be9 0x1a8c30e866f0cd6 0x214c3f087e30c46) (w 0x2224807831700be 0x39847e941258a92 0x1dac59e890301b2 0x17c50784af0102))) (q (q (w 0x101c37686208413 0xc6409f838b0412 0x12646c281250a92 0x6c036813b101a) (w 0xc5c263850505e6 0x31da036c13b101a 0x22ec451884f0322 0x120462e412580be)) (q (w 0x4fc554840715e6 0x131c40788150632 0x1b44f2813b101a 0x203418b82f30036) (w 0xba00dc8130276 0x2c0c257406d8322 0xc0c37684070c32 0x1f944b3413f80be)))))) (q (q (q (q (q (w 0x4fc0fb82411f9e 0x2b6434789a112c6 0x5440d1805f1c3e 0x1ec429d8e35030a) (w 0xc5c7628d850632 0x13d45cc801b098e 0x25aa09fc50509f2 0x68c29d42098e32)) (q (w 0xb1e16d8a7c84cb 0xbce226845315e5 0x4fc1a389e5186e 0x2a2c15c43098036) (w 0xe4e02f87e30d46 0x17ba1d5cfcf1016 0x3bcc44d88a72186 0x17c24082b91456))) (q (q (w 0x14663ee88b8894b 0x217c42c806d1075 0x3dac4e3406d90a6 0x25fc40783ab024a) (w 0x114005805f15b2 0x10b425784b10012 0x26843028af3080e 0x271a092c05f15b2)) (q (w 0x12c400480450016 0x187c203842d095e 0x17c3028623052e 0x221c28c88a08b33) (w 0x23b42cc84a48a33 0x494240851905b6 0x1b42da820f05fa 0x2b644d08319098e)))) (q (q (q (w 0x1f8c351890f1276 0x14041e583c500be 0x27945cc813b05e6 0x4fc184801b068e) (w 0x272a036cb99062e 0x18e433981a30baa 0x4962c4853b1c3a 0xc9c16a8fc31aa1)) (q (w 0xeb446e8bb30e32 0x387c0fb820f047a 0x5240d18303147a 0x126427c818502a2) (w 0x361409283191ee2 0x141400d8b990932 0x4fc30b86ec827f 0x1b45cc84990632))) (q (q (w 0x834843413f8036 0x32cc16481b3167a 0x254480856b0ce6 0x38d40a781a30fe6) (w 0x131c09288711ee2 0x219462b84f909ea 0x40d46c28c750012 0x345c282831b0036)) (q (w 0x4ec0368499027e 0x25609f831700be 0x237411e80811011 0x3c240c283270e32) (w 0x49616a82a5101e 0x202437b80810479 0x166c81d852d0f02 0x4943378481101e))))) (q (q (q (q (w 0x32d40d9863f00be 0x162c0fb82f70602 0x176c2da82430632 0xf2c26387cf0bf6) (w 0x37b2092c501078a 0x17c44186ef049a 0x229c0df885e827f 0x29ba184c24d02a3)) (q (w 0x2052252caf30c26 0x4fc252848118ba 0x131c2d785b503ee 0xf2c0368505024a) (w 0xbcc2808b99078a 0x6c04a89e5068e 0x217c52088488037 0x2a745ec406d914e))) (q (q (w 0x25622684571996 0x204c00d83171731 0x49673e87b08037 0x4fe4ae8a6d1ba9) (w 0x15245c2864d0725 0x3f4a1a3c2db098e 0x204a1c9c05f12de 0x2044a24347868e)) (q (w 0x20dc459884d020e 0x203c18c8347112e 0x4fc536853b030a 0x4fe00d84c71732) (w 0x2b0c528817b1075 0x2b6455489a1080e 0x4fc42b882510ba 0x13dc2638a6d0a76)))) (q (q (q (w 0x4fe02f880f0036 0x29b461884071cb9 0x203c27984f7098e 0x36462443478036) (w 0x1b5c52886210e12 0x17c2638aa9080e 0x13d60d0853a894b 0x152416d84a51031)) (q (w 0x22cc0ba884c89f3 0x13e4280c05f106e 0x2e6418c8813098e 0x6c1a3880f09ee) (w 0x2b0c27a883a89f3 0x2b644df89a102f2 0x216c42f856d0d1e 0x215c430882510ba))) (q (q (w 0x6c2638a6d09f2 0x17c1a3813f101e 0x268406d8f48827f 0x2e547fa836f091a) (w 0x17c4c288ef15b2 0x20a441f810702f3 0xd1e43e887b110e 0x3824263860508ba)) (q (w 0x13e609f8b990632 0x17c3e7824316fd 0x249411b847a8a0b 0x2bb4384874101b2) (w 0xb6c36b868f16fe 0x36c61f447b80be 0x36b4288852f01c2 0x1c84362893b02d6))))))) (q (q (q (q (q (q (w 0xc8c02f81070e32 0x99c23d8847113a 0x140c21c8d3708a6 0xb6c26383190a0a) (w 0xfc41f9841888f7 0x5e44c288ef021a 0x20c4411882d1552 0x1814263845d08f6)) (q (w 0x131c280805f0632 0x6c18c8e090632 0x204c27c813f1732 0x22740ba884282f3) (w 0x20ca0bac05f105a 0x26841fb8e011586 0x106602f8ad9130a 0x5d420c893d115d))) (q (q (w 0x5d6704850105b6 0x224c44682db1279 0xd1c0ba8e09112e 0x11740bc89791c12) (w 0x202c09f8605098e 0x2e424689de827f 0x15c4296807f00f2 0x24ec11f8925057a)) (q (w 0x1c8446e8701058e 0x6fc19387190e3a 0xcda0bac05f05b6 0x31c460784f7024a) (w 0x24ca0bcc01b0a8e 0x20ac183830b03ce 0x6c27984f7170e 0x2434163871c83cf)))) (q (q (q (w 0x21fc2b688530dde 0x220c5368e61068f 0x1ffa20cc8872022 0x1cca23dc8a71bee) (w 0xe341a682070dca 0xf8411e8219037a 0x1cc2fa823f07be 0x1ce02f87fb07f6)) (q (w 0x8fa1a6c56d058d 0x1cc0df834d20ea 0x23744ce89bf08f6 0xc9c38c871d0e3e) (w 0x117427a89f9147a 0x2112039c49706ce 0xd321fdc82f2086 0x1c7436283fb037e))) (q (q (w 0xfee16d890d0e32 0x213477980810d4d 0x206c12683fb106e 0xd3438e407380e6) (w 0x224c16d81bf121a 0x25740398897111e 0x79c20c85970276 0x6c09f81791732)) (q (w 0x3f3c5ce87f080e7 0x1b14104434d89ea 0xd3441d80811b5a 0x217c536856d049a) (w 0x215c430882510b6 0x2e640f3841900e6 0x1ce00d813f02f2 0x1cc0c28a6d0a75))))) (q (q (q (q (w 0xd1c44140738036 0xc8a0f3c8872022 0x9455042098e3a 0x9623e8363003e) (w 0x36401284811645 0x28f410486a3057a 0xb6c0df81750486 0x131c45c88a7113e)) (q (w 0xb1a012c1e70766 0x226c464871d037e 0x5d616d893d121a 0x5d445089f91279) (w 0x79c68184c7004a 0x217c2b68120804b 0x2184090c85910b6 0x140c58381e7004a))) (q (q (w 0x5e400d84c705e6 0x960398d03027e 0x205209fd01510f9 0x1cc0128209a18a) (w 0x210408c813c804b 0xfc040807f0172 0x8ec11f8925057a 0x1c6446e8701129e)) (q (w 0x3e5a039c2db064e 0x159c0da80730486 0xc6440f83550b02 0x1ce263880f0276) (w 0x17c4508fff113d 0x2aa45b58bf88233 0xb6c49e8893115e 0x4ec63b88b88277)))) (q (q (q (w 0x131c40780730232 0x2fc41aa84fb0282 0x17c5cc801b004a 0x129440940739016) (w 0x203c2a489f91032 0x1cc00d802509fe 0x5d440d40739016 0x2044c54119898e)) (q (w 0x3bcc426824d005e 0x48209dc8b91142 0x79c18c813b0232 0x131c039882b024a) (w 0x2fc427d84fd09fe 0x6c0128b99061a 0x22840c8884c80e7 0x2e6418c8bc48233))) (q (q (w 0x6c01284fb00e6 0x1ce02f8aa6804b 0x3352090c4990aa5 0x61c421412583d6) (w 0x20b444e889f0ff2 0x114c04a413b911a 0x4f60ca898c812b 0x380a0bac05f147a)) (q (w 0x61e0d9858b1cde 0x203c05981750275 0x380c240826103e2 0x69c31d8587153a) (w 0x152417a89948277 0x25e40c38a190276 0x1a14183830b079a 0x131c04a8ddf0a06)))))) (q (q (q (q (q (w 0x94090863b1732 0x4e418140958036 0x5ec72a80f50b52 0x10b430b8d671bf6) (w 0x25743358e911bea 0x5e431d8b990932 0x6c01280950b6e 0x28f409e88148243)) (q (w 0x266a09cc05f0902 0x216444d81bf013a 0x162c2fd413b947a 0x4e66d08138827b) (w 0x28f470f898d0275 0x4e470181f10166 0x38240d3813d024a 0x6cc54e848112f2))) (q (q (w 0x1a14183830b079a 0x340c1798ddf0a06 0x18ec5cc84c70242 0x6c012809502f2) (w 0x152445b409580be 0x18ec644866b0b0a 0xe240b488488243 0x28f470f87cd1462)) (q (w 0x37d46d080d9123a 0xc6407f8149029a 0x6cc14082610606 0x4842db85d90b52) (w 0xb5454d85bb098e 0x162427d856b1f22 0x18ec27f8c890cd6 0x13ec664830d17e2)))) (q (q (q (w 0x9404a84ff09fa 0x2e6418b801b1732 0x2bcc1798e728037 0x28e444340258036) (w 0x48602f816a812b 0x119a09cc05f02dd 0x17c298413b80be 0x5a602f852c827b)) (q (w 0x5c20b5c05f02d9 0x17c259416d80be 0x5c602f84b082df 0x14ba0bac05f095d) (w 0x17c295417980be 0x65602f846a830f 0x11a20f3c05f08d9 0x17c25a41eb80be))) (q (q (w 0xd1e02f83de84c3 0xf721a6c05f07c1 0x17c1f1438980be 0xf7602f86ce879b) (w 0x23421efc05f1369 0x17c4ba43e180be 0xfee02f898c87c7 0x2a9220cc05f0a0d)) (q (w 0x17c576446780be 0x11ae02f88ec88d3 0x1f8a236c05f0dad 0x17c347447b80be) (w 0x12be02f87ba894b 0x3062258c05f15d5 0x17c5ca44b380be 0x13e602f87c4896b))))) (q (q (q (q (w 0x33ca27fc05f182d 0x17c71c450180be 0x141e02f88f08a0b 0x35d2288c05f144d) (w 0x17c5e3451980be 0x14b602f88f28a57 0x1f22297c05f194d 0x17c4c2453180be)) (q (w 0x166602f88f48aa7 0x27d22cdc05f0fc1 0x17c3e945db80be 0x17c602f8ae88bdf) (w 0x3d1230bc05f16fd 0x17c7b6464d80be 0x1a3e02f8fa48cef 0x37b2349c05f1f35))) (q (q (w 0x17c75146a780be 0x1aee02f89768d57 0x35aa367c05f1fe9 0x17c7f746d780be) (w 0x1cce02f8ffe8dcb 0x40aa39fc05f2015 0x17c494476b80be 0x1e7e02f90628efb)) (q (w 0x27523d2c05f1f75 0x17c82947b180be 0x1f1602f90608f77 0x2e823e4c05f15b9) (w 0x17c02c47cd80be 0x1f4e02f893680b3 0x3f9a3edc05f20ad 0x17c7e947dd80be)))) (q (q (q (w 0x1dee02f877a8fc3 0x105a3f1c05f12a1 0x323c5b6405f80be 0x2bd41e38ba4882f) (w 0x299c01247e58bfe 0x208e3ad81949003 0x20ae24c88bd19b5 0x19ca45bc9490365)) (q (w 0x1624116866b13ba 0x17fa468c6391c3a 0x79a46dc5d51f0e 0x297c46848e792e6) (w 0x20fa468c4f712ba 0x147643c88530a3a 0xec243cc5d50bfd 0xfb41f58365138a))) (q (q (w 0x14cc3e7850891db 0x23c6037813891df 0x3092479c39712b5 0xa9c32848f58042) (w 0x55a480cb151fe2 0xa9c173490f80c6 0x24de38c83249253 0x374449ec8c702d5)) (q (w 0x21c1f64941820a 0x251607689b69287 0xd324a4c0f31af1 0x132c0bc49518102) (w 0x37d42c8495387e2 0x25be082816a8b23 0x25d6001800701ed 0x25de36287770279))))))))) (q (q (q (q (q (q (q (q (w 0x25e621e80bf13bd 0x36a24c2c42b1591 0x267c0bc498b8bbe 0x2d441168ac0931b) (w 0x267e3918324933b 0x1a740d582d70641 0x6dc0de81f903fe 0x1c8c37b823f047a)) (q (w 0x29d449d8186935f 0x53405549b58912 0x26de481846c829b 0x13ec29c49c582da) (w 0x27564bf8c6693a3 0x2776031811f02ad 0xda4f2c1af0b29 0x80425849f586fe))) (q (q (w 0x289e1bb8a98941f 0x982462c24f1189 0x26840ba4a2b9342 0x104403947578eae) (w 0x32042c18c0a9473 0x24ca520c331066a 0x1d6c07c4a4b9f5a 0x29f6208826094df)) (q (w 0x19bc540c2a30d15 0x14fc4594a858c92 0x15fc6cd8b149513 0x2a967f085ce9543) (w 0x5aa553c3c50759 0x8c2561c7451206 0x8c61f580ad009e 0x387419b8b511639)))) (q (q (q (w 0x2b762c58d3095b3 0x18042ee8589174d 0x2b8e7be85ff1582 0x2b8c2fc86670d11) (w 0x38742c48f528ccf 0x2bae0358f9895d3 0x25ea576c27310e1 0x2b743394ae995d2)) (q (w 0x2c1e4b981ea9607 0xfb2591cd131ae1 0xb4c18e4b29814e 0x17fc6038b289663) (w 0x386428f8cda9653 0x2a9228fcb5f1912 0xbc2552c20503fa 0x13dc6b84b378432))) (q (q (w 0x2db6748866a96d7 0x1c1d64b7f962a 0x17742e88ab09703 0x174451b8f7c970b) (w 0x10c67398430946f 0xd1a5c3c107106d 0x177c6574ac39586 0x2c14074854c972b)) (q (w 0x2c0a074c58b134a 0x96c0d24b038b16 0x2e764ce81b29733 0x3a658a864901d2) (w 0x1ada58ace3d1899 0x19cc33585df15ba 0x162c51a46b78bf6 0x2ccc35b4a358d6e))))) (q (q (q (q (w 0xcdc3238bd89743 0x23c1f5839b0636 0x423c48c876a9747 0x1294181898112c6) (w 0x257c02e806b14ea 0x24745678ba58736 0xe6c1e88bf112ba 0x33343378647066e)) (q (w 0x8ac12d8243051e 0x88c72a854b1422 0x2e844c58ba30bfe 0x1adc2c4858b146a) (w 0xc5c1488ba4974f 0x2fc44ae891d159e 0x191c19b839b07a2 0x1bc0b5439b9caa))) (q (q (w 0xe6c666866e87a3 0x8ac12d8243174e 0x88c72a854b1422 0x262c0048ba30bfe) (w 0x16242c58a351742 0xf146d9422b8d6e 0x191c19b831b0737 0x1c2c486890d1a)) (q (w 0x21b435d88509747 0x383c19b4ba59e16 0x1ac344868d0c8e 0x16242528963174a) (w 0x96c1158ba30486 0x39542a58a110d6e 0x17fc5d082231316 0xe6c19b4ba3946a)))) (q (q (q (w 0x1a2434686470632 0x162411580071746 0x262c2ff825b0d6e 0x2bc2115ca351742) (w 0x191c19b839b878a 0x1adc2c486890d1a 0x28d45d0898b0456 0x23b403583dc8457)) (q (w 0xc8a476c8090386 0x8c471e8719013a 0x294406c88ed0302 0x2fc44ae844d15c6) (w 0xa8c16a868b15d2 0x17e4324866f05c6 0x17442c485dd066e 0x8c635b822b0702))) (q (q (w 0x3e3a2fcc97b0d15 0x17e433388fb0462 0x8ac324866f0546 0xbc2115c6b70b12) (w 0x10440f3423192ae 0x3a6074822a8547 0x2a72115ce3d0e31 0x3a440746678c8e)) (q (w 0x23b65c286868d6f 0x129251ac4c702f1 0x1a142da4ae3937e 0x2c544df891e8d0b) (w 0x1d6c0f3491f894a 0x5b423283cc95d3 0x37ac6334b858e86 0x2e8e040816c9743)))))) (q (q (q (q (q (w 0x9840b683db03cd 0x29c653884a4974f 0x4825dac4cd02d1 0x157c33548c7918e) (w 0x19ac4948672978f 0x2f5e50d84a49253 0x16f4570ce3d15c1 0xfb41cb8dae97b3)) (q (w 0x100c0bc4bdb87d6 0x2fa608384b497cf 0x178a5fcc3f70279 0x2ef22f1c1b10c92) (w 0x114c2504bbd83be 0x305e1588f5a97f7 0xfb260cc74314e9 0xe2c5384c25811a))) (q (q (w 0x12e4066843294e3 0x1cac37d4c31889a 0x156405c827d0a8a 0x18c40df82b9057a) (w 0x234c351878d0cbe 0x1cae1c5826084fb 0x1d824eac9d50cf9 0xf141f34c37830a)) (q (w 0xbfe17f861e987f 0x2ec21d804113bd 0x1da4367851909d2 0x29d44c0816b001e) (w 0x264c1b78105096a 0x7f44f045198aa6 0x5ac178803f001e 0x255453a8981096a)))) (q (q (q (w 0x121c397403f98ce 0x29b45fb49df8906 0x1e0e60c878294db 0xa3e2158429051d) (w 0x2b2c2638abb10b1 0x312626c85529597 0xd04411c82314e9 0x166e312859a989b)) (q (w 0xc8c12882551c8d 0xddc6894255864a 0x157262ac3eb07da 0x130262ec5450382) (w 0x2002637c4bd1cda 0xd2638caf90932 0xfb40f280a50032 0x14ec33983830ace))) (q (q (w 0x6624f858506a2 0x1d5a01ac1890ec1 0x1692052c0f90822 0x624418438397ae) (w 0x2f5e16d88748eaf 0x31de449811310e1 0x17fa64dc3c10b95 0x9cc2584ca78bbe)) (q (w 0x32be126823a8963 0x2b62659cd2f0d6d 0x1a9457b4ad98ba6 0x1a3411285b08d4b) (w 0x33360b382ee9993 0x12d42348f311f8d 0x11b43548a77199a 0x24f649e8324999b))))) (q (q (q (q (w 0x1b7266ac3a319f5 0x1a9477f40c5818a 0x3df40f789328d4b 0x33ce12685f68dbb) (w 0x5322fec2430bf9 0x298433941498292 0xf320a6c66d0c8e 0x6344784a618102)) (q (w 0x394473825691e3 0x130c38784c491cf 0x8b470e82628e1f 0x26ce4d9889a84c7) (w 0x251e19289471f81 0x1d644c98e9303d5 0x68c7d84cfb88f6 0xa8a681cd8516fa))) (q (q (w 0xf2474d42a38682 0x34c612688489a4f 0x10da69ecc8901ed 0x39ec4214d4d889e) (w 0x1f844d38a609ad7 0x21ec1268946934f 0x251e441888910fa 0x382448e8129121d)) (q (w 0x2044224129830a 0x28c475c889e921f 0x35d618681c29463 0x2064410824d1ec5) (w 0x25bc4274d799036 0x2b0a6d0c8771072 0x24526d4c89d0716 0x68c7b84dad936e)))) (q (q (q (w 0x36ce26686aa9b5f 0xb8e171863f1e65 0x227c46083df1085 0x23064b7880687bf) (w 0x2c5e0e88e21162d 0x176c363895505dd 0x35844ae4dd192d2 0x375629d89710a72)) (q (w 0x378653486071f81 0x25544d0897f05de 0x133448a81130d8e 0x37b60c888149bd7) (w 0x33826fbc90d1035 0x26f42994ce189da 0x69c0594df9866e 0xccc32385f89bf7))) (q (q (w 0x380624481688bf3 0x383e199841d1b6d 0x353a710cc8901d1 0x7ac4084e238116) (w 0x10a42b085489c6b 0x16144bd45619b96 0x1904211861e9c73 0x25ce4b981949cbb)) (q (w 0x38c2733c63b0c35 0x13b450f420b8416 0x297627d8a5c943f 0x34ca4eec19d13b9) (w 0x26b45094d338796 0x26b64d68a449427 0x1f12522c4d31b7d 0xccc17947c582be))))))) (q (q (q (q (q (q (w 0x2d4e1988b5285e7 0x2b224a0c1891281 0x2341f54d079a0e 0x4e436289369b7f) (w 0x16632a80589c63 0x24f2683c3591a0d 0x152249ec06f0496 0xf2c72a4e6d8b0e)) (q (w 0xb6c41d4e6f8d16 0x3a461228bbc9ce7 0x2274dcd1312b5 0xfac00d4ea39426) (w 0x26243418df09d5b 0x29b472884c29d73 0x1b740d94a6d89ca 0x394606c81388dbb))) (q (q (w 0x2275fc24b0fd5 0x35ac2a94ec5818a 0x3b66329861e9d9b 0x3c6078841f08f1) (w 0x385a5f5c63d17d5 0x1afc0b54e17802a 0x2dbc48b46bf82e2 0x2dbe2f38b3e922f)) (q (w 0x174c2ff90030bf5 0x44c4324edd9b46 0x1caa770c83f10f6 0x419c0b5472b8226) (w 0xa2431045db8bb6 0xfe42a94ee5885a 0xa544e343f9831e 0x3d445598b18938f)))) (q (q (q (w 0x6140ad8e089567 0x3bb6739884c9dcf 0x22e25ebcbd710a1 0x1462778c85f05b6) (w 0x3b745dc44cf899e 0x22346d4887c8a33 0x26040b54da99086 0x387c51e877c9e0f)) (q (w 0x3d441178b189e13 0x3c2e16d8322845f 0x210a4bbc97702d5 0x1c46d64ecd9d9a) (w 0x3c36644867280e3 0x2222782cf051085 0x2044414f11899a 0x190c73a4f159092))) (q (q (w 0x3c46788887a9e33 0x3ca621782890c3d 0x1fda799c3410275 0x10d42624f458496) (w 0x371c2dc44358986 0x384c29d4dc78b5e 0x429a6dfce5b1b7e 0x125c2994e13874a)) (q (w 0x35942994e5b8b26 0x32045508d9b0032 0xce40524aa18afe 0x2961f583ed070a) (w 0x359642d80e51089 0x27026b6c4531ad9 0x412c0c34f499a26 0x30d61d48c349e97))))) (q (q (q (q (w 0x4ea7a6ca5f0ce5 0xfdc438497d92fa 0x151c5828dc69ea7 0x18fc5858b129eab) (w 0x3d761ce8c888c7f 0xea423c8a050981 0x281682d842915de 0x24d27b0c63f1b8d)) (q (w 0x1d827b1c0cd0196 0xfcc78d4f69947a 0x5127b5c169027a 0x365452a414586de) (w 0x3b5c4084d95869e 0x3a7a7b6c4810912 0x20ac4584f8796fa 0x15fc6b68c969163))) (q (q (w 0x217450688b29f23 0x13dc2798e86941b 0x395672a881c9f33 0xd1a647cc8f1ce1) (w 0x3bac4134f9b8716 0x25a64b48869020e 0x2e12775c63b1539 0x80436b4b859302)) (q (w 0x3eb619c89509f4b 0x292e2e88b411495 0x3ec6401856d0ff5 0x28aa7d9cff910ad) (w 0xe2c6338a75170a 0x9342fa4a2b8102 0xfb402a8d42970b 0x2a0202ac8fb12b6)))) (q (q (q (w 0x5140b442a7854e 0x1ddc192832302f2 0x1b1c36286c10e32 0x2a06527801a8d83) (w 0x200a6a1c1090dad 0x39327ddc8a10332 0x181464c4e4d800a 0x36047bc86989f7b)) (q (w 0x1bca7bcc2d705b2 0x3c027dfc1ff00f2 0xef42cf4f0181be 0x75c2ac4fc3876a) (w 0x176466441d783c2 0x2b6619a8ad89993 0x17da7e3c639066d 0xdd61b98375120a))) (q (q (w 0x3d444c38eeb1791 0x2f262a384aa920b 0xd5473e8dbd1879 0x363c5a74dbd8a8e) (w 0xc825a7c41f16ae 0x19dc35387190562 0x1a9a7e4c2011c7a 0x1c6419085110562)) (q (w 0x386c1894fd19c7a 0x386e7c9822f1ea2 0x3f4e437853f10d9 0x141a72bce5710b9) (w 0x8044834fd78912 0x337451383369fbb 0x3f9e3cb857c99bb 0x3f127f4c7430799)))))) (q (q (q (q (q (w 0x1bcc23d859d0f1a 0x16761a08c19079a 0x70a7f6c42917bd 0xed439e4fef89ce) (w 0x3fbc5e243b5808a 0x241611789048e7b 0x2ee62e88be31771 0x3f2a516c3851459)) (q (w 0x2f8e31d898714be 0x242e2d7890b0b71 0x3fbe6c88e7d066d 0x56a4dac4cd1369) (w 0x1c03180d70552 0x34362b58d0c8553 0x3fc6208811304c1 0x267a571cae30bed))) (q (q (w 0x90c58a4ff38496 0x3fe674088089feb 0x2c527fecc550a71 0x18ec7374fff932e) (w 0x400e1cc8ada9cdf 0x227a803cff308d9 0x1a3c40d50098d1e 0x403e2bf8d3ea017)) (q (w 0x7aa809c2d50e29 0x403c40d50158eb6 0x21c481889faa033 0x2f1426080ff0d1e) (w 0xb043378a5f08a6 0xcdc211863d0c3e 0x22c5128a3d062e 0x390480785850fbe)))) (q (q (q (w 0x34fc18d835d0396 0x15341ae8a988583 0x2e6a160cb110582 0xc5518c431a0e) (w 0xcd45af4a258396 0x34fc2c2835d0942 0x289680782c1144a 0x1b143cc8abd0ed5)) (q (w 0x27cc80c871920ba 0x6cc51e822f064a 0x14f42c382d304fe 0xe6c16083171622) (w 0x7cc18d8b55030a 0x1f7c0358f1f201e 0x289452f8af1070a 0x34fc1ae81cb1c82))) (q (q (w 0x2f120f9c7df0042 0x185416947998636 0x72c3ef866f0042 0x35e2512c1f31622) (w 0xfa41d883c5045e 0xd740e58e410ad6 0x1c7c4df8aff1a7e 0xc51282d5121a)) (q (w 0x2bfe80782c10f32 0x22c11e89ff0ed5 0x1b1446e8aff00d6 0x289416a890d0e32) (w 0x390418b824d1c22 0xb043cc835d0396 0x2d7a4ffd00f1036 0x7cc4ff85330736))))) (q (q (q (q (w 0xb041ae81cb1c82 0xc6c5e2868e83e7 0x2d12160d00f1036 0x3c7c19b8a5f1b0e) (w 0x153418d82c11a4a 0x34fc588858503e6 0x3cfc4ea41f386ba 0x17fc58f85bb093a)) (q (w 0x402c12186390fca 0xb062368723064a 0x3a424f8b2314bd 0xb04410900b15e2) (w 0x3dc40e142c183e6 0xb06160839b830a 0xb0224fc4991291 0xc92160c49f0636))) (q (q (w 0x2bc24ffcfa70386 0x22f61608533117a 0x28962738ac50649 0x28f40458d4f14ad) (w 0xc6c11589fe94af 0xb040f98afb14ae 0x1c8c51249ff893e 0x295c18d846d117a)) (q (w 0x127c16081f315f6 0x2bec79e48bd93fe 0x3cac415853301d2 0x7cc24f82c1117a) (w 0xb4c2c78de48583 0x2b34010825f1396 0x16246a78e2304c6 0x34a419b8fc706a6)))) (q (q (q (w 0x2bec1608317000a 0x7cc57883a30a92 0x19b41878b3284c7 0x262c225901318de) (w 0x17e4074897b0c8e 0xb043cc8317000a 0x1eb224fc2630666 0x17945cf40218042)) (q (w 0xa4423681b10e46 0x2bec3cc8317000a 0xb040f98af10746 0x15241698d2d093e) (w 0x162c58b82630042 0x2bc41d1849f1a42 0xb043cc901303e6 0x1b9444742638636))) (q (q (w 0x1e64809449f908a 0x32cc28f45e58582 0x3a46b084a1066a 0x3cc42f847ad87a6) (w 0x35ac14d82670d32 0x2c5c4ea867905a6 0x18042ff858b0b76 0x1f441218249048a)) (q (w 0x208471e87610e2a 0x179401087ad101a 0xc5c3cc82630636 0x98e16081f30016) (w 0x99c5d88dd11011 0x3fdc06b82d302ae 0x2c6418b8b0b0cd2 0x1e646a085490bf6)))))))) (q (q (q (q (q (q (w 0xe5c69283c70792 0x1ac04880230352 0x322424d84071a72 0x374c2228db515e2) (w 0x2524079835b14b6 0xb040f9800504c6 0x8e16087992016 0x296a06bc9c10fb1)) (q (w 0x93458a41a981e6 0x93448f850683e7 0x264c32c850c84c7 0x1ac47342c18e2a) (w 0x2c8452c43c98672 0xb7416f90848bcb 0x19a620389f68cb3 0x16c23ccc2951ee9))) (q (q (w 0x2140c147ad9abe 0x11d46e248bd823e 0x3634004491f9b9e 0x246048808f13b2) (w 0x11124e0cf270ac9 0x26266ee89891a22 0x1545ae8e7d1a25 0x272e00d835907ce)) (q (w 0x18f423c8ed90cdd 0x236c10849f7883e 0x42024ffcf390732 0x37c2512c333092a) (w 0x67445e40918122 0x295e5e38476917b 0x322419b8beb08ed 0x11dc2af8ec294b7)))) (q (q (q (w 0x157c063847e959b 0x3b92578c61b0c3e 0x199423b8acd0abe 0x37c4408455f95e2) (w 0x2274647887c959b 0x2c5e0d18f8695ff 0x17ac2f68f250a61 0x13442048aa88a63)) (q (w 0x1ab634a86ac8bdb 0x2c7e29c84e31edd 0x3c82591ccd52165 0x2cce25283dd1436) (w 0x43425a80bb04c1 0xd1a5a2ca750ed2 0x13041c284c7131a 0x28d425e498d898a))) (q (q (w 0x2b0c36283850eee 0x26364c680ff02d6 0x2eda0a2c6c30289 0x196e0f083730cb6) (w 0x3122361c95712dd 0x12a41c4495787ee 0x104c06e8ba6946b 0xfdc231834c96ab)) (q (w 0xa6c38a4b5d8fb6 0x1c525cfc25317b2 0x12344c94ba785b6 0xff40d58f170e5a) (w 0x35f465882510802 0x159a128ce3d0e32 0x2d220f7c1ef03c6 0x44c0b643fd8662))))) (q (q (q (q (w 0x130c1c28ab88803 0x2ae686084f1080e 0x1ca4137840f0c21 0x1e9c3d087a30d22) (w 0x8740ef85eb0b9e 0x1a9c1b680410026 0x11b437b8ea70482 0x319c3db84a50f1e)) (q (w 0x9be29f83830772 0x103e67a8fe50b31 0x155a2f5c81f0c0a 0x2cac252853d0f1e) (w 0x1ef466f47a38cea 0x175c3468c9d0b6a 0x20743d1882112ba 0x11bc40b856d0bd6))) (q (q (w 0xe64692895b0672 0x124c52c84970902 0x17ae4078499103e 0x186c5a3846f1a95) (w 0x296424085990c46 0x355c40d84970a92 0x205c24c881f101e 0xda411989b08f47)) (q (w 0x77410b81ab0e5a 0x17cc2d1829b0c5e 0x16f42cc879f0a56 0x1eac1d984810ada) (w 0x129450d878f1c7a 0xe1424c881f1032 0x164c40d45f394b2 0x125c24c83c70be6)))) (q (q (q (w 0x1e8c410881714b2 0x124c2378b2a8be7 0x1e8c2f983e70932 0x2c022f9c549101e) (w 0x203c252878f0eea 0x2b823bac499103e 0x164c41085bb0c4a 0x20823cfc81f1692)) (q (w 0x18941e283c717ee 0x1e7c40d85990eea 0x205c2f9881d0a7e 0x126440f84970902) (w 0x1c122f9c81914b2 0x14e46a380a70636 0x23d45a68ddd142e 0xd6424c86050a9a))) (q (q (w 0x256c1cb8df1078a 0x1dd652c880f0be6 0x14e41218185133d 0xe5c23683c5142e) (w 0x296440785f312b6 0x6147288ac88f3f 0x20845a389ab0c26 0x14f40488abd1012)) (q (w 0x286c3cf881b1a8a 0x126423684a51206 0xe141ac8819092e 0x256c6f8806b078e) (w 0x296440784930be6 0x3a32048c775103a 0x17ac40d45f396a6 0x2441cc895b0be6)))))) (q (q (q (q (q (w 0x24652c8499101e 0xc942f5c1850a71 0x6c126846d0e46 0x125c841809107a6) (w 0x20722f9c09107a6 0x12042f9881f081e 0x126440b8493092e 0x2d4c2e98e5a881f)) (q (w 0x296424c840f1036 0xc5c30b880a881f 0x151c4cc82231d6a 0x17ce0c282430ba6) (w 0x189432e8e3d0f8d 0x207467a88210eeb 0x125c24085390be6 0x32042b58499103e))) (q (q (w 0x124c52c85d30bfe 0x1dd440e45f3881e 0x257453388211396 0x1204640856b0be6) (w 0x126440f8a59092e 0x17bc40e45f3881e 0xf2c4108c410eeb 0x1e7e263895d14ce)) (q (w 0x172425d872d0f31 0x189433d867909a2 0x11ec3dc8e3d0fa2 0x351225dc57503c2) (w 0x101c237860b0a7a 0x197425d88131642 0x38f423d87c70f72 0x120440e862508ce)))) (q (q (q (w 0x153c2cb8a590766 0x206c24c881f081e 0x11bc60444bb8be6 0x126433a84bb1aee) (w 0x17cc2078493092e 0x33241d08cde8977 0x1a342a385af1332 0x12ec4108cf50bae)) (q (w 0xf4c207879f0926 0x296424c881f0122 0x35d438a440f892e 0x2084311895d0d16) (w 0x1a2a249c46708d6 0x11ac38a86231aea 0xc6418b8fcf12ba 0x120424b8499103e))) (q (q (w 0x10a417f89c88977 0x3a047f942ff9c9e 0x105c4038b170fd6 0x208423683191012) (w 0x24420788190976 0x204c53382fe882f 0x20742358623082e 0xc5c18c8fcf0926)) (q (w 0x207c52c84970902 0x24420783d30932 0x105e2148c5285ff 0x15ac40d85bb0bf5) (w 0x124e32e8bd90cf2 0x188c31284171039 0x126440f84810926 0x1aa424b8a67101a))))) (q (q (q (q (w 0x38f43e887c708da 0x105e207881905fe 0x126453684291b6d 0x3e9440c4493892e) (w 0x3fc20782ff101a 0x105e20b88210926 0x1c547e7831b2079 0x12642f5846d1206)) (q (w 0x105c40982ff101a 0x125c4ae82ff8122 0x201c58b87ea8927 0x2441008a451fb6) (w 0x1dd225dc40f1032 0x207c17f84c71396 0x124c41084170932 0x105e3128bd885ff))) (q (q (w 0x18bc39782531cc9 0x16641fa87ab0536 0x16f42958e3d0f62 0x206452c83b30902) (w 0x207c2b6840f0122 0xfd617f88170932 0x3e4c3f58b7d1095 0x3f3c3118f41050a)) (q (w 0x38f43d885990f56 0x12041fa882112ba 0x15240488a59092e 0x207c40d856d081e) (w 0xfd617f88170932 0x1cbc29c8253186d 0x2c04410833d12ba 0x1e3414d86250c4e)))) (q (q (q (w 0x120423d87b10b32 0x24452c83b3092e 0x126440f881b0ada 0x205c1fa881d0a7e) (w 0x94e207881905fe 0x9b43ea843d0cf5 0x1ee432e8dc90c1a 0x11ec29787c70fa2)) (q (w 0xff441086251c7a 0x205c1d9881d0a7e 0x131c72d429b903e 0x94c33c867b0b76) (w 0x126417f8e3d0fa2 0x14e40c284ba867b 0x188c76a88130036 0x15241e98821067a))) (q (q (w 0xbfc129880d0536 0x296420788190122 0x29641fe84810932 0x246129849905fe) (w 0x207c18b8fcf08d5 0x94e24c80910902 0xa1430e82670755 0xa163118625103a)) (w 0x244249882104a6 0x207c20782ff0a92 0x918932 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3173083187703512645638),(6,145141507874825),(12,1121523315909451977),(13,1094496220117393614),(16,13892771975),(17,136903090692231),(18,69521389070625237620080840),(23,12987016787981905813536),(26,3221479453),(31,264937001981552239853894320146),(42,1040450275608486086),(44,1035928528602734689),(47,1117019163707097185),(54,72544035498893657992978474),(56,3357663238223441420305),(57,50583642456090),(65,23575160368203281872273414),(72,15101272279),(74,9298276038911934242894),(75,117659959279767),(78,15033565217),(82,62567150558338534093815895),(98,120960977133715),(107,8707921659766699933834),(116,1139547611097399503),(120,8966090515554149785759),(124,12618090910408166268998),(125,117659959222411),(126,9187568539678377894089),(128,1841989291971141638),(129,990912328102273181),(140,1117015863494377505),(144,1288047087694594070),(146,76473745663680668939722921),(148,67707963308071667656384545),(150,1058466323049701515),(156,1288047087694561294),(157,1540279456911474758),(158,1585320401054597152),(159,1008919576698273825),(162,8701381527835383237541511267852314),(163,73450877631245545411035336),(164,8154168030943002083464),(166,9335174025161289031864),(168,1080990366620844071),(174,66497856824778177679360139),(180,1585320401323098144),(181,1288047087694594062),(182,1288046537603203086),(183,1558296054712582170),(184,1558296054712647706),(185,1067482319538479302),(186,1558296054712647754),(187,11437526324480443850790),(188,1585320401323032608),(195,1585320401323098192),(202,1540279456911376406),(207,136904298455197),(212,968389382498607239),(213,222104838832168),(220,3800263490556664102922),(221,13208413748962376736809),(225,10604478497),(231,126456253825191),(235,1612345298024603689),(236,1139544312226996437),(237,891425031574052344718489616454),(243,1540278906820018198),(245,1540279456911474710),(247,127006882013353),(249,7583760416),(260,15033663521),(261,1085496717980688557),(269,4612122917624391008288),(271,124523971651310819905626141),(272,1049465171377447046),(277,321),(279,1139547611231649965),(280,157783878352922),(291,1819516375354712104),(296,37783396411916696785518609),(298,1747572585400631313),(299,10551929453568162258958),(304,1558295504352788506),(305,544997683829014560),(306,123709554925713),(311,307043890381960378622180409382),(318,69953158878997602074465058027144151095),(322,74961887336297243738054773),(327,8080642294215360282803),(332,1094503917571096746),(337,103367400792108542871592982),(339,139102986379445),(340,544757696257672149702823518347),(341,134706416558269),(352,4612231007314788442144),(355,127248408177052279909048358),(360,972895730301067431),(368,4427475312559356477480),(369,9187573055923462529205),(377,1035949424760234190),(380,103915862712458),(388,1080990366620327975),(404,176479200444520),(407,74962293200719308108980422),(419,1504246261309063182),(422,1504246261309030414),(442,279801350429790208583092281358),(448,15637487750),(449,58830449360938),(452,1504246261309063238),(455,12765628834200420605963),(457,23878351220444054044270614),(461,136904298446881),(463,1396182411850997810),(474,32039854998553744164143110),(479,8855419053355559501905),(481,120410617782426),(484,60149335686491133622616095),(486,1504245711217672206),(487,86867257516055),(488,1288047087694594065),(494,17594266599438),(495,4868332949771883721548032964214798),(496,2066251526631850164238),(497,16926990841650492131688462),(498,2176950011520534855686),(508,436899746691670033),(509,436899747295789088),(510,1139547061341700301),(511,13577312604388663763017),(512,10551947470165627813902),(518,856689267197407851383156326406),(523,563016481593237611),(524,12987016787981636993041),(536,599232500292505204447992463560),(538,8929210537655118545042),(543,921139219441970303187357696050),(546,118211392684167),(548,34759827421229969580310534),(556,56826155070416369027793036),(563,563016481593032760),(564,30790016974870),(565,66528238829624),(566,432),(569,16644489248),(573,420),(584,7858853456289592868936),(591,8486484145493424693280),(594,424),(597,133605830647955),(599,35063091961364546388115530),(600,517946396431958042),(601,846853145309220565352855535686),(602,17594266632214),(607,10470162465),(615,3579078210303484485661),(628,12765561280205473407007),(634,123709554942097),(636,940939013525403965817992208413),(639,1504253408134668358),(640,846849518089030855946956030024),(642,827016490278240978391219650574),(643,53332220182560),(646,68727262158939),(647,12987070831177098764368),(648,3959832618),(649,6510018591),(650,7018560508610361091499881717309471),(651,208924122652764),(652,76473450479738995181469876),(653,4243233078744013463607),(654,4340945741489597362302450498011150),(655,75264266383184937822576844),(662,517972787932479526),(663,63779392733266),(664,20771641892937597656682705808196436000),(681,53332488618016),(687,616567590404884153696295239827),(688,73450877604221746274427030),(699,75264524642109967430238414),(710,1058470167649075334),(711,626472924476808986263375249577),(712,8855486620552029077654),(713,1117025214578606280),(716,544999334170386520),(717,563016481593196636),(718,3948067150369521065998),(731,9335174031210683580598),(739,2434178864865358158090130040651828),(741,33853944816841031007174696),(742,37480722275694266527842348),(749,86446239720617418101612558),(752,1121528812594897041),(753,9335174029561348718773),(754,8670983144970735247570),(758,4612167953621134778447),(759,68727597850716),(760,3959832602),(764,1139547609620979900),(766,9335137998015349202993),(775,111833718681875605451677746),(779,66524144861216),(788,76171219020334487509377181),(794,36272091640024608841080881),(795,76473708765689471985008826),(796,136905372541104),(799,1121529913650462901),(805,1139545409590984885),(806,940939006552453628518105178138),(807,9150688575523980214422),(808,1135041812513841332),(809,102266997989527),(811,282266651374322594358569009170),(812,940872213253386511607575150649),(813,4132543599405718667321),(819,1139547609419653289),(820,13651540942794041221170),(824,1121523865061097589),(827,7181131826),(833,127008760782983),(834,9335110968719057592490),(839,925728),(840,213856219643910),(841,517972787932512298),(842,216055242899462),(843,218254266155014),(844,213308745809960),(845,34456525915544702910005266),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,508966138030972960),(851,3221569574),(852,3547451),(853,29319845736439718850330655),(854,145686498721798),(855,3350797),(856,23575160390722379587903498),(857,3514641),(858,3547409),(859,1139547611097399374),(860,3186971),(861,56628540211214),(862,3318043),(863,27808651527870649867649038),(864,10588867998052820164634),(865,11621714496409299034126),(866,3383583),(870,213310893555784),(871,436899196801646618),(872,3318049),(873,2535578531972398459317549885915176),(874,216057524879400),(875,3959767066),(876,990912328437547147),(877,3187043),(878,1139543212647940268),(879,30829600882747125929402374),(881,3186987),(882,50031738748959),(883,32038674240282247750041606),(884,3350827),(885,3187015),(886,7969961829223347151006),(887,1035941176207327271),(888,1058466873409265803),(889,56628540162062),(891,3547439),(892,3186995),(895,3350835),(896,3383607),(897,5050894460773731803735194545209366),(898,932353985121222790),(900,3547447),(901,8633787858466026315806),(902,3383611),(903,76170591763467142023053466),(904,486447588594638874),(905,1927573078255288335),(906,458784),(907,8966104026351018393747),(913,3547457),(914,3219805),(915,195168951697480),(916,218258695880776),(917,104576031409769848825667615),(918,222656742391880),(919,224306009833544),(920,3285329),(921,66528037232672),(923,32039633637626512138633243),(925,3318091),(926,121510733004833),(927,63225878470682),(928,3481935),(929,3514703),(932,5132063720829772909830683879964879),(934,3318099),(935,3187027),(936,3318109),(937,186368428949510),(938,19109802627395240610011181250073182240),(939,1053928081825472543),(940,3449175),(941,3514711),(943,13577312604388730871887),(944,393248),(945,27506272503542194532073478),(948,3514715),(949,708172432675303145588157923360),(951,10551929453568162258970),(952,37480131907821365445066780),(953,1824024375511933004),(954,133049296560220),(957,542278793642921171429886263318),(958,1771076599854733148174),(959,27506272499040244306853919),(961,3948067152569081397327),(962,61661120461090940959932552),(965,1058466322848161951),(966,3449191),(967,3481959),(973,3416427),(974,32342381650910976496230442),(978,1549697656571709014030),(979,37480832969660159670714408),(980,76171477306278366437540040),(982,9298240006267967348906),(983,1139544862318485724),(984,66527433523256),(985,1085494518957400233),(987,3416435),(988,3449203),(989,62266542610603327629811734),(990,129758144356491),(992,9335137998015013822650),(993,91284894117785883143143462),(994,86446239810705903323439126),(996,563003285641101341),(997,73450766923757856256327884),(998,1032479775976032704315389599826),(999,132505983885488),(1001,4612208489316651565088),(1002,36573880323514957748928556),(1004,8707921659766498492554),(1005,508960090113040416),(1006,409860003831472150),(1007,127007485706375),(1008,1288072926284996630),(1009,29319845736440270149992480),(1010,596757829582484924594896044208),(1011,4243215057748501389391),(1012,508966136889868320),(1024,69521536658088626178605256),(1041,48384350666774),(1045,9187514500331408662735),(1050,1139543211708489904),(1061,9335151500564874297500),(1066,9150593984536427307062),(1075,8265105217604838694970),(1081,972895730904850567),(1084,132506923172013),(1090,12415934495),(1093,8043744286519219970071),(1098,8486430074260350001227),(1108,1121528813870399670),(1112,9187514500331408580808),(1115,75264598474125007253766312),(1118,716158662482206859),(1120,10552240204141474078734),(1121,12322934001327489499206),(1122,1360149212691685393),(1123,1445673074652561430),(1124,9150621011627119288416),(1125,1612416766616289350),(1126,10551947470165694996502),(1127,708176663915671796788658708502),(1128,9335174031211086225629),(1129,3449209),(1130,3088705),(1131,8264979067335235330075),(1132,1094503917638443206),(1133,132506923385005),(1134,3383599),(1135,1585320401054597151),(1136,13872496542763753201752),(1137,83022926962826),(1138,2892063),(1139,26297162157928485549760526),(1140,3088695),(1141,102266125508755),(1142,76473561187221736735260878),(1143,623994625882480176606483972252),(1144,157232243326993),(1145,1040451924875927757),(1147,1058466873409683663),(1148,8966171583096624423118),(1149,118761685901447),(1150,932356736584663174),(1151,111834973357709642949214290),(1152,76171514204273961841918163),(1153,3547423),(1154,1139547611231650008),(1155,1360143716006101034),(1156,133605495578802),(1157,71032730740470033236230158),(1158,175929444204576),(1159,1035914782559559695),(1160,2482463),(1161,13892698183),(1162,10551947470165694996494),(1163,73446855664506345344983054),(1164,1360145915297792014),(1165,91282533294887394091450382),(1166,123155906691105),(1167,4929197530297747504654025319661702),(1168,1094477525801844870),(1169,5132066196407619980652129329676442),(1170,1396182408629731366),(1171,1135043461982617785),(1172,1121523865061081256),(1173,837771247731761298),(1174,139104596893867),(1175,2629947),(1176,220455571390504),(1177,139104396075240),(1178,1139547611231568050),(1179,27649245216),(1180,1121530463808848073),(1181,3514721),(1182,17594266632209),(1183,1823996883291488266),(1184,2176931990524217401358),(1185,113812742217867),(1186,972895731307700371),(1187,623994323614131779297769799712),(1188,972895730905047175),(1189,120407060603014),(1190,102814874558598),(1191,3383643),(1192,1504246261309030431),(1193,12986944727088460570656),(1194,3416379),(1195,4612194978516896579613),(1196,3099395317540793450536),(1197,127008023109834),(1198,139103322218696),(1199,1139531116141191322),(1200,1094495120471548102),(1201,3481903),(1202,2176963526717664985094),(1203,1035927979517337616),(1204,8043618172539943247899),(1205,1441288232414609440),(1206,172635338530842),(1207,10551803340134145040398),(1208,139103322202272),(1209,1292581477405999126),(1210,117658348609675),(1211,29319698112917294823981070),(1212,28110587807869520008265734),(1213,139103053766856),(1214,1589819052812550214),(1215,3416445),(1216,3514655),(1217,1117015865104793657),(1218,8523382168583599734931),(1219,1139547611231617208),(1220,8523413693780991590568),(1221,139104395698349),(1222,542281209391555010140188172302),(1223,986407080079843475),(1224,98416693690502),(1225,53332488683552),(1226,1139547611231699122),(1227,1966129),(1228,1094504467595583658),(1229,26390829465614),(1230,136905372786861),(1231,29058531360),(1232,3416411),(1233,139103322177736),(1234,1139547611231748312),(1235,2914918868503589281814),(1236,139104395829424),(1238,990912328639283339),(1239,15975146110450277695502),(1241,8634112177563386011744),(1242,4612231007314721300560),(1243,287),(1244,16174620839),(1245,8486340030308973068315),(1246,132505715417264),(1247,3481969),(1248,1044962122311057585),(1249,172630506692634),(1250,17044175241230),(1251,34456525938062699905761286),(1253,1094501717876883671),(1254,1035947773277192231),(1255,1035951071812124711),(1256,139103321718941),(1257,986406530055766216),(1258,8389492828),(1259,716155363141926998),(1260,118208171532426),(1261,98967926169768),(1262,8117283551094550700171),(1263,1837521980254511180),(1264,1918659564040838266886),(1265,3947837442596651810822),(1266,1117024664621220021),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1273,26391097901070),(1274,119308287025286),(1275,9187573042178493685946),(1276,16643465271),(1277,265738769112760346),(1278,1117021362931564587),(1279,8892389103253648261258),(1280,129204025663563),(1281,120410415939723),(1282,8966176086696251818199),(1283,1612345298024710199),(1284,129207784136843),(1285,129207784038539),(1286,96723216208173269390852128),(1287,58827831918618),(1288,1139543212648317098),(1289,1053963273782313099),(1290,1139531116342493384),(1292,139100906021032),(1293,3481963),(1294,139104060407989),(1295,9335169527061702992077),(1296,1414193508872806426),(1297,1630362445917274171),(1298,9187573049875075080398),(1299,1058466323519627465),(1300,132506990731465),(1301,3948013107173992423450),(1302,1630433370859987042),(1303,16175136817),(1304,1080987069696835665),(1305,186372858675272),(1306,100948737442092447257190470),(1307,9335137998013403185290),(1308,517964540790104090),(1309,1058466323049865370),(1310,16107307057),(1311,1711436585461702748),(1312,9335169526511544410281),(1313,9298276039463032750258),(1315,8486470663288824971398),(1316,851282596570955932),(1317,76473524293741836055969961),(1318,100061396852759),(1319,1094495120404332698),(1320,995413729243398294),(1321,1044962121572728967),(1322,118211393175753),(1323,75264635322574959376261330),(1324,123709622509772),(1325,75264598429080214484648136),(1326,139103321710749),(1327,136904298930380),(1328,1504245711217672223),(1329,121510196510920),(1330,9298280542513307254996),(1331,123709890977992),(1332,12765561280206010277919),(1333,139102986346675),(1335,15827824379233628250182),(1336,486447589735653418),(1337,9335151511563212128460),(1338,428),(1339,17833685210871661313736710),(1340,1135043461982617789),(1341,7969961798984629567622),(1342,12765664862997775466522),(1343,74962034905763282190721184),(1344,8966113033551817031834),(1345,136905573728361),(1346,1139547609688113333),(1347,139104060383445),(1348,9150638968851158327395),(1349,15435489319),(1350,1008919576832491553),(1351,963886330949066886),(1352,1094495120471548054),(1353,1139539913039519898),(1354,133605831188693),(1355,1094498968963555482),(1356,129207314800838),(1357,1121530462063894697),(1358,136905573990569),(1359,118211594494102),(1360,9187564045425673248975),(1361,118209782145162),(1362,2515296122368783587787465577086982),(1363,995415378242396298),(1364,481935743771099215),(1365,563003285842837578),(1366,27506161805062804009533446),(1367,1121520016703504534),(1368,8634067138824709456076),(1369,9335174031209676570792),(1370,9335146996416430424203),(1371,1135039612953886941),(1372,503678055741790088286143465109240276279323),(1373,123709823836364),(1374,13356005721448725102666),(1375,7342596867239527432332),(1376,136905372786864),(1377,24181431311140196295327758),(1378,86871888756769),(1379,21476286520),(1380,1040449725517127830),(1381,57493472040896943377563325027922133018),(1382,127007485706326),(1383,13892804747),(1384,32039412254177976394047494),(1385,1139539913509396685),(1386,1139539913509298381),(1387,12987052816778052313120),(1388,9187564045424532250829),(1389,1058470170803519626),(1390,136905372410025),(1391,563003285842886688),(1393,62129386946608),(1394,76171292834334579537576138),(1395,6863008549520195027115),(1396,1932092074401251350),(1397,113812741644303),(1398,8855274888140710928435),(1399,118761685926023),(1400,73753441163577923699622035),(1401,8486475169637500305608),(1402,1035945575932575944),(1403,1657386792527863887),(1404,136904298954967),(1405,1035948325181448397),(1406,130307229155533),(1407,70730425516595134570651674),(1409,136905372663977),(1410,1121523315976634537),(1411,1292581477406097430),(1412,1121523315976364201),(1413,1121529913046130869),(1414,73450914556265487358607560),(1415,8560329705974331457736),(1416,1040455772629557383),(1417,9187577560622870315190),(1418,3758489632),(1419,123709487816849),(1420,1139547611231781084),(1421,129758143275051),(1422,1058472370632253645),(1423,136904298946720),(1425,1058470171944542394),(1426,1121529911972389045),(1427,12618090910408166268950),(1428,8892393606853006991505),(1429,9298276039463033012434),(1430,124830593980743725642899485),(1431,126039482375448200147853343),(1432,6863017555619065610390),(1433,62565896143685233074757654),(1434,27506272503543844001349638),(1435,1414190210337841178),(1436,981897982156300423),(1437,11437373169657520209951),(1438,534855082268526168386226962446),(1439,8707921672962785788108),(1440,1139544312227045589),(1441,132503232192657),(1442,409868250168680467),(1444,9335169526511208865992),(1445,98416425255046),(1447,8966135551550423122054),(1448,136905372827879),(1450,7018560560291902968517781446934547),(1451,133605831123122),(1452,43432857034774),(1453,23879015370781403396653070),(1454,826978101976098343806891646990),(1455,1053962173465329862),(1456,1135039612953886924),(1457,1842020078430904330),(1458,123623216985036756824997898),(1459,26297235985448724523532298),(1460,508963937866612768),(1461,9335174030110500790477),(1462,75264635318065312367788238),(1463,623994324019996184319509495980),(1464,114859759901112008570535968),(1465,9003105606939157643476),(1466,1117012018962473160),(1467,1450016),(1468,4206335084793312657414),(1469,123709823361169),(1470,123708816728209),(1471,75264635367604908268863694),(1472,981897982156300435),(1473,8892393559566422835232),(1474,202317723697232),(1475,9150287688078612226075),(1476,9298280541963685781725),(1477,8892398124191428870176),(1478,9187564043219535364128),(1479,1121520016971981005),(1480,8302021240799134081227),(1481,1040449725516931207),(1482,1139543211641249949),(1483,990912328840241299),(1484,8892127875780610080924),(1485,8929206034605582499975),(1486,1121528813870022824),(1487,15089999664377422553120),(1488,63779392602162),(1489,1288072926217846806),(1490,91282533493061179851276302),(1491,8120623136),(1492,19260702752),(1493,14020088509200773832755),(1494,37783396492986987569217565),(1495,1139544860908806301),(1497,9298240006267967611082),(1498,12987070831177367224352),(1500,76473450479738995382894798),(1501,33853797224878442478633000),(1502,33853797224871843798065196),(1503,990912328437940362),(1504,129207382008015),(1505,37783101318056363772248104),(1506,15033679905),(1508,1094503917570711699),(1509,30830486416546749686562822),(1510,76473745650166570851860680),(1511,124829708428950043334500394),(1512,9335174027361318961352),(1513,75264524642109967228846280),(1514,118761685434451),(1515,1116994974383554617),(1516,68727262290027),(1517,1040451924674601102),(1518,1139543212648267957),(1519,118211594018951),(1520,16175169641),(1521,76473745663670222505738424),(1522,7383693401798483610300883088785451),(1523,12987016787981905428497),(1524,409845160357371926),(1525,75264598429080764441837767),(1526,931039717331005828323848421448),(1527,25994783138088232987738118),(1528,139103053611165),(1529,9335137998565105172637),(1530,136354476007629),(1531,9335169527061367455961),(1532,12987016787981637378080),(1533,1008927827130237128),(1534,8929206035155875692742),(1535,1085494518957547718),(1536,1085494518957662409),(1537,1121523315976626377),(1538,8966203116541158547657),(1539,132506990485703),(1540,76171477315286115515269330),(1541,9335169526511208923336),(1542,1094504467595583690),(1543,1139544311555875029),(1544,1044962120432017577),(1545,1044962121573015718),(1546,1139544311555596466),(1547,59822521210098784730594229708680224808),(1548,335),(1549,116009685147786),(1550,708169410360627974136431861792),(1551,1085496717980950733),(1552,7564079388915934544008),(1553,9150593985088197378198),(1554,113812742332561),(1555,8892371099301170544844),(1556,21476286496),(1557,1630361895557636173),(1558,198465338834984),(1559,716152614832693386),(1560,121510397894811),(1561,8892371093253520957623),(1562,8966176086146227085451),(1564,1058466873409495179),(1565,134702188298408),(1566,127008761258150),(1567,121509928083654),(1568,73450951463264434129682638),(1569,1040450275608019079),(1570,9335137998014275797193),(1571,1139543212648243401),(1573,563012083009683488),(1574,463919145969901590),(1575,8929215044004330766538),(1576,8929282601297611768013),(1577,94909679945352030904270907),(1578,121510599188622),(1579,1121529912375042229),(1580,1139544861915750605),(1581,4612231007314787958815),(1582,108211921663782136048041991),(1583,8929264583050610270409),(1584,1135039612953878729),(1585,118761684885527),(1586,120960977158219),(1587,416),(1588,599233709292125307270466224332),(1589,76473487400253688167121097),(1590,121510733349021),(1591,66499000698567076326113426),(1592,9187514500331140137160),(1593,181974812164168),(1594,972895730502393991),(1595,8855419042361449373723),(1596,1044962122311057576),(1597,1139544862318362829),(1598,1121523315238314134),(1599,136901546647641),(1600,132506923630797),(1601,12618090908207934595091),(1602,1085496717980852429),(1603,172630506692658),(1604,136903762043084),(1605,8670987640872774353051),(1606,1121523315976560841),(1608,28723388447),(1609,8560329705974532849870),(1610,9298280542513307295960),(1611,76171514204273961841959128),(1612,9298280542513911234761),(1613,33853944816850376856010792),(1614,1139539913106604205),(1615,1094495670428213395),(1616,1139547610493149365),(1617,1139544860908806325),(1618,1139547609687875765),(1619,139104395591853),(1620,1612416766616059942),(1621,108208048433055081739894822),(1622,9335174031209408135340),(1623,166033839439910),(1625,9335174030111171772494),(1626,97318256050320),(1627,1121520016703463627),(1628,9187523510829668040886),(1629,1094498968963309715),(1630,9335174031210750632136),(1631,1085497268139040913),(1632,139104597278893),(1633,130306826453197),(1634,9335174031209609765079),(1635,123159866687693),(1636,1139539913509404845),(1637,1121529911972421813),(1638,1196798353319429846262175928238086),(1639,76473745663681218024734920),(1640,72846340961481884616433862),(1641,9187573055923731357912),(1642,1058470171944542347),(1643,1085497818096500936),(1644,1044962122311327951),(1645,1035947225669820618),(1646,1058466323519627468),(1648,9335142492817743012045),(1649,1058462474557808840),(1650,886441239347285044121161228386),(1651,9335174029561080512725),(1652,932356186828841099),(1653,932325396946477190),(1654,1139547611365736648),(1655,986399382491603098),(1656,13651153627726985224245),(1657,202317723664464),(1659,8929206035155875651785),(1660,13892935819),(1661,66194370657973198062354454),(1662,129207784562827),(1663,127007486197961),(1664,1711436585998639196),(1665,1121520015696437393),(1666,34456489031063754745643026),(1668,1053965468711075873),(1669,13892698187),(1670,1612416773058781282),(1671,932355637140144266),(1674,129206509101195),(1675,1094493471136735379),(1676,1121529913046376658),(1677,1121529913046393045),(1678,1094495119531794579),(1679,129206509478030),(1680,1135039612953886923),(1681,9187564043225576104141),(1682,129206509478086),(1683,111611974221965),(1684,9298280541963685626060),(1685,139104396075040),(1687,1139543212648243404),(1688,131951998935070),(1689,1090001416650145997),(1690,623996742093032377856529334414),(1691,1139544310817661106),(1692,121510196502728),(1693,544759813907237043329574289551),(1694,75263639076759851607670918),(1696,1089990971155439762),(1697,50031738830877),(1698,9150666051479267909830),(1699,100067437764751),(1700,1121530463137489065),(1701,130306021105862),(1702,1103514964244193426),(1703,113812943519879),(1704,1121514518809747640),(1705,5903674262249538740366),(1706,12322934001327489499150),(1708,8966090515553747280019),(1709,1121528812863414441),(1710,8966104026902922125513),(1712,9335137988668561154249),(1713,1139547609419415733),(1714,8486322015906839584791),(1715,139104932864160),(1716,1139544312226742453),(1717,9298167939323516395550),(1718,1085495068377948360),(1719,139103322202328),(1720,9335174030110165246157),(1721,12987588805058301231136),(1723,74962367014719950362837190),(1725,1842004685268148230),(1726,175929981050912),(1727,14020966716625668972576),(1728,26038665265),(1729,1824007878944710662),(1730,123709890822301),(1732,13429788193594314203180),(1733,27112407089),(1735,133605831155925),(1736,1094503917571219669),(1737,981904030141407378),(1738,118211393167499),(1739,34457448261756137867935784),(1740,120960977551507),(1741,9187564045425740357849),(1742,1117027412326662344),(1743,896304296508899468),(1744,708177871660773688811612012558),(1745,129207784546474),(1746,73450914551754191149842636),(1747,1121529913046163637),(1748,38884462676264129894350790795062362126),(1749,3948017612972643278877),(1750,409860003831472142),(1751,136904298438801),(1752,76473081472792229632860314),(1753,37782510941182860168790047),(1754,118211392708743),(1755,1139531116342476954),(1756,120410416398475),(1757,1094498968695120058),(1758,8966176092743297212554),(1759,623989789920897730672067838097),(1760,68727060914268),(1761,9298244509316563935374),(1762,8966135548799832473746),(1763,1058470170803470504),(1764,1711436585663029293),(1765,1094498968963571890),(1766,73450582456316567458594962),(1767,1040455772025569414),(1770,1139543211977072800),(1771,2176950014819271065606),(1772,1040450824424702118),(1773,986406529988247702),(1774,1040455773166624934),(1775,76473561110659443088392348),(1776,63145347823026137458639241922925191199),(1777,1040449725651321031),(1779,164380478373928),(1780,1302582),(1781,309519770017737199617038344206),(1782,15032655903),(1783,11437499272096421175334),(1784,127008023109774),(1785,1094498968694874259),(1786,128107534688406),(1787,175937967030304),(1788,8892344074404670046384),(1789,67706339863987692309151880),(1790,1040450275608436886),(1791,76472638732920062094139546),(1792,12987052816778924843040),(1793,1139547611231748280),(1794,21475098641),(1795,9335146996416699236506),(1796,123155906789409),(1797,1121528813870399654),(1798,1414162722278776874),(1799,1139531116678127770),(1801,986402131270672523),(1802,1040450824827379878),(1803,30829600828698431701794826),(1804,1035947225669755014),(1805,76473745663672971687288988),(1806,136905372827849),(1807,113260302041103),(1808,9335174030109829619916),(1809,113812943544455),(1810,409871001766641678),(1811,1058469622188712090),(1812,1008926173902356513),(1813,7600896314770914394139),(1814,8855274911783164182555),(1815,8264843959344266731547),(1816,216190376380383246),(1817,117580801518802893183508495),(1818,1540348726211133462),(1819,837756402579759239),(1820,9335174025712856965339),(1821,202317723697256),(1822,413),(1823,73450914551752541345202310),(1824,1094503917571063974),(1825,1094503917638443174),(1826,995415378779332754),(1827,1747463179698798632),(1828,1139539913509134509),(1829,12322906976431257542726),(1830,8966153565948462940307),(1833,7342524803598175551627),(1834,1139547610761625714),(1835,8634112154473641828406),(1836,1135028616763613340),(1838,1139544311086096562),(1839,7969961829223346978962),(1840,15101263905),(1841,133605831221461),(1842,13577348635934797389872),(1843,1139547611231699154),(1844,1085494518957547689),(1845,1085466478122467473),(1846,1121524965713928361),(1847,1139547611231527100),(1848,12765628834750780792858),(1849,819742001720664094),(1850,1139544860908757149),(1851,9187460452737296728210),(1852,1630362445917470779),(1853,9298140884736309698590),(1855,65894353330339971014918343),(1856,9663946783),(1857,8892398125847945208020),(1858,100616858067082),(1859,1121524415823773900),(1860,129207314800782),(1861,136354474958935),(1863,136354475982937),(1864,4132543606551738744881),(1865,120406858768467),(1866,1044958273215070297),(1867,175938504933489),(1868,1139539913106628796),(1869,8523391176882903441608),(1870,123709756276893),(1871,123709488201888),(1872,927841589400092687),(1873,8634067138824708964486),(1874,1013431426891849943),(1875,13208386729564038815782),(1876,13208337187767973437495),(1877,224308023345251),(1878,8966113035201688453262),(1879,1121523865061081225),(1880,9150666051479267508390),(1881,1117016417008943264),(1882,1062978719843827884),(1883,7018293135022669957784852675117087),(1884,1040455773166624950),(1885,9298240006267967209642),(1886,9150639029324163661929),(1887,1179697),(1888,13355924648408021327914),(1890,990912324679319686),(1891,8486484121854260568154),(1892,963879732268687506),(1893,1657456611516227663),(1894,76170591758938245439946782),(1895,136904298954956),(1896,9150404784419448447030),(1897,13872496542763753201720),(1898,1099011914909573335),(1899,1094495120471548039),(1901,8486430102296889712670),(1902,1085496717980836020),(1903,1094495120404078731),(1904,8043708259925788049435),(1905,8265123242997524987979),(1906,1094498968694907027),(1907,67707963312575267686416417),(1908,117659959279639),(1909,1139547611231617193),(1910,1116992773749678110),(1911,27505239328229385457360910),(1912,1117024661197946937),(1913,1117019163639873575),(1914,1094495120403939478),(1915,1094502817254269129),(1916,1094502817254269082),(1917,11437373169657520111647),(1918,1139544311555645621),(1919,21475762208),(1920,11437373171306787553299),(1921,1819518574713471015),(1922,1008919576832638991),(1923,1932061834408574990),(1924,594273484366512354084528578586),(1925,175929981067296),(1926,1121523864994152632),(1927,12322888959833724805134),(1928,9298140911124588765262),(1929,1067448230181216398),(1930,1080977170870697999),(1931,1824026575072108616),(1932,1139544311152943261),(1933,1837537373954220104),(1934,129207314800655),(1935,127007485730951),(1937,1914089222441812010),(1940,1099011914439549075),(1941,129207314800775),(1942,120410415964299),(1943,33853944816845430664527921),(1944,1751932692720738310),(1945,12618036865563303231567),(1946,5111783787106199810167836115632335),(1947,1139539912234213546),(1948,1085496716705767594),(1949,1085496717511073962),(1951,15101263965),(1953,8966135553199758000274),(1954,119856431841329),(1955,1751930493697449994),(1956,8670965129471573074093),(1957,12987588745134581940303),(1958,1121523865665241272),(1959,1139543212648267893),(1960,1139547611231649980),(1961,8855274878243026100282),(1962,75264598447103409489789108),(1963,1751932693525970950),(1964,1630427866926506043),(1965,891425031574052344718489354278),(1966,9187537015030876397771),(1967,132506252083360),(1968,9187573052624592257192),(1969,1139547611231117459),(1970,17833574498879822037737478),(1971,8276109519629990815796426610901030),(1972,16107307040),(1973,123323420671523352985853984),(1974,8966103982366392066137),(1975,136904298823840),(1976,136904298463389),(1977,9335174031210683621558),(1978,8195009592078595304595239553302568),(1979,222653185146895),(1980,14316033520725496619046),(1981,950361788171845811),(1982,139104396075184),(1983,132505983983792),(1984,9335174027912148689113),(1985,1099011915513651410),(1986,4612122918723365797937),(1988,3173083196499941277706),(1989,777460801234050365134383431720),(1990,8892109854235006476430),(1991,139104060121269),(1992,76171514204273961841959112),(1993,1139544311555612853),(1994,9335147005214604058805),(1995,132506654941360),(1996,9335174025712856998109),(1997,12322906976431257542670),(1998,7261399777570449922909246547361830),(1999,33853944816841031007215656),(2000,33853944816850376856051752),(2001,9150598491436738052296),(2002,7181131802),(2003,123709756252305),(2004,10551947481162623221791),(2005,234214120738668559),(2006,1504311682318065695),(2007,13355929156955451023419),(2008,9150620967646654177296),(2009,8043618185727237677083),(2010,9298276025712023183453),(2011,132506654736553),(2012,7707625162205849375140690553921585),(2013,1117015862554853409),(2014,9298280541962477576307),(2015,463914196288331787),(2016,1711436585662947419),(2017,1630361895557537869),(2018,13208332681419566997559),(2019,1121528812595151024),(2020,58827831959600),(2021,9187577550176570228920),(2022,136905372278929),(2023,16644489273),(2024,32439284400170),(2025,8634112156672665083962),(2026,76473745663672971553325268),(2027,544988887064903712),(2028,9335110971468507898056),(2030,11142315362309506523184),(2031,16174678121),(2032,200662080110598),(2033,14315218390085811142728),(2034,138546586230899),(2035,15053083657681976754216),(2036,1932087675817869326),(2037,8043708243427744768027),(2038,1094495120403849351),(2039,1094503917571219660),(2040,104576326557677776622018591),(2041,29058400273),(2042,11878727712),(2044,10604380193),(2045,66498483964537087903039633),(2046,1013429227062821006),(2047,16106586144),(2048,132506654679185),(2049,8670987641972487307402),(2050,132504641413265),(2051,262161),(2052,131956428505120),(2053,1966112),(2054,13872496536165609562167),(2056,1117005969499996217),(2057,1515552),(2058,1932092624492707862),(2059,111829881506892948957519927),(2061,86867525984283),(2063,240187873893867318274211004422),(2066,13208386729564038815799),(2070,74962256293718160368271494),(2071,94909827478753528142594168),(2072,1080992565912535083),(2073,708177872841491411418101317646),(2074,927843788423381007),(2076,76473745668175471400419512),(2077,10603995169),(2082,9298086840441269624910),(2083,13824679951),(2085,131947905556559),(2086,131955220553809),(2088,114857251103395488465649742),(2090,9335137998015013798060),(2092,9298140900131283918875),(2093,1094495670428688586),(2094,1135035761441079339),(2095,1058470170803527819),(2098,113257281757265),(2100,168777115385871),(2103,1040455771018895529),(2107,85765866643483),(2109,8043618171438351753274),(2110,8486484144393913065499),(2116,1414162721943052317),(2121,9150593984536695742522),(2122,981871590654828571),(2124,67706339863981644793864328),(2130,76171182131347190535807123),(2131,986399382491603083),(2135,129206508986507),(2144,1139531116342124698),(2145,1035914782559707169),(2147,11544100917),(2148,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94e2a48285103d 0x1f440488f3f0cf5 0x208412982859c7a 0xa16142882084a7) (w 0xa6e2148f291cbd 0x91458b8e810ec1 0x2e410f869b100e 0x249415e85710ae6)) (q (w 0x38f423d870904fa 0x202414d881308da 0x18c440e83191f9e 0x6fc14286230c4a) (w 0xba440f88210122 0x94c18b880b0b2e 0x131c29c421f902e 0xc8c33d8253830a))) (q (q (w 0x3ddc120427d9f9e 0x1c8c3e8827c850b 0x9f6410846d1c7a 0x187c063817b01e9) (w 0x10a45488ed71d3e 0x1f4214dc09109c6 0x16ec403867d165a 0x87c40685931b0a)) (q (w 0x188c14d8813098e 0x9f4312881d0a66 0x87e048881f1042 0xbfe6ac8d950011) (w 0xa6c00d88fb043e 0x188c312881d0a66 0x207c410809104fa 0x3c485781a4843f)))) (q (q (q (w 0x299c57e85090f52 0x246ca85931b0a 0x2444a4853b1a2e 0x208440f8775043e) (w 0x3bdc30140f1898e 0x20743b0801b0486 0x27542f781850b76 0x131c07888010a76)) (q (w 0x14cc410881f0122 0x87e57c80f18122 0x1f8213ec17b1011 0x3640c2880f1752) (w 0x9f400d80911522 0x3d3400d82d51522 0xcc42c48c990a76 0x3c4048821f1002))) (q (q (w 0x9f617f8c98843f 0x231a14dc08f0349 0x5ec4048323020e 0x19bc16a80d9030a) (w 0x14cc2268457155e 0x37a2083c0910a76 0x29c14d80930d76 0x32dc12183eb00d6)) (q (w 0x201c083833711de 0x9f44588d851026 0x87c299853b11f6 0x3c6048881701e2) (w 0x272a083c35900a9 0x1604668421f92c2 0x113410f8bfd14ce 0x166a10fc53308ee))))) (q (q (q (q (w 0x90c5d6427d8b76 0x9f42ff429b830a 0x207464b881f0536 0x299c40388131396) (w 0x131c10f83551b0a 0x3c441085330a76 0x306472540f18122 0x9f64d68ec4843f)) (q (w 0x139400d88fb05fd 0x244078853312ba 0x5ec5f488088537 0x204c29d80d9030a) (w 0x14cc27284fb100e 0x1f520bdc0f10122 0x3f0c10c82970c4e 0x155c2cf8611103e))) (q (q (w 0x286c3dc866b1c96 0x1d9431187410f1e 0x5d4257879d0ece 0xe2c0bd8479080e) (w 0x203c63588190a7e 0x2ff467b833906f2 0x25742638817103a 0x24429984e51026)) (q (w 0x14ca0bdc29b01e2 0x244078817b09e6 0x3c40488d6e82f7 0x3c462f89a285ff) (w 0xa6c17f817b0122 0x266440e40f1a016 0x24147cc89a482f7 0x24473080f08537)))) (q (q (q (w 0x70c27d85368123 0x6343b040f1830a 0x9dc00042ff84b2 0xeae3298672867b) (w 0x128a1d9c44f14e5 0xfd62e88c47150e 0x68c40480710fd5 0x1c42038c18514ba)) (q (w 0x20641c58a870b76 0x201c084809107ea 0x23b440980711026 0x128c6ce895d0896) (w 0x103e40780911d66 0x27e416f82dd1b2d 0xbbc10b826114fa 0x1c8c35487690646))) (q (q (w 0x11b453a8d430ec2 0x61403888070212 0xe2c0488811103e 0x36ac40340719026) (w 0x1c429c84c709f6 0x3d62038c8191026 0x205c5148c930b76 0x12943ad8a1b1e66)) (q (w 0x1394558840714ea 0x103c198837d00e2 0x24440883f51032 0x1c6240881b101e) (w 0x206c0388b6b14bd 0x151c60f8da480e3 0x12044948e8a881f 0x125e720881c8927)))))) (q (q (q (q (q (w 0x121c2948b350711 0xd0462681e7095f 0x12ee53a875b0e86 0x15fc40d906519e5) (w 0x159c2b5900d103e 0x1f1c279c81709a3 0x14ae71e84bb0f56 0x5c6292846102e1)) (q (w 0x2ab403f83430699 0x14a4241852502ea 0x132c3664525890e 0x2dc0b844cb8992) (w 0xd04799852503ce 0x3c3c03f84ba82e3 0x1da40b8852908c2 0x5c653a87430eb6))) (q (q (w 0x2cd225dca35030d 0x38cc1e6838b18ba 0xfc429386cd0db6 0x24ec3c784bb07e6) (w 0x104453a84a50ed2 0x29d43a183410812 0x103440e4409902a 0x14f41f985271b8a)) (q (w 0x6fc19c855d0976 0x60c40580ff08fe 0x3bc044831b0632 0x14de2038185000a) (w 0xafc7bc80c10d21 0x3640df8fbf057a 0xc6c523880d1016 0x153c1e984070632)))) (q (q (q (w 0x40ec23687090dee 0x10244088537102a 0x29d449d87690e86 0x27481d84a50f1e) (w 0x145c2da4409902a 0x7dc40c8f4b1efa 0xe141c584a90486 0xd141e6823f0482)) (q (w 0x1f44204807f0382 0x38f43a1893b0dee 0x102640a8a7508da 0x11dc4ec81811ca5) (w 0x12040b8881108f2 0x205481d82090812 0x5c62038185013a 0x367a0c0c2a913b9))) (q (q (w 0x205481d8085030a 0xaa6104809d00c6 0x2ac05781ef13e9 0x21403182a908ee) (w 0x5c440b84070006 0x40ec0c2809d0412 0x12b42f841ef902a 0x9cc53a8743079a)) (q (w 0x20642a38ada8553 0x1d0c1e683850716 0xaa440e840994ea 0x2408e818300d6) (w 0x276423f833906be 0xc6c406880b03de 0x205481d82090632 0x5c440b8407030a))))) (q (q (q (q (w 0xaa607d88bc83df 0x1e4257901f0975 0x104440e840900fe 0x29d43a18e3d0eee) (w 0x3de47ab86a68813 0x13440da82bd063e 0x102419c834308ca 0x104c1e98319101a)) (q (w 0x1c2437b8171102e 0x38f43e387ab08da 0x7bc15488111016 0x27440a903b0412) (w 0x7fc08b86d682e3 0x5d41ea8186822f 0x5c19d86910996 0x1da429281eb0276))) (q (q (w 0x45c3bb87430eb6 0x3e6a08bce3d14ea 0x3df440c8aa90a4e 0x26bc121824d1036) (w 0x39bc40e41ef88da 0x7ba1eacc890687 0x60c0358a750e86 0x2405a811713ae)) (q (w 0x20420f7d03b030a 0x276401480270a56 0x2c044818301b2 0xf4c18d880b03de) (w 0x11a20f7d03b030a 0x3544139840993f2 0x13f4152881d086e 0x11640aa801b17e2)))) (q (q (q (w 0x18c15480d902b6 0x202c0f78007117a 0x129c0c2903b0636 0x1744765415b87a6) (w 0xe2c40c868d0b76 0x1eac3b484c704c2 0x3fc71e8a7500e6 0x9cc5d0415b82b6)) (q (w 0x1a1c40e862303df 0xc842dd8fcf1632 0x11b4391824d15ee 0x2062152ce3d0f56) (w 0x17fc2dd85d11f5e 0x202c152881b04ba 0x2b1a12ec4a51436 0x2a6c05982a593f2))) (q (q (w 0x2fc415581530066 0x129c405825d0036 0xc4418781b307a6 0x17c2019c46d0e46) (w 0x204408b8271022a 0x40ec18d880b0066 0xc64406815b030a 0x40ec104831b02e2)) (q (w 0x172a019c09d102a 0x383412682450492 0x16ec2da81f71fa2 0x1aa41c283871032) (w 0x11b45558aa913aa 0x208418c880d099a 0xc6c40581710066 0xcda019c8152076))))))) (q (q (q (q (q (q (w 0x367a08acc8913ee 0x2208bc3ed00ce 0x367c03189d91aa6 0x54e0468c251b6a) (w 0x151c0adc3b107d5 0x97619c8c2482e3 0x5c440b81bf0aba 0x129c29e9017103a)) (q (w 0x12943c7880f011a 0x20720b8c47b0f72 0x2942f382ab8b6e 0x149c294881f1e26) (w 0x16c42dd8b851cca 0x32bc7ee81f71032 0x2340c285e9049a 0x29640581bf2076))) (q (q (w 0x20842dd84cd13a9 0x8441d88a110b62 0x45c2538f8d07d6 0x364294819488b3) (w 0x4742dd8183170a 0xec400480651d6a 0xfac78f83391b3e 0x40ec0468117184a)) (q (w 0x206c0528817030a 0x2044154817108b2 0xc64406811702a6 0x11b437b808d1016) (w 0x29d43ad8e3d0f56 0x82418d8033101e 0x20540c2809d2076 0xecc5ed4033894e)))) (q (q (q (w 0x208440b84f12182 0x17a412685bd1fba 0x2e5a032ce891032 0xde4004833718da) (w 0x206c2fd8c250042 0x286c2d185bb00ca 0xe1423684a50dee 0xfac08b880d0402)) (q (w 0x3a240c183191032 0xcc4098123011a 0x82418d880b0552 0x61404e88152076) (w 0xce41a084f280cb 0x203c2038c1b03ce 0x387415240a581b2 0x31b44ea85bb0bfe))) (q (q (w 0x43042608821098e 0x1eac3e3875b014a 0x11b471e8a750e46 0x40ec18d880b0246) (w 0x37bc11982ec814b 0x16ec4ea415384e6 0x131c27885ff1042 0xc7c0a9881d193e)) (q (w 0x2405a89af0486 0x1aa40c1806b0112 0x48c23680a50e12 0x61481d831b1016) (w 0x2f0c1b384a0814b 0x380c410863d09aa 0x7bc40e4171902a 0x131c2608171080e))))) (q (q (q (q (w 0x19cc3368f4b0c46 0x3f3c16c82d71d2a 0x15ac57b832105aa 0x2b8c39187770f56) (w 0x202c40a846d1c7a 0x206c832881b049a 0x48c18c880d014a 0x204415480331026)) (q (w 0x205481d82090636 0x196032880f013a 0x376c0c1842b185d 0x9cc28840a593b2) (w 0xea402e881d03ee 0xe043004171986a 0x90c12680a91036 0x5c440c80031f92))) (q (q (w 0x2034052808500c6 0x204c09180650632 0x82418d880b0066 0x20540c2809d2076) (w 0x1966e5881c8067 0x2072052cfef1409 0x1bc1ef40a9965e 0x21644e787f901ca)) (q (w 0x33e06784c082e3 0x7be13a826b13c5 0x82634887911eb5 0x34d2152c0911021) (w 0x3ff429d42a99b86 0xf7e27284c08767 0x207222cc6211039 0x29dc1764147828e)))) (q (q (q (w 0x14f4304845888cb 0x39415244a9880e 0x12be620881c895b 0x207225dc3770acd) (w 0x20420044d1926a 0x13ce00d8b188803 0x358a25dc5850975 0x3c1c53a44fd9912)) (q (w 0x1496726881c8a2f 0x17c403987d11755 0x267445b45279c7a 0x145e04085168a53) (w 0x22ba290c5210065 0x1894297452b9d7a 0x44c17745378822 0x4441c682608aeb))) (q (q (w 0x16de0868b548b5f 0x17ae60486451f05 0x19ca2f9c5470c7d 0x10a440e45fb9952) (w 0xa4630282908853 0x207213fc27f1039 0xa0c40e42818502 0x1886321881c8507)) (q (w 0x207230ec61d1039 0x187c40e461b8c36 0x151e2a3881c8c3f 0x1532321c9211039) (w 0x185440e454d8c0a 0x186630c881c8c2b 0x10da309c6131039 0x18ec40e44378c0a)))))) (q (q (q (q (q (w 0x1906320881c8c77 0x207220fc41f1039 0x109c40e44238846 0x10be217881c884f) (w 0xa32216c42d1039 0x18f440e428d8c0a 0xa26144881c8c7b 0x2072143c2871039)) (q (w 0x18142a54645949e 0x194e3028a648a97 0x2072388ca971039 0x2c6440e47659656) (w 0x1dd6592881c8ecf 0x20723cccb411039 0x18145fe479d9812 0x1e8e607881c8f3f))) (q (q (w 0x20723d4cc051039 0x2a5440e47d591b2 0x22de5ab881c9003 0x20720ecc1d91039) (w 0x181464b48c79a36 0x23b6669881c91b3 0x317a477cc0d1039 0x258440e48f58c0a)) (q (w 0x24d63028c689243 0x20724b0ccc51039 0x1814627499998a6 0x26ae5b9881c9347) (w 0x20724d6cd171039 0x347440e49b198ae 0x272e3028c509393 0x20724ebc60517ed)))) (q (q (q (w 0x363c40e49d99aee 0x285e6ae881c93eb 0x207207ec60501f9 0x327c40e4a359b22) (w 0x293e6e6881c948b 0x207252ecb131039 0x369c40e4a6595ca 0x2a1e703881c94db)) (q (w 0x207254ac6051929 0x398c40e4a979b4a 0x26564ca881c9537 0x2072521ca431039) (w 0x3b5440e4aa9961a 0x2ad655a881c955f 0x2072563cdbb1039 0x380c40e4ae1982a))) (q (q (w 0x2bf6665881c95cb 0x2072580cdc51039 0x32f440e4b0d9dbe 0x2c5e77c881c9627) (w 0x207258ccef51039 0x3d4440e4b219dfa 0x261e4c3881c964b 0x2072595cf951039)) (q (w 0x2c2c40e4b2d9f26 0x2cbe7a1881c9617 0x20725a0cf731039 0x181432742998532) (w 0x2d1e7c1881c8c9f 0x20722c7c58f1039 0x32ec40e4b4d9be6 0x2d5669b881c96a7))))) (q (q (q (q (w 0x34ca31bc6050c6d 0x181450f4b578c0a 0x2dae3028b9a943f 0x207238bc7171039) (w 0x6c40e44ab8956 0x23e647c881c8037 0x20725b9d05b1039 0xb1c40e47cb8f96)) (q (w 0x2563028094858f 0x2402092c1251039 0x181421849018c0a 0x2e167ea881c8863) (w 0x20725cbce671039 0x234440e49a5934a 0x2e6e667881c91a3 0x2072328c6050ca1))) (q (q (w 0xb8c40e4bab9c86 0x2eb63028ce085c7 0x20725d8c6051a81 0x397440e45618ac2) (w 0x2f0e3028d4c976f 0x20725e3cead1039 0x346440e4be997d6 0x10d6302843497d7)) (q (w 0x2072117c22f1039 0x32b440e4bf79ec6 0x2816502881c97fb 0x2072525ca4b1039) (w 0x3d5440e4a819502 0x302678c881c980b 0x207231fc63f1039 0x3bac40e4ab39566)))) (q (q (q (w 0x303e7b6881c981b 0x207260acc351039 0x3ca440e4c199dca 0x245e48b881c9837) (w 0x2072617cf611039 0x2f8c40e4c359b7a 0x18163028f9097c7 0x20725e4cbc91039)) (q (w 0x3fbc40e4af195e2 0x296e52d881c986f 0x207248fc91f1039 0x27dc40e4905920a) (w 0x2d3e5a7881c93ef 0x2072548ca911039 0x289440e4c419c36 0x157e2af881c944b))) (q (q (w 0x2072624cfed1039 0x242440e4c4f9c7e 0xa6e14d881c9213 0x2072207c40f1039) (w 0x29440e4115822a 0x31466b4881c814b 0x2072279c4f31039 0x17ac40e45298a52)) (q (w 0x17ce2f9881c8bd7 0xbc240ec6250cbd 0x134e08484d30c9a 0x572326cfcf1629) (w 0x1774325415d80ae 0x3c8a325c68d0d16 0x2204629c4a50a7e 0x3b1c2d04c5790fe)))))))) (q (q (q (q (q (q (q (w 0x31762528a1b14e2 0x317e4468489112d 0x29c64328a7110d1 0x31a617185491615) (w 0x31ae437852d10d9 0x11b4354826d190d 0x32563df843e991f 0x211a64bc27308d1)) (q (w 0x283a64cc8310316 0x188c2354a0f84e6 0x112c4d14c9f8c3e 0x1d6423d49a3897a) (w 0x10453e4cad964e 0x132c348811102d6 0x38c283899306d2 0x1da44c08cad01ba))) (q (q (w 0x32c30f4cb194ea 0x32ee5228ea28197 0x32f658185891251 0x154a081c39d0205) (w 0x8a441a4cc5899a 0x20d62ef822f1caa 0x332e2ef898b0d19 0x11ec4698be10cbd)) (q (w 0x3eec2ef86890c46 0x2f8412d8ca697c3 0x14ec240846a97c3 0x1a243118be1103e) (w 0x27e44c581850bbe 0x209c0cb886a9317 0x333e0c28d6697c3 0x2e5265fc589197d)))) (q (q (q (w 0x32fe2ef8cbf17e2 0x262e4c58ccf0065 0x12925ffcc0717fd 0x334e2ac8cd18f1e) (w 0x1efc3cb8c17087d 0xb5c16c89310d42 0x197c46a8322887f 0x2ddc3e747bf85b6)) (q (w 0x305e3bb817891ab 0x329c121898b0ec1 0x329e4fc87149317 0x214442b8dad1075) (w 0xdde1bb8dd899bf 0x11da670c4fb0065 0x33ce0558d9f06fe 0x189c0ba8aad101d))) (q (q (w 0x11ac3b480df01ce 0x5d62088a75195a 0x2ac07d804b0305 0x2340ba404b8f0a) (w 0x3acc1b382af0096 0xdfc29d84810caa 0x14ec7b78fcf103e 0x12fc01981c3030a)) (q (w 0x70c6f482af1022 0x257440984f514b2 0xcc27284f7097e 0x12e67084c70386) (w 0x3bfa07dcb070271 0x31c58c41758652 0x31e52780650956 0xcda194cb430159))))) (q (q (q (q (w 0x307c2e881d917fe 0x311c49c41d98a8e 0xd9e2e88b130c76 0x12ae20584470a5d) (w 0x13d61b8833f0aad 0x132c37584110a01 0x1e163918efe8a03 0x3ffa146c29f0519)) (q (w 0x3ed445049398066 0x11b43918320949f 0x2f4c2bb8fbc94b3 0x2c4e263802e960f) (w 0x96620182590be9 0x2472471c08f11c5 0x1bc1ee4bff99d6 0x24448e4ce18fd6))) (q (q (w 0x250c06c880919c2 0x32423889490012 0x32401080f69287 0x29d24a1c94301ef) (w 0x28f41924ae995d2 0x250c23a8ec899c3 0x23ec07a49438192 0x3dc23880c91286)) (q (w 0x23ee3b4826081ef 0x3da4a1c021151d 0x12dc7224ceb8636 0x250e675894299eb) (w 0x11d407780c911f9 0xfba47ec0f71286 0x11d454748e391c6 0x238a014cceb0052)))) (q (q (q (w 0x3dc47e80290192 0x32610086f28053 0x106a07bc4370035 0x2ba421d80bf0ea6) (w 0xf403e8341189a 0x18d220dc3dd096a 0x370438a8761088e 0x11bc70c443797b2)) (q (w 0x2f9c7f9878088eb 0x63e0c784c3098e 0x27c0b5814300c1 0x1abc53a86b31302) (w 0x17d42e085bf0e5e 0x18612783750882 0x5405b86ad0019 0x8fc09c816b0142))) (q (q (w 0x1ed437b89030d6a 0x93c20c817900c2 0x3471e8776801b 0x1bd4359809e801b) (w 0x80c3be88c50076 0x36035800d049e 0x41a01dc2b51629 0x27e69180619912)) (q (w 0xc9c050c2431ef9 0x321461b414385b6 0x115c052424f8a8e 0x1ea460f8aaf066e) (w 0xe8c4ad40a58a8e 0x34bc69189d6864f 0x125a1bac1070ba2 0x151c59144198392)))))) (q (q (q (q (q (w 0x18d62a38eb88beb 0xe8c50a8a27142d 0x282426146ad8852 0x26c40d946af8752) (w 0x1ad646d86b39ab6 0x3df2207c24f081d 0x1ecc5958a1113b6 0x6c474246f58a8e)) (q (w 0x241463d8c888ea7 0x12045b8477d8c76 0x368c3ef83ac8f53 0x2c0415082fd1b8e) (w 0x1f540f4861b08b2 0x151c34180050006 0x2a6a150c4970396 0x90c35347b58a8e))) (q (q (w 0x368c74185ff03ee 0x10cc61a833713b2 0x1f540da82a10f6a 0x125c00180050a8e) (w 0xcdc1e285328543 0x1614617863d0cca 0x7a42a382a114ba 0xa8624b81cb0faa)) (q (w 0x1f7e15085471b9d 0xeb2462c42717d5 0xb2c22c48db87da 0x22da471c4970a8e) (w 0x1f7c24b85470596 0x23f4168843291fb 0x151c6d18c3711c6 0xb4600387df092e)))) (q (q (q (w 0x3a0c2ca833114c9 0x9fc5858b2d116e 0xb4402d88ef1b8e 0x125c3ea81e90a8e) (w 0x1afc40942d18fbe 0x131c27d880912d2 0x14ec346831b030a 0x11640358a43080e)) (q (w 0x236c2d581b1044a 0x2456d8211050e 0x35142ca8331062e 0xa843ea81e90a8e) (w 0x89616884970fbe 0x11643328d390a65 0x161461782cb0c3a 0x290a0f4c1e90a8e))) (q (q (w 0x89416586f50ea6 0x1f5424b854703d2 0x220f4c2d10fbe 0x1c12112c8b7050e) (w 0xc6c33f850904ca 0x30dc02a89ab0a66 0x5ec14c8da3075a 0x1f7c168822503d2)) (q (w 0x1e7202ac5470542 0xb0c61d8f4d0bb2 0xcdc61e817b038e 0x14ca0f4c5471b46) (w 0x32e43ce42258cfe 0x2cbc21981e9044a 0xd541d689ab000e 0x5ec19b835106f2))))) (q (q (q (q (w 0x151c6d18c370532 0xe9c554417b80aa 0x3ac42ca802b0012 0x7a62a385e7035a) (w 0x368c112cc370a65 0x5ee2a3817b1002 0x200433f801b1355 0x2a6c19b42a18a66)) (q (w 0x30dc2a382a106a2 0x39fa150c0550bae 0xcc429982c388de 0xa843cc8b3f095e) (w 0x338a165c54700aa 0xbe422c42d186a2 0xb4425782cb0d1a 0xa843cc88ef00b6))) (q (q (w 0xa860bd80550a8e 0x1e7457c86651551 0x1542a382c30c36 0x22161c5330542) (w 0xcc416142cb885a 0x151c1688b3f095e 0x151c54d88ef00aa 0x6bc13f8c7885a3)) (q (w 0x71c14542f98a8e 0x151c5d582f91b8e 0xcdc1e582c285f3 0x23aa161c7b505a2) (w 0x30ec63c8b2f062e 0x299430089ab03c6 0xcc461e837906aa 0x16ac15080550a8e)))) (q (q (q (w 0x1ed40bd82d1044e 0x2024473880a83c7 0xc5c29c817d030a 0x33f41e583392006) (w 0x151c1ac8811066e 0x78c16183eb00d6 0x5ec16885ab00aa 0x190c22c417b8f6a)) (q (w 0x33f40bd9003080e 0x78c19b82c306ba 0x1562a380550f6a 0xcdc0bdc5851251) (w 0x1dc088816a83c7 0xa8600d877c844f 0x14d2161cba90241 0x10ac6ed42d189ce))) (q (q (w 0x130c6cc8136874f 0x12be25b8a50826f 0x285225bc90f0ddd 0x19122cac337083a) (w 0x114c611467f8746 0x274c52846bf88f2 0x1bd608988128ddf 0x271a118c2310241)) (q (w 0x95c15f8efb007a 0x1d4e48187090ede 0x163e2c78e6d15c9 0x26123ccc9f51709) (w 0x9243d347b581da 0x290a3d3c21d049a 0x179450247df8a8e 0x2b4c61b45e58852))))))) (q (q (q (q (q (q (w 0x37f2400c5471522 0xb2a46dc337186e 0x16c5fa84791886 0x23bc1cc84f31b46) (w 0x236c40080550bae 0x2282165c5470f46 0x1ec2279c9830f62 0x293c431880185b6)) (q (w 0x215a3f1c7e3099a 0x13cc3f188971002 0x308465a85fe89e7 0x23bc1c284f3030a) (w 0x151c6d189d90ba6 0x13ce02a87d50ad6 0x1f02332c66514b9 0x13cc2e8868d05ee))) (q (q (w 0x10a407b866513b2 0x72c00e81c9080e 0x1f5424b847f1b46 0x120451a8c371be2) (w 0x310c1af8683186a 0x762a38003000a 0x1c2168b4f0f39 0x279417c44f38a8e)) (q (w 0x6bc81646658516 0xcc41e386651486 0x151c580841f11b6 0x11e2332c01d09e6) (w 0x1a0e61b88db083e 0x241e3905f0cc9 0x13cc34185470ba6 0x242c63b4665803a)))) (q (q (q (w 0x28c451e8f091c3e 0x41bc0fa8ee7015a 0x290c0d9831505f2 0x20242a38a0b00aa) (w 0x90448885da83eb 0x3b9c0ae89470102 0x6d43118a79055a 0x6bc13f8eb10c3a)) (q (w 0x199418d880903ea 0x33f40268a810ba6 0x16c106820f11de 0x74279800900ae) (w 0x1a0c6d181f7066a 0x6ca026c0550a8e 0x15e2a38b091616 0x2c04237863f1809))) (q (q (w 0x83410780571b9e 0x368c00e80070742 0xb2c02685470d06 0x7340d68ae680af) (w 0x157c22c8bab0506 0x242168c19169a 0x368c00e804d00ae 0x13616585470d06)) (q (w 0x2c3458c899100c9 0x743418da3009a 0x3bc438a404d8a8e 0x15e71e87191dfe) (w 0x16e441901103e5 0x57603f80790d21 0x7ce28b80431e8d 0x1d4a0fac19d1aa5))))) (q (q (q (q (w 0x11b458a807b046e 0x2f2a106c0e507ba 0x121c01e810d0026 0x32b41ee84b515d2) (w 0xdac32e427f8822 0x1d7a141c5710aae 0xb2e2dd86811506 0x2d1a17ccbb917b9)) (q (w 0x132a18ac5eb0c42 0xfcc11383a19e8e 0x29d428389931302 0x132c1b5821e89e7) (w 0x120c556421f8a46 0x14622afc4870aaf 0x37d460942f985f2 0x9c1af84968a33))) (q (q (w 0x8d44b7401d803a 0xc8c0ee8f8a804f 0x15c639186a9064a 0x2a622edc6c112dd) (w 0x1a9a1e4ce890792 0x12944b189ed1f56 0x188629f88ae8bd7 0x1ac4d7831f02a5)) (q (w 0x13231fc1850306 0x2f94760466581d6 0x57c4b446818716 0x3de07b8e448d07) (w 0x1eea0c5c18b099d 0x14450144cf82be 0x40bc24487f88d83 0x1d644aa824b0276)))) (q (q (q (w 0x204423d8c670ec2 0xd447098a670386 0xc5c14c8db11712 0x101c32284c30636) (w 0xf9c19c8cf91e5a 0x1d4e1d284c50846 0x1fb23afc9b712dd 0x401c3f947bba00e)) (q (w 0x70c40487bb0ebe 0x1fe402c88028ebf 0xc121824b1f8e 0x1d7c2738bff0ec2) (w 0xfac035875315f6 0xc5c00380031e5a 0x131421186450636 0x84a3a9c3a50986))) (q (q (w 0xdec02e80ad0446 0x21c8578ce900c6 0x1d4c18b8f69074a 0xc6c1d284c30e7a) (w 0xc5c035875e815b 0xc6c0568a03010e 0x1ff40c7889c815b 0x417446e8c4b1236)) (q (w 0x33844f987192062 0x131c0358087147a 0x1ef41f583a50986 0x2b455a83370796) (w 0x108c39e8753062e 0xc6c1d284c3098a 0x1ac043875e815b 0x130c05684e71406)))))) (q (q (q (q (q (w 0x1b0418d8317074a 0x63e1ac8db8815b 0x1174109cacf0869 0xd6605683a5000e) (w 0xdee3f7824b1235 0x36426188d50ddd 0x1bdc1bd8e810272 0x23c53a846d1302)) (q (w 0x2954796806b00a2 0x280c1d283591022 0x63c1094051862e 0x1c0288cd50a96) (w 0x2122028c0ad074a 0xc6c0e1418f8d1e 0x20cc4a087fe8427 0x28f40c7868f10e2))) (q (q (w 0x1440358087011e 0x41436b40518426 0x1460288a02831f 0x10d41d28a551c25) (w 0x4ac05683a5000e 0x1fc2028c31700a2 0x2b642f885917ce 0x2472095c1711085)) (q (w 0x5c6501808f010e 0x5c4109c1851d39 0x280c0478087158a 0x3ba407d880882e3) (w 0xd6620388110902 0x1ac1ac81a50a75 0x1b642738171010e 0x1314501808f00a2)))) (q (q (q (w 0x1b645338a55074a 0x21c7b44359874a 0x1f3a1bdc1711406 0x11b437b8ba50486) (w 0x8a414783028db3 0x1f3c581825f0362 0xf2c1bd86d90b26 0x36e41a78475066e)) (q (w 0x130c4ad854b19aa 0x21c03580510006 0xe943228a0300a6 0x8a61d284c5083a) (w 0x217c42e84030019 0x3ec421400d8fe2 0x26947748e8b0ef6 0x1ac6d882211c32))) (q (q (w 0xc408835902e2 0x10d4501808f00a2 0x11342038229000e 0xa3e1d284c3098a) (w 0x1ac1bdc0e507b9 0xa3c1f3400d801a 0x21544c9428f874a 0x2bec19c8d2911ce)) (q (w 0x21c035800d07ce 0x20441ac81711406 0x113426384070452 0xe94262828f0986) (w 0xdec42c400d80a2 0x5c4501806b001a 0x144114881106b2 0x21545a880ac801b))))) (q (q (q (q (w 0x216471e89930eee 0xd4447383370796 0x1ac00683e70672 0xd640b88a03010e) (w 0x101c11480511022 0x1314261844d098e 0x280c0478809074a 0x21544be8e00801b)) (q (w 0xce4110866b10c2 0x202440883e70792 0x335430983cb19ba 0x3402985b50532) (w 0x131420384c3098e 0xd641148007086a 0x144501808f02e2 0x305a029c003074a))) (q (q (w 0xf2442c40878d8a 0x101c006880900a6 0xd641148811098a 0xe94501808f02e2) (w 0xafa006c6c100a2 0x120c3b8405184ea 0x154c46f84ff090e 0x38f43bb84a50e82)) (q (w 0x23e1ec819480a7 0x3a9a056c4290981 0x1ef44ff417199a2 0x145c40742298ba6) (w 0xda41dd8978851f 0x198430382ba86b3 0x85c68242bb85b6 0xf263728812874b)))) (q (q (q (w 0x110473c867b0b9d 0x18cc32f846b0aa2 0x6e43d086cd05ba 0x19dc7d280bd0d22) (w 0x129450d8e3d0fa2 0xbb402182ee87b3 0x269460685908807 0x173e2a38b008b23)) (q (w 0x213a303c1911079 0xfdc4c646138322 0x9be1378c528c67 0x21e26680871229) (w 0x10442db855f0efd 0x1d6c4c083410fce 0x29d22afca750ed2 0x217a360c3411fd2))) (q (q (w 0x24bc78546d995da 0x2b5c1d046ef9442 0xe864c0893b044e 0x154c28981450ec1) (w 0x192a0a2cc911326 0x154a325c30f17e2 0x1d0c1f88347076e 0x1f4206473d94ea)) (q (w 0x1a44265440d82d6 0x3d1c7f184f28ea7 0x1d7e53a8981044e 0x27da3bfc1bf0579) (w 0x1a8c23d47bb892a 0x1f0604888148f7b 0x1aa417789650dad 0x151c63c47e388da))))))))) (q (q (q (q (q (q (q (q (w 0x86610c85ca8fcf 0x32a3ffcc991139 0x2ec423f40cb885a 0x66444d480188fa) (w 0x24401948558ff6 0x236e2a4876491ab 0x21aa471d0c31135 0x184c45146078c0e)) (q (w 0x3ac09783a68c27 0x2bc0f68036825f 0x47c0c040378156 0x60654f8336823f) (w 0x20f20f6d0950e7d 0x187a1d3c8270312 0x23ae20f88e78c7a 0x8ae11588d50645))) (q (q (w 0x205440787db1035 0x3fc00587e291df 0x3bc0c1822b05b2 0x8ae0048089033a) (w 0x149c1608d7f0b8d 0x13346628adf1f82 0x1c64633897f0d9e 0x8ac40545c79c7a)) (q (w 0x175c3b3422b8636 0x29d41c588fa91fb 0x11fc00e840710de 0x21a4077835f1002) (w 0x1df44de8c0a86bf 0x1f6c60488711686 0x12042258adf10ee 0x23ee46a847d08fe)))) (q (q (q (w 0x107c19b80670155 0xd5c00f8089033a 0x14f4668855c86af 0x23ec19c83571602) (w 0x21b40df88690036 0x48c222886506be 0x674077818301fe 0xd5e18d88510112)) (q (w 0x31ac56d8c210759 0x20042a58339003e 0xd7c43681bf06ae 0x8ac428886b10ca) (w 0x11140c180ff0246 0x674004808901de 0x3fea044c3190636 0x55a077c3ad154e))) (q (q (w 0x37d419b80670796 0x265c115c5ff0c02 0x3bc56d8ba50486 0x1084061846d0dee) (w 0xc6c2928a470a96 0x4740ce812f000a 0x3ac0fa808d00d6 0x4be46a900a81df)) (q (w 0x55c5f8860508e5 0x8ac6a380a30a32 0x10b421080c3025e 0x4740ce831b11aa) (w 0x22407780eb03ea 0xa7c0aa40c38632 0x60411580671686 0x2b042f08e6a825f))))) (q (q (q (q (w 0x34e06980d51846 0xa340518af10c01 0x114c22a815902ae 0x67406980d1025e) (w 0x4740fa83190636 0x120447780eb08f2 0x235407780c308f2 0x3ac0fa808d0632)) (q (w 0x33cc01b40898112 0x2ac1c08eae8147 0x36464b880c8157 0x22445e831b1f9e) (w 0x47a061c3191bd2 0x3460ce89dd08a2 0x1134061842901ed 0x22f4003802901a2))) (q (q (w 0xc0ce80a30112 0x30e0448063010a 0xc0ce84710145 0x28e45e8063010a) (w 0xc6c0ce80ab0185 0x28c03180850006 0x3c146d440858112 0x217418d88468113)) (q (w 0x100c1788273021e 0x318c03940a383fe 0x254c3af40ab896a 0x30e71e87770fba) (w 0x277c0ca83690279 0xd2a068c4d71e36 0x17ea069c6cd0dd6 0xaf423b82d50672)))) (q (q (q (w 0x2aaa06ac0d90052 0xccc3e540eb8e6e 0x14b2077cc8914b6 0xe4207bc0110026) (w 0x1141c1411d8656 0x9cc15f411f8086 0x241471c89a4825f 0x55629e88ca827b)) (q (w 0x3f1415f82670951 0x2c9c44b4157837e 0x7d6278882c82b3 0x23a115cb430c01) (w 0x141c53a83dd0eb6 0x1a7c75584f4811f 0xaec0f5428d966a 0xaee46986a30eb2))) (q (q (w 0x29ba195c8e502d1 0x141a1abcc911962 0xf4009899306b2 0x1d6c0f584b507ba) (w 0x108c5f5435994ea 0x21f41ac819486bf 0xd6653a8c4d0eb6 0xd6443f808f1135)) (q (w 0x3e41b4850086b3 0x29d44c985070eb6 0xe461218ac08703 0x12ca1e5c4c71325) (w 0x13fc26a83f31466 0x264c28387590e82 0x208a228c47b094a 0x1a4222ac3591db6)))))) (q (q (q (q (q (w 0x1143604471871e 0x3ccc224807702d6 0x1d643a084ff07e6 0x264c28380e31206) (w 0x3134236847b094a 0x104443444a98682 0x235c44644f584e6 0x29f4568816a8a03)) (q (w 0x29d43b489810d9e 0x1d6415d81588a33 0x198c4748dee82b3 0x39409745fb8ad6) (w 0xd5e2448356825f 0x20f443290930951 0x2d8c4ef46639022 0x9fe1c0827f0d9e))) (q (q (w 0x29d413f8769071d 0xe3e3968f0284ff 0x132c06e80e308e1 0x213445984110d56) (w 0x12248498c5f119e 0x1fda238c811090e 0xd8217fc84105fe 0x106c44343618662)) (q (w 0xd661ac84891156 0x3602265c2450ae1 0xf5c0b746eb9afa 0x17445f947378aa6) (w 0xc942fe81b28ebf 0xc463af830f0622 0x87a2fec1131019 0x218445984f31e8e)))) (q (q (q (w 0x87e53a8981044e 0x293c26683a110c5 0x26040b584b50e6e 0x5c71243a194ea) (w 0x29c41c5829313c6 0x16ec2ef886f0366 0xf4c2ff8f7d1f6e 0x40cc26682c089e7)) (q (w 0x267c121824909e6 0x2454280810d10ea 0xf4c0af85170f8a 0x11b40408a751302) (w 0x14bc7a786128583 0x1a7c3c485410a6e 0x16bc07184c71a12 0x16dc2008a690e56))) (q (q (w 0x204430381190822 0x26842a782c111aa 0x1d6c4c0815f18ce 0x1efc0e2440194ea) (w 0x1cbc37085790c4e 0x5434f86950f2e 0x5c53044f38492 0x3dd439d869d072a)) (q (w 0x27b42bcc24105d6 0x42c124824509e6 0x145c3e28325021e 0x21a444b8ad70e7a) (w 0x204200888d1c52 0x1d0c49d87230dee 0x29d423687b71302 0x17a42a7815f18ce))))) (q (q (q (q (w 0x2d14348440187a6 0x89c42e86cd0716 0x2b5c0618a751302 0x254c39b821f0992) (w 0x5ac03e84b51276 0x6ca061ca751302 0x368c5c0421f8c96 0x99c0fb8b2f0532)) (q (w 0x34242a385750dae 0x44c63389551456 0xb0446a88110c0e 0x204c20083d302be) (w 0x1006256880a8583 0x2034256c1130a2d 0x131c24085148993 0x14e429d89a10eb6))) (q (q (w 0x23544088c6714ea 0x145616084c9030a 0x70c29c84fb0c51 0x145402a84c9030a) (w 0xb0640982c102be 0x41c1ba8c471d35 0x221c377885286eb 0x13260af88651dc2)) (q (w 0x14564438f0b10a5 0x21d45eb846710ed 0x16de5518ac88b5f 0x107c5aa82cd08f1) (w 0x2e5460481b2859b 0x189e2c18c108bbf 0x1d82314cc3f16bd 0x57c18e464b846a)))) (q (q (q (w 0x1bbe372880c8d9b 0xfb40da806b13d9 0x422426e45698ad2 0xb4c37082670e4a) (w 0xb7c2f581b5038a 0x80415782d505ba 0x1bbe37788128e4b 0x1f5c2b588d30cb9)) (q (w 0x16ec2d386790ac6 0x6d42fd47378c4a 0x41c6ee8cd90902 0x6146ea8bc48bf7) (w 0x1bbc0af82c1101e 0x28a439b83e68e77 0x29fc759848106a2 0x2f1429d881f1042))) (q (q (w 0x57c46a81850e76 0xf9e37782c1101e 0x2f1439bc05514fd 0x61446a880f07ce) (w 0xb060af82c10dde 0x21c4131c3f704c5 0x219443a83e790d6 0x1cee160881a8ddf)) (q (w 0x21c20d1c1a313a1 0x1b147d4475f8d1e 0x424a3cbceff0e32 0x402a3dfc481020e) (w 0x1a3c44947d78582 0x14dc25584de9003 0x1a7c3b687890a82 0x121406944df8d22))))))) (q (q (q (q (q (q (w 0x32b40b6836b0026 0x11b44818ba315d2 0x29d43b48261076e 0x137a069ca390822) (w 0x37411e8919008e 0x934069816501c6 0x1da413083b7103e 0x11b453a8a390dee)) (q (w 0x44c20881890322 0x2354408873b101a 0x11e409854f0fae 0x313c14c8da31671) (w 0x8fc11e81b503ee 0x934040846d0dee 0x1542a38a8d113e 0xa660c888d502be))) (q (q (w 0xa6440c8a2b101d 0x2044160880d0226 0x204c3eb804711aa 0x57c02a8bc48533) (w 0xec2023c7d7008e 0xfac1a88037009e 0x246403583ed022e 0x93423686f71032)) (q (w 0x206c4068e811e3e 0x70c0c282c1008e 0xde14c87d702be 0x43c08584f30af1) (w 0x1bdc1ee8a750e86 0x145c122824908da 0x5e2023cad70e7a 0xb82027c3f109ae)))) (q (q (q (w 0x17ba08bc24504da 0xa6643b882709b2 0x362c2e58f170b35 0x9147be88771afa) (w 0x267c39e82430492 0x21d44358ad7206a 0x17a42cb815f10ca 0x38f43bb846d0e46)) (q (w 0x9b43078d7e8583 0x91419182e10c5a 0xc443b088bf0492 0x145c07f8105106e) (w 0x11b439182af110e 0x319c3db8e3d0fa2 0x121611a86d687e3 0x13043b080ff02d6))) (q (q (w 0x25ec19b87af089e 0x240c50f85d11452 0x11c44444df88da 0x19e2023ce3d0eee) (w 0x18946be85ef0da6 0xc941248245008e 0x38f43e8846d0e46 0x3cc43758760808f)) (q (w 0x326c33c453780f6 0x228c3128d7d0bde 0xc940238249048a 0x1f4423687230a6e) (w 0x12143b040479c7a 0xfc426f804702d6 0x319c48187b70582 0xdc253854f08da))))) (q (q (q (q (w 0xb0636685e90b2e 0x145c63387b7008d 0x1bdc0f98f78808f 0x11b438a8511056a) (w 0x7ce430827316b2 0x2cda1f8c2c10ddd 0xf042e68771020a 0xbc5fc83730882)) (q (w 0x1c344df893b0bee 0x1fa438c871f0e42 0x19d42cb84a71dfe 0x22e412688b907ee) (w 0x98c160881a890b 0xfc41608037090a 0x3eb42b34485901e 0x266c2b58745036a))) (q (q (w 0xfdc1268b69133e 0x11a26fc0811172 0x98e2a784df04c6 0x98a26fc68f1171) (w 0xb0401b8597094e 0x4024407848507e2 0xb747c242638582 0x144c4c983f3133e)) (q (w 0x21dc43a8fd708da 0x2940ec88112126 0xb064358263006e 0x267c1c287451aa9) (w 0x40d41f8c24d1216 0xb0443883f702be 0xb06131854710d6 0x200c3878063157d)))) (q (q (q (w 0x90c12583a91416 0x6d40e5899b0012 0xcdc2c08c3d0faa 0x1ecc5a98c1f0e22) (w 0x145a031c1d90a8e 0x18e040806301fe 0x9142898f311c8d 0x145c3b080e30492)) (q (w 0x18c242c489011e 0xdc05288110582 0x13c4ef406384c6 0x12d403e87771af6) (w 0x15e61ee808f1c7a 0x122404745cd917e 0x20440318a4d0b9a 0x98c01b81d9014a))) (q (q (w 0xfdc1f840638582 0x1f2a047c0811172 0x121440840a58f46 0x2b4c61b80a503b3) (w 0x1e72052c0370a8e 0x7642a38429158e 0x151c01b808f014a 0x18e03182c104c6)) (q (w 0x2052047ca450011 0xda4259406380c6 0x36046c5874f1e2e 0x316c16e875b09aa) (w 0x3f5c2898c910ec2 0x282458b40a58912 0x1941678b4b1756 0x98e2a3804d003a)))))) (q (q (q (q (q (w 0x28da031c063101d 0x2f02160c00d0746 0xf2c09b42cf98da 0xc9c4088489059e) (w 0xe8c67f800d02be 0x4dc26385ee87e3 0xfc445182cf02be 0xe8c40f8cff0582)) (q (w 0x402c0318037001a 0xfc64bd8bc0859f 0x17d215dc0e50575 0x18e01b8063059e) (w 0x2ddc30042cf8122 0x299c2fbc5810b9b 0x37e422585328c1f 0x1d8407f82430982))) (q (q (w 0x272c307880f0a2e 0x402c0318037059e 0x6d4121899a859f 0x299c2c08c3d0c02) (w 0x203c2a380810a66 0x18c1678263081e 0x2b4c112440f806e 0x1e72112c54709ca)) (q (w 0x151c2708bb319ea 0x7a40d68eb48c1f 0x72c24b8c3d1d62 0x98c56d8009073a) (w 0x183c357854716a6 0x98c5a9840f044a 0xb3c2a3803700c6 0x108c5e485ce83d3)))) (q (q (q (w 0xc72131c5470e22 0x299a0f4c15f03d2 0x7a41d18bc119fe 0x2f14031c03700c6) (w 0x84c0e141e982be 0x57c01b81e90427 0x17dc4bd406380c6 0x22240408da083d3)) (q (w 0x2604354902f0bde 0xb3e0af8a7508da 0x131c031803703d2 0x21c41fb855283d3) (w 0x20b2207c86510d6 0x145c0828e2d005e 0x38ac0a245f782be 0x1ddc2fb887d1052))) (q (q (w 0x7a4207815f1c7a 0x38044354145898e 0x2044f641e990ea 0x27b2207c8871166) (w 0x103c700889d1e0a 0x11b43bb86f703d2 0x30f440881b51c7a 0x18c2a6815f1802)) (q (w 0x1ddc6b9900883d3 0x51463681e91c7a 0x228a0a2c4c7006e 0x38240c884f10bde) (w 0x57c26381450232 0x10e43974119806e 0x5c7cb8101066e 0x1cf44cf8a610486))))) (q (q (q (q (w 0x130c2678081070a 0x1d0c49d80ff15ae 0xa646488517143e 0x21d4435882708da) (w 0x40608c803710ca 0x924122803913c1 0xb4c3b081cb0012 0x29ac06c80dd01c6)) (q (w 0x212c2678293054e 0x1074212844f1022 0x309c49a4145806e 0xdc50f8ab1028a) (w 0x13ca0a2c0630a9a 0x43c08589ed0e7a 0x11c28b808115ae 0x38f43bb854f208a))) (q (q (w 0x3e920f4c46d0dee 0x7a444e882d020a 0x1d84354902f099e 0x4040a2846d059e) (w 0x18c01b84a702be 0x24d2080c5e90232 0x2e5410f83331802 0x27b20f4c54d143e)) (q (w 0x42c0408b591f12 0x221c4598517021e 0x117423686f7055e 0x24640ea8e16843f) (w 0x2d644f6810f0216 0x153c02385170102 0x11e23686f7055e 0x17ac00ac01507b9)))) (q (q (q (w 0x360413b85371e62 0x1d846be85110dae 0x1c6402388810402 0x129c10f80479c7a) (w 0x1ecc08081e90bd2 0x18c01b81190a9a 0x87e4ef8f6a83ab 0x13c087816716ca)) (q (w 0x228445f85170af2 0x260471e8777110e 0x754408804714ea 0x1ecc0f485e9094e) (w 0x464080880d0a9a 0x4222023c03700c6 0x21d4430883704e6 0x46613986768203))) (q (q (w 0x27ca023c04708e5 0x22e44fe8081049a 0xf9c43241d5910e 0x22bc27989ec8533) (w 0x1cf4087810b049a 0x145c5ac8ad70ec2 0x11b437b854f0102 0x220a153ce3d0eee)) (q (w 0x402415383e78d1e 0x11c03181d50532 0x75626a8f2e808f 0x202c4c180e5192d) (w 0x57c5e280468533 0x1cbc2468f6a808f 0x3e92153c04f15ae 0xcdc2128db701fe)))))))) (q (q (q (q (q (q (w 0x103e5d6856906a2 0xc8c0ee81170ced 0xabc71e87190ec2 0x45e03188b310ea) (w 0x109666c85831311 0xb6466681fd05d9 0x95c59d810f0022 0x1094408812f0ede)) (q (w 0x9cc4c086a30d52 0x218453a847b08da 0x153443a88b3022e 0x38c1ee401180c6) (w 0x168c7bb89e3022f 0xb743b087a71b16 0x366438a838505be 0x2eea097c0b50cea))) (q (q (w 0x135432e82df06e2 0x4bc43b862508ce 0x1ed426383bb1022 0x1efc00489930a0e) (w 0x342a7886b10de 0x2c4471e87c70bd2 0x1ed4004412f8a9a 0x1a4212bcb11001a)) (q (w 0x36040518f77022e 0x2405a87611b16 0x1534588846d0d52 0x102c39240a385ba) (w 0x208c09d80d901c6 0x28c2b483391906 0x129c2a786750e2a 0x1aa437b800d0a9a)))) (q (q (q (w 0x28e53a875b08da 0x197433c83711e5d 0x22d4312876109aa 0xeec71e87d10f8e) (w 0x1d8436f85ea822f 0x102e10082df05ba 0x320c41180e30646 0x28c08b85690672)) (q (w 0x12247eb8e010776 0x1bdc39185e90a9e 0x1d6c71e877708da 0x1e6c09782af14ea) (w 0x95c408801118ce 0xdc031854d008e 0x95c37b840e8147 0x45e0068b110012))) (q (q (w 0x41426d832d17d9 0xfc3a887730f26 0xb7c1e081ab0daa 0x35f42f78dc90cf2) (w 0x45c45186250646 0x28c44e8009016a 0x2c4409782571022 0x342a684a70a9e)) (q (w 0x11b439185e9006e 0x1e6c71e87d10f8e 0x18c023801118ce 0x45e78588508147) (w 0x4be40582db0bf5 0x204424482bb1015 0xa6423d854d025e 0x28c08b812f1022))))) (q (q (q (q (w 0x1534008846d0e46 0x2f14805804700c6 0x10a42db404782be 0xd7431340a3801a) (w 0x45e52285df0012 0x364240832b0fc1 0x13ac2778a9f0f96 0x2e4c65d84c718da)) (q (w 0x41dc28b412f8852 0x38ac7d24299901a 0x57c14c82bb9102 0x203a14cc80d00c6) (w 0xdc0318299025e 0x1b0c4e1412f808e 0x57c41681051e0a 0x3640da87a48533))) (q (q (w 0x16041aa8a9f0ace 0x32ec6368f050402 0x2e4c097889d0532 0xdc031815f0852) (w 0xaea097c80d008e 0xa66031815f090a 0x207c406812f03b1 0x401c80087f483b3)) (q (w 0x30245ca81d90366 0x4bc408829909e2 0xdc023881f101a 0x1214052888883b3) (w 0x11c01b84a703b2 0x207c0978811101a 0x412c4c640a5902a 0x9344fd412f8102)))) (q (q (q (w 0x220471588830402 0x32ea0ecc15f025e 0x2e4c0ec842909e2 0x12141f342998852) (w 0xdc14c88110657 0x1f84828429980c6 0x1e043bc890312fe 0x31b454f80d91ae6)) (q (w 0x2e4c0ec8cbb098e 0xa6419588110852 0x207c023803700c6 0x29480480a5101a) (w 0x296366815f178a 0x76625a80ff19f5 0x153c38a840b1031 0x76407180dd055e))) (q (q (w 0x2044031880d0912 0x15c214cc0370146 0x2052195c2450402 0x11c40f80a50532) (w 0x29634788ae808f 0x11e0af8bc5008d 0x1b3214cc4231331 0xbac15f4047808e)) (q (w 0x13940f481448817 0x15343d98047006e 0x139c167414580c6 0xdc0318047098e) (w 0xb3e240853283d3 0xb3c207cfe50cb9 0x2c3c2b58e3d0f8e 0x51463081e90122)))))) (q (q (q (q (q (w 0x18c023854d103e 0x7a65ac880e828b 0x5ac1928f311b01 0x7a40719047059f) (w 0x244408871505ba 0x29d44c08e3d0e32 0x11c0a2875f09be 0x138c75287ca828b)) (q (w 0x249c16941e989c2 0x2a8c14380cb0ac2 0x2b45098cbb18de 0x10a45c981e911f2) (w 0x17a4038880c83d3 0xdc02384e50a66 0x299c7d14071a016 0x57c0f48c61028e))) (q (q (w 0x9148188570828f 0x51c3af8761049a 0x11c031807108da 0x1c601b8145055e) (w 0x5160af8e9d0385 0x1c40c28047006e 0x1e6c511881880e3 0x268c1c28c67101a)) (q (w 0x16ec031854d04ae 0x13940388d6f13ae 0x103a0a3c037008e 0x1f1c2408b610ad6) (w 0x14cc5ba8e3d0022 0x51c630825714ce 0x11c03880630a9a 0x512008d00b006e)))) (q (q (q (w 0x11c0088145830a 0x29c5ed4011806e 0x241438bb71bf2 0x4dc1cb81a51e3e) (w 0x45c4b884e5001a 0x57c02384e5001a 0x45e01b80710022 0xcdc6ce82991019)) (q (w 0x299c0068137072e 0x1faa09bc46d0d52 0x130407f814787a2 0x4dc7d384a30846) (w 0x14cc0518a751302 0x18c08b8c6114ce 0x11c0af80370022 0x132c3b0407180e2))) (q (q (w 0x11b443890310147 0xabc71e87191dfe 0x514038801100c6 0x57c18e8047006e) (w 0xde5c88b728023 0x21a44328eb710d5 0x1c657f888c808f 0x45e4468ee314f9)) (q (w 0x224444e818b1061 0x1a0c0238fa5026f 0x3f82023ca750ed2 0x1643408b450016) (w 0x3f4c4a9838b044e 0x21d4435886f10a2 0x38f43bb886910ca 0x22020a2ca751302))))) (q (q (q (w 0x29d44c088911f52 0xa4444282d28317 0xac5e180251cea 0x11e402f800518ea) (w 0x1cac43e402588fa 0x11e42038025111a 0x315a012ca750ed2 0x8042c985bb18ba)) (q (w 0x17c0028bb1153e 0x167c03e8aa480bf 0x30ac6d68ec1168a 0x1404771887d00e2) (w 0x9402f89b3111a 0x19d40c587c501b2 0xbe453a89810bd2 0x233462f40258a96))) (q (q (w 0x29d44c0815f08aa 0x1d41b4875280bf 0x29d43ad8dad01f2 0x21ea038c5071326) (w 0x11c4038888f0952 0x29d43b4898102be 0x204402f80dd01c6 0x140408b405f8022)) (w 0x29d43b4818b00be 0x442a582f91022 0x44633879b004a 0x4b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3173083187703512645638),(6,14698537099),(8,136354945515551),(10,175657979733983239),(12,1121523315909451977),(13,995415378846400626),(14,1058472920454586482),(16,13892771975),(17,136903090692231),(18,23112760260768944709107354383579018440409495109663),(19,86440373038946707107471389),(20,14161666199),(23,12987016787981905813536),(25,1835041),(26,3221479453),(27,68010194907122953115787378),(29,247724370401951767),(31,264937001981552239853894320146),(35,70730425570698809547391007),(37,139103052914721),(38,1058472920454709362),(39,12987070831176561827872),(40,11437499269896189689875),(41,20605001551253254401820074633257541660),(42,1058472921126355058),(43,136355549462560),(44,1035928528602734689),(45,9150666037732418633760),(48,1121523315238363340),(49,1117021915707818015),(50,1017933926738837618),(54,72544035498893657992978474),(57,50583642456090),(65,23575160368203281872273414),(66,1008924524702572689),(67,309514329630138465305336471566),(68,4746638510286148668743993016975386),(71,8117553767071521751154),(72,1843415),(74,9298276019114752237646),(75,117659959279767),(78,15033565217),(79,1121528813870309583),(80,139104396075057),(81,15975393810629209178144),(82,131957099675680),(84,126035128894307208792596511),(85,65289926773522866186215450),(86,990912328974418034),(97,470992006632982652573970021221136905527322),(98,120960977133715),(99,8338914727845095194738),(100,481941788937347086),(101,1098996516981465202),(103,990912326558498963),(104,8276094731445308140653526317793302),(105,299616249887921613548036505622),(106,59489240974911546821687636308655530022),(107,8707921659766699933834),(116,1139547611097399503),(117,20771337609745171374369273957776424987),(119,75264155653179249926963314),(120,1139534415279669281),(123,517972787932028935),(125,26599578134303431016497166),(126,9187460451637516640371),(128,777501304935043455967577399327),(129,8670960626971792859293),(131,127008090284239),(138,9187446934790850691186),(140,63229099728951),(142,12175256455500754657290),(143,58830448975883),(144,1288047087694594070),(146,76473745650164368942637170),(148,67707963308071667656384545),(149,4868347825001033401583770371022880),(150,1058466323049701515),(151,72543629796591288629592095),(155,70730425570671316387192863),(156,1288047087694561294),(157,1540279456911474758),(158,9335174024612539990130),(159,1008919576698273825),(161,96723400707168341942788128),(162,2219239140182735132223340929472065715231841226812169650207),(163,1288108660412899354),(164,8154168030943002083464),(166,9335174025161289031864),(168,1080990366620844071),(169,94912114339020486635610161),(170,1612416774937829446),(171,886458763679773548575596142614),(172,1042420474522404676952757035030),(173,8634058125027981770890),(174,213860313350159),(180,1585320401323098144),(181,1288047087694594062),(182,1288046537603203086),(183,1558296054712582170),(184,517972787999858726),(185,1067482319538479302),(186,62129655578656),(187,11437526324480443850790),(188,1585320401323032608),(189,9187518998982025461928),(192,968390482211733654),(195,1585320401323098192),(199,32438411845661),(202,1540279456911376406),(207,136904298455197),(209,139103321694353),(212,968389382498607239),(213,222104838832168),(220,3800263490556664102922),(221,13208413748962376736809),(225,10604478497),(231,126456253825191),(234,2535578531972398459317551496757297),(235,1612345298024603689),(236,66192267688615845080326166),(237,891425031574052344718489616454),(241,75264155639666801374576808),(243,1540278906820018198),(245,1540279456911474710),(246,8043492070648114012215),(247,34760565164878382554742790),(249,614073270038077617059523723295),(250,9335061429124296605724),(260,59485386977857125768418501220448157702),(261,1085496717980688557),(262,34457595853725325345423391),(265,123709756260385),(268,33853944816841031007166504),(269,4612122917624391008288),(271,1010265462141119307110360383520),(272,1049465171377447046),(274,9335110974218159480946),(275,10551947481160811274251),(276,1085496716705767610),(277,132506721878161),(279,1139547609687761010),(280,2176904969476343283734),(291,1819516375354712104),(295,8892389116448593272946),(296,37783396411916696785518609),(297,15100256289),(298,1747572585400631313),(300,1657386792527863825),(302,113810124972103),(304,1558295504352788506),(305,71032915284526946693070962),(306,123709554925713),(311,37480943641132247355310118),(318,8117553796213009211526),(319,156547669277121283889316653893686420299802),(320,102816485367922),(321,113652235457531251960594505),(322,14943222809884497272850),(323,100617327632498),(324,102816350888050),(326,32702370422052108271164855555639993704510256136198),(327,113251845398554),(333,9335174024612942643314),(336,76473745654661374050680946),(337,103367400792108542871592982),(338,1843286),(339,123323420671536547729367072),(340,76171477306278366437564558),(341,9335174026812032729202),(349,70729761343770577634705467),(352,9335137998014544208058),(353,252219173399379990),(355,127243907139973097386860582),(357,7464553207068069997414784109912143),(358,9335025397028340818034),(359,792368065515695827394047885318),(360,1013430327178428573),(368,4427475312559356477480),(369,9187564043223428407410),(377,1035949424760234190),(380,9335137998015014060238),(383,981871589849964634),(388,1080990366620327975),(392,96723400707168349325598752),(394,9150643533480057020530),(403,1058472920723677391),(404,8892141371185054187656),(405,130870426312850013285654560),(407,74962293200719308108980422),(414,284752203117718200870749945862),(417,1139547608681250930),(419,1504246261309063182),(422,1504246261309030414),(427,36574249231378683204468767),(428,337598327834219589059138279401768351948822),(431,1121520566727778418),(432,963883583713894534),(435,9335174030111171895410),(442,76473450479741743759220851),(443,127008157278374),(445,391843406298734606),(448,284757040223115862520848039968),(449,58830449360938),(452,1504246261309063238),(455,35364179619045444489150503),(456,136905372786737),(457,23878351220444054044270614),(461,136904298446881),(463,1396182411850997810),(464,3858371965182265778337327209261927597938565146),(466,282267558142474281625288245266),(467,837756402578964513),(469,9187523502580646174871),(473,123708950970510),(474,32039854998553744164143110),(479,8855419053355559501905),(481,120410617782426),(484,119850727112735),(485,121502545149984),(486,1504245711217672206),(487,86867257516055),(488,1288047087694594065),(490,9335174016915689930866),(492,4192704812600709298680064597914447906353528838),(494,17594266599438),(495,1139534415481421978),(496,2066251526631850164238),(497,16926990841650492131688462),(498,2176950011520534855686),(499,131955220398112),(504,1139539913039536328),(506,9335169526511544508630),(508,436899746691670033),(509,436899747295789088),(510,1139547061341700301),(511,13577312604388663763017),(512,123707272192023),(513,172627285393419),(516,136343133241366),(517,93693927983656080322551830),(518,57494911871598273567982749339076517914),(523,563016481593237611),(524,8671010155020405497970),(525,282281462117727569246406565910),(527,118211795902578),(529,120410819158130),(531,117112149532786),(532,120410953375858),(534,118211661160562),(535,120410684416114),(536,569518312498392242719450267763),(538,8080637785666051260531),(539,4612226513062419324960),(543,503677388511116232134092336718140674596908),(546,118211392684167),(548,34759827421229969580310534),(552,2535583480105187805648709883576352),(556,124258908258418),(562,777444178356398158001060528134),(563,563016481593032760),(564,30790016974870),(565,66528238829624),(566,432),(569,16644489248),(570,1035947225468428422),(573,420),(584,7858853456289592868936),(585,8560298156584596086871),(587,1058472919313989746),(591,8486484145493424693280),(594,424),(597,517967839459205205),(598,409871000759697439),(599,8154447287109207810198),(600,517946396431958042),(601,846853145309220565352855535686),(602,17594266632214),(603,69520835506141546326319119),(605,1121523315372531878),(607,10470162465),(612,5030577385829285409605956122443807),(613,130870426096674482057199648),(616,1139547609016713330),(617,940939013525403961419945697309),(623,136355548954656),(628,12765561280205473407007),(634,65893319875754501448589363),(636,940939013525403965817992208413),(638,9335174015815440072885),(639,1504253408134668358),(640,8265123232001669980187),(642,827016490278240978391219650574),(643,53332220182560),(646,68727262158939),(647,12987070831177098764368),(648,3959832618),(649,6510018591),(650,11807033213143613030432),(651,43432857034778),(652,156547503022194906266844678020992598163462),(653,4243233078744013463607),(654,4340945741489597362302450498011150),(655,75264266383184937822576844),(656,794657),(658,8486470661086043594866),(659,4612203982968177778714),(660,9187564043225642893426),(661,9150666053128802877545),(662,517972787932479526),(663,63779392733266),(664,20771641892937597656682705808196436000),(675,129208120270962),(677,15436898419),(678,15705333875),(681,53332488618016),(683,1967619063543171546052846694842374),(687,284757342454570765627848646662),(696,130870426096674481721655328),(698,1414180314733232159),(699,75264524642109967430238414),(700,309514329482560009116032688150),(710,1058470167649075334),(711,626472924144758580237777051762),(712,626472924366146531821647741042),(713,1117025214578606280),(714,9335038907826619105480),(716,544999334170386520),(717,563016481593196636),(718,3948067150369521065998),(727,76171477058551791911370810),(739,37782510941178462122278938),(741,33853944816841031007174696),(742,16175136800),(743,71032915243979706371031154),(749,240188175092074842731627888654),(752,1121528812594897041),(753,9335174029561348718773),(754,8670983145520625279090),(757,32340942624702301068320786),(758,4612167953621134778447),(759,68727597850716),(760,3959832602),(761,1121525515335147634),(762,8671010166567828144242),(764,1139547609620979900),(766,102260688543771),(770,76171514199764863985188979),(771,1008908581716049953),(775,343045836792535510081774765780566616981618),(777,1135030262003892257),(778,134705409581170),(779,66524144861216),(780,124808731189362),(781,134155586912370),(782,134155586650226),(783,134154512908402),(784,8855491060922825105507),(788,1053963823470993606),(793,542281209981927381692559122446),(794,8671010164368804855922),(795,76473708761182573218447475),(796,136905372541104),(797,139104933027954),(798,136905641074802),(799,589421237993840665280265473181736889491474),(800,139104664330354),(801,842271545871089778),(802,986406529451376754),(805,2885943311),(806,136351656050720),(807,9150688560678224183411),(808,1135041810433212531),(809,9298280537014675341427),(811,282266651374322594358569009170),(812,940872213253386511607575150649),(813,4132543599405718667321),(817,337597330710398676098632265746109478420512),(818,8671010164365583343730),(819,1139547609419653289),(820,13651540942794041221170),(824,1121523865061097589),(827,7181131826),(831,8670956121173276180594),(832,7383693401798483610300884095459404),(833,981886983817388059),(834,9335110968719057592490),(839,925728),(840,213856219643910),(841,517972787932512298),(842,216055242899462),(843,218254266155014),(844,213308745809960),(845,34456525915544702910005266),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,508966138030972960),(851,3221569574),(852,3547451),(853,29319845736439718850330655),(854,9335110967620418527346),(856,23575160390722379587903498),(857,9187564034977091125362),(858,75264524660118867374694514),(859,1139547611097399374),(860,3186971),(861,56628540211214),(862,3318043),(863,9150593988386933588118),(864,463918595677175822),(866,3383583),(870,12483739679),(871,436899196801646618),(872,3318049),(875,3959767066),(876,8855274924974552252467),(877,3187043),(878,1139543212647940268),(881,3186987),(882,50031738748959),(883,32038674240282247750041606),(884,3350827),(886,7969961829223347151006),(888,1058466873409265803),(889,56628540162062),(890,119850727104539),(891,3547439),(892,3186995),(895,3350835),(896,3383607),(897,5050894460773731803735194545209366),(898,932353985121222790),(900,3547447),(901,8633787858466026315806),(902,3383611),(905,1927573078255288335),(906,458784),(907,8080642278820318175346),(913,3547457),(915,195168951697480),(916,218258695880776),(918,222656742391880),(919,224306009833544),(920,3285329),(921,66528037232672),(923,614088083253648096734506909810),(926,436892599731879950),(927,63225878470682),(928,3481935),(929,3514703),(932,5132063720829772909830683879964879),(934,3318099),(938,19109802627395240610011181250073182240),(939,1053928081825472543),(940,3449175),(941,3514711),(943,131953878056992),(944,393248),(945,27506272503542194532073478),(946,9298276030116244635762),(947,1139547610761887858),(948,3514715),(949,708172432675303145588157923360),(951,10551929453568162258970),(952,37480131907821365445066780),(953,1824024375511933004),(954,1121511768218574962),(957,542278793642921171429886263318),(958,9335174030110165229682),(959,1396172513092231190),(961,3948067152569081397327),(962,29059063840),(965,1058466322848161951),(966,3449191),(967,3481959),(971,4169374031659118362655),(972,76473745587107379774406770),(973,3416427),(974,76171477279255118197964914),(975,8043753311868605218931),(977,1139534964968824946),(979,558506282278354993),(980,114859759901061978576855072),(982,9298240006267967348906),(983,1139544862318485724),(984,66527433523256),(985,1085494518957400233),(987,3416435),(988,3449203),(989,1121514519010951282),(990,311),(992,1761376),(993,91284894117785883143143462),(994,86446239810705903323439126),(996,563003285641101341),(998,1032479775976032704315389599826),(999,132505983885488),(1001,4612208489316651565088),(1004,8707921659766498492554),(1005,508960090113040416),(1006,409860003831472150),(1007,76171477279255116050219122),(1008,1288072926284996630),(1009,265742617269190662),(1010,596757829582484924594896044208),(1011,8671014676762847412338),(1023,8634085119684489592865),(1024,131956025802784),(1038,13872514559911175979064),(1045,9187514500331408662735),(1050,1139547611097047154),(1066,1035951069262037025),(1075,8265105217604838694970),(1081,972895730904850567),(1084,132506923172013),(1093,8043744286519219970071),(1098,8486430074260350001227),(1108,1121528813870399670),(1112,9187514500331408580808),(1115,124259109585010),(1120,10552240204141474078734),(1121,12322934001327489499206),(1122,1121520566324584562),(1123,1121520566459342962),(1124,9150621011627119288416),(1126,10551947470165694996502),(1128,9335174030110500823154),(1129,3449209),(1130,1761313),(1132,76171514199764863985320051),(1133,76171477274750968814780530),(1134,3383599),(1135,1585320401054597151),(1136,13872496542763753201752),(1137,1035951070201561121),(1139,1121513419297931378),(1141,1121514519010885746),(1142,9187564045425673175154),(1144,157232243326993),(1145,1040451924875927757),(1146,8523377665534265466995),(1147,1058466873409683663),(1148,8634067138824910782578),(1150,9335174026811630264434),(1151,111834973357709642949214290),(1152,76171514199764863649734771),(1153,3547423),(1154,1139547609688113266),(1155,1360143716006101034),(1156,121510330515570),(1158,175929444204576),(1161,13892698183),(1162,10551947470165694996494),(1163,37783138157505163081015310),(1166,123155906691105),(1167,4685796232327918672635962653196402),(1168,986407080079966322),(1169,5132066196407619980652129329676442),(1170,1396182408629731366),(1172,1121523865061081256),(1173,837771247731761298),(1174,139104596893867),(1176,220455571390504),(1177,139104396075240),(1179,27649245216),(1180,16107962424),(1181,3514721),(1182,17594266632209),(1183,1823996883291488266),(1186,972895731307700371),(1188,972895730905047175),(1189,120407060603014),(1190,102814874558598),(1191,3383643),(1192,1504246261309030431),(1193,12986944727088460570656),(1194,3416379),(1195,4612194978516896579613),(1196,3099395317540793450536),(1197,127008023109834),(1198,139103322218696),(1199,1139531116141191322),(1200,9335174018015335997554),(1201,3481903),(1203,1035927979517337616),(1205,1441288232414609440),(1206,172635338530842),(1208,139103322202272),(1209,1292581477405999126),(1210,117658348609675),(1211,29319698112917294823981070),(1212,28110587807869520008265734),(1213,139103053766856),(1215,3416445),(1216,3514655),(1219,1139547609419415666),(1221,139104395567159),(1223,986407080079843475),(1225,53332488683552),(1226,1139547610090455154),(1227,1966129),(1230,136905372786861),(1231,29058531360),(1232,3416411),(1233,8117553800061971415155),(1234,1139547610493419634),(1235,2914918868503589281814),(1236,139104395829424),(1238,972895729294139506),(1240,1121515066753458290),(1241,8634112177563386011744),(1242,4612231007314721300560),(1244,16174620839),(1245,8486340030308973068315),(1247,3481969),(1248,1044962122311057585),(1250,17044175241230),(1251,34456525938062699905761286),(1252,986399381619105906),(1253,8670983144970533838963),(1254,1035947773277192231),(1255,1035951071812124711),(1256,139103321718941),(1258,8389492828),(1263,1837521980254511180),(1264,1918659564040838266886),(1265,3947837442596651810822),(1267,6862832853051513225232),(1268,1058470171944542378),(1269,9298275992726473170974),(1270,1360145915297710094),(1271,1117021357562339383),(1272,1630414672786972770),(1274,124259378307186),(1276,16643465271),(1278,1117021362931564587),(1280,129204025663563),(1283,1612345298024710199),(1284,129207784136843),(1286,96723216208173269390852128),(1287,517972784979566618),(1288,1139543212648317098),(1291,8080646800015688802418),(1292,139100906021032),(1293,3481963),(1294,139104060407989),(1295,9335169526510470668403),(1298,9187514494833447780466),(1302,1630433370859987042),(1303,16175136817),(1308,517964540790104090),(1309,1058466323049865370),(1310,16107307057),(1311,1711436585461702748),(1312,9335169526511544410281),(1315,8486470663288824971398),(1316,851282596570955932),(1317,76473450479738444485828722),(1319,9298276029017134923869),(1321,1044962121572728967),(1322,118211393175753),(1323,75264635322574959376261330),(1324,458800),(1326,9187577556224219463794),(1327,136904298930380),(1328,1504245711217672223),(1329,121510196510920),(1332,12765561280206010277919),(1333,139102986346675),(1334,1121520564580032626),(1337,9335151511563212128460),(1338,428),(1339,17833685210871661313736710),(1341,7969961798984629567622),(1342,12765664862997775466522),(1346,1139547609688113333),(1347,9335038901779036323954),(1348,9150638968851158327395),(1349,15435489319),(1352,986407080079573106),(1353,1139539913039519898),(1354,9298280537015010918515),(1355,71032915275520298536501362),(1356,129207314800838),(1358,136905573990569),(1359,118211594494102),(1360,9187564045425673248975),(1361,118209782145162),(1362,2515296122368783587787465577086982),(1364,71032952232058840738758770),(1365,563003285842837578),(1366,27506161805062804009533446),(1368,8634067138824709456076),(1369,9335174018562608398450),(1371,1135039612953886941),(1372,503678055741790088286143465109240276279323),(1373,123709823836364),(1374,13356005721448725102666),(1376,136905372786864),(1377,24181431311140196295327758),(1381,57493472040896943377563325027922133018),(1382,127007485706326),(1384,32039412254177976394047494),(1385,1139539913509396685),(1386,1139539913509298381),(1387,12987052816778052313120),(1388,9187564045424532250829),(1389,1058470170803519626),(1390,136905372410025),(1391,563003285842886688),(1392,1139534962686836850),(1393,62129386946608),(1394,1139547610493157490),(1396,47834259308566),(1397,113812741644303),(1399,118761685926023),(1401,8486475169637500305608),(1402,1035945575932575944),(1403,1657386792527863887),(1404,136904298954967),(1405,1035948325181448397),(1406,1121511768487010418),(1409,136905372663977),(1410,1121523315976634537),(1411,623997044324473768516387455091),(1412,1121523315976364201),(1413,1121520564311597170),(1414,986406527370879090),(1417,12987503185538090393632),(1418,3758489632),(1419,1049459124130234482),(1420,986406526230118514),(1421,129758143275051),(1422,1058472370632253645),(1423,136904298946720),(1424,1139534963089514610),(1425,1058470171944542394),(1426,1139547609687883890),(1428,8892393606853006991505),(1430,1139534962821079154),(1431,8338910223695174844530),(1432,6863017555619065610390),(1433,62565896143685233074757654),(1437,11437373169657520209951),(1438,534855082268526168386226962446),(1440,9335174026812368273522),(1441,132503232192657),(1442,409868250168680467),(1444,9335169526511208865992),(1448,136905372827879),(1449,1017933924591100018),(1450,1139528917520367730),(1451,1067473522573025395),(1452,43432857034774),(1453,23879015370781403396653070),(1454,826978101976098343806891646990),(1455,1053962173465329862),(1458,123623216985036756824997898),(1459,26297235985448724523532298),(1460,508963937866612768),(1461,8043748803866770071667),(1462,75264635318065312367788238),(1463,623994324019996184319509495980),(1464,114859759901112008570535968),(1465,990912328974811250),(1467,1450016),(1468,4206335084793312657414),(1469,123709823361169),(1470,123708816728209),(1471,75264635367604908268863694),(1473,8892393559566422835232),(1475,9150287688078612226075),(1476,9298280541963685781725),(1477,8892398124191428870176),(1478,9187564043219535364128),(1479,1121520016971981005),(1481,1040449725516931207),(1482,1139543211641249949),(1483,1139547610090717298),(1484,8892127875780610080924),(1485,76473745654662473360932978),(1486,1121528813870022824),(1487,15089999664377422553120),(1488,63779392602162),(1491,8120623136),(1495,1139544860908806301),(1497,9298240006267967611082),(1498,12987070831177367224352),(1502,33853797224871843798065196),(1503,990912328437940362),(1506,15033679905),(1507,8154442783509445722226),(1510,76473745650166570851860680),(1511,124829708428950043334500394),(1512,9335174027361318961352),(1513,75264524642109967228846280),(1514,118761685434451),(1515,1116994974383554617),(1518,1139543212648267957),(1519,118211594018951),(1520,1008908581581832225),(1521,76473745564587181741637746),(1524,75264155639667351533183090),(1527,25994783138088232987738118),(1528,139103053611165),(1531,1139547605325471858),(1532,12987016787981637378080),(1533,1008927827130237128),(1534,9335174016363585175666),(1537,1121523315976626377),(1539,132506990485703),(1540,1139531664151781490),(1541,9335169526511208923336),(1542,1139547609419292786),(1543,8080281956762583310425),(1546,8670956121169920614514),(1548,1017931725836279922),(1549,1098998718152204402),(1550,708169410360627974136431861792),(1551,1085496717980950733),(1554,113812742332561),(1556,21476286496),(1557,1630361895557636173),(1558,198465338834984),(1559,9187537018878160076914),(1560,121510397894811),(1561,8892371093253520957623),(1563,1058472920589369458),(1564,1058466873409495179),(1566,127008761258150),(1568,76473745587108477003858034),(1570,9335137998014275797193),(1572,986406525491798130),(1574,463919145969901590),(1576,1139540460714762354),(1577,517973337956999210),(1578,121510599188622),(1580,1139544861915750605),(1581,4612231007314787958815),(1583,9150593986729276547159),(1584,1135039612953878729),(1586,120960977158219),(1587,416),(1588,9187564044872695849074),(1590,121510733349021),(1591,66499000698567076326113426),(1592,9187514500331140137160),(1593,181974812164168),(1595,8855419042361449373723),(1596,1044962122311057576),(1597,1139544862318362829),(1598,1121523315238314134),(1599,136901546647641),(1600,132506923630797),(1601,12618090908207934595091),(1602,1085496717980852429),(1603,172630506692658),(1604,136903762043084),(1605,8670987640872774353051),(1606,1121523315976560841),(1607,63229099728949),(1609,8560329705974532849870),(1610,990463861641951598581708652594),(1614,1139539913106604205),(1615,7748434218219788238904),(1616,1139547610493149365),(1617,1139544860908806325),(1618,1139547609687875765),(1619,16643448864),(1620,1612416766616059942),(1621,108208048433055081739894822),(1623,166033839439910),(1625,9335174030111171772494),(1627,1121520016703463627),(1630,1121528812863561910),(1631,9335174030107010637969),(1632,139104597278893),(1633,130306826453197),(1634,563003285842821152),(1635,123159866687693),(1636,1139539913509404845),(1637,139104395952301),(1639,139104932864033),(1641,57181517660198),(1643,1085497818096500936),(1645,1035947225669820618),(1646,1058466323519627468),(1647,65893320177534707198853134),(1650,886441239347285044121161228386),(1651,9335174029561080512725),(1654,1139547611365736648),(1655,986399382491603098),(1656,13651153627726985224245),(1658,995413179554685074),(1661,66194370657973198062354454),(1662,129207784562827),(1663,127007486197961),(1664,1711436585998639196),(1665,1121520015696437393),(1668,1053965468711075873),(1669,13892698187),(1670,1612416773058781282),(1671,932355637140144266),(1674,129206509101195),(1679,129206509478030),(1680,1135039612953886923),(1682,129206509478086),(1683,111611974221965),(1685,139104396075040),(1687,1139543212648243404),(1688,131951998935070),(1693,544759813907237043329574289551),(1694,75263639076759851607670918),(1697,50031738830877),(1699,100067437764751),(1700,1121530463137489065),(1701,130306021105862),(1703,113812943519879),(1709,1121528812863414441),(1712,9335137988668561154249),(1713,1139547609419415733),(1714,8486322015906839584791),(1717,9298167939323516395550),(1718,1085495068377948360),(1720,9335174030110165246157),(1725,1842004685268148230),(1726,175929981050912),(1727,14020966716625668972576),(1728,26038665265),(1729,1824007878944710662),(1732,13429788193594314203180),(1733,27112407089),(1737,981904030141407378),(1738,118211393167499),(1741,9187564045425740357849),(1745,129207784546474),(1750,409860003831472142),(1751,136904298438801),(1753,37782510941182860168790047),(1754,118211392708743),(1755,1139531116342476954),(1759,623989789920897730672067838097),(1763,1058470170803470504),(1764,1711436585663029293),(1767,1040455772025569414),(1770,1139543211977072800),(1771,2176950014819271065606),(1775,76473561110659443088392348),(1776,63145347823026137458639241922925191199),(1777,1040449725651321031),(1779,164380478373928),(1781,309519770017737199617038344206),(1782,15032655903),(1783,11437499272096421175334),(1784,127008023109774),(1786,128107534688406),(1787,175937967030304),(1789,67706339863987692309151880),(1791,76472638732920062094139546),(1792,12987052816778924843040),(1794,21475098641),(1797,1121528813870399654),(1798,1414162722278776874),(1799,1139531116678127770),(1802,1040450824827379878),(1806,136905372827849),(1807,113260302041103),(1808,9335174030109829619916),(1809,113812943544455),(1811,1058469622188712090),(1812,1008926173902356513),(1814,8855274911783164182555),(1815,8264843959344266731547),(1816,216190376380383246),(1818,1540348726211133462),(1819,837756402579759239),(1820,9335174025712856965339),(1821,202317723697256),(1822,413),(1826,995415378779332754),(1828,1139539913509134509),(1834,1139547610761625714),(1835,8634112154473641828406),(1836,1135028616763613340),(1839,7969961829223346978962),(1844,1085494518957547689),(1848,12765628834750780792858),(1849,819742001720664094),(1851,9187460452737296728210),(1853,9298140884736309698590),(1856,9663946783),(1859,1121524415823773900),(1860,129207314800782),(1863,136354475982937),(1864,4132543606551738744881),(1865,120406858768467),(1867,175938504933489),(1868,1139539913106628796),(1872,927841589400092687),(1874,1013431426891849943),(1876,13208337187767973437495),(1882,1062978719843827884),(1884,1040455773166624950),(1885,9298240006267967209642),(1887,1179697),(1894,76170591758938245439946782),(1895,136904298954956),(1896,9150404784419448447030),(1897,13872496542763753201720),(1901,8486430102296889712670),(1902,1085496717980836020),(1904,8043708259925788049435),(1908,117659959279639),(1910,1116992773749678110),(1911,27505239328229385457360910),(1912,1117024661197946937),(1913,1117019163639873575),(1917,11437373169657520111647),(1919,21475762208),(1920,11437373171306787553299),(1922,1008919576832638991),(1925,175929981067296),(1926,1121523864994152632),(1927,12322888959833724805134),(1928,9298140911124588765262),(1930,1080977170870697999),(1931,1824026575072108616),(1933,1837537373954220104),(1934,129207314800655),(1935,127007485730951),(1941,129207314800775),(1944,1751932692720738310),(1945,12618036865563303231567),(1946,5111783787106199810167836115632335),(1947,1139539912234213546),(1948,1085496716705767594),(1949,1085496717511073962),(1954,119856431841329),(1955,1751930493697449994),(1956,8670965129471573074093),(1958,1121523865665241272),(1961,8855274878243026100282),(1965,891425031574052344718489354278),(1966,9187537015030876397771),(1967,132506252083360),(1970,17833574498879822037737478),(1971,8276109519629990815796426610901030),(1975,136904298823840),(1976,136904298463389),(1979,222653185146895),(1980,14316033520725496619046),(1981,950361788171845811),(1982,139104396075184),(1983,132505983983792),(1984,9335174027912148689113),(1991,139104060121269),(1995,132506654941360),(1996,9335174025712856998109),(1997,12322906976431257542670),(1998,7261399777570449922909246547361830),(1999,33853944816841031007215656),(2000,33853944816850376856051752),(2002,7181131802),(2004,10551947481162623221791),(2005,234214120738668559),(2007,13355929156955451023419),(2008,9150620967646654177296),(2009,8043618185727237677083),(2010,9298276025712023183453),(2012,7707625162205849375140690553921585),(2014,9298280541962477576307),(2015,463914196288331787),(2016,1711436585662947419),(2017,1630361895557537869),(2018,13208332681419566997559),(2019,1121528812595151024),(2020,58827831959600),(2021,9187577550176570228920),(2022,136905372278929),(2023,16644489273),(2025,8634112156672665083962),(2027,544988887064903712),(2028,9335110971468507898056),(2030,11142315362309506523184),(2031,16174678121),(2035,15053083657681976754216),(2037,8043708243427744768027),(2040,104576326557677776622018591),(2042,11878727712),(2044,10604380193),(2049,8670987641972487307402),(2050,132504641413265),(2051,262161),(2052,131956428505120),(2053,1966112),(2054,13872496536165609562167),(2056,1117005969499996217),(2057,1515552),(2058,1932092624492707862),(2059,111829881506892948957519927),(2061,86867525984283),(2066,13208386729564038815799),(2073,708177872841491411418101317646),(2074,927843788423381007),(2076,76473745668175471400419512),(2082,9298086840441269624910),(2083,13824679951),(2085,131947905556559),(2086,131955220553809),(2090,9335137998015013798060),(2092,9298140900131283918875),(2094,1135035761441079339),(2100,168777115385871),(2103,1040455771018895529),(2107,85765866643483),(2109,8043618171438351753274),(2110,8486484144393913065499),(2116,1414162721943052317),(2121,9150593984536695742522),(2124,67706339863981644793864328),(2130,76171182131347190535807123),(2131,986399382491603083),(2135,129206508986507),(2144,1139531116342124698),(2147,11544100917),(2148,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536742 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21644298fb30185 0x11c0a2802510ae 0x29d463387690f36 0x19d4008854b05f2) (w 0x152c31b40258bd2 0x2dc00040478022 0x11745ac8517023e 0x3f4c02c86630016)) (q (w 0x21ac437885110da 0x17e0af886510ea 0x27b456b81c107b1 0x1d844188837048a) (w 0x26ec082810f0e7a 0x440af85170102 0x1bdc71e87c70eee 0x57c15d407188da))) (q (q (w 0x145c0388e2e81f3 0x17c2f4807181f2 0x360207cc011008e 0x16434888b3191e) (w 0xebc5308003002e 0x42c3b084c3070a 0x2d6428b80ff021e 0x314a08bca750e86)) (q (w 0x21fc100853f11fe 0x11ec3dc81171102 0xb3a08bcab1080e 0x3c1464789ed0382) (w 0x13c408b889d1136 0x38f438c815f01f2 0x11b437b8a751302 0x9450f804700be)))) (q (q (q (w 0xbac01f40f98022 0x16ec2898c5305be 0x9dc13686230d0e 0x2ac420386110c16) (w 0x217472b807109e2 0x3e442d885910c2 0x11c23d87b900be 0x17a40088025143e)) (q (w 0x1c647858874804b 0x44c061405f9c7a 0x322038ca750ed2 0x1c444788910102) (w 0x17c2648c1d055e 0x57c53a8981055e 0x3c2c08040718022 0x1aa471e8719055e))) (q (q (w 0x14fc45540c388da 0x184438a8f0b13de 0x38f438c8ab1080e 0x30a064c47b0f72) (w 0x17c13980c909e2 0x940238071143e 0x28b42c940258022 0x1fcc6da8e2315ea)) (q (w 0x21bc43a8059200e 0x1c652a859480bf 0x1e6c02f8bd70e29 0x444358fd318ce) (w 0x2a9202fc047004a 0x3c1c1859f168a 0x342c061c7dd1b5a 0x319c367806b0f36))))) (q (q (q (q (w 0x44c6d6853f0193 0x4444b88ab1166 0x2d240ad40f98bd2 0x1d82080c0031a9e) (w 0x1ac04589151e8a 0x16453a89810202 0x9433a801101f2 0x30a080c05f008e)) (q (w 0x342c2cf84e90782 0x319c3b4806b0f36 0x223444e8a751b5a 0x337a061c5e91366) (w 0x3ecc42e8e570192 0x57c061810110ae 0x942f486750022 0x3e2061c05f008e))) (q (q (w 0x11c0128675174e 0x2272064c05f0186 0x30c0648501141e 0xe0a061c05f008e) (w 0x130a064c8b313fa 0x3e607f81052192 0x1ce419c811d03b5 0x1a4434b83ef0f22)) (q (w 0x38c06e806b0082 0x204407c84b502d6 0xf4c2f4838500e2 0x1e3453a8981094e) (w 0x22cc29f80c908f6 0x32650f80111156 0x117402c800b0001 0xfb403581391016)))) (q (q (q (w 0x43c0858e0f1bfe 0x3e653a898101fe 0x4222080c44500b1 0x28743274117867a) (w 0x45c41284f10d0e 0xe0c2cf82050b76 0x3c03581011cae 0x3e425a816b01b2)) (q (w 0x1aa453a898108ba 0x1a4c1a540f988da 0x13740fe813b065a 0x1db434c8735080e) (w 0x4147988d7b0982 0xfc26384a701fe 0xb7416f80e301ba 0x38041dd871503b2))) (q (q (w 0x3e44088fd70912 0x38f43bb83d30cea 0x3e640c8a750eb6 0x204470084c7177d) (w 0x287c07c838500e2 0x3c2c71e8777001a 0x38f463387190f36 0x17c06180c90022)) (q (w 0x20b2012c025008e 0x17e07f81051572 0xf9a012c0251029 0xedc56840718a2e) (w 0x3c51c8ff101ba 0x96012900a801f 0x21dc43486251f81 0x30e71e87d110ea)))))) (q (q (q (q (q (w 0x22fc44381130b8d 0xb7c10c40c9912e 0x35f433c8d7b0dae 0x189402782a70646) (w 0x1c642f484ad1132 0x3e671e87d10eee 0x3e47888d011111 0x30c06480590016)) (q (w 0x21f207cce3d0fa2 0x45e446886b1f52 0xe8208eca751302 0x51653a87690226) (w 0x14540a28f0b10ad 0x47406180f90192 0x940088e3d0e32 0x130413c86688187))) (q (q (w 0x2d6428b80ff016e 0xc0798adb095e 0x3262a582af00b2 0x1bfc0648ba710a1) (w 0x219433182a71afa 0x57c43a887710da 0x1ee471e87770e32 0x326008802508f6)) (q (w 0x9b46bf8e931741 0x91407f82e10c5a 0xc8c3b081dd0a2e 0x1f4438c88bf110e) (w 0x19e207cc2af1c7a 0x13c3b0867b03aa 0x165c56b88210c4a 0x38f43e887770bd2)))) (q (q (q (w 0xb7c26b8f9e823b 0x35f433d81458cf2 0x222404a83230ec2 0x17a42cb80f9023a) (w 0x25671e87d10e32 0x22b44318273073d 0x19e416f8f9e81f3 0x13c1918d7d023b)) (q (w 0x7cc3b080f90c4a 0x17a406480950a2a 0x38f43e887770e32 0x307c012847b0d46) (w 0x442a585970186 0x19e416f8fa0812b 0xc8c3b08d7d0cf6 0x228445180c38c4a))) (q (q (w 0x1c643e880950193 0x17a42cb80251c7a 0x3ed40898526812b 0x21d459188bf112e) (w 0x404785886281f3 0x40cc1ab806b1022 0x38f438c815f1132 0x316a080ca751302)) (q (w 0x1d841918d7d028a 0x1f4438c81010c4a 0x152c07c8b231c7a 0x1f4406480110b2e) (w 0x165c0128e3d0e32 0x15d204ac0950bd2 0x1c344a7897f1bc2 0x2082064c7190e36))))) (q (q (q (q (w 0x196432f40f9804a 0x1f1c3e8848d091e 0x15b43128e3d0b32 0x21d4438887710da) (w 0x25604a900a8203 0x4294795800d0011 0x170c1288404828b 0xa9c3b0859b0aa6)) (q (w 0x1bf437f87311e2e 0x3c2c13c415b8df6 0xa0c30680c102b6 0x1f1c3c687b91afa) (w 0x11ec2f487231276 0x189453a852f1c7a 0x21b47e9810108da 0x30643a886f10ee))) (q (q (w 0x4060fe85c50b41 0x42c13681b90bd5 0x27f47d28677021e 0x319c3cd81011166) (w 0x3e445588b30a7e 0x4401280950182 0x135c16e811c8203 0x1d8462d87150fa2)) (q (w 0x3d947d2411d9c7a 0xb7c33c821d023a 0x1d8438a87d105ba 0x17a402c800b1c7a) (w 0x216c141895882b7 0xb7416f8dc91cae 0x1e3426b84d505b6 0x1c5408e87c70fa2)))) (q (q (q (w 0x189471e847b18b6 0x3e4080862502b6 0x9404a80c10bd2 0xffc78d40c18022) (w 0x22e451f8b9f0b7a 0x1f443d588ab1166 0x14c445740f99c7a 0x256429f82828203)) (q (w 0x8740808417114e 0x316c33c84d709aa 0x77407c86251afa 0x1e3441087610646) (w 0x11ec38c87c70fa2 0x9400880c11c7a 0x10f44ac40c1812a 0xa0c6e481dd1856))) (q (q (w 0x1e6c38a85ef1afa 0x1c643e387d10f1a 0x11ec63387610a5e 0x226c45186251c7a) (w 0x3044d9889d1142 0x960088025012a 0x208204ac48104c9 0x8cc6294047808e)) (q (w 0x17fc2b585bb02e2 0xfa060c2430c02 0x2064082908904ee 0xb7423686a9100e) (w 0x3afa07cc71505be 0x1d8407c84fb16f6 0x11c40f8025101a 0x9c0c740479042))))))) (q (q (q (q (q (q (w 0x402a013ca751302 0x30c40f4047808e 0x11c71e87190fa2 0x1cba061c5970bd2) (w 0x1a8440882830956 0x206440b80910a7e 0x11ec3c68e3d0f8e 0xb7433c83c1043a)) (q (w 0x1c542f787d103ba 0x207c3128e3d0ec2 0x11c00880250186 0x6ac3b988108187) (w 0x206c40b809111c2 0xb7433c83c1043a 0x17bc3e387d103ba 0x189471e87610e2a))) (q (q (w 0x440618025103e 0x9b401f4025808e 0xfe25a85f10172 0x2032023ca411495) (w 0x401460540c38dea 0x6cc803880301f3 0x137c2788c09172a 0x22fc41b90c10846)) (q (w 0x38d2080c10501fe 0x13040568167080e 0x5a416e84c7059e 0x1640058c0f0e2a) (w 0x38f43bb871901fe 0x47653a875b1302 0x38f438c8f0b10b5 0x31c0a1854882b7)))) (q (q (q (w 0x95420241699016 0x1d1c799813b067e 0x38c2608f31080e 0x380467d84c70776) (w 0x5a440884891fae 0x1c6407f811d02b6 0x29d43ad8e3d0eee 0x4304416411d8bd2)) (q (w 0x13940fa415b87be 0x401c07c87f882d3 0x401c3f540f98366 0x2e5407c8b7b0317) (w 0x108c0b488071812 0x94008811d02b6 0x404410810501fe 0x4401280c3101a))) (q (q (w 0x120450b882881f3 0x131c4198993005e 0x10a405690c11b6e 0xb3a017ce3d0eee) (w 0x1dc4223846b05ba 0x1304203813b06d2 0x131c1dd816701c6 0x12247eb8e0119f6)) (q (w 0x414253802f1022 0x260471e87770e32 0x20340808a750eb6 0x4401280c301fe) (w 0x68c0c5402f81f2 0x203401790772012 0x59c20d402f81f2 0xbc41040f98d82))))) (q (q (q (q (w 0x2c640798058805f 0x15243d1874880b3 0x246ca83368203 0x34bc4d68949059a) (w 0x164a08ec1010452 0x174449983ed06f2 0x884115415b80d6 0xff41f583b10006)) (q (w 0x152459687eb065e 0x5ac1e8806b02b6 0xa3c08e8a751302 0x47600880250d9a) (w 0x57c0adceff1e29 0x402a0b4ce3d0e32 0x476410802f023a 0x55617c81551265))) (q (q (w 0x164a0c5c1a90011 0x62a0c7c5d1188a 0x62e5a9800d0852 0x243208d4f1815) (w 0x343c60541a38c36 0x1ac1f681a30846 0x2d4c53a898102d6 0xa3c00682c10a92)) (q (w 0x22ba038c07103ab 0x1c478e868f1f4a 0x75453a898102d6 0x94008880d1042) (w 0xbe239811d005e 0x1c540ee80dd0749 0x1d8425a86d70be2 0x9ec834816a80e3)))) (q (q (q (w 0x17c44c080b9052a 0x1bd453a8715096a 0x94157880d023b 0x2b7c24080aa83ab) (w 0x75423941d9899a 0x3ddc6c5876083ab 0x38f438c8d7d03d3 0x3c3c1da83cc83e7)) (q (w 0x13ac1d488da83eb 0x1f020fec8370012 0x2b407981fd00b2 0x10a438b8b190c8a) (w 0x38c0fa405981fe 0x221c1ac834102ce 0x22844558a750e86 0x154c1de89de83eb))) (q (q (w 0x131c5b289d51326 0xe8c74484c300d6 0x3fc253859703ea 0x29d44c0810b021e) (w 0x27f426541f59142 0x204415781f503fb 0x41402c846d0ec2 0xe8c0fe41f58cea)) (q (w 0x130c1c280f9110e 0x22ac41b81f509ce 0x204407f82af094e 0x41402c846d0ec2) (w 0x7cc1ee40f98cea 0x59c07182ce83eb 0x1c64408810b03ea 0xb7453a89811c7a)))))) (q (q (q (q (q (w 0x41402c871501f2 0x75401280110cea 0xb8202cc02f101a 0xc9414a81dd042e) (w 0x1b144aa871905de 0x48416182310d8e 0xe140408b5a81f3 0x38dc636833916e6)) (q (w 0x2c645238a9f08fe 0xabc1e980f901b2 0x1f4a07cc42902be 0x32c26384810c46) (w 0x2433f88f71522 0x62c0d485491546 0x10a407c8887001a 0x1794263867a8197))) (q (q (w 0x19430f85490c46 0x25544bf82ef04ce 0xdc44340f98852 0x3645488ea50102) (w 0x3e4363812102d6 0x195a01bc0cb1142 0x1b5c0ee82dd0172 0x1d8438a84b50be2)) (q (w 0x204201bc2af006e 0x203402c803700e2 0xbc0128011055e 0x63a012c47303aa) (w 0x2a438d402f8852 0x3cec179850a806f 0x1c5868c1518de 0x37b401240598852)))) (q (q (q (w 0x32e008881680e3 0x235440882531471 0x1c401280c31026 0x5bc500867c8187) (w 0x3134245876281f3 0x1b040b2807d00ee 0x13fc46a881104c2 0x20441a08e710716)) (q (w 0xa34787407791aa 0x31341c6816501c6 0x29d43b4874300ee 0x2044209847b0f1a) (w 0x336c407407791aa 0x1cc0b7838500ee 0x2dec29d84c70902 0x57c0e181851d02))) (q (q (w 0x1ce46a8a750ed2 0x1ca03bc18513a1 0x1c4065881f0bfa 0x204c00880250186) (w 0x1ce03b81c28023 0x101c0f5848105a1 0x61407f81610982 0x1de27388d51022)) (q (w 0x940af821300e1 0x2ddc56040118022 0x14a2038c011004b 0x1854598407d9606) (w 0x1f04038904c8187 0x3ea429183808197 0x29d44c0875f0d56 0x45c408854f077e))))) (q (q (q (q (w 0x1c40658a751302 0x191c164866e8197 0xd3419c879f08fa 0x20347d486cb0e82) (w 0x45e40788130102 0x57c63b8f1512ed 0x120446f87810f0a 0x3bbc2eb8b1a82c3)) (q (w 0x32240448ac3049a 0x2234280889f1e0a 0x45c0b0886b10fa 0x9fc28c408982be) (w 0x11844a8887b1dc2 0x1d0c0af850708c6 0x26043e280dd01c6 0x224804881114ea))) (q (q (w 0x1c406586cd0a9e 0x2046f540898022 0x32e1fb88bb10e2 0x222478880c91dfd) (w 0x32c064c88310ca 0x1e5c44f40cb877e 0x376435887d111a 0x224c45d8081010d)) (q (w 0x21c3cb8812810f 0x32443d4087901a 0x21e06e80cb010e 0x21a4064ccc510ed) (w 0x1c404480868197 0x2267a98864810f 0x45e48284810a0d 0x131c08b41618036)))) (q (q (q (w 0x20340b088110d56 0x45e40a904d1026 0x57c45d8f15122d 0x222401b8efe82c3) (w 0xefc044816107ee 0x596126821a806f 0x5940d4c5171111 0x200406481610226)) (q (w 0x21c08b80dd006e 0x298201bc01100e2 0x1a043d08691068a 0x1d0c3cd8953044e) (w 0x319c5a287771302 0x21bc71e8a750716 0x21e43688651fa6 0x1e3438a81d7007d))) (q (q (w 0x21fc440847b0a7e 0xbe40438113095a 0xfe2a585e90cea 0xf5c57984071555) (w 0x331415183dd1022 0x2b7c2408a750eb6 0x10e40058aac810f 0x11f459e843106c6)) (q (w 0x38c2af400b95e6 0x3640b3800b1022 0x10347de810d010e 0x26043b483f30902) (w 0x133453a8cc515be 0x2e436887710ca 0x21e00581130351 0x44c04384cd0a4d)))))))) (q (q (q (q (q (q (q (w 0x2e008803f0016 0xe2c3c6815510dd 0x40d41a086c108f6 0xfe0af886d10ca) (w 0x24143d785490f31 0x204401f86ab098e 0x6ca01fc63b0542 0x2d0c2ff40878bc2)) (q (w 0x19f43f989b10b76 0x2b7c1fc87d10902 0x21dc43284cd1c7a 0xfc41040c9807e) (w 0x12045ea8a68807f 0x23345da876901b2 0x2a436387790e26 0x20442668113122e))) (q (q (w 0x2c064803f1b66 0x2e4098011006e 0x18042e985890229 0x3b429240378bfe) (w 0x203c256875e807f 0x2e00588010016 0x2a647e8c891209 0x1d9a005c00b1029)) (q (w 0x2c36640c98ba2 0x181424d88d88017 0x130c7ae890081bb 0x294a076c0dd0982) (w 0x35240d9410d8396 0x45e171863b106a 0x13c471685db1065 0x130a0aac15f098e)))) (q (q (q (w 0x9345b441619766 0x15ac40d816587ee 0xe542208c728353 0x237c0bc836b076e) (w 0x1e0401c8951068e 0x10ac4cf80090e8a 0x206c040824d0c66 0x129c0d4810d2096)) (q (w 0xe6005859700e2 0x15ac0b280711035 0x254419c8562821b 0xfdc126899f0e8a) (w 0xe4086854d1036 0x118c5ac403980e2 0x206c1fb87db00a6 0x14e40884a70cea))) (q (q (w 0x13c0718d7b043d 0x3bfc086c8bb0af2 0x38f43bb871900a6 0xe44088517020a) (w 0xf9c038880d0016 0x330c5a8403980e2 0x4bc2148c33022a 0x2fa2029c0110852)) (q (w 0x125c61e83370846 0xea461b80090396 0x2d4c5858dc7073a 0x1f2038c5471612) (w 0x2e2447c8337198e 0x45c6308071022e 0x14c008900b00e2 0x252a029c00b0072))))) (q (q (q (q (w 0x2b621480ad1726 0x2b045e78243126d 0x2b46308bd30a7a 0x2e3410084c7208a) (w 0x1c444081171112 0x41626383fa815b 0x16ec650856b02e9 0x41411787670366)) (q (w 0x4f46a48481049a 0x10dc44441058c76 0x22040568883020a 0x203401c807100a6) (w 0xe600580110caa 0x284482a82231ef9 0x20bc4dd85da80a7 0x404c339407182be))) (q (q (w 0x25ec24d8589015b 0x5c00041058022 0x130c000c38514c2 0x1d0c07f810f0216) (w 0x41453a851716b2 0x41640682af08ba 0x131c08bc9df1325 0x22940e289ec827b)) (q (w 0x4f426183850d82 0x9245b286950dc2 0x3fc087810b01c6 0x1d8439e89810dee) (w 0x29d4236851716b2 0x20402981051022 0x416406854b055e 0x59620e849515e5)))) (q (q (q (w 0x20bac49b1f79 0x130c085810f055e 0x1d0c07f82430f9e 0x29d428b8b590ec2) (w 0x11740ba8165066e 0xe4082880d0022 0x87c45640018016 0x5e663286c08217)) (q (w 0x6a608b810b098e 0x1cf407f810f16ca 0x1ddc4c080810a2e 0x44088e3d14ea) (w 0xe4005880d020a 0x131c27880708003 0x6000900a80e3 0x29d43a18b5d07b9))) (q (q (w 0x6000880e820b 0x4341c281550985 0x4140b5850501fe 0x1d0c4c08e3d0eee) (w 0x34f41d5410594ea 0x2c6458b83c301e6 0x25845bf410d8852 0x2482087c4290c76)) (q (w 0x3cc69e89a70672 0x2c641e1838501b2 0x556214815f098a 0x11620e2cc29006d) (w 0x10a40e2854912da 0x1b144aa8719025e 0x55407f816b0d8e 0x20340408429007e)))))) (q (q (q (q (q (w 0x2acc1728ae4825f 0x31045cd830f0b12 0x1c4345854911f2 0x3872038c63b06ce) (w 0x131c63685891716 0x1c409e817882ab 0x35ec0d481050e7a 0x1cf43bb80ff01c6)) (q (w 0x204471e851716b2 0x44040880d025e 0x1c600580010072 0x19400480590a91) (w 0xfc58c810d01e6 0xdc440403f821e 0xbc419282010486 0x1b1c36289550e32))) (q (q (w 0x19c194403790ca 0x11fc0c08e37003e 0x5ac06c806b148e 0x24f43fa80370242) (w 0x28940af803f01fe 0x2db201bc4290eea 0xfe214863b12c2 0xde008803707cd)) (q (w 0x8d41198b651ecd 0x9142b8820103fe 0x19542f487610492 0x26042368865055e) (w 0x204423d878d14ea 0x21fc0058001006e 0xf9c008803900e2 0x6366881500e2)))) (q (q (q (w 0x3640da84070e05 0xd5463e856708ee 0x52c524400b8b0a 0x107422d85d90cde) (w 0x2f4432385f91c1e 0x300c01bc97b066e 0xe65698c8915a6 0x9f202ccf791bdd)) (q (w 0x295c23c8aef08ae 0x3a1c3294067883a 0x36bc3f9406780ce 0x10a45c780ee80e3) (w 0x11f420e8de281c7 0x7240d940ef88f2 0x160473487e681e7 0x337448088f6820b))) (q (q (w 0xc9c67f8ad90c0a 0x120429d410d8746 0x4162a38104825f 0x151c1318c1f066d) (w 0x17fc6a58b5e827b 0x6fc20586f28297 0x235440880e502c6 0x6062c48cd682f3)) (q (w 0x39407080db17dd 0xafc03d81ee8353 0x72623d86a307ba 0x1ec15f89c70579) (w 0x1b9a0e5c03d037e 0x1bcc35d8043042e 0x75606d80e102ce 0x1c2409081cb0271))))) (q (q (q (q (w 0xa8c43241cb9206 0xf2a0f7c86d10d2 0x104455541f58902 0x17446038a9883fb) (w 0x7dc07c420587e2 0x223c436907d05e2 0x86604480ca81f3 0x2aac07380df0aad)) (q (w 0x21dc0f783f315be 0x29d43ad88650196 0xea421a41ef8822 0x11e210dc0070262) (w 0x2ba210ec42b018a 0x3c045bc80e702ae 0x6fc1a08fc51f7e 0x1e3423687090b2e))) (q (q (w 0x2b7c228422388f6 0x12040838816844f 0x8ae2a08610820f 0x19ea117cf2b0011) (w 0x1f4426c87c918fe 0x3dec5cb42319c7a 0x13e44094251932a 0x134c3fb4253900e)) (q (w 0x3dba12ac8050fda 0x162455b425795b2 0x98641588b10a66 0x882132c8d51021) (w 0x151a00fc0b1003e 0xeb2136c53d202e 0x9de56d8dcf06c2 0x202213dc3e505d9)))) (q (q (q (w 0x39c34e427d8022 0xa362a28a0684ff 0xbac0c1806b0de5 0x39c147c7e301fe) (w 0x6fc49282bd01b2 0x2964124846d0e12 0x924147429185b6 0x296415c80d901ce)) (q (w 0xa3e2368709057a 0x296414cc2431ebd 0xaf2153c1850547 0xaee23687091dd2) (w 0x61413e82911019 0x207c40b8ba704ca 0x2a401f801a8583 0x2a6157831c807f))) (q (q (w 0x3f46448ce7066d 0x3c04073869081fb 0xb260df8cd28587 0x70a166c0332015) (w 0x3c452f8ff916fa 0xb0466782cc81e3 0x15ac33842cfa016 0xce4203855b1742)) (q (w 0xafc06c847d08f2 0x11ec3c6846d0e12 0xe142dd85b285a3 0x144455589d503ee) (w 0x1cfc08988431ad6 0x184c1328e290822 0x37c31f411384e6 0x1aa4384826501b2))))))) (q (q (q (q (q (q (w 0x1e2420a822a85bf 0x8ae35086990d22 0x20f41d3818d00e1 0x6144e58f6e80e3) (w 0x406c17f42e191aa 0xb8439f81ed1b5e 0xb04166881b00e2 0x2a2c15f4071a016)) (q (w 0x9cc39f80ff05be 0x1c248058071101a 0x1b94449407188da 0x172c4ea42e18d1e) (w 0xbbe0d08dbe85d7 0xbc645682231111 0x20c36d80130519 0x241c35d81ff1ef2))) (q (q (w 0x6fc780828f063e 0x1c2437b8265030a 0x57c23d878d08da 0x4e13285970446) (w 0x12fa041cafb1edd 0xe6c0cf80831b7e 0x402c46a8185059e 0x20a2041c2c1059a)) (q (w 0x99411180130326 0x203c11188168027 0x994041880d0327 0x32ca038c0712016) (w 0x162041c3d315aa 0x1f740df80751e8e 0x213c45690331132 0xdbc3158fb880b3)))) (q (q (q (w 0x39ec7668adf0a1a 0x1ae47a3811b1086 0xafc34c80b70282 0xb5c39f81ed0806) (w 0xc8c0df82450492 0x2c8c02c849f0ec2 0x1f4438c880d04e6 0x1c2448186f71c7a)) (q (w 0x152c041846d0d52 0x194a02cc2c100e2 0xce4210855b0ad6 0x35423e84790012) (w 0x1e34236870910e6 0x120c07540d588f6 0x35440884111472 0x2b7c1b784811a2a))) (q (q (w 0x6fc43480cb099a 0x21ac43688771646 0x152c04183d30b2e 0x35602c82c100e2) (w 0x3ae44682310235 0x1c6426687a915bd 0x2054118ce3d0fa2 0x1ae405b828d81d6)) (q (w 0x100c1198699057e 0x92416a82d70e7e 0x1d841918511048a 0x3541398b231042) (w 0x152c041805902be 0x1c2471e871900e2 0x166160846d0d52 0x45206ac5a707d5))))) (q (q (q (q (w 0xb22166cc89197a 0x19b440b856b0a7a 0xb547e3863d14ba 0x8a43b083230486) (w 0xabc71e871900b2 0x21a202cc2c100e2 0x7f6435887703fa 0x1fba02cc03300b1)) (q (w 0x7b431c8f471a06 0x7fc1198f79057e 0x1aa4121824b02a6 0x1d8428886f70e12) (w 0x164406827308da 0x152c59182c100e2 0x61446a82568593 0x1aa43b4825284af))) (q (q (w 0x38f42368a750fa2 0xb240cf880d1042 0x95c2a580831646 0x94e160807100b2) (w 0x2424002892b0cdd 0xfb428483650c7a 0x1e2c0be819f1cb2 0x3dbc659831d0a66)) (q (w 0x94c11482cd14be 0x1c415783d300b2 0x59419b40598582 0xafa0b2cc891f7a) (w 0x87a0becf790586 0x13c78080e70d3e 0x2c54241865a84a7 0x180422482431e66)))) (q (q (q (w 0x1fc03c856b07e6 0x1b04754804f0712 0x21b443288770682 0x1d0c71e87770bd2) (w 0x11ec3c68a750eb6 0x3c0413f82be84af 0xb5c0ff82331b16 0x9cc19185110ec2)) (q (w 0x11b43848e3d0e32 0x9fc12b886a84ff 0x204410d8adb070a 0x1641608c1f02ca) (w 0x2a4038854b00a6 0x2bcc248843084af 0xfcc408848102ea 0x32c02781ef15be))) (q (q (w 0x1954432886910ee 0x3aa065ce3d0eee 0xafc05b86bd0462 0x7fc119873f1b16) (w 0x14443b082d505ae 0x32c13988210646 0x11b43848e3d0e32 0x2a412b881502be)) (q (w 0x152c02982c100b2 0xf0a065c03300e2 0x248423f8c8902fe 0x10a429e8a070672) (w 0xc7423d878d018e 0x1c640e240eb855e 0xb0406580711c7a 0xdcc241872682ff)))))) (q (q (q (q (q (w 0x3aa402782270a8a 0x219443b83411f8a 0x38f43bb886b10da 0x42a0e2c47b0f1a) (w 0x88c350889b009e 0xb6416b8245101e 0x71417883230ec2 0x38f43bb87190b2e)) (q (w 0x5fc40880cb00b2 0x1d8412185fe8197 0x1c469580ca8217 0x21b47e288648197) (w 0x17fc0c0860082ff 0x32e01980ca8303 0x5f20e2c17518e1 0x144419184030466))) (q (q (w 0x9cc0e288110ec2 0x1bdc38486a9101a 0x14c71e846d0e32 0x16403882c10a96) (w 0x2344064417d8196 0x14cc075801a8193 0x3fd430040eb8932 0x15ac6408f4d05aa)) (q (w 0x1e3407588111d52 0x164436886508f6 0x5f416080cb00e2 0x3ae0758816838b) (w 0x71407581931021 0x32c02c82c102fa 0xb7c0df82be81d7 0x11b438481ed20fa)))) (q (q (q (w 0x3dc439f80ff04e6 0x3ac0c28b1f101a 0x29720bec2c10196 0x21dc29e867b0c46) (w 0x131c064826502fe 0x1e3471e87d10a72 0x3ac0c282af08f6 0x1640be80cb00e2)) (q (w 0x4c07c41938582 0x1aa43b4819305e2 0x38f42368a750fa2 0x3dc429c81c3098e) (w 0x99458f817d0192 0x16406580eb030a 0x206a009c2c100e2 0x17c202cc4df0e66))) (q (q (w 0x36406f863f01fe 0x11b423487090d52 0xc82038c27304ca 0x1c8c38486a902a6) (w 0x32e38c8f0a8193 0xafa06fc12319dd 0x8aa075c0e7037a 0x11b207cc40303f2)) (q (w 0x20344fc81538192 0x134332891e82fb 0x15a0c9c547003a 0x4c0be854700a6) (w 0x89402a4053855e 0x6bc14587de838b 0x1e742c0842f18f2 0x4f62a38263027a))))) (q (q (q (q (w 0x1f4424384831f71 0x2b7c66287610e2a 0x228445f81af9c7a 0x4f45d38897149e) (w 0x14c0c9881100b2 0x4c0be80631012 0x2a5c29941ed855e 0x183c3788adb073a)) (q (w 0x98c09e879d085e 0x64c0f680550bea 0x151c031880900a6 0x14e0be82af0026) (w 0x25c402a40638066 0x6140be801300c6 0x183c29c41ed80a6 0x98c09e879d085e))) (q (q (w 0x23540f6806300aa 0xabc0be8053030a 0x38e449440538026 0x2c01b4063950a) (w 0x2e00980531912 0x23d45428a6314ad 0x295a01bc6491912 0xcdc3238cc1089a)) (q (w 0xcda09ecc8911ea 0x35a0becc890cce 0x13b41ce868d0de2 0x14f400540d78bae) (w 0x2e00980530072 0x31e42b58e3b1035 0xe671e87ab055e 0x7b62c38c931609)))) (q (q (q (w 0x2f4401cc5bb0071 0x2c8c0f68c790b0a 0x7be0098053055e 0x203c40d82cb1439) (w 0x1eac16a84c72072 0x337471e89391326 0x6cc32480630902 0x2a406b800b055e)) (q (w 0x24e2031c0530026 0x1834311866d05aa 0x11ec3dc880d04e6 0x7fe00980530b0e) (w 0x161431182e70cd9 0x17641398bd10c1a 0x1ee4031880d0362 0x7bc29e847b03fe))) (q (q (w 0x2a415780d70016 0x532005c0530026 0x161c2b2856303ca 0x3ad42eb803900c7) (w 0x24b201cc01300a6 0x16c41e2858519da 0x17646648dc718f2 0xabc01c81b1035a)) (q (w 0x264a01cc0530026 0x3e3c2638d630902 0x192401b85d70d0e 0x322447a817c806f) (w 0x1a245f8831281af 0x9cc30686230d0e 0x35c19885d7101a 0x11ec3dc80370366))))))))) (q (q (q (q (q (q (q (q (w 0xde29e801300a6 0x295c3438f490d11 0x184430684070c46 0x4f4406833104e6) (w 0x11ec01b87b90bb2 0xde29e80530026 0x2044406826d1025 0x2c01c8013006e)) (q (w 0x2e804847b0f72 0x14c005857f1265 0x13d4297400b8026 0xde23d87b90c1a) (w 0x19aa005c0330015 0x6cc3248a851f32 0x3ad201cca5f00c6 0x31e201cc0390bae))) (q (q (w 0xe40d68cc91f32 0x2a147c08a1c8073 0x2a4091831280c7 0x18c7678e271d32) (w 0x48e029800b09ca 0xcdc0a6ca5f02f5 0x330464e8647073a 0x2c2728123035a)) (q (w 0x48e157801300a6 0x18c27b814d12b9 0x188c01b40638366 0x35c54e8811029b) (w 0x2c01c853d14be 0x4c0298123055e 0x161c24c80ac81af 0x4c029800b00c6)))) (q (q (q (w 0xdc40840ad855e 0x188c091853d006f 0x35c27b85d70d0e 0x4c029803900c6) (w 0x2b2031c00b055e 0x2a031c06311aa 0x19aa056c0531d9e 0x2b44ae8585029a)) (q (w 0x14f452f813d1022 0x4c029800b0072 0x2b60318123055e 0x32743118cb7006d) (w 0x18c05684f71982 0x2c01c853d0246 0x2e0298013055e 0x2c01bc5e71d69))) (q (q (w 0x3b410e858c8073 0x2c1c01580dd1912 0x15fc705810d0ac6 0x4c00580530072) (w 0xe7464581608057 0xae005802b183e 0x184407f84070989 0x11ec3dc82730962)) (q (w 0x18e000883c8073 0x14f40fb85ad0071 0x341d187d8815b 0x230c22f8bf881af) (w 0xc946eb851081bb 0xf9c06e88bb0c5a 0x38f43bb87192012 0x1c240758a750e86))))) (q (q (q (q (w 0x184420a860d08da 0x37623d87b904e6 0x1c416b82d904f5 0x3b6139846d0d52) (w 0x3b2033cc8900cd 0x3740758611082a 0x16d41c2880d04e6 0xc7406b821b0422)) (q (w 0x11b423d87090f72 0x19c40885e70a7a 0x4c029800b0056 0x236425e40dd855e) (w 0x2d4406e40ed9202 0x10d2091c01300a6 0x142c0e68149000a 0xdfc4dc825f1a8e))) (q (q (w 0x35b47bf84530976 0x48c2d380ed1346 0xabc06e857f00ce 0xac009800b00a6) (w 0x255c06f882680cf 0x21ac43b886500c6 0x2f8400580ad10e2 0x7dc1088039214e)) (q (w 0xac29e85b501ae 0xe6033839d0662 0x1b641398af710c9 0x11ec3d587b90c22) (w 0x23cc20390091c7a 0x16ec5ab8cc311aa 0x14f400982af0072 0x3202015c0670056)))) (q (q (q (w 0x14c033802b0afe 0x864435402b8026 0x44c1368e288073 0x18e23d87b904ca) (w 0x181a033c68f1175 0x18e005801300c6 0xfbc06c833915d1 0x7f407f83850306)) (q (w 0x133420889e71472 0x21ac43b88690332 0x57c132818507a6 0xb6407c82ec815b) (w 0x1ee4075815305ae 0x11b423d87090d52 0x2b406bc27304ca 0x153c2cb900b00c6))) (q (q (w 0xbaa031c00b0026 0x13340fc824905ae 0x254c28887610192 0xf9c40080670d1e) (w 0x165c804803904e6 0x38f43bb846d0016 0x6dc2bd403980c6 0x1cb437487950f86)) (q (w 0xe1c2e4848713be 0x2bdc287818715c6 0x2240fe824d099a 0x21ac43b886910ca) (w 0xe413280d710e2 0x11b43bb87ab0dee 0x153c2cb80631c7a 0x2c02986550026)))))) (q (q (q (q (q (w 0x2c41040398056 0x20542668b8c80c7 0xac00980631026 0x2d42031c0530072) (w 0x180404689c101aa 0x2262bf8bc5013a 0x223413687b908f5 0x224583880d0a42)) (q (w 0xe403188d504ca 0x14c00982af0056 0x2674805402b8016 0xcc015801300a6) (w 0x2c54a85328057 0x14c009857f1b36 0x2032005c02b2016 0x4c2a7859701ae))) (q (q (w 0xb84406400b8016 0x14c2a38b41028a 0x4c0058809055e 0x6ba015c8090002) (w 0x19c3478893099a 0x5140c988112012 0x4c02985471682 0xe6015800b055e)) (q (w 0x92416b86a1043d 0x13c3b08323048a 0x1c643bb83e700ce 0x64c40890091c7a) (w 0x2c5a0802b0072 0xae157801300a6 0x30bc1ce8a9703c5 0x38c0a2803983da)))) (q (q (q (w 0x2d04015805504c6 0xabc00980530a8e 0x400c19b402b8016 0xda031c007118a) (w 0xa2c21981b1066a 0x323403185cf165e 0x18e2a38b41028a 0x19e1d4813102c1)) (q (w 0x16143f381ad006d 0x19c56d839d066e 0xde2a38b4104c6 0xa2c19a81b116dd) (w 0x151c2e78b2f0866 0x14003827680cf 0xc72033c54700ce 0x23540318067006e))) (q (q (w 0x4c0298b410056 0x1f2015c00b055e 0xac2f98edd186e 0x4c029800b0a8e) (w 0x4e31088a68017 0x1ff2015c00b1031 0x211c3ab818d1b5e 0x24c413a8c94806f)) (q (w 0x19dc015405393c6 0x25ec491402b84e6 0xae015880c80c7 0x16ec49d8b130ecd) (w 0x19e77f86a50e42 0x2ef4203833b0275 0x321c1338269193e 0x1aa43d88265048a))))) (q (q (q (q (w 0x19c41f408988da 0x2062056c8431092 0x6f415e40c99f92 0x101c80a8a7481ab) (w 0x39c06a40d789a2 0x203412680c881ab 0x3092064c81b0016 0x7e0468601003e)) (q (w 0x9c4158815d13d9 0x1bdc3b086771b02 0x1fca06ec2d708da 0x664503817f04ba) (w 0x1c4435886d1fa6 0x1a9a06fc00b04ca 0x39c34d89e3048a 0x249415e82970172))) (q (q (w 0x40340df846b0ae6 0xb6c435886d2126 0x11b43848e3d0f8e 0x7c148885481c7) (w 0x23540c28a590486 0x37c07182db04ca 0x9f416d847b0f1a 0x206446a82650192)) (q (w 0x21fa073c00b194e 0x9940c282910112 0x226a075c2db14b2 0x61407584890522) (w 0x38c073881904ca 0x11ec3ad878d01be 0x9f406485e914ea 0x329c40c826511aa)))) (q (q (q (w 0x4ea06fc2db0016 0x327c5de840706da 0x38f43e38489201a 0x1b440cd40e385b6) (w 0x99c13480e30356 0x19dc12582450492 0xb6c40c826514b2 0x153c2f4814101c7)) (q (w 0x2bc1218a5881cf 0x23604683eb1a4e 0x26a40448a8718bd 0x90c07f81091f2e) (w 0x17a452c8fa501c6 0x153c16d881904ca 0x39c04e808d027e 0xb6c06f880d00e2))) (q (q (w 0x61413e80111316 0x329c0648a750eb6 0xa8a038c81f0016 0x226653818505b6) (w 0x1c640f80c900e2 0x29ac1a184fd17c5 0x2654128829d053e 0x276616857c811b)) (q (w 0x2be0fd8245120d 0xa8206fc3911629 0x232071c09f021e 0x2c15785490056) (w 0xb5406f408d80e2 0x15fc454854d15ca 0x32400582af011a 0x153445440df80e2))))))) (q (q (q (q (q (q (w 0x324038800b055e 0x112c6b68b9a81cf 0x99c0da84d106ee 0xb544d28b3b1df6) (w 0x38c408857f15ca 0x3ae057843e81c7 0x31ea073c0e70119 0xca076c3311ada)) (q (w 0x18ec4d280ed14be 0x37c046857f01ce 0x3482038c0c900e2 0xfb41f583391952) (w 0x29dc7bc82b8811b 0x22247df807f02ba 0x31c408808d1e02 0x1c240158549055e))) (q (q (w 0x6fc064847b0f1a 0x22d47ee8249015e 0x1ac23686f7101a 0x1c482e88ad0de6) (w 0x1e846c440df8016 0x3c047d7878302ba 0x21400f88111112 0x22646a18839033a)) (q (w 0x90c125880501be 0x3f740df80af0de6 0x17a445a905d115a 0x1e6c23687090dee) (w 0x2034005807118ce 0x45a042c0c90152 0x13c7df825301a2 0x229444086a1037e)))) (q (q (q (w 0x11b43848777113a 0x9241228a750eb6 0x1c6419182d70ec2 0x34433d404f9c7a) (w 0x37430e887d0c46 0x19dc13382b30d42 0xd7c4088f35009e 0x1ddc2a482af018e)) (q (w 0x329c0648a750eb6 0x92412287d10056 0x21419182d70ec2 0x2c0388e3d0e32) (w 0xf4146404f901a 0xac46c089ed0d72 0x20647d2867704e2 0xb543b0846d0dee))) (q (q (w 0x38f438c832305ae 0x22741188890815f 0x21402780ae818f 0x57c406800b194e) (w 0x6843f5404f8152 0xbbc7f54085963e 0x3e9406e819f04aa 0xc8c70280851032)) (q (w 0x2034054804f194e 0x1aa471e87d10e32 0x1c453a876908da 0x6fc147404f8016) (w 0x1ac2042c265030a 0x5e401e82bd02ba 0x3e9418f82711b02 0x144470681bf0de6))))) (q (q (q (q (w 0x2474471809b1f92 0x80423686a90e12 0xe0c44a811a807b 0x150c0cb801f023e) (w 0x1b6c35c889b0ff6 0x92c1388d81010a 0x38347d28243063e 0xf40af8fc90a22)) (q (w 0x32440c880d0402 0x2c23686a90056 0x7e02788d5030a 0xabc0088eed054d) (w 0x3dc400f804f0192 0x7c02781850386 0xae14c8fc88023 0x3f2483e831f0109))) (q (q (w 0x2c7c40688191f4a 0xb04008800b1ee2 0x460278185003e 0x12ca00fc35f1e69) (w 0x362c5de874d06da 0x1d6c2538a59048a 0x18bc318900d14ea 0x38f43e382db0cc2)) (q (w 0xdc47488a58807b 0x18c401e8869136a 0x219c80685af0cc2 0x17a4157887710d6) (w 0x38f43e380110a9e 0x99446a80710192 0x119201ec2db194e 0x13e2a1811f01aa)))) (q (q (q (w 0x9247d286a10f12 0x54c7e48e0d048a 0x153c16d803d0402 0x11b435487090022) (w 0x329c005881904ca 0x3e9436d804e807b 0x360418f82450492 0x27f47e48e0d0232)) (q (w 0x153c40c803d10ea 0x11b435487090022 0xf665382650016 0x22ca027c0c90112) (w 0xf402788750056 0x3240058ca7030a 0x4401280c88057 0xce019803d8056))) (q (q (w 0xf40c28b890a71 0x1c4005802b0066 0xfaa005c0c90022 0x15fc5608d211a8e) (w 0xae005880a8023 0x10ac4c781f51a75 0xf653e88128067 0x5d46448945066d)) (q (w 0x1c621388e6809f 0x216015831b04f9 0x336a044c31b0055 0xe644ad409b8b4e) (w 0x2f14805406180c2 0x2a6042900b0736 0x2be6c98e451209 0x24143842f09a1)))))) (q (q (q (q (q (w 0x13a064c023001a 0x3462a58083190a 0x204457a838503f9 0x3ef4857800901a2) (w 0x2b7c80384810fe6 0x8c435886910ee 0x2a40418b230056 0x22068c0850a96)) (q (w 0x42bc68f8811009e 0x2684402806b001e 0x1f7463390071b5a 0x8c1e990591132) (w 0x20c59185970056 0x3e042854b0152 0x152c59183c901a1 0xe143498816809f))) (q (q (w 0x131c6b88c8919b6 0x2a407484811326 0x17c36b4083810a 0x206410080831366) (w 0x13c633879b0f6e 0x177450e405f901a 0x32fc5f8851f0366 0x20343b581371f9a)) (q (w 0x2a4074805f1ac2 0x13c0428a751302 0x131c6b8851e8107 0x2a407484811326) (w 0x14047d240d1810a 0x2034027808301a2 0x27c457a405f80be 0x17fc01985890b76)))) (q (q (q (w 0x36412180ff0c02 0x1ac1ee899f02d6 0x21ac7e9800919ca 0xac011886f10da) (w 0x11b4006805f0152 0x29d44c08c670f36 0x13c042847b0f1a 0x31406782d28067)) (q (w 0x20c40e88155024e 0x1ff401382d51f9a 0x2480387610646 0x2a40158023116a) (w 0x21471e8719001a 0x314c2dd810a804f 0x3ddc00a8f308107 0x362c2f58d811f4a))) (q (q (w 0x2405a8c8f0ec2 0x8c01980270402 0x17c02780850056 0x18ac3e64015801a) (w 0x10143a587290876 0x2b7c266836f1f86 0x21dc4349007198a 0xf4c437886b1fa6)) (q (w 0x31c45a40278f36 0x804041849e8067 0x17a463380270066 0x17c02780150152) (w 0x2b646594015810a 0x2c245ce402787a6 0x15fc65080270a9a 0x94042404f813e))))) (q (q (q (q (w 0x32ca00ac0a9002a 0x21405483d30452 0x11d43148b9a80bf 0x17c2a48b9713ea) (w 0x8c07480c91ac2 0x17e05480850056 0x21466e83a30d69 0x21e2041c0a90056)) (q (w 0x1fcc4d886b31686 0xac4c990070902 0x387205ac0850152 0x4547e386b3045a) (w 0x2d2062c7bb1912 0x21ac43b8869099a 0x2a4114808300be 0x2c08e40b5802a))) (q (q (w 0x2a4062802a818f 0x31c05a40c5810a 0x5405482290106 0x15240c5801e8107) (w 0x107c1628478803f 0x18f4110866f11d6 0x6cc5a185e10296 0x2b7c2c587f30902)) (q (w 0x31a401185cd200e 0x17c00f886910ee 0x21ac042802b0152 0x28a05ac083002a) (w 0x2c23680330402 0x5402f8083003e 0x2d4042802b0152 0x7e12788ec802b)))) (q (q (q (w 0x21405480250029 0x9669083ea802b 0x3ef200ac0151011 0xf4c41588b10d6e) (w 0x20e053825e8067 0x34842a6906f07d6 0x26745508ac1009e 0xce58f80330afe)) (q (w 0x2be4051c4c716e1 0x2d671e87190932 0x2b6452f80a30a65 0x38f44bf8719016a) (w 0x2a400a800f18ce 0x1d82007c80d010a 0x2a4437886d0182 0x30444840a3801e))) (q (q (w 0xcc24f86e50ec2 0x21401580a9002a 0x14e2007c0a3001e 0x153483783eb0106) (w 0x2b040278d21156e 0x3c2bf899d1542 0x2a400a80850056 0xd9412d8704801f)) (q (w 0x6cc2ea8e1d0bfe 0x297c0628d5b1362 0x21401580230452 0x127405540338152) (w 0x178483d86830fca 0x1fcc0d98d031686 0x1734803858b0b12 0x21a4015882118d2)))))))) (q (q (q (q (q (w 0x54042803304c2 0x13e054800f00be 0x1b943b0832b1121 0x984027800b08da) (w 0x54042805f0066 0x30a005c00f0152 0x71c6a4809312ea 0x14e405387b305ca)) (q (w 0x297c1e383eb0366 0x2d4456082e31ada 0x27c4ce801900fa 0x8c007800b0afe) (w 0x2a400a80850056 0xe6c5e2800b9012 0x2e04480850016 0x3e2c78fcb1565))) (q (q (w 0x200ac0811181 0x36bc75f40018016 0x29d44c080150ec2 0x9f4005880d101e) (w 0x2f12000c8090002 0x40c281c31ee2 0x1e9a000c08904fa 0xba4000400b85ba)) (q (w 0x14ac4f7881c802b 0x1f1c42e88b3116a 0xa0400040199c7a 0xae18380008047) (w 0x2019c3050001 0x190c000404f841e 0x20e09a800080bf 0x2042c1330001)))) (q (q (q (w 0xc0c000408985f6 0x28e18680008127 0x9e2053c015040d 0xc5c00040a9802a) (w 0x2d618c80008157 0x2060c2fd0001 0xbd400040c38602 0x31e17b8000818b)) (q (w 0x2064c2890001 0x30e400040cf8616 0x3564e4800081a3 0x206ecca50001) (w 0x4b400040df94da 0x3b657e800081cf 0x207ccb210001 0x253400041099432))) (q (q (w 0x43e09480008217 0x2089ce490001 0x306400041158416 0x46660d8000822f) (w 0x208dcbaf0001 0x5410641038206 0x66518000823b 0x72a091c01503a9)) (q (w 0x395c3084015802a 0x2e606d80b90176 0x2ee04484b91649 0x395c4318ed10c15) (w 0x4a654488aa824f 0x6ca096c6171075 0x29f444541318046 0x204453a84b50ed2))))) (q (q (w 0x6a43c881da8267 0x34341f641359e8e 0x213209bc53f004a 0x39cc191413b825a) (w 0x2ec5cb413d909a 0x3bc477d40bb932a 0x12da09fc84902a2 0x934657823d120e)) (q (w 0x50403688828283 0x51425289631016 0x58c069406d8a96 0x3bcc4e688451aca) (w 0x934657823d120e 0x202c13284a512c6 0x48c0b540d3827e 0x14187ba))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139104597278901),(5,4575337525763365085233),(6,14698537099),(7,5132066197616545818278406691127410),(8,623997044324487282063578677415),(9,8855491124144945102947),(10,130870426294833414276374550),(12,623996742056138889707431813226),(13,995415378846400626),(14,1058472920454586482),(15,9187564045425673101426),(16,13892771975),(17,12148170866),(18,9298244509318241706126),(19,9335174030111171854543),(20,14161666199),(21,16980091061),(23,626472622171607642006760382578),(25,12685058205),(26,3221479453),(27,9187532514725823594529),(28,41376988307058975225972327074143584370),(29,247724370401951767),(30,12766128746953534160922),(31,76473745627646373356224626),(35,76473708761182573151199346),(37,139103052914721),(38,1058472920454709362),(39,15771984011),(40,11437499269896189689875),(41,4125806661722910745488932868929089597750968326),(42,1058472921126355058),(43,136355549462560),(44,136355548422176),(45,9150666037732418633760),(47,98415552807026),(48,1121525515335426255),(49,626472924366164547868888203418),(50,1017933926738837618),(51,76473745082646489094283296),(54,5111761502371956320388413867843626),(56,1121513417150193778),(57,139103321702433),(59,103371459598258596007370779),(62,1121528813870317682),(65,14698111115),(66,14698111123),(67,9187564032777866510481),(68,12685041819),(70,886441239347352598115571785766),(71,8117553767071521751154),(72,1843415),(73,103366039781530),(74,123705595404377),(75,117659959279767),(77,71637525817834145519943887),(78,36271907132028932963270696),(79,1121528813870309583),(80,139104396075057),(81,16980091037),(82,131957099675680),(83,1342130966025822218),(84,1378131176279400466),(85,183),(86,5132066196407250982686719008309278),(87,76473745551076383328977010),(90,159),(92,916146359717950851494646571027),(93,9335174021863760420978),(96,1466539),(97,1400987),(98,1548467),(99,1548459),(100,12013690994),(101,226507515944992),(103,16980091053),(104,129207382007947),(105,3456953105761737525446977154090142588979200033),(106,120410080436338),(107,76473745370877414397894678),(110,139104932823221),(111,136904365744242),(113,767599298102590438951554048031),(115,129207314825355),(116,1139547611097399503),(117,4126125196258468221875584620486876022484443191),(118,136903292002418),(119,8523382169133892862102),(120,1139547610023182369),(121,1040430481513177223),(123,517972787932028935),(124,139103388999794),(125,26599578134303431016497166),(126,5132066196407472397690141375299699),(128,5132063720829772909830683879923826),(129,1058466873409642653),(130,8892389116447519326322),(131,118211392356441),(132,16980091048),(133,10537361542),(134,623997044324491785664011559027),(135,8265132223811252477985),(137,139103993348269),(138,132506923581613),(139,124259243548786),(140,134155116634226),(141,139104597278877),(142,4206249492763375829023),(143,58830448975883),(144,1288047087694594070),(145,3911173644626694463511),(146,76473745650164368942637170),(147,7505115550092952816780514607906870),(148,9150639029324633497699),(149,4868347825001033401583770371022880),(150,6715326478095076294686),(151,15100805209),(152,98417834786930),(153,539806541374907979988367302682),(154,487304290122605574296286467690242938953738),(155,7261726632733512483762764874866791),(156,1288047087694561294),(157,9150404802556759113758),(158,11807033199947862507550),(159,6288161067935538878933655857324087),(160,86442107276090612753096718),(161,96723400707168341942788128),(162,9298240006267967594703),(163,1288108660412899354),(171,886458763679773548575596142614),(172,1042420474522404676952757035030),(173,11806997184344983076879),(178,5111783787106052186673450977951859),(180,1080977162414317583),(181,1288047087694594062),(182,1288046537603203086),(183,1558296054712582170),(184,517972787999858726),(185,1067482319538479302),(187,11437526324480443850790),(192,1121528814138720432),(199,76473708761182573487120594),(202,1540279456911376406),(209,344406966280489292627176340900462405435506),(212,23576710133417695275835402),(213,222104838832168),(220,3800263490556664102922),(221,13208413748962376736809),(225,10604478497),(226,1139539913844990066),(228,2332742040212665789989130447609878),(231,126456253825191),(235,1612345298024603689),(236,64984374927203939310100506),(243,1540278906820018198),(244,234204774889832463),(245,1540279456911474710),(249,544953149178396687),(258,1139543212648259791),(260,59485386977857125768418501220448157702),(265,123709756260385),(279,1058466322848039050),(291,1819516375354712104),(300,1657386792527863825),(306,704545),(311,37480943641132247355310118),(321,113652235457531251960594505),(322,14943222809884497272850),(333,9335174024612942643314),(338,1843286),(340,76171477306278366437564558),(341,9335174026812032729202),(349,7896026205545046663206),(355,127243907139973097386860582),(360,5050854846392788943917650935169062),(388,1080990366620327975),(392,96723400707168349325598752),(394,9150643533480057020530),(417,1139547608681250930),(431,1121520566727778418),(442,76473450479741743759220851),(445,391843406298734606),(449,58830449360938),(455,35364179619045444489150503),(456,136905372786737),(457,23878351220444054044270614),(461,136904298446881),(473,123708950970510),(481,120410617782426),(486,1504245711217672206),(487,86867257516055),(490,9335174016915689930866),(494,17594266599438),(496,2066251526631850164238),(497,16926990841650492131688462),(499,131955220398112),(506,9335169526511544508630),(512,123707272192023),(516,136343133241366),(524,8671010155020405497970),(532,120410953375858),(534,118211661160562),(546,118211392684167),(563,563016481593032760),(564,30790016974870),(566,432),(569,16644489248),(570,1035947225468428422),(573,420),(585,8560298156584596086871),(594,424),(602,17594266632214),(616,1139547609016713330),(651,43432857034778),(653,4243233078744013463607),(654,4340945741489597362302450498011150),(662,517972787932479526),(675,129208120270962),(677,15436898419),(678,15705333875),(699,75264524642109967430238414),(712,626472924366146531821647741042),(713,1117025214578606280),(718,3948067150369521065998),(753,9335174029561348718773),(758,4612167953621134778447),(759,68727597850716),(778,134705409581170),(779,66524144861216),(780,124808731189362),(782,134155586650226),(788,1053963823470993606),(794,8671010164368804855922),(797,139104933027954),(805,2885943311),(806,136351656050720),(808,1135041810433212531),(834,9335110968719057592490),(839,925728),(846,222652312666118),(847,224851335921670),(849,3449143),(851,3221569574),(854,9335110967620418527346),(859,1139547611097399374),(861,56628540211214),(863,9150593988386933588118),(864,463918595677175822),(866,3383583),(878,1139543212647940268),(881,3186987),(886,7969961829223347151006),(889,56628540162062),(891,3547439),(892,3186995),(896,3383607),(900,3547447),(901,8633787858466026315806),(906,458784),(913,3547457),(923,614088083253648096734506909810),(929,3514703),(938,19109802627395240610011181250073182240),(940,3449175),(941,3514711),(944,393248),(946,9298276030116244635762),(948,3514715),(951,10551929453568162258970),(957,542278793642921171429886263318),(958,9335174030110165229682),(959,1396172513092231190),(966,3449191),(967,3481959),(973,3416427),(982,9298240006267967348906),(988,3449203),(990,311),(992,1761376),(1008,1288072926284996630),(1023,8634085119684489592865),(1108,1121528813870399670),(1115,124259109585010),(1123,1121520566459342962),(1124,9150621011627119288416),(1128,9335174030110500823154),(1129,3449209),(1130,1761313),(1134,3383599),(1142,9187564045425673175154),(1144,157232243326993),(1153,3547423),(1154,1139547609688113266),(1155,1360143716006101034),(1158,175929444204576),(1161,13892698183),(1170,1396182408629731366),(1177,139104396075240),(1183,1823996883291488266),(1199,1139531116141191322),(1200,9335174018015335997554),(1201,3481903),(1203,1035927979517337616),(1205,1441288232414609440),(1209,1292581477405999126),(1212,28110587807869520008265734),(1216,3514655),(1219,1139547609419415666),(1221,139104395567159),(1226,1139547610090455154),(1227,1966129),(1231,29058531360),(1247,3481969),(1250,17044175241230),(1255,1035951071812124711),(1264,1918659564040838266886),(1265,3947837442596651810822),(1268,1058470171944542378),(1269,9298275992726473170974),(1271,1117021357562339383),(1276,16643465271),(1283,1612345298024710199),(1284,129207784136843),(1286,96723216208173269390852128),(1288,1139543212648317098),(1293,3481963),(1303,16175136817),(1309,1058466323049865370),(1310,16107307057),(1327,136904298930380),(1328,1504245711217672223),(1333,139102986346675),(1337,9335151511563212128460),(1338,428),(1341,7969961798984629567622),(1342,12765664862997775466522),(1347,9335038901779036323954),(1349,15435489319),(1353,1139539913039519898),(1360,9187564045425673248975),(1364,71032952232058840738758770),(1373,123709823836364),(1374,13356005721448725102666),(1381,57493472040896943377563325027922133018),(1382,127007485706326),(1386,1139539913509298381),(1390,136905372410025),(1392,1139534962686836850),(1394,1139547610493157490),(1396,47834259308566),(1397,113812741644303),(1418,3758489632),(1422,1058472370632253645),(1428,8892393606853006991505),(1433,62565896143685233074757654),(1440,9335174026812368273522),(1441,132503232192657),(1442,409868250168680467),(1450,1139528917520367730),(1452,43432857034774),(1459,26297235985448724523532298),(1461,8043748803866770071667),(1473,8892393559566422835232),(1475,9150287688078612226075),(1483,1139547610090717298),(1484,8892127875780610080924),(1488,63779392602162),(1506,15033679905),(1507,8154442783509445722226),(1510,76473745650166570851860680),(1518,1139543212648267957),(1519,118211594018951),(1521,76473745564587181741637746),(1531,1139547605325471858),(1533,1008927827130237128),(1534,9335174016363585175666),(1542,1139547609419292786),(1551,1085496717980950733),(1560,121510397894811),(1563,1058472920589369458),(1566,127008761258150),(1572,986406525491798130),(1576,1139540460714762354),(1577,517973337956999210),(1578,121510599188622),(1580,1139544861915750605),(1587,416),(1597,1139544862318362829),(1601,12618090908207934595091),(1602,1085496717980852429),(1604,136903762043084),(1619,16643448864),(1621,108208048433055081739894822),(1623,166033839439910),(1635,123159866687693),(1637,139104395952301),(1646,1058466323519627468),(1656,13651153627726985224245),(1658,995413179554685074),(1662,129207784562827),(1668,1053965468711075873),(1669,13892698187),(1679,129206509478030),(1682,129206509478086),(1685,139104396075040),(1687,1139543212648243404),(1688,131951998935070),(1717,9298167939323516395550),(1726,175929981050912),(1728,26038665265),(1729,1824007878944710662),(1733,27112407089),(1745,129207784546474),(1751,136904298438801),(1754,118211392708743),(1767,1040455772025569414),(1770,1139543211977072800),(1775,76473561110659443088392348),(1779,164380478373928),(1784,127008023109774),(1786,128107534688406),(1787,175937967030304),(1789,67706339863987692309151880),(1802,1040450824827379878),(1807,113260302041103),(1808,9335174030109829619916),(1816,216190376380383246),(1821,202317723697256),(1822,413),(1834,1139547610761625714),(1835,8634112154473641828406),(1839,7969961829223346978962),(1849,819742001720664094),(1851,9187460452737296728210),(1856,9663946783),(1860,129207314800782),(1863,136354475982937),(1867,175938504933489),(1872,927841589400092687),(1884,1040455773166624950),(1885,9298240006267967209642),(1896,9150404784419448447030),(1897,13872496542763753201720),(1901,8486430102296889712670),(1902,1085496717980836020),(1908,117659959279639),(1910,1116992773749678110),(1917,11437373169657520111647),(1919,21475762208),(1925,175929981067296),(1926,1121523864994152632),(1935,127007485730951),(1946,5111783787106199810167836115632335),(1947,1139539912234213546),(1948,1085496716705767594),(1949,1085496717511073962),(1955,1751930493697449994),(1965,891425031574052344718489354278),(1979,222653185146895),(1997,12322906976431257542670),(1998,7261399777570449922909246547361830),(2005,234214120738668559),(2008,9150620967646654177296),(2017,1630361895557537869),(2022,136905372278929),(2023,16644489273),(2028,9335110971468507898056),(2031,16174678121),(2035,15053083657681976754216),(2044,10604380193),(2051,262161),(2053,1966112),(2056,1117005969499996217),(2066,13208386729564038815799),(2076,76473745668175471400419512),(2083,13824679951),(2124,67706339863981644793864328),(2135,129206508986507),(2147,11544100917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536742 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4fc71e87191d2d 0x202c23d86a3027f 0x24a0a4c05704ca 0xb5c15c414b8f5a) (w 0x2d140f4414d84d6 0x3c45e24151870a 0x52e0fb814a81e3 0x259c4e78daf105d)) (q (w 0x99c0a54153837e 0x6340a982bf195e 0x152c07281910312 0x12944b1880b04ca) (w 0x206c404847b0d46 0x278c01b8d088297 0x8fc16c827500f6 0x3bec0a68caf057e))) (q (q (w 0x6440c4818d02a6 0x202c13280e5049a 0x11ec35184a512c6 0xce45758eda806f) (w 0x14b41268abd047e 0x211c427870b037e 0x3c40a58037108a 0x319c252879b12c6)) (q (w 0x402c40d880b04ca 0x54e69581498292 0x362c49282751eed 0x9bc29641559166) (w 0x1bcc483815502bb 0x1a8c0a684a512c6 0x9244f1415588f6 0x1aec0a080b901c2)))) (q (q (q (w 0x1ee453a898107ba 0x57e23d86a3029a 0xa120aac1550c96 0x9d46c580e113c6) (w 0x249430b81d3057a 0x22ac45281b305b6 0x262c545814d02aa 0x1a8c25289630cea)) (q (w 0x2c191416188f6 0x314c1c183b90ec2 0x2e71e87190cea 0x28ba0bac233133d) (w 0x11b40ba85590ad6 0x216c252878f1cae 0x218442e800b133e 0x11b40b0885b1cae))) (q (q (w 0x2e0a481531012 0x54e3fe8fcd0365 0x6fc379806f02ba 0x2c5429f80ea82c3) (w 0x57c037823502a6 0x19542f481bf02c2 0x1ee4252878f12c6 0x19d44c5881708f6)) (q (w 0x34ac40480eb9016 0x502005c1490016 0x7ca0a0ca751302 0x5047e782bd01b6) (w 0x11ec35181bf0b2e 0x36047a382bc82a7 0x1a8c808814d0c2e 0x57e03a808108f6))))) (q (q (q (q (w 0x3a2444b815107d5 0x2040a98887029a 0x165c0df814100d6 0x22aa0a8c47b0d46) (w 0x38f438c81511e16 0x1f1c7ef865e82a3 0x39cc0968e3d0486 0x2c0a889eb109a)) (q (w 0x28ec808412d8292 0x11432f885714c2 0x6e42a885551b06 0x29a0a8c8610382) (w 0x101c0a882410086 0x1be40548ba10c1a 0x9146c58d810dc6 0xf740b5899f016e))) (q (q (w 0x1d0c4c0846d0b2e 0x258c71e87c714ea 0x2a623d87b9094a 0x215c1f583851689) (w 0x1ac75081f31d12 0x38f438c8d7d0152 0x20ec43188611da2 0x2a6005812d10b6)) (q (w 0x14fc34e81bb0355 0x2e4070820303f6 0x1e3c1ee86f30282 0x6fc0bb87b9094a) (w 0x82205bc47b0d46 0x2e407081df0406 0x1ee41ee86bb0de6 0x1e3c0df855908f6)))) (q (q (q (w 0x2e40f9412d894a 0xaf405b847b0f72 0x6fc23d86a305b6 0x2041f68886816f) (w 0x281c096833900d6 0x17a405b81291166 0x22aa05bc4a50f1e 0x2de71e80b70196)) (q (w 0x3dc2e2804113c1 0x1063798c530706 0x25e205bc0b71011 0x4a62f786790782) (w 0x4a40e080170a59 0x26041ee816b023e 0x1e3c14187d114ea 0x4a671e87c7094a))) (q (q (w 0x4a403582a91d41 0x395c4308ed110ba 0x216c41d812710c6 0x2a423d87b9016e) (w 0xb42054c00b0292 0xb5407288111912 0x1a8c0df82b9057e 0x78477d415188f6)) (q (w 0x15647ad836d0692 0x32aa0a9c1bf140e 0x11e423e86510672 0x36407288111912) (w 0x3c344084161837e 0x1e3c2ad8ae90ad6 0x7a40a04177894a 0x54413582750b2e)))))) (q (q (q (q (q (w 0x1bc7e687fa82a3 0x3b740a8881682f3 0x20242a581490152 0x50429f812c82a3) (w 0x12943c7808c825b 0x1ac0bec1bf02f7 0x75c4f1804082ff 0xaf415f80bd052a)) (q (w 0x14b41b68135096a 0x2204444853f204a 0x1ec040807502fe 0x19542f481bf025a) (w 0x11ec35184a50f1e 0x7ec04e4041902e 0x27635d86f303be 0x4d6035817b1089))) (q (q (w 0xf6c2cf85bb0c05 0x4d470f883f1686 0x15ac1b68cf1013a 0x1c2c0df9025140e) (w 0x1044228847109e 0x11ec3c78a1b0f72 0x2c2f48151094a 0x2e0a480a90caa)) (q (w 0xdb40ef869f1fcd 0x14b40b8823f002e 0x2e005880a8083 0xaf2054c31f0d75) (w 0x39423d86a31f9e 0x4d640581bf04ca 0x85c0218de7014d 0x1aec379816d03ba)))) (q (q (q (w 0x10e2cb826501ca 0x5dc19c83ed101d 0x1e5439a81530c12 0x20403a8f770d3e) (w 0x3b74021806b00f6 0x9d413581350caa 0x1a8c15e82bf05aa 0x129423d89810f1e)) (q (w 0x3942f481bf14ea 0x152c00582651016 0x3d6a021c8170292 0x27bc29f82db03ae) (w 0x262c0d940a78bd2 0x203c053817f1f9a 0x2047bb87951d02 0xaf415f82750152))) (q (q (w 0x99440580e5037e 0x11ec35184a50f1e 0x2c0a48043102e 0x6c475d400b9012) (w 0x6dc12486a68087 0x2a61b681a8814f 0x8f209ac1bf0d4d 0x1420a4c4a512c6)) (q (w 0x9144f0805181b6 0x1ec03a87610492 0x165c00582930282 0x205c23d86a3037e) (w 0x17fc2d583ea82a3 0x202c0a8880882a7 0x37462a86b682a3 0x1447d5812c81bb))))) (q (q (q (q (w 0x11ec35185e90526 0x9147ce412d837e 0x1d84096870b0492 0x2c14980b70caa) (w 0x12943c7900b0bd2 0x2de40b81bf02a2 0x80c0fd80b90371 0x258c0a4823f07ba)) (q (w 0x4b623d87b9094a 0x1e3c03581371d41 0x6e20a4c85d094a 0xa4c32a8041048a) (w 0x3b4409440418bd2 0x47c0208861024e 0xf740b5812d0172 0x260414988630292))) (q (q (w 0x1ee4252896314ea 0x395c41d885b08f6 0x5d4296404190ba 0xfb41c283390b4a) (w 0x4b40358ea107d6 0x129450d846d0526 0x217472b883b10b6 0x6e400b855c824f)) (q (w 0x5ac05c811f0d3a 0x1e3c53a898107ba 0x5e23d87b9094a 0x8dc11a826f0ab9) (w 0x49c1228d8b002e 0x395c42e80410cea 0x1e3c05b885b1076 0xa4c8058151094a)))) (q (q (q (w 0x3a2401e40178016 0x1da42dc880f070a 0x7dc03581630102 0x205c09a86bb14ea) (w 0x202c40482650a96 0x4dc3ff403d802e 0x203c04983b30066 0x7dc035808104ce)) (q (w 0x6fc09a86bb057e 0x9940c280e5102e 0x11ec35184a50f1e 0x5c405803d1012) (w 0xc7c77d40338016 0x6fc23d86a3007b 0x5c4058265102e 0x6fc18f82ba8083))) (q (q (w 0x202c46a8041108a 0x852019c033002e 0x24c1568539021e 0x12c5ee8a6b0002) (w 0x2c0d880330056 0x34a000c017030a 0x11ec0a586a300da 0x2c2a5804303ee)) (q (w 0x400b880b04ca 0x202c09f82648067 0x423d86a3002e 0xce00b803301e2) (w 0xdc16c89e30031 0xa4c77d805100f6 0x2c132847b0d46 0x205c35d8135037e))))))) (q (q (q (q (q (q (w 0x401980171016 0x2af4685883e8033 0x211c385884f0a36 0x129450d881b0032) (w 0x1aec03582650002 0x5c4058033102e 0x202c01e82648033 0x64698847b0d46)) (q (w 0x5c4058817037e 0x178c09f40198002 0x11ec35180190056 0x99440580010066) (w 0x29ea000c00b002e 0x200a005cc89088a 0x20da00bc06f03e6 0x3d1c0f98d81006a))) (q (q (w 0x2c00b8db50216 0x1d40358a09190a 0x36c06c85970282 0x203c14980ff096a) (w 0x207a005c0ff0a2e 0x504642816103e6 0x36c252878f0b2e 0x2044005880f096a)) (q (w 0x145c40b84b501ca 0x2e2a5800101fe 0x20442638abb1ad5 0xe144208a7d02de) (w 0x407f85b913d2 0x54a00bc54b190a 0x4d4379824300d6 0x5e422801703ee)))) (q (q (q (w 0x1b0440881650279 0x368c2dc8385075a 0x450486f303ee 0x20fc71e87190a96) (w 0x211453a8769002e 0x55c0f340198016 0x211476d83cf0067 0x5941d64035907e)) (q (w 0x28240618da30b72 0x9d434e40378a96 0x4ec7768d8b0572 0x1fc01a8811006e) (w 0x5c41f801900f2 0x1da43c786a3029a 0x29d4252847b0eb6 0x40058845037e))) (q (q (w 0x5bc56581328017 0x3a241f58857070a 0x1da4642816b00d6 0x145c53a88531302) (w 0x152c005883b10c6 0x3222005c00101fe 0x2406684791a3e 0x15c504814516d6)) (q (w 0x5ac03584b501b2 0x29d44c0876f1022 0x152c0b5815b01fe 0x29d44c0800101fe) (w 0x5e0058e3d0e32 0x1c6400b8eff1091 0x2e405800b1c7a 0x5e2a580c31421))))) (q (q (q (q (w 0x3f404284450011 0x15c2a58a0915aa 0x1ac25a80e51022 0x5c53a898102d6) (w 0x203c00080ff0016 0x202400080ff0a2e 0x15bc0d4400b9016 0x156200bd0250a5a)) (q (w 0x1e3c0098a070152 0x2062009c1bf094a 0x5f400981bf002e 0x12d428b84a50f1e) (w 0x26040b5807500d6 0x2c40b80ff14ea 0x2a429640178002 0x5c00cc881204a))) (q (q (w 0x12943c78817037e 0x5ac03a84b50a2e 0x3fc0058a751302 0x3aa00bc8090002) (w 0x6fc33a815501ba 0x660df8018806b 0x6401a868f0025 0x5ac0358075102e)) (q (w 0x240c07f84b50a2e 0x4e23d878d08da 0x185c58a81e100a5 0x40943dc80f7046a) (w 0x5740fd847b0f1a 0x11b438481bf029a 0xaf413a893e8033 0x362c04e82db124a)))) (q (q (q (w 0x53400c823f049a 0x80c23687090dee 0x1e34812836d02ba 0x1c2c0df852d08f6) (w 0x19d40098845108e 0x202c0058001002e 0x20446f883e68003 0x240c040806b0ede)) (q (w 0x74c084400b88da 0x99c0fb81c90126 0x4e2368709057e 0x4c05382470475) (w 0xafc15e8f77052a 0x11b437b870900a2 0x9ac16b84688027 0x59c03d807513c2))) (q (q (w 0xdac1c74017836e 0x11a40f58ba10886 0x5c05e80bf1906 0x8e459985c10b7e) (w 0x3fc53a875b0026 0x37c4408881b02ce 0x294000800b00d6 0x362c11d400b82d2)) (q (w 0xaf40a682d913c6 0x4c11b87608027 0x1c2437b807b1eee 0x1022009c16708da) (w 0x22a40b38013017a 0x1dbc56640138a9a 0x4c00bc46d1206 0x8dc30b401380d6)))))) (q (q (q (q (q (w 0x66040888702be 0x27bc01ac2370579 0x5c0098167141a 0x1c2400588a90032) (w 0x471e846d0e32 0x362a005c06b0a9a 0x8fc101869d029a 0x38406d87090482)) (q (w 0x4e23686f707ba 0x1c6400982b51bed 0x4e05283dd1c7a 0x278200bc03b047d) (w 0x16ec2d18045218e 0x8cc2b285830bfe 0x914121898b036a 0x5344f140198492))) (q (q (w 0x5c12480190482 0x1e6c384854d0026 0x1bdc07080db18ce 0xf74236890302d6) (w 0x2024000800b1032 0x2841f0400b9016 0x66695800a8027 0xf7437b8997002d)) (q (w 0xee404803788da 0x6640490470032 0x402a01ec37b1021 0x40058061004e) (w 0xdd402c40418032 0x10400c80010016 0x193438480348087 0x2e1a01ac9f908da)))) (q (q (q (w 0x1c8c0a188970622 0x402c102846d096a 0x104021881101ca 0x400588090032) (w 0x1504678400b9016 0x666c187871b16 0xf7437b8391002d 0xadc308404188da)) (q (w 0x14f40fb84070482 0x1bdc60f8f3b0786 0x10e23d87b908da 0x20844fc8467103d) (w 0x36402180ef0902 0x11678588be8087 0x1140658019112d 0x5ac00b80ff0086))) (q (q (w 0x260439186f70f72 0x11b471e847b01c2 0x165c2a783dd14ea 0x2c0008041007a) (w 0x16a404940178076 0x411c00b88088033 0x411c01b403b9012 0xad44f18240806f)) (q (w 0x22a4653403d85ae 0xec00080370a9a 0x46f880379012 0x124c3aa403b80d6) (w 0x20543f584cd1f9a 0x434410881307a6 0x165c2a78aa10afe 0x204407280351022))))) (q (q (q (q (w 0x402c00b806f0076 0x2e000800b006e 0x402c454803507b9 0x153475c881101ca) (w 0x202400080370016 0x178a000c0ab1016 0x84c000400b8056 0x200bc001178a)) (q (w 0x4bc0ac4035978a 0x202c072818508f6 0x41cd801704ca 0x2d440480ab006a) (w 0x202c3bf88168003 0xce1a08032802f 0x34430c86850125 0x2402780e70752))) (q (q (w 0xdfc05840358232 0x4245fe81250942 0x18ec6ef802b019e 0x28c00c86888057) (w 0x17c04c80710056 0xd45a0803f0012 0x66000863b0556 0x7c484c80490165)) (q (w 0x31481c82e7024a 0x1c05780ed09a2 0xd45a0803f0032 0x1e000863b0556) (w 0x147442c806710bd 0x17c02e806b07c6 0x169c2d4809304ce 0x40e4344814f05aa)))) (q (q (q (w 0x18ec0d380a30236 0x2f1477482ab015a 0x1c0008b41007e 0x387c51e8e30800f) (w 0x660008bc5015a 0x243404482d52071 0x1c64057881b09a2 0x48400486c50106)) (q (w 0x18ec00380ff17ee 0x3ba45e28019015a 0x1e0008b41007e 0x16a426286190125) (w 0xae31d86890b4e 0x42403481251bf5 0xc401580cf0146 0xc0008a93150e))) (q (q (w 0x2041f1880a8007 0x18ec81c82d5101e 0x99c5e28ee9015a 0x1344062800109a2) (w 0xae0008b41007e 0x2bc00180ff0969 0x6400380050056 0x2d04155803f1dd2)) (q (w 0xe0008bc5015a 0x3b42d48c310125 0x42417386890046 0x18ec4c38c0d120a) (w 0x331c69740078556 0x2d0401f80070006 0x297a001c0010156 0x1c001801998b2)))))))) (q (q (q (q (q (q (w 0x18ec0558b41007e 0x45c07a40038002 0x15a011c547009a 0x1b72015cbc50006) (w 0xbc00d8bdd1996 0x74011401b8002 0x6e000801b003b 0x202440780810025)) (q (w 0x2f14015801b1dd2 0x712009c0031f9e 0x244009401b8002 0xe4c18483e08047) (w 0x2024407880b0102 0x93482383e08057 0xae7e7802a805f 0x314427d8b990365))) (q (q (w 0x4242ff853b0a66 0xac2e8804707ea 0x6c0118ee900e6 0x2ac00180010026) (w 0x206c774802e8007 0x9340408e308027 0x3ba4404880f1036 0x6e5e28001003a)) (q (w 0x151c00d857711d9 0x4a00dc001003a 0x160c5544013978a 0x1d9418a83330366) (w 0x3ea011c547022a 0x4c0118407208e 0x2f1400d8fcf1d1e 0x3ba440888090006)))) (q (q (q (w 0xe2001c001003a 0x402a854706be 0x20245ac805a8027 0x40c61b85348037) (w 0x1540c281c309ce 0x4c445b40238002 0x41455483370b06 0x8c00d8115183e)) (q (w 0x3ba400180550026 0xe0008547003a 0x2044058141102d 0x6e12181808027) (w 0x202440785970025 0x205a009c003178a 0x1e343ac86a30066 0x1f84364880b054a))) (q (q (w 0x4c001880f0802 0x2540ca401d9012 0xd0415e87070eb6 0x36bc7e78817037e) (w 0x202c7fc880f1dd2 0x7446a82650386 0xe05580030026 0x1c52007c63b001d)) (q (w 0x1d8437b8249007a 0x36c070881908da 0x203c405808116b2 0x20245e280138006) (w 0x2d9c2a18fc2803b 0x3e6c08883cd0f0e 0x6f42f6838b1b06 0x2f403b8efb1026))))) (q (q (q (q (w 0x1d0c3ad87090f36 0x319c2ce89c508d2 0x208440c8a7508da 0x36bc0408fcf00e6) (w 0x202c7fc880f1dd2 0x4c46a82650386 0x202400e80030002 0x297c48240038156)) (q (w 0x431d88d118f6 0x228446482c68027 0x442c89cf1136 0x18ec00c8006803b) (w 0x2d400140198002 0x11bc6928e768007 0x18d4014842d0b22 0x8e00086ad0156))) (q (q (w 0x134406283d50dd9 0x8e00080ab0046 0xae3308ed3020d 0xcdc343834f02e5) (w 0x377c0638f370a06 0x1ab440f802b0c46 0x2f1a017c00116aa 0x16b411e868d00d6)) (q (w 0x28c04981f70b52 0xc600086ad005e 0x1874311802b103d 0x51c404402b8002) (w 0xc407f810b1b6a 0x8c40d802b005e 0x1afc01080f48057 0x2ac30a86190d16)))) (q (q (q (w 0x38ea010c0010192 0x16ec6da82591f62 0x8467e85b100be 0x1b1401580c50182) (w 0x74469871911ba 0x1c7c4df86350e3a 0x934055802312d6 0x8c7e780011036)) (q (w 0x7604880030156 0xb5407d890d1091 0x1c8c1f68ae500d6 0x12843ae847506fa) (w 0x2bc22581eb000a 0x2ac7748811080e 0x3952002c4810002 0x1426880c50136))) (q (q (w 0xaac0038b1d19ba 0xc00080ab1682 0x3cc6e74005803a 0x44c7ec8351187a) (w 0x2ac2a38ae1116e 0xd7420c40078002 0x33f4089805f0366 0x42a3800701f2)) (q (w 0x2ac0028056800f 0x1c643808016800b 0x206c7e78ee9121a 0x740028019002f) (w 0x1600180070156 0x388472a80c71e71 0x37d200cc0010ba2 0x164c499818f0052)))))) (q (q (q (q (q (w 0x6600380190ba2 0x17447478b83103d 0x13ec0d2401d9f9e 0x375429985931652) (w 0x6401383f5003a 0x2ac00380050ba2 0x5423640058006 0x660628342800f)) (q (w 0x402c055809f08e5 0x11bc314401d8006 0x3a43be8b9712c2 0x2f7c02f40218002) (w 0x3421480650346 0x152408b80210202 0xc000900b003a 0x2fec5e6401d800a))) (q (q (w 0x7946068e15198e 0xc055800f05ce 0x35a010c0010016 0xa6c52f84810032) (w 0x7477488110042 0x6600280010156 0x2044405811d1011 0x2ac00e80191f9e)) (q (w 0x1dec09540198002 0x303401684810116 0x33d40e782e703e2 0xd4c53984e517c6) (w 0x2ec02f895f00c6 0x2e5c06480af001a 0x2044005863b132a 0x142a480971dd2)))) (q (q (q (w 0x400180ab0032 0x7400c8017003a 0x1ac489400b8156 0x26043ad8139032a) (w 0x202a00bc4810e0e 0x2044055801701c6 0x3a440480010006 0x2c055801d1dd2)) (q (w 0x408e40178006 0x202405580199016 0x7400b8fcf1022 0x2b7417340178156) (w 0x2ac00980df001e 0x1524005801d0002 0x2022002c005002e 0x3f3c00e88110032))) (q (q (w 0x2f12002c0ab000a 0x4e2002c00500e6 0x1204035833912e6 0x4403e80250ace) (w 0x2ac04f88110afe 0x3ba44048001003e 0xc055900b013e 0x354117400b800a)) (q (w 0x3e00680010746 0xd6c624839707d1 0x19472f805f1912 0x40558429022e) (w 0x15241af8f35001a 0xc000900b001e 0x205a007c00b000a 0x762003c001000e))))) (q (q (q (w 0x1f0441088170246 0x165c00388130023 0x5e404387fa8027 0x41ee801511e2) (w 0xf200ac46d1206 0x234035871505b2 0x36c0708011102e 0x1e3400a88131516)) (q (w 0x231c236847b0dee 0x4009854901be 0x37c46380868023 0x1c400d40138002) (w 0x42bc4cf800900be 0x36d47e680130a92 0x4423690070fe2 0x3c00280010156))) (q (q (w 0x2024001800b2016 0x3ba40038808800b 0x2c002880b0156 0x1605584730156) (w 0x400684e7011d 0x23540c28f1f0e6e 0x2f141cd8ff90386 0x600280010006)) (w 0x205c0df87bd1df5 0x3f3c40582650002 0x2ac0028bc50736 0xb51012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h30 h32 h55 h59 h61 h64 h76 h95 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536742 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3915,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u23 Z1038 23),Z2029,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u23 Z320 23),Z4109,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1268,Z2223,Z3221⟩,⟨Z619,(R u95 Z1487 95),Z2376,Z3572⟩,⟨(R u95 Z767 95),(R u98 Z1841 98),Z2679,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3939 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1100 u30 30),Z2094,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z378,Z4139,Z378,Z378⟩,(R u82 Z1323 82),(R Z2271 u76 76),Z3328⟩,⟨Z647,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2435,Z3618⟩,⟨Z812,Z1888,(R (R Z2722 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3971,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2128 34),Z2997⟩,⟨(R u1 Z426 1),(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3452⟩,⟨Z671,Z1763,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨(R u23 Z936 23),(R u34 Z1922 34),Z2757,Z3848⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4048,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1230 u87 87) u96 96),Z2174,(R (R Z3094 u59 59) u64 64)⟩,⟨Z529,(R Z1418 u12 12),Z2356,Z3500⟩,⟨Z725,(R Z1794 u97 97),Z2636,Z3733⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z2795,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3919 u12 12) u76 76),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1057,Z2065,Z2932⟩,⟨⟨Z331,Z4113,Z331,Z331⟩,Z1280,Z2229,(R (R Z3225 u125 125) u128 128)⟩,⟨Z628,Z1534,Z2380,Z3579⟩,⟨(R u32 Z780 32),Z1860,Z2690,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2102,Z2969⟩,⟨⟨Z400,Z4155,Z400,Z400⟩,(R u82 Z1331 82),Z2281,Z3339⟩,⟨Z652,(R (R u32 (R Z1632 u30 30) 32) u64 64),Z2453,Z3633⟩,⟨(R (R Z828 u76 76) u96 96),Z1898,Z2733,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3977,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 (R u23 Z1187 23) 32),(R u34 Z2137 34),Z3004⟩,⟨(R u65 Z447 65),(R u95 Z1373 95),Z2330,Z3463⟩,⟨Z701,(R Z1768 u33 33),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3690⟩,⟨Z953,(R u98 Z1938 98),Z2768,Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,(R Z2193 u59 59),Z3117⟩,⟨(R Z536 u12 12),Z1447,Z2361,Z3525⟩,⟨Z746,(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨(R u82 Z1000 82),(R (R Z2006 u104 104) u111 111),Z2859,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3929 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1070 u81 81) u87 87),Z2076,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,(R Z1286 u81 81),(R Z2247 u12 12),Z3317⟩,⟨Z633,Z1546,(R u63 Z2390 63),Z3594⟩,⟨(R u32 Z787 32),(R Z1874 u33 33),(R Z2696 u114 114),Z3793⟩⟩,⟨⟨⟨Z174,Z3956,Z174,Z174⟩,(R u82 Z1121 82),(R Z2111 u97 97),Z2978⟩,⟨⟨(R Z404 u104 104),Z4159,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1343,(R Z2299 u61 61),Z3385⟩,⟨Z659,(R u98 Z1735 98),(R Z2460 u64 64),Z3642⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1196 32),(R u98 Z2152 98),(R Z3016 u114 114)⟩,⟨Z455,(R u95 Z1384 95),Z2335,Z3473⟩,⟨Z713,Z1778,Z2598,Z3704⟩,⟨(R (R Z966 u81 81) u87 87),(R Z1955 u104 104),Z2781,Z3873⟩⟩,⟨⟨⟨Z309,Z4061,Z309,Z309⟩,Z1247,Z2200,(R Z3121 u123 123)⟩,⟨Z557,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2365,Z3539⟩,⟨(R Z750 u31 31),(R u34 Z1811 34),Z2655,Z3745⟩,⟨(R u82 Z1010 82),Z2013,(R (R Z2880 u55 55) u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3935 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R Z2088 u33 33),Z2958⟩,⟨⟨(R Z352 u87 87),Z4132,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u18 Z1302 18),Z2255,Z3323⟩,⟨Z639,(R u127 (R u95 Z1595 95) 127),(R u63 Z2398 63),Z3614⟩,⟨(R u32 Z797 32),Z1881,Z2706,Z3801⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,(R u23 Z1141 23),Z2117,(R Z2991 u50 50)⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1363 u31 31) u59 59),Z2309,Z3441⟩,⟨Z666,Z1746,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3665⟩,⟨(R u23 Z924 23),(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1202 32),(R u98 Z2161 98),Z3087⟩,⟨Z512,(R u32 Z1399 32),Z2345,Z3493⟩,⟨Z720,Z1789,(R (R Z2616 u55 55) u59 59),Z3719⟩,⟨(R u18 Z973 18),Z1965,Z2788,Z3878⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4103,(R u23 Z316 23),(R u23 Z316 23)⟩,(R Z1256 u17 17),(R (R Z2219 u111 111) u123 123),(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨(R Z561 u76 76),Z1478,Z2370,Z3553⟩,⟨Z755,(R u98 Z1828 98),(R Z2670 u50 50),Z3759⟩,⟨(R u23 Z1025 23),Z2020,Z2898,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1039 23),Z2031,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z322,Z4110,Z322,Z322⟩,Z1271,Z2224,Z3222⟩,⟨Z620,(R Z1498 u125 125),Z2377,Z3574⟩,⟨(R Z772 u111 111),(R Z1850 u104 104),Z2680,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2096,Z2965⟩,⟨⟨Z382,Z4140,Z382,Z382⟩,(R u82 Z1325 82),(R Z2273 u76 76),Z3333⟩,⟨Z648,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2446,Z3619⟩,⟨Z818,Z1892,(R (R Z2724 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3972,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R u34 Z2131 34),Z2998⟩,⟨(R u65 Z441 65),Z1369,(R (R Z2326 u111 111) u125 125),Z3456⟩,⟨Z680,Z1764,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3686⟩,⟨Z937,(R u34 Z1924 34),Z2761,Z3849⟩⟩,⟨⟨⟨Z275,Z4049,Z275,Z275⟩,(R (R Z1232 u87 87) u96 96),Z2179,(R (R Z3096 u59 59) u64 64)⟩,⟨Z530,Z1424,Z2357,Z3517⟩,⟨Z726,(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3735⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R Z2802 u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3923 u12 12) u76 76),Z88,Z88⟩,Z1058,Z2067,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R Z1282 u81 81),Z2231,(R (R Z3226 u125 125) u128 128)⟩,⟨Z630,Z1535,Z2381,Z3582⟩,⟨Z781,Z1866,Z2691,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),Z2103,Z2971⟩,⟨⟨(R Z401 u104 104),Z4156,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1332 82),Z2285,Z3341⟩,⟨Z653,(R u34 Z1719 34),(R Z2456 u64 64),Z3635⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1899 u97 97),Z2736,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3978,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2145 98),Z3010⟩,⟨(R u65 Z449 65),(R u95 Z1378 95),Z2331,Z3464⟩,⟨Z703,(R Z1769 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3691⟩,⟨Z963,(R u98 Z1948 98),(R Z2776 u50 50),Z3861⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,Z1239,(R Z2195 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨Z551,Z1464,Z2362,Z3528⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),Z2647,Z3741⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2872,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3930 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1071 u81 81) u87 87),Z2077,Z2946⟩,⟨⟨(R Z347 u87 87),Z4129,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1288,Z2250,Z3318⟩,⟨Z634,(R Z1547 u96 96),(R u63 Z2392 63),Z3595⟩,⟨(R u32 Z791 32),(R Z1875 u33 33),(R Z2697 u114 114),Z3794⟩⟩,⟨⟨⟨Z186,Z3957,Z186,Z186⟩,(R u23 Z1130 23),(R Z2112 u97 97),Z2981⟩,⟨⟨(R Z405 u104 104),Z4160,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1344,(R Z2300 u61 61),Z3397⟩,⟨Z663,(R u98 Z1736 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3644⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1905,(R Z2749 u119 119),Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1197 32),(R u98 Z2154 98),(R Z3017 u114 114)⟩,⟨Z491,(R Z1391 u123 123),Z2339,Z3488⟩,⟨Z717,Z1779,Z2604,Z3706⟩,⟨Z970,Z1958,Z2782,Z3874⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4062,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1248,Z2205,(R (R Z3122 u123 123) u128 128)⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),Z2367,Z3540⟩,⟨Z751,(R u34 Z1813 34),Z2656,Z3747⟩,⟨(R u82 Z1011 82),Z2016,(R (R Z2881 u55 55) u64 64),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3936 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1088 18),(R Z2089 u33 33),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,(R u18 Z1303 18),Z2257,Z3324⟩,⟨Z640,(R u127 (R u95 Z1598 95) 127),(R u63 Z2399 63),Z3615⟩,⟨(R Z799 u12 12),Z1882,Z2710,Z3803⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3964,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2119 34),Z2992⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),Z2320,Z3445⟩,⟨Z667,Z1751,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3668⟩,⟨Z926,(R u34 Z1916 34),Z2753,Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,Z2166,Z3091⟩,⟨Z524,(R u32 Z1401 32),Z2351,Z3495⟩,⟨Z721,Z1790,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨(R u18 Z974 18),Z1971,Z2789,Z3879⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4104,(R u23 Z317 23),(R u23 Z317 23)⟩,(R Z1259 u17 17),(R Z2220 u123 123),(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨(R Z562 u76 76),Z1479,Z2371,Z3559⟩,⟨(R u95 Z756 95),(R u98 Z1829 98),(R Z2671 u50 50),Z3760⟩,⟨(R u23 Z1027 23),Z2021,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z2034,Z2912⟩,⟨⟨Z328,Z4111,Z328,Z328⟩,Z1274,Z2226,Z3223⟩,⟨Z621,Z1532,Z2378,Z3575⟩,⟨Z777,Z1852,Z2681,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2097,Z2966⟩,⟨⟨Z384,Z4153,Z384,Z384⟩,(R u82 Z1328 82),(R Z2275 u76 76),Z3335⟩,⟨Z650,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2448,Z3620⟩,⟨(R (R Z824 u76 76) u96 96),Z1893,(R (R Z2726 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 (R u23 Z1184 23) 32),(R u34 Z2132 34),Z3001⟩,⟨(R u65 Z443 65),Z1370,(R (R Z2328 u111 111) u125 125),Z3460⟩,⟨(R Z694 u30 30),Z1765,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3688⟩,⟨(R Z941 u17 17),(R u98 Z1936 98),Z2762,Z3854⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,(R (R Z1233 u87 87) u96 96),Z2185,Z3111⟩,⟨Z531,Z1429,Z2358,Z3519⟩,⟨Z729,(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3737⟩,⟨(R u82 Z998 82),Z1997,(R Z2804 u114 114),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z3924 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1059,Z2070,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R Z1283 u81 81),Z2235,(R (R Z3227 u125 125) u128 128)⟩,⟨Z631,Z1536,(R u63 Z2385 63),Z3589⟩,⟨(R u32 Z785 32),Z1867,Z2692,Z3787⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R u82 Z1115 82),Z2106,Z2972⟩,⟨⟨(R Z402 u104 104),Z4157,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1334 82),Z2294,Z3352⟩,⟨Z654,(R u34 Z1720 34),(R Z2458 u64 64),Z3639⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2745,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3979,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2148 98),(R Z3013 u114 114)⟩,⟨(R u65 Z450 65),(R u95 Z1379 95),Z2332,Z3465⟩,⟨Z706,(R Z1770 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3692⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z1949 98),(R Z2778 u50 50),Z3866⟩⟩,⟨⟨⟨Z307,Z4059,Z307,Z307⟩,Z1242,(R Z2196 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨Z554,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2363,Z3536⟩,⟨(R Z748 u31 31),(R u34 Z1802 34),Z2652,Z3742⟩,⟨(R u82 Z1008 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2875,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3931 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1072 u81 81) u87 87),Z2080,Z2947⟩,⟨⟨(R Z350 u87 87),Z4130,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u18 Z1290 18),Z2252,Z3319⟩,⟨Z637,(R Z1548 u96 96),(R u63 Z2394 63),Z3596⟩,⟨Z792,(R Z1877 u33 33),(R Z2699 u114 114),Z3799⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3958,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u23 Z1132 23),(R Z2114 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,Z1349,(R Z2302 u61 61),Z3399⟩,⟨Z664,(R u98 Z1739 98),(R (R Z2483 u104 104) u111 111),Z3651⟩,⟨Z917,(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1199 32),(R u98 Z2157 98),Z3071⟩,⟨Z492,Z1394,Z2341,Z3489⟩,⟨Z718,Z1780,Z2610,Z3716⟩,⟨(R u18 Z971 18),Z1959,Z2783,Z3875⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4063,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1251,Z2211,Z3177⟩,⟨(R Z559 u76 76),(R u95 Z1474 95),Z2368,Z3542⟩,⟨Z752,(R u34 Z1814 34),Z2664,Z3756⟩,⟨(R u82 Z1012 82),Z2017,(R (R Z2883 u55 55) u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3937 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2091,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z363,Z4136,Z363,Z363⟩,(R u82 Z1316 82),Z2261,Z3325⟩,⟨Z645,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2401 63),Z3616⟩,⟨Z805,Z1886,Z2719,Z3806⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3965,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2122 34),Z2994⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3447⟩,⟨Z668,Z1752,Z2488,Z3670⟩,⟨(R u23 Z934 23),(R u34 Z1917 34),Z2755,Z3842⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1227,Z2170,(R (R Z3092 u59 59) u64 64)⟩,⟨Z525,(R u32 Z1407 32),Z2354,Z3496⟩,⟨Z722,Z1791,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),Z2793,Z3880⟩⟩,⟨⟨⟨Z318,Z4105,Z318,Z318⟩,(R Z1260 u17 17),(R (R Z2221 u111 111) u123 123),(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨(R Z563 u76 76),(R u95 Z1484 95),Z2374,Z3560⟩,⟨(R u95 Z758 95),(R u98 Z1839 98),(R Z2673 u50 50),Z3762⟩,⟨Z1032,Z2026,(R (R Z2907 u119 119) u128 128),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3918 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1048 u17 17),Z2064,Z2922⟩,⟨⟨Z330,Z4112,Z330,Z330⟩,Z1277,Z2228,(R (R Z3224 u125 125) u128 128)⟩,⟨Z622,Z1533,Z2379,Z3578⟩,⟨Z779,Z1854,Z2682,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2100,Z2968⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,(R u82 Z1329 82),Z2276,Z3337⟩,⟨Z651,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2450,Z3632⟩,⟨(R (R Z826 u76 76) u96 96),Z1894,Z2732,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3976,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1186 23),(R u34 Z2134 34),Z3003⟩,⟨(R u65 Z446 65),(R u95 Z1372 95),Z2329,Z3462⟩,⟨(R Z695 u30 30),Z1766,Z2525,Z3689⟩,⟨Z952,(R u98 Z1937 98),Z2767,Z3858⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,Z1235,(R Z2191 u59 59),Z3112⟩,⟨Z532,(R (R Z1441 u76 76) u96 96),Z2359,Z3524⟩,⟨Z735,Z1799,(R (R Z2645 u119 119) u123 123),Z3738⟩,⟨(R u82 Z999 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z2805 u114 114),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3928 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2074,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z341,Z4127,Z341,Z341⟩,(R Z1285 u81 81),Z2240,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z632,Z1545,(R u63 Z2388 63),Z3591⟩,⟨Z786,Z1872,Z2693,Z3789⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3955,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u82 Z1120 82),Z2109,Z2977⟩,⟨⟨(R Z403 u104 104),Z4158,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1341,(R Z2297 u61 61),Z3380⟩,⟨Z657,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2459 u64 64),Z3641⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1192 23),(R u98 Z2151 98),(R Z3015 u114 114)⟩,⟨(R u65 Z452 65),Z1381,Z2333,Z3467⟩,⟨Z712,Z1777,Z2594,Z3697⟩,⟨(R (R Z965 u81 81) u87 87),(R u98 Z1950 98),(R Z2779 u50 50),Z3868⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4060,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1245,Z2198,(R (R Z3120 u123 123) u128 128)⟩,⟨Z556,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2364,Z3538⟩,⟨(R Z749 u31 31),(R u34 Z1810 34),Z2653,Z3743⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z2878,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3934 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2083,Z2948⟩,⟨⟨(R Z351 u87 87),Z4131,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u18 Z1297 18),Z2254,Z3321⟩,⟨Z638,(R u127 (R u95 Z1592 95) 127),(R u63 Z2396 63),Z3613⟩,⟨(R u32 Z793 32),Z1880,Z2700,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3959,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u23 Z1135 23),(R Z2115 u97 97),(R Z2990 u50 50)⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,Z2307,Z3427⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2484 u111 111) u128 128),Z3661⟩,⟨(R u23 Z922 23),(R u34 Z1910 34),(R Z2751 u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1200 32),(R u98 Z2160 98),Z3085⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1395 32),Z2343,Z3491⟩,⟨Z719,Z1781,(R (R Z2615 u55 55) u59 59),Z3718⟩,⟨(R u18 Z972 18),Z1962,Z2787,Z3876⟩⟩,⟨⟨⟨Z315,Z4064,Z315,Z315⟩,Z1254,(R (R Z2217 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z560 u76 76),(R u95 Z1475 95),Z2369,Z3543⟩,⟨(R u95 Z753 95),(R u98 Z1827 98),Z2665,Z3758⟩,⟨Z1023,Z2019,(R (R Z2884 u55 55) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3938 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),Z2093,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z377,Z4137,Z377,Z377⟩,(R u82 Z1319 82),Z2266,Z3327⟩,⟨Z646,(R u32 Z1623 32),(R u63 Z2402 63),Z3617⟩,⟨Z807,Z1887,(R (R Z2721 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3969,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2125 34),Z2995⟩,⟨⟨(R u1 Z424 1),Z4167,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3451⟩,⟨Z670,Z1754,Z2499,Z3680⟩,⟨(R u23 Z935 23),(R u34 Z1918 34),Z2756,Z3847⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,(R (R Z1229 u87 87) u96 96),Z2172,(R (R Z3093 u59 59) u64 64)⟩,⟨Z528,(R u32 Z1412 32),Z2355,Z3498⟩,⟨Z724,Z1792,Z2623,Z3726⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z2794,Z3881⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4108,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3220⟩,⟨Z618,(R u95 Z1485 95),Z2375,Z3561⟩,⟨(R u95 Z762 95),(R u98 Z1840 98),Z2678,Z3763⟩,⟨(R u23 Z1037 23),Z2028,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
