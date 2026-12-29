import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2575318 : Store4 := (node (node (node (node (node (lf 548871) (lf 12953526425) (lf 12986944727638820388896) (lf 10940022812)) (node (lf 1253527) (lf 581699) (lf 134156727894226) (lf 15369453626)) (node (lf 10805813401) (lf 62128917192783) (lf 3178789) (lf 138553095848026)) (node (lf 4094042157) (lf 136903762043081) (lf 3342697) (lf 4094042157))) (node (node (lf 13355901063) (lf 103366643826842) (lf 1908965) (lf 376867)) (node (lf 1269787) (lf 1745091) (lf 9298276040563618513076) (lf 136352327729216)) (node (lf 123708011454609) (lf 133605092925651) (lf 3326259) (lf 16643981418)) (node (lf 35737416622097) (lf 1558295504352788506) (lf 3162487) (lf 35737416622097))) (node (node (lf 95117487743115) (lf 139101174472891) (lf 66528037642281) (lf 1335397)) (node (lf 14698373275) (lf 5973286983) (lf 136905641107641) (lf 1597552)) (node (lf 1482921) (lf 16443416787) (lf 3260741) (lf 1482921)) (node (lf 133603213598867) (lf 68725987057749) (lf 102264245534736) (lf 133603213598867))) (node (node (lf 936845490254913672) (lf 9298023808193998979228) (lf 138554371768524) (lf 14630469678)) (node (lf 10738679958) (lf 99739700883462732043010058) (lf 139104597278908) (lf 16912449614)) (node (lf 11879653543) (lf 1777753) (lf 3391835) (lf 11879653543)) (node (lf 12416606359) (lf 139103322218653) (lf 10200924184) (lf 12416606359)))) (node (node (node (lf 1335431) (lf 136902151184565) (lf 123709823844512) (lf 10469531676)) (node (lf 1237139) (lf 1630403) (lf 133605831098546) (lf 136351925076026)) (node (lf 10805780625) (lf 62128917192777) (lf 3326245) (lf 133055940280416)) (node (lf 15906218155) (lf 136903762026649) (lf 3506539) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 35738222026805) (lf 15638225095) (lf 12886237248)) (node (lf 10537361547) (lf 1745101) (lf 991347) (lf 14362001475)) (node (lf 417827) (lf 120410953375891) (lf 3473723) (lf 16912449648)) (node (lf 62126769446929) (lf 990912328639266970) (lf 3219847) (lf 62126769446929))) (node (node (lf 112711552966797) (lf 106115557138589) (lf 1117020815994978472) (lf 1335408)) (node (lf 103914654638235) (lf 14564270279) (lf 136905573990584) (lf 16644595832)) (node (lf 1876149) (lf 14564368533) (lf 3260743) (lf 1876149)) (node (lf 4094107701) (lf 68725718556701) (lf 9664315408) (lf 4094107701))) (node (node (lf 10134659219) (lf 1441187618913452064) (lf 1657386792527724592) (lf 868398)) (node (lf 1261718) (lf 7315628109) (lf 3195139) (lf 15369683030)) (node (lf 11879653513) (lf 66526426882073) (lf 3318163) (lf 11879653513)) (node (lf 12349489302) (lf 8265136760400524181660) (lf 13087473688) (lf 12349489302)))) (node (node (node (lf 1597579) (lf 1531963) (lf 13060808269526108487714) (lf 119857237147676)) (node (lf 14429642887) (lf 598083) (lf 112434528969722038816768052) (lf 12885540928)) (node (lf 15100813457) (lf 114912656949392) (lf 3162411) (lf 917605)) (node (lf 15906349229) (lf 136903761928345) (lf 3375473) (lf 15906349229))) (node (node (lf 10403029131) (lf 68723570860085) (lf 15637995687) (lf 639011)) (node (lf 120407060603027) (lf 1630279) (lf 2039929) (lf 15033172035)) (node (lf 1466531) (lf 8929188018558074372242) (lf 3375425) (lf 1466531)) (node (lf 97318323159184) (lf 1810525) (lf 3473789) (lf 97318323159184))) (node (node (lf 5301985291) (lf 139101174472861) (lf 1630361895557480490) (lf 16644333688)) (node (lf 121508719763613) (lf 15638143177) (lf 2072701) (lf 14630469710)) (node (lf 11342766215) (lf 5973401671) (lf 3408207) (lf 11342766215)) (node (lf 12685058227) (lf 123709890977949) (lf 15369109520) (lf 12685058227))) (node (node (lf 14161207443) (lf 106115557105825) (lf 7852679219) (lf 16912449582)) (node (lf 53328528777241) (lf 14832771277) (lf 3350935) (lf 136353804124246)) (node (lf 1400875) (lf 53332287234073) (lf 3490145) (lf 1400875)) (node (lf 35737953542169) (lf 9298167940976408625308) (lf 123155503644696) (lf 35737953542169)))) (node (node (node (lf 319495) (lf 1414163272302936090) (lf 860261) (lf 10469900316)) (node (lf 88520954929301) (lf 696393) (lf 139104664576213) (lf 15369502784)) (node (lf 106113677893777) (lf 63228026216531) (lf 3506479) (lf 16644874360)) (node (lf 1450033) (lf 1794139) (lf 3506545) (lf 1450033))) (node (node (lf 13624500363) (lf 68723839311917) (lf 1630375) (lf 14631067738)) (node (lf 12550627475) (lf 118210990497927) (lf 8121032761) (lf 1876163)) (node (lf 1384611) (lf 7852433491) (lf 3522881) (lf 1384611)) (node (lf 16308936883) (lf 53332555816989) (lf 83572547584016) (lf 16308936883))) (node (node (lf 792721505079361672) (lf 9298023808194401697964) (lf 62129722712109) (lf 548910)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 1711436585126035516) (lf 868430)) (node (lf 7046766631) (lf 118761685926086) (lf 3277139) (lf 7046766631)) (node (lf 12685058197) (lf 139103322218709) (lf 136349106503696) (lf 12685058197))) (node (node (lf 954862087250813074) (lf 106115490054304) (lf 134706483716307) (lf 12482887738)) (node (lf 35736342700049) (lf 14832738445) (lf 3383707) (lf 14630600794)) (node (lf 102815948431499) (lf 119311441764505) (lf 3309923) (lf 102815948431499)) (node (lf 11511308765289616048152) (lf 1585320401323098192) (lf 10201464856) (lf 11511308765289616048152))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711688377) (lf 123709890961569) (lf 10469359644)) (node (lf 14429659287) (lf 614467) (lf 134156727894194) (lf 12483117114)) (node (lf 10805813393) (lf 53331750412305) (lf 3195173) (lf 15369764960)) (node (lf 7315365933) (lf 119311441666201) (lf 3359083) (lf 7315365933))) (node (node (lf 13356032135) (lf 103366643761306) (lf 1941733) (lf 1335342)) (node (lf 32437539397651) (lf 1679561) (lf 9150688575524852891828) (lf 138551351017536)) (node (lf 8265006124671490523280) (lf 118211795902611) (lf 3211577) (lf 16912449642)) (node (lf 62126769446959) (lf 121510733439179) (lf 3277175) (lf 62126769446959))) (node (node (lf 112709673787531) (lf 139100906021045) (lf 13282196222757233557544) (lf 1876131)) (node (lf 120409073868947) (lf 7047094345) (lf 136904835801273) (lf 16241279043)) (node (lf 1876137) (lf 14295916693) (lf 3293509) (lf 1876137)) (node (lf 8929061900174174208146) (lf 68725987057741) (lf 105562780467216) (lf 8929061900174174208146))) (node (node (lf 3422773267) (lf 1581121) (lf 130307430383788) (lf 15033172014)) (node (lf 10738679958) (lf 120410282221707) (lf 139104060407996) (lf 119861129461846)) (node (lf 12416524455) (lf 53332287348821) (lf 3473755) (lf 12416524455)) (node (lf 12416508055) (lf 139103053717661) (lf 102264782405656) (lf 12416508055)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 123709823778976) (lf 13087506460)) (node (lf 14429642899) (lf 1663171) (lf 2007157) (lf 138550948364346)) (node (lf 12953329817) (lf 62128917192721) (lf 3162407) (lf 136354475212896)) (node (lf 12685025453) (lf 136904298930377) (lf 3539307) (lf 12685025453))) (node (node (lf 1138699) (lf 35738222026797) (lf 15638225063) (lf 1597475)) (node (lf 12550643867) (lf 1876173) (lf 991319) (lf 14362894422)) (node (lf 811043) (lf 133605092909203) (lf 3506491) (lf 136355683172466)) (node (lf 106114751766673) (lf 120960977617050) (lf 3375485) (lf 106114751766673))) (node (node (lf 918820095555379338) (lf 139101174472885) (lf 1630362445917470794) (lf 16241279011)) (node (lf 121506840682651) (lf 14564335817) (lf 1121530463204868280) (lf 16912449603)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3342663) (lf 1026919682631073954)) (node (lf 7852204085) (lf 123709890978005) (lf 117657408552976) (lf 7852204085))) (node (node (lf 10403094675) (lf 1441187618913386528) (lf 1657386792259289136) (lf 917550)) (node (lf 1318945) (lf 14027432139) (lf 3260675) (lf 14362165334)) (node (lf 15637815465) (lf 66526963769429) (lf 3375457) (lf 15637815465)) (node (lf 12349390998) (lf 9298167940976811344028) (lf 10201186328) (lf 12349390998)))) (node (node (node (lf 1335443) (lf 33539064422427) (lf 1089996469384528034) (lf 123155772080156)) (node (lf 1761431) (lf 630851) (lf 139104933028083) (lf 117660629778496)) (node (lf 15101075617) (lf 1728595) (lf 3326251) (lf 1876080)) (node (lf 15906218125) (lf 8265118743802991411352) (lf 3408241) (lf 15906218125))) (node (node (lf 11476770955) (lf 68723570860077) (lf 1859783) (lf 1335374)) (node (lf 102814874558603) (lf 47834058006599) (lf 8121131113) (lf 15033983072)) (node (lf 1859747) (lf 8929206032956583854226) (lf 3408193) (lf 1859747)) (node (lf 1466419) (lf 53332555817045) (lf 3506557) (lf 1466419))) (node (node (lf 5301985287) (lf 139100905971869) (lf 1941613) (lf 16912769148)) (node (lf 121508719730837) (lf 14564270217) (lf 1711436585663037532) (lf 15033172046)) (node (lf 1384615) (lf 5839151175) (lf 3457359) (lf 1384615)) (node (lf 16443154611) (lf 139103053766869) (lf 9664544784) (lf 16443154611))) (node (node (lf 12013756563) (lf 106115288670369) (lf 64329148555315) (lf 105565599039546)) (node (lf 35736342732817) (lf 15906513101) (lf 3482023) (lf 138552827412566)) (node (lf 58827831894059) (lf 66526963769369) (lf 3514795) (lf 58827831894059)) (node (lf 35737953443865) (lf 1843297) (lf 10201374744) (lf 35737953443865)))) (node (node (node (lf 581639) (lf 1414162721943142426) (lf 893029) (lf 133051376877596)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 139104664576181) (lf 12885770304)) (node (lf 123705863938193) (lf 63228026183699) (lf 3522863) (lf 16913309820)) (node (lf 35737416622125) (lf 1558296054712647754) (lf 3539313) (lf 35737416622125))) (node (node (lf 909820593553113227) (lf 68723839311901) (lf 127558517047462) (lf 15033172003)) (node (lf 14698111123) (lf 14430036103) (lf 8120901689) (lf 868419)) (node (lf 1417379) (lf 6241853525) (lf 3547567) (lf 1417379)) (node (lf 12550824083) (lf 68725718605909) (lf 85771570872336) (lf 12550824083))) (node (node (lf 936836693155217544) (lf 9298023808194401697948) (lf 68726792478765) (lf 1597486)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 139104664395965) (lf 917582)) (node (lf 3825606697) (lf 118761685926038) (lf 3293523) (lf 3825606697)) (node (lf 16443220149) (lf 123709890928797) (lf 138548129792016) (lf 16443220149))) (node (node (lf 954862087519248530) (lf 106115489988768) (lf 134706483716275) (lf 117660227125306)) (node (lf 53328528744465) (lf 5436465227) (lf 3293453) (lf 14630649946)) (node (lf 94569476931722) (lf 123709622509769) (lf 3342691) (lf 94569476931722)) (node (lf 12953526453) (lf 1585320401323098144) (lf 133051108442136) (lf 12953526453))))) (node (node (node (node (lf 1138823) (lf 16711622825) (lf 123709622460577) (lf 102265050841116)) (node (lf 10268893319) (lf 680003) (lf 134156727763122) (lf 12483166266)) (node (lf 12953329821) (lf 62127843434513) (lf 3260709) (lf 15033253984)) (node (lf 11879686315) (lf 136903762043033) (lf 3391851) (lf 11879686315))) (node (node (lf 891803995751907463) (lf 102816283967642) (lf 2007269) (lf 12483584058)) (node (lf 50031738724379) (lf 1745097) (lf 9298262528114529304756) (lf 639043)) (node (lf 319523) (lf 133605361361107) (lf 3359035) (lf 16241279088)) (node (lf 62125695688721) (lf 121510733439131) (lf 3342711) (lf 62125695688721))) (node (node (lf 95118293049483) (lf 103916399599773) (lf 16712016073) (lf 1335402)) (node (lf 120409073868939) (lf 7047159881) (lf 136905574121688) (lf 16241942642)) (node (lf 1482925) (lf 14832836821) (lf 3342661) (lf 1482925)) (node (lf 3825639475) (lf 53332555702301) (lf 9664225296) (lf 3825639475))) (node (node (lf 5570256915) (lf 35737953509409) (lf 1657386792527921232) (lf 827438)) (node (lf 1310874) (lf 112163810721930) (lf 1139544861982818492) (lf 123159664394326)) (node (lf 11342766217) (lf 66526963769431) (lf 3490139) (lf 11342766217)) (node (lf 12013854871) (lf 139103053652125) (lf 105563317338136) (lf 12013854871)))) (node (node (node (lf 1204363) (lf 136902151184537) (lf 123709555343520) (lf 10469621788)) (node (lf 14429642899) (lf 1728707) (lf 68727597867123) (lf 12885450816)) (node (lf 15100813465) (lf 123709085556881) (lf 3309863) (lf 138553498501216)) (node (lf 11879686285) (lf 123709622395033) (lf 3342701) (lf 11879686285))) (node (node (lf 221195) (lf 35738222026781) (lf 1908935) (lf 1335363)) (node (lf 14698127515) (lf 1876181) (lf 942167) (lf 14630469699)) (node (lf 1368227) (lf 133605361344659) (lf 3522875) (lf 138554706460786)) (node (lf 106114751733905) (lf 120960977551514) (lf 3391869) (lf 106114751733905))) (node (node (lf 918828892453707914) (lf 106115557073053) (lf 1630362445917470762) (lf 16241680498)) (node (lf 103914386186389) (lf 15638077641) (lf 136904768684216) (lf 16913031292)) (node (lf 1368103) (lf 14832803989) (lf 3162443) (lf 1368103)) (node (lf 7852236853) (lf 123709890977997) (lf 119856431841296) (lf 7852236853))) (node (node (lf 10403111059) (lf 1441187618644951072) (lf 1990771) (lf 16241279022)) (node (lf 18143888220177) (lf 14832738507) (lf 3293443) (lf 14362214486)) (node (lf 15637881001) (lf 53332287332377) (lf 3408225) (lf 15637881001)) (node (lf 11946737814) (lf 9298167940976811278492) (lf 117657945423896) (lf 11946737814)))) (node (node (node (lf 1597587) (lf 1414163272303001642) (lf 1876069) (lf 15369207836)) (node (lf 14429642887) (lf 696387) (lf 136905641320661) (lf 119859653066816)) (node (lf 88521223381137) (lf 50033618231379) (lf 3359023) (lf 16241279077)) (node (lf 8707709976289488486540) (lf 9150562459341049888920) (lf 3457393) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 68723570860061) (lf 1859751) (lf 14362001443)) (node (lf 120407060603019) (lf 12027664485213765386246) (lf 8121131065) (lf 1876035)) (node (lf 434217) (lf 1744981) (lf 3473729) (lf 434217)) (node (lf 11289920812058490978322) (lf 53332555817037) (lf 3539325) (lf 11289920812058490978322))) (node (node (lf 1216014781417340934) (lf 139100905906333) (lf 68727060930667) (lf 12482723886)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 1711436585663037500) (lf 827470)) (node (lf 1368199) (lf 119311441748119) (lf 3490127) (lf 1368199)) (node (lf 12685090997) (lf 139103053766861) (lf 9664593936) (lf 12685090997))) (node (node (lf 14161240211) (lf 869298094524989600) (lf 64329148424243) (lf 12482797626)) (node (lf 53328528777233) (lf 14027432077) (lf 3514795) (lf 123159932829786)) (node (lf 90067113590792198824411146) (lf 123709622509781) (lf 3539297) (lf 90067113590792198824411146)) (node (lf 66524816023593) (lf 53332555800657) (lf 15369175064) (lf 66524816023593)))) (node (node (node (lf 11208302727) (lf 102816351084699) (lf 958565) (lf 136349911810076)) (node (lf 7969822190145161576584) (lf 1646787) (lf 139104933028053) (lf 12885819456)) (node (lf 123708011454621) (lf 102158438002440724053245970) (lf 3162419) (lf 917610)) (node (lf 26941189333009) (lf 1558296054712647706) (lf 3277173) (lf 26941189333009))) (node (node (lf 9887797121271134789642) (lf 106115557187765) (lf 1908841) (lf 15033720928)) (node (lf 12550627467) (lf 963880284776317062) (lf 66528306077785) (lf 1597546)) (node (lf 1482915) (lf 14564368595) (lf 3178821) (lf 1482915)) (node (lf 16308986035) (lf 68725718605901) (lf 10939924496) (lf 16308986035))) (node (node (lf 936845489248239752) (lf 9298023808194401632412) (lf 110016824868412175078228012) (lf 639022)) (node (lf 8117414157133615890572) (lf 50033081278475) (lf 139104597410012) (lf 16241279054)) (node (lf 7046832169) (lf 118761685827734) (lf 3342675) (lf 7046832169)) (node (lf 16443154581) (lf 139103322218701) (lf 85772107743256) (lf 16443154581))) (node (node (lf 10268893331) (lf 106115221553312) (lf 134706483585203) (lf 119859250413626)) (node (lf 53330676293657) (lf 1504246261309063238) (lf 3293455) (lf 133055537627226)) (node (lf 1417261) (lf 136904298930391) (lf 3178857) (lf 1417261)) (node (lf 16711622837) (lf 1585320401323032608) (lf 136349643374616) (lf 16711622837))))) (node (node (node (node (lf 1204359) (lf 16711622809) (lf 123709823844560) (lf 105563585773596)) (node (lf 14429659287) (lf 811075) (lf 1099011914909499570) (lf 133053390143546)) (node (lf 15100813469) (lf 62128917192781) (lf 3309861) (lf 15033303136)) (node (lf 12684992683) (lf 136904298930389) (lf 3457387) (lf 12684992683))) (node (node (lf 40133852274697) (lf 1548349) (lf 1908963) (lf 12885426211)) (node (lf 10537361555) (lf 1876169) (lf 9298276040562678857908) (lf 1597518)) (node (lf 352291) (lf 133605361377491) (lf 3391803) (lf 16643981424)) (node (lf 62126769446953) (lf 120960977617098) (lf 3187075) (lf 62126769446953))) (node (node (lf 95118293082253) (lf 139100906021037) (lf 16712016041) (lf 917539)) (node (lf 1286173) (lf 14027399367) (lf 136905574121656) (lf 16643981379)) (node (lf 1876141) (lf 16443449557) (lf 3211591) (lf 1876141)) (node (lf 7852171315) (lf 68725987057693) (lf 13087408144) (lf 7852171315))) (node (node (lf 5570453523) (lf 1441187618913452080) (lf 1657386792527921200) (lf 1876014)) (node (lf 1310870) (lf 7315497035) (lf 3162371) (lf 14362124374)) (node (lf 12416589993) (lf 53332287348761) (lf 3539291) (lf 12416589993)) (node (lf 12349489318) (lf 9298167940976811344076) (lf 10201096216) (lf 12349489318)))) (node (node (node (lf 1335435) (lf 9150449853405299277976) (lf 1859683) (lf 117658213859356)) (node (lf 1237127) (lf 1859779) (lf 68727597867061) (lf 13087801408)) (node (lf 12953329809) (lf 123709085524113) (lf 3326247) (lf 1876074)) (node (lf 15906250925) (lf 136904298930329) (lf 3285391) (lf 15906250925))) (node (node (lf 352267) (lf 68723839311931) (lf 1908903) (lf 1597603)) (node (lf 102814874558611) (lf 1026937276964864194) (lf 205616728391766) (lf 14631329882)) (node (lf 1400995) (lf 8043744303020015894674) (lf 3350935) (lf 138555109113976)) (node (lf 105564995944616) (lf 120410617757850) (lf 3416479) (lf 105564995944616))) (node (node (lf 5301985297) (lf 139101174472877) (lf 1630362445917274154) (lf 16643981347)) (node (lf 121508719730843) (lf 14027399305) (lf 1121530463204868280) (lf 14362001486)) (node (lf 1324080283297005574) (lf 1761367) (lf 3359055) (lf 1324080283297005574)) (node (lf 12416622771) (lf 139103322218715) (lf 123154966773776) (lf 12416622771))) (node (node (lf 12013723795) (lf 106115557171361) (lf 7852679267) (lf 16643981358)) (node (lf 35736342732825) (lf 15906480331) (lf 3326211) (lf 133055269191766)) (node (lf 15637749897) (lf 66526963769417) (lf 3473761) (lf 15637749897)) (node (lf 1515577) (lf 9298154428528259072156) (lf 119856968712216) (lf 1515577)))) (node (node (node (lf 873787397950750854) (lf 1414163272303001626) (lf 827491) (lf 10469851164)) (node (lf 1253401) (lf 630857) (lf 136905641320629) (lf 123158187999296)) (node (lf 123705863938201) (lf 63228026200147) (lf 3408175) (lf 16242221170)) (node (lf 1360113478899417126) (lf 9150593986187708924056) (lf 3482023) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 68723839311925) (lf 15235342503) (lf 14362632278)) (node (lf 120409073885339) (lf 14430052551) (lf 8121032793) (lf 1597541)) (node (lf 10773348927599370633250) (lf 5973385299) (lf 3506497) (lf 10773348927599370633250)) (node (lf 12550840499) (lf 68725987057755) (lf 3383707) (lf 12550840499))) (node (node (lf 82209907429036952849055752) (lf 7084401006900703232156) (lf 62129722712141) (lf 12885426222)) (node (lf 8117288054694580748428) (lf 1663051) (lf 1711436585662906428) (lf 1876046)) (node (lf 3825541159) (lf 119311441649815) (lf 3539279) (lf 3825541159)) (node (lf 16443187381) (lf 139103053766813) (lf 133050571571216) (lf 16443187381))) (node (node (lf 14161436819) (lf 106115490054320) (lf 7718330451) (lf 13087752250)) (node (lf 53330676293661) (lf 15906611405) (lf 3547567) (lf 15369715802)) (node (lf 90068884532266470469812234) (lf 136903762043093) (lf 3162467) (lf 90068884532266470469812234)) (node (lf 66524816023577) (lf 53332555800609) (lf 10201415704) (lf 66524816023577)))) (node (node (node (lf 11208417415) (lf 103366643826858) (lf 1876195) (lf 138548935098396)) (node (lf 7969822190145161560200) (lf 1679555) (lf 139104933028021) (lf 133053792796736)) (node (lf 123708011454617) (lf 120410953392339) (lf 3309875) (lf 16241279082)) (node (lf 62125695688745) (lf 1558296054712582170) (lf 3342709) (lf 62125695688745))) (node (node (lf 86321394720907) (lf 106115557187757) (lf 66528037642313) (lf 1876003)) (node (lf 14698111115) (lf 1646665) (lf 136905641238745) (lf 917571)) (node (lf 1417385) (lf 14832804051) (lf 3195205) (lf 1417385)) (node (lf 16308920467) (lf 68725718605853) (lf 9664053264) (lf 16308920467))) (node (node (lf 936845490254913676) (lf 9298010295745849426076) (lf 139104127393965) (lf 14362001454)) (node (lf 10805797015) (lf 58829174300683) (lf 139104597409980) (lf 16643981390)) (node (lf 7046897705) (lf 118211594469526) (lf 3359067) (lf 7046897705)) (node (lf 12416606375) (lf 123709890863261) (lf 10939990040) (lf 12416606375))) (node (node (lf 10268893319) (lf 1597507) (lf 133605898215603) (lf 123157785346106)) (node (lf 53330676293649) (lf 1712209) (lf 3522833) (lf 136354072559706)) (node (lf 4094009387) (lf 123709622509721) (lf 3211625) (lf 4094009387)) (node (lf 12953526441) (lf 1585320401054597152) (lf 138548666662936) (lf 12953526441))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a398c32706b1 0x1172399c5cf034a 0x6a432b441b8836 0x68c2e1445d834a) (w 0xbf222ec45d0b7e 0xb2c15747358602 0x1ce62db85308e6f 0x1c9c38383730bf1)) (q (w 0x14e627b85388e77 0x284110473d84da 0x1d061c182ae8e7f 0x14923a1c5b70a29) (w 0x1ce428a45258b6e 0x1d160f781e88a2b 0x16423a3c2eb0e6d 0x68c13647498b6e))) (q (q (w 0x1bec1dc86188e97 0x1d3e11686188e9b 0x197a3a8c07f01cd 0x39a3a9c66f0956) (w 0x169c28e47558222 0x147609b81b50a02 0x99a3abc09301d1 0x75c2534759845e)) (q (w 0x7600e80288eb7 0x137a3aec43906b9 0x14c23afc1870312 0x44c07347618a4a) (w 0x102c19e87468ec7 0x1d1e1d683ab0812 0x12123b2c3850999 0xe3420647678926)))) (q (q (q (w 0x16b42d7856c871b 0x1dae04180e68ed3 0x5a3b6c08101c5 0x15c23b7c6ab0c6e) (w 0x1dce29b87718ae6 0x1dde135877587fa 0x133a2a9c5970aa5 0x109438c820d071e)) (q (w 0x15cc2aa44cf8842 0x16b42d785328aab 0x1dee2db855e8ef3 0x13d4295477d8ad6) (w 0x149e2d785268eff 0x5a3bfc77f0ac9 0x16aa31cc6af0c72 0x1b3400b47818ef6))) (q (q (w 0x18a400b47838ca6 0x1acc00b46298d1e 0x189400b463d8c7a 0x62c12f46258cee) (w 0xaba3c2c27904fa 0x9ea3c3c3dd07b2 0x1e2612784e3031e 0x9aa1bcc3790e81)) (q (w 0x95c26f47418ee6 0x51c0a48423084a 0x190e32180168f17 0xa341d3478d855e) (w 0x6cc10b478f8516 0x108c21284dc8f23 0x1bcc255872e8f27 0x804040809a8f2b))))) (q (q (q (q (w 0x146e27b851a8137 0x16b21eac3d5055d 0x12ac38545ad8b5e 0x15c41fe47978dca) (w 0x2f407244f589ea 0x1ba431b814a8f33 0x108c21284de8c6f 0x1c6c329814a8f37)) (q (w 0x19ec25586888ca7 0x4dc27885088f3b 0x2e403e80e289e3 0x1e7e24984c88a13) (w 0x8fc13b8185043d 0x1e8e21284828f43 0xca41ad47a5883e 0x4b409881ec8f4f))) (q (q (w 0x2f405c86388f53 0xa341af47ab8182 0x12a434f47ad8512 0x24c07347af8d42) (w 0x1ece3b484008f63 0x153a3dac4930905 0x1ee62b587b78b6e 0x13122b0c5af0ac1)) (q (w 0x5ac0a547bb8926 0x62c26484cd03b6 0x4b409881e68f7b 0x12c41c784cf0f7a) (w 0x80408f827904fa 0xd34069807a899f 0x274204806903b2 0x33403d409d813e)))) (q (q (q (w 0x38c1a481d900d6 0x9e4040809b013a 0x187a03dc201023e 0x1a1a04dc22f045a) (w 0x19c204ec61b045a 0x5a04fc6030476 0x5a066c6230cb6 0x5a069c7ad0f52)) (q (w 0x120208fc6a70c66 0x87a311c41f084a 0x131a319c23d036e 0x16523d4c421084a) (w 0xd9433747bd89e6 0xefc37a47bf8cbe 0x160a3e0c6130e1a 0x5cc10c45b78b6e))) (q (q (w 0x1d242c147c3846a 0x38a3e2c44d08ce 0x160a3e3c0830202 0x1de413447c98e72) (w 0x1f362db85aa8f97 0x8823e7c0a701c5 0x3923e8c1cf03aa 0x169c27347d38182)) (q (w 0x1f5608280e489cf 0x160e27c85830899 0x18f23ebc5ad0b25 0x1d8413447d98176) (w 0x1d863b082188fb7 0x1f7634481730cdd 0x14b23efc0c10755 0x22c07444f789ee)))))) (q (q (q (q (q (w 0x1f8629285aa8a5b 0x14d22a7c7490a9d 0xf52279c59509e6 0xd1c25143d387a6) (w 0x161e2cb858687ab 0x5cc22745298a52 0x113c29482188b2b 0x16162d785848a53)) (q (w 0x138a2cbc3410661 0xd2c27145af88a6 0xa2c14683ae8e93 0x14f42d3854c8fc7) (w 0x1752170c29b05c2 0x68c2a6c66b0342 0x153622e854c8fcb 0x1a8a3f3c45509b1))) (q (q (w 0xc9c1d747e989c6 0x1fb622a84688fd7 0x181a3f7c3cd055d 0x8c1af47f1846a) (w 0xd1415747f3803e 0x1fde02786908feb 0xaba3fcc347055d 0x102a3fdc37506f6)) (q (w 0xe2c15747fd820e 0x20060d981ec8fff 0x19ca401c13f041d 0x75c252480582e6) (w 0x1fba403c4c5099a 0x122c26247ef8796 0x10f42664809887a 0x20360b584cc9017)))) (q (q (q (w 0x177e2f485df002d 0x203e13e81d504f5 0x20460a081450362 0x13e627c85ab09b1) (w 0x17c0d6802900b5 0xc273853c9027 0x76c25344e78536 0xcfc20444db89b6)) (q (w 0x4e400b481586b6 0x205e05f80e48273 0x102240cc1bd03d9 0x89240dc40d05e2) (w 0x7fc13c481d837a 0x208611f8222903f 0x208e13e818b04f1 0x209620582cb0811))) (q (q (w 0x209e411816b0361 0x183a414c27d098e 0x392415c6e3014a 0xb2415e482d8222) (w 0x1d063a083fa857b 0xfae1f582a907d9 0x16621f6c30b07fd 0xc9c1ad482f8ae6)) (q (w 0x20ce1a584809063 0x132241ac10d0a11 0xeaa41bc4c502da 0x1222176c3af05da) (w 0xc342054839837a 0xb74273483b8242 0xdf41ad42d985b2 0x20f60c884dc85bb))))) (q (q (q (q (w 0xeac1d3803705c9 0x210611d8268907f 0x210e0e9847d0945 0x101c204811b0621) (w 0x882422c2a9054a 0x13e42af48478182 0x115422544f98736 0x1ffe1c387fe9093)) (q (w 0xfea425c3b7073d 0x9b2426c39d0efa 0x424073484f88ba 0x15c6417857090a3) (w 0x120a0d3c1a708cd 0x2ac072482f837a 0x69e22081a690a7 0xbf2220c10901c1))) (q (q (w 0x19aa3dcc3ff0f72 0x151414d48558602 0x215e3bc84d88a8b 0x39242cc3bf0c05) (w 0x841ad485b81d6 0x81c264485d86b2 0x218611a821690bf 0x218e232857107f1)) (q (w 0x89c11a821f0ca9 0x219e2a7846490cb 0x1332434c3010e6a 0xc04234486b840a) (w 0x21be1be840690db 0x1782438c77d07f9 0x169c29e4873840e 0x7a229ec29b0aee)))) (q (q (q (w 0x6e4241487580e2 0xd9c4394877892e 0x11943eb84d290e7 0x21ee193875290f3) (w 0x137243ec1db0441 0x15ac1fe487f8926 0x44c04f86569103 0x101c20683df1107)) (q (w 0x10240838882910b 0x16fa441c88505e2 0xbfc182840b0236 0x125c0dc8484910b) (w 0xd7c0438396910f 0x150c14d488986b2 0x12240e984a68a87 0x44c40d488b8902))) (q (q (w 0x15962b98564911b 0x157a2b9c0c5075d 0x204073455f8e72 0x223e1ec84dc8e73) (w 0x137433848918932 0x1322449c3b1076e 0x59400e48958406 0x59609881c2803b)) (q (w 0x128a0e1c28d065d 0x1094252432f884a 0x104e09984128947 0x5ea199c28d0665) (w 0xa34198417b825e 0x128621284a08663 0x129a252c4250eb5 0x108c23144a7884a))))))) (q (q (q (q (q (q (w 0xb9614582e488c7 0x1182224c4210891 0x98c2a644618846 0x165e14685968a9b) (w 0xaf21eac42507a9 0x109442142bd8512 0x136e1a584da8eb7 0x5da15ac2810569)) (q (w 0x10642214177824e 0x124620e84908887 0xc720dac1290369 0x49c0ba431d850a) (w 0x53e092814e82eb 0x1472208c12b0821 0xf6c42241298252 0xb6614182d88a3b))) (q (q (w 0xa276c4ed0005 0x13a400144ef89de 0xe275800289d3 0x4da275c501026d) (w 0x141409b45018a06 0x4de28381368a07 0xa6a282c53f0535 0x168c257429b8a82)) (q (w 0x14fe2d284ae8a0f 0x13fa257c5a1095d 0x169c2bb44ff8a76 0x142e2d3850a8a77) (w 0x12ba288c5a70a21 0x16a427444af8b4e 0x14062d4850089d3 0x1522282c5a90a09)))) (q (q (q (w 0x163c00145418b1e 0x140e2c785028007 0x13ea14dc58f0535 0x15a427e44fb8ad2) (w 0x15262b4855a89fb 0x150a276c56909d9 0x14bc28745438ad2 0x144e29785128a1f)) (q (w 0x13ba290c52f0a41 0x4b400b44ef8a5e 0x4f609e8016825b 0x5a099c133002d) (w 0x4c400b412f825e 0x4ee09d80168263 0x5a297c62d002d 0x193400b455b8c82))) (q (q (w 0x15de32480168ad3 0x5a2c7c601002d 0x191400b45a18ca2 0x5e2de80168b47) (w 0x52a004c0090295 0x4c0a5400f801e 0x52e317814a8027 0x104620b82870821)) (q (w 0x104a20bc6b90c85 0xd043ad4413883e 0x136e21284da8b4b 0x14ba099c28f0265) (w 0x1adc2ad452f84fe 0x52e35c814a8ab7 0x15da2b4c6c50ad1 0x182c2c745778d82))))) (q (q (q (q (w 0x168636485a08b1f 0x5a2d1c6bd0b45 0x29443040178b8e 0x3c00481308b4f) (w 0x16f601a817a8b53 0x894110818702f5 0x180600680750b8f 0x11a2109c213089d)) (q (w 0x8bc316c26b09e6 0x19060a681ea8c5f 0x392321c2e30759 0x20ca322c39f0142) (w 0xd042444649867e 0x109c262464d8906 0xd3c35bc7530ca3 0x20ce21983588eb7))) (q (q (w 0x1d6e3ad88438cbe 0xd1419f834b0c92 0xdd43ff8752908b 0x1d6e333865b0eb6) (w 0x125433784ab1085 0x199c157875b068e 0x24c1ad475b8cb6 0x19bc255865f1087)) (q (w 0x1d6c2408347092a 0x1d6e32d8667055e 0xcf419083410d6d 0x196c33382af0eb6) (w 0x13840c884628d6f 0x13e2447c88f10c3 0x195c04d8455077e 0x80c32a86030ce2)))) (q (q (q (w 0x6f4335851d111e 0x197416d87530992 0x1adc32688450cd2 0xc8419e83410cc2) (w 0xabc3ad8313064a 0x212228ec65b0cce 0x2ac11046b78f9a 0x211604f826a8eb7)) (q (w 0x29426c8781073d 0x39244bc235077e 0x22409948998152 0x93413d489b811e) (w 0x227e3de8468913b 0x16fc22e85b1060a 0x2234441811109b2 0x2164441c81b09a2))) (q (q (w 0x220a42cc81b020e 0x2162441c3b108aa 0x112a42cc66b08aa 0x1472450c5b7081e) (w 0x216632e866910b2 0x13640b881bd10c9 0x228e03881c290cb 0x1222452c0770385)) (q (w 0x2043b148a7881e 0x1a40ec80788ec7 0x1a607180d701b2 0x15ea0ecc15503d5) (w 0x102a454c41109de 0x22ae1ef830d0236 0x117411d83050c59 0x44c08886570b7e)))))) (q (q (q (q (q (w 0x219422748ad81d6 0x158c3bd85870b56 0x225c32a88ad0c8a 0xb6c3358455077e) (w 0x1f5c26a46458cd2 0x664245846910cb 0x24105827d1052 0x1e406e8227049a)) (q (w 0x3e431748119022 0x334408865708ba 0x2ac05480a70caa 0x199c1c785e100d2) (w 0x20462df81070cd6 0x334457c09101cd 0xdfc03480a9014e 0x102c17a88110ea6))) (q (q (w 0xf7c44281071156 0x147415486450c06 0x19a4335845510b2 0xb6c32e46458cba) (w 0x4c0e184809023 0x4c00480cc90b3 0xc4c2424885801e 0x2162459c1b31163)) (q (w 0x92c2638427088e 0x197242cc49304de 0x14d43de8469060a 0x4442df845d04d6) (w 0x102c07588590cae 0xbcc22f82270cd6 0x124c43f84e108a6 0xe6415486670ea6)))) (q (q (q (w 0x1474322867107ba 0x22d6049835c90b3 0x14c43db82fd0562 0x223432b845d04d6) (w 0x22de113881b01d6 0xb6c45b84050f61 0xbcc271866b0cba 0xf7433482ff061a)) (q (w 0x1474322867110b2 0x22e6089840a916f 0xc4c45348bb87ba 0x2841d048a78366) (w 0xac41af80e90626 0x24c32e830505fa 0x9b429887b70ef6 0x19ac08885bf08ba))) (q (q (w 0x7dc20580eb1022 0x19bc33488bb0cae 0x22dc203837f0bc2 0x1914338851d07ba) (w 0xbcc437437f90b2 0xf7442c837f10fe 0xdfe28e86450ce2 0x6fc322c08903d1)) (q (w 0x1d160d987449023 0x21660f381550199 0xe9a45bc5850895 0x19841e682eb10f6) (w 0xe5243dc51d06fe 0x101c20582a9021a 0xdfc330887b079a 0xaec06648bb8a3a))))) (q (q (q (q (w 0xb8c06f80bb06be 0x22ec19382ed074e 0xdfc33083cd0816 0x195243dc87b0a3a) (w 0x9a4301822f016e 0x5840f340b79082 0x208c41481b108fa 0x79a414c20304fa)) (q (w 0x1334264842f08fa 0xe9c1018829080a 0x22e41e6883b05d6 0x2b404f4405879a) (w 0x2112414c0f904d6 0xe3c40d80eb022e 0x166c29c88290bc2 0x19ac2a6845508d2))) (q (q (w 0xc3417585bf075a 0x19c41e6866905fe 0x180c456865c822f 0x19a43358455020e) (w 0x45c1e6840b0ce2 0x7aa08bc4050cae 0x33412b815503fa 0x44c05f80c101be)) (q (w 0xeb420580c9065a 0xbcc22f84e1074e 0x45c43f849305de 0xdfc33083cd10f6) (w 0xaec1af40c98a3a 0x664113827a822f 0xb6618d82d885d7 0xe72177c2b105f9)))) (q (q (q (w 0x12a4337437f8f02 0x32428ec66d080b 0x20a645b85508b37 0x13e622a82db09f1) (w 0x19b441dc4ad0cbd 0xe72422c0c91083 0x11d626b85a708ea 0x153e232854f05f9)) (q (w 0xd1419f88431089 0x211632d8667055e 0x119243dc2ef06b1 0x39a45bc4dd08a6) (w 0xdc06648b9811e 0x21741d383ab00da 0x4343b5403786b6 0x9e40c581b09177))) (q (q (w 0x2ec06648bd84fa 0x115423248bf817e 0xe1c42284089183 0x196c33382af0b36) (w 0x101c08883109187 0x199c1578387108a 0x166e461859b0cb6 0x1274422c86109b9)) (q (w 0x230e189835a90c3 0x11d2462c48b10f1 0x11aa23ac3bf014a 0x11aa463c26d09e6) (w 0x1ac03c48c99012 0xc72465c0dd01b2 0x152c2ae82b50532 0x6c016806509de)))))))) (q (q (q (q (q (q (q (w 0x157639a839b073e 0x2212466c7b10ea5 0x3dc3a048858cce 0xad600d82b4919f) (w 0x1dc41fc48d18e6a 0x6c277854a91a7 0x1cd4468831b005a 0xd6a18dc39b073e)) (q (w 0xf9415744ef8106 0xc4c277454b87c6 0x235633482db0736 0xb6c25b886711a1) (w 0xd941b784530cd2 0x235e29c855690cf 0xb6c25d88d104d2 0x89c12886570cd2))) (q (q (w 0xd94335886709c6 0x180c1fa83f70762 0xed428285470772 0xdbc1b586590cca) (w 0xad615a82fc86d7 0x15e446884111051 0xdbe28285430a8e 0x134a1fac0fd04d1)) (q (w 0xc4c1ac43f788aa 0x20a639a839b0562 0xd741ac80710665 0x2346043835c90cf) (w 0x233446a80eb10e1 0xdcc2f087bf06c2 0x21c633583010cde 0x104418e85490af1)))) (q (q (q (w 0x212c1cd844b00ca 0x134c2d5877b0b6e 0x19a416d855c8a93 0x12ac2b587b70ef6) (w 0x188432c830107f2 0x157643884050cde 0xb400d80651151 0xbf41cf839b0896)) (q (w 0x15ac3db877b0b6e 0x2332425c2db07f2 0xa6415a487181d6 0x13a42ac8547063a) (w 0xb400d80650006 0x1dec17e839f0736 0xe1fc856b0f6e 0x19c200dc55d0cd5))) (q (q (w 0x6c33783b706d6 0x1264190848080cb 0xdae24d8482863b 0x16643b8887107fd) (w 0xb6c1b7843f08ca 0x196433284530cd2 0x6c1d983b5080a 0xc0433784ab00ca)) (q (w 0x4542f0436f8cd6 0x9ac134845d03ee 0xffc32b85750a72 0x138c075822704a2) (w 0x19c41d8866f119a 0xdbc1dc8603076e 0x6c032866b0602 0x92c0d688848037))))) (q (q (q (q (w 0x16fc3c4827904fa 0x3ac07b80f50cae 0x45604a811680cb 0x19b419383ab117e) (w 0x1d4c1d8866f0952 0xda08bc01b0cc2 0x13c42c04037864e 0xece15b835886df)) (q (w 0x135c1dac76907f5 0x119425984d2880b 0x1ef42d6866908aa 0xc041fc856f0ada) (w 0x10fe33781170cd6 0xaa416b82ef1111 0xbbe41f83a70546 0xadc274c09306bd))) (q (q (w 0x15ac3db82ef07a6 0x19c4335830107f2 0x12a43368327087e 0x19bc333865b0ea6) (w 0x45c00d866107e6 0xbbe24683f6822f 0x12a433680871061 0xd843df83730bc2)) (q (w 0x19bc00d8661022e 0x894123817a8037 0xfde1208222822f 0xd7221fc22d119d) (w 0x1cc0f445598576 0x160603b86008abb 0x180615282b710cd 0xdec337c2b71169)))) (q (q (q (w 0x198c3a9851d0192 0xb941d6401b8036 0xcc400680750a3b 0x6f40f34753907e) (w 0x1efe278859e8f13 0x1562418c48b098d 0xae41ae45598122 0x21c610182768573)) (q (w 0x18ba454c10301c9 0x414081865708ba 0xff43b484d88c5f 0x5923b4c3c7046a) (w 0x22d60f681eb039e 0x2ec466c08f02aa 0x24c07480c1117e 0x198433684ad0cbe))) (q (q (w 0xadc1c0835c919f 0xe041bb82ae91ab 0xf041b183f886ef 0xe441c482ae86c7) (w 0xd14178873691b3 0x236e22288068e6f 0x21ee16b83a310f5 0x9aa46ec22f04d1)) (q (w 0x78c21d48df845e 0x10b41ae41e386ba 0x10f425f88b691c3 0x127c0fe84c6916f) (w 0x23960f184cc91c7 0x17241dc37d1075 0x6ec0f648e78052 0x202423248e9811a)))))) (q (q (q (q (q (w 0x16b42b787bd09a6 0x7f426448098ada 0x23b607580e691d7 0x21aa477c2051109) (w 0xaa42cd48f1888e 0x213c32b48f3854a 0x11bc2db8848909f 0x115423288790b22)) (q (w 0x19b421e866b0602 0x233c1db866905b6 0x13d617f84f488df 0xc0422a880907f9) (w 0x178432b80fd0cd6 0x6c26682070406 0x11bc46783b70cd2 0x2212237c6630ce2))) (q (q (w 0x118a47ac25304aa 0xaa406680db008a 0x219c2ac83430646 0x11dc1d080a106b2) (w 0x16443bd85b70896 0x114c43484650562 0x197c33482db0732 0x19ac180866d095a)) (q (w 0xee430188f509c6 0xc8e223843d0762 0xb043db877b0635 0x21a423288630b22) (w 0x210a18dc30105b6 0x15442b0839b0626 0x141419a88668687 0xfe416082b50a8e)))) (q (q (q (w 0xac441485610ada 0xc6c22b83430e6a 0x197c33583010646 0x1964332843d095a) (w 0xb6c33683990c42 0x11bc33188cf0cd2 0x117c27142c18036 0x221430082af0637)) (q (w 0x127424f88f111ea 0x180c25684c50cbe 0x19b433383b10772 0x198c32d88cf0732) (w 0xc8e160801b08de 0x15ac19ac77b1051 0xc041fe83438686 0x178432b80fd0cd6))) (q (q (w 0x12b432f82070406 0x19a416d866d099a 0xb0400d8663119e 0xbfc2a742c18646) (w 0x220c433886f0562 0x19ac22a84ad0cbe 0x236c403859b087a 0xb6c1cc866d0cce)) (q (w 0x23cc00d88cf0cd2 0x1172191c6710582 0x1edc2c8846b0226 0xbfc18682b105fa) (w 0x197c437840910ce 0x19ac2cd8787095a 0x199c32d843d088a 0x19a416d83990cda))))) (q (q (q (q (w 0xc8c16088f3119e 0x1cf42ab446f8036 0xc3433582fd08ba 0x206c43780eb05fe) (w 0x166c3c386570562 0x197c300820303c6 0x11bc26681ef095a 0x104c1cc866d0cce)) (q (w 0x233c33482db0cb6 0xb06191801b0582 0x13a216cc31705b1 0xe6c17e83130562) (w 0x1edc256865f062f 0xc041fc856b0ef6 0x1edc3bd83168647 0x197c1db83f90ad6))) (q (q (w 0xc5e1b0866d095a 0x19a2237c22f0e81 0x215418b84e985b6 0x138218bc8cf0582) (w 0xec41dc860311ea 0x111c33583230a8f 0x19c41b088cf097e 0x6c3368663062e)) (q (w 0xac43dc45578582 0x195c0a980fd0876 0x7aa2cdc25111ea 0x22140a9843b06ae) (w 0x138c270845f0982 0xec41dc86030b36 0x196c333837706c2 0x166e47183850bc2)))) (q (q (q (w 0xd842cd83230cd5 0x104c42a84ad0cbe 0xc5c33888cf0aae 0x6c160866d0cc6) (w 0x20ec46784e90cb6 0xb0600d866d0582 0x135a18bc49711d5 0x111426243238f96)) (q (w 0x196442a800289d3 0x115443140038c42 0x10f433585578602 0xb0423680028b37) (w 0xc0422a884a8e7b 0x19a41b0866b076e 0xb0432c862108da 0x151a3e5c6630ce2))) (q (q (w 0xffa001c003088e 0x3f4403c2690ee6 0x89c12883010cae 0xee427086030cd6) (w 0x131c39e81ef0762 0xd3c1c285e10006 0xd8433482db08da 0xe160801b0926)) (q (w 0x1dec39a83530735 0xc041fc856b0f6e 0x111c335854706a7 0xd841a9866a8e7b) (w 0xc32f866905b6 0x1382414c6630f96 0xec4449883b8322 0x238c10288851052))))))) (q (q (q (q (q (q (w 0xc32f873d098e 0xb041b087cb0926 0x19a416d86630036 0xcd63db83348007) (w 0xc0422a84650b22 0x19a433583b705b6 0xcdc1cd47cb887a 0xfe42d585490ef6)) (q (w 0xc0422a880909a6 0x19ac1a783b705b6 0x19c43e584c50916 0x6c160846d0cd2) (w 0xd4c1a8854e866f 0x10f4335830108aa 0x1cfa1a8c3b705b6 0x1dec32a839f037a))) (q (q (w 0xc8c2b58227045e 0x195c1b380fd07f6 0x7bc10382030bc2 0xb0426284cd0916) (w 0x197c1a883b70036 0x19a416d8671066e 0x93c07b8656866f 0x75447a88850c06)) (q (w 0x1644450864886a3 0x114c17b8465055e 0xff41a884e109be 0x196c18084450686) (w 0x20dc26482db0cce 0xb0424984c5087a 0xcdc334866b0036 0x197c439873c8687)))) (q (q (q (w 0x132441b85470686 0xc19b8493098a 0x198c00d82c105b6 0xa6422140038cd2) (w 0x14042ce857f0922 0x5740e681810a06 0x16b423484d309b2 0xfe42b7856d0f7a)) (q (w 0x11b418084550aae 0x199433583610962 0x19a433882c10c42 0x218a0c0c01b0cc6) (w 0x19ac43f830108a6 0x196c21e82d107a6 0x15320e6c3610cce 0x1cdc0c982d300ba))) (q (q (w 0x89c27084df07a6 0x14e413682690332 0x221407e83fb0aea 0x80c10285e10cae) (w 0x238c26381ef040e 0x196c0c08493039a 0x1984331801b0cce 0x6061b082c10006)) (q (w 0x73619380ad0755 0x103c42482d7074d 0x104214cc4bf0902 0x153c42482b30a7a) (w 0x2140ec42b388aa 0x2d419bc0cd03b3 0xe4c15982d7075a 0x16dc14c833d065a))))) (q (q (q (q (w 0x130c16884650b22 0x11b432c8665087a 0x73432f83c30782 0x6041d883c70c06) (w 0x6c16080030cc2 0x19a422a86630602 0x3f411788068533 0x6f42f086570caa)) (q (w 0x12140f782070406 0xd0e00d82c1098e 0x2d405883370725 0x196c41f83ab0546) (w 0xd841a184c1092a 0xec41e38603039a 0xb0400186610302 0xa6433183010036))) (q (q (w 0x8bc16f81748163 0x16dc1348849089a 0x15d42b584110a72 0x150c1ff85130af2) (w 0xafc07e817d0a8a 0x17841c98657110a 0x7f41038203040a 0x11b432c866503de)) (q (w 0x7341e183c106c2 0x6041d883c70c06 0x6c16080030cc2 0x19a422a86630602) (w 0x35c075862e82eb 0x20741c8865500f2 0xeb41718039055e 0x221406680b5008a)))) (q (q (q (w 0x11f40f3815302aa 0xcb40ba84c7092e 0x199c32d80b1067a 0x6041d883c70c06) (w 0x6c16080030cc2 0x19a422a86630602 0x1dc42c440458532 0x35e07e83fe8163)) (q (w 0x11633880450cd5 0x1664032877107fd 0x23d418088b70c06 0xd8426184470cd6) (w 0x238c47784c680cb 0x21fc270819100ca 0x6041d880450926 0x11616086630036))) (q (q (w 0x19ac24084551189 0x19a421e88550852 0x1961ac83b10ce2 0x1edc43d88bf0fd5) (w 0x131424584d30b56 0xc9c42e80370762 0x19ac33884550602 0x19a401b832700ca)) (q (w 0x122c42f85e0806f 0x10f42cd887906ce 0x19633584550602 0xacc16b83b1074d) (w 0x196433280650786 0x16442db82c108da 0x11942cc877106c6 0x19ac180843d08aa)))))) (q (q (q (q (q (w 0xd9c06b41758036 0x81c10185e10cae 0x2d605a885881af 0x36403c809903d1) (w 0x135411380b501b6 0x124264848b08fa 0x22141d883c70c06 0x16b4223831700ca)) (q (w 0xc94157832d0b26 0x35c32d8667088a 0x115423285990ee2 0x5d43358301087a) (w 0x882024c2c10036 0x8bc32a8065837a 0x14e413480b7044e 0x178432b857501fa))) (q (q (w 0x7bc103820301ae 0xc0426682c10036 0xb0401b865f0092 0x19ac33486710036) (w 0xf4c41d887e806f 0x20dc18b8445110a 0x11401b8493098a 0x199c32d80030cc2)) (q (w 0xe331801b0582 0x120a01bc3011181 0x322022c481114a 0x6c1608003088a) (w 0x26611f82768093 0x27e32b809f0645 0x103411b80eb0645 0x11740be830f0a02)))) (q (q (q (w 0x23c410188850cae 0x11a40ae84430afe 0x21e426985b10f7a 0x1884332866908aa) (w 0x122c33882bf0962 0x13340f784c5092e 0xb04064838b0092 0x27a05ac0030036)) (q (w 0x1034075811b0242 0x2d417f83050b7e 0x7bc262848b0ce2 0x3241c58049099a) (w 0x12600d82c10006 0x27e075811d109d 0x27a024c0490cd5 0x27e2038409061e))) (q (q (w 0x47429a845d113d 0x101c204809f061e 0x27c4568602813f 0x13340f7866908aa) (w 0x101c20482ff059a 0x19c402483b10cd6 0xc16080c90716 0x124c27440498036)) (q (w 0xc064838b0092 0x11d2001c01b0582 0x2184157401b846a 0x27e03782208093) (w 0xfa205ac57108d1 0x71409440b7854a 0x36e101827881af 0xd6a0bac7bf0921))))) (q (q (q (q (w 0x9ea0c0c32b011a 0x15c41ff41c5820a 0xa6619e8332839b 0xace2238205098d) (w 0x11aa160c2a908c5 0xb5e18583ed0ae2 0x38a16fc37911a1 0x1dfc10c43178112)) (q (w 0xcde0d981e68647 0xaba001c0030cb9 0xe2c3c343438696 0x16221a8c40d0816) (w 0x82c26643538aaa 0xde61a384a286c7 0x2d41f64475898e 0x3d420240b58616))) (q (q (w 0x2941ce43ed878e 0x7c038812c880b 0x144e04880e88a07 0x1d02237c3b708dd) (w 0x237a29ec23b078e 0x13622a2c3b70eea 0x72c26b4547846a 0x237a0e5c23704d2)) (q (w 0xaba11bc22f0ec2 0x10fa2a4c3df07b6 0xcf4240454f8772 0x1f40744555868e) (w 0x15e619e81c28aaf 0x2ac2c9c10701c9 0x167619e88a28b37 0x22722dfc77d0735)))) (q (q (q (w 0x92413c45e18356 0x36403580dc8c07 0x12f625e84d280d7 0x87a310c10f04f9) (w 0x1f0a317c22300e6 0x1f843f34655814a 0xeaa32bc2350f86 0x1ecc3f3465b87a6)) (q (w 0x140c1ae465d8616 0x1d84135466186b2 0x199614c835c8cc7 0x4c2048c0910c79) (w 0xbb4172466780de 0x3f42f742e5875e 0x19ae457863c8cd3 0x19c611680f304d5))) (q (q (w 0x38a39ec0bf0fb1 0x15c420040e38116 0xbdc1f444018fda 0x170239fc4e109be) (w 0x21942334761834a 0x1334264843d0916 0x1dfe3d487188eeb 0x173a28ac515032d)) (q (w 0x1efe08787b3809e 0xd6a3e5c2350c31 0x68446f47d9872e 0x23c044876e8343) (w 0x45e08b82208fc3 0x15cc198833f0759 0x1fae3f080e88ae7 0x65c10a814d066d))))))))) (q (q (q (q (q (q (q (q (w 0x199a19bc51b09ee 0x199e0f581e7011e 0x196e15783250cb5 0x20ba403c14d032d) (w 0x13c2ea48298926 0x8ec309483b8db6 0x212e1e383fa9087 0x1c5c00780090ad1)) (q (w 0x3c0048624909f 0x30411248558d02 0x2156009885490b3 0xe961d2833f0665) (w 0x2400780130c51 0x1934252485d8d32 0x2f431444a58906 0xcfc0e1485f8172))) (q (q (w 0x1d263a4832e90c3 0x1282431c07303d9 0xc2c36d44a18e92 0xee430f47498606) (w 0x4340734865876e 0x18741b985dc90cf 0x1bfc1b985ee90d3 0x21e6027867890e7)) (q (w 0x15ee278857b0821 0x372071c0a701c5 0x21ee1ef840b05ea 0x19963f980230cc9) (w 0x34a296c0b90a59 0x30411148838126 0xaa419987d8910b 0xf1c38047d98546)))) (q (q (q (w 0x1b42432c8650c22 0x144a449c5cd009e 0x13c2e9489d8182 0x2286246871e913f) (w 0x228e204881b07dd 0x9e2452c49309bd 0xbdc23148ad847a 0x22c624588b0916f)) (q (w 0x22fe15182a507dd 0x20923e0c8650f81 0x82c13e4865917e 0x137c45b84e09183) (w 0xdcc07d80b4916f 0xc3418782ae918b 0x236e18083fc919f 0xe7a475c24104ed))) (q (q (w 0x94c27048ef85b6 0x5b4168844891e7 0x4d40da416d8986 0x13b4286851f029e) (w 0x85410c801900c6 0x14c43a18525032e 0x86209ac17304ce 0x14c4016c525005a)) (q (w 0x4d60b98267026a 0x1132016c1730059 0xec4271444982e6 0x130e22282ae889b) (w 0x96e12d814504b9 0x9562a5825509c9 0x133212ec20303cd 0xda42f844ed8406))))) (q (q (q (q (w 0xd9c385436986ca 0x17b21b4c3690bfa 0x9f228fc6e506e6 0x218c18b470b83fe) (w 0xb341a148638112 0xd0e206881b0812 0x74c23e807702c9 0xda428f86f09037)) (q (w 0x17ac1b386ce8a3f 0x23de069876e91eb 0x23e638283670bed 0x23ee2fd83670e11) (w 0x7ac0f3806f02c9 0xf6423184e480df 0x20443348fd8552 0x2f405c88f691ff))) (q (q (w 0x147a480c0930eae 0x1312481c361099a 0x109415684210726 0xeac3e04905854e) (w 0x40a749078762 0x15f42bf850b0a0a 0x620c81590886 0x1032282c3d10e8d)) (q (w 0x233c0d8457d8ff6 0x1d1e18083fe8aff 0x1dde11680f70eed 0x242615182a90725) (w 0x140a209c28f0825 0xd542ce4503851a 0xe9603a83a48b3b 0x16a23f0c0930fc1)))) (q (q (q (w 0x1fc42845a98026 0x1fae3ab87ea80ff 0x222a41fc78f107d 0x1c466488b8c46) (w 0xd0e2108342919b 0x95229ec0f70a79 0x144094255828e 0x1d4e3c787529027)) (q (w 0x204a2d4c14b0b51 0x6242314813821e 0x2156340885488c7 0x129e32684a70905) (w 0x242e0fd824b04ed 0x243637083030bb5 0x2252487c1fb04ed 0xb6c44b49118ffe))) (q (q (w 0x244e0e881e8912f 0x24562b685ad0fcd 0x4b248bc0a7062d 0x181a48cc00f0296) (w 0x157418b491b81e2 0xf4c321491d8112 0x101a32dc0110cb6 0xa94154833f0622)) (q (w 0xdbe1b78442923f 0x16a221c4350905 0x1ba241c82d0062 0x414301492182c2) (w 0x248e01888128c07 0x131a492c8990ccd 0xc14369492783b6 0x74c0f449298b9e)))))) (q (q (q (q (q (w 0x4c2d041d3898e 0x24ae38c8009001e 0x2d22aec0890ab9 0x1f843d6492d88aa) (w 0x1b92497c00b0ede 0xe82498c709095a 0xb6c228493385b6 0x24de1a0835a926b)) (q (w 0x88216ac2d50051 0x8f40a286330b7a 0x18ce04381e88b7b 0x1e2249cc1bd0949) (w 0xf7c3fd493b82a6 0x11840258194927b 0x3c00981328097 0x16a2230c41f0012))) (q (q (w 0x4c096493f836e 0x250e0a5800f1283 0x1bfa4a2c3410945 0x12024a3c61d077e) (w 0x245446d4949864e 0x1f9c3eb87ec922b 0x88c122893e8faf 0x6f410f494b844a)) (q (w 0x253e0c2827a929b 0x6f43c4801f03d1 0x54449f81e892a3 0x128426f401f803e) (w 0x1eb416487f48943 0x6523fac35b06be 0xb0419741958062 0x1322160c8b70942)))) (q (q (q (w 0x13324a9c49d068a 0x128a165c2cd0596 0x135a166c1bd036e 0x13b2251c39d1162) (w 0xde4266447588ea 0x82c2238379898e 0x7f410284609163 0x255e121822092ab)) (q (w 0x17da43ec87d105d 0x23c2ef495988aa 0x1604242495b8112 0x20f641e84e092bb) (w 0x4c00780090b45 0x24097495f8e1e 0x118425349618026 0x47a4b1c20303fe))) (q (q (w 0x1b5c009800f0012 0x259e027811e92cb 0x20c24b4c12d03cd 0x244b44831887a) (w 0x25ae00785a90026 0x14a24b6c493098d 0x21e42e0452982e6 0x1b4c16d86f490f3)) (q (w 0x175c02786dc92df 0x4c004863c92e3 0x3c42dc4973801e 0x3c00b497581ea) (w 0x25ce381897292ef 0x213a4bcc24b04f1 0x12b4375484f8026 0x25f625686ce92f7))))) (q (q (q (q (w 0x1fd41d5497f8dba 0x9ea4c0c32705da 0x1ecc3694983821e 0x261e0d1826a930b) (w 0x167a1b1c44706c5 0x71c0da84910a42 0x13241a184cc836b 0x1312248c38f0687)) (q (w 0x1a72290c4250842 0x1d6222ec7e508ba 0x1154224459f90ae 0xa34150888a8eb3) (w 0x6f424242a1851e 0x26260d5827a90af 0x200a1c6c10d0719 0xc8c1cf4803828a))) (q (q (w 0x262e25586e28647 0x160a4c6c79103d9 0x119c29d85910822 0x12a40fa84b909d6) (w 0xfd629c83f48823 0x39429dc0a90edd 0xbe01781768b07 0x65a0bbc7e101cd)) (q (w 0x123c2bd402f805e 0x57c1b7448d891a 0x65c00c814e891f 0x119416283fe829f) (w 0x12f41fc43098612 0x15ee05588a8897b 0xf0c1e0830105c1 0x1f9c3f68309076e)))) (q (q (q (w 0x14dc2d687bd0ee2 0x115413585330a6a 0x13ac285814e85c3 0xf0e49f81e68783) (w 0x20aa285c0ab0fa9 0x1f3a3eac0a10b26 0x19340e1498f80fa 0x1584251464d8912)) (q (w 0x93431b44a38b5a 0x82430149918492 0x2656467840c9327 0x11a41fe84530899) (w 0x14d429b87bd0ee2 0x265e1dc8404889b 0x39a4ccc44712d9 0xd2406e499b820e))) (q (q (w 0xd2624984e081bb 0x14ea4cec24f0c6d 0x172c454807f014e 0x3fc307853b8bda) (w 0x1ffa4cfc0f701fa 0xedc26b49a1879a 0x26960d287ec9347 0x102c20683df0ffd)) (q (w 0x2676125899c934f 0x1e24d4c04f0b95 0xbcc03584e5093e 0xe3c1c3887b05ea) (w 0x41c4d384090ffe 0x89c116860f07c2 0x1022035c6ab0dd2 0x26a436742f38f0e))))))) (q (q (q (q (q (q (w 0x26ae209843a90f7 0xc8a4d6c0eb0e71 0x4043b649af85b6 0x1bbc25486f08edb) (w 0xa6e14d85069363 0x115401682e1089d 0x9ac29885b702e6 0x6d2016c22f0346)) (q (w 0x5cc10a406780ce 0x85403180d685c3 0xb437540d78432 0x1b9c354865f0dda) (w 0x1a4c37986e50cf6 0x26ce3728693133e 0x25b41a482d10a95 0xc0423549b58f3e))) (q (q (w 0x149406b49b78f7a 0x9ac09a853103ea 0x12e423341f582e6 0x7d409a84591373) (w 0x9ac29a84a90f7a 0xc2424741f58346 0x14c42c8826d08ce 0xc2628c87430ee2)) (q (w 0x116605088010435 0x81c22283910999 0x197c0fa86ec8723 0x19ec31a86e70d52) (w 0x13c29d448f8de2 0x113428cc26d03ee 0x1bb436781a30602 0x89c116860f0cbe)))) (q (q (q (w 0x1bac33d86f1091e 0xcec273448f8dca 0xffc03182c508ae 0x864235846911b6) (w 0x14943de8771042a 0x14d429b805100a6 0x68c180826b0a62 0x1aa411386ed0d9e)) (q (w 0x197c0b986350dce 0x1a4c37286eb0cf6 0x856403806e80a3 0x1384229849f0612) (w 0xc260d184b109c6 0x15d4471851b0429 0xec42a588db088a 0x7bc30789b50612))) (q (q (w 0x1d2c115822d0452 0x68c180844d04d6 0x5cc02886ed0d9e 0x1b9c375848f0cbe) (w 0x19ec35586350dd2 0x267c4d986930dca 0x79a028c6930dca 0x160a10ac1d103aa)) (q (w 0xefc2514309922e 0x11363ea82188677 0x172a22bc2db0b29 0x28402780e50222) (w 0x1ffc2044237846e 0x8dc0b986ea891f 0x1bb432f81a30d9e 0x1a4c33d86f300a2))))) (q (q (q (q (w 0x102c4d0840c846f 0x1ffc1e5840889cf 0x444273830d119e 0x14621e5c04f0b96) (w 0x114c22b858b0a72 0x8b430783e109c6 0x1bac36781f5044e 0x1aa437886ed0cbe)) (q (w 0x14434986350dce 0x139e33d86e3046e 0x9ac29885250899 0x197c375817300d6) (w 0x144349867b09ce 0x68c376406b846e 0x1ac349844d8cbe 0x113c17d846880d7))) (q (q (w 0x14c429a85b70f7a 0x138c229841104da 0x7d4113822b0452 0x1bb437581730d9e) (w 0x18d437386a90cbe 0x14403583cf0cf6 0x113434986f1046e 0x1ba41e541f58d26)) (q (w 0x14432f86cf0d56 0x142035c1f500d6 0x22640bb405191fe 0x1442f680ef0c1e) (w 0x146035869301d6 0x7fc4c889890c6d 0x2642035c05103f6 0x1ac13c827d035a)))) (q (q (q (w 0x26744c4406b80a2 0x1440fd81ff0c6e 0x9f40d6899c83eb 0x7d602881f504f2) (w 0x8a625584ad0e55 0x1762059c0b31295 0x12ac49542378956 0xf2e25586a085f7)) (q (w 0x884112818704c1 0x113618587288823 0x1d242e483010ba9 0x139e25686fc889f) (w 0x1b42166c34b0599 0xfec1ff83b70606 0xd1416883928a33 0x170a29dc4c9098e))) (q (q (w 0x3c4b045958fee 0x124c02246e78296 0x1bf627984668de3 0x21b23a4c717109d) (w 0x3c4b447d58346 0x12ac36f47f78012 0x1f542b888da9003 0x176c1db85cc8ae3)) (q (w 0x186411d8728900f 0x21b63b9874a909f 0x29430648ff91b6 0x54c037494b8da2) (w 0x2676255861c92c3 0x193211bc2370b95 0x8a44d8499f8266 0x9a43a5884e8453)))))) (q (q (q (q (q (w 0xbee17d8636909f 0x255a4cec99d0c1d 0x25da4abc00f127e 0x186a4bbc0090026) (w 0x16a43fb49a1878e 0x25a609889688fef 0x1b723eec7dd0e41 0x157c1cd49b18952)) (q (w 0x26ee0aa81329367 0xb661cf82d90739 0x26f636c84550db5 0x1b844dfc04f0bb5) (w 0x270e02785ba9383 0x3c00480130b1d 0x271e05e812c938b 0x15da220c0a90881))) (q (q (w 0x272600780090026 0x1be24e5c0f70c19 0x1a4a4e6c723076e 0x11ec26349cf895a) (w 0x274e1dc860693a3 0x21224eac4ab0d25 0x1e04269435386a6 0x5cc05282188f03)) (q (w 0x271642a895f138a 0x1b9a4ebc3e909c5 0x90416049d9830a 0x89c12789c48583) (w 0x93c1258460938b 0x1a240b9872093b7 0x51412588b693bb 0x1a140b9871c93bf)))) (q (q (q (w 0x25ae0a5896a93c3 0x278e0a081450361 0x1f9a3b0c7610d09 0x8fc4c449e58b56) (w 0x17e407e869c93cf 0x3c004863893d3 0x1c4c4e449eb8026 0x27b625587269393)) (q (w 0x27be2f583730dbd 0x1a224f5c6f713d5 0xdcc2dc49f186e6 0xff44f783030bb2) (w 0x6ac4c1430387f6 0x200640086ce93e7 0x172a4fac04f046d 0x25da4fbc5ed01f6))) (q (q (w 0x3ec2dd45d18ba2 0x27ca4bac9750bba 0xdcc3974977849e 0x27c42f149f38bfe) (w 0x27e61e3861c93e3 0x27ee30683c70dc1 0xffc1fd83b71219 0xc0c1db89f2921b)) (q (w 0x17fc1b386f293e7 0x27fe0d589c893fb 0x24324fcc9f90e5d 0x26c436f490d93e6) (w 0x262e4c586fe9363 0x23024f9c4a90e91 0x11d2500c1ad0232 0x5040b0816b0f12))))) (q (q (q (q (w 0xc0439d4a0383fe 0xfcc1fd83fd13de 0x1c9c32e87208e77 0x26f4370465d8bb2) (w 0x17ac078860c93df 0x17f407d85d8940b 0x1bb2503c9f70956 0x3c430c49ed93da)) (q (w 0x8540374a098bf2 0x1b844de84d89417 0x3641a68078941b 0x6ac227407981aa) (w 0x283e3bf85a8869b 0x208a13ac1ab04e9 0x9244f54a118232 0x6944964a13849a))) (q (q (w 0xedc40389cd0df6 0x16a43da44d189a2 0x20f412589db125b 0x25824e6c4930692) (w 0x276c2aa49618282 0x14ec16883490726 0x1556249896d0f3e 0x9744edc4350911)) (q (w 0x274621389d0942b 0x285e276842d0e61 0x12fc0f283570875 0x28544e88949142e) (w 0x276c0f344bf864e 0x1ae08c806a93a3 0x9742ce842f09d9 0x7aa4edc20303d2)))) (q (q (q (w 0x22542638355085e 0x276e10189db1036 0x10b6276842d06b1 0x201c38088730a31) (w 0x258a276c303121a 0x121a28cc1fb0b52 0x13442264347868e 0x11361ff83fb100e)) (q (w 0x46413c82491231 0x69420042499422 0x46608c85e0890f 0x24e2268c1fb12c5) (w 0x7a440c8203086a 0x195c30645e1837a 0x24364f9892a900f 0x176248cc9a10e59))) (q (q (w 0x11d2495c5d70952 0x1c920e9c20303a6 0x5cc39149398952 0x12a439649638d16) (w 0x16f60db85bc9343 0x80c2de842f08e9 0x24e649c872693e7 0x250250ac4a90e4d)) (q (w 0x2506007814b0012 0x7ac24084bf0b39 0x111c21784270aaa 0x12fe249896d0f3e) (w 0xb24219831d072d 0xe5a18ec35b06be 0xb261ad835f0592 0x15561ea8937065d)))))))) (q (q (q (q (q (q (q (w 0x7a40f58161127d 0x1676120879b11d6 0x97249bc203097d 0xaf249fc013025a) (w 0x10ec1abc02106ae 0x97450bc4c708f6 0x54c1b1844703d6 0x286e0c781b09433)) (q (w 0x28764f181db10e1 0x2732450c4551141 0x1204022828d07a6 0x11142138389070a) (w 0x25b43cf8493088e 0x69416b43898402 0x2744007850285af 0x7a43bf87a10b7a))) (q (q (w 0x140e3c48153037a 0x1e242de8435094d 0xf1c17744a7837a 0x15dc2b4858f0b46) (w 0x8fc13a42ef8f06 0x1e8619389da84eb 0x24664fc84a91231 0x54c50c82a11249)) (q (w 0x2312492c105117a 0x20c41f648c588aa 0x185c11a81a508d6 0x1a0c391871d0ba6) (w 0xf1c4e189fa87db 0xcdc3f687ca9063 0x67409447cb82e6 0x71c03185d508b6)))) (q (q (q (w 0x8643f384d9083a 0x9dc11384d705c2 0x5cc41887cb0332 0x18e27b844f08da) (w 0x181434283c7090d 0x18e22780630b82 0x1ef42d683ed1382 0xffc2ba856f0ada)) (q (w 0xd9c3764129889e 0x664235819d8bf2 0x16b426b822704ee 0xff42b7856d0f7a) (w 0x7ac40d80df120e 0x240c21e842f03ce 0x71e24583f313fa 0x13240e387a10859))) (q (q (w 0x25d4227812906c2 0x4a650c88bd124a 0x1c742e9830b07d9 0x16ec1858618838f) (w 0x10b63f386fa87db 0x135a243c8f90dd5 0xb5c1e382350966 0x1c742e986170e42)) (q (w 0x1ef42ba80630d06 0xffc2b685ad0ade 0x7aa031c9c1089e 0xd8428f80930eba) (w 0xfcc09480630f43 0x19ea031c92512ea 0x1da2094c5e306ce 0x6943e5476988aa))))) (q (q (q (q (w 0x1f2e2dd86170c32 0x1a1434481a51189 0x6962f185c10d06 0x248445e481b8d16) (w 0x18c082860304fa 0x11d450e84c69063 0x16ec16b8618918b 0x1f9c2388724920f)) (q (w 0x16b40e384d705c2 0x15bc2b684f70f7a 0xf1c11a83fb0aea 0x176c16b8728838f) (w 0x170416b8684878f 0x71e48383c7038e 0x132450e842f00dd 0x231421e81c706c2))) (q (q (w 0x71e031883112ea 0x13621e3c3ed0f95 0x8d426b865d1142 0x15b43de85ad078e) (w 0x24641fd85750ade 0x6964ba81a51272 0x1e840d289a10e5d 0x18c41883f3038e)) (q (w 0x1c843de89a480c7 0x12ac2b785d90e4e 0x25a20d2c3ff0f2a 0x71e40880e7011e) (w 0x9f430181ad0295 0x43c5088899038e 0x8540ed8442878f 0x97c221c1b907db)))) (q (q (q (w 0x43c13c827d0356 0x199a1e3c063078e 0x1aa238c96902aa 0x22642b487b1095a) (w 0x18c08789171172 0x10bc2634603878e 0x6ac12f821503b6 0x197608780db04fa)) (q (w 0x97c48980930451 0x43c13c827d0356 0x18c1e386030cba 0x18c085873880c7) (w 0x168425587e080c7 0xf1c25588f6878f 0x245c03182030b42 0x41444c43c7820a))) (q (q (w 0x113c50381a48c07 0xf1a32ec3f30a3e 0xf1e08286031172 0x113c40081a51351) (w 0xfcc28f83c712ea 0x69603182030402 0x10dc1a346038126 0x6040f6835f0592)) (q (w 0x69406981bf0656 0x18c101820107e6 0x115c30642c98c06 0x1b821a3c6110c2e) (w 0x151c391870108ae 0x16b42b585b7068e 0x188c4c044378ada 0x18522a3c327017e)))))) (q (q (q (q (q (w 0x194c4f5895f0caa 0xd40ca4655801e 0x13dc22986550eae 0x1f042768575086e) (w 0xfcc0d2881b0a8e 0x25d40ff820303f6 0x9cc1378201078e 0x656164860300c6)) (q (w 0x4540b6847f0875 0x7b40d285590576 0x654047806302aa 0x6543d881a4832b) (w 0xa8409d8518832b 0x69620b81ff0406 0x694150c0bb062d 0xb2608788b9102e))) (q (q (w 0x22e40d2808901cd 0x6960318195021e 0x16402f82cf0051 0x78401884d10356) (w 0x8040d280e701ca 0x43c45c806303fe 0x6c37f4059832a 0x24ac02789b08037)) (q (w 0x18c1018059032b 0x80c3d88228834b 0x694087805900c6 0x15a425687e080b3) (w 0x176402786de80c7 0x806256887a834b 0x256a0b7c16f05a9 0x6b44ff42d58102)))) (q (q (q (w 0x1ae0358050878f 0x240220bc011125d 0x4044c74437869e 0x1466081889889db) (w 0x21f22a3c1411161 0xf644474603836e 0xdbe20c836e8cab 0x12323d0c33d123d)) (q (w 0x7044ae412b8256 0x11d610184748383 0x105a246c10b0ed5 0x126432a4417802a) (w 0x4ae20e812a8cab 0x18da20ec22f0b3d 0x12c4281459f895a 0x37c2f044a7894e))) (q (q (w 0x6f4253826f0442 0x2640c288208a07 0x151c4f983c28133 0x140c08589050132) (w 0x8a20c2c3f300b2 0x6160c280590a06 0xf0e0478089025d 0xcc419f82a90a39)) (q (w 0x27cc32e451d85ca 0x43c23881eb082e 0x2e405e80df0216 0x61602c8503030a) (w 0x6142a3c2030451 0x1b220c2c0590a06 0x16b4238800b05de 0xfcc28f844d0ada))))) (q (q (q (q (w 0x39405e80b90e72 0x25d2226c18500b2 0x214c3e9844d0e72 0x9f2226c18500b2) (w 0x61422688c5104e 0xbbc18c837e889b 0x1eac2d0876f0ad2 0x39405080bd0172)) (q (w 0xfcc42987d30f82 0x52c3fb42ef9172 0x247413e823d1406 0x9d417787a901b6) (w 0x129c0c28059089a 0xbbe2a3827580b2 0x134411f894f1299 0x61413a82ef037a))) (q (q (w 0x199421b418580b2 0x1d5c13ac0930182 0x24c0f581e90376 0x874025890c85df) (w 0x2e413a87d903da 0xfcc3ab80c1017a 0x42c08781050126 0x80c13981fb03fe)) (q (w 0x61402c82ef04de 0x17840c2809301ce 0x12e02c81850126 0x16f4250818f0581) (w 0x12c47580598482 0x118c1d789d6830b 0xa7415186670072 0x13342cb849d0726)))) (q (q (q (w 0x6ec0b0816b098e 0xfdc11080990dce 0x42c08282410f36 0xa7c238421d91d6) (w 0x63c271895307d2 0x30405e80b90b3a 0x6144f1821d01be 0x12c12083f311d6)) (q (w 0x6162a3810f020a 0x61413d80db00b1 0x258202cc04b0482 0x25ec4b841858406) (w 0x15d428d819702e6 0xe4a10ec44f07fe 0x21e2139c4cd093a 0x1bc0a6810f043a))) (q (q (w 0x25ac12782770332 0x80c3d48059030a 0x172a10ec04b0452 0x11ac18585d7095a) (w 0x5cc0cb87430b22 0x674481843d090e 0x9dc0cc821d0252 0x1bc0a6896b049e)) (q (w 0x43c10187a907e6 0x16411481850216 0x278c48741298096 0x43c09481858496) (w 0x5844b541298096 0x92c10ec24f00de 0x80c3d480db04fa 0xb0407581288583))))))) (q (q (q (q (q (q (w 0x16602580590452 0x1b62094c9f51001 0x4a2160c5d3009e 0xfcc0858937021e) (w 0x1c2a177c04b00b2 0x7ec4bc4319835a 0x25dc18c82fa86ff 0xbbc1fbc37f0252)) (q (w 0xe2425f42ef8096 0x16417782030f52 0x1fd202cc04b07e6 0x138417b8757074a) (w 0x61404985550942 0x34a177c2410f36 0x88401a80b902aa 0xbbc0de8819129a))) (q (q (w 0xbbe08780930482 0x27120cac10f0329 0x1cfc4498397054e 0x7ac23e81530eba) (w 0xc84193818503d2 0xfa42d74389863a 0xe5c4cb82a3068e 0x16940f6875d1126)) (q (w 0x16dc1c4826f0e7e 0x15d42b584f70ef6 0xc84227887907fe 0x24c18e8313064e) (w 0x42c087810501d6 0x1640ca83f305de 0x15ac181426f8096 0x21cc4cb83b90ef6)))) (q (q (q (w 0x27c41ad8313064e 0x654137836110d2 0x164049804b05de 0x42c087810501d6) (w 0x6ec13a8098832b 0x24c0f581e90b3a 0x594039875684df 0x24c10181e904de)) (q (w 0x80c25f810f030a 0x12c1f9810b032a 0x12e02c87b100b2 0x261202cc4550e09) (w 0x44c025810b821e 0x65648e847082cb 0x22b2137c9611179 0x29430f427583f6))) (q (q (w 0xf6c06e840885df 0xc0e025893081bb 0x283c004800f127d 0x12c411e8a030296) (w 0x52e0c582030f52 0x8f60a0816b08e9 0x1bc00480130491 0x10c409401384be)) (q (w 0x1aac3f08911119e 0x13241c384cf0f52 0x7a418184ad0406 0x7440ed84c7088a) (w 0x62c0a588bd0026 0x9f411e80db0f52 0x10e114820302ca 0x15a446789231059))))) (q (q (q (q (w 0xe1c48e80430d8a 0x131c2648155088a 0x22f400981db042a 0x62c3d48303099e) (w 0x9f411e80db0296 0x4e11481650406 0x36c13e82410439 0xdfc11482030f52)) (q (w 0x207a009c1650026 0x6ac094404382ca 0x9ec0fd804305f6 0x4a2021c16504f2) (w 0x110c17d41d18632 0x10c0c5816503a2 0x8fc26841d18026 0xefc32b421d837a))) (q (q (w 0x8fe307898b1056 0x8fc12fc2c90251 0x8fe3ca879d0dd6 0x262c4a380a50cad) (w 0x12ac390825f0c3a 0x27b43ca879d047e 0x7fc40782fb049a 0x5940e8827d043a)) (q (w 0xfda009c0130086 0x19fa009c01302ca 0xa021c67b06ca 0x22cc20240138026) (w 0x746292877b042e 0xa10ec1ff12c1 0x1ec4009416582ca 0x1fec40a401382ca)))) (q (q (q (w 0x59618687ad119e 0x230a11fc3b3055d 0x1924445425f86c2 0x236c3be88ee8593) (w 0x25ca17dc0a50772 0x93c4c443038232 0xd1e04687a6863b 0x178a1c4c0fb0b85)) (q (w 0xc5a1d2c67301fa 0x42428443b38206 0xfce28c857687d3 0xfde111824712ad) (w 0xfde1fb817912ad 0x88c11081bb025d 0x2e4055858e8443 0x113628a826a8887))) (q (q (w 0x11aa231c5390e95 0x12e423141cd839a 0x68c1ff81cd0aea 0x11ac279874a88c7) (w 0x11d60d184b70976 0x14223ec3890bc9 0xd961b0836506b6 0x34e05d87e101a5)) (q (w 0x121e05480810bb9 0x1a52190c3210909 0x24cc34844a193a6 0x261a253c69b0d2a) (w 0x342b944b78a72 0x1f8c44282210072 0x12e609881168443 0x86203bc07710e9)))))) (q (q (q (q (q (w 0x2fc06944bb845a 0x1d424440d3869e 0x40c3d8448980e6 0x3fc07e85b8897f) (w 0x8863ab822089a3 0x14ac1348745042d 0x6cc17042178a6e 0x142605f80e88a07)) (q (w 0x45a190c4990641 0x1482061c0c30376 0xb8c1d3411786fa 0xa341448358874f) (w 0x24c06980e88513 0x7b4040820e8a2b 0x4e4096813112d2 0x2fc3214131827a))) (q (q (w 0xb8c06283ac8273 0xe9e1d3883e85c7 0xdec38c86c9055d 0x259c00b454786fa) (w 0x163e07985b88ae7 0x16ea2cbc08310a1 0x17722cec0ef01f2 0x6a43eb458f8b1e)) (q (w 0x1840c6804c8b43 0x8ec3f3404d80b6 0x1a0c342868b00c3 0x2f42bb45a58c0a) (w 0xbac3f645af8172 0x168611d85a085d7 0x16e638986c1055d 0x163a2ddc0bd1059)))) (q (q (q (w 0x3bc302458f8b3a 0x23bc380459d8bc6 0x1c022f0c7230dc2 0x1f6c10c42ef85de) (w 0x10b621686f88c87 0x1a443518455112d 0x1a7430386950d36 0x6a40fb841c8caf)) (q (w 0x172436f86910bd6 0x18a232ec9bd0db6 0x226408f46659132 0x3ec2fb467b915e) (w 0x1d1620187b08e17 0x1d762fb80ef0c2d 0x18423bec0eb0f61 0x15223d3c5ef01de))) (q (q (w 0xc8a3e5c6570d32 0xb6c3e9c0a5046a 0x19a633486948fb3 0x11bc34e83010801) (w 0xce422d817488df 0x13640ad86470e22 0x72c46e87e71346 0x11541094175845e)) (q (w 0x11bc0ba869d0fce 0x14e447782db0736 0x15ac2db877b0aea 0x5d61fd856d0b5a) (w 0x72e34a822f0859 0x72c18088d30b65 0x82436f43398df6 0x119c1a684b312ca))))) (q (q (q (q (w 0x9ec0b381990802 0x2834269822704f2 0x15bc2b687bd0b5a 0x1b6c37089bd07f6) (w 0x13c00142098db2 0xbae175842c869b 0x100608c8a0112bd 0x1dec16d821311dd)) (q (w 0x24c3d642138b6e 0x5cc3e989c288b7 0x157c0d0446f85b6 0x11bc30b85d3080a) (w 0x11be3c884a28343 0xa9615182a507cd 0xb8422888a70735 0x1dec29282db02e6))) (q (q (w 0x4043b544a38b6e 0x17c407c85ce8203 0x149423744b389a2 0xb22237c5310a66) (w 0x8bc50644d1881e 0x44432e44d98d22 0xa086c7b1021a 0x41c18986570342)) (q (w 0xec404987b106b6 0x8fe311823e8343 0xec4086877d0341 0x68608887b0821b) (w 0x153446f410d821a 0x14e43d880eb0222 0x43434a81cb0b6a 0x32c073410d8762)))) (q (q (w 0xfac065c0930eae 0x19ea086c013021a 0x13122afc181020a 0xf6c1ef85210986) (w 0x1b6c40386d88987 0x18644f087d88cbb 0xd0a33dc2110e3a 0x99c46f81ef01d6)) (q (w 0x11bc32e867b0346 0x128c2d54343845e 0x185c30c846f8fce 0x8bc1a180a51296) (w 0xd0e1d888bf0f96 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427691501835755520039),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,2031809),(11,657604719695413264),(13,63145348291007673556275872826944610333),(14,109962371203209),(15,8412557571908487667847),(22,20771479611373918284407259527203119136),(23,747805852612901954708832616486),(27,111225787599529900205940815),(33,8265105217604838694970),(34,9003105606939157643476),(36,76473745596115677668245698),(37,12952805423),(38,62871669612204502599942280),(40,117660630597718),(44,1008875043591921760),(48,114852565058373786924490781),(49,1089954132750581894),(50,133603280773274),(51,4427745561524495343667),(52,66498742218954119836795020),(53,963872585375948886),(55,1089973376754548902),(59,14161477779),(60,465519862336850895076083253388),(61,123708011389064),(63,10268844167),(72,8265109701964690702432),(76,869297544769151130),(77,1134992872366907451),(78,8929061886975671803965),(79,846779544618852499),(88,2974049),(89,8412557564211637756043),(90,34156139337730741036646417),(91,8265136760399987286172),(97,1139531114798538890),(100,133605763907630),(101,14832820381),(102,80273610948654),(105,120410952917126),(107,6368958896100940945220405467365416),(109,136902151209120),(110,8301994203254759858316),(113,118208238690451),(128,14429692057),(133,1008912430208385071),(134,623996741355090549618064203835),(138,14430126215),(139,136904567431383),(140,106114483200145),(143,80273610948686),(148,136353804320815),(149,4612231018310374096936),(150,873790146729820294),(151,873792345753075846),(152,9150458864450562769030),(153,124804368777350),(154,18943669321190374361728578988364128290),(155,14905419600110310195234),(156,120960977576075),(157,873793445264703622),(158,873797843311214726),(165,9298280515572386455729),(167,11143157505202449629224),(178,68917073721255861844885649),(182,15638143161),(183,128103306305670),(186,2141041700183132687236203278271213577892749344),(187,10738548822),(189,11544125578),(192,133605160050835),(194,139101174407312),(202,106664977236106),(206,963853890657984601),(208,15101255825),(210,136349106503727),(211,13577348635934797078569),(218,4427745561524495081490),(224,134156727574675),(225,981902380739747986),(226,106115489988765),(227,1094481374428266634),(229,114855996508565763068215355),(230,34155991763778153507848224),(232,8377239354492949303023205873852442),(233,9298280542513307066518),(236,12349284487),(241,8560307182478703509689),(250,9335016373882610393174),(256,117657408790575),(260,623980116374023067741190733856),(265,1022571117394871315027036971067),(266,12685058214),(267,129360597014754399646646298),(270,133053860495529),(272,8929210523360460750982),(276,16644980950),(283,136353804320784),(286,9298280542510689689769),(287,73450213503419047101432002),(292,4624867290104531573915252033724550),(298,76473561164692741804105885),(301,1135012671898730652),(302,136902151127206),(303,118207567044691),(311,8929093428670436212880),(313,5132066197918703486205770220372120),(314,106115422920864),(324,14497276099),(332,1089990971155439762),(333,297140067504086453401722355778),(336,14698152083),(338,1135030266232520905),(345,16712106153),(346,100957333602311148436799560),(348,972895730502123655),(350,119311374540934),(352,9664544815),(356,9298276039463033086162),(357,136903225057464),(358,1135041811104358579),(362,10134568984),(363,34155991763778151293124625),(364,57491443542417847953778846112267059206),(366,1121520016703504534),(367,8412683683694915371161),(368,11585037196439035723823),(369,990912328303599755),(370,120410617364618),(373,517290346629675757407356267196854735421520),(374,120410617782426),(375,9298140883638609731611),(377,76472970819351583693226144),(381,279806791223248854758038175773),(385,67706967152371988111171680),(388,963858291724697686),(395,10738679955),(396,106114214789265),(397,1139531665762648237),(398,1139516820207960209),(400,1139544310817661106),(401,27808651491857247890653210),(407,1117027414004367540),(408,1089988771796639890),(409,1089990970819895442),(410,8377170021389043374715695199281226),(411,130873008645351149733797930),(412,4422040700353660684134173054197819),(413,1032515441575152628214060523546),(417,188591534584060212771021816715935665664078334583595055),(419,120411020517523),(420,1139547611231649980),(422,647185),(424,76473745596118426715701408),(425,12359881541468409315402),(427,14564253847),(433,136903694753961),(434,63475689917244338323857497),(436,1117015863091470423),(437,1139544311555596466),(439,36271648728982117673140258),(443,9187505488733838868674),(444,9298280542513306992820),(447,139101174407328),(452,7084198295981418356761),(454,123709018415257),(456,16711753881),(466,7084387477404552478753),(467,120960977617035),(473,86321998749841),(474,1715924790516842528),(480,6125535304028468298201679662481442),(481,106664104747146),(483,869293696008462448),(485,136352327458880),(489,9335079443522806939842),(490,1117027414004408500),(500,102814606057617),(501,1135030266232520860),(502,133603347833010),(505,707145415577878640),(506,15975317252734481530905),(507,9335079424827686338699),(512,9187347842402022989930),(514,12765561280206010277917),(520,76169411027718040785748122),(521,1982691),(523,1597526),(525,13429788191944845393964),(526,37782916774043986778587184),(534,14020507349463677485116),(539,14429937798),(543,29319845722916825340444701),(544,707149264204210315),(545,842258351731556380),(548,13355929156955920621615),(550,19647258394225192691089440),(551,9664471121),(555,109411771653779054783848495),(556,11585302961049959882794),(557,1761475),(558,105562780344367),(560,124806650757288),(561,299615645240530850851462701088),(567,40377835952974067137037546883436208175),(568,106664977121418),(570,36574175408367542557073440),(574,7084234350619175419937),(577,8301971669862453436552),(579,698140964698685464),(580,133605830647955),(582,14429986969),(583,75264044999739153810210976),(584,9187491965288492302489),(592,8043645193034236928064),(593,8377236837509392865375709563412527),(594,9298276039463032791218),(595,12766128789284396204058),(599,213863065600086),(601,1008889889078911009),(603,15975389310328519385120),(604,76471716269583697118838918),(605,11584848044703789326362),(606,7708187196958688130282974519984208),(607,14429692049),(609,75264635295550063076982941),(615,136904298733721),(616,9298276039462697451619),(620,114857250887162775317626939),(621,136355885326525),(627,133055537430615),(628,136905573990601),(629,14315123789751604543522),(630,10537345171),(631,118761685926041),(632,15089887040847405711394),(633,3023169),(634,1932159145617358880),(635,3547451),(636,309519165923766794971811274812),(637,3318029),(638,3318031),(639,3547409),(640,14499591230488700059682),(641,11585361481450796834863),(642,68917073739262014017216666),(643,219910379552854),(644,14698070155),(645,12953542813),(647,3350823),(648,3186987),(649,14429667463),(650,14698602630),(652,10537279627),(653,3547439),(654,8929210537651897254026),(655,1117015867252736089),(656,16711983320),(658,3383611),(659,3416379),(660,32644945066126123295170586),(662,14429937811),(663,80273610948675),(668,3547457),(669,75264635291046463315312792),(670,4612122915974116933661),(671,224308426063958),(672,3285319),(673,14942313105852063088706),(674,309514329630138468605683433504),(675,8302012232500166361208),(676,8412728729037172129949),(677,9335079443521531822237),(678,9664208945),(679,29319808829428677921341469),(681,3481935),(682,9150688575523980214422),(683,10336018579),(684,14497276039),(685,80273610948709),(686,12349300883),(687,8966090515552807395406),(688,3416411),(690,3514715),(692,1089951383434608754),(696,279807093454708262015361998880),(697,657604719695413295),(699,80273610948720),(700,981904030141407378),(701,12550643857),(702,68917073721255315042222240),(703,564568667813847574484555759784),(704,14161502355),(705,7895927125809529143382),(706,3416427),(707,3481963),(711,702645114417717281),(713,15100780698),(714,105562780467247),(715,14429659281),(717,15101026461),(718,6862891440529069260833),(719,963869287847886963),(720,309519165923766788923356061713),(721,80273610948714),(722,114857250860158219983527994),(723,11585118278274758623261),(724,1026919683100868776),(726,3416445),(727,102814740168816),(731,3383659),(732,116561924391024),(733,123707608670347),(734,12953542837),(735,1589821252104241226),(739,102816283836554),(744,810742502202146832),(751,684627416971264024),(752,12766281925968196763674),(768,1089990971088363721),(769,1094498966815809690),(784,106115221553297),(785,16309330130),(786,837749804301860922),(788,864771402066083904),(790,34156139261156903793066016),(791,103366643761299),(793,118209849475225),(795,963869287847886934),(796,981864992377716826),(798,1008886590141939808),(800,12349259815),(801,19647258443769736394440730),(802,12349489299),(804,133605831188693),(806,8966135553199758000274),(808,136905574080728),(809,1135006073687965820),(810,1139544311488749772),(811,9298140903431966556219),(813,76473524235186243129000075),(816,7969961822627082592394),(817,19647258443765338347929626),(818,7084270386566308872256),(819,106664977285258),(820,8043645190835213647905),(821,8265109706912493027424),(823,14497276105),(824,11806208973588706598929),(859,14056981996249688064074),(883,1026919682631098536),(888,76473745663672971553325268),(894,1445717610041507888),(901,684605423986417681),(920,1094495120471548102),(921,1008885488952279089),(922,12322934001327489499206),(923,1026942225639678146),(924,1310873),(925,12987624804168506245152),(926,1008926723457204320),(927,76473561110659443088392348),(928,29319845722916825407553568),(929,3383599),(930,123709890961623),(931,12987016787981637378080),(932,1089970077414260850),(933,11806425149669892284448),(934,981870488190722141),(935,702623118883528763),(936,10738671751),(937,8929215044004330766540),(938,15100723345),(939,1761434),(940,109412398870107956040917039),(941,103366643826845),(942,702645111867580449),(943,139104596893867),(944,837748699420827695),(945,15101075609),(946,1121523864993988761),(947,1139547611231568050),(948,309519165923789306921090285597),(950,10537353369),(951,963850593868234838),(952,3514721),(953,2892097),(954,616559428347343398083389521968),(955,29319845686888028321480733),(956,3121473),(957,3383643),(958,1761313),(959,15369437304),(960,1562817797959811164),(961,1134987379708313724),(962,76169447916704787734986908),(963,9335079445721964413122),(964,133603213639846),(965,1139536612692541596),(966,64080595611984007657504902),(967,14765744323),(969,16980418780),(970,138555109851260),(971,136354475982944),(972,12550668427),(973,16980418748),(974,136353804664890),(975,1139547611231617208),(976,123709354041488),(977,133606032556210),(978,16309330098),(979,8043483061248158343201),(980,16711983288),(981,102814740168794),(983,136355683762240),(984,1761440),(985,1008885487811289135),(986,1139547611231699122),(987,3383631),(988,29319698112943136233275424),(989,1139547611231748312),(990,3481969),(991,8265010628267090763823),(992,1135030266030686301),(993,94905289007684416478355482),(994,34156139382775536758947882),(995,118208037339289),(996,2974017),(998,3121515),(999,87971467542675),(1000,102816753819802),(1002,111225344855148633803726895),(1003,37783101309053563100954672),(1004,309517351981630540618521722909),(1006,136351925076011),(1007,120960977617083),(1008,10134569046),(1010,79169199677487),(1011,14020088508102268911676),(1012,8707854100274663620672),(1013,10335895638),(1014,13577366650333239574576),(1015,8412728729038447247554),(1016,7084252354570109820987),(1017,118211594215559),(1020,9039931536143424225474),(1021,8412728726839155589314),(1022,123709823778973),(1023,9187505493132019597506),(1024,16644751438),(1025,1116998273120706712),(1026,7084387452663326171179),(1028,874060931337305936670510252112),(1029,136903694680169),(1030,1121515066820534441),(1032,16308961427),(1033,62871522186868501603516555),(1035,14698152075),(1036,133603213492374),(1038,133603213525146),(1041,106115221528736),(1042,123709823721632),(1044,1139547611231699131),(1046,15100756113),(1047,134156727894203),(1049,124809067028690),(1050,123707608735891),(1051,136905573990569),(1052,133605831098555),(1053,9664593967),(1054,139104597278893),(1056,16242098222),(1057,8264843975289668640829),(1058,139104597278924),(1059,120409141239986),(1060,13356005721448725102666),(1061,12987070831177165439005),(1062,29319845736440270149648410),(1063,96723363430780763346690080),(1064,10268885137),(1065,12550668445),(1066,837768498281513018),(1067,134156727763131),(1068,120409074057386),(1069,1261601),(1070,864790096045736000),(1071,864793943195304000),(1072,995415378779332754),(1073,11141382291),(1074,9298172442926029996188),(1075,15100747926),(1077,136904768684201),(1078,13023910258534722691104),(1079,1121520017039089872),(1080,136902151209136),(1083,136905506963637),(1084,102264245534767),(1085,117657408553007),(1087,1139547611231781084),(1088,1855536378965262368),(1089,118207299010694),(1091,136905506832565),(1092,74961665925842512922607814),(1093,9298276039463033012434),(1094,123709555318977),(1096,1139544312227045589),(1098,136905573990593),(1100,10738704523),(1101,15234949258),(1102,120410953179271),(1103,79171951386671),(1105,76170628652458287555674268),(1106,1139547611231781052),(1108,10537353361),(1109,123708816728209),(1111,14429716615),(1114,1089973375546343570),(1115,139104597016748),(1116,1310855),(1117,15101255833),(1118,869295894427861136),(1119,1135028616763613340),(1120,1121502421899878560),(1123,34155991687204313848217632),(1124,111230362855936439955882032),(1125,544757697290793403921059741836),(1126,16241868935),(1127,8412728724089973784721),(1128,118761685827737),(1130,136903627710614),(1131,2744641),(1132,9187505488733100589209),(1133,12987016787981905813536),(1134,11806479192865622130720),(1135,11806479192865622065184),(1136,128107601911958),(1137,139104932921525),(1138,9187523508080217874630),(1139,515043509127709528072547041414),(1140,118210050703507),(1141,1139516821147680944),(1142,1228833),(1143,12765628834750780792858),(1144,16711876777),(1145,1139544860908757149),(1146,963853889651286094),(1147,675620217716523094),(1148,1008889886528970839),(1149,8929233021562488823895),(1150,9335151503315465371820),(1151,279803768724178326555694850080),(1156,1008925627905581208),(1157,139101174407344),(1160,75264635309063060177043649),(1162,309519165923789313519502458912),(1163,10738704531),(1165,7084252339176946802713),(1166,12349341843),(1169,62871522186870151340761227),(1171,1121523863249158325),(1172,1008885488952279121),(1174,626472924476817994559859818664),(1176,133055941099616),(1178,13355924648408021327914),(1181,133603213639849),(1182,68917073748281861346967709),(1184,1026919682631073959),(1185,8412526040113757872262),(1186,1135041812513841332),(1187,9150566931049000927325),(1188,1099011914909573335),(1189,981870485908709403),(1190,133603280773290),(1192,133603213639815),(1194,136904432885932),(1196,684615870421245976),(1199,98967590600810),(1201,1135009369000632363),(1202,98967590600782),(1204,873799492578656390),(1205,1026921882191233192),(1206,1139547611231748280),(1207,1008926170479853643),(1208,133050571571247),(1209,1008905284121591904),(1214,14362239054),(1215,16242098254),(1216,8966144560948835467414),(1217,106115489988753),(1218,123154966773807),(1219,11806425149670160719904),(1221,136354073329754),(1222,11585302958295141015578),(1224,7896075762190894997590),(1225,136902151151773),(1226,68917073725761113021481105),(1227,12765583798204147130397),(1228,1139547611231355049),(1229,15100780694),(1230,136353804419100),(1231,73450287285873046319087750),(1235,75264044999732556069077149),(1237,133056477839526),(1238,1253409),(1239,264946977058585754074440089626),(1241,1445706064028385354),(1242,626472924476817976968210743453),(1243,15680241426592126591024),(1244,13577348635934797013040),(1245,124805778129034),(1246,8389501006),(1247,1134986279256711215),(1249,702640712008982556),(1251,7158178965549248299142),(1252,98967590600816),(1253,702614873418768417),(1255,117660630016064),(1258,117660630065216),(1260,1026919682966642856),(1262,1116994970222714923),(1263,139104597057717),(1264,102262097961003),(1266,15200680128819680215100),(1267,869297544030847121),(1268,864774698855833633),(1269,981883686357368922),(1270,16644751472),(1271,16912326734),(1274,1117010364996378671),(1275,7895891089862395871265),(1278,9298122867041077305433),(1280,1121502421430018193),(1282,702645111263707169),(1284,702645112270495777),(1285,1089975026156241062),(1287,6789212565475876470904),(1289,8043649714780571410522),(1290,16643940464),(1291,616567590367927598109582213271),(1293,130304007536784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111415b847911c9 0xf7c2618549047e 0xc1a183db0cbb 0x16c21a1c10d0a42) (w 0x115426b8705136e 0x13343ba848b087a 0x68c13381ef0992 0x10740f787748cf7)) (q (w 0x26f436d86910346 0x7bc3be88dc883b 0x16ac26b848b0992 0xc38e84a30a62) (w 0x135c18088c88ed7 0x128c2d687bd0e0a 0x19ec29885330a6a 0x19ee001876b0346))) (q (q (w 0x19ec34e846f0d35 0xdba20ec003083a 0x11940cf867b858a 0x15ac2c887ed07f2) (w 0x1a5c22a82130602 0x189c348869d0d36 0x107411782310466 0x19ea0cfc4b10006)) (q (w 0x1fb41fc803702ba 0x84c180856b0b22 0x1a7434d869708aa 0x8c411986270d22) (w 0xd0c0cf415d845e 0x23ba0cfc10d0762 0x18ca109c4550f02 0x19443244231840e)))) (q (q (q (w 0x11e40f142338696 0x78e22282b70596 0xfbc157823f0986 0x223420685210466) (w 0xd0e086819f0226 0x464106870b0ba5 0x1c144af88db1046 0x16cc25187710e3a)) (q (w 0x15da20ec4d70b56 0x2a42ac85a30426 0x9e410680790142 0x2254245841d044e) (w 0xc2af83e705f2 0x6041d883630466 0xd0c1f58993020a 0x10320cfc10d033e))) (q (q (w 0x1524261823f03c6 0x4761ed83df023a 0x78e26284290901 0x84e105880d1181) (w 0xa08ec5210239 0x3ac46f82338346 0xd2c0f183588687 0x14e41a141e3867e)) (q (w 0xec445181cb0b6a 0x78c32e86950df6 0xd0e0cf86f7021a 0x156404184410c71) (w 0x173446d86690302 0x1f5c2d981a90ee2 0x1bd418081cb0df2 0x1b441d8834307d6))))) (q (q (q (q (w 0x67c34a822f0df6 0x72e44682ae8107 0x1bdc08e81e3117e 0xd0e0868083033e) (w 0x63410680a900f1 0x9ec13c863913d6 0x284c0c085591326 0x202446d80eb06c6)) (q (w 0x20c1d886f908aa 0x1bd418083eb021a 0x67c37d86d10686 0xc8c4b180028107) (w 0xbbc04d872305b6 0x1b8438082110762 0x19bc2a4410d8106 0x20c38d810d031b))) (q (q (w 0x1e0c0548756821b 0x4341f581810ab2 0x72a086c0830d46 0x161c228840f0c92) (w 0x17844b182db0ac6 0xec445f82ef0e46 0xc38086e10e36 0x474009419f8422)) (q (w 0x4360868083033e 0x176c08080fb0bfd 0x6042ac87830a32 0xb6c19a856b11b6) (w 0x4341f5870d0e46 0x1b8439487010762 0x4363a280838106 0xd141cb810107d5)))) (q (q (q (w 0x476041810d054a 0x17ac26c80fd0769 0x1c1a0c0c6d30d22 0x11bc382405980b2) (w 0x27944f4419f8e0e 0x5d623681750946 0x1a6c0d180fd0a89 0x5d438e85f70602)) (q (w 0x1bd20aec15d033e 0x57400141758672 0x12c41c2818102ea 0x20c1b083b1023a) (w 0xc0c4c2415d821a 0x67c11382790416 0x4c4c980030da6 0xfac37a83b1020a))) (q (q (w 0xd14246839682eb 0x20c086815d054a 0x280408c89648303 0x17ac10480fb0b92) (w 0x17a0cfc993020a 0x89c4c141cb878e 0x15ac2ea84a3078e 0x1752104c3fb009e)) (q (w 0xc10480fb0396 0x264c08285f90e3a 0x82622a84568397 0x82444f89930801) (w 0xc041fc856b0b6e 0xec40cf81cb0006 0xfac1b082f905e2 0xe140ba834507ce)))))) (q (q (q (q (q (w 0x1ef42d682ea833f 0xc041fc856f0ada 0x1be41d881050df6 0x5d40c0819f0da2) (w 0x20c08683eb06c2 0xb6c424415d82ba 0x606050875682eb 0xfec2b5877b0bc2)) (q (w 0xd841c285ff01fa 0x1c34351811d0762 0x476041810d02ba 0x3943bd80a10bc1) (w 0x1ca418083f90ad6 0xd8437083b1020a 0x4341f5870d023a 0x190a041c08302ba))) (q (q (w 0x8b407781f702e6 0x252c30685eb0db2 0xb7a086c6910dbe 0x1e1a08ec38d058e) (w 0x8441f0878b0cde 0x15944cb415d8106 0x13bc10c83130a56 0x1b64086822d02e6)) (q (w 0x1b44348894b0c1a 0x85a086c0030da6 0x1cec34b8613045a 0xe743bd85650ad6) (w 0xd6c18987570142 0x8b4191419f8126 0x25bc0b981cb814a 0x118a106c7050c26)))) (q (q (q (w 0x187430c827b88ea 0xb7e106844f0eee 0x1a6c30382fb0d39 0x42422e82df0d2e) (w 0x4340cf80030f62 0xc041198776833f 0x1a5430886f50df6 0x4363be810d033e)) (q (w 0x67e36889970c19 0x4360ae83b10219 0xb7e36b866f0a95 0x23fc0fb81010be9) (w 0x16e438187190d32 0xd7400182b70a96 0xf941f183b10126 0x4340ae82df0efa))) (q (q (w 0xa8c05b41018106 0x43604a82b8816f 0x1e1a0aec1a304cd 0x131429082b9888a) (w 0x24c47042df8926 0x404175c493098a 0x11f434b41018106 0x4c08042ef8966)) (q (w 0xbe4249889485f3 0x1e1a080c0830202 0x83434b42f986f6 0xc0e4e58690841b) (w 0x8361d8820d0005 0x83419cc78b05f1 0x83610880830202 0xd0e1fd8771042d))))) (q (q (q (q (w 0x252c3068303045a 0x60447743038d22 0x1c740d1854e8303 0x6021a5c69b0c2e) (w 0x6061fd856b0ef6 0x6021b1c74f0d39 0xc1a5808711da 0xec410680870606)) (q (w 0xd1405b839706c2 0x40410880830672 0x1bec119843e810f 0x21c34a86f50c22) (w 0x20c10883b10672 0x4c065810106c2 0xc8c0b98002810f 0x1c14309896f014a))) (q (q (w 0x252c10c40cb86fa 0x15d42b584f70946 0xc044f4418182e6 0x28140c083fa841b) (w 0x2940e843038db2 0x6062b581810c2e 0xfec1fc83011411 0x32c00181810606)) (q (w 0x89c1c283610762 0x20c24983450e7e 0x32e080808706fa 0x1a543a082330df5) (w 0x1cfc11383610762 0x3c40418493068a 0x1bd41c285ef0c22 0x404043837d0196)))) (q (q (q (w 0x27ac105899881e3 0x32c07889df049e 0x4041be83450e7e 0x32e04180870926) (w 0xe6c34c83f50acd 0x7bc16d822704a2 0x1c3c2fa879b0626 0x1bdc36b86230f52)) (q (w 0xec4065854b0e06 0xe041c2837d0106 0xd3c20b8101010e 0x222c20781748107) (w 0x13e42d583130b6e 0x19cc342823b0b4a 0x19e4341868b0c0a 0x32e2ac8436810f))) (q (q (w 0x1d141d88083010e 0xdd4419408787d6 0xfac043833f0c92 0x22fc4c380c8810f) (w 0x10b42da853907d6 0x1a5438086110476 0x17ba064c6fb0762 0xfac06480ef1176)) (q (w 0x4c04386950c22 0xd6421982c8810f 0x3c618285a08193 0x181433986850b82) (w 0x40633c86830d16 0x4020c0c9b30e95 0xdf40888559086e 0xfac04380830762))))))) (q (q (q (q (q (q (w 0x7463bc89868203 0x4020f1c37d03c5 0x78c1f788a3111a 0x21e1f5808706fa) (w 0x2560aa80951031 0x19401a80af025d 0x2ac3e340af929a 0x134c0d3812a8203)) (q (w 0x1ef42c385ab02ea 0xe6c11c85630ef6 0x4ae22a82db09f2 0xf6c1ef893d047d) (w 0x16ac25e8036834f 0x16242db87710b22 0x5d201bc30108aa 0x69c33f803709a2))) (q (q (w 0x1a14344812b0626 0x19e4341868b0ce6 0x63201bc3b10d02 0x2ba095c41f127a) (w 0x63604a882f09b6 0x344072412b8256 0x11fc3ad81a7819e 0x20c04380370192)) (q (w 0xd1408083968193 0xdc09582a50192 0x177a064c083010e 0x3240c641018a32) (w 0xde0438083006e 0x152422282b711c9 0x130c11f852108f2 0x3261ed83df06fa)))) (q (q (q (w 0x79a095c7cd0fcd 0x6360de895502a6 0x16441d283850669 0xc0422a87ed0ae2) (w 0x19fc00182db0346 0x1a0c34586730d0a 0x7443f341e38cf2 0x2be04a80ae83a3)) (q (w 0x2ba105c0ab0a25 0xdc06481e3034e 0xde04380830762 0x19f4057c095086d) (w 0x4c01bc083006e 0x215408c8878834f 0x264c0e2827902ce 0x28043b04105820a))) (q (q (w 0x89c12687d710aa 0xc040018993020a 0x1a0c34586850cfe 0x3241d8850b0cf2) (w 0x21c0418037034e 0x21e47f8002806f 0xf942a5837709d1 0xc3c088840c8193)) (q (w 0x4661be82de820b 0x6020b3c4611259 0x7dc11f80030626 0x19cc16d859d0bc6) (w 0x1a1433c86830d12 0x604340811c8303 0xf741ec83390f0e 0x222208ec6810762))))) (q (q (q (q (w 0xe6c1a282b10626 0x1edc3bd83350e6a 0xec434288db0ad6 0x19fc07b867905b6) (w 0x181408e80b70ce6 0x20c341867d006e 0xadc46883a4816f 0xc0419a856b07fa)) (q (w 0xe940fb8086823b 0x1a1408e83830bc6 0xb6c33f86730d12 0x2dc1f0854b0d06) (w 0xec4340867d0cf2 0x21e05780370106 0xd603280351299 0x12da043c013010d))) (q (q (w 0x1cfc3428575044e 0xbac1b0834507f6 0x21c24983b10006 0x19fc30280f7006e) (w 0x21c08c80830ce6 0x21c24980c9006e 0x2be0418681006e 0x90c123818d08c1)) (q (w 0x20a404a8133006a 0x2de24988570656 0x19fc064c04b0005 0x1a04057889505f2) (w 0xdc0438493016e 0xa3441c40378106 0xdc33b828f010f 0x25c433640378106)))) (q (q (q (w 0x2be0dc8a0e8107 0x9f205bc0a50645 0x60c1b741198226 0x231a08ec46b08d2) (w 0x132426281ef087a 0x6364c380028303 0x36c13e818b0e91 0x69e10181210632)) (q (w 0x9c413782410295 0x1d5404141b98406 0x8640b9871e838b 0x19b44c385310a4a) (w 0x2f40778687013a 0x1464416861b0142 0x23c04485690e4a 0x10ea0f1c0810bf6))) (q (q (w 0x86622388f1057a 0xc0e281e312e1 0x2444186881283c7 0x76c125823990ca) (w 0x20b40d388170062 0x36c13e81b90a32 0x78c34f81130406 0x23c04480810ad2)) (q (w 0x69e3628717038a 0x69c11480930389 0x12c0d1869e834f 0x11a20dcc1a70e12) (w 0x15ac2c883fd05d2 0x202c23341c5860e 0x7c40f981370306 0x1d2c4c3854303de)))))) (q (q (q (q (q (w 0x1c542988591038a 0x12c34f864b0d86 0x1c220e2c1a70e12 0x78e34f81a70192) (w 0x1c2407e80810bf5 0xf020f8c1e3034e 0x8fe0e481f30306 0x1ef4136826b0faa)) (q (w 0x15d42b785390a36 0x1c940dc830107fe 0x24c37788fb0dba 0x1c540b880810bf6) (w 0x78c0d387090c96 0x9aa125c1f10cda 0x14e428d826d047e 0x93618086dc847f))) (q (q (w 0x9460d3870907fe 0x53c02a84fd0a19 0x65c05a87d50032 0x9b40f9851b047e) (w 0x2f411140198a72 0x15611381e3013a 0xa5c013803d00ad 0x9e16b830b06de)) (q (w 0x36406a81dd0a75 0x175c081803f00f2 0x15406380a9004e 0x640bf813709f6) (w 0x7bc0e481f3044e 0x13fc3de826d04d6 0x9442ba856f0a72 0x1c2432587150372)))) (q (q (q (w 0x92c0f8866d03c6 0x15a401585fb0452 0x23ec2558089011e 0x2040d380930dde) (w 0x55c0cb40198e4a 0xdcc1b6829a804f 0x5cc46f841a8057 0x1cb413984de807b)) (q (w 0x69c108802f08aa 0x1904229866d0372 0x7e404b803d0d0e 0x12bc2c68523069e) (w 0x140415f82970a22 0xf0408e84eb09e2 0x7240af82270306 0x9b4135846903de))) (q (q (w 0x15bc29c851b0f7a 0x7341ff843d0aea 0x69c384864b0e2a 0x1c940dc801903c6) (w 0xdba017c72b0cda 0x9c1e0403d82be 0x1c24126802e807f 0x118a017c725034e)) (q (w 0x69c384802f049a 0xbe336872503c6 0x69c384824d08e9 0xbc392866d03c6) (w 0x15c417382b480ab 0xac0e283c50f6e 0x186c2fd837106da 0x150407381030212))))) (q (q (q (q (w 0x1b0c38a834f0a0e 0xd84041801903c6 0x19b40dc80550e56 0x69c3848301005e) (w 0x214447d402b8e4a 0x640d3802b0dde 0xae36e802f0106 0x1db4053807f0ad1)) (q (w 0x17ec30d85d70882 0xac07e80f701fe 0x69c38481e30032 0xae07588988033) (w 0x892017c0c10759 0x86202ac1bb00da 0xf3c3a9405782a6 0x444467840a80f3))) (q (q (w 0x25e0fe84708107 0x2761f0811b0811 0x2d6088810505e5 0xfda06ac2890d55) (w 0x68c46340d9817a 0x4de123831a823b 0x1b8a0abc4ab0e41 0x12b4362415f89ce)) (q (w 0x166c307417f8d56 0x14641f4876e8307 0x16ec3b741a780fe 0x1fe372883500fe) (w 0x20b401888170471 0x24743c2876f03b6 0x1d8c45c80db0406 0x7d406486e50026)))) (q (q (q (w 0x3ac37486ab00d6 0xc6413a863680d7 0x1ae075806b13ce 0x3bc07b807f0bd9) (w 0x1fe035869300a2 0x183c035859b00a1 0x69c2f640c980fe 0x183c06486e501fa)) (q (w 0x1ac028869300fe 0x3ac276858280d7 0x27dc2e580f50c1e 0x27dc3a8806b0dca) (w 0x1fe03580eb0dca 0x326075800502ed 0x17b407683090c1d 0x1fc03585cb00f6))) (q (q (w 0x7fc13e81690192 0x1d8c2f6407b81d6 0x1ec4c8860f01da 0x1ee03f806b0b96) (w 0x3ac03d80db0025 0x1a4c079818280f7 0x172c03f807b00a2 0x754493406b80d6)) (q (w 0x5040a281ae80f7 0x32646c879e80ff 0x22da079c3b9073d 0x3ca0bbc145093e) (w 0xefc30b40f3814a 0x24c3cb41838e46 0x6be0d18196834f 0x80c06d814b04f9)))))))) (q (q (q (q (q (q (q (w 0xa1c22586ba8297 0x13cc3ea41b98506 0x1b6036809e838b 0x18a04fc1c5130d) (w 0x14ea031c1bd0376 0x12b400c41c5859a 0x18e047806283bb 0x2514198833d0991)) (q (w 0x7c60d187ec83c7 0x1524455811b091d 0x4de1ee813683e7 0x7420cec19d0e0d) (w 0x1a4c379860f0476 0x16a20fac6ed0dd6 0x2f40f081b70132 0x18c002805700c6))) (q (q (w 0x15e04981bd0826 0x1f040ee806b03e9 0x16a40bc80b31082 0x24c002821901b2) (w 0x79403180570826 0x132a02bc1bd036e 0x109415684210726 0x24c0f08057054e)) (q (w 0x6f40ee40578102 0x172c027865e8133 0x15c41680990d9e 0x15e03180bd0126) (w 0x11143ef87ef0389 0x86406c837903c6 0x7840db81bb0f52 0x204008800503ca)))) (q (q (q (w 0x15c0de80930826 0xd04199405780c6 0x1ca40d186a280c7 0x2ce42186968133) (w 0x5e622789290e0d 0x3320dbc8ff0dd9 0x25aa066c63d0096 0x6ee25882030efe)) (q (w 0x24ea0e2c5211329 0x1f4437341e3840a 0x9040a541f582c6 0x44c399414b81b6) (w 0x250a0fcc27d0c42 0x7fe18c827d0316 0x6ac06d80af1415 0x12c4310810f035a))) (q (q (w 0x2ba0d6c25d0406 0x36c13e8a0b0316 0x97410184b10632 0x6b60d68012815f) (w 0xc6418e837f141d 0x58445e42198242 0x8fe089823984fa 0xc02581130da5)) (q (w 0x84c50b81ea8497 0x22f411c8a0b02d6 0x4c101824b01b6 0x84c10181188427) (w 0xc02586d30026 0x46411f825c8233 0x12c36980130406 0xdf44bf41198006))))) (q (q (q (q (w 0x1ec44a842b10ee 0xc640c5896503b6 0x48406d827d015e 0xc02586d30232) (w 0x36a08cc0130406 0x80c3d4837f03fe 0x93c0d5887083ff 0x7ec10a82788357)) (q (w 0xc02586d283f7 0x8e602b81ea8427 0x52a11fc20304ba 0x46410980130226) (w 0x3ec16a80e68233 0x3ee07580050b86 0x8601180211031 0x84e02a818700d9))) (q (q (w 0x61c0fa84610f45 0x7540b181bd103a 0x4bc099808683eb 0x1b64a6806d010f) (w 0x3402a821302f5 0x7b40fa806480ab 0x1222097c1bd03d2 0x1540f6812f086a)) (q (w 0x10d40f64055837a 0x5540f64133837a 0x4bc02a89c7037a 0x4cc41c828d03da) (w 0x24c4cf4133837a 0x104405e80c1011e 0x4640a28247048a 0x20020f6c055037a)))) (q (q (q (w 0x24c0f6896503c6 0x78e0de813307da 0x78c01a808f00d9 0x8e40f341338266) (w 0x30e00680c283c7 0x7b60a8820503c5 0x110a0fac3750a8d 0x124c2404213817a)) (q (w 0x92e15486548473 0xeca09cc3cd0271 0x121c16a424d814e 0x1b601a806c84a3) (w 0x10da137c2890cc1 0xefc3ec4271800a 0x2be0a580ae84e7 0x7e2110c0bd0441))) (q (q (w 0xd5c43541f98332 0x54c10281eb0876 0x7fc0574275888e 0x91c1218460815f) (w 0x138417b88a483ff 0x111c22281ff055e 0x7fc27042798926 0xa5e05286128513)) (q (w 0x108c38b803709b9 0x25b410e429b884a 0x8760098203088e 0x8740ddc1bb0025) (w 0x13c08985ce854b 0x4c08c81ab0006 0x9dc50d88a48553 0x4fc12781ab00de)))))) (q (q (q (q (q (w 0x4c11f8203028a 0x6542bf892280df 0x1dfc0ee86ab01ca 0xdf416884cf0962) (w 0x10ac43b88bd070e 0x76c44a807b03f6 0x80c13e818b0376 0x9d20c5c01301b6)) (q (w 0x9740b584c708f6 0x80c13e8161047a 0x5ae08980130316 0x138c201842f0999) (w 0x9040b081211436 0x4c10181e30296 0x2bc45e412182d6 0x4c10181550226))) (q (q (w 0x2be0b58121043a 0x97403782190361 0x4c10184b1015e 0x1be0b58121043a) (w 0x242c475824f0549 0x80c0b5806f10e2 0x12c3df406f8026 0x80c037827d0006)) (q (w 0x612057c1190026 0x36a087c37f021e 0x43c0dd824f0552 0x4c10e80030096) (w 0x12c43bf80d881b7 0x2bc10181e302c2 0x55406680db0026 0x1bc2de89d90c5e)))) (q (q (q (w 0x78c0b084b10efe 0x90405780130406 0x80c33340af81b6 0xc02586b30026) (w 0xd7c49840cd80de 0x7940df81d30862 0x2bc03780030096 0x1914009820300ee)) (q (w 0x12c06681550c7a 0x1bc00982030006 0x4c11f81ac80ef 0x36e3d98118819b) (w 0x1bc001804b019a 0xc02580da819b 0x11cc0da40db80de 0x1f9c26a80a30792))) (q (q (w 0x16b43e182e10eb2 0x28e11a85270b0a 0x28c28b81f9032d 0x184c02c870502e6) (w 0x1dfc33f80db0492 0x1400982030962 0x54c0a68077001a 0xc025870d0e0e)) (q (w 0x166057806f019a 0xc025810b0295 0x4e02c801300de 0x12e2f181f70d11) (w 0x170c2ed85450b99 0x6442d440598b82 0x1be3da834910fe 0x1de1a4819110fd))))) (q (q (q (q (w 0x1662e7844f00b1 0x26c302823b0d15 0x28e24d88f28137 0x1992057c1031171) (w 0x2ec31440cd922e 0x3ec06640db817e 0x170c07a860701d6 0x43409d40cd8d2e)) (q (w 0x146009805081eb 0x3ee1fd820d07f1 0x42e34e83010d21 0x2532012c1df0049) (w 0x7ca086c03502f6 0x24d2087c9a7061e 0x26e4133411382e2 0x16d42d885390f7a))) (q (q (w 0x27441287f88233 0x12b4374409d87c2 0x1a3c34c87868243 0x185430587868297) (w 0x124c41b416187c2 0x5ee256805082d7 0x616306822d0d21 0x1b220c5c1730db1)) (q (w 0x9409d41918956 0xa7416582c7059e 0x101c20481110622 0x940bf87fe804b) (w 0x4fc03182dd01b2 0x18bc41e8137028e 0x138c0c4821f00ae 0x1ffc07a4025848e)))) (q (q (q (w 0x1e3c06280790092 0x4dc0a3849d004a 0x624111862f107a 0x11a2012c24709c6) (w 0x9411440498346 0x15c06f855480af 0x51401283d50812 0x138c0c48223107a)) (q (w 0x1fec3004025848e 0x1a9c3c3897d00af 0xf3c09b81470dba 0x11dc089822280c7) (w 0x16dc477839b0142 0x1d2c16d85310ef6 0x1a4c37686eb0cbe 0x13340f781dd00d6))) (q (q (w 0x51419787ff088a 0xf641d88247026e 0x51c3c3801300c6 0x72401e4079804a) (w 0x12a43a5818d08ce 0x159c2b185390f7a 0x1bac32f81a311de 0x18d403586930dda)) (q (w 0x114c05084ad0026 0x1e43af84df0446 0x18c1d8824702fa 0x940a38787057e) (w 0x941e7815f0032 0x15c3c3406382fe 0x4dc0a3806308b6 0x219a012c025079e))))))) (q (q (q (q (q (q (w 0x22944a88803010a 0xd402a8189010e 0x4c1238025129a 0x15e10381d8804b) (w 0x18e30e81030bb1 0x5ac29081d502cd 0x179203cc3490f3e 0x2162ee85f101ee)) (q (w 0x1ff2043c0ef0c25 0x1dc03c40c58a92 0x1e7c3ff853a80f3 0x77206fc4930192) (w 0x68c0e640f5905e 0x1d4038812e8227 0x1c60de88390c9a 0x4de29081650819))) (q (q (w 0x26a09fc0fd04a1 0x1d1a0afc227006a 0x26ba0b2c74b0ee6 0x5ae34487210fba) (w 0x14bc2d1802d0c51 0x5fe3c185770ab6 0x23f20c4c107122d 0x233c04e80dd008e)) (q (w 0x11e1f0840b1156 0x1d5a04ec20703d1 0xeb206ec01310be 0x2943034197879e) (w 0x14e4132818c8357 0x12d426a85b50232 0x1e415c87ba8233 0x22e448b8100835b)))) (q (q (q (w 0x12cc131808501d6 0x1ed4213896c810b 0x1d9c00c41018032 0x6d604285e48363) (w 0x620ddc6570ce5 0x125c00c41bf864e 0x74e2428018839b 0x620ecc46d0665)) (q (w 0x126400c41db8926 0x77e192801883bb 0x620f2c32d0031 0x125400c41bd837a) (w 0x7de23687ae83e7 0x620fcc8390031 0x206400c41fb90fe 0x83644380188407))) (q (q (w 0x6210cc8910031 0x204400c421d8496 0x88e3248018843f 0x233211ac7310031) (w 0x11400c423b88da 0x8f623688b4808b 0x6211fc8290031 0x1ed400c4241894a)) (q (w 0x9264a48018848f 0x62125c65b0031 0x20bc00c424f92a2 0x9763c4801884a3) (w 0x62131c8a50031 0x215c00c426586d6 0x9d64b6801884cf 0x6213bc6030031))))) (q (q (q (q (w 0x70400c427d9302 0xa761a480188383 0x8a2152c9b50031 0x71c00c422988da) (w 0xaa61908018838f 0x62110c46d0441 0x25400c4037806e 0xd601a8018812b)) (q (w 0x62158c46d1355 0x11b428e42b5903a 0xaf637880188573 0x6211cc2390031) (w 0x32400c42bf8f76 0x19603280188193 0x62099c1330031 0xcec00c427984f2))) (q (q (w 0x4be0978018858f 0xa62036c06d0031 0x15400c429988da 0xb263d2801880ab) (w 0x62010c0210031 0x59c00c407780ee 0x28e051801882cf 0x62037c06f0031)) (q (w 0x57c00c410d821a 0x37e06f801882bf 0x6203cc0790031 0x6b400c407180e2) (w 0x6b61b186848033 0x762166c0fd0711 0x9cc30341d98f42 0x952167c69b0d22)))) (q (q (q (w 0x3f4042425588be 0xb4642e8973010b 0x1a216ac3010f71 0x164a034c2af05ea) (w 0x2b428242d7815a 0x58427242df820e 0x182c07785e882c3 0x6ac34a42e78d1e)) (q (w 0xa5e14b86f48357 0xba630e80a50dfd 0x18a2175c4ad00d5 0xb340718519115e) (w 0xf8407581b50d2e 0x22c04840e385d6 0x22c3e7866a8117 0x38c07e80eb1132))) (q (q (w 0xf841758013036a 0x21e07e80868117 0x6d4043891b0d2d 0x1ffc3fd8228810f) (w 0x52c07685c3020a 0xb9c34c86070bca 0x246045808707ba 0x38e2fa80ef0c29)) (q (w 0x13402d803101c9 0x2d416988cf01d6 0x163c04382e701c6 0xf7404880e30f0e) (w 0x22c173808707b2 0x68c37e404d8026 0x3fc314408b930e 0x1b4a048c0170c7a)))))) (q (q (q (q (q (w 0x1fc435140e391ea 0x14643c6414b8136 0xb3640b878c836b 0x109420f84a904a1) (w 0x1c640fa852085d7 0x9442cf82ab05d6 0x5240a18425083e 0x58438d42eb828e)) (q (w 0xa9c113822f045a 0x1120b0c423084a 0xab4212841f0242 0x115408c81348243) (w 0x12a414d86530e1e 0x1ad431f81170e32 0x50c42e868102c2 0x1c4c17581470292))) (q (q (w 0x1c4c11980030242 0x51c0a4814310ba 0x4860d187128233 0x8ce113879b0e35) (w 0x46421284a90491 0x45e08b8719083e 0x18dc212841f01e9 0x50c0a48147022e)) (q (w 0x50c08b859e81eb 0x1c3a08bc1470292 0x14940d9800305c2 0x1a040b0826b0a62) (w 0x51c08b82c910ba 0x3d60a180f50292 0x217407a81210005 0x3d60a381490286)))) (q (q (q (w 0xa9c15088b90599 0x46435c82ad0556 0x11207ac0f501d6 0x95c06783d70eae) (w 0x107c0a484dd0f36 0x108c1568147084a 0xb442cb85d0808b 0x5240a1885d01fe)) (q (w 0x33e07a8703028e 0x23fa08bc3b111b5 0x81c0f786d7009a 0x217425487190efe) (w 0x1c0c0a381490286 0xc1d8871301ea 0x6d2022c793008a 0x18542e889171172))) (q (q (w 0xb407580f701fe 0x114329870f0006 0xab415582a70d02 0x217435c86b5082a) (w 0x1c0c0a381490286 0x1d92022c71301ea 0x7c4119404d840e 0x15bc29c87bd130e)) (q (w 0x14841b087470aea 0x1b5c180870f019e 0x12a425687190dd2 0x1c0c212841f04a2) (w 0x50c42e804501ea 0xc38981470292 0x28433140458026 0x3d62df83fc819f))))) (q (q (q (q (w 0x26e0a5809b0ce5 0x1a7433987690d45 0x3fe30386970d36 0x1e1a08cc045055d) (w 0x1141e94121808a 0x51e02287fa8287 0x3a0a4c0450ffd 0x114004400f808a)) (q (w 0x52e02283768013 0xd420b0c0450e6d 0x11446c41b5808a 0x92602288ce8467) (w 0x7a125c0450495 0x11413e401f808a 0x9f602282a484af 0x1fba14dc045134d))) (q (q (w 0x1142a442a5808a 0x2d602280b4854f 0x362041c0450105 0x11406440d9808a) (w 0xaae022857c8193 0x9e2156c0451281 0x1140b34279808a 0x1be022806e82cf)) (q (w 0x37a087c045021d 0x11406240df808a 0x11e0228046818b 0x1a200cc0450031) (w 0x11416f4069808a 0x3ac02f82ee808b 0x162c0d1853904da 0x63c0c984490e0e)))) (q (q (q (w 0x4c4aa86970006 0x58411982bd081e 0x13140f7814b068a 0x1c140ed86b304ea) (w 0xa7413182f708a6 0x46421382228297 0x19fc359814b088a 0x52e14e826305ee)) (q (w 0x5140fe801f03c5 0x3dc3db8880803f 0x1ac430487350602 0xa041d883cf07ae) (w 0x164c30441458506 0xbb20b0c0a1014a 0x6fc13f814701a6 0x14bc15283a6831f))) (q (q (w 0x63c11a8347056e 0x63e13f81bf022a 0x57c35f812b1091 0xec41e783d10d96) (w 0x4c34682870506 0x13c2e2412b8d76 0x9fc20386a50492 0x196409583a703be)) (q (w 0x1b2c07588de8257 0x1b1c29c80190812 0x5cc22884ab0b16 0x1a34143827f0506) (w 0x171a0afc6590026 0x19d40de81938182 0x4c34681a302be 0x1aec32c818f0d52))))))))) (q (q (q (q (q (q (q (q (w 0x182095c6bf0256 0x1b2c30486bf0d6e 0xa0c1d883cf07a2 0x1aec009868d050e) (w 0x6f4171819280c3 0x11540fd86ca82bf 0x6bc00087c508a6 0x5cc228858b0a36)) (q (w 0xa0c0d1815f0cea 0xa541488293050e 0x1aec32c80130d1a 0x1b1c0a486bf0d8e) (w 0x9fc030812b0956 0x7ea030c18f0d52 0x112c3658453028a 0x4c34682871092))) (q (q (w 0x1ac439a85510b0a 0x1aec140828300c2 0x1aa425586c70d4a 0x34c1d5412b8d7e) (w 0x1aec42486cb028a 0x15442c280130d1a 0x1843588735022a 0xa1c35f82810506)) (q (w 0x186352812b037e 0x3d2095c0c1025d 0x10da07ac2850506 0x12ac3548145812a) (w 0x1b2c1a982fc82bf 0xdf4437807905fe 0x1afc14382830502 0x1b2a0c7c061006e)))) (q (q (q (w 0x3d41b083b700f2 0x1ac418080850f72 0xa041188037031e 0x1ab4009868d0506) (w 0x1aec09981bd0d7e 0xd9c3dc40f580c2 0xa043588301010a 0x1afc009868d0506)) (q (w 0x28403240858bce 0x15940ae83a1044e 0x21242c585890a72 0x255404280250d96) (w 0x196412e81ef040e 0x3d43548071086a 0xa1414382830d76 0x18435680130d1a))) (q (q (w 0x80a032c1330d7e 0x57c36340f5886a 0x98c365406580ca 0x1aec0dc884908a6) (w 0x57e35f82870506 0x159c0d485390ce1 0x4441d086090b8a 0x1d5c07380a1020e)) (q (w 0x1a3414282830126 0x19433a86bf0026 0x2120c7c0610d5a 0x18243ab86a90eda) (w 0x15841d089970142 0xa0435887350aa2 0x19433a82850506 0x1afc35280610d5a))))) (q (q (q (q (w 0x1840b086ac810b 0x58604280650cea 0x6d4087825b02bd 0xc1436385c50222) (w 0x161c17e84ab05fe 0x5841d085630aa6 0xa04042818f0d52 0x4c142827f0506)) (q (w 0x1a9403086ad00ca 0xa641ae40618d7e 0x8f429787f30046 0x2b405580a9014e) (w 0x8e3ab809300c2 0x18401184ad0d51 0x18625680608047 0xa0416a83610195))) (q (q (w 0x632032c6bf0506 0x8b435f873511ae 0xa0435280650cea 0x3dc03086a90506) (w 0x4c34680230c12 0x18435440238d62 0x171408880e70126 0x19643528023009e)) (q (w 0x2bc28c86288047 0xb3c3f44061849a 0x6842ca406582e6 0x89c19184a10d2e) (w 0x1a84255805100ca 0xb6c0d5821103f6 0xe640b982cf0d46 0x12ac13186a080cb)))) (q (q (q (w 0xdc05b8693044e 0xb6c1cc80650762 0x5cc16786a30c0e 0x216041859480cb) (w 0xc4c1d881d303ba 0x129c1cf81b30d2e 0x13dc2b2821b01e6 0x114c22b858b0b12)) (q (w 0x181c16d868f00ca 0xb3c35183990356 0x7b4004406582e6 0x32e22382748013) (w 0x3ce04480a701d1 0xffa004c01f0011 0x56c06b401f86ce 0x14e427b826b04d2))) (q (q (w 0x1bb419482e481af 0x57e05d800d095a 0x2ec00681e505c9 0x67407d415f82be) (w 0xd941a141618e0e 0x1864342874d01ee 0x1c9c00981ad0d3a 0x6344338706831b)) (q (w 0x1cc050807d013a 0x57c00385af00ea 0xfea039c557014e 0x67403ec74d1412) (w 0x29c3ab418d8e0e 0x7bc2a6826c831f 0x12b42ba821f0a72 0x5e40c786ed003e)))))) (q (q (q (q (q (w 0x3ac08181070e0e 0x4c34e80730bf2 0x29e04480a701c2 0x3861238265041d) (w 0x63403e825f132d 0x1f630c86fb0e0e 0x40e36d834d0ba9 0x15943b8807d0eaa)) (q (w 0x1a740d680ef042e 0x1cc2fc80130112 0x29c30c80a50422 0x1a12039c15f0df6) (w 0x4ba03ec0730a5a 0x1a1405c8089095a 0x1ce03e86ed00e6 0x1f615583dd0815))) (q (q (w 0xb2053c0230269 0x16bc09740238046 0x182016c093012a 0x88401a40618026) (w 0x2560098130806b 0x1a1434581d10d05 0x5143ca41318ce6 0x1b40f441358d16)) (q (w 0xd720a2c1bd049e 0x8412880710982 0x2f405c87831376 0x84409a8203025e) (w 0x91405e841082bf 0x224047806d0f06 0x57a0c7c1bd0026 0x814329818f0256)))) (q (q (q (w 0x4ae108813503fa 0x5c400180990899 0x1e0c11380bd044a 0x9741278145029a) (w 0x1a8c0de812b043e 0x1e643c140998026 0x264075821f049e 0x166c07e870c8257)) (q (w 0x1f4404084110bfe 0x4c35181bd025e 0x1c32095c12b0132 0x3dc04785ff10ce) (w 0x2e430f878301de 0x26409580ab017a 0x1a6a04cc0130d46 0x12b43b740f7900a))) (q (q (w 0x724162803c8257 0x15ac135826d0e8e 0x73c0e9403d8a62 0x7d406a413583ae) (w 0x46206ac29f069e 0xa641af4119856e 0x3b4303415f86ba 0x1a6a076c58f0b86)) (q (w 0x5a4014418f80ca 0x9a014c05b00be 0x11140a1402782b6 0x9aa02fc079057e) (w 0xf5c30941438456 0x5a60cd80d682b7 0x1644180803d08d5 0x191a01ec5310286))))) (q (q (q (q (w 0x72a0a1c125035e 0x46c02341938772 0x56e1e7815a808f 0x1d020cdc25302cd) (w 0x6a61d883d7030a 0x114c471843d0115 0xa740fd8965044e 0xc0d181a900ee)) (q (w 0x76c02f82b306c2 0xd7418f81188353 0x6c397411986b6 0x169c37c401b8d12) (w 0x1aa0d5c7230c2e 0x46c087406b8efa 0x1a140b286788237 0x1f418681468367))) (q (q (w 0x50a03ec111016a 0x21442e04127824e 0x1dc408b81fa8287 0x261c04f853708a6) (w 0xec42298570822f 0x45c113829d04c6 0x17e40778618822f 0x6e6256806a828f)) (q (w 0x23b207bc01301ed 0x3ac45c863d0112 0x35e06b85748397 0x21a0b4c1690ae9) (w 0x33403081cf8e72 0x3ac0e740cd81d6 0x15e4430807883a3 0x74e0bf863c80f3)))) (q (q (q (w 0xe4415982550335 0x81c0ed827d0192 0x4c0e986248193 0x113416180008337) (w 0x5cc04583bd0776 0x185c22a87e703e2 0x60d1861f0c22 0x101426b831500cd)) (q (w 0x19e37c81ab0306 0x72c073813f1151 0x31c48b88990122 0x22e45c81d1019a) (w 0x1d5a048c2070921 0x1842ca40c781b6 0x1a5417d8607019b 0x1a44339869b018e))) (q (q (w 0x1842e140c78026 0x31a09fc0ff009e 0x1452063c0030476 0x62c33c41838476) (w 0x8f421c815e8317 0x61433141ab8126 0x4c33c894b0316 0xd6c1b081648397)) (q (w 0x24c2ae807503de 0x6ac07981cb0eae 0x67c33c41ab8346 0x1dc41ad88db0626) (w 0x14c429b83610ef6 0x1f0404d89870e82 0x6aa0cfc1a30026 0x5ec00180c70306))))))) (q (q (q (q (q (q (w 0x1720c1ca15018f 0x284018821709ea 0x12fc3ab83630e9a 0x24c34e81990fca) (w 0x15941b882d880bb 0x28410b854f00a6 0x1d5c1b186190e9a 0x7402e883b097e)) (q (w 0x57c218804d0bf2 0x23542bb85150df6 0xc049823d0476 0x4c34e87110c8e) (w 0x31c36d80730d0a 0x1d5a00ec17b0306 0x5cc382404d8e7a 0x184c14b822d0cc6))) (q (q (w 0x14c25f898480a7 0x19fc11d804d00a7 0x1c1c00986970346 0x760bd8003003a) (w 0x6fc12b811501a5 0x1840328695009b 0x24c34d804f0b86 0x4c02ec6730d22)) (q (w 0x6140678256818f 0x9ec0bc84bf0396 0x4c33c86df0316 0xc06380930346) (w 0x56408e40cf803a 0x1d0c0a781af004e 0x14fc4ee803d0a1e 0xc0413d86890c9e)))) (q (q (q (w 0x7406381a3019e 0x132013c34f0006 0x334032404d8126 0x28c159816680cb) (w 0x8c37081db00ee 0x19e436a86d90396 0x13c02c40a38346 0x28c08b819f097e)) (q (w 0x68c049804d006e 0xc0098027018e 0x36c0744027803a 0x9c1e58050806f) (w 0x116407440c78026 0x15d427b803702aa 0x1a3c02f83610e8e 0xc00e80f7027e))) (q (q (w 0x4c08586910ce6 0x1943394037818e 0x19634d80130d22 0x3360098003003a) (w 0x1d7c02083a30075 0x238c0f081670362 0x2424222884501be 0x76c02f824b0566)) (q (w 0x13c2e1806101fe 0x224040862901b6 0x33434a8037011e 0x1a3c348810b018e) (w 0x9c001801d0026 0x12c0278142806f 0x200434480430366 0xee0018027006e))))) (q (q (q (q (w 0x3a403180a10975 0xf4292804f01ce 0x68c255864f13ba 0x9c01b880100a2) (w 0x55a01dc03b0006 0x724115803f02e6 0x14e428d8987024e 0x44c02585750832)) (q (w 0x2041b481650e8e 0x14440083010076 0xc01b81a3004e 0xfec0f7886c8077) (w 0x3241d8853b01c6 0x76c0d481cb0146 0x1a9c36c80230dc2 0x7400986790daa))) (q (q (w 0xc01b81a3004e 0x1db42f1403d8076 0x26c00f867d015a 0x15c404f8771076e) (w 0x1a0c0f884550b32 0x45c18080130d16 0x27c4ac85fe803f 0x2b40cd809b00ae)) (q (w 0xd9c07480bb017e 0xec01e81170026 0xc0138051006e 0x258c0d7403f803a) (w 0x14e428d814d11be 0x1d1c0f7857503d6 0x68c01f804182ca 0xec01e801f022e)))) (q (q (q (w 0xc0138051006e 0x17cc011403f803a 0x8e1b389fd11f2 0x237c4df85190135) (w 0x1d1c2ba8539130e 0x224040817f0046 0x45c0d18013011e 0xdc01d803d003e)) (q (w 0x74001802700a2 0x39c08480588087 0x68c0098023009e 0xec01e801f022e) (w 0xc0138051006e 0x104021803f003a 0xf408b801f0086 0x14401b81a30076))) (q (q (w 0x7e00e8003004e 0x64c30c84bf1075 0x1bec38e89e105b6 0x1a14009869d009a) (w 0x744f680238db6 0x40a013c003003e 0xd8c3214037803e 0x3a405781ef0142)) (q (w 0x2784284857708e2 0x1a14009869d0d82 0xdc001801f00e6 0x186405783f28077) (w 0x1c744f082db0326 0x1a7401b803b0df6 0x1b6c03986850026 0x35a01bc003003e)))))) (q (q (q (q (q (w 0xec44e4816102fa 0x2424222884511c6 0x76c02f824b0566 0x1a14009869d0e22) (w 0x8c4f080810db6 0x7400186c1004e 0xdc0478577017e 0x212a013c01f00e6)) (q (w 0x9c394853d02d2 0x1a7438883630c32 0x2040ce86850026 0x74011803713c2) (w 0x64a011c003003e 0x186401186fb05b6 0x1c744f0883b0a32 0xc01b808f0aee))) (q (q (w 0x1a7434280730db6 0x14a00fc013003e 0x1e5c38381a3009a 0x19fc00986970006) (w 0xa72011c01d003e 0x8bc116870d02b6 0x1f241044027844e 0x79a01bc1a311be)) (q (w 0x7bc0a685250a06 0x261c053844d0a62 0x1c3201dc1730346 0x89c11780270296) (w 0xc01187050076 0x19fc31d86970e0e 0x76009801d003e 0xa8440b88b90129)))) (q (q (q (w 0x8b44e1401f8222 0x9e00985948047 0x18400f818f0d29 0xfe0328694807b) (w 0x1a84255805d00a1 0x106001801303ee 0x7c25f801b0c39 0x14943bd85ad034a)) (q (w 0x1cbc46f85310a66 0x12a434482290346 0x6c03e81a48037 0x21e200dc4a90452) (w 0x2672021c79d0342 0x1e54113822d008e 0x193c39080370076 0x144400898b0956))) (q (q (w 0x6c021801f0342 0xde00e80030082 0x68c01d81250899 0x227c011804782e6) (w 0x24c4cd81a30396 0x4a4011c01d009a 0x10400d8043006e 0x20ea00dc003003a)) (q (w 0xc00d89ed0342 0xa7404d401b803a 0x26c0908013044e 0xa9420440378026) (w 0x462020c111020a 0xd1c04988830272 0x12b4028837d0ab2 0x4da021c01d0036))))) (q (q (q (q (w 0x1441be81110126 0x12e00e801b095a 0x76400680750fd5 0x10c025809305ba) (w 0x7400d84ad00a2 0xe2c15280828087 0x602020c041070e 0x6ec0f982ff0346)) (q (w 0x4c00c81c5081a 0x10408d80030222 0x12e00e80430036 0x401d80670e45) (w 0x1dec2d687bd024e 0x14cc29a87430a4a 0x4c40dd89870a62 0x20c01b83b10242))) (q (q (w 0xdf41c3838b00a2 0x46c00180410096 0x7400d84b10026 0x11c160404b8086) (w 0x26c026c02710f2 0x6c00180450032 0x12c0098043003a 0xe2c01b804c80a7)) (q (w 0x6c022800300a6 0xde0258043003a 0x27bc4df822f09ad 0x16b43de88790092) (w 0x122c3a585330a6a 0x111416584c503de 0x102417f83b1054e 0x6401381070536)))) (q (q (q (w 0x7400d80430006 0x19c02840458096 0x26fc01d80230002 0x16b43de812710f2) (w 0x14d43a185250ef6 0x72c4c385310a66 0x6401380450136 0xc009845d0962)) (q (w 0x12c02180370036 0x4c01f4023803a 0xacc10a8166807f 0x48403b829d086a) (w 0xea022c2bd03b6 0x18c436c86e1045e 0x263443c40498cf2 0x4ec292808f02aa))) (q (q (w 0x1d2c11382590a62 0x71c04b81ef1196 0xbd403480a10152 0x3cc08382a7018a) (w 0x19c000404d8026 0x49c43c89bf0076 0x14943bd85ad0f7a 0x14c429985350e86)) (q (w 0x124026809b130e 0x524028803f008a 0xdf41c3838b071e 0x12c01b80030046) (w 0x12c400e80130086 0x209402240018036 0x1ca422983b10432 0xb6c1398529016e)))))))) (q (q (q (q (q (q (w 0x12b438e800302e6 0x186437d8051014a 0x46c02081a1035a 0x1a1400d80130222) (w 0x40c00086db003a 0x12ac20b40018002 0x1b3200dc0010d92 0x12b40238239045e)) (q (w 0x12c406a80510d7a 0x19dc36080030036 0x4147828d0d1e 0x252000c013003a) (w 0x73a00dc24d0a32 0x3ac45c801b0026 0x6e4000401d8002 0xde4d680008047))) (q (q (w 0x4c339803d0d21 0x54c156403b8006 0xc5c03a8803026a 0x120c04a819510c6) (w 0x874124839505a6 0x5aa01ec8b9016a 0x20043ca82e9128e 0x1e9c01e809b0956)) (q (w 0x8c01b803b0b3a 0x22e400d801d003e 0x1ac3be80eb0026 0x3e42fe401d8002) (w 0xdc01384ab046e 0x1ac3be801d0006 0x4c045401d8002 0x51c34e401f81d6)))) (q (q (q (w 0xe1c124805a8047 0x9e26384c902de 0x76c12488650051 0x394018802703e6) (w 0x43c020891d12d2 0x922013c8b90e72 0xa605a81b5070e 0x1d0c09380a70eb9)) (q (w 0x16740d1815d0a62 0x6e401381bb03de 0x8c00180290136 0x4c020810f0e72) (w 0x400e801f01d6 0xac45c85728047 0x3ac00f81890006 0x1792013c0010046))) (q (q (w 0x244013858f01da 0x4c00e801f0046 0x1aa00ec00101d6 0x7e000801d0322) (w 0x8e05683d10751 0x8240f783370b15 0x1af41178173014e 0x68c25682390d9a)) (q (w 0xa3c01186af0006 0x1a9c315828b051a 0x1ce42f480fd0d66 0x1ac33b86c1003e) (w 0x4009868f01d6 0x7439c82e7003a 0x6009800101d6 0x6a00ec09304ad))))) (q (q (q (q (w 0x90c000401b815e 0x8e0608000803f 0x2013c0bd0001 0x2e400040298156) (w 0xc611280008057 0x201bc1bd0001 0x1eac000403b848a 0xfe0fc8000807b)) (q (w 0x2020c2030001 0x166c00040438b02 0x11e11f8000808b 0x2024c85f0001) (w 0x974000404b84a2 0x1461338000809b 0x2029c2770001 0x12e400040578382))) (q (q (w 0x16e109800080b3 0x202ec20b0001 0x16bc000405f8822 0x18e429800080c3) (w 0x2032c5c70001 0xad4000406791d2 0xbe017800080d3 0x2035c0d90001)) (q (w 0x7fc00040738266 0x1de0f1800080eb 0x203ec2790001 0x1b4000408b825e) (w 0x246423800080db 0x202ac0550001 0x8400040978186 0x9601280008043)))) (q (q (q (w 0x204dc10d0001 0x1c4000409f8512 0x28e138800080e3 0x2052c0dd0001) (w 0xd400040a790b2 0x2a62bd8000806b 0x2055c0f50001 0x227400040098012)) (q (w 0x26604c8000815b 0x2016c02d0001 0x54c03b4001828a 0x10e41af4077840a) (w 0x10e046804300ce 0x19e0aa82bb0561 0xc200fc01f02ed 0xc617283af0072))) (q (q (w 0x25c15c80ad00b1 0xaec0af40598046 0x10c04bc883011b 0x1fac2ae8470815b) (w 0x183c1dc88ff03de 0x1bb434986e30dca 0x1f8402c80ad0d9e 0x2a4001807700d6)) (q (w 0x15640b6847080b3 0x21ec021888300ce 0x164001807700d6 0xd43714043895a) (w 0x15c431683b7044e 0xc040d186eb08aa 0x1bcc36786ed0ede 0x12b43ab89cf0dca)))))) (q (q (q (q (q (w 0xd400687ea806b 0x143f5400d895a 0x12b40218003001a 0x1b940db86ce801b) (w 0x11c40f7808d139e 0x12b43f088f70006 0x8c014802b0f82 0x36021800d004e)) (q (w 0x3201ac8830255 0x1d5c114400d8372 0xac0464043801a 0x254114808f0046) (w 0x3402180270056 0x9c0498096801b 0x32021c02b0046 0x804001400d8026))) (q (q (w 0x1660068757105a 0x16c02480ef0bbd 0xd2033c02b004e 0x9c00681111172) (w 0x167a01ac0590056 0x94004813d1106 0xac013800d00ee 0xefc078400980b2)) (q (w 0x47c00b878300c2 0xf402d80490b46 0x80200bc02b004e 0x76400b808f05ba) (w 0xc02c80230056 0x2601a8009001a 0x16400480430451 0x27c03740098026)))) (q (q (q (w 0x360ed80cb0a76 0x2ac03e83550989 0xaa402381b103b6 0x21a00bc009006e) (w 0x165201ac0eb00c6 0xc2ac8049105a 0x484042403d86fa 0x2410e80190716)) (q (w 0x213434a40198006 0x8c18984a106c2 0x1fcc02e826f0142 0x294020808b0042) (w 0x243be80a30126 0xf0c04540438d2e 0x2401b8023014e 0x1e43af80a680b3))) (q (q (w 0x340d8805712aa 0xdc02381db003e 0xec4017400d8012 0x216c1138039122a) (w 0x8c053809100b2 0x3ea00fc009006e 0x103c1db81750162 0x26400f80710d2a)) (q (w 0x2434e869b001a 0x10c34983670d22 0x90200fc5e50d2e 0x1c0a889bb01c2) (w 0x24c052804103d2 0x1a844ea80370146 0x7e004801f000f 0x17c03d842700a5))))) (q (w 0x10e01b80230122 0x23c0fe804900bd 0x1c421a8041009a 0xdc00c80450086) (w 0x7c003803d0012 0x78012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12617973874),(1,46),(3,106665514041408),(4,1589363),(6,9335174020763913568408),(7,98967590600843),(9,193),(11,139104932782274),(13,136352462250129),(14,120410952908914),(16,13355769970),(17,1794203),(18,16980385965),(19,1269899),(20,1286299),(21,1269907),(22,14429339760),(23,14765744330),(24,120410617561242),(26,123158188458017),(27,1466482),(29,12684992669),(31,15168323698),(32,11141300338),(37,16376414322),(38,12349390962),(40,16376283250),(42,1204338),(44,14698430602),(47,9298023803246062305434),(50,11946639498),(51,864776350807932961),(52,11409768562),(53,16979918987),(54,103364227547250),(56,124259445424242),(57,933966),(58,139103456174248),(59,2039977),(63,12886384817),(65,1013430876666085521),(69,10335993970),(72,14698381490),(74,1116999370014802054),(76,16912449650),(77,12617875570),(78,136901144289430),(81,1761419),(83,14698299562),(89,8265006121920630620221),(112,626465971271593633750669525106),(128,1139547607271882866),(150,873790146729820294),(178,279803768576604373966018437152),(198,106393737249334766234435696),(203,1139534415481356442),(211,136354475466848),(225,981902380739747986),(230,136905640812658),(239,120410819158130),(262,136903292002418),(266,12685058214),(270,139103322153074),(283,136353804320784),(288,9298276030114432434290),(291,1139547610090455154),(311,972895730300936330),(355,1032495794575179479080858001434),(363,15101288605),(550,19647258394225192691089440),(558,105562780344367),(621,136355885326525),(655,1117015867252736089),(700,981904030141407378),(952,3514721),(971,136354475982944),(992,1135030266030686301),(1046,15100756113),(1063,96723363430780763346690080),(1069,1261601),(1089,118207299010694),(1101,15234949258),(1116,1310855),(1133,12987016787981905813536),(1139,515043509127709528072547041414),(1151,279803768724178326555694850080),(1194,136904432885932),(1245,124805778129034),(1270,16644751472),(1274,1117010364996378671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x7bc0d3816513d9 0x1ac28f8153009a 0xc0048073001a 0x50403f88e68033) (w 0xfc413082a305e2 0x77c06881230032 0xcc018802f01ca 0x7400281870072)) (q (w 0x29c048808b10b6 0xdc003802300b2 0x5c00640058012 0x26ec0b180e0801b) (w 0x19402081e90056 0x2401b80a30126 0x27b40b28796802f 0x54c03a40198a3e))) (q (q (w 0x640f7804d0002 0xc006801700e2 0x140048073000e 0x1bd405982c68003) (w 0x14cc47f800d8c26 0xa40f7826d0f82 0x22c0f481a30142 0xdc0018093005a)) (q (w 0x66004809900e6 0x1dc40c688db0019 0x1f0442785330a6e 0x7a4050802903de) (w 0x1cc01b80030116 0x400c80090132 0x132a006c007000a 0x10ac0e6820d0af2)))) (q (q (q (w 0x255403b804d001e 0x6c11b400f80e2 0x3c21a821500be 0x9c0348187009e) (w 0x23c044806d1136 0x400c8071001a 0x240398037000e 0x601a80050006)) (q (w 0x12c12084c104dd 0xac09689bb0042 0x24c032804103d2 0x1600480370146) (w 0xdc12389550201 0x29c01c8196801b 0x2401b802300b2 0x136c04189f4801f))) (q (q (w 0x3400781c300a2 0x15410e80170136 0xc0048073004a 0x53410a400d8002) (w 0xb5c22e8261089a 0x20b40b88187044e 0xdc01180a70122 0x17a007c0030012)) (q (w 0x7544aa80270076 0x134047806d1136 0x5e01b84350082 0x24039882d13e9) (w 0x26ec02040038006 0xc013802b1136 0x140078071002e 0x40038009001a))))) (q (q (w 0x39445c80668003 0x6009800101d6 0x9c01581550129 0x204020808b013a) (w 0x60008009006e 0x2c0004003851e 0x1e1468000800b 0x2004c0110001)) (q (w 0x12b401f400b802a 0x1c00188830d56 0x2400580050002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h59 h79 h91 h95 h111 h115 h119 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u91 Z1426 91),(R Z2461 u64 64),Z3942⟩,⟨(R u91 (R u79 Z544 79) 91),(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4058⟩,⟨(R u79 Z804 79),Z2019,Z3488,Z4132⟩,⟨(R u18 Z1087 18),Z2257,Z3800,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),(R Z3981 u87 87)⟩,⟨Z618,(R u98 Z1732 98),Z3013,Z4077⟩,⟨Z823,Z2093,Z3561,(R Z4160 u117 117)⟩,⟨Z1190,(R (R Z2302 u47 47) u61 61),Z3850,Z1190⟩⟩,⟨⟨Z276,Z1530,Z2665,Z4003⟩,⟨(R u79 Z660 79),(R u34 Z1801 34),Z3113,(R Z4096 u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3637,(R u82 Z907 82)⟩,⟨Z1280,Z2341,Z3902,Z1280⟩⟩,⟨⟨(R Z404 u71 71),Z1552,(R (R Z2800 u117 117) u120 120),(R Z4024 u87 87)⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1874,(R (R Z3226 u125 125) u128 128),(R Z4113 u103 103)⟩,⟨(R u82 Z997 82),Z2223,Z3735,(R u82 Z997 82)⟩,⟨(R u91 Z1370 91),Z2371,(R Z3922 u87 87),(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1433,(R (R Z2484 u111 111) u128 128),Z3947⟩,⟨(R u91 (R u79 Z550 79) 91),(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),Z4063⟩,⟨(R u79 Z808 79),Z2028,Z3496,Z4138⟩,⟨(R u82 Z1109 82),Z2265,Z3808,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1501,(R u115 Z2623 115),Z3988⟩,⟨(R u79 Z646 79),(R u98 Z1739 98),(R u63 (R u59 Z3019 59) 63),Z4081⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z3594,(R Z4164 u120 120)⟩,⟨Z1202,(R Z2324 u111 111),Z3868,Z1202⟩⟩,⟨⟨Z293,Z1538,(R Z2699 u120 120),(R Z4010 u120 120)⟩,⟨Z700,(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4100⟩,⟨(R u82 Z914 82),(R u98 Z2158 98),Z3647,(R u82 Z914 82)⟩,⟨(R u18 Z1299 18),Z2348,(R Z3906 u103 103),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1629 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R (R Z4029 u87 87) u117 117)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1922 34),Z3319,Z4117⟩,⟨(R u82 Z1008 82),Z2233,Z3756,(R u82 Z1008 82)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z2377,Z3927,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,(R Z2512 u51 51),Z3951⟩,⟨(R u79 Z556 79),(R u34 Z1714 34),Z2989,(R Z4067 u103 103)⟩,⟨(R u79 Z812 79),(R (R Z2060 u103 103) u120 120),Z3517,(R Z4145 u120 120)⟩,⟨(R u82 Z1120 82),Z2269,Z3826,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1507,(R u115 Z2630 115),(R Z3993 u103 103)⟩,⟨Z651,Z1746,Z3071,Z4085⟩,⟨(R u82 (R u65 Z864 65) 82),Z2114,Z3614,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2329,Z3877,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z1542,(R (R Z2726 u55 55) u61 61),Z4014⟩,⟨Z713,(R u98 Z1839 98),Z3177,(R Z4104 u103 103)⟩,⟨(R u91 Z951 91),(R u59 Z2178 59),Z3682,(R u91 Z951 91)⟩,⟨(R u82 Z1319 82),Z2359,Z3911,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1646,(R u59 Z2916 59),(R Z4033 u87 87)⟩,⟨Z790,(R u98 Z1942 98),Z3328,Z4122⟩,⟨Z1023,Z2241,Z3762,Z1023⟩,⟨Z1406,Z2381,Z3931,Z1406⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3957 u120 120)⟩,⟨Z592,(R u34 Z1720 34),Z2997,Z4072⟩,⟨Z817,Z2076,Z3542,Z4150⟩,⟨Z1182,Z2276,Z3831,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1515,(R u119 (R u115 Z2639 115) 119),Z3998⟩,⟨(R u79 Z656 79),Z1781,(R u59 Z3080 59),Z4090⟩,⟨(R u82 Z901 82),(R u34 Z2125 34),Z3619,(R u82 Z901 82)⟩,⟨(R u91 Z1265 91),Z2333,Z3895,(R u91 Z1265 91)⟩⟩,⟨⟨(R Z400 u71 71),Z1548,Z2757,(R Z4020 u87 87)⟩,⟨Z721,Z1854,(R (R Z3201 u61 61) u64 64),(R (R Z4109 u103 103) u117 117)⟩,⟨(R u18 Z974 18),(R (R Z2217 u111 111) u123 123),Z3703,(R u18 Z974 18)⟩,⟨(R u82 Z1331 82),Z2367,Z3916,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1655 u95 95) u128 128),Z2946,(R Z4053 u103 103)⟩,⟨Z794,(R u98 Z1949 98),Z3341,(R Z4128 u117 117)⟩,⟨Z1057,Z2253,Z3773,Z1057⟩,⟨(R Z1418 u27 27),(R (R Z2456 u47 47) u64 64),(R Z3936 u120 120),(R Z1418 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u91 Z1427 91),Z2474,(R Z3943 u87 87)⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4060 u117 117)⟩,⟨(R u79 Z805 79),Z2020,Z3489,Z4134⟩,⟨(R u18 Z1094 18),Z2258,Z3801,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z3982 u87 87)⟩,⟨Z624,(R u98 Z1735 98),Z3015,Z4078⟩,⟨Z829,Z2094,Z3582,(R Z4161 u117 117)⟩,⟨Z1191,Z2307,Z3855,Z1191⟩⟩,⟨⟨Z277,Z1533,(R Z2671 u51 51),Z4004⟩,⟨Z663,(R u34 Z1811 34),Z3117,Z4097⟩,⟨(R u82 Z909 82),(R u98 Z2152 98),Z3639,(R u82 Z909 82)⟩,⟨Z1286,Z2343,Z3903,Z1286⟩⟩,⟨⟨(R u1 Z423 1),Z1606,(R (R Z2802 u117 117) u120 120),(R Z4025 u87 87)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1887,(R (R Z3227 u125 125) u128 128),Z4114⟩,⟨(R u82 Z998 82),Z2224,Z3738,(R u82 Z998 82)⟩,⟨(R u91 Z1375 91),Z2374,Z3924,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1438,(R (R Z2485 u111 111) u128 128),Z3948⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1692 65) 98),Z2965,Z4064⟩,⟨(R u79 Z809 79),Z2031,Z3498,Z4139⟩,⟨(R u82 Z1113 82),Z2266,Z3809,(R u82 Z1113 82)⟩⟩,⟨⟨Z194,Z1502,(R u115 Z2624 115),Z3990⟩,⟨(R u79 Z647 79),(R u98 Z1740 98),(R u63 (R u59 Z3024 59) 63),Z4082⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,Z3595,Z4165⟩,⟨Z1222,(R (R Z2325 u111 111) u125 125),Z3873,Z1222⟩⟩,⟨⟨(R Z295 u66 66),Z1539,(R (R Z2721 u55 55) u61 61),Z4011⟩,⟨Z701,(R u98 Z1836 98),(R Z3121 u123 123),Z4101⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3651,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1303 18),Z2356,Z3907,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1630 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),(R (R Z4030 u87 87) u120 120)⟩,⟨Z777,(R u98 Z1932 98),Z3323,(R Z4119 u117 117)⟩,⟨(R u82 Z1009 82),Z2235,Z3758,(R u82 Z1009 82)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z2378,(R Z3928 u103 103),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1455,(R Z2539 u117 117),Z3952⟩,⟨(R u91 (R u79 Z557 79) 91),(R u34 Z1715 34),Z2992,Z4068⟩,⟨(R u79 Z813 79),Z2064,Z3525,(R Z4146 u120 120)⟩,⟨(R u82 Z1121 82),Z2271,Z3827,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1509,(R u119 (R u115 Z2632 115) 119),(R Z3994 u103 103)⟩,⟨Z652,Z1751,(R u59 Z3073 59),Z4086⟩,⟨(R u82 (R u65 Z866 65) 82),Z2115,Z3615,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z2330,Z3878,Z1235⟩⟩,⟨⟨(R u7 Z319 7),Z1545,Z2753,Z4016⟩,⟨Z716,(R u98 Z1840 98),(R (R Z3198 u61 61) u64 64),(R Z4105 u103 103)⟩,⟨(R u115 (R u91 Z952 91) 115),(R u59 Z2184 59),Z3684,(R u115 (R u91 Z952 91) 115)⟩,⟨(R u82 Z1323 82),Z2361,(R Z3913 u117 117),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1649,Z2921,Z4050⟩,⟨Z791,(R u98 Z1943 98),Z3335,Z4123⟩,⟨Z1038,Z2242,Z3763,Z1038⟩,⟨Z1411,Z2435,Z3932,Z1411⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),Z2998,(R Z4074 u117 117)⟩,⟨Z818,Z2083,Z3543,Z4152⟩,⟨Z1184,(R (R Z2297 u47 47) u61 61),Z3832,Z1184⟩⟩,⟨⟨(R Z244 u71 71),Z1516,(R (R u115 Z2644 115) u123 123),Z3999⟩,⟨(R u79 Z657 79),(R u115 Z1792 115),(R u59 Z3081 59),(R Z4093 u117 117)⟩,⟨(R u82 Z902 82),(R u34 Z2128 34),Z3620,(R u82 Z902 82)⟩,⟨(R u91 Z1273 91),Z2335,Z3896,(R u91 Z1273 91)⟩⟩,⟨⟨(R Z401 u71 71),Z1549,Z2762,(R Z4021 u87 87)⟩,⟨Z722,Z1866,Z3222,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u18 Z981 18),(R (R Z2219 u111 111) u123 123),Z3704,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),Z2368,Z3917,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1656 u95 95) u128 128),Z2947,Z4054⟩,⟨Z795,(R u7 Z1962 7),Z3378,(R Z4129 u120 120)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2254,Z3774,(R (R Z1072 u87 87) u117 117)⟩,⟨(R u91 Z1421 91),(R (R Z2458 u47 47) u64 64),Z3937,(R u91 Z1421 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1429 91),Z2479,Z3945⟩,⟨(R u91 Z546 91),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4061 u120 120)⟩,⟨(R u79 Z806 79),Z2021,Z3493,(R Z4136 u117 117)⟩,⟨(R u82 Z1103 82),Z2259,Z3803,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3986⟩,⟨Z628,(R u98 Z1736 98),Z3016,(R Z4079 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2096,Z3589,(R Z4162 u120 120)⟩,⟨Z1192,Z2309,Z3857,Z1192⟩⟩,⟨⟨Z281,Z1534,(R u115 Z2681 115),(R Z4008 u117 117)⟩,⟨Z664,(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4098⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3641,(R u82 Z910 82)⟩,⟨(R u18 Z1290 18),Z2344,Z3904,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1623,(R (R Z2880 u55 55) u64 64),(R Z4026 u87 87)⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R Z1901 u103 103) u117 117),(R Z3229 u128 128),Z4115⟩,⟨(R u82 Z999 82),Z2229,Z3739,(R u82 Z999 82)⟩,⟨(R u91 Z1381 91),Z2375,Z3925,(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1439,(R (R Z2486 u111 111) u128 128),(R Z3949 u103 103)⟩,⟨(R u91 Z554 91),(R u98 (R u65 Z1694 65) 98),Z2966,Z4065⟩,⟨(R u79 Z810 79),Z2052,Z3505,Z4140⟩,⟨(R u82 Z1114 82),Z2267,Z3817,(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1503,(R u119 (R u115 Z2626 115) 119),Z3991⟩,⟨(R u79 Z648 79),(R u98 Z1742 98),(R u63 (R u59 Z3030 59) 63),Z4083⟩,⟨(R u82 (R u65 Z859 65) 82),Z2109,Z3596,Z4166⟩,⟨Z1225,(R (R Z2326 u111 111) u125 125),Z3874,Z1225⟩⟩,⟨⟨(R Z298 u66 66),Z1540,(R (R Z2722 u55 55) u61 61),Z4012⟩,⟨Z703,(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z4102⟩,⟨Z917,(R u98 Z2161 98),Z3661,Z917⟩,⟨(R u18 Z1306 18),Z2357,Z3908,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),Z2912,(R Z4031 u87 87)⟩,⟨Z788,(R u98 Z1936 98),Z3325,(R Z4120 u120 120)⟩,⟨(R u82 Z1011 82),Z2236,Z3759,(R u82 Z1011 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2379,Z3929,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1469 u31 31) u61 61),Z2541,Z3954⟩,⟨(R u91 Z558 91),(R u34 Z1716 34),Z2994,Z4069⟩,⟨Z814,Z2065,Z3536,Z4147⟩,⟨Z1126,Z2273,Z3829,Z1126⟩⟩,⟨⟨(R u65 Z237 65),Z1510,(R u119 (R u115 Z2633 115) 119),Z3995⟩,⟨Z653,(R Z1770 u51 51),(R u59 Z3075 59),Z4088⟩,⟨(R u18 Z891 18),Z2117,Z3617,(R u18 Z891 18)⟩,⟨(R Z1259 u27 27),Z2331,Z3879,(R Z1259 u27 27)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1546,Z2755,(R Z4018 u87 87)⟩,⟨Z718,(R u98 Z1841 98),(R (R Z3199 u61 61) u64 64),(R Z4106 u103 103)⟩,⟨(R u115 (R u91 Z963 91) 115),Z2200,Z3686,(R u115 (R u91 Z963 91) 115)⟩,⟨(R u82 Z1325 82),Z2363,(R Z3914 u120 120),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1653 u95 95),Z2922,Z4051⟩,⟨Z792,(R u98 Z1944 98),Z3337,Z4124⟩,⟨Z1044,Z2250,Z3764,Z1044⟩,⟨Z1412,Z2446,Z3933,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1490,(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨Z616,(R u98 Z1730 98),Z3003,(R Z4075 u120 120)⟩,⟨Z819,Z2088,Z3553,(R (R Z4158 u117 117) u120 120)⟩,⟨Z1188,(R (R Z2299 u47 47) u61 61),Z3847,Z1188⟩⟩,⟨⟨(R Z272 u2 2),Z1527,Z2647,Z4000⟩,⟨(R u79 Z658 79),(R Z1794 u103 103),Z3085,(R Z4094 u117 117)⟩,⟨(R u82 Z903 82),(R u98 Z2145 98),Z3632,(R u82 Z903 82)⟩,⟨(R u91 Z1274 91),Z2337,Z3899,(R u91 Z1274 91)⟩⟩,⟨⟨(R Z402 u71 71),Z1550,Z2778,(R (R Z4022 u87 87) u103 103)⟩,⟨Z723,Z1867,(R (R Z3224 u125 125) u128 128),(R Z4111 u103 103)⟩,⟨(R u18 Z983 18),(R (R Z2221 u111 111) u123 123),Z3706,(R u18 Z983 18)⟩,⟨(R u82 Z1334 82),Z2369,Z3918,(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z1657 u95 95) u128 128),Z2948,Z4055⟩,⟨Z796,(R (R Z1979 u47 47) u55 55),Z3388,Z4130⟩,⟨Z1076,Z2255,Z3793,Z1076⟩,⟨(R u91 Z1424 91),(R (R Z2459 u47 47) u64 64),Z3938,(R u91 Z1424 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1430 91),(R (R Z2482 u111 111) u128 128),Z3946⟩,⟨(R u91 Z548 91),(R u34 (R u1 Z1669 1) 34),(R Z2962 u123 123),Z4062⟩,⟨(R u79 Z807 79),Z2025,Z3495,(R Z4137 u120 120)⟩,⟨(R u82 Z1107 82),Z2261,Z3806,(R u82 Z1107 82)⟩⟩,⟨⟨Z159,Z1500,(R u119 (R u115 Z2621 115) 119),Z3987⟩,⟨(R u79 Z645 79),(R u98 Z1737 98),Z3017,(R Z4080 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3591,(R Z4163 u120 120)⟩,⟨Z1200,(R (R Z2323 u111 111) u125 125),Z3866,Z1200⟩⟩,⟨⟨Z287,Z1535,(R u115 Z2682 115),(R Z4009 u120 120)⟩,⟨Z671,(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4099⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3644,(R u82 Z912 82)⟩,⟨(R u18 Z1297 18),Z2345,Z3905,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1628 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),(R Z4027 u87 87)⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u34 Z1911 34),Z3317,Z4116⟩,⟨(R u82 Z1007 82),Z2230,Z3741,(R u82 Z1007 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2376,Z3926,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1446,Z2488,Z3950⟩,⟨(R u91 (R u79 Z555 79) 91),(R u98 (R u65 Z1695 65) 98),Z2978,Z4066⟩,⟨(R u79 Z811 79),Z2055,Z3506,(R Z4144 u117 117)⟩,⟨(R u82 Z1115 82),Z2268,Z3823,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1504,(R u119 (R u115 Z2627 115) 119),Z3992⟩,⟨Z650,(R u98 (R Z1745 u66 66) 98),(R u59 (R (R Z3042 u27 27) u51 51) 59),Z4084⟩,⟨(R u82 (R u65 Z862 65) 82),Z2112,Z3613,Z4167⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R Z2328 u111 111) u125 125),Z3875,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),Z1541,(R (R Z2724 u55 55) u61 61),Z4013⟩,⟨Z707,(R u98 Z1838 98),(R Z3123 u128 128),(R Z4103 u103 103)⟩,⟨(R (R Z941 u27 27) u51 51),Z2170,Z3680,(R (R Z941 u27 27) u51 51)⟩,⟨(R u82 Z1316 82),Z2358,Z3909,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1644,(R u59 Z2914 59),(R Z4032 u87 87)⟩,⟨Z789,(R u98 Z1937 98),Z3327,Z4121⟩,⟨(R u82 Z1012 82),Z2240,Z3761,(R u82 Z1012 82)⟩,⟨Z1394,Z2380,Z3930,Z1394⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3956 u117 117)⟩,⟨Z565,(R u34 Z1719 34),Z2995,Z4070⟩,⟨Z816,Z2070,Z3538,Z4148⟩,⟨(R (R Z1151 u31 31) u55 55),Z2275,Z3830,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1513,(R u115 Z2636 115),Z3996⟩,⟨Z654,(R u115 Z1780 115),(R u59 Z3079 59),Z4089⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2119 34),Z3618,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u91 Z1262 91),Z2332,Z3881,(R u91 Z1262 91)⟩⟩,⟨⟨Z379,Z1547,Z2756,(R Z4019 u87 87)⟩,⟨Z719,Z1852,(R (R Z3200 u61 61) u64 64),(R Z4107 u103 103)⟩,⟨(R u18 Z972 18),Z2205,Z3688,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2365,Z3915,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1654 u95 95) u128 128),(R u59 Z2926 59),Z4052⟩,⟨Z793,(R u98 Z1948 98),Z3339,Z4126⟩,⟨Z1048,Z2252,Z3765,Z1048⟩,⟨Z1413,Z2448,(R Z3935 u117 117),Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3960⟩,⟨Z617,(R u98 Z1731 98),Z3004,Z4076⟩,⟨Z822,Z2091,Z3560,(R Z4159 u117 117)⟩,⟨Z1189,(R (R Z2300 u47 47) u61 61),Z3849,Z1189⟩⟩,⟨⟨Z275,Z1528,Z2664,Z4002⟩,⟨(R u79 Z659 79),Z1799,Z3111,(R Z4095 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3633,(R u82 Z906 82)⟩,⟨(R u91 Z1277 91),Z2339,(R Z3900 u87 87),(R u91 Z1277 91)⟩⟩,⟨⟨(R Z403 u71 71),Z1551,Z2799,(R Z4023 u87 87)⟩,⟨(R u79 Z751 79),Z1868,(R (R Z3225 u125 125) u128 128),(R Z4112 u103 103)⟩,⟨(R u18 Z985 18),(R (R Z2222 u111 111) u123 123),Z3733,(R u18 Z985 18)⟩,⟨(R u91 Z1369 91),Z2370,Z3921,(R u91 Z1369 91)⟩⟩,⟨⟨(R u79 Z543 79),Z1659,Z2958,Z4056⟩,⟨Z797,Z2011,Z3399,Z4131⟩,⟨(R u18 Z1081 18),Z2256,Z3794,(R u18 Z1081 18)⟩,⟨(R u91 Z1425 91),(R (R Z2460 u47 47) u64 64),Z3939,(R u91 Z1425 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
