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
private def s2575318 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15369502784) (lf 548871) (lf 548871)) (lf 35737416622125) (lf 63228026216531) (lf 1990843)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 35737953443865) (lf 136904298930329) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 106115288670369) (lf 860261) (lf 3277175)) (node (lf 1876149) (lf 129206509478091) (lf 132506789224625) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 1876163) (lf 11208417415) (lf 11208417415)) (lf 106114751766673) (lf 1744981) (lf 1139544861982818492)) (node (lf 954862087250813074) (lf 136902151184537) (lf 53332555816989) (lf 3244363)) (node (lf 1318945) (lf 630851) (lf 1908841) (lf 10939924496)) (node (lf 7046766601) (lf 13758980237) (lf 16443662547) (lf 15033172003))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 12148170899) (lf 5973401671) (lf 3277077)) (node (lf 14429642887) (lf 1548349) (lf 139103322218701) (lf 3539291)) (node (lf 12953329817) (lf 43435608825863) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 58827831861259) (lf 53331750412365) (lf 136905641320629) (lf 11677491246))) (node (node (node (lf 5301985297) (lf 128657491050586) (lf 5301985297) (lf 5301985297)) (lf 16443154611) (lf 53332287332377) (lf 3359023)) (node (lf 50031738724379) (lf 106115557073053) (lf 1585320401054597152) (lf 3441003)) (node (lf 417827) (lf 14027399367) (lf 132507057873101) (lf 133051108442136)) (node (lf 7315365933) (lf 123709085573265) (lf 13872496542763149099064) (lf 113262180548666)))) (node (node (node (node (lf 1335431) (lf 136352327729216) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 120410953392339) (lf 1135040162709586106)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 1794139) (lf 3522881)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 1908965) (lf 3449251)) (node (lf 11745435815) (lf 129206509461643) (lf 132506722107568) (lf 11678277678))) (node (node (node (lf 13745036271623) (lf 16107724912) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607913) (lf 14564368595) (lf 3260675)) (node (lf 47830433718279) (lf 33539064422427) (lf 68725987057749) (lf 3539279)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 16175145161) (lf 9664225296)) (node (lf 11342766217) (lf 15906611405) (lf 134706483585203) (lf 1876131))) (node (node (node (lf 909820593553113227) (lf 138552290541646) (lf 909820593553113227) (lf 909820593553113227)) (lf 16308920467) (lf 119311441649815) (lf 3522845)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 139103053652125) (lf 3440993)) (node (lf 15101075617) (lf 14430052551) (lf 15772442795) (lf 102264782405656)) (node (lf 96218878664843) (lf 53331750412305) (lf 9298262528114529304756) (lf 119858445107246))) (node (node (node (lf 82209907429036952849055752) (lf 138553095848026) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16443220149) (lf 136903762043093) (lf 3522863)) (node (lf 10537361547) (lf 139100905906333) (lf 123709622460577) (lf 3342701)) (node (lf 1466531) (lf 14564335817) (lf 132507057627309) (lf 95667980976156)) (node (lf 11879686285) (lf 132505178579089) (lf 136905574121688) (lf 15369453626)))) (node (node (node (node (lf 1597579) (lf 14362001475) (lf 1597579) (lf 1597579)) (lf 97318524526737) (lf 133604958691475) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 12416524441) (lf 1558296054712582170) (lf 3227973)) (node (lf 8117414155484147122316) (lf 614467) (lf 15638225063) (lf 3391869)) (node (lf 1433767) (lf 1679437) (lf 7852679251) (lf 1335363))) (node (node (node (lf 900812294115631238) (lf 16644595832) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 14832836821) (lf 3482023)) (node (lf 1253527) (lf 1414162721943142426) (lf 68725718556701) (lf 3342675)) (node (lf 53328528744465) (lf 1679561) (lf 136905372803273) (lf 119856431841296)) (node (lf 15637815465) (lf 1695823) (lf 1099011914909499570) (lf 16241279011))) (node (node (node (lf 95117487743115) (lf 15369683030) (lf 95117487743115) (lf 95117487743115)) (lf 4094074931) (lf 118761685827734) (lf 3260709)) (node (lf 119309428072601) (lf 68723839311901) (lf 9298167940976811278492) (lf 3539297)) (node (lf 123705863938193) (lf 14430036103) (lf 62129722712141) (lf 113259898847256)) (node (lf 129205167055019) (lf 62128917192721) (lf 205616728391766) (lf 128654538260526))) (node (node (node (lf 936836693155217544) (lf 131956428636256) (lf 936836693155217544) (lf 936836693155217544)) (lf 12416508055) (lf 123709622509721) (lf 3326259)) (node (lf 14698111123) (lf 35737953509409) (lf 123709555343520) (lf 3457393)) (node (lf 1384611) (lf 15638012041) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 1433647) (lf 132506252353681) (lf 136904768684216) (lf 136351925076026)))) (node (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 8043744303020015894674) (lf 16980484317)) (node (node (lf 15944596496403) (lf 136355683172466) (lf 15944596496403) (lf 15944596496403)) (lf 136902151184565) (lf 14698569931) (lf 3260743)) (node (lf 10738679958) (lf 1663171) (lf 15571108006) (lf 3539325)) (node (lf 7046766631) (lf 7315628109) (lf 7718330451) (lf 14362001443))) (node (node (node (lf 221195) (lf 119860592590926) (lf 221195) (lf 221195)) (lf 8855301943827363070096) (lf 14832803989) (lf 3293453)) (node (lf 1237139) (lf 12550824107) (lf 123709890977949) (lf 3359067)) (node (lf 10805813393) (lf 1876173) (lf 59930564976683) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 13960339658) (lf 68727597867061) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 7852204085) (lf 66526963769431) (lf 3309863)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 53332287299617) (lf 3211625)) (node (lf 123708011454609) (lf 7047094345) (lf 68727060930605) (lf 10201374744)) (node (lf 1417261) (lf 123709085573321) (lf 8121131065) (lf 138550143057966))) (node (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 12349390998) (lf 123709622493337) (lf 3506491)) (node (lf 8043618171440365453450) (lf 1441187618644951072) (lf 16309379299) (lf 3277173)) (node (lf 1482921) (lf 50033081278475) (lf 1657386792527921200) (lf 123155772080156)) (node (lf 11812593834) (lf 8855446076609772716176) (lf 2072795) (lf 113262583201856))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655746220096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622121) (lf 50033618214931) (lf 1925339)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 66524816023593) (lf 8265118743802991411352) (lf 3440961)) (node (lf 121506840682651) (lf 869298094524989600) (lf 893029) (lf 3309943)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 132506990739664) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 5973385299) (lf 3162371)) (node (lf 954862087519248530) (lf 136901614182553) (lf 68725718605909) (lf 3359055)) (node (lf 18143888220177) (lf 696387) (lf 62129453998121) (lf 95667175669776)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 16443662515) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 16308936883) (lf 5839151175) (lf 3424537)) (node (lf 1761431) (lf 35738222026805) (lf 123709890863261) (lf 3318163)) (node (lf 15100813465) (lf 12027664485213765386246) (lf 15906726115) (lf 85772107743256)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 139104933028053) (lf 13087653934))) (node (node (node (lf 5301985287) (lf 131956025983066) (lf 5301985287) (lf 5301985287)) (lf 12685090997) (lf 53332287234073) (lf 3408175)) (node (lf 50031738707987) (lf 139101174472877) (lf 12986944727638820388896) (lf 3457387)) (node (lf 811043) (lf 14564270279) (lf 132507057873069) (lf 136349643374616)) (node (lf 11879686315) (lf 132505178595473) (lf 136905641238745) (lf 117660227125306)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 62125695688721) (lf 133605092925651) (lf 2072701)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 12953526441) (lf 50033349713947) (lf 3547567)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 1941733) (lf 3187075)) (node (lf 11745435815) (lf 8043708269824413548682) (lf 1085497268139327664) (lf 12483584058))) (node (node (node (lf 40133852209159) (lf 16241279043) (lf 40133852209159) (lf 40133852209159)) (lf 132503030800529) (lf 14832804051) (lf 3293443)) (node (lf 10268893331) (lf 1414163272303001642) (lf 68725987057741) (lf 3162451)) (node (lf 53328528777233) (lf 1646787) (lf 16175145129) (lf 13087408144)) (node (lf 15637749927) (lf 14832738445) (lf 16309313747) (lf 15704809578))) (node (node (node (lf 1155085) (lf 119861129461846) (lf 1155085) (lf 1155085)) (lf 8929061900174174208146) (lf 118211661586583) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 68723570860085) (lf 9298167940976811344076) (lf 3473761)) (node (lf 88521223381137) (lf 14430101703) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 129204361732267) (lf 62127843434513) (lf 991347) (lf 123156980039726))) (node (node (node (lf 114910844559501) (lf 15033213024) (lf 114910844559501) (lf 114910844559501)) (lf 16443154581) (lf 119311441764505) (lf 3162419)) (node (lf 12550643867) (lf 9298023808194401697964) (lf 123709823844560) (lf 3285391)) (node (lf 1859747) (lf 15638077641) (lf 139104127393965) (lf 102265050841116)) (node (lf 15906250925) (lf 132506252353737) (lf 136905574121656) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 133605361377491) (lf 1711436585662906428)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 16711622825) (lf 1558295504352788506) (lf 3260741)) (node (lf 8117414157133615890572) (lf 680003) (lf 15637995687) (lf 3416479)) (node (lf 1368199) (lf 6241755211) (lf 7852679219) (lf 1597603))) (node (node (node (lf 900812294652502150) (lf 16912449603) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855234388183685070992) (lf 16443449557) (lf 3514795)) (node (lf 14429659287) (lf 103916399648923) (lf 123709890978005) (lf 3359063)) (node (lf 53330676293657) (lf 1745097) (lf 136905372803241) (lf 123154966773776)) (node (lf 12416524425) (lf 1504246261309063238) (lf 2007157) (lf 16241680498))) (node (node (node (lf 112709673787531) (lf 128657222615126) (lf 112709673787531) (lf 112709673787531)) (lf 3557187605) (lf 118211594469526) (lf 3309861)) (node (lf 119309428007049) (lf 106115557187765) (lf 9298154428528259072156) (lf 3309923)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 62129722712109) (lf 117657945423896)) (node (lf 129204361715851) (lf 123709085573325) (lf 2039929) (lf 131953073193006))) (node (node (node (lf 936845489248239752) (lf 133055940280416) (lf 936845489248239752) (lf 936845489248239752)) (lf 12013854871) (lf 136903762043081) (lf 3359035)) (node (lf 12550627467) (lf 1441187618913452080) (lf 1013430876934635680) (lf 3482023)) (node (lf 1417379) (lf 1663051) (lf 9298240007367613317292) (lf 113260167282716)) (node (lf 1360113478899417126) (lf 8855446076609906966728) (lf 1121530463204868280) (lf 138550948364346)))) (node (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 106114751783057) (lf 8929188018558074372242) (lf 16980484285)) (node (node (lf 46731190542357) (lf 138554706460786) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280857) (lf 990912328639266970) (lf 3342663)) (node (lf 1310874) (lf 1728707) (lf 127558517047462) (lf 3383707)) (node (lf 3825606697) (lf 14027432139) (lf 7718330419) (lf 14362632278))) (node (node (node (lf 352267) (lf 123159127523406) (lf 352267) (lf 352267)) (lf 1466419) (lf 16443416725) (lf 3244303)) (node (lf 14429642899) (lf 12550824091) (lf 139103053766813) (lf 3391835)) (node (lf 12953329821) (lf 1876181) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 1400875) (lf 13960339654) (lf 112434528969722038816768052) (lf 16912769148))) (node (node (node (lf 918820095555379338) (lf 138552827412566) (lf 918820095555379338) (lf 918820095555379338)) (lf 7852236853) (lf 53332287348761) (lf 3375401)) (node (lf 1269787) (lf 139100906021021) (lf 1585320401323098192) (lf 3342697)) (node (lf 8265006124671490523280) (lf 7047159881) (lf 110016824868412175078228012) (lf 15369175064)) (node (lf 4094009387) (lf 132505178595529) (lf 8121032793) (lf 105565599039546))) (node (node (node (lf 3422724115) (lf 16107044965) (lf 3422724115) (lf 3422724115)) (lf 11946737814) (lf 136903762026649) (lf 3522875)) (node (lf 1286173) (lf 106115557171377) (lf 8929278099347788546210) (lf 3309941)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 1657386792527724592) (lf 15369207836)) (node (lf 11812593830) (lf 1728595) (lf 2072763) (lf 117660629778496))))) (node (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 26941189333009) (lf 63228026183699) (lf 1925307)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 9150562459341049888920) (lf 3473729)) (node (lf 103914386186389) (lf 106115490054320) (lf 958565) (lf 3342711)) (node (lf 1368103) (lf 129207314800843) (lf 132506990739632) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 15705071722) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 7852433491) (lf 3195139)) (node (lf 1237015) (lf 9150449853405299277976) (lf 68725718605901) (lf 3408207)) (node (lf 35736342732825) (lf 630857) (lf 13282196222757233557544) (lf 102264245534736)) (node (lf 11879653543) (lf 15906513101) (lf 134706483716307) (lf 1876003))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 12550824083) (lf 12617969311018801217558) (lf 3522841)) (node (lf 14429642887) (lf 35738222026797) (lf 139103322218653) (lf 3375457)) (node (lf 12953329809) (lf 118211393167559) (lf 130307900334251) (lf 10939990040)) (node (lf 90068884532266470469812234) (lf 44535523123217) (lf 139104933028021) (lf 113261375242286))) (node (node (node (lf 1216014781417340934) (lf 133055537627226) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 16443187381) (lf 66526963769369) (lf 3457327)) (node (lf 50031738707979) (lf 139101174472861) (lf 123709890961569) (lf 3539307)) (node (lf 1368227) (lf 15638012103) (lf 139104396091597) (lf 138548666662936)) (node (lf 15906218155) (lf 132506252353741) (lf 136905641238713) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 13825065027) (lf 1204363) (lf 1204363)) (lf 62126769446929) (lf 118211795902611) (lf 68726792364093)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 12953526425) (lf 1558296054712647754) (lf 3178821)) (node (lf 8117414157133615939732) (lf 1597507) (lf 2007269) (lf 3219847)) (node (lf 1384615) (lf 8634004080183119200394) (lf 1990771) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 16241942642) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607889) (lf 16443416787) (lf 3326211)) (node (lf 10268893331) (lf 1414163272303001626) (lf 53332555702301) (lf 3277139)) (node (lf 53330676293661) (lf 1679555) (lf 16712016073) (lf 113259361976336)) (node (lf 12416589993) (lf 15906480269) (lf 16309313715) (lf 16107044899))) (node (node (node (lf 9887797121271134789642) (lf 123159664394326) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1482805) (lf 118761685926086) (lf 3195173)) (node (lf 84628054252200188107194376) (lf 68723570860061) (lf 8265136760400524181660) (lf 3490145)) (node (lf 106113677893785) (lf 118211393151111) (lf 1941613) (lf 10201096216)) (node (lf 102815948431499) (lf 62128917192781) (lf 991319) (lf 11677769774))) (node (node (node (lf 114909770817673) (lf 15369764960) (lf 114909770817673) (lf 114909770817673)) (lf 12416606375) (lf 123709622509769) (lf 3277107)) (node (lf 14698127515) (lf 9298010295745849426076) (lf 123709823844512) (lf 3375473)) (node (lf 434217) (lf 15638143177) (lf 9298240007368016167116) (lf 105563585773596)) (node (lf 15906349229) (lf 123709085524113) (lf 136905573990584) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 14630469699) (lf 1597587) (lf 1597587)) (lf 106114751783081) (lf 120410953375891) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 16711622809) (lf 14832853203) (lf 3293509)) (node (lf 10805797015) (lf 811075) (lf 15235342503) (lf 3473789)) (node (lf 3825541159) (lf 7315497035) (lf 64329148555315) (lf 13825064995))) (node (node (node (lf 900812294652559497) (lf 16913031292) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855301943827497320592) (lf 14564368533) (lf 3547567)) (node (lf 10268893319) (lf 12685107379) (lf 123709890977997) (lf 3424599)) (node (lf 53330676293649) (lf 1876169) (lf 9150666052578913616040) (lf 9664503824)) (node (lf 15637881001) (lf 114912858300615) (lf 68727597867123) (lf 16643981347))) (node (node (node (lf 95118293049483) (lf 131955757547606) (lf 95118293049483) (lf 95118293049483)) (lf 7852171315) (lf 1777753) (lf 3326245)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 1843297) (lf 3342691)) (node (lf 123705863905425) (lf 5973286983) (lf 68726792478797) (lf 119856968712216)) (node (lf 6862972516324592599178) (lf 132505178595533) (lf 8121131113) (lf 133052584837166))) (node (node (node (lf 936845490254913676) (lf 136354475212896) (lf 936845490254913676) (lf 936845490254913676)) (lf 12349489318) (lf 136903762043033) (lf 3391803)) (node (lf 14698111115) (lf 1441187618913452064) (lf 1859683) (lf 3506545)) (node (lf 1482915) (lf 50033081294923) (lf 1974385) (lf 117658213859356)) (node (lf 97318524510375) (lf 8265082710607389065360) (lf 2072819) (lf 12885450816)))) (node (node (node (node (lf 11208302727) (lf 1876035) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 8929206032956583854226) (lf 16980353213)) (node (node (lf 10182981059645553156114) (lf 138555109113976) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106115288604825) (lf 1810525) (lf 3424585)) (node (lf 1310870) (lf 1859779) (lf 15570878630) (lf 83572547584016)) (node (lf 7046832169) (lf 14832738507) (lf 7718199347) (lf 14630469667))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 11289920812058490978322) (lf 1761367) (lf 3293455)) (node (lf 14429642899) (lf 12550758555) (lf 139103322218709) (lf 3473755)) (node (lf 15100813469) (lf 1026937276964864194) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 32438747488267) (lf 13893189830) (lf 139104933028083) (lf 102266258800686))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416622771) (lf 66526426882073) (lf 3162411)) (node (lf 32437539397651) (lf 106115557138589) (lf 1585320401323098144) (lf 3359083)) (node (lf 319523) (lf 7047028745) (lf 110016824881924623227781164) (lf 128653061865496)) (node (lf 3020251149) (lf 114912858284177) (lf 8121032761) (lf 12482797626))) (node (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 136904298930377) (lf 3350935)) (node (lf 51131384569877) (lf 106115557171361) (lf 1876069) (lf 3342709)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 1657386792259289136) (lf 128653330300956)) (node (lf 11745444006) (lf 50033618231379) (lf 1990891) (lf 119859653066816))))) (node (node (node (node (node (lf 1204359) (lf 133053792796736) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 102158438002440724053245970) (lf 1794235)) (node (node (lf 10403094675) (lf 16912449637) (lf 10403094675) (lf 10403094675)) (lf 12953526453) (lf 9150593986187708924056) (lf 3506497)) (node (lf 121508719730837) (lf 106115490054304) (lf 1876195) (lf 3424633)) (node (lf 1324080283297005574) (lf 120410416439435) (lf 132506990543024) (lf 11677319203))) (node (node (node (lf 891803995751907463) (lf 16107044931) (lf 891803995751907463) (lf 891803995751907463)) (lf 106114751733905) (lf 6241820693) (lf 3227907)) (node (lf 47830433718291) (lf 1531963) (lf 68725718605853) (lf 3457359)) (node (lf 53328528777241) (lf 696393) (lf 16712081641) (lf 105562780467216)) (node (lf 12416524455) (lf 14027432077) (lf 134706483716275) (lf 1335397))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 16308986035) (lf 119311441748119) (lf 3391773)) (node (lf 13745439023113) (lf 35738222026781) (lf 139103053717661) (lf 3408225)) (node (lf 15100813457) (lf 13893181639) (lf 15906726091) (lf 95667712540696)) (node (lf 102816082665643) (lf 62128917192783) (lf 136905641074869) (lf 117659421818926))) (node (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 123709622509781) (lf 3506479)) (node (lf 10537361555) (lf 139100905971869) (lf 123709890896033) (lf 3244397)) (node (lf 1400995) (lf 13490512009) (lf 139104396091565) (lf 10940022812)) (node (lf 12685025453) (lf 123709085556881) (lf 136904835801273) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 13826023502) (lf 1335435) (lf 1335435)) (lf 106114751783085) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 16711688377) (lf 1558296054712647706) (lf 3195205)) (node (lf 8117414157133615939724) (lf 581699) (lf 15638225095) (lf 3375485)) (node (lf 11745419399) (lf 8634058123378647646346) (lf 7852679267) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 7084346957107568115856) (lf 14295916693) (lf 3350935)) (node (lf 10268893319) (lf 1414163272302936090) (lf 68725987057693) (lf 3293523)) (node (lf 35736342700049) (lf 1745091) (lf 16712016041) (lf 117657408552976)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 16309182643) (lf 16107462768))) (node (node (node (lf 86321394720907) (lf 14362124374) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 118761685926038) (lf 3227941)) (node (lf 119307817394327) (lf 68723839311925) (lf 9298167940976811344028) (lf 3514795)) (node (lf 106113677893777) (lf 13893165191) (lf 68727060930667) (lf 13087473688)) (node (lf 102816082649227) (lf 62128917192777) (lf 942167) (lf 15369355310))) (node (node (node (lf 114910844690577) (lf 128657893703776) (lf 114910844690577) (lf 114910844690577)) (lf 12416606359) (lf 136904298930391) (lf 3309875)) (node (lf 12550627475) (lf 1581121) (lf 123709823778976) (lf 3408241)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 8855504637150434525356) (lf 10469531676)) (node (lf 8707709976289488486540) (lf 132505178546321) (lf 1121530463204868280) (lf 133053390143546)))) (node (node (node (node (lf 873787397950750854) (lf 14631329882) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524493969) (lf 133605092909203) (lf 16980549853)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288703129) (lf 121510733439131) (lf 3211591)) (node (lf 10738679958) (lf 1630403) (lf 15571108038) (lf 3506557)) (node (lf 2751782921) (lf 7315529805) (lf 64329148424243) (lf 13825761358))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 8855301943827497287824) (lf 16443482325) (lf 3383707)) (node (lf 14429659287) (lf 102816351084699) (lf 139103322218715) (lf 3539287)) (node (lf 10805813401) (lf 1745101) (lf 1925227) (lf 15369109520)) (node (lf 15637749897) (lf 114363102478534) (lf 68727597867093) (lf 16644333688))) (node (node (node (lf 95118293082253) (lf 133055269191766) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 53332287348821) (lf 3162407)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 53332555800657) (lf 3178857)) (node (lf 123708011454617) (lf 5973352521) (lf 68726792478765) (lf 123155503644696)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 8121131097) (lf 136351119769646))) (node (node (node (lf 936845490254913672) (lf 138553498501216) (lf 936845490254913672) (lf 936845490254913672)) (lf 12349489302) (lf 136904298930389) (lf 3473723)) (node (lf 14698373275) (lf 1441187618913386528) (lf 13060808269526108487714) (lf 3539313)) (node (lf 1417385) (lf 58829979639883) (lf 1657386792527921232) (lf 119857237147676)) (node (lf 96768768688294) (lf 8855378520966094717072) (lf 2072811) (lf 13087801408)))) (node (node (node (node (lf 13355786375) (lf 1597541) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 8929206034056095482002) (lf 139104664527037)) (node (lf 117110136348821) (lf 136902151184553) (lf 68725987057755) (lf 3162443)) (node (lf 1261718) (lf 598083) (lf 15168225446) (lf 85771570872336)) (node (lf 7046897705) (lf 15906480331) (lf 16443662563) (lf 14631067738))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 12550840499) (lf 5973401683) (lf 3522833)) (node (lf 1237127) (lf 846779546229620890) (lf 123709890928797) (lf 3490139)) (node (lf 10805780625) (lf 1630279) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 58827831894059) (lf 1712209) (lf 136905641320661) (lf 105564793733166))) (node (node (node (lf 3154255879) (lf 15369715802) (lf 3154255879) (lf 3154255879)) (lf 12685058227) (lf 66526963769429) (lf 3244331)) (node (lf 50029725442067) (lf 139101174472885) (lf 1585320401323032608) (lf 3391851)) (node (lf 352291) (lf 99135754527527676485877768) (lf 139104396091627) (lf 131951596797976)) (node (lf 4094042157) (lf 132506252353743) (lf 8120901689) (lf 13087752250))) (node (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 35737953542169) (lf 123709622395033) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 106115557105825) (lf 827491) (lf 3252619)) (node (lf 1876141) (lf 120410416455883) (lf 132507057856689) (lf 131951865233436)) (node (lf 1450033) (lf 63228026200147) (lf 1990875) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a209c4130899 0x156a44fc7330416 0x8343df455b8a06 0x82439348a18416) (w 0xeca450c8a10e46 0xda419e48a3878e 0xef41b083b8914b 0x22a638d867e914f)) (q (w 0x225443884650ebd 0x1a2631a86889157 0x1c2438348ad85f2 0x22be38d86608e0f) (w 0x194a339c71b0ce5 0xca40b786950d86 0x198645486609163 0x14d2459c27d04ed))) (q (q (w 0xe6c45248b58356 0xeea45cc3bb116f 0x1c6c37648bb8736 0xf5c1ee833c917b) (w 0x7460e881fc87bb 0x1dfa45fc20905f1 0x1dfa460c8630942 0x2bc08e48c3858e)) (q (w 0xf4409884e0918b 0x23262e687c6918f 0x22e41de48cb8fae 0x23361c383bc9173) (w 0x19aa467c1470239 0x5bc11e864b0e16 0x2346061811e8cd7 0xbca469c383076d)))) (q (q (q (w 0xe942c248d58592 0x7401948d78b12 0xd841b48450803b 0x236e10981f891b3) (w 0x47246ec6730cfd 0x64428c48df8292 0x238e23a85f091c3 0xca432086eb0d25)) (q (w 0x1c4438986c68c83 0x239e1ef84f091cb 0x462474c0b30239 0x462475c7c70166) (w 0x1e6c00b48ed8162 0x18dc38748ef9026 0x23c636786cc8c6f 0x23d626f88f38d0e))) (q (q (w 0x1bcc35348f785ee 0xa8424085f28d4f 0xa86284850d110a 0x1a022f9c2290615) (w 0x1ae247cc7110e26 0x23f636288fb8e36 0x19d247fc6330cf1 0x23fc35f46758e26)) (q (w 0x205c3cf801691ff 0x240647d870e8f3f 0x240e3dd8835002d 0x1e363fb878d002d) (w 0x1e8e3d1881b002d 0x1e2e3ef878b002d 0xc1c18581e705d9 0x12f41ec833c920b))))) (q (q (q (q (w 0x241e27684f10982 0x13ba484c34b076d 0x11e419e84c107a6 0xcf223cc90708fe) (w 0xbda23fc4c1097a 0x18c4332490b91e6 0x24361e9833c8ccb 0xcf43d4c7a9002d)) (q (w 0x244611d82ac921f 0x1aca35ac7090d69 0x173444e46b38e36 0x2c406a491390b6) (w 0x18d433440d5851a 0x245610783088cd3 0x1b1248bc19104f5 0x1c4c38849198d66))) (q (q (w 0x246e23a85ec8e23 0x247642685cd10e9 0x18ce31986cd09bd 0x60a48fc20f0305) (w 0xca23cdc8510f36 0x1eec0c149218d1a 0x17343f847bb9112 0x18bc32a49238fc6)) (q (w 0x73c0fe462f82de 0x3bc05581188cab 0x249e2de85ec924b 0x24a63ed89250f19) (w 0x113a48fc215123d 0x5a413d492b882a 0x3bc3cf492d82ca 0x160a497c0f701e6)))) (q (q (q (w 0x3cc08f49318aca 0xc5c18d84529267 0x20242e58806926b 0x1fec2e78806926f) (w 0x24ee061811c9273 0x2394271493d8292 0x18de31b86a2927f 0x8744a0c19103f5)) (q (w 0x251638d86a29287 0x1c4c35d49478d8a 0x252629388968d77 0xeea4a5c34b0775) (w 0x16f42f4494d868a 0x25462938854929f 0x254e0c5852b0a39 0x17c413481b10305))) (q (q (w 0xc224aac1e70bda 0x256617189578446 0x256e0b2816904e9 0x174c24082a112aa) (w 0xa340ab83070616 0x10e408380a28543 0x97c13a410784ce 0x13b4042810692ab)) (q (w 0x247a06cc0d901ae 0x41e4ad819112aa 0x247e44285cd10a1 0x99c04381050145) (w 0x35406c8119086a 0xa340ab83070162 0x3560c8851c8147 0x11c06cc19103f9)))))) (q (q (q (q (q (w 0xb1c3c241058772 0xb1c3f741578592 0xb443ec49558f02 0xc7428f495b8ed2) (w 0x1f0c00b495d862e 0x24b400b495f8f12 0x1e5c00b492d926a 0xba40884797901e)) (q (w 0x15a42c149618992 0x9842d1824a92c7 0x142428685ea92cb 0x2b4122827692cf) (w 0xda41b68588815b 0x25ae1cd83f892d3 0x25b61dd83bd06d2 0x1f5a4b7c6310de1))) (q (q (w 0x21724b8c7c708b2 0x25ce3bc8877094e 0x25d6199833707f1 0x8e238dc71b0db9) (w 0x6fc157497783c6 0x81c17c4979859a 0x25f60ff81fa92f7 0x8ba36ec8a90db9)) (q (w 0x23e417a497f835a 0x260e07381189303 0x5a4c2c26305d9 0x15c24c3c0c10176) (w 0x3dc08d49898a16 0xbd446e82ac9317 0x188e3858622931b 0x1bba4c7c1ff0b0d)))) (q (q (q (w 0x16cc30849918e22 0x265607887a29327 0xbd20ebc1e303ad 0x2374157499791ba) (w 0x1fc40df87d691bb 0x266e1bf83bc9333 0x19ea4cec3db0679 0xb343bb46358c6a)) (q (w 0x267e05d811e8cf7 0x183a4d0c6730e1d 0xe241de49a3895e 0x269e1c283bc934b) (w 0x16142c3836b07e9 0x1a8e45e86a29353 0x18c637886310d09 0x1b8a378c0430235))) (q (q (w 0x26ae33b88bd8de6 0xaba4d6c1bf0a7d 0x1b7a4d5c53f1356 0x18d415546df8e26) (w 0x26c62948582935f 0x1aae346870b0d55 0x1a3434fc70b0d3d 0x13aa4d9c32906f6)) (q (w 0x81c39d49b587be 0x7c410489b78fa6 0x26de45089b69373 0xeea4ddc54f0c29) (w 0x153c2bd49bd868e 0x27061a583bc937f 0x1db24e1c4b50679 0x9422949c5859a))))) (q (q (q (q (w 0x10c419e49c78042 0x272e0be82389393 0xcf24e6c0610ff1 0x11b419e49cf8866) (w 0xd3422949d188ce 0x275609e84ee93a7 0x263a4ebc47d0679 0x6fc3ed498f8a9a)) (q (w 0x17c413285c893b3 0x12cc4e149db8bd2 0x8dc0bb82349387 0x8de02283b8846b) (w 0x277629085b30bd1 0x17c24efc5210be1 0x8e40d689e18362 0x278e0fd81fd0392))) (q (q (w 0xeea4f2c1d303f9 0xf6448649e786c6 0x27a61ef83b6921b 0x1d163a78745002d) (w 0x27ae18582630611 0x1d4113803300e1 0xc311868c93db 0xb401486238652)) (q (w 0x324065809b0132 0x10ac27640298246 0x5c400b409b889e 0x1a361f5833c82e3) (w 0x27be2f4850d13b5 0x13b24f8c0f50235 0x17aa4f9c4f10746 0xa2c18349f58a42)))) (q (q (q (w 0xc2c0f3830693ef 0x13bc1b484ec93f3 0x27e40d8823293f7 0x212c070877493fb) (w 0x28060a3811a93ff 0x1372501c36306a5 0xcdc268490b9216 0xf4427044cf899e)) (q (w 0x281602283bc89a3 0x2492503c6cf0de9 0xeac0394a098286 0x90413b4a0b8746) (w 0xdd41bc8622941b 0xdac1b0851c86eb 0x2846237844e941f 0xfda509c2d105e9))) (q (q (w 0xccc27584ed02a2 0xea42b84a15866e 0x285e11485848ae3 0xca50cc54f0a75) (w 0x162200fc01f06ce 0x11dc4eb43678a4e 0x1a361f2868c93af 0x16242c181eb0ae1)) (q (w 0x1b8c37986bc9437 0xddc371c541091a 0x16142b4833c8de7 0x17f420e4a1d92d2) (w 0x143c2d84a1f8c06 0xd2c229450f8bd2 0x288e24f84909443 0x1372512c3730771))))))) (q (q (q (q (q (q (w 0xbe2513c48f11fa 0x4fc08e4a299142 0x1b3650386cc9457 0x46a503c0eb0235) (w 0x45a516c13901da 0x251c1d94a2f827e 0x3a43b4494789c2 0x14ac28c4a31824e)) (q (w 0xb941834a33831a 0x28d605b874685cb 0x284a51bc8f90c29 0x46a51cc6d10d12) (w 0xb343b44a3b8242 0x28fe1ef83ba947b 0x1f12520c2cd0559 0x1b3426d4a438772))) (q (q (w 0x51408e4a458aee 0x228c3518576948f 0x8a41824a49878e 0x293614985f09497) (w 0x13aa527c3c70af5 0x4f43b44a5188de 0x295647e84de94a7 0x9e252bc2950e8d)) (q (w 0xa2c13a4a59835a 0x2976047827694b7 0x14bc28c81a70be1 0x4cc474874694bf) (w 0x63428c4a618242 0xca2532c52f14c7 0x264430746918d22 0x941a94a678aee)))) (q (q (q (w 0x147a534c5170a32 0x22d428f4a6b869e 0x149c2f448b58a2e 0x29be1c483b894db) (w 0x261a538c42d0bd1 0x1efa3c4c7c30f12 0x256c3df4987851e 0x13c42618a738292)) (q (w 0x4f45394a7589d6 0x29ce53a83a309da 0xf2c27981510e45 0x1a5419444f3877e) (w 0x29d60a489f28d2b 0xcf41c083d50771 0x1aae355832894ef 0x1ae235fc6cf0d7d))) (q (q (w 0x28e426e46b99152 0x22a6058811c8d9f 0x28e63df82851469 0x29e6277843109e1) (w 0x184a53dc34b0899 0x149c2c14a7d9342 0x2a0614785ec94ff 0x92a00ec1a90039)) (q (w 0xc6c20c424b82d2 0x172628685c88833 0xd4a27dc16b09f5 0xc6c20e4353862e) (w 0x7560b381d4883b 0x106a1c5c3190715 0xc6c20f441b8636 0xe3e18c838e883f))))) (q (q (q (q (w 0xe322b7c50b0add 0xc6445b438d8632 0x14d62848534916f 0x15b22b9c50b0ae5) (w 0x5a44b2456d8a16 0x26de17789b692cb 0x280a0ebc16703ad 0xc6c50f4a03862e)) (q (w 0x70e0af81c2943f 0xdf21a1c30f0685 0xc441bd437d8622 0x7160af81c486f7) (w 0x16ea292c5010a49 0x58411e45bb8a0a 0x1576281855c847b 0x61a203c313080d))) (q (q (w 0x58c27b418782ba 0x13de02c896082c7 0x41a0b0c1610cd5 0x12fc50a410785f6) (w 0xdd618883748cd7 0xa315c62b0005 0x1894001462d8c5a 0x189e31380028c4b)) (q (w 0x5ba001c6290005 0x19340b746298c96 0x1936327816e8c97 0x5ba327c65102dd) (w 0x196c0d1416f8ca6 0x194634783288347 0xd7a194c6930651 0x1c042e8435f8d3a)))) (q (q (q (w 0x196e38185d08ca7 0x191a2e8c7050ba1 0x1c2432146478e26 0xd7e384835e8c87) (w 0x191231fc68b0c7d 0x1a2c32446458d16 0x195e38586568c93 0x189232ec70b0cb9)) (q (w 0x1c3432546258e1a 0x194638686508c97 0x1932313c6ff0c4d 0x1bfc348464d8dfe) (w 0x1a3e37586988d17 0x193a001c6eb0005 0x1bac194464f8dd6 0x18e636186388653))) (q (q (w 0x1aba31ec6c30c79 0x1b0c31546918d86 0x1a4e36186948c57 0x18b2338c67d0ce1) (w 0x59400b462d8cfa 0x5d60ba801682cb 0x5a0b5c16b002d 0x5a400b416782ce)) (q (w 0x5ce0b9801682d3 0x5a33ec791002d 0x1ecc00b46958f4e 0x1a763d780168d33) (w 0x5a357c767002d 0x1eac00b46c38f6e 0x5e39080168dd7 0x60a004c0090305)))))) (q (q (q (q (q (w 0x4c0c1400f801e 0x60e3c981828027 0x58e27f831502c5 0x13ea27fc8210f51) (w 0xc740b544fb8a0e 0x19f6186867c82d7 0x60a34ac81f0d29 0x20b434c41839042)) (q (w 0x1a76414869c8d33 0x1b0a357c7710d5d 0x209437546c39062 0x5e39580168dd7) (w 0x5a237fc0e11481 0xbd2380c00f0012 0x1a443374703858e 0x184a382c23d080e))) (q (q (w 0x1c2624e84c3147a 0x15ea385c2a90a7d 0x19ba386c2f70c62 0x9e2389c23d0c56) (w 0xdfc1dc4721830a 0x1cae06d811a86ff 0x3ac08647678922 0x1e465128490821b)) (q (w 0x1e4e23389d71195 0x160c2c481eb1311 0x1ea6061844e8f4f 0xefc1f088a10af5) (w 0x185448084908f57 0x1ebe16684a701c2 0x1ebc3b487930cd5 0xddc3de87d30a9e)))) (q (q (q (w 0x1f642ff87c90f8a 0x1f3c19e86010bea 0x1ece2fe87d10f86 0x1ea23dbc5bf14d9) (w 0x1edc465881f8816 0x2856074811a92c3 0x289605f80b902d5 0x258251ec2e10611)) (q (w 0x1f3c19e87b30f26 0xa3c3d547b38f86 0x8ec28785ed076e 0x18d44b786ff1196) (w 0x153c30a87190e2a 0xdcc53d82cd0fa6 0x1edc465450f8fa2 0x29ec21b849d0a1e))) (q (q (w 0x12fc3b487d90856 0x7fc17b87be8a1f 0x13c42c381210292 0x1b043e9868907be) (w 0x1ebc248854d0a9e 0x1da416680e10a1e 0x1f643e8849d097e 0xb2431882f68a1f)) (q (w 0x1efc45087ab12c3 0x153c0a48a4187c2 0x13b44da81210fa6 0x1f643e8850f09d6) (w 0xcf42fe87b30f26 0x1ef42fa87c30f9e 0x143e2ff87c90c02 0xf2c3c9c96f0af5))))) (q (q (q (q (w 0x185439188a10e2a 0x182c53a8a73028e 0x13d445a47b393e6 0x1c6c1d9853b067e) (w 0x22842bd86ed128a 0xee2539c3bf07ce 0x153c3d94a75873a 0x28dc17b47b3893a)) (q (w 0x13ce27987689507 0x237a542c08f0831 0x99c0504a878162 0x464085810f010a) (w 0x2a260c98278810b 0x2a2e0b1862d0da9 0x130c1f3815109dd 0x2a3e4c88610951b))) (q (q (w 0x290a548c0c10239 0x2a4e1b98a4386ee 0xdcc1bb89090f89 0x2a5e06d810e952b) (w 0x58254cc1ff05ed 0x95411e4a9b8336 0x4c004895e953b 0x88c550c00f153f)) (q (w 0xc1c184829d052e 0x30c2284aa38f9e 0x2a9e00380f8954b 0xe742fe8a430fa1) (w 0x68a554c50f0746 0x31c13d8161030a 0xa407f80a500fa 0x176423887470246)))) (q (q (q (w 0x8ec2dc87231196 0x14840ff822d0382 0x161c15782ad0e12 0x192431a870f1436) (w 0x1b0447d87d30c8a 0x1ebc24885570a9e 0x1f043e687cf1552 0x1f441c8858d0f0e)) (q (w 0xea424e87d70bfa 0x1da416680e10746 0x1f6430087bd0986 0x143c4f984550bea) (w 0xe8c54a88ca8053 0x7fc2ec88d480fb 0x1a2438785870e12 0x153c36088fb0fa6))) (q (q (w 0x1f5c03e87af0922 0x3841d183a9093a 0xa203ec4c30ed2 0x143c03e87bf0292) (w 0x17d43ec85fd0fa2 0x24ea014c6010f7a 0x1ebc465876902a6 0x1f142a7837714e6)) (q (w 0x1f3c1f283d30fa6 0x1f642fe87d10a1e 0x1f630087bd0bea 0x17f4063ca930fa1) (w 0x129c52941a380fa 0x294a384c4910383 0x19fc47d870901c2 0x1efc164828505ea)))))))) (q (q (q (q (q (q (q (w 0x232c23887470292 0x13ac27781210346 0x1f643eb802900fa 0xa630087bd0bea) (w 0x92403ec0b904ed 0x22c05f895e8347 0x1204042811d01d2 0xe8c014833713e6)) (q (w 0xddc3d78769074e 0x18043de83d30f8a 0x143c1f287d30a9e 0x17f43e885f50fb2) (w 0xddc3d78769027a 0xf4c3e987c50a9e 0x1f642fe87d107ca 0x143c2fa86010f7a))) (q (q (w 0x23562938a1a8e13 0x1f4c2a78a430f5d 0xe74261876911aa 0x1f643e887cf09de) (w 0x22ce11d88b29487 0x16242a681ff1505 0x1f4a539c5270b06 0x129c3d78a730a9e)) (q (w 0x5243df8a530592 0x1c245218121018e 0x18043ec87bd0052 0x143c2fe87d10bea) (w 0x31e2ff87c88053 0xd4422940298052 0x1c2623b87b68a1f 0x290e0ff82c10611)))) (q (q (q (w 0xeca1bac40506e9 0x24042474a53867e 0x183c31b83b29203 0x123a31bc54f06ee) (w 0x172c3eb4a838d7e 0xa4554c7d51527 0x2ab62e787c69557 0x1f3c14c829f1541)) (q (w 0x3844808612955f 0x2ab43ea4ab1859a 0x123a55ac0291567 0x165e30986ff0b2e) (w 0x1a8e2bb86a30765 0x2ad255bc1470e45 0xcf4218842b0f52 0x47255ac7c30f9e))) (q (q (w 0x129c5584ab9817e 0x79c16e8a9e9563 0x1f3c1858307044e 0xc1c0f38232953f) (w 0x3c44af4abb8616 0xb541844abd81ea 0x29f437f4abf8446 0x29f6253859d0b22)) (q (w 0x2b06275814707ed 0x13b2561c3fb089d 0x1f3c19e84771582 0x2b065558ab50f86) (w 0x2abc18085630b09 0x1c440e08612955f 0x1efc16482f50d02 0x16cc2f8827d155e))))) (q (q (q (q (w 0x1ef40908a6d0a4e 0x2ad456084ed0c0a 0x1f0c3e7833d08ee 0x16cc2f641c19556) (w 0x2b16138844e955f 0x10b4563c5f10a32 0x173c3e38a6d0a4e 0x1f5456081c109f6)) (q (w 0x1f3c19e84770052 0x2b020e0caab0f86 0x7043ec85c314da 0x1f0c3e7833d08ee) (w 0x16cc53341c19556 0x17c42f684a70a42 0x2b260a9828f0ed2 0x29f4558828f155d))) (q (q (w 0x2abe0a98769059a 0x1f1c2908a7114f5 0x1a144b785cf0afa 0x1efc45082c905ee) (w 0x29c60908477155e 0x165e25380e10b2d 0x29ea538ca710fa5 0x9f43e385ed085a)) (q (w 0x1bdc34482f90b9e 0x2b243df88a10f56 0x1ef430287d10a9e 0xf841df812114e2) (w 0x15f23d5c4770fa6 0x2b2617c8a718c62 0x148414787bf1142 0x170c2f685e904fa)))) (q (q (q (w 0xf843e987ab0fb2 0xa43ea81c1136a 0x13ac1df84ed0242 0x1f3c19e8477156a) (w 0x14620e0caab0f86 0x149c56347ab84e2 0x173c3e38409158f 0x2aac23b87d51582)) (q (w 0x180c27d87cf067a 0x1f0c01481c10f92 0x16cc54785769583 0x17c42f682cd0a42) (w 0x29040a9828f0ed2 0x2b044da87d30a9e 0x17e43e887bd0fb2 0x7043e486030c0e))) (q (q (w 0x13b42758121077e 0xcf45558477156a 0xc220e0c7c30f9e 0x21c0504a4183fe) (w 0x101a547c113021e 0x1a6c3588343064e 0x6c01c80810c5a 0x1ac6451848d0922)) (q (w 0x2a8255ac93b1195 0x4b44854aa18f9e 0x1aae35584069583 0x228c1a1c01b0685) (w 0x2b3647884da9597 0x1efc0998a35089d 0xf242c38723045a 0x28d626d84dd077e)))))) (q (q (q (q (q (w 0xe400d862d0d35 0x12444518acb080a 0x2cc227469b891a 0x131c264833c9597) (w 0x12341fd8aca898f 0x13262fe87d106ee 0xeca565c6890d51 0x18bc37443438686)) (q (w 0x2b461bb8946959f 0xbd2569c2251541 0x153c3074ad58266 0xcfc1fd844c95af) (w 0x107256cc8a3091a 0x2b6e228844d011e 0x2b761a485290a2d 0x2b7e06d83fb091d))) (q (q (w 0x145a570c22d0611 0x2dc2284ae38692 0x13240908a5495cb 0x1d1c4b88455156a) (w 0x2a4c3ea87d708ca 0x2ba63e983c715cf 0x160a575c081080d 0x1612576c36506c2)) (q (w 0x1b4a577c58706d6 0x2040b184070d22 0x1c6c511848d0a76 0x1a46307870f11f6) (w 0x1a44369c5f50fb1 0x15342fe87d106ee 0xbe43df4af18faa 0x1a24579c1ff045a)))) (q (q (q (w 0xf2436085870e46 0x2b9c26483bf09b2 0x175c57885df0faa 0x117c232874715d2) (w 0x11544b887d708b2 0x2bac246445f9526 0x2bcc39144c99446 0xefc26c83c90b0e)) (q (w 0x1af434486a70686 0x1a5c35684c90d82 0x1a442aa86510652 0x13261bb87c10f9a) (w 0x17f43e883770d61 0x1734362894511f6 0x1e1c3e083c709b6 0x117c54987d50fae))) (q (q (w 0x1556116858889b3 0xcf430785650fb1 0x1f3c3e18421084a 0x20454546a78a9a) (w 0x123429d80390036 0x1c6c1d986b18922 0x136c362894511f6 0x2143b44a8b86ee)) (q (w 0x18043de87af11d6 0x23c43ec84dd0242 0x1c5c2b283a9075a 0x1aac21086a7067a) (w 0x124424680db0102 0x1f043e687cf0f86 0x2ad2353c54d0faa 0x1aec36384dd0242))))) (q (q (q (q (w 0x17d43d346a78d4e 0xf0435383310a52 0x153454583bf0786 0x173422f87870f82) (w 0x1f5c2fe87d106ee 0x2a4c3ea84d90fa6 0x101c19383428d4f 0xc31286ad0d2e)) (q (w 0x123401c801b0102 0x251447d83b30922 0x121a00dc4db0d8a 0x13740908a3511da) (w 0x90c13b462589aa 0x1784550827d1472 0x14842958225045a 0x1c1c3eb85830b0e))) (q (q (w 0x108421286250d92 0x36c04083fb0d56 0x1f043e68491091a 0x1f542fe87d106ee) (w 0x8b453087be8c4b 0x26c431248eb8b0e 0x23ac26e86c511f6 0xf0c1e083c90e46)) (q (w 0xddc353801b077e 0x232c2e685fd0fa2 0x1f0422f84d90fa6 0x2a4c3ea87d70f0e) (w 0x117c24f86d288bf 0xc2a22fca930faa 0x143a26cc14f045a 0x17fc3ea450f818a)))) (q (q (q (w 0x117c3e487d70b96 0x189631786da88bf 0x184c353c8e509b9 0xbd447984dc8da7) (w 0x23ae06184528db7 0x146251ac5b515ad 0x2b0251cc51f06ca 0xd442284a61858e)) (q (w 0x2b060488276956b 0x124256bc68d09dd 0x119c2764ae78e16 0xf940e04ae995ae) (w 0x2b6a1f5c4eb07d6 0x2a92575c3330692 0x2aa4014846d0692 0x117e22f87cb1196))) (q (q (w 0x2a9619885290f4d 0x1bf2554c24704e9 0x9f417a4af18c5e 0x2bd62e787d495e7) (w 0x9f457bc5b30bd5 0x1a2438882f50c26 0xefc26f86d10d8e 0x30455a4a7394e6)) (q (w 0x29ce2938a72956b 0x46a57cc28f0609 0x239430a4afb8272 0x239625782cd09be) (w 0x28ea57ecafb0ed1 0x92a57fc76901da 0x2c0613d827904ba 0x3c4581c0bf0326))))))) (q (q (q (q (q (q (w 0x30c08f80f7157a 0x1f243ea85cf0f8e 0xd242398450957b 0x2c1e13e82f8960b) (w 0xfd245bc429116d 0x16142c181ad15a6 0x2c26298833c95a7 0x2c2e23984690679)) (q (w 0x2b8a586c52d0a2d 0xd8c5344ae38a5a 0x1a245834b0f8a2e 0x2c4621b89da960f) (w 0x2292589c52714da 0x276a452c4310746 0x160a58ac3330a62 0x14b44ed4b178ac2))) (q (q (w 0x2c6e0d68aa09633 0x9e258ec2c905e9 0xb2417b4b1f8a26 0x1144138851a9643) (w 0x171414485ea9647 0x2c9e3158658964b 0x47a594c46f1559 0x2b7e061844f15be)) (q (w 0x15da595c24504f5 0x1b2c4b7860f13ba 0x17b24eec6c70e22 0x297c5504b2d8512) (w 0xcdc56985430ac6 0x29b44ed85f10b8e 0x2b7a597c7cf0a4e 0x48408e4adf91f6)))) (q (q (q (w 0x2b7c36284df1663 0x1f1c55e849f0186 0x2bac59787d3078e 0x117c1d88af50f8e) (w 0x1f2c55e87d90912 0x2cbe2978a4c95bf 0x17c256fc5f715bd 0x157c2998585035a)) (q (w 0xccc19b81c09667 0x2cde47f848e966b 0x15f255bc3cb156d 0x7c505496192c2) (w 0x22841f3815514a2 0x1efc55b896103fe 0x14bc30287bd155e 0x48429087d90faa))) (q (q (w 0x70429387d313e6 0x2af42448adb06ca 0x1f1c59a87cf13b6 0x55656f845f15ea) (w 0x5524b0ca290f7d 0x1c6c50c41558bee 0x15dc53386ed0b1e 0x149c3e983c70a9e)) (q (w 0xddc3ea845f0a42 0x163e55e849f0fa2 0x1c5c319c3bf0c65 0x15b40f5860f0b12) (w 0x277426f4a0b8a9a 0x2b4c3e983c70a9e 0x1d1c3df81331416 0x2cbc14a828f1542))))) (q (q (q (q (w 0xccc19b85b30b8e 0x1f3c4ed85e90be2 0x127c3e8845f0762 0x1f2c3ec858f157a) (w 0xba4550458f82aa 0x1542b74a0b85ce 0x103419b895f0222 0x113456d8ab5085e)) (q (w 0x14ec2cc849301b6 0xcfc37688fb0e36 0x12242a68a490aee 0x173c3e387d106ee) (w 0x14ee3e983c70faa 0x9e413a80bd12c9 0x170c2f28adb0a26 0x282c29d85fb0c42))) (q (q (w 0x122424e84a10ed2 0x149c2e787c70a42 0x1a6a29dc7d50a5e 0x1bb41aa894511f6) (w 0xddc5248577148a 0xfec3d44599878e 0x1a6e35286bb091a 0x1a5c328842115b5)) (q (w 0x1b1c26d83550686 0x228c19f8ad90d76 0x14ec2cc85510d36 0x1f1c29387d3078e) (w 0x1f043e685210b9e 0xddc3ea84890f0e 0x1f2c55e81550fa2 0x294a1aac45f0b1e)))) (q (q (q (w 0x14ee2c18517077e 0x1074049808909ed 0xcf428c8271089e 0x17145978aa115d6) (w 0x17a42f887c70b86 0x1f3c25087690b9e 0x13ec55e84890faa 0x163c3e587c302aa)) (q (w 0x14ea044c35508be 0x2cbc550856b0d36 0x17a42e1833d0b8a 0x2b6227bc7c30f9e) (w 0x1a6c362856b91f6 0x13dc3e983c709be 0xa3c3a387bf0266 0x173c3e38aeb052a))) (q (q (w 0x13ec3ea84890be2 0x5543e883770f86 0x117c2c787cb157a 0x13ca044c08906aa) (w 0x1a8a1aac49d094e 0x2b6c528833f077e 0x153c2e787c70f66 0x70429085270fa6)) (q (w 0x1f543e78b1913b6 0x5543e883770912 0x22459a845f157a 0x52445044f38fb2) (w 0xecc4a286ed0afa 0x2b6c1df83e7067e 0x173c3e38a5109da 0x14b43e981c108fe)))))) (q (q (q (q (q (w 0x1f3c3e185210a4e 0x1f441bb84890faa 0x22459a8abd02aa 0x1aa227bc45f09e6) (w 0x1f4c1d988a1115a 0xfac09083bf07ce 0x1efc19f89f314a2 0xa3c59181c108fe)) (q (w 0x9f42e787c715d6 0x1f543e784f70be2 0xddc3e184fb0912 0x22455e81550fa2) (w 0xdd2044c4f308be 0xcfc475415587fe 0xdd624683b307f6 0x23ec4a285cf0f8e))) (q (q (w 0x13ce1e384db0d8a 0x107227bcb1f08a5 0x30c13b84f7012a 0x2af42f3858f8912) (w 0x1f542e787c708d2 0xdd22ccc08908be 0x136c362894511f6 0xdd62e787c7093e)) (q (w 0x1ef4224823f04ed 0x242c16482890a2e 0x7fc1158aa109f6 0x160c2c482250ac2) (w 0x1f0c3e78b0b08aa 0x1d1c2aa87bf0266 0xf243e9872308ea 0x1f5234bc3bf078e)))) (q (q (q (w 0xd7a1bac45506ea 0x193401583410a46 0x70c32f86270d16 0x184c15885590596) (w 0x10142ce848b0c1e 0x1f043e6859107fe 0xae1bc83770f0e 0x22840e1c2c91215)) (q (w 0x28ec09d81390f7e 0x3843b480c30232 0xe44015848f01b6 0x1d1c3e187cf1616) (w 0x1f542e787c708ea 0x1b4431a86c908be 0x1b1c38886c511f6 0x115455e849f09b6))) (q (q (w 0x30c13b402b8112 0x88c2f58aa104c2 0x2c843df828f142e 0x7fc1f487230262) (w 0x1f4c2b085850b06 0x1a2430287bd0056 0x1f4422a84db0da2 0x127c34b837506ee)) (q (w 0x2c2c23a87470b32 0x1f3c3ea85cf0f8e 0x2af4044845f0f86 0x1c8c09080708057) (w 0x23c400e88c709c2 0x15dc19f86f50a3e 0x15341d683a51492 0x12843b48a0b0c42))))) (q (q (q (q (w 0x17dc27d84f3093a 0x149c29787d3078e 0x115455e85210bc6 0x2c2c3e5802b0fb2) (w 0x1d1c23987c30f9e 0x1f542e787c708ea 0x1f62165c08908be 0x2a3a1afc02b0bee)) (q (w 0x282c4a380590242 0x145c532833f1542 0x12742508769164a 0x1f0c3e78b0b08aa) (w 0x14ea1bac47508d2 0x1b143e989450aca 0x11541ba84db09e6 0x1f3c2e787c71616))) (q (q (w 0x24c43e943758f86 0x13ec1ba83bf078e 0x1f6455e82cb06be 0x1f1c58587cb0056) (w 0x117c04487d50b9e 0x1f42165c7c30f9e 0x2af416583770bee 0xae3e5802b0fb2)) (q (w 0xaa165c68d162d 0x117c3ea80891652 0x2cb2044c5fd0057 0x2604309435f8b82) (w 0xde629685e886eb 0xf1c1d6c54f1489 0x1016223827687ff 0xffc245c5270fa5)))) (q (q (q (w 0x11543e8845f0a42 0x2c1c2f543ff893e 0x2a8426e85c10da2 0x7fc112822b0266) (w 0x1c8c2aa85890f7e 0xefc1e383c90fa6 0x16343c387c10036 0x1d1c279c45f0056)) (q (w 0xddc22f843d08ea 0xffc24f84550fa2 0xf1c2a78a8a8a47 0xb24539453b893e) (w 0x1efc3a381330aab 0x1ef42f5828f052a 0x117c01586010b3e 0x16661b48aa48ab3))) (q (q (w 0x1f4c587849f0ab1 0x16343e884550a76 0xac1ff87c10f0e 0x1f2c04487d90a46) (w 0x12321ffc7c30762 0x251447d88a30886 0x110e1e384db0d8a 0xffe01585f507fd)) (q (w 0x15dc37689450ad5 0x127c1bb83c70a9e 0x14843e8845f0916 0x23ec211848c8917) (w 0x183c26d870f0d22 0xddc1e3854f13ba 0x2a82211c43d093e 0x1e9c2c182a30ad2))))))))) (q (q (q (q (q (q (q (q (w 0x6c27983bf0e8e 0x163422f87870f82 0x127c3e883770056 0x1534264401b8fb2) (w 0x163423184610d22 0x295c24f83770056 0x9f42e0843d0036 0x16cc21187d30be2)) (q (w 0x1f443ec848b0bd2 0x6e22f802b0b1a 0x153c22184410d45 0x148429387d3078e) (w 0x1ef2151c49f06ee 0x4cc1ba82c90c02 0xa5414787470f7e 0x17a42f885b304fa))) (q (q (w 0xa8c24f845f0056 0x117c3ec801b0f8e 0xac1ff85f50fa2 0x149200dc0890f96) (w 0x1be436c85bb064e 0x77e0ef864f0c96 0x138205ac0b51511 0x23c427042a38266)) (q (w 0xac00d80c6864f 0x16242b18b1a8037 0x14b401443ff8b06 0x108e22f802b0036) (w 0x145a220c2d50609 0x13e4571444386c2 0x23ec38d86b08917 0xddc31b860f0e1e)))) (q (q (q (w 0x1f0404487d10a9e 0x16cc3ec858d0f0e 0xa423e84230bd2 0x1f2422f801b0056) (w 0x1efc4ad83748993 0x13242ff802a89e7 0x5440ac84f28993 0xf2c39184f10242)) (q (w 0x16cc3ec84c9077e 0x108c2f8827d0bd2 0xac00d802908fa 0x54c4b0442388be) (w 0xffc55244c98242 0x14c42f485f10b82 0x1f0c21187d30d1a 0xa423e8b350f9e))) (q (q (w 0xffe22f801b0056 0xa423e836b09d5 0x108e22f801b0056 0x13ac27683ed0991) (w 0x1a1445087928993 0x13b426483ed02a6 0x2243e8854f09d6 0xd5421185f104fa)) (q (w 0x1da424e845f08fa 0xac00d8029094e 0x2261ff87d90f92 0x54e014847d07d5) (w 0x54c3e985ff0111 0x6c01583ff093a 0x16f41bc408988be 0x6c014847d0112))))) (q (q (q (q (w 0x163a00dc45f0056 0x1f542e787c708d2 0xb342cb402b8bce 0x36c0708afc8113) (w 0xd561c283b882a7 0xae01586030f91 0x288413b809512bd 0x234c28f87890326)) (q (w 0x1f0c27d83798696 0x1f4a1f5c01b0f8a 0xfac1df83d5075a 0x1f143e787c31616) (w 0x14843ec84550036 0x2ab401587d10bce 0x49c57f402b8faa 0x1c8c50a8a9e875b))) (q (q (w 0x49c09887bf0ed2 0x4843e587470266 0xae01587ca87d7 0x1f0c58583811381) (w 0x2ab400d87c50f9e 0x108e2b0833c87ff 0x145a1ffc3ff0fa9 0x1e2408e445f8696)) (q (w 0x13260908a3b1462 0x6c3e2845f1559 0x1f0c1ff84fb0faa 0x1674513402b8056) (w 0x1da43de80e1055a 0x282c09885fb0c6a 0x188439186d10582 0x22941eb83a509b6)))) (q (q (q (w 0x17dc27d8379077e 0x1f2c00d87c50a5e 0x2c2c3ea802b08aa 0x11d43a387c30f9e) (w 0x13ea1ebc5e30bce 0xffe3e1845f0bee 0xac00d87c507ae 0x1f221ebc7d5155a)) (q (w 0xae01583d70bf2 0x9c428f89a509f5 0x114421687890bda 0x1f1c53d834b15b6) (w 0xf5e3ea87c30b9e 0x2b92279c42d0679 0x1a7c1be45238696 0x12241eb437d9242))) (q (q (w 0x14ee015801b0f8a 0x2ad420a88cd12bd 0x173c3e38a7b0696 0x14ec3e4801b0f8a) (w 0x15ea015c02b0faa 0xd1456d453b8d9a 0xac54943458666 0x93c0b0402b8faa)) (q (w 0x15662fe802a849f 0x15e22b5c3650775 0xc14290858f83fe 0x6740ef45978bd6) (w 0x67612d85770af6 0xc1a0efc3bf1295 0x1efc3b4828f029e 0x18043de82c9059a)))))) (q (q (q (q (q (w 0xf44391825b8582 0x16343c387cd033a 0x183c365896f0fae 0x153c36387110c2a) (w 0xc1a0cec7d90fa2 0x23ec3c8459d851e 0x54c12d86150e1e 0x17fc3e486010f7a)) (q (w 0x16ea0a9c01b0f8a 0x1f5a12dc6930df6 0x1f4c3e8854f02a6 0x136c1df83d10e46) (w 0x1f2c3ec8559033a 0x27220cec7d30056 0x17d40ce439d873a 0xefc54a419d8056))) (q (q (w 0x18542ea8ae7148a 0x23ec38d87110c1e 0x15662a786c50d8e 0x1f142ac81df09b5) (w 0x1f4446487d30036 0x17fc2fe87bd0f92 0xac0ce87d90c02 0x30c510419d8f96)) (q (w 0xac2fa819c83bf 0xf440a98722833b 0x153c4ee8153877e 0x1d1a2acc5fd0fa2) (w 0xefc29184df0992 0x54c53344c99296 0x17b42f885b30a42 0x17f43e8854f052a)))) (q (q (q (w 0x13243e3845b0e8e 0x1f1422a87d30ab2 0x54e3eb87d90036 0x113a264caf10b75) (w 0x1f2a2acc417017a 0x17d40ce802b02a6 0x148c3e241538056 0x11943a384550036)) (q (w 0x1f2c0ce85d312e2 0xe7c2c1415382a6 0xf542938909033b 0x1f3c3e18b0b0c6f) (w 0x2a8a325c01b0f8a 0x120c13b82c1019e 0x16cc2df85a30c26 0x15543df828f0bd6))) (q (q (w 0x1f2c26e86c70e22 0x4cc4c3464f8a4e 0xfae3e5874707d6 0x160c53281eb1541) (w 0xf5446b85c10b3e 0x11ec14a833d0bd6 0x17f42cc864f07d6 0x1ef429387cf0f86)) (q (w 0x1f143ec864b0c02 0xfae0a9802b0036 0x26721c0c381076d 0x14c43d3464b87aa) (w 0x258a327c33d07b6 0x17f43278aa107aa 0x149c3db8b2f06be 0xfac32fc7cf0f86))))) (q (q (q (q (w 0x54c015801b0f8a 0xfac22a865e87d7 0x1f5c00d87c50056 0x22b436843eb82a6) (w 0xac2fa83ea8cbf 0x6c4a587c487d7 0xcf420581de8d17 0x1f0c34583d507b6)) (q (w 0x1f140a9802b0f9e 0x11408d402b8036 0x174c01588ca808b 0x6743d3402b87d6) (w 0x6762958a1682a7 0x17f41dd83650f4d 0x13821f5c3db0662 0x1a462bb868b8d9a))) (q (q (w 0x117c290894b077e 0x113424c83bc8d2f 0x1f2c1a5869708aa 0x153c556801b0f8a) (w 0x1f2430187d10fa6 0x12663e5802b093e 0x172c3eb852708bd 0x126400d87c50f8e)) (q (w 0x127c3e4860309f6 0x1f543e187cb0056 0x12663ea85cf0fb2 0x147234bc19314d5) (w 0xeea34dc193069e 0x17fc24c469f869e 0x1f2c3ec849f0f92 0xe941bc44998056)))) (q (q (q (w 0x17dc50584fb0c42 0x2c2c2f385e30a5e 0x172c3eb83d707fe 0xde63ea87cf0f86) (w 0x1f1a1ebc4290839 0x6c3e2837986f2 0x12843b48499093a 0xffe3e5802b0f92)) (q (w 0x1a8e28b836d1169 0xffe3ea85cf07fd 0x6c3e2834b134d 0x10244cd833c8d53) (w 0xd2c3e787c303be 0x13ec22f894b06d6 0x1f141ff87c30d52 0x77e3ea8aad0036))) (q (q (w 0x77a1ffc3471619 0x17aa0efc4990bea 0x15f224cc52f0526 0xf4426886a98d9a) (w 0x1f1c23a85228d63 0x1f542e585cf0fae 0x1f240ef83ad0e8e 0x1f2c01587d9093e)) (q (w 0x31a0efc01b0f8a 0x77c3e5802b093e 0x173c1bc40c78fb2 0x127400d87c50faa) (w 0x1f242508769018e 0x31a015c7cb0056 0x31c2fc802b0bea 0xeec1b18aaa8057))))))) (q (q (q (q (q (q (w 0x1f3c0158b35121a 0x2ca400d87c50f86 0xeec1b180290faa 0x1f140158b35121a) (w 0x13ac3e187cf0036 0x1f140158b35121a 0x31e3e187cf0036 0x26f20efc0b90231)) (q (w 0x6c3e28b35121a 0xac0e087c30f9e 0x173c1a287c686f3 0x130c1bc43458b1a) (w 0x279a063c02b018e 0x6c3e28b35121a 0xde601487c30f9e 0x2a4a1d6ca7509a5))) (q (q (w 0x148e556802b08de 0x13aa37cc8ff055d 0x2cd44868523075a 0x6c3e287c30f9e) (w 0x27421d6c0c70056 0xac59a890d06fe 0x1f0c3e7801b0f8a 0x25321bfc3ad155a)) (q (w 0x6c3e28b35121a 0x12d40e087c30f9e 0xdfc2758aad0056 0x1f0c3e78b35121a) (w 0xac1d6801b0f8a 0x134c4f384ea8383 0x6c3e28b35121a 0xcc406387c30f9e)))) (q (q (q (w 0xac0e087d50052 0x31e0e087d50bfe 0x1f520e0c23b04e9 0xd1423f437f8a46) (w 0x24343ea837f09d6 0x1f3c00d87c5166a 0xd1601580c70f86 0x17a21bcc02b06f2)) (q (w 0xd1401485bd0ad6 0x1f3c59a890d06f2 0xac00d87c50f86 0x252c4654029818e) (w 0x1f3c59a890d0052 0x6c3e2802b0f86 0x17b200dc0c70bf2 0x171431040298b8a))) (q (q (w 0x31e21b833c8057 0x13c4277847d08fd 0xcf41d48582868b 0xdfe293851686f3) (w 0x276a1d6c3d313ad 0x152c30445238bfe 0x15ae21985c88a97 0x14ec26846fb8bd6)) (q (w 0x4ac369453b87a2 0x3842474723895e 0x8404781648e8f 0x1e1e060811e8ed3) (w 0x1b3a0e1c49f0385 0x12bc48546cf895e 0x23d4590478985a2 0xb3430a4791893e))))) (q (q (q (q (w 0x1ea651b8b208f27 0x1b6a3d9c631137d 0x184a3dec465050a 0x1f0e16782f504b2) (w 0x1f2616488dd1641 0x1f2e26184bf0679 0xbd23e6c4a114c1 0x5ba3e7c2c304fe)) (q (w 0x289a3e8c2010406 0x81c3c847d38942 0x2ac08f48ad826a 0x23262148418918f) (w 0x75e0fd81d703f9 0x232e23b82cb13ad 0x46a466c21f03f5 0x23ae07588d3827a))) (q (q (w 0xe3a490c4291509 0x23f4246438f8736 0xc2a498c4dd0737 0xa5c183429d853a) (w 0x88451e429785ba 0x257e16e830692b7 0x21e08780870225 0x25e24b0c1450615)) (q (w 0x6cc01a496381c2 0x26844dd40d381a6 0x26ea0d9c2cd12f2 0x17a249fc3d1127e) (w 0x1da422849719622 0x180c1c64981889a 0x237646e82f6930f 0x1e8a4cdc3d708a1)))) (q (q (q (w 0x2340b4499d8182 0xef41c783ba9343 0x7f402181d6871f 0xeec45b8450934b) (w 0x269e0688486916f 0x1ece10687b31641 0x7f24eec19104f1 0xef2505c16702ca)) (q (w 0x56a513c3170632 0x4cc3aa4a29843a 0x28de2fe886e9463 0x114251eca910f45) (w 0xd361a689d30852 0x81c43883e30e65 0x3d44ca4a458412 0x292605d8118932b))) (q (q (w 0x29463a980bb0e89 0xcf2529c34b0a3d 0x266c2294a578692 0x26fc36684e294c3) (w 0x299e4b3888489c7 0x117a535c3a307f1 0x288253ac5070a12 0x22de1a589c1116e)) (q (w 0x1142330c66103e5 0x1cca1b2c36d06ca 0x2a260a28a8580c2 0x1dfa01ac06d0069) (w 0x121c227406d859a 0x236646c894c9517 0x253605f80b911dd 0x6140e04a93823e)))))) (q (q (q (q (q (w 0x18d40e0c1f30556 0x2fc4d04a958cd2 0x47a54fc27904ea 0x149c28c4aa184e6) (w 0x9dc048811e9547 0x108e4b484229557 0x2ab61dc838313ad 0x26606f809901fd)) (q (w 0x1cea06fc5310b05 0x1a42557c84300c2 0x12bc26e4691878e 0x1cf410d8806956f) (w 0x3c0048698957b 0x83c3804ad39102 0x243c54ad9842a 0x2b7e00987e9001e))) (q (q (w 0x125e24b842b0839 0x1e32572c18f03f9 0x2004004800f0026 0x16241d2898895cf) (w 0x84c0fd49898b0a 0x3bc079878c95e3 0x2bf651c835295eb 0x2bfe0d681a703ed)) (q (w 0x9ea586c42b0831 0x72c0eb4b118122 0x69c0fd4b1783fa 0xf444214b19835a) (w 0x12843c24b1b8792 0x50c08e4b1f893e 0x2ca621484869647 0x2cb63c184650e85)))) (q (q (q (w 0x2cd643384650ea9 0xe361c6849b0c11 0x1f8259cc25d04f5 0x11cc0694b3b80c2) (w 0x58a069c451004e 0xeca0b1c62f0daa 0x39c524447386ee 0x13bc1d381128dab)) (q (w 0x3bc5244b3d8986 0x271c012899a9493 0x267e077899e9337 0x9ea59fc0c31259) (w 0xa7c0044b41831e 0x4440ad4b438532 0x2d1e4d0811e968b 0xcc419b841d1515))) (q (q (w 0x1ddc25788689517 0x18441c4b1f963e 0x18439c4b498e62 0x2d362da888c9697) (w 0x2982266c4310999 0x27cc2694a618c02 0xb4c1834b4f89da 0xaf615e81fc96a3)) (q (w 0x2d4e198833309a5 0x27ea4b9cb1f12e5 0xa7c1854b1f96a6 0x1194098853a96a7) (w 0x180427d851896ab 0xfb419e4b578c0a 0xcdc1fa4b5987ce 0x2d761e384de96b7))))) (q (q (q (q (w 0x2a925afc2d70609 0x2d86199832b0d1a 0x2cda5b1c5270b09 0x1a342754b3781c2) (w 0x2d9e1bb849096cb 0x2d3a5b4c3ef0679 0x14d25a7c4ed086e 0x2dae2f381b506da)) (q (w 0x19bc0c3816d0479 0x6403f862b0cb2 0x19cc0f982ab055e 0x6fc179867f115e) (w 0x19cc01c82ae8cdf 0xbcc337867f16db 0x6fc5b6466f837e 0x2dbe0df853c96db))) (q (q (w 0xee25b8c52f0a31 0xa3c2204b7387c2 0x131c174862096eb 0x2de6147827496ef) (w 0x14d24c0c0251301 0xa3c2f84b7b86d6 0x116422e875696fb 0x1d8c22d887488bb)) (q (w 0x11943a9445d88ba 0xa2c1854b7f909a 0x2e458881de9703 0x13b41b580c69623) (w 0x92a5c1c4f113e6 0x16a613085a9012a 0x2e16199833707ed 0x2e1e4b889db09d6)))) (q (q (q (w 0x2e2607880f502c9 0x2dfe22e8b7f10b1 0x9d25c5c3771121 0x24b44774b8d84c2) (w 0x21bc22d875c971f 0x1d8422d88729723 0x83c17183049727 0x9d4046824a972b)) (q (w 0x15bc3104b9784f2 0x2c8a5ccc337097a 0x72c0fc4b9b8162 0x2e7e0e981f8973b) (w 0x26242f584330845 0xad413a44238be2 0x6ac0fd4ba1972e 0x3bc5c74ba38362))) (q (q (w 0x2e9606188d101e6 0x26225d3c12d0f21 0x4c3754ba98a66 0xa6443c8b43001e) (w 0x17c45bf4b43853e 0x120c2f44bab88aa 0xcd4286833b0a12 0x19440008186975b)) (q (w 0x149436b86d90cae 0x172000c5010332 0x274427846518082 0x1a345ac82328db3) (w 0x2ec61e384e0975f 0x23de163812d11ed 0x2ece19883370905 0x1da227dc31d09f5)))))))) (q (q (q (q (q (q (q (w 0x111c49047698636 0x125e0498496888f 0x25322b8c50b0ae1 0x53414b49218186) (w 0xa5e18c839c829b 0x37a1cec0130e01 0x2bc51543db87b6 0x1c060628b40815f)) (q (w 0x279a4a6c3351629 0x23445494b1586d2 0x1aae18986aa9527 0x96a581c0071605) (w 0xc441be425b8a0a 0x2d062848b8286fb 0x2dda3c4c12d0f11 0x5dc5d44b7782fe))) (q (q (w 0x27b600289ec9707 0xe7250ec17f1439 0x181c530439d8306 0x148e2fc852294c3) (w 0x29f24f6c14513d9 0x4cc3de4a7d859a 0xe2e4c3838a8f7b 0x2c024c3c7e915bd)) (q (w 0xb441ba4adf831e 0x2a9e0028aa69753 0xc125dac8f109b9 0x1d025dbc28705be) (w 0xc125dcc8490792 0x275c5404bbb850e 0x2efe1bb87ae977b 0x47a506c0b91419)))) (q (q (q (w 0x2e2408f4bc18126 0x2f1612f82769787 0x2f1e284850b0b09 0x9ea5e4c0e703bd) (w 0x5925e5c0b90492 0x2f3e0078bcd8306 0x1db25e8c3c715a1 0x152427d4bd3824e)) (q (w 0x146451c853497ab 0x2f5e14b84ee8a6b 0x77a506ca0d0025 0x23425ecc0b91582) (w 0xfdc2754bdb9712 0x2f7619983370856 0xb925efc05700e9 0x189429242e58276))) (q (q (w 0x2f860d28b968c4b 0x27b24afc13b12bd 0x63c0b24be3807a 0x2fc5054be5953e) (w 0x9a42f54be78172 0x1ccc1e5883a97d3 0x17ac130827697d7 0x2fbe4f284fa97db)) (q (w 0x90c5f8c19104e9 0x3c0098a0a97e7 0x3c00986c297eb 0x2fe64428bf78012) (w 0x2b0257ecafd0a3d 0x2f9c5554ac18172 0x8e25fdca2717ca 0x16b427d4bfd94ca))))) (q (q (q (q (w 0x30062a7853a97ff 0x2c47789211269 0x30162e7884c9807 0x25d42414c0790e6) (w 0x302e1bb85409813 0x7da606c49f1015 0xdc40194c0f8396 0x30462348a8086e3)) (q (w 0x9da609c22316e9 0x130c4e84c15816e 0x22042da8888982f 0x16d45694c19910a) (w 0x3c00986c31206 0x7ba60ccc190012 0x5aa02dc56d00b6 0x141c004800f0026))) (q (q (w 0x307611f839c9837 0x3c60fc01302c9 0x83c2204c218306 0x309621685c89847) (w 0x309e39e83cb1089 0x30a63c184a710cd 0x26464dd8991137d 0x114c49a83631391)) (q (w 0xf40f749c9889e 0xdac1b485f09857 0x91c11f85c886d7 0xafc0458276985b) (w 0x6240fd4c2f848a 0x9e40c68c1c9863 0xf7c2c44c1d84ee 0x1bee37d8b7c9867)))) (q (q (q (w 0x15ac2f84c358a66 0x30c4ee4c378bd6 0xa241498c1a9873 0x30f62a7875c9877) (w 0x294621e80c114a1 0x30fe05c80bf0e89 0x1d6c00780130e89 0x1baa620c75b0012)) (q (w 0x21e4009800f0012 0x4c00481669887 0x3c0048796988b 0x9d2623c83f0026) (w 0x149c2f54c498482 0x31360b282749897 0x3c00482230306 0x14342e2839d0026))) (q (q (w 0xc141118a4b1896 0x311c03080169497 0x313e009800f0012 0x313257bc52115ed) (w 0x3c1ce80130012 0x60c2e98a6718a3 0x314e52582df05c6 0x14cc2f5861f0339)) (q (w 0x17aa0cecc531496 0x6fc4d5461f8b7a 0x292e59d87249357 0x314e41d837710b9) (w 0x67262ac0610e49 0x184422419d851e 0x172c3614c578e7a 0x4c004869918b3)))))) (q (q (q (q (q (w 0x88c2868265001e 0x67450b85850c42 0xa1c5fb4a178bea 0x4c2e58ad297ef) (w 0x1e8a5fbcbf7050e 0x316e00780130012 0x317609581270e39 0x13ec5fb81a70a31)) (q (w 0x317e2e5876097ef 0x2606002800b1301 0x21cc630c5cb10e9 0x2fde2858bf698c7) (w 0x2194632c5cb10cd 0x285c2b38bf698cf 0x285e2fa85f7033a 0xbec5fbc61b0b09))) (q (q (w 0x31a6007801685f7 0x316a3d5c7ab0239 0x13ec3d54c5b90da 0x161418085f50bee) (w 0xbee17d8a170c32 0x1eae17d8bf70609 0xc1a50bc5cb10e5 0x4c5694bf785be)) (q (w 0x31b61b9853e98d7 0x2c3a637c5cf10a5 0x13b413b83df0892 0x186c30e824b0b06) (w 0x5241838bd905be 0x145c18b82fb0bf6 0x318c2fa85f709f6 0x20da30dc5f5033a)))) (q (q (q (w 0x146230ec8450b9e 0x1994631c1f3030a 0x199a638c1bf0cee 0x4845d581f3176a) (w 0xc1c05880c3030a 0x8ec160827704ea 0x135463882b1055e 0x172c3c04c71837e)) (q (w 0x31c42508c738f06 0x31c40708c7298e3 0x22342e5888e98e3 0x17dc27d819d18e2) (w 0x186c00d81ff0bea 0xbec17287ab043a 0x1fbc2e587f085cb 0x17ec2fa819d05ca))) (q (q (w 0x17d42fc819d18ce 0xbee1f1858885cb 0x20ea30dc1450611 0x82417b47ab950a) (w 0x16ec33886fc98e3 0x17c211ec255047a 0x16ee24085ed1682 0x19c628685090bd1)) (q (w 0x1bf64dc88a11009 0x185e2768617169d 0xc22450c54f16dd 0x1be42484b4f8442) (w 0x31ce2e6884a8df3 0x216a488c91104f5 0x1284257884b0bf2 0xefc087877511ee))))) (q (q (q (q (w 0x31d60a4811a91ef 0x1a4a63bc3b9106d 0x3a44774c798952 0x71263ec11b18f7) (w 0x248408e41c58076 0x7160e281f298ff 0x320610882170f35 0x2e5a63cc4ab18f1)) (q (w 0x16e40b14c838b1a 0x18920b1c6110b6a 0x640c34c85833e 0xd6c270418783e6) (w 0x14d22bbc3cf0aee 0x2bea643c5191746 0xf1c4d94c8981d6 0x15dc24f84ab0952))) (q (q (w 0x25bc47889bb137e 0x1a0434286870e22 0x1aaa254c54f05ee 0x184c21285910102) (w 0x212c24f8a23091a 0xf3c1e38837070a 0x19fc47d8373109e 0x61a040c6810e22)) (q (w 0x12ae31483858cae 0x7422c8c3bb106d 0x176430846578322 0x288e24f84de9367) (w 0x2ed2645c3870ed1 0x184c1ba87170bbe 0x17642eb86da991b 0xe1c1dc46db991a)))) (q (q (q (w 0x323e24085ec991b 0x26225b8c18b16e1 0x21544a88b6303ca 0x1cbc1f8858683cb) (w 0x864109879a9923 0x7940fa85189927 0xf8427841e592a2 0x36c46989fe83eb)) (q (w 0xf7c0a184f0992b 0x32660558982992f 0x14e630a85390921 0x1e6a64dc7090d19) (w 0x288a64ec2dd05c2 0xa644af4a2387a2 0x32865ac84f0993f 0xb9e17382e90f35))) (q (q (w 0x187a174c4a10e8d 0x11dc2764ca38a5e 0x4f408e4ad795ae 0x44e21a8112994b) (w 0x229e4538a6b0771 0x1e6a14ec1410539 0x10cc50e4a6b85c6 0x2d8c62584230be2)) (q (w 0x204c428885512a2 0x2bc0738c7a943b 0x1dd43a9872f15f6 0x31ee0968133026a) (w 0x161c4b483a90679 0x275c1d580748753 0x51c1f884f109de 0x82410388550e5e))))))) (q (q (q (q (q (q (w 0x329e409885103fe 0x13c2654c49f0c25 0x82c4df4cab93ae 0x13c426189d6995b) (w 0x170c3254caf89de 0x29ae16f8a6a9963 0x32ce0a383f109dd 0x1cba1d4c4310751)) (q (w 0x17140504cb580c2 0xe9c1d280870c42 0x275c2408477167a 0x131409e8caf09da) (w 0x214416082c70eea 0x11fc2764b3d9026 0x32e665a8836996f 0x1f2265dc1bb01b1))) (q (q (w 0x4844544cbd8376 0x1ef436d8753197f 0x21342ff884b093e 0x330642c87e30592) (w 0x216a661c3770df1 0x172c42b4cc19982 0x330642c8cc1198b 0x23b227cc4f915f9)) (q (w 0x172c42c48ed826e 0x14e41574cc790ae 0x19cc47d87111993 0x161a665c67f0d02) (w 0xf242a6872f043e 0x137c30a8855077e 0x23c4340871116ba 0xa4c3cd4ccd8d0e)))) (q (q (q (w 0xca43294ccf8512 0x2db4254853e8653 0x19fc38d81bf0a9e 0x12a6164820905ee) (w 0x9f40ff82091439 0x8f2668c2f51642 0x15a458440838106 0x2da22b4c5870b12)) (q (w 0x15a62b483e987d2 0xaaa584cb9f17c9 0x127c2aa4b69837e 0x216c42685ff1096) (w 0x93a5cfccc10fc6 0x93e15782ab00fe 0x45c07480af11dd 0x1cbc14a80b10346))) (q (q (w 0x4cc09a87750ea6 0x2e7c669c121025a 0x214a5cfccc1109a 0x1c444dd8cd58bfa) (w 0x7243cd4cd78d02 0x7ec5f2818903f2 0x9f40ff8bf30346 0x204c66b82f51642)) (q (w 0x2e7c42a87e30592 0x21342ff884b093e 0x12a466a4cd790b6 0x213c4088cd70f8e) (w 0x215442d884d0fc6 0x33044268cd3173e 0x334e0c889e4973f 0x8646678a0d17ca))))) (q (q (q (q (w 0x330440988510426 0x6245068b0897cb 0x2f945ce8ccf03f6 0x2c26660881310a2) (w 0x15d466081e501b1 0x1f1c5848b9f09f6 0x2c260ff894083cb 0xefc09c821117bd)) (q (w 0x22426f872f0eea 0x23ec38888f11446 0x19fc34086870ce6 0xb2413e8ccf05ea) (w 0x2e7c42b8cc10fc6 0x2e7642d884d093e 0x20dc1dc838917f5 0xbdc3c88ccd077e))) (q (q (w 0x212c24f87e30592 0x2c2442d884d0c06 0x1f1c301884b173a 0x23821c4c1e510aa) (w 0x25bc2bc8b9d8a42 0x1f8c16482f70d0a 0x153c5cf84fb0f8e 0x215442d838910a6)) (q (w 0x7963e38b0903ca 0x28721c4c56316c5 0x2041dc4a1d83fe 0xefc1e383cd106e) (w 0x215410482f70f22 0x180c425849f0aaa 0x216c0f2884d0592 0x47a040c7e31982)))) (q (q (q (w 0x254406d851904e2 0xbd433f8673055e 0x330442d82c904fa 0x214c0df8b9f09f6) (w 0x2f7e0f287e30102 0x19fc457895118c5 0x2f7c50e82c905ee 0x2e7c27d8cc110b6)) (q (w 0x1f8c0408853037e 0x20442984a903ca 0x1f8c427881103ca 0x31ec3fd885b109a) (w 0xaba040c84d0ff6 0x17d442b41e59976 0x20442c8a1d8b96 0x324c4a88b24973f))) (q (q (w 0x2045cf894110aa 0x25bc5ce857c97bf 0x17d434283d109f6 0x7fc64082f90e5e) (w 0x9f4144819103f6 0x1484358872e973b 0x249c30f8c8108aa 0x23da493c1ff17e6)) (q (w 0xfc082806f114a 0x17b44d080d90086 0x97c01183530472 0x28e428f817d0b8a) (w 0x249c27d8b9714ca 0x27744a0827503fe 0x2e7c2fb8b9d0322 0x21443e38bdf0aea)))))) (q (q (q (q (q (w 0x1fec42687e31026 0x6d453148f78102 0x298e2fb8080924f 0x93a2aecacf0ab9) (w 0x19bc33f82830ce6 0x2bca567c1bf05ee 0x1b940dc8af38d12 0xd4c27a8b6f005e)) (q (w 0x146428e854d141e 0x6342c2858905f6 0xfbc2c4402f8a56 0x17742bc41b98a52) (w 0x2b3c3378553173b 0xbdc34285cb12de 0x16342e84bdf8412 0x1fc28c862d09f6))) (q (q (w 0xabc15581850032 0x22bc3398b6d03e6 0x17460df82f70cfe 0x1cbc2b3802f0f35) (w 0x17440ff820716c6 0x174c3f187991022 0xbe4298527164a 0x2bb45348cb116ed)) (q (w 0x145c3cd856714fe 0x1dd42fa84fb14ca 0x2c942fb802f058e 0x1f8c40988510a4e) (w 0x1dd4070837a8c5b 0xb9c2a08551078e 0x14bc2cd85790afa 0x1a842e8865b0a42)))) (q (q (q (w 0x6403f862b0c4e 0x25bc0f982af0556 0x22bc339871b16da 0xb0417b867f0d0a) (w 0x8242e987991022 0xb9e3f18853037e 0x19fc45786730381 0x214c0df820905ee)) (q (w 0x31da0e0cccf0fc6 0x15bc34883a5073e 0x131c22a86210a9a 0x1714290852d0bda) (w 0x13ec532879b164a 0x70416387750bea 0xb9c4098851199e 0x1f8c426862d10aa))) (q (q (w 0x189c31d80648383 0x6403f83c707a2 0x7cc15782ab0afa 0x22bc3398b6d12de) (w 0x174433f86850a42 0xdee0df820905ee 0x52c1c1808711dd 0x16439783bf075e)) (q (w 0xcf426884e1098e 0x11541b18b0f0906 0x9f42f585f10b86 0x22bc478867f05f2) (w 0x6140c981f30cce 0x204c42885190a2e 0x18b442a8209109a 0xefc1e3859080b3))))) (q (q (q (w 0x7cc45786ed0afa 0x17945cb81850a26 0x164290852d16ee 0x2154104884d1026) (w 0x1662fa817d0c5a 0xbe42bc85771909 0x22bc478867f0dda 0x2c1c5cb40878cce)) (q (w 0x146429085790dee 0x153404381f3030a 0x1dd42fa84fb00b2 0x7641bd82c70586) (w 0x6fc17381c102fa 0x21541048a6310a6 0x23dc5cf85d30c5a 0x1f8c3cc884f1022))) (w 0x31ec04087fb109a 0x2cc7fb109a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427691501835755520039),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1425454),(14,109962371203209),(15,109412682498185),(20,1139547609419415733),(21,9335174027361385939125),(23,344407132433998665634311289379027914448928),(26,7711639835105849180297),(34,13624410251),(44,1008923977161588822),(45,343044507442768502263795587876567878074506),(54,8855139785649448001595),(62,12349489299),(65,4427745561524495343667),(66,66498742218954119836795020),(68,940939013525403965817992208413),(76,703177750965524787600633831443),(77,8302007728900605739158),(81,123708011389064),(86,102816686481555),(87,10268844167),(90,12349284487),(99,9039931538342447481026),(105,616559126632667573607482916999),(106,15570878639),(108,1433770),(111,1121528814205796553),(130,114363102257291),(131,1026926830597578927),(134,8117414171977224265876),(137,66498926925102680015872140),(166,106115020071065),(169,9298244509318241714379),(170,2332724719933924086383570313297926),(171,1134992872366907451),(176,34458075442046894512341010),(177,63140865400598094615720154376354201634),(178,873790146729820294),(179,873792345753075846),(180,873796743799586950),(181,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(195,11143157505202449629224),(206,139104932995265),(209,16308961427),(217,309519165923766777377276010522),(220,132504641470609),(225,309514329630174497402702397472),(226,747805852612901954708832616486),(232,129205167055014),(234,837765199746654346),(235,1053944579131490442),(239,10738679955),(242,1414226494288781338),(250,1013428677307007121),(282,1080969475564880016),(283,114363102093451),(286,4427745561524495081490),(293,1089973376486105234),(295,6368958896100940945220405467365416),(301,297140974714950986839901093940),(331,1026942225639629000),(334,106114684625049),(336,136904298733721),(337,12986944725439260139545),(350,102816082608283),(357,596758131887771846590951170242),(370,139104396050625),(372,12765583798204147130397),(381,1085495067438088337),(403,1932097572362125344),(404,297140067504086453401722355778),(417,100957333602311148436799560),(418,76473745596118426715701408),(422,968391031765778567),(425,963883583378350214),(426,129207314809039),(431,136905506881717),(434,128107534688406),(435,136905372598448),(437,136903225057464),(440,1049431082355728518),(442,37783211921949166198521888),(444,596757225045801650684908077250),(446,262473514573395310948597170186),(447,136905372745926),(448,1058460275534569670),(450,14352927002824930574376),(452,1121528814138425517),(453,113263389532298),(454,41875590789771370754909655534960590986),(455,1053962173465280650),(461,1589821252104241226),(462,1026919683100868776),(468,72846193342493847952310448),(470,75264044999737504878420162),(491,1089990971155439762),(493,1121528814205788361),(494,8412670175645416308881),(500,8892357580805304238225),(501,1135040712935071945),(511,136904365957321),(514,977399330800861362),(515,12470512451469814947858),(521,1094495120471548102),(524,981902380739747986),(525,1089988771796639890),(526,1089990970819895442),(527,1089990970954113170),(529,41875732783974895613087122125630079148),(544,869297544769175725),(545,127558517137609),(547,119861331779735),(558,1117015863091470423),(559,127558517186767),(569,12322906976431257542726),(572,76472970819346635487969433),(575,9335079445721964413122),(581,1121529913650372809),(587,133055739748507),(588,16712106153),(596,20771479611373918284407259527203119136),(597,6125535304028468298201679662481442),(611,9335079443521531822237),(612,2434178864865468816020628893401122),(614,8265136760400859725980),(615,1135030266232520860),(616,12987016787981636993041),(620,1085473625417687185),(625,2535581007247682056356713288040480),(633,9039931532844889342146),(635,1049456924771680406),(636,8966176083396844109958),(637,16242262243),(639,125903880405126),(647,14430126215),(657,9187523509179930837204),(658,1621361843598065704),(666,1117024664151195814),(668,7708172341677700124820318760296474),(669,34156139337730741036646417),(677,623994928519799479781247369386),(682,616566981956874076480680189984),(684,133605160050835),(685,13429788191944845393964),(686,2515296122368525333366585419956258),(692,616566985757421325704538464401),(693,1135041812513890484),(694,1135039063399416012),(696,1135037413930541228),(697,1135039063399170220),(711,1657421977235587176),(715,911199133549191299056666550380),(716,1135039612953764041),(718,136902151209120),(724,134704335896755),(733,9187491965288492302489),(740,1135041812513849524),(744,21377048495760801021958048180502936780171676762144),(761,1085473625417785504),(779,9039918025895102906524),(781,106115489988753),(782,133055269945422),(783,1139547611231748280),(785,2028448957264014187361744988487686),(786,297137347420929252496962289698),(788,14315123789751604543522),(791,15089887040847405711394),(792,3023169),(793,1932159145617358880),(794,3547451),(795,1121528812796502221),(796,3318029),(798,3318031),(799,3547409),(800,10219946622982417875010),(801,3449113),(802,3547417),(803,3416349),(804,3547421),(805,8892357580805304344770),(806,14647165183078376472610),(807,5111783787106199801156788100366530),(808,918845935957803149),(809,219910379552854),(810,102816082608267),(811,15772115119),(813,222109402808406),(814,3186987),(815,1589806406348177440),(816,1445681871819456550),(818,3481903),(820,3547439),(821,8855450584058294812829),(823,18943669321190374361728578988364128290),(824,16711983320),(825,3383611),(826,3416379),(829,8043483046404751335483),(830,80273610948675),(836,3547457),(837,1661881594719895584),(838,8892357587952331268290),(839,3285319),(841,14942313105852063088706),(842,80273610948709),(843,15168299143),(844,1089951383434608754),(845,15570952327),(846,1080944184179867760),(847,13960339591),(849,9150666049830000468166),(851,1715924790516842528),(852,1589832797848731696),(853,282280555275775397087943393298),(855,702641815480746012),(856,34155991763778151360233489),(857,3383639),(858,3449175),(860,2842945),(861,3416411),(863,3514715),(865,1116972981198831736),(870,3023201),(871,37782510927659966457446429),(873,37783211944482009621430304),(874,118208238690451),(876,68917073721255315042222240),(877,37783396411922745173442592),(878,2974017),(879,3416427),(881,32342381650910976496189482),(885,1053922586415644778),(888,11476926603),(889,32342381650910976496230442),(892,27808651491857247890653210),(893,76171514204269011489194164),(894,8855301942176215605295),(895,11585118278274758623261),(896,118209446797447),(897,11806208973589243494429),(898,34457559077345611443757074),(899,3449209),(900,1121529914053107925),(901,109411771653769707727052827),(902,34156139261156903793066016),(904,3416445),(905,282270278151781429998077952006),(909,3383659),(912,12349259815),(913,37783211944479808718872593),(917,1310747),(930,684627416971264024),(931,12765561280206010277917),(947,1558333438175174730),(948,116009685147786),(963,14429667463),(964,4612122915974116933661),(965,837749804301860922),(966,864771402066083904),(968,309514329630138468605683433504),(969,14020088505352482938909),(971,927821796849270862),(973,963869287847886934),(975,981864992377716826),(977,1008886590141939808),(979,9298244509318241714380),(980,309517654212968340240143351840),(981,1008919575893114927),(983,4612172457219889520669),(985,309519165923712737481087778833),(987,1121529914053034197),(989,1135006073687965820),(990,4464548965583463874585),(993,114859759342597481028821024),(996,37781330205425513064038426),(997,8412728729037172129949),(998,29319808829428677921341469),(999,11806208973589042167833),(1000,122105197422654854925770786),(1001,29319808829438021958082586),(1039,133605160050901),(1103,8264925050529462878257),(1104,109412398870107956040917039),(1105,12322934001327489499206),(1106,1026942225639678146),(1107,8855446083207043825808),(1108,1310873),(1109,9150666047626010296409),(1110,309514329630138468605683425297),(1111,3383599),(1112,2028448957264014187371642338213922),(1113,10066796595),(1114,9150666049830000328902),(1115,125358755668118),(1116,8412692695292820635842),(1117,113813212455110),(1118,3481963),(1119,11806425149669892284448),(1120,8855419025868775497821),(1121,8855139778499468304443),(1122,10738671751),(1123,10336018579),(1124,981904030141407378),(1125,616566986015765833424005963970),(1126,132502896558225),(1127,15100723345),(1128,1761434),(1129,15100780698),(1130,76171514199766513722564816),(1131,132506722082992),(1132,118211393167510),(1133,132502896615594),(1134,19647258443765338347929626),(1135,15101075606),(1136,15571108015),(1137,1121523864993988761),(1138,37782916796570231252451357),(1139,1085491219751624864),(1140,14429716633),(1141,15101026461),(1142,10537353369),(1143,963850593868234838),(1144,3514721),(1145,2892097),(1146,1445708812874547232),(1148,3121473),(1149,3383643),(1150,2892123),(1151,2842939),(1152,1715922041670615066),(1153,1134987379708313724),(1154,76169447916704787734986908),(1155,76472970819351584162988192),(1156,118211460325578),(1157,29319845722916825407553568),(1158,8412728724089973891266),(1159,64080595611984007657504902),(1160,11585302958295141015578),(1161,138555109851260),(1162,869298093920985248),(1163,11946811542),(1164,2892119),(1165,1121530462063755417),(1166,136354475982944),(1167,16644874454),(1168,10134569046),(1169,136353804664890),(1170,102815075868819),(1171,15168118953),(1172,58034342988732405725528122),(1173,986407080079573139),(1174,968356393055764614),(1175,102814740168794),(1176,29319845736440270149992480),(1177,12550586507),(1178,14430003350),(1179,136355683762240),(1180,133055269830720),(1181,1761440),(1182,15101255873),(1183,2535581007247682056356711945732113),(1184,1441967),(1185,16174817455),(1186,3383631),(1187,29319698112943136233275424),(1188,1135044010932404336),(1189,14430109903),(1190,9298280542513911234761),(1191,1139547611231748312),(1192,1121524414682103894),(1193,132504440135849),(1194,8929061886975671803965),(1195,1085473625686253728),(1196,1139543209829310624),(1197,869289846577012881),(1198,1597606),(1199,106115221594269),(1200,106115221553297),(1201,94905289007702009469853725),(1202,134702658117778),(1203,16711983288),(1204,132505715417264),(1205,8855446076609705607312),(1206,8855446081008020537488),(1207,3481969),(1208,76171514204269013838307544),(1209,1135030266030686301),(1210,1080987070167130256),(1211,8855301943827295961232),(1212,94905289007684416478355482),(1213,11806208971939372072977),(1214,11745411121),(1215,7084382987553988771984),(1216,118761685573767),(1217,87971467542675),(1218,9298010295746184970396),(1219,837768498281513018),(1220,9298244509318241452204),(1221,14698373280),(1222,19647258443769736931311642),(1223,132505110683697),(1224,37783101309053563100954672),(1225,1711502556964683836),(1226,1008926723457204320),(1227,1418669620776599584),(1228,9150422825756194070571),(1229,73148055835466941607329927),(1230,8265109701964690702432),(1231,14429937811),(1232,873796744135131270),(1233,14020088509751603503133),(1234,1053944579131490459),(1235,74961665934849711506137249),(1236,72846488503903778604712080),(1237,32644945066126123295170586),(1238,13355929156954310008879),(1239,1950091627960090666),(1240,132506990543049),(1241,14020088512500382269497),(1242,1085491220020134095),(1243,1080959577744744497),(1244,1080943079768596527),(1245,14020088508102268911676),(1246,13960339657),(1247,13577366650333239574576),(1248,14430101706),(1249,8412728729038447247554),(1250,7084252354570109820987),(1251,118211594215559),(1252,8412710711340798935190),(1253,8855301946026721869968),(1254,927847080649941009),(1255,9039931536143424225474),(1256,8412728726839155589314),(1257,968389382498336903),(1258,123709823778973),(1259,9187505493132019597506),(1260,7084387452663326171179),(1261,76171514204269013838266580),(1262,12349464726),(1263,136903694680169),(1264,1121515066820534441),(1265,616566683083154481839636349067),(1266,129204361674891),(1267,119310971953353),(1268,1085491219147604166),(1269,106115020226720),(1270,62871522186868501603516555),(1271,9298280542513307254996),(1272,14698152075),(1273,123709555318944),(1274,136905573728361),(1275,106115489931424),(1276,106115221528736),(1277,123709823721632),(1278,594281645907247056202786668688),(1279,8043744272225300602907),(1280,15100756113),(1281,977398780709625990),(1282,113812742299787),(1283,12550668445),(1284,123707608735891),(1285,873794544776331398),(1286,1026921881654329491),(1287,14027399334),(1288,1121520016703504534),(1289,11806479192865420607517),(1290,10738704523),(1291,133055940337760),(1292,13356005721448725102666),(1293,76171219020335037466517712),(1294,139102583201878),(1295,129206845071506),(1296,118211594543254),(1297,106390084321065885076029457),(1298,15234949258),(1299,1695939),(1300,596754805312387332284288794768),(1301,10268885137),(1302,14698127505),(1303,84672664223889),(1304,8043465016613079097377),(1305,16175087785),(1306,114852565094406983399596124),(1307,133605696028768),(1308,15168250022),(1309,1261601),(1310,8265109706912493027424),(1311,132506252337350),(1312,106115489857585),(1313,106113609998385),(1314,67707557569739948162424879),(1315,12953239697),(1316,118210050654355),(1317,927843787483856943),(1318,136904768684201),(1319,13577312604388260962352),(1320,968357492902936600),(1321,124259244040358),(1322,1562802403186180128),(1323,8412683688093364576450),(1324,97318121816214),(1325,106114818842790),(1326,116010826219667),(1327,136904366031017),(1328,968382784086392978),(1330,16711958697),(1331,15369437304),(1332,8560307181378587918530),(1333,9335016377732847435862),(1334,136905574195416),(1335,129206576603275),(1336,1445717609772875824),(1337,616566981956874076480680198176),(1338,15369691343),(1339,72846451628433328431497410),(1340,123709354016928),(1341,118761685926095),(1342,4612203982417885093917),(1343,136905372827856),(1344,136905573990593),(1345,1932094823784398874),(1346,1008885487811289135),(1347,15101075609),(1348,8265010628267090763823),(1349,5030636812392518036413970671386770),(1350,123708816728209),(1351,544757697290793403921059741836),(1352,14429716615),(1353,10335895638),(1354,130873008645351149733797930),(1355,8117414157133615824923),(1356,1441249191900184608),(1357,282280554205720108030715330578),(1358,1378165815056424978),(1359,106664977285258),(1360,12013854874),(1361,136905372745894),(1362,1135039612953690313),(1363,981886983818403975),(1364,133603213639846),(1365,12349259923),(1366,616563056637849639414262153355),(1367,1080977169931173935),(1368,4612208486017445355549),(1369,133055269683246),(1370,14497276039),(1371,12987070831177165439005),(1372,1310855),(1373,72542670448848202592682128),(1374,8929021365024385925136),(1375,1085473625619144864),(1376,12349300883),(1377,118761685434451),(1378,972895731106390183),(1379,9187564040476864209106),(1380,34155991687204313848217632),(1381,2744641),(1382,1932097572630626384),(1383,11053877420448739295343392076275634496818538364960),(1384,264948488215900815754013491232),(1385,8929034874177625145458),(1386,11806353092076122865689),(1387,75264524628598618993475744),(1388,564559297937638673671957897362),(1389,8929206035155875692742),(1390,132506319511753),(1391,8929061897423448850567),(1392,1085473625686147217),(1393,136904366022857),(1394,11745443975),(1395,864790096045736000),(1396,72846193360509896198996128),(1397,1089990971088363721),(1399,132506990485680),(1400,132502896615590),(1401,1950160347839561760),(1402,864793943195304000),(1403,136901546647657),(1404,136902151209136),(1405,10537353361),(1406,1017931177355690118),(1407,101716571013289),(1408,1089973375546343570),(1409,16241868935),(1410,136903627710614),(1411,1950160347839463456),(1412,1433649),(1413,9187505488733838868674),(1414,995415378779332754),(1415,8560307183028392280258),(1416,11141382291),(1417,76171514204273961640632536),(1418,14564319433),(1419,837765749569536138),(1420,12416573609),(1421,1080977166776803345),(1422,11806479192865622130720),(1423,9298172442926029996188),(1424,11806479192865622065184),(1425,15100747926),(1426,139104932921525),(1427,10883876259756947619846),(1428,9150593986187641815192),(1429,102815478497427),(1430,9150287705671201398812),(1431,16711876777),(1432,1228833),(1433,9335174030111171870889),(1434,9150566928848098377817),(1435,11621863147636018077725),(1436,101716973633686),(1437,927843781712404497),(1438,626472923812672080538000400443),(1439,118207299010694),(1440,9039954058540412846240),(1441,9187532497135450030186),(1442,37222846487516248348453008865515143308),(1443,873796744336457862),(1444,981897978128842799),(1445,1053921484756082735),(1446,8929278042715825545322),(1447,869298093786661009),(1448,869297544769216672),(1449,1121502421899878560),(1450,36574175493945280184918033),(1451,127556369473702),(1452,8412728724089973784721),(1453,8265100726655300206736),(1454,12987016787981905813536),(1455,1139516821147680944),(1456,9298244509317973418185),(1457,136905372827824),(1458,72846193360509896266252482),(1459,12765628834750780792858),(1460,11585037196439035723823),(1461,131957033476281),(1463,13355929156955920621615),(1464,136904365695145),(1465,123708951314577),(1466,1121502422638133421),(1468,136902151127206),(1469,1117024664621293736),(1470,136904768684225),(1471,1117015867252736089),(1472,106114684625056),(1473,9298280541963685331113),(1474,1080981022584717456),(1475,41875732786451682386022610691887317136),(1476,986394982230483078),(1477,9298212923638247186507),(1478,134702523916454),(1479,675620217716523094),(1480,8634085116382599127127),(1481,8929233021562488823895),(1482,1139516820946280621),(1483,1089973376754548902),(1484,626471413208890032881357258924),(1485,1843353),(1486,13577348635934797013040),(1488,1089975026021990566),(1489,15637799081),(1490,118210050441302),(1491,309514329630138468605683433501),(1492,37783211921949165929889821),(1493,8560298174177856389209),(1494,1121522216330772632),(1495,4624946526731039330177480918401192),(1496,12987016787981637378080),(1497,1008925627905581208),(1498,1932097572630626336),(1499,139101174407344),(1500,9298086833846011830353),(1501,106115490029744),(1502,75264635309063060177043649),(1503,37782916841612276182507549),(1504,14161199251),(1505,986394982230442118),(1506,103916198338710),(1507,16175112368),(1508,10738704531),(1509,16308813971),(1510,54408008319316225365721222),(1511,68915413320611904489668742),(1512,279806791223248859707182989344),(1513,7084252339176946802713),(1514,16242204843),(1515,68917073730262514229903520),(1516,12349341843),(1517,986406528914612358),(1518,72543851184605551442641040),(1519,164715443105640113801238258308418000666656),(1520,8929061902373264695465),(1521,62871522186870151340761227),(1523,106664373182602),(1524,1121523863249158325),(1525,8265069165717538734161),(1526,1121523862913589398),(1527,1089995916138823819),(1528,12349489327),(1530,68915929865478614002499718),(1531,1139516820946329760),(1532,1116991675178483832),(1534,75264487726085127491911824),(1535,15705333939),(1536,309519165923789311318398599185),(1537,107212182732886),(1538,123159664549984),(1539,133055941099616),(1540,594278926709731764407953981584),(1541,13355924648408021327914),(1542,9298023757610624966720),(1543,1058442681200779430),(1544,1121530462063993025),(1545,1121528811319943341),(1546,118209849475225),(1547,68917073748281861346967709),(1548,76171477310752275358351477),(1549,124806650757288),(1550,1026923531727110294),(1551,564559297457987292910505246854),(1552,8412526040113757872262),(1553,869297544769167533),(1554,1135041812513841332),(1555,8929151952371149840465),(1556,9150566931049000927325),(1557,71333560125763489681858699),(1558,1135041810500378803),(1559,846779546632274067),(1560,11812593833),(1561,1085495068646301872),(1562,623997044361412274516124926121),(1563,9298280542513306992820),(1564,14429913263),(1565,136904432885932),(1566,8633760842366491402264),(1567,83573018279960),(1568,810742502202212376),(1569,1053941280395296874),(1570,68915929865476964667949194),(1571,927840490828922958),(1572,101167217819795),(1573,136905574195384),(1574,7158165460797076095110),(1575,68916372587334733495664687),(1576,8412589097106416173224),(1577,8265123242997524987979),(1578,837748700830187567),(1579,1089984369185931311),(1580,1116972981198831731),(1581,1008905284121591904),(1582,684626314707345437),(1583,133051108499480),(1584,136354475171936),(1585,11142878379882154680362),(1586,136354072518746),(1587,136355683975258),(1588,564555065922452710034360025104),(1589,8929251051358054056050),(1590,1630414672786972714),(1591,128657222688874),(1592,11806425149670160719904),(1593,119861129715802),(1594,15101075610),(1596,122408351372412926619615298),(1598,7895927125809529143382),(1599,10738548822),(1601,837770697841623155),(1603,1117024664151253158),(1604,12550643857),(1605,8080624277619236724887),(1606,120410483581067),(1607,1121530462734844057),(1608,72846488508411774398808080),(1610,8302016735541581013019),(1611,1085491219751624857),(1612,87971467567251),(1613,75264598474123358590607554),(1614,7896075762190894997590),(1615,136902151151773),(1616,68917073725761113021481105),(1617,1139547611231355049),(1618,15100780694),(1619,75263934269661439043444783),(1620,14020088509750865256508),(1621,75264044999732556740444320),(1622,111225787599529898594918417),(1623,75264044999732556069077149),(1624,626472924550663518751311913154),(1625,132506252443793),(1626,963849490866495535),(1627,76472970819351583693226144),(1628,963883579619328047),(1630,51686190767310239200182298),(1631,1253409),(1633,264946977058585754074440089626),(1634,133055269249110),(1635,136355683942486),(1636,63145348290970494991996903881989120026),(1637,794795288101094706618315530266),(1639,1121513967375974486),(1640,435603305391518325511301041460389377073184),(1641,15772016779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20612f826304e9 0x362043cb091641 0x1fec3f18c95197a 0x215c58485ff00b2) (w 0x1f1c42d88590b96 0x1642ff8c948297 0x81c64841c18fc6 0x15342ab8acf03fe)) (q (w 0x1643cc884f1022 0xb9e3fd87e30592 0x22f4387816316dd 0x19dc33982030402) (w 0x6fc16482af0f92 0x2f7c42a82e70382 0x20442c685fd10a6 0x1f8c1648799109e))) (q (q (w 0x216c0a588590ff6 0x23ba0a5c859198a 0x4f45e48b0313ca 0x180c42580890eea) (w 0x1a0433988fb0e22 0x215c0c880870cfe 0x1f8c42d80590bfa 0xfc465c41638ff6)) (q (w 0x158c24e8a7f136a 0x16cc13e8ccf06ea 0x149c46585e90be2 0xb2402c881310a2) (w 0x52c3fd87e310b6 0x31f2101c1630f8e 0x2c0c09e82e79792 0x180c42580890eea)))) (q (q (q (w 0x1a0438888fb0ce6 0x2c8433f85fd10ae 0x80c42a80590412 0x1fec42d81630f8e) (w 0x32543f141638fc6 0x1cbc10689be8407 0x275c1f283e710aa 0x4f465784ed077e)) (q (w 0x25bc24e84a70eea 0x204c42886851996 0x16410180870592 0x52c3fd87e310b6) (w 0xdee425816310a6 0x329c3e481c10c11 0x1f8c1bd87c7037e 0x52c42d80590ff6))) (q (q (w 0x7ea0e0c16310a6 0x14844a8854f0b1e 0x1a144b7819111c2 0x13ec429814b10b6) (w 0x1f1c2ff808702c6 0x7043fd87e310b6 0x2d8c0ff85d0810f 0x22842a6885512a2)) (q (w 0xaac2c9859b0c22 0x1a04339871b0e22 0xb243cc88110cfe 0x214c3f181bf0ba6) (w 0x216c164885719a2 0x58c0a587fb0fc6 0x21e0e080870bfe 0x21a0a5c859143a))))) (q (q (q (q (w 0x80c0f241638bee 0x1f8c33987fb167a 0x70602c80870296 0x19cc59e8c95055d) (w 0x1fec0e087c7037e 0x52c2fb88530fc6 0x21c2fc8059010e 0x79658482f68383)) (q (w 0x9f42a6802b172d 0x254458482f90af2 0x13140c888e10a42 0x79416082c70eea) (w 0x1f8c37680590ff6 0x58c04385f509f6 0xae0a581c10cfe 0xbdc104802f10a9))) (q (q (w 0x21c02c87fb167a 0x58c3f1802b0f8e 0xae0a581c10cfe 0x2e5a017c3771359) (w 0x6fc63140878312 0x58e4eb84ec8297 0x31fa02ccb9b00b1 0x1d4c0928775142a)) (q (w 0xac3fd812100b2 0x16621185848057 0xa2c64e8b4f0f35 0x32720e0c02b050e) (w 0x704183830b044e 0x29ac5a741c18056 0xac143828b0f36 0xc2c1138a6a83cb)))) (q (q (q (w 0x79601581e5060e 0x80e3c085b50f09 0xdee2e685cf1131 0x2fe21cfc5cd0e7d) (w 0x173440443af8b9a 0x154629582fa8847 0x225a2b7c1fb0035 0x79c5b1457787a2)) (q (w 0x173c3c0458f83da 0x166e2e7889a8b23 0x2c6c39683c70e75 0x17462e788928b6b) (w 0x30b22f2c52f0a39 0xf2441c4627886e 0x18ae26e84e1093e 0x17ac218836d0905))) (q (q (w 0x2734393462d8bda 0x1a462e588848c77 0x1a860c1800f1889 0xa6e2e2829b0bd9) (w 0x31aa3ccc6310af1 0x82452747c79102 0x240078c4c909f 0x23de2e6884690b3)) (q (w 0x26b642786cd16b9 0x1aa61e386a916b9 0x27363a0849f0e61 0x28765ae88f3117d) (w 0x1ac2527c3c91159 0x3843b94a638a42 0x6345cb4a6b9072 0x2bb62e68782959f)))))) (q (q (q (q (q (w 0x17c2584c27d04f1 0xe7c3974b1b8a4e 0xc7418b8516873f 0x21942508780967b) (w 0xdee1bd8cc696db 0x1dd25b7c3af0f35 0x4c6344aed95da 0x12bc3c04b778012)) (q (w 0x2f7e6518ace973f 0x313242cc39d10b1 0x6a413c4be582d2 0x26664cc888e8353) (w 0x15425f9c5cb1089 0x9343e845518456 0x4b409a871e849b 0x2fee2e787ee8fa3))) (q (q (w 0x5562488155091d 0x30b6420854f1085 0x2124622c0610e81 0x318e030871e989b) (w 0x3c00480130d5d 0x16462c8877498d3 0x1a72517c0e9145d 0x31ae00780090026)) (q (w 0x1eb443d88271161 0x224424f88609163 0x31ee2e08c4a98ef 0x35a640c7190c25) (w 0x173c3fd41a98352 0x32462b28a7e990b 0x1612649c5cd0ff5 0x78c3504c9583da)))) (q (q (q (w 0x1fc40df888e9947 0x1e0c4b18866994f 0x32ee3f8888f113a 0x32f63f681bf1115) (w 0x8ca628c18318a1 0x2d3a660c17902fa 0x88c1824cc585aa 0x1d7c0998804998f)) (q (w 0x3c004879e9997 0x21f4635479f8026 0x33362e6889498d7 0x333e3a88465108d) (w 0x1fc23cfc85f0f3d 0x119438e4cd188ca 0x137c66783c90e7e 0x17343974cd589ba))) (q (q (w 0x23de47b883699af 0x33663a981310e5d 0x1c7a5bbc73716ed 0x317662e87430262) (w 0x2272211c2890845 0x1d2266dc76508ca 0x12bc3c14cd199a2 0x1dcc257884899bb)) (q (w 0x137424f8bb899bf 0x149c5be4bb989c2 0x225c257877e99c3 0x335424f8cda99c7) (w 0x1d9422d885a99cb 0x8841168c6a99cf 0x337666e889c99d3 0x211a5dccce51771))))) (q (q (q (q (w 0x31cc4334bf397e6 0x33962e587c698e7 0x33ae113814f16a5 0x6940d88aa90df5) (w 0x22aa554c28b02f2 0x137426f8ccf078e 0x88c5b748ab89aa 0xebe1d78c9c999f)) (q (w 0x223a2f9c28b0be5 0x24fe39f8895127e 0x31cc3ba896310a5 0x32ec2e689231226) (w 0x33be616884899db 0x33c63a881270ee5 0xf1c666cccd10a9 0x33b433c88f109b6))) (q (q (w 0x33ce26a89730bfa 0x33d63af81270efd 0x185267bc081172d 0x28267cc849185a) (w 0x10e6084810f0872 0x33ee11082230b69 0xe7267ec5c70905 0x8841814cff94ce)) (q (w 0x27e60a789f88607 0x340617082dd0f3d 0x31dc431820b1801 0x3006305849f139a) (w 0x702567c179159d 0x2cd431541c1829e 0x33545dc89cd10d2 0x16bc2028a808c57)))) (q (q (q (w 0x14442d844058b42 0x178c28b45a18bd6 0x144c5be4bb9889a 0x16842cf8bb90892) (w 0x340e202827716f2 0x341613984490a3d 0x13da683c51308a5 0x168c54085eb1a0a)) (q (w 0x10162028d030b5a 0x13de1118c950609 0xcf4228851311ad 0x5fc56e8223090e) (w 0x340e21985b0992b 0x13744e68c010aed 0xb745e7457789c2 0x2f3e4fc814f060e))) (q (q (w 0x1142600c20b09c5 0x1540884d058d46 0x256e0a7895a9a13 0x29d446c85ab1169) (w 0x262246cca210696 0xcdc2434d0b8a56 0x33966728bf89a1b 0x1cfa5cfcb9f1135)) (q (w 0x1bea687c73d0b96 0x1cf2688c28f17da 0x2882689c8450792 0x294c1c64d15882a) (w 0x121c218833709f6 0x254229844f06c6 0x2c0413d800d0122 0x345e2e58892871b))))))) (q (q (q (q (q (q (w 0x34161a58a751a09 0x34663f981bf1121 0x29ec5758c8b1211 0x117c35188b516f6) (w 0x1a8e29a834b14ea 0x2e3a484c5cb1135 0x22525bdcb010326 0x6345d04c8b9a2e)) (q (w 0xa2c114830502f2 0xa2c0bc8c349a2f 0x346e2e58894986b 0x331a68ec34b08a1) (w 0x2460f4cc785c6 0xb9260fc00f0306 0x2eec13086210afe 0xd8c243457f85be))) (q (q (w 0x22e268fc44f08a6 0xd2c4e08d218632 0x16a4608841c9a47 0x2ed433c4c11812a) (w 0x34961478404976b 0x5de0bb82291a15 0x342e009816516f1 0x349e01184491405)) (q (w 0xef2694c5a30bd5 0x317c3b14d219a42 0x34ae2e5876298bf 0x344413480cf0b39) (w 0x149c6258b7d0df6 0x33041348af89a5b 0x2d362a78b4c9a5f 0x1462358c20b0d61)))) (q (q (q (w 0x28d2698c18d0362 0x1a6435786eb095e 0x31a251ac9030d3a 0xb541814c698ef6) (w 0x1cdc1ce82768607 0x137466c81310186 0x312c5fc84650b9a 0x1b4438c86130b66)) (q (w 0x310c24f81bf152a 0x7fc4c38c410f76 0xc2c16082e11a02 0x17fc09d895f060e) (w 0x120a620c5fd02ee 0x312c69285990b7e 0x2ed2680c5fd19c2 0x13544b98ced16fe))) (q (q (w 0xe7419d8d1e976b 0x30c13b82430b5e 0x13dc2d78d069a4b 0x30c692827704f2) (w 0x349662e8bb489ef 0x5dc27b85ff1882 0x5de26a8d010bfa 0x2b4c06185cf1939)) (q (w 0xc1c12582e104ee 0x13de09d8bc912be 0xd8c4d8854306fd 0x10cc061848306d6) (w 0x33842938c4b1a22 0x216c044884a8a87 0x26c63f188570eea 0x2b4e26a854306f5))))) (q (q (q (q (w 0x1c943a086ff0e3d 0x1b4431a80611692 0x25cc62e8cd517e6 0x310613b823b09aa) (w 0x11442148095143d 0x9dc620834b1442 0x13dc5698a1f8186 0x5dc2a186031a2e)) (q (w 0x112424144f789aa 0x166468885438866 0x33842938c4b06fe 0x13dc1bd8ad389f6) (w 0x2e7a620c4d502ee 0x2f0a5cfccdd0b96 0x31040618279126a 0x5dc27b86091606))) (q (q (w 0x13de2e6885282ef 0x296e52d85ad1a61 0x5dc55d818d0616 0x2d52620c13b03e2) (w 0x2bdc3914b558a9e 0x1df4166820b0afa 0x1fac448888b0e72 0x12bc6318cde8e47)) (q (w 0x2a544df806c95ef 0x8140b0406d837e 0x95403f873b0aae 0xabc4dd86150a0a) (w 0xc14160861316d2 0x6fc57b806d03fe 0x81631a85b50b1a 0x1dac3f684af1801)))) (q (q (q (w 0x8162da82050e4a 0x9563af845b10a9 0x222c39c83d10e45 0x1c7c1e8877e8e47) (w 0x30064dd886295ef 0x1fb266ac963059a 0x2bdc66a872507a2 0x1c7c105877e99bb)) (q (w 0x335631a806d19aa 0x33543928cad0fd9 0x58266ac63519ba 0x7cc2a9819904a2) (w 0x15f420182b1055e 0x38410583d10af6 0x1e1442d889705d2 0x1fcc3a08d1910d2))) (q (q (w 0x1c443918cd5110e 0x19a431a88fb12de 0x1b4436286cb0d8e 0x13544b9858d0aee) (w 0xefc1dd85b482c3 0x100e5c8885284a3 0x1b1c4b7871119aa 0x94426f86d10d96)) (q (w 0x17b42d182750a26 0x58422a8ce71756 0x13542ff840512e6 0x310462e81770bfa) (w 0xb342ea861282c3 0x1df444786b1095e 0x8143f5888b0e72 0x1c44365896f0da2)))))) (q (q (q (q (q (w 0x31342da84e10d8e 0x2ed406188d8840b 0x113a202c5fd0bfe 0x2dfc06182770b5e) (w 0x584202820508aa 0x31742fe817709aa 0x116c3f141619882 0x153c47242058e92)) (q (w 0x1d0c22d87748b47 0x1dfc105806c91b3 0x2d52036c71f0efa 0x1fac3f687f10416) (w 0x752472c7490e4a 0x23943f941d58de2 0xc2c5f08aba8de3 0x5dc0f8813b12be))) (q (q (w 0x27d43584b5582c2 0x184c449873d0b66 0x16444d882cd0b9e 0x1b1447d86d10c6a) (w 0x25cc26e86c70e22 0x304468349f589aa 0x30c13b82791a22 0x26c44fa859a97c3)) (q (w 0x1b4431a86c70e22 0x25cc26e86c511f6 0x1c444d88bfb09aa 0x1b14363863511f6) (w 0x13544b984dd0da2 0x23c412884de8b37 0x317416686130e2e 0x2e5c28988d9040a)))) (q (q (q (w 0x2eac2f685b31a5e 0x2f842cd845519ce 0x7c40bb816118ba 0x9465aa84d512e6) (w 0x9445aa8161143d 0x180c128837b0c06 0x34bc2f5425182c2 0x1ac43bf459b8df6)) (q (w 0x164c44949b18e3e 0x1c8c3098b691376 0x1b1c31a896f0e22 0xb3426e86d10d96) (w 0x1ac444b4723895e 0x1ac43f649f58e82 0x26c44fa87230e4a 0x1c7422d872e8e47))) (q (q (w 0x1c5c47884df07a2 0x236425782cd0c26 0x2ee41028ce704aa 0x2e5c2e48513085a) (w 0x11542f685b31a5e 0x7c42cd85210e46 0x2d5412884fb18ba 0x1b22e4c16102ee)) (q (w 0x2d3430a406d95ee 0x1b41668613127e 0x1b2c363896f0e22 0x322c5cf84dd0da2) (w 0x2272036cc5d11ca 0x1822036c06d1212 0x30c13c893517b6 0x2c0c2e4806d16fe))))) (q (q (q (q (w 0x5845aa825109aa 0x25bc656406d82ee 0x1b2c39f8895111e 0x58627089130b9a) (w 0x5de08e80bf17c9 0x89c0c142518346 0x2854128830b12be 0x120a2e4c14513f2)) (q (w 0x17ac2d084290a5a 0x33b22d0c24306be 0x136c36887238c6a 0x3e411b88d9877e) (w 0x2ed46798cf10236 0x239626a897316fe 0x17f406185a10bfe 0x90c040826904ee))) (q (q (w 0xc2c110822d05da 0x68c0a284d5060e 0x2a7a2d0c06d0b92 0x7022e4cbe50326) (w 0x285434c893b0b9e 0x1b40a28bc91572 0x1142a5493f8b42 0xcdc5f2857313e2)) (q (w 0x14b42888483065e 0x2f142f685eb0186 0xbb40ea808104d2 0x16741858221045a) (w 0x1160a28bd91572 0xbb45e280c306f5 0x514183830b0442 0x1b42d0893f008a)))) (q (q (q (w 0xc2022c1f109aa 0x22a2018c0d70352 0x2482022c0450282 0x2e3a036c6c30b9a) (w 0xa3c361806d0b9a 0x1b609d8bc9008a 0x1b206bc13b1429 0x1b609d80d71572)) (q (w 0x1b462e85ff1769 0x17f4022828d051e 0x23dc0b08cb481af 0x31742fe84050b6a) (w 0xa3426a8b7f00da 0x35a0b0c045051e 0x145468141a98186 0x156413d84531a3e))) (q (q (w 0x34944968249082e 0xa3c14684d50bfe 0x17f40d4804500da 0x1df4017877283ab) (w 0xbc424432f8eee 0xcbc3c9889110d2 0x1b1c38886c50e36 0x144419b8c94865f)) (q (w 0x161c577858507ea 0x14564b9832f0a9a 0x16bc1fa83371a3d 0x153413d858715de) (w 0xa3c146832f0a2a 0x17fc4b985fd0602 0x317426e8a4b0a2b 0x17fc4b98011051a)))))))) (q (q (q (q (q (q (q (w 0xa2c007806d09aa 0xc045e388b7050e 0x6a40ea80d7008a 0x18ac28a8cd08a97) (w 0x2f1c00788b70a96 0xa3c14384d50bfe 0xa340368c5d0516 0x440d480450602)) (q (w 0x1dea0d4c0d703aa 0x1eec3cf8c4312c6 0x10c6154515801e 0x18d42a6851511a2) (w 0x25cc31586d1065e 0x58437884050bfe 0xa3c14384d50bfa 0xa340368c5d0516))) (q (q (w 0x754022830105fa 0x16bc287406d8352 0x2fc0c9827b01ae 0x24ec06b406d80da) (w 0x256c1d7406d80da 0x7b446c858681af 0x2dfc06b898512e6 0x24ec1168ae109aa)) (q (w 0xa3414385fd0bfe 0x514022828b051e 0x2f3429a40d780da 0x2f2450a816b12b6) (w 0x2ae4145828f050e 0x3c40ef4161828a 0x9c40b585348353 0x51455c811d0172)))) (q (q (q (w 0xa3c14580d700da 0x3447241d5808a 0x17fc0a2828d03aa 0x35c2fe806d02c2) (w 0x51449d8045051e 0x224433406d80da 0x22743c1889901af 0x1b41bd41618fe2)) (q (w 0xe320eac045051e 0x24d458186031786 0x1c1437f41ed8186 0x1fbc2db85b905d2) (w 0x172c1018c671212 0x58436487070bc2 0x1b1447d86c70e22 0x25cc26f86d10c6a))) (q (q (w 0x2243b0420389aa 0x2cb46688b3508ca 0x1c440b0820319b6 0x1b14363863511f6) (w 0xefc29084df0da2 0x4c2b185870b0a 0x13544b98bc700f2 0x22dc2b189a88113)) (q (w 0x2c040b28a8b001e 0x24d40f686090112 0x2f1c0ea843d0186 0xa34143827d09aa) (w 0xc04090828b051e 0x1b4581813b008a 0x7560308bf28113 0x180c27d8d051a1e))))) (q (q (q (q (w 0x1b4044837b0186 0x1e020f6c045051e 0x172c30987ef059a 0x1c440b085d51212) (w 0x1b1c358863511f6 0x322c68786d10d8a 0x58626a897309ba 0x113c21e8bc116f5)) (q (w 0x1b1431542038186 0xfec3a3834b11f6 0x334459a844f08a2 0x25cc0b08455165a) (w 0x2241bd80c303da 0x1b4090813b09aa 0x226022828d051e 0xdea0b0c2e112ad))) (q (q (w 0x1b4022828f1276 0x112036c089008b 0x2b4a022c06d028a 0x2482036c28f0c0a) (w 0x2e4044c6990b9e 0x1cfc030884683db 0xe362e78cb8865f 0x64c13d82bb023d)) (q (w 0x504036837a875f 0x101626a80450c02 0x10f406183af1749 0xdc2202c045080a) (w 0x17d41f541b7836e 0xfae0f886fc86e3 0x30fa287c0b314a1 0x89c67445158162)))) (q (q (q (w 0x7060e0802a8a97 0x2d82291c6710a45 0x446014573866a 0x168621e8ba48b0b) (w 0x28522f0c1371931 0xce4165462b8272 0x1b261448bec8597 0x1892378c19d1869)) (q (w 0x10a45ee46258a02 0x1c1e1498bde8dfb 0x15a22aec5030ab9 0xa3c37d456982fe) (w 0x1665e380588df7 0xb2a2c2c0150b09 0x5e438342cb865a 0xea65e383a88e0f))) (q (q (w 0x1b3a2b4c2250ad1 0x34b403646cf825a 0x173c3cd406d851e 0x236616987c70f3f) (w 0x2afc68b828719c9 0x1b626a860100da 0x345c03688d9060d 0x1142028abf0c02)) (q (w 0xebc079892c80db 0x1b40618a490232 0x2d6a036c045080a 0x2fc0f643af8666) (w 0x10162e8885483db 0x3064634854f1345 0x17466218c6b0f76 0x236605f80b902cd)))))) (q (q (q (q (q (w 0xb4c5d0818d0ba1 0xafa2e8c60505aa 0x8cc29a81e31542 0x1c442e883051a62) (w 0x4845bf84dd0d8e 0x180427d8141028a 0x4ec30389730c0a 0x153c39c45d189aa)) (q (w 0x1014358857911cb 0x13744fa86cb12de 0x23961e888e4880b 0x183a484c57d0af2) (w 0x23c438884df11ca 0x16cc48486f50dde 0x115467382551502 0x5040a28121080a))) (q (q (w 0x25cc03686050c02 0x135409d80450c0e 0x2be4169800e880b 0x7b420281ff0882) (w 0x13ec5328141175a 0x17442cd85210c0a 0x1b426a80450c02 0x7b608f81f1028a)) (q (w 0x7b408a82bb04ed 0xa3c1bd41ed808a 0x11430081ed080b 0x2c51a883083db) (w 0x15dc36387110b92 0x22a426a806d16fe 0x11408d80f301de 0x22a462e444183da)))) (q (q (q (w 0x114503898b0882 0x27f4185444183da 0x1b40f884410b36 0x1004480444183da) (w 0x1b0c4778699146a 0x36c07980ef125e 0x281c4c589730236 0x2162200cab909aa)) (q (w 0xc2c1698aa90306 0x10044b3859d17b2 0x1b402284410606 0x1804022860503da) (w 0x1143008405008a 0x3dc4cd85a083db 0x91446883038186 0x1006061827904ee))) (q (q (w 0x9ec15b805b19c9 0x3cc07783031516 0x30c26a88d101ee 0xa2c0a081450276) (w 0xbf41478301050e 0x1b402284010c0a 0x7b4061811d03da 0x17ec022c0450c02)) (q (w 0x1b607087d280b7 0x2cea0f6c28f159d 0x17c42e1848307fe 0x1c9435885210bd6) (w 0x315a15bc4d50fda 0x19a40f981bf18de 0xbf62da84e10da2 0xc0e1dd896b0779))))) (q (q (q (q (w 0x17ac2f885c30905 0x100428983028803 0x135415b82fd07fe 0x67427d8141028a) (w 0xc140ff8b97030a 0x16c0f68c5105c6 0x1141bd828f12ce 0x1cf42e7872e856f)) (q (w 0x22bc376857d07a2 0x148420181bf03e6 0xadc10282551756 0x3144171830503fe) (w 0x259c26a8b97030a 0x6740a08145051e 0x11402d837b03da 0xb7c6608bba83db))) (q (q (w 0xadc2fb81ec856f 0xdec0ce81f1028a 0x69462841ed808a 0xb7c17ec2e3172e) (w 0xa3c4b3859d0616 0xc0c09081ec8607 0x16e022805b06f6 0x23dc197806119ad)) (q (w 0xc0e1138b8083db 0x16a182c28717ed 0x2d1a02dc0450bea 0x1006125800d0122) (w 0x1ac4290845f03a9 0x5140908c8b1a1e 0x22aa0eac05b09f6 0x2cd425082e911fa)))) (q (q (q (w 0x113c1fd834b0bf2 0x11545968cd108a2 0x4ec09080c303aa 0x11402d85fb0282) (w 0x1142fb80450bea 0x101606188b683ab 0x144c54584cd08a1 0x9e45068c510afe)) (q (w 0x4ec0618277198e 0x17d468b85f90282 0x114a220c2e50a12 0x9ec28984511652) (w 0xd9422082870802 0x17ec2fa82e51606 0x30c02284d503aa 0x50402d843d0b0a))) (q (q (w 0xd9604888d083ab 0xa3c13b85fb0496 0x5140ce82b70186 0x1140f881d50bea) (w 0x11602d893b00b6 0x247202dc54f10dd 0x25ca0eac0450292 0x2a5438c89bb0bfe)) (q (w 0x34041668871113e 0x4ec0a281410ef2 0x1f9c2fe886f037e 0x21dc14781f10c02) (w 0x21342e788730bea 0x5060a481d5008a 0x2aea0eacbd90b91 0xa1c5a84401959e))))))) (q (q (q (q (q (q (w 0x121653c84848883 0x3843c244cd89e2 0x1f94253876a8aef 0x12164b484848aff) (w 0x13b22cdc5cb065d 0x1f1a089c4bf0226 0x121427845d1959e 0x1332242c3f1045a)) (q (w 0x11460346ef93ce 0x240078d0a8fa7 0xb4c554818319fe 0x79c14789670ba6) (w 0x5e40d886fa90b3 0x240098bce9157 0x27b2176c2ed172e 0x24845de8b5900a6))) (q (q (w 0x11dc15089671026 0x1f4c2e7828f0bda 0x9a42f5852d04ee 0x216455d82ed04be) (w 0x22ac2ce896703ce 0x7c414781410616 0x2f8c500405386f6 0x14c416869916b2)) (q (w 0x64c296847717b2 0x9a404085eb0bda 0x1f4c1508abb05da 0x21640f3896703e2) (w 0xa3c18588ab0b3a 0x312a029c37b0282 0x1bea176c28f04d2 0x167402982ed0a4e)))) (q (q (q (w 0xbf2029c14106f6 0x259c2ce830b05ae 0x14c182837b051e 0x5044fb40538282) (w 0x1bbe37784f085fb 0x26fc08987230ded 0x17fc37783bf121a 0x214c4098913123e)) (q (w 0x32ea391c1ed0bfa 0x26fc08986f70c6a 0x17fc37783bf121a 0x7b42fe888f1062) (w 0x244c48f87230b9a 0x2dbc11081e9199a 0xa1c17e8045123a 0xc2430081ff051a))) (q (q (w 0x1bbe0298141060e 0xc1c1848287199d 0xbf60a082fd0dde 0x13da377c1a514b5) (w 0x19940f98999037e 0x6142ff8ced0cee 0xb765b782dd0102 0x79c0ff89230dde)) (q (w 0x7c402982fd0c02 0x13dc2fe805289ef 0x27fc25381b289ef 0x214c2ff877518e6) (w 0x6ca332c9131246 0x1e0c6398c2901c2 0x19942e6888f0bfe 0xb8466689131246))))) (q (q (q (q (w 0x180414589eb16de 0xbf40a084f70616 0x6ce02985fd00a6 0x13de02986011245) (w 0xc2c0ff81e705b9 0x17cc30085fd05fa 0x7c402981b30282 0x59457e42dd89ee)) (q (w 0x60c004800f0026 0x13341ef81ec85fb 0xa3448e8573090a 0x5042fe804505ba) (w 0x14c2fa80530366 0x5060c8853480a7 0x6ce3f184590fcd 0x6a16ec54901b1))) (q (q (w 0x250c00d44859282 0x41c143830689ef 0x8540a085071836 0x16b413a4665841e) (w 0x8540a086ef8322 0x14c1bd801b0602 0x1c8e029801b1282 0x2452332c6651281)) (q (w 0x1c8c33247e385c2 0x13da391c0530036 0x21a27bc72300a6 0x22dc3d5408782f2) (w 0x30c0a4814510da 0x23960228a168e47 0x294c68281ab0d45 0x52447246a388be)))) (q (q (q (w 0x34c44a048e58036 0x181427d88e50282 0x24261458ace9203 0x50416ec2dd09f5) (w 0x240448488e5122b 0x6c02287229203 0x85429a472389ee 0x64413a89410b5a)) (q (w 0xc0618081fa923f 0x24043918191123e 0x240449d84f69203 0x2d644e8809a9203) (w 0x2e3a04dc3e7126a 0x30c5e4811901d2 0x295a49fc43d1606 0x255e49a845113e6))) (q (q (w 0x24544b5c2151281 0x247c1808664922b 0x11449e88748603 0x199648084f70fae) (w 0x19940c88301122a 0x199622a8ac28603 0x1f663ec804510ed 0x21d2480c34b147d)) (q (w 0x23943eb80450292 0x2396146830a8faf 0x12cc25a85730679 0x1f5c49d44b38c06) (w 0xfec3a344b589ee 0x19e462986bf1442 0xb3407089630df2 0x21bc42e8973037e)))))) (q (q (q (q (q (w 0x4ec3f387d90ef2 0x6c02280c30292 0x18042ff893b0bfa 0xc044a184f7096a) (w 0x2fe422c8c5a896b 0x23f45b344f78f36 0x1f5e07084a116ba 0x2ba23ecc2e3169d)) (q (w 0x256462d818308fe 0x1140298723060a 0x14242fa8d170036 0xc0425a82e50a52) (w 0x2b62029c3011286 0x9d44a08245047e 0x2f449542e58322 0x14a609887268603))) (q (q (w 0x1c8e3ed81330e91 0x2ec248ac13903bd 0x11c1dc491f91e2 0x249609f89249257) (w 0x1a9e24f86a71951 0x24f613d80951601 0x282a4acc62b0d39 0x3ac3574985944e)) (q (w 0x198417b498b81de 0x266e34488be8cc3 0x266a345c68b0af9 0x138434586d10bba) (w 0x18c445f45dd8412 0x8242ed85df0afa 0x266e294874a8bb7 0x115422c844f0055)))) (q (q (q (w 0x3c4490892c9347 0x3a405887429353 0x279e05c811e9363 0x27ce24f82c90db5) (w 0x7da4fac2191861 0x29720c4c2190312 0xb1c1574095812a 0x10f407a89a883ef)) (q (w 0x27de09c893a9353 0x27e609a81330e39 0x1f443b6812b0e4d 0xbd445982ac8fa3) (w 0x2da2459c6870cf2 0x10744e949fd8476 0x47a1a6c007069a 0x11bc33849d381ea))) (q (q (w 0xc5c18c83b693ff 0xc6c18b844c876f 0x7fc0fc89b6940f 0x30c4d4811e83f3) (w 0x9ec05882a4942f 0x5c40b2816917ca 0x3c44f3416982ea 0x28d604988d0943f)) (q (w 0x28fe284850b0b05 0xaba524c5710b0d 0xc5c45a4a518c6a 0x5ac27f81690656) (w 0x295e104857889ff 0x11442d7851304f5 0x102c53d4a5b889e 0x29e64938ace94bb))))) (q (q (q (q (w 0xcf2545c4671a45 0x11bc23688851062 0x2aa6094871c9543 0x1c7a24bc4970231) (w 0x1d0a55fc125025e 0x5c429a4aa99552 0x8344c8453582ca 0x1dc0f4805c9587)) (q (w 0xb444dd405d80e2 0x9f42d98374959f 0x2c3a569c5f10bd2 0x10dc2d84ae18a4e) (w 0x3cc34e44378856 0x8343924af781de 0x2ca652189be961f 0xcf2561c2d11585))) (q (q (w 0xbca596c87d1052 0x3cc5004b358c62 0x17d452d8a1a9677 0x123c5a44a5b8bfa) (w 0x9f417c867f11f6 0x7e406c82770036 0x16bc1fd849d14b6 0x113c21584d30672)) (q (w 0x36400d41f98bea 0xddc37c81bf09a7 0x200c3fc880b059a 0x7e43ed87fd0eda) (w 0x18042fe85f5093a 0x113c20b80f90086 0x4f40a38149022a 0x36c30084f10242)))) (q (q (q (w 0x7e655f8aa8822b 0x105e3a481250ed5 0x45608a84e71275 0x22444248b6710d1) (w 0x15de2bb886889cf 0x21824cbc997055d 0x4544684a5b9802 0x139c2478a5a822b)) (q (w 0x6a554c7110d76 0x153c5df4abf83ae 0x1ff440187f91016 0x19ea5a3c8050eda) (w 0x19ee35d8aa9091e 0x5923b3c8fb0ecd 0x234413d80e91302 0x28ac3a849818186))) (q (q (w 0x211c16487bd0a1e 0x29223dec83b0ff2 0x243a524c161045a 0x2bbc1ce83a3086e) (w 0x4c0048c1b001e 0x15c44c481b51492 0x13640a78bc713d6 0x17f42fa822d12b6)) (q (w 0x1ccc5f587b2829f 0x1cb221bc7ff10e2 0x136641d87f9026a 0x26022b8ca150f19) (w 0x1564061844f0b5e 0x45608a85f5099e 0x1e8a2acca150f2d 0x290c4dd45af942a))))))))) (q (q (q (q (q (q (q (q (w 0x153c376870f0af6 0x23ec38885389303 0x265c58e867f0d02 0x1d443e5828514d6) (w 0x11c423682c9108e 0x20fc41c87f908de 0x127441d88411092 0x23ec3958b668a73)) (q (w 0x265e272893a9313 0x4e439949eb822a 0xd042398767078a 0x101c35586ad0006) (w 0x184c07280e3084a 0x23ec3888b67091a 0x2c8433f8681128a 0xe8c16483a903fe))) (q (q (w 0x20643d087ff0722 0x133c265887710d6 0x127421e837713d6 0x45429c84310b1a) (w 0x2172071c5f50bfa 0x38e08a80e3132e 0x38c2fe899710dd 0x30c45940e3822a)) (q (w 0xb243958b670d7e 0x2c72072c49d168e 0xb2430a834191f2 0x20043ad854f050a) (w 0x130c3e58b2d1542 0x11c4218849d01ca 0x2d9a072c4e508da 0xa142bb82f50d72)))) (q (q (q (w 0x22743b287cb02ae 0x127407288891016 0x396236847108de 0xa143bb83410f25) (w 0x219c3aa87cb0a9e 0x217c43488630ffa 0x11c4237849d01ca 0x26438240e588da)) (q (w 0x19cc323867b055a 0x16e42db867f0d02 0x1df41ba8b1d01c2 0x1d743e582c9050a) (w 0x22444308803111e 0x11c423680e510f2 0x163424e843d08de 0x3962fe81150bea))) (q (q (w 0x21dc43789f7086d 0x45429c80e5099e 0x38e07185f50bfa 0x3963ae81250ef9) (w 0x38c1a0c1211275 0x1d54092877681c7 0x38416686f8878b 0x121a21bc377080f)) (q (w 0x130e4af814d0bce 0x286c1d4822918b6 0x4ec0b083310746 0x27ac26784cb10da) (w 0x45421885fd0bea 0x11bc02944e581c6 0xb0410d861a8a73 0xbc4dd8beb0036))))) (q (q (q (q (w 0x23ec45e870f1302 0x16de2a7883b0d7a 0x46405d80c10b5d 0x4ec2db8b6701b6) (w 0x217441d886f10e2 0x139429c84cf10ee 0x4542fe85f5093a 0x11d43de40e381c6)) (q (w 0x1364099862b0ea2 0x212441c87f90386 0x7fc2fa84d508aa 0x16be476848689cb) (w 0x2d9c2dbc0db11aa 0x23ec59087fd1006 0x137436886c50d12 0xcc42678455093a))) (q (q (w 0x135426583a30672 0x48447445b98862 0x19ee51887fc8c37 0x16e430d88d5090d) (w 0x132c1d183390662 0x1d922dcc43109aa 0xa0c140889d08ea 0x139c154853f0aba)) (q (w 0x1a2447d871b05f2 0x1b4436282c50586 0x224422a84dd1216 0x260c48142838f72) (w 0x1d9431580af0166 0x48409a81330e82 0x21a440583770506 0x7fc27285b91122)))) (q (q (q (w 0x17f424e85750752 0x132c1d18391099e 0x38c08a843109aa 0x39c2ac42838bea) (w 0x1d4428780af0232 0x48426c81330c56 0x33e438b88f109ba 0x135442487f90592)) (q (w 0x20141e384e28553 0x155c26443918386 0x66c3d6887b084a 0x2c744dd8ca90c2a) (w 0x1c2a212c2c90f86 0x109440289bb0a9e 0x2d9c1bb848d0722 0x1c6c47d86d10d12))) (q (q (w 0x137436387110d8a 0x1ff41648a5a8723 0x36c2e985ae884b 0x23ec26a8b670722) (w 0xe4622a84dd0d8a 0x7fc39c813900e9 0x200c44581c3041a 0x1b1c38884250722)) (q (w 0x1b121c8c45509ba 0x332c1e384db1312 0x1c5a264c1210c36 0x218c21283c7159a) (w 0x2cc4c186ea884b 0x1ce43ae862b015e 0x132440181350266 0x11541c88121084a)))))) (q (q (q (q (q (w 0x262408188d08723 0x225c1e384db0d8a 0xaa41c8889110d2 0x17f42c6849d0506) (w 0xe8c19884cf08aa 0x10c426a84cb0756 0x40e2fa80e3022a 0x313a141c8fd09b5)) (q (w 0x6c410e801b0986 0x53c50d83a902c2 0xe8c19c83310bfa 0x133c09d84310996) (w 0x211a0a7c5f509aa 0x33ec2ea8c470532 0x6b40ff84e30af2 0x183c16083070612))) (q (q (w 0x1b1c4b7871119f2 0x212461684dd0d96 0x311a0b0c8411086 0x1cb44ad8c9f19d6) (w 0x14c23a87510262 0x4ec22a849d02c2 0xb0452084e282c3 0x26244318a5b078e)) (q (w 0x18400d421d8276 0x1a9a154c7e30533 0xc1c2f582c10b66 0xaa44ad87388723) (w 0x148402983911686 0xaa6445813b0d52 0xb841468b43090d 0xaa40ff830b0612)))) (q (q (q (w 0x1b1c388821d10c2 0x135422a84dd0d8a 0xa74635421d8276 0x5364ad814d0a96) (w 0x121c64f8ceb18d5 0xf1c2da895b029a 0x2ca452d414d89aa 0xa3609d898910c6)) (q (w 0x1ce44ad8ceb1885 0x11d464f875d0262 0x1b1410e828d00a6 0x1b1c38886cb12de) (w 0x87622a814d09b6 0x874448898910d1 0x5840a684db0d8a 0x17f424e813b029e))) (q (q (w 0x132c19884cf08aa 0x10c42fa80e309aa 0x1242071c103022a 0x137436288fb0b6e) (w 0xddc2188455093a 0x17d43f589970fce 0x18043f488a50bfa 0x2bc073878a8207)) (q (w 0x2cc3928119145e 0x1f6c0908723026a 0x138c09c8b0e8167 0x1b143f68989078e) (w 0xcc405984dd0206 0x265c26784cb0fce 0x4542188455093a 0x1f842fe87eb0fca))))) (q (q (q (q (w 0x17d407187f30fb6 0x130c26740b38c02 0x6c41118987132e 0x17d450d83a906da) (w 0x1fa445284310bfa 0x26244c041038c02 0x133c3f3813b078e 0x127408187ed0a72)) (q (w 0x1fac2fa87f30fca 0x1f8405985fd0c02 0x2ce300811501c6 0x2ce05980c31269) (w 0x29b2071c1bf086d 0x4bc39941038b82 0x2d4a08ac9f90eae 0x14cc52641198452))) (q (q (w 0x53e0a3893a829b 0x1c620b0c2951829 0x27845a9421d94a2 0x3a4468428d853e) (w 0x16e02d8870853b 0x362017c54f005d 0xb1c37c429f8086 0x176c2ee42a981c2)) (q (w 0x20e4174877285c3 0xe460ff84848613 0xbca1d1c1d30035 0x266c3ff43ab8412) (w 0x6fc3794425822a 0x137447888b2890b 0x132646188048987 0x2b0a267cab50b41)))) (q (q (q (w 0x23e463844e38796 0x139e0048bf489cb 0x1792287c62b0e89 0x16c43b418b8316) (w 0x139627289ba8a73 0x132a0e7c1cf02cd 0x13c2265c3390676 0x15661f6854b828e)) (q (w 0x113a2aec44704ed 0x305c5754497892e 0x2f40b345af8f96 0x26322dbc27b0e02) (w 0x277413d827d0476 0x6b43e345b98322 0x179662b87d48bab 0x33fa307c13d0ed9))) (q (q (w 0x15742d8461b8486 0x101e25384068abb 0x1892353c1490615 0x1aa62be857b03c2) (w 0x184a355c13f18ad 0x10ac4ab46ad85a2 0x99461246b989da 0xbca363ca6d1636)) (q (w 0x17a413e852114e2 0x16ba379c2090bda 0x28b443245af8972 0x1c16257849f0f02) (w 0xf1c439846f0a95 0x152e42283bf184e 0x1c2e28c8ac514d1 0x2d8c10982250bc9))))))) (q (q (q (q (q (q (w 0x26d438584fb0ac6 0x253458982650f8e 0x17c4536814d0d8e 0x1c2e293882d1102) (w 0x13ec0a983b915c1 0x11bc4eb88cb07ca 0x149c41688810e16 0xf961f28c908e17)) (q (w 0x1f1c346856714fd 0x275c536814d0b86 0x149c3858b2507ca 0x2b22385c82d1102) (w 0x17b42f4827d0a42 0x1c8e2fd889a8e2f 0x1cae3c082d112aa 0x1ce617b8c710721))) (q (q (w 0x7ec0f18bd517f9 0x13ea3b3c19101b2 0x11bc4708b870bee 0xa245c685ec8f7b) (w 0x277401183528f87 0x2cbc149818b08fa 0xc2c0f387c68317 0xa3c0ac83030b3a)) (q (w 0x100416b88588fc7 0x2b2217fc28f05fe 0x100629085131612 0x83420087bd0bc9) (w 0x51c2a588070e7a 0x1ae41a581210292 0x11bc0618451089e 0x100638588931102)))) (q (q (q (w 0x17dc27d88e10bc9 0x1c2c4408067170e 0x156455c83528a97 0x152c39e46b9828e) (w 0x25c22a5c4010d72 0x51c2ac84ed08fe 0x3543ea80610e7a 0x211441688810a96)) (q (w 0x2b2409787608a97 0x1ae6106827d052a 0x1cf435c89dd0bc9 0x2d0454046b9984e) (w 0x233c35c88070292 0x224c416854b0a42 0x237c403454b8e16 0x1c2c44985210d72))) (q (q (w 0x17960c885e48d73 0x3545018b571605 0x1ae42f28c570036 0x233c416854b0802) (w 0x2641fe823c8a97 0x226c25386ad0e8e 0xabc0df888d0bee 0x23ec3238711055a)) (q (w 0x31c433f86810ce6 0x1fbc4aa80d90faa 0x3cc0218865024a 0x28044f8878101b6) (w 0x224c2e981470c56 0x1a6420088570e16 0x2c43b080bf0172 0x191e2a58c570133))))) (q (q (q (q (w 0x62c0fd897701b1 0x264323801b0322 0x152c200870b05de 0x2ef41f389ec8803) (w 0x9a416f8647963e 0x28043f189f1007a 0xc2c08382ff0c56 0x201c0a4828f0b3a)) (q (w 0x2e405886990802 0x20b4440854b017e 0xf8411b42df8e16 0x75408382ff18ea) (w 0x524147859d0616 0x47217fc82d1102 0xbfc40381470132 0x1f5204cc70b05be))) (q (q (w 0xeb406c86170de6 0x3d4021872b077e 0x2e434c8a15046e 0x220408e811b017e) (w 0xbfc4038893105a 0x2a72200c70b05be 0xc25383750cda 0x6f42fb805f1136)) (q (w 0x19bc15682af111a 0x3c413e87ef10ca 0x47c06d8ac101de 0x1ec441580790172) (w 0x48417b867f0ce6 0x100409e87810e56 0x224c04c873d041a 0xb7c38582ff100e)))) (q (q (q (w 0x17e27d851e8007 0x1e60c9834f0c0a 0x16e43f741bd9606 0x47c00d80db01de) (w 0x1cac09080b90006 0xbfc4038401027a 0x93a001c2df0e16 0x19bc0df85530502)) (q (w 0x15e41df8a6f111a 0x1ec4415887f0afa 0xeb42538ad2855b 0x17dc53788651136) (w 0x48441688810c06 0x100409e872b0f02 0x1a6438582ff100e 0xdd616f81bd0006))) (q (q (w 0x14640df81850cc1 0x14841ba84fb111a 0x19cc0a18761055a 0xbdc342896f0cfe) (w 0x1a643b387d50242 0x4f439581bd0006 0x224c39e820d0802 0xb7c17f8099100e)) (q (w 0x129c56740038e16 0x1814432889b111a 0xc3f786070bf6 0x1cac17b86810e22) (w 0x1004090813d0f02 0x201c04c873d041a 0x1c2c44982df05fe 0x30c44088b68007)))))) (q (q (q (q (q (w 0x238204cc00306f6 0x315c00d8aff17aa 0x30c13c8099036a 0x13b20dac00306f6) (w 0x6f60a18471092e 0xdec06188cf0bc9 0xa9204cc0990006 0x53c13c825d036a)) (q (w 0x30c0de809904f6 0xe001837b00a6 0x13c204cc8b71089 0x82440341b58752) (w 0x6f60018873008a 0xdec5c982951635 0x1a7c1c38698855b 0x1f0c5cb42df8772))) (q (q (w 0x137c1cc857a85ff 0xdd61e686c50dda 0x5bc0f089df0af1 0x1a4c13e827f0502) (w 0x1bb41ba88bf18e2 0x1ec4415887f0cfe 0xc4398045100e 0x17b429884f284ff)) (q (w 0xb9417f43758be2 0x298c2f542ff8322 0x2e5c2ce82610242 0x9d40ff8abd020e) (w 0x22040c8894105ca 0x21cc022801b105a 0x1154403828f0006 0x20b444082fe820f)))) (q (q (q (w 0xc43980450036 0x41e0838807051e 0x41e0838053100d 0x6c08389431125) (w 0x201c0018873008a 0xb9622485f0820f 0x149c11c806f0235 0x23845b88afd0772)) (q (w 0x13ec0f18043008e 0x1a640c889e503fa 0x277406180b9017e 0xbfe4a0810705de) (w 0xa4c1448b170f8d 0x3621ccc19105fe 0xa4c14487c70392 0x71c1cc43a985fe))) (q (q (w 0xa243e383a901b2 0x21a0e3c2ff0526 0x78c2ea42ff835a 0x9e413d825d03f6) (w 0xdec06180d90322 0x2e3462541c7838e 0x2c43b043998512 0x41c00188730266)) (q (w 0xa040f084aa8753 0x19a417c82f704ae 0x18ac5b644018d12 0xefc1e3884505be) (w 0x134427084dd0e7a 0x1962238c00310e6 0x640c380650c7a 0x10040f9853b109e))))) (q (q (q (q (w 0x1a2417c82810cd2 0x25543c4872280cb 0x41c00188730f02 0xb402680688803) (w 0x1ac41e88625064a 0x136135862c805b 0x13c21c810f0212 0x3a4016873d0272)) (q (w 0x5bc31c840101f6 0xa04160806503b6 0xbe417b827d04ae 0x1b2c344863f12de) (w 0x21fc0de84710da2 0x1f5408388730f62 0x1d841bd83a9038e 0x2e405f8699006e))) (q (q (w 0x30c42b8b930b9a 0x132016c0b10006 0x10e408781090512 0xb6c38387c6809b) (w 0x1c14085889b04ce 0xb042c7890b093a 0x3a409c804f009a 0x215c5c9810710e6)) (q (w 0x2192026c37b0006 0x242c44d84a10bf2 0x21cc3c084010f12 0x215c5c983a9020e) (w 0x13e06180b10006 0x29bc11784fb1a61 0x344c2c48a7f03d6 0xbbc0018873077e)))) (q (q (q (w 0x19629381c7020e 0x14740f5818d045d 0x25a41b4836301be 0x312c58d84330906) (w 0x1b4434482f904fa 0x13c026806509c2 0x71c08382ef10e6 0x2e405f86990752)) (q (w 0x2c400188571726 0xdec01688930a4e 0x158c02c404d8186 0x147427d82710abe) (w 0xfbc1f1835314d2 0x81c5b185890e7a 0x224c293804d03fe 0x2fc061837b005a))) (q (q (w 0x71c3ea8107105a 0x1360ca81f2805b 0x13e23284610651 0x76c02cc72103e5) (w 0x19601681c70faa 0x10843e386930499 0x159c2b2833d0a56 0x22042c381b90b12)) (q (w 0x1ec4415887f105a 0x7fc0e387d5020e 0x13ec53287c681bf 0x149c2af8567164a) (w 0x170c536410994fe 0xc15688568217 0x12bc5d4410f88aa 0x175c3b081370f02)))))))) (q (q (q (q (q (q (w 0x1b1c44c84650bbe 0x21cc087844f023a 0x115401681070006 0x34101416f8c16) (w 0xb4227810b083a 0x1d820dcc5fb0bf2 0x6e444c84650d56 0x43c228811d0696)) (q (w 0x21cc22a816f1136 0xb40e387d50006 0x1e0409c8d12821f 0x1fbc1bb806d128e) (w 0x22342fd8865108a 0x47419f834b07f6 0x114422785f70bf2 0x43c016800310e6))) (q (q (w 0x1b44344897a82df 0x9f4270873d0373 0x2c6c08583bf07d2 0x22040b7837b0212) (w 0x41c0018873105a 0x5be08781c70faa 0x7ae53f81eb06cd 0x1cf43f781390219)) (q (w 0x1b44344897b163a 0x1e040f583bf09c2 0x10ec3e386cf0b1e 0x2c4c36489db04fa) (w 0x149c58d814d14da 0x41c00188731102 0x43c01681c70faa 0x2192086c16f1136)))) (q (q (q (w 0x36c4d48705091e 0x1b1447d811f18ae 0x1f54001887309c2 0x5bc44d810f038e) (w 0xd2c22783fb156a 0x4341bd802d08a2 0x1e0414286ce8407 0x344c09f81390ec2)) (q (w 0x114408e834b0406 0x21cc086837b1132 0x43c01681070006 0x2342086c16f1136) (w 0x1a620b7c78101d6 0xfa462b42039266 0x1f5441688810212 0xf0c193424d838e))) (q (q (w 0x15545908c790d0e 0x7fc422824d1136 0x11a432d88d70c6e 0x22042e985271616) (w 0x21cc415887f105a 0x43408781070006 0x285c432424d887a 0x41c001887313e6)) (q (w 0x1fbc12688991606 0x4e42028c5684cf 0x22043e68781127e 0x1f54083800310e6) (w 0x37a135c7ef038e 0x251c1df83c30782 0x114c422833f06ee 0xb400188731442))))) (q (q (q (q (w 0x219413582070e7a 0x226c2fb888d0bf2 0x71c3ea810f04ce 0x4fc24340df820e) (w 0x1cf406f8429023a 0x219456e826b040e 0x226c2fb85f909f6 0xc3f7824d04ce)) (q (w 0xb40e387d5020e 0x226206fc10d021e 0xb4425786db14e6 0x936083800310e6) (w 0x37c2fd889b02de 0xbe42f28b0881bf 0x344c27086d10d12 0x43c016800310e6))) (q (q (w 0x71c3ea873d040e 0x3ac08f416f820e 0x17ec44d824d0f02 0x8941c4424d805a) (w 0x13ec28e818d0f8e 0x149c4168ae11406 0x8943e3426786f6 0x149c133855105f6)) (q (w 0x2c1c625426786f6 0x192c27084330da2 0x25fc625426b877e 0xd9c08481eb0ad6) (w 0x1cf40b7820704d6 0x1b241268b0304ce 0x43406f837b0a4e 0x21cc4168881021e)))) (q (q (q (w 0x1f5408382ef0006 0x156a06fc02d038e 0xc94084c1bf1642 0x189425587ef0dce) (w 0x67c0f08c1d0c9a 0xbe417b827d04ae 0x14ec36886890cd2 0x21fc44084d10d62)) (q (w 0x41c00188730f62 0x37c44981bd005a 0x2192086c1c70faa 0x5d444d89d3115a) (w 0x1fbc3e38a0d0536 0x9e460e818d0326 0x20b44408b93052a 0x1f54083800310e6))) (q (q (w 0x43e22a802d038e 0x43c0b7cd1d10ad 0xf44016810d08aa 0xc43980df1126) (w 0x2aac125410d8ba6 0x80a087c02d04ee 0x9e40c9810f015a 0xb40018b93052a)) (q (w 0x7bc0258068815b 0x12ac35481bb06ba 0xbdc12b819f0582 0x19a431f896f05f2) (w 0x1b44365854d0d12 0xf4426886b10a76 0x2b40b7404b83b2 0x4340be804b08aa)))))) (q (q (q (q (w 0x21cc3d8887f0ba6 0x224c0de802d0006 0xbbc11a873d0faa 0x315c0e380df020e) (w 0x1cf41e882e11132 0x37c449800310e6 0x12e08381c70faa 0xa9c0e2854f0e45)) (q (w 0x1c840e387d5037a 0x197437481090fde 0x1aa4314862f064a 0x95c0cf81e10956) (w 0xbe417b857b04fa 0x1b2c344866912de 0x21fc34584e10da2 0x41c00188730f62))) (q (q (w 0x37c44981bd005a 0x226a034c1c70faa 0x29bc2fd888d0a9e 0x1892056c0df1126) (w 0x2b42bc8109833e 0x9dc0c982450d32 0x9f412b806504f2 0x1f540de802d0f62)) (q (w 0x21141e783bf038e 0xc4398069078e 0x1c8a032c0df1126 0x30bc16f8865093e) (w 0x188a056c00310e6 0x33405380a9084e 0x2b414a87610196 0xec0dd88b710ae)))) (q (q (w 0x22040d0819903e6 0xb43d8882b10fe 0xf3c1df8899037a 0x1a41e38845079a) (w 0x23c426e86830c86 0x37c44988bf0d0e 0x21cc08381c70faa 0xb3c391403b8006)) (w 0xf3c3d8803b0c4a 0x37c44982c100d2 0x2a60018873020e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4427691501835755520039),(1,16242188402),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1425454),(14,109962371203209),(15,109412682498185),(20,1139547609419415733),(21,117660630597718),(22,16241582194),(23,896306371543924372040243961903),(24,534850550051387489403358281862),(26,7711639835105849180297),(29,411101312200922188902099556880069157003296),(34,12952805423),(37,133050571571232),(38,11142090152090762821673),(39,2312442312143882537836198486360089),(41,2031809),(44,11142662165318599041066),(45,8855491120847081283680),(46,62871669612204502599942280),(47,133056612057254),(50,61150613693025933681966230238296219680),(52,8928764626308776460320),(54,29319808829438023770046493),(60,133054800027783),(62,12349489299),(64,12685058214),(65,4427745561524495343667),(66,66498742218954119836795020),(67,1089973376754507945),(68,1089954132750581894),(74,14161477779),(76,8929251070598030704718),(77,68917073721255861844885649),(81,123708011389064),(84,411101312180473893519462798107977816834080),(86,4908858169708894943892664226824285),(87,10268844167),(89,1094496220117393614),(90,12349284487),(99,9039931538342447481026),(105,616559126632667573607482916999),(106,15570878639),(107,63145348291007673556275872826944610333),(108,1433770),(111,133057081131040),(113,309517351981630540618521763869),(114,8633778871607937736737),(129,1121529914053034165),(130,114363102257291),(131,16241279040),(132,36271648728984866989113378),(133,1139547611097399509),(137,8301994203254759858316),(138,1008889889078911009),(140,1121528811319795872),(160,1117024664151253160),(165,91282459688027047539900463),(166,136905372663977),(167,15101255825),(169,9298244509318241714379),(170,57491443542417847953778846112267059206),(171,1134992872366907451),(176,136903627522201),(177,75264044999739153810210976),(178,873790146729820294),(179,873792345753075846),(180,9150458864450562769030),(181,124804368777350),(184,873791246241448070),(185,873793445264703622),(187,873799493518246026),(193,107214464712872),(195,11143157505202449629224),(196,132502896591017),(197,9187491976285085098153),(206,139104932995265),(209,16308961427),(212,14698152083),(217,8265105217604838694970),(218,72846082662024456953004192),(219,128103306305670),(220,13023694080804202479633),(222,1089933789570146351),(224,963872585375948886),(225,309514329630174497402702397472),(227,16241778802),(231,7158178969948368552070),(232,129205167055014),(234,106664977236106),(235,1053944579131490442),(239,10738679955),(242,9335016373882610393174),(245,136905372598445),(246,1117010369157660719),(250,1013428677307007121),(251,11584848044703789326362),(252,702645114417717281),(258,7896044216647773003834),(270,1715904447336759322),(282,1080969475564880016),(283,114363102093451),(286,4427745561524495081490),(293,1089973376486105234),(295,6368958896100940945220405467365416),(296,1094481374428266634),(298,8855401009271242760281),(301,297140974714950986839901093940),(319,4594292472348289777118545612274406590123343897),(321,1562802403186245712),(326,1121515067424448672),(331,1026942225639629000),(332,11677589521),(334,14429692043),(335,11745321099),(336,136904298733721),(337,12986944725439260139545),(340,27808651491859996669722653),(347,9335133471322622247056),(350,102816082608283),(357,8892389116998885998797),(366,16242204847),(370,9187523502031762817175),(371,963858291724697686),(372,12765583798204147130397),(374,1121528811319959733),(382,68917110610238761711534248),(383,1089973376284745897),(384,120411020517523),(385,106114214789265),(386,139101174407328),(388,856720401243413320762238025787),(407,1117005966950203439),(416,1761313),(417,100957333602311148436799560),(418,76473745596118426715701408),(422,8929206034605582499975),(425,963883583378350214),(426,129207314809039),(431,136905506881717),(434,14429872275),(435,136905372598448),(437,136903225057464),(440,133606837706953),(442,616566985757439349450776002744),(444,596757225045801650684908077250),(445,16644980950),(446,262473514573395310948597170186),(447,136905372745926),(448,1058460275534569670),(450,14352927002824930574376),(453,113263389532298),(454,963883579619565615),(455,1053962173465280650),(456,401454),(460,136905372377254),(461,1589821252104241226),(462,1026919683100868776),(463,136353804320784),(465,129204093018158),(469,11806425149670160793647),(470,75264044999737504878420162),(471,1008923428546789520),(475,13960339651),(482,8043483061248158343201),(491,1089990971155439762),(493,1121528814205788361),(494,8412670175645416308881),(498,1139547611097473229),(500,8892357580805304238225),(501,1080969473349263407),(511,136904365957321),(513,8634085150470546735193),(515,4612095886679368613917),(521,1094495120471548102),(523,6862891440529069260833),(524,981902380739747986),(525,1089988771796639890),(526,1089990970819895442),(527,1089990970954113170),(529,864792845428121664),(530,1008911879848984609),(539,309517351981630540618521722909),(544,106115422920864),(545,127558517137609),(547,119861331779735),(558,1117015863091470423),(559,127558517186767),(569,12322906976431257542726),(572,76472970819346635487969433),(575,9335079445721964413122),(578,264948790484262719457119920175),(581,1121529913650372809),(588,16712106153),(596,20771479611373918284407259527203119136),(597,6125535304028468298201679662481442),(601,76171218993309590941819074),(602,16913465537),(609,3042601628723912698225827109928986),(611,9335079443521531822237),(612,8855301932278463569979),(613,1135033015212941530),(614,74961702814824861019668632),(615,14497276091),(616,12987016787981636993041),(617,1392686),(620,8265069192107898028065),(625,309519165923766788373600247825),(626,309519165923766780676683456544),(627,8412589094907057373352),(635,74961665921321318558793817),(636,8966176083396844109958),(637,16242262243),(639,9150666030033421811846),(647,5792962266562240233496),(650,10134568984),(657,1121523865262686420),(658,1621361843598065704),(660,7084198295981418356761),(666,74962256271182567629209734),(668,9298240005718076661856),(669,34156139337730741036646417),(673,74054971570132142487961751),(682,616566981956874076480680189984),(684,123709555286161),(686,73753441132045579616452786),(692,9187564032778806075537),(693,1135041812513890484),(694,1135039063399416012),(695,11812519982),(696,7084270386566308872256),(697,1135039612953829577),(699,9298140883638609731611),(703,8043618171438351753274),(706,1597526),(711,136905372442797),(712,133055269535772),(715,911199133549191299056666550380),(716,1135039612953764041),(717,1117005966950162479),(718,136902151209120),(720,14429937798),(721,309519165923789306921090285597),(724,134704335896755),(727,73148424815414103248486557),(730,1080977169931051089),(731,64986920942723869862838410),(732,52896038924129104346480666),(733,9187491965288492302489),(740,106664977121418),(744,8929061902373264654450),(749,36574175408367542557073440),(750,299615645240530850851462701088),(752,10537345171),(761,132504104542368),(775,1013415480079679516),(781,8965946380572113043576),(782,133055269945422),(783,1139547611231748280),(786,36271648728982117673140258),(787,1135041811104358579),(789,10537279627),(792,3023169),(793,1932159145617358880),(794,3547451),(795,1121528812796502221),(797,927847086018789423),(800,10219946622982417875010),(801,3449113),(802,3547417),(803,188591534595214669423304122971057881144353603460366475),(804,3547421),(805,8892357580805304344770),(807,5111783787106199801156788100366530),(808,918845935957803149),(809,219910379552854),(810,102816082608267),(811,15772115119),(815,1589806406348177440),(816,19647258394225192691089440),(818,118207567044691),(820,3547439),(821,8855450584058294812829),(823,18943669321190374361728578988364128290),(824,16711983320),(825,3383611),(826,3416379),(829,8043645190835213647905),(830,80273610948675),(836,3547457),(837,34155991763778153507848224),(838,8892357587952331268290),(839,3285319),(840,16644874355),(842,80273610948709),(843,15168299143),(844,1089951383434608754),(845,15570952327),(846,1080944184179867760),(847,13960339591),(848,1026919682631098536),(849,9150675063626324959439),(851,123708011643056),(855,702641815480746012),(857,3383639),(858,3449175),(861,3416411),(863,3514715),(865,1116972981198831736),(867,9298280542513911234771),(868,136904768397462),(870,3023201),(873,37783211944482009621430304),(874,118208238690451),(876,68917073721255315042222240),(877,37783396411922745173442592),(878,2974017),(879,3416427),(881,32342381650910976496189482),(885,1053922586415644778),(887,133605897994415),(888,1121529364297031849),(892,27808651491857247890653210),(893,9298280542513307066548),(894,8855450582408893153424),(895,11585118278274758623261),(896,118209446797447),(897,11806208973589243494429),(900,1121529914053107925),(902,34156139261156903793066016),(904,3416445),(905,282270278151781429998077952006),(907,616567892008618259864667684896),(909,3383659),(913,133053457334386),(924,1441214007528095776),(930,684627416971264024),(931,12765561280206010277917),(948,116009685147786),(963,14429667463),(965,837749804301860922),(966,864771402066083904),(968,309514329630138468605683433504),(969,14020088505352482938909),(971,927821796849270862),(972,1445717610041507888),(973,963869287847886934),(975,963869287847886963),(977,1008886590141939808),(979,9298244509318241714380),(980,309517654212968340240143351840),(981,1008919575893114927),(983,4612172457219889520669),(985,309519165923712737481087778833),(987,1121529914053034197),(989,1135006073687965820),(993,136903694655654),(996,37781330205425513064038426),(997,8412728729037172129949),(998,29319808829428677921341469),(999,11806208973589042167833),(1000,864776900026572833),(1001,1089994269488848943),(1003,279806791223248854758038175773),(1004,1139516820207960209),(1039,133605160050901),(1063,111225344855148633803726895),(1068,9298280515572386455729),(1103,8264925050529462878257),(1104,109412398870107956040917039),(1105,12322934001327489499206),(1106,1026942225639678146),(1107,8855446083207043825808),(1108,1310873),(1109,9298280542510689689769),(1111,3383599),(1112,594245071879327059109264850984),(1113,129360597014754399646646298),(1114,9150666049830000328902),(1115,125358755668118),(1116,8412692695292820635842),(1117,113813212455110),(1118,3481963),(1119,11806425149669892284448),(1120,8855419025868775497821),(1122,10738671751),(1123,10336018579),(1124,981904030141407378),(1125,616566986015765833424005963970),(1126,132502896558225),(1127,15100723345),(1128,1761434),(1129,15100780698),(1130,76171514199766513722564816),(1132,106664104747146),(1133,132502896615594),(1134,19647258443765338347929626),(1135,15101075606),(1136,15571108015),(1137,1121523864993988761),(1138,106114684551321),(1139,1085491219751624864),(1141,15101026461),(1142,10537353369),(1143,963850593868234838),(1144,3514721),(1145,2892097),(1146,1445708812874547232),(1147,136353804828750),(1148,3121473),(1149,3383643),(1151,2842939),(1152,132506252402895),(1153,1134987379708313724),(1154,76169447916704787734986908),(1155,76472970819351584162988192),(1156,133053860495529),(1157,29319845722916825407553568),(1158,8412728724089973891266),(1159,64080595611984007657504902),(1160,11585302958295141015578),(1161,138555109851260),(1162,86321998749841),(1163,11946811542),(1164,2892119),(1165,1121530462063755417),(1166,136354475982944),(1167,15827815375332908326944),(1168,10134569046),(1169,136353804664890),(1170,102814606057617),(1171,15168118953),(1172,58034342988732405725528122),(1173,114363102224523),(1174,968356393055764614),(1175,102814740168794),(1176,29319845736440270149992480),(1179,136355683762240),(1180,133055269830720),(1181,1761440),(1182,1089987120783999126),(1184,1441967),(1185,16174817455),(1186,3383631),(1187,29319698112943136233275424),(1188,1135044010932404336),(1189,14430109903),(1190,9298280542513911234761),(1191,1139547611231748312),(1192,1121524414682103894),(1193,132504440135849),(1194,8929061886975671803965),(1196,8855144300796162654320),(1198,1597606),(1200,106115221553297),(1201,94905289007702009469853725),(1202,134702658117778),(1203,16711983288),(1205,12953444521),(1206,8855446081008020537488),(1207,3481969),(1209,1135030266030686301),(1210,1080987070167130256),(1212,94905289007684416478355482),(1213,11806208971939372072977),(1214,11745411121),(1215,7084382987553988771984),(1217,87971467542675),(1218,932341339932147846),(1221,842258351731556380),(1223,132505110683697),(1224,37783101309053563100954672),(1225,1711502556964683836),(1226,1008926723457204320),(1228,9150639005139001606187),(1230,8265109701964690702432),(1231,14429937811),(1232,873796744135131270),(1233,63475689917244338323857497),(1234,1053944579131490459),(1235,74961665934849711506137249),(1236,120410952917126),(1237,32644945066126123295170586),(1238,279807093454708262015361998880),(1239,1950091627960090666),(1240,698140964698685464),(1241,14020088512500382269497),(1243,1080959577744744497),(1244,1080943079768596527),(1245,14020088508102268911676),(1246,13960339657),(1247,13577366650333239574576),(1248,14430101706),(1249,8412728729038447247554),(1250,7084252354570109820987),(1251,118211594215559),(1252,8412710711340798935190),(1253,8855301946026721869968),(1254,9298140877039728304144),(1255,9039931536143424225474),(1256,8412728726839155589314),(1257,14698070155),(1258,123709823778973),(1259,9187505493132019597506),(1260,7084387452663326171179),(1262,12349464726),(1265,616566683083154481839636349067),(1266,129204361674891),(1267,1261715),(1268,1085491219147604166),(1271,9298280542513307254996),(1272,14698152075),(1274,16174669993),(1275,14429692049),(1277,123709823721632),(1278,11585361481450796834863),(1279,136904567431383),(1280,15100756113),(1282,113812742299787),(1283,14497276099),(1284,123707608735891),(1285,873794544776331398),(1287,14027399334),(1288,1121520016703504534),(1289,11806479192865420607517),(1290,10738704523),(1291,14698602630),(1292,13356005721448725102666),(1293,76171219020335037466517712),(1294,279803768724178326555694850080),(1295,1794195),(1296,118211594543254),(1297,106390084321065885076029457),(1298,15234949258),(1299,1695939),(1300,596754805312387332284288794768),(1301,10268885137),(1303,707149264204210315),(1305,16175087785),(1306,14430134419),(1307,133605696028768),(1308,15168250022),(1309,1261601),(1310,8265109706912493027424),(1311,16175112400),(1314,67707557569739948162424879),(1315,12953239697),(1317,927843787483856943),(1319,309514329630133965006056054801),(1321,124259244040358),(1322,1562802403186180128),(1323,13577312604388730609711),(1324,97318121816214),(1326,1094493471136981199),(1327,136904366031017),(1328,968382784086392978),(1330,16711958697),(1331,15369437304),(1332,8560307181378587918530),(1333,8043708243427744768027),(1334,136905574195416),(1335,129206576603275),(1337,616566981956874076480680198176),(1338,15369691343),(1339,72846451628433328431497410),(1340,133056075088041),(1341,118761685926095),(1342,4612203982417885093917),(1343,136905372827856),(1344,136905573990593),(1345,1932094823784398874),(1346,1008885487811289135),(1347,15101075609),(1348,8265010628267090763823),(1349,1026944424662982863),(1350,123708816728209),(1351,544757697290793403921059741836),(1352,14429716615),(1353,10335895638),(1354,130873008645351149733797930),(1355,8117414157133615824923),(1356,1441249191900184608),(1357,282280554205720108030715330578),(1359,106664977285258),(1360,8302012232500166361208),(1361,136905372745894),(1362,1135039612953690313),(1363,981886983818403975),(1366,616563056637849639414262153355),(1367,1080977169931173935),(1368,4612208486017445355549),(1369,133055269683246),(1371,12987070831177165439005),(1372,1310855),(1373,72542670448848202592682128),(1375,1053944578527281198),(1376,12349300883),(1377,309519165923766788923356061713),(1379,9187564040476864209106),(1380,34155991687204313848217632),(1381,2744641),(1384,264948488215900815754013491232),(1386,11806353092076122865689),(1387,75264524628598618993475744),(1388,564559297937638673671957897362),(1389,8929206035155875692742),(1390,132506319511753),(1391,8929061897423448850567),(1392,75264524619587021289668802),(1393,136904366022857),(1394,11745443975),(1395,864790096045736000),(1396,72846193360509896198996128),(1397,1089990971088363721),(1398,136353804419100),(1400,132502896615590),(1401,1950160347839561760),(1402,864793943195304000),(1403,1080966725309087856),(1404,136902151209136),(1405,10537353361),(1406,1017931177355690118),(1408,1089973375546343570),(1409,16241868935),(1410,136903627710614),(1413,9187505488733838868674),(1414,995415378779332754),(1416,11141382291),(1417,76171514204273961640632536),(1418,14564319433),(1419,837765749569536138),(1420,12416573609),(1421,136905372663992),(1422,11806479192865622130720),(1423,9298172442926029996188),(1424,11806479192865622065184),(1425,15100747926),(1426,139104932921525),(1427,10883876259756947619846),(1429,102815478497427),(1432,1228833),(1433,9335174030111171870889),(1434,1661864000654606384),(1435,11621863147636018077725),(1436,101716973633686),(1437,123707608670347),(1438,1900739),(1439,118207299010694),(1442,37222846487516248348453008865515143308),(1443,5111761502069282085085689812615227),(1445,1053921484756082735),(1452,8412728724089973784721),(1454,12987016787981905813536),(1455,1139516821147680944),(1457,136905372827824),(1458,72846193360509896266252482),(1459,12765628834750780792858),(1460,11585037196439035723823),(1461,131957033476281),(1463,1117010367413059752),(1465,123708951314577),(1466,1121502422638133421),(1467,810742502202146832),(1468,136902151127206),(1470,136904768684225),(1471,1117015867252736089),(1473,9298280541963685331113),(1474,1080981022584717456),(1476,986394982230483078),(1477,9298212923638247186507),(1479,675620217716523094),(1480,8634085116382599127127),(1481,8929233021562488823895),(1482,1139516820946280621),(1483,1089973376754548902),(1484,626471413208890032881357258924),(1485,1843353),(1486,13577348635934797013040),(1489,15637799081),(1491,309514329630138468605683433501),(1495,4624946526731039330177480918401192),(1496,12987016787981637378080),(1497,1008925627905581208),(1499,139101174407344),(1507,16175112368),(1508,10738704531),(1509,16308813971),(1511,4624867290104531573915252033724550),(1512,279806791223248859707182989344),(1513,7084252339176946802713),(1515,68917073730262514229903520),(1516,12349341843),(1521,62871522186870151340761227),(1522,873799492578656390),(1523,106664373182602),(1524,1121523863249158325),(1525,8265069165717538734161),(1527,1089995916138823819),(1528,12349489327),(1529,136355683876942),(1535,15705333939),(1538,123159664549984),(1539,133055941099616),(1540,594278926709731764407953981584),(1541,13355924648408021327914),(1542,9298023757610624966720),(1543,1058442681200779430),(1545,1121528811319943341),(1549,124806650757288),(1550,1026923531727110294),(1551,1026919682631073959),(1552,8412526040113757872262),(1553,869297544769167533),(1554,1135041812513841332),(1556,9150566931049000927325),(1559,846779546632274067),(1561,1085495068646301872),(1563,9298280542513306992820),(1564,14429913263),(1565,136904432885932),(1566,8633760842366491402264),(1570,1134986279256711215),(1571,927840490828922958),(1572,101167217819795),(1573,136905574195384),(1576,1026921882191233192),(1578,837748700830187567),(1580,1116972981198831731),(1581,1008905284121591904),(1583,136355683434520),(1584,136354475171936),(1585,702640712008982556),(1586,136354072518746),(1590,1630414672786972714),(1592,11806425149670160719904),(1593,136354073329754),(1594,15101075610),(1595,9298212975316300472413),(1597,1121529914052772021),(1598,7895927125809529143382),(1599,10738548822),(1600,1945623766286172220),(1601,837770697841623155),(1602,117660630016064),(1603,1117024664151253158),(1604,12550643857),(1606,120410483581067),(1607,1121530462734844057),(1609,117660630065216),(1611,1085491219751624857),(1613,75264598474123358590607554),(1614,7896075762190894997590),(1616,68917073725761113021481105),(1617,1026919682966642856),(1618,15100780694),(1619,9150639005135377129515),(1620,14020088509750865256508),(1621,75264044999732556740444320),(1623,75264044999732556069077149),(1624,626472924550663518751311913154),(1625,132506252443793),(1627,76472970819351583693226144),(1629,6369300612288459218998474782474287),(1630,8855491099955487432747),(1631,1253409),(1632,1080963428250927248),(1633,264946977058585754074440089626),(1634,869297544030847121),(1636,63145348290970494991996903881989120026),(1638,136355549724784),(1641,15772016779),(1644,7895891089862395871265),(1648,136905372664001),(1649,9298239962829606887517),(1651,9298122867041077305433),(1655,9298240005716868702286),(1658,8855139800492855271457),(1659,1089975026156241062),(1662,616568194535689516738900566168),(1663,6789212565475876470904),(1668,66497856833785376934101131),(1670,9150593986187239162008),(1672,9298280542513307066518),(1674,986406529786888339),(1676,9298212957725321977899),(1677,136355548913776),(1678,118761685901462),(1679,74961665925842512922214550),(1680,1026940026280861894),(1681,1026940026482229455),(1683,119310837670039),(1684,1121529913448792243),(1685,136349643333656),(1687,75264672256576809394880656),(1688,15168053417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5a086c60d0e45 0x2a429281db070a 0x137408685790076 0x19445f868711e2) (w 0x71c3ea81bd020e 0xc4398069079e 0xee16080df1126 0x6140f981bb0159)) (q (w 0xbe426e827d04f2 0x1bdc37a868911e2 0x6f401681070076 0x21141df81c70faa) (w 0xc4398069078e 0xee16080df1126 0x30740cf81d90c49 0x43413e82570af2))) (q (q (w 0x19fc37684dd05f2 0xec33388af11e2 0xb408387b11102 0xf3c0e387d5037a) (w 0x224c001887300d2 0x24457d403b81be 0x1742032c17d0496 0x188413b80650b8a)) (q (w 0x9f408485790a9a 0x1ec4457867f05f2 0x224c0de802d020e 0x12c0e387d501be) (w 0x6fc02c40659132 0x6f401685f7111a 0x1663f781c70faa 0x29c21386410139)))) (q (q (q (w 0x22dc06580cd10ae 0x6fc25581f3032e 0x1a0c2fb8643111a 0x9f414a88bf0ec2) (w 0x21fc440806500b2 0x6f401687b11056 0xf341e781c70faa 0x21cc03483c7108a)) (q (w 0xb0406f88930006 0xb0c16282c712aa 0xec3f782c91136 0x19624e8899020e) (w 0x2232026c04d0955 0x1340df809d8bee 0x1bdc344866905f2 0x6f43d8887f00ca))) (q (q (w 0x37c44981c70faa 0xb2444d82c3058a 0x196083803b0fde 0x19a417c827d00b1) (w 0x19426e86d10d12 0xec3f782c91136 0x71c3ea81bd020e 0x37c449800310e6)) (q (w 0x70c30188648077 0xc439809d1136 0x37c44981bd020e 0x71c3ea81bf111a) (w 0x70c2fb889a80b3 0x6fc446835510ca 0x71c3ea81bd020e 0x1a41e38845077e))))) (q (q (q (q (w 0x37c449800310e6 0x1fc00c871280cb 0xabc15586610072 0x6f43d8882b00ca) (w 0x41c638867f0ce6 0x71c3ea80df1126 0x1fc00c8b2680cb 0xaac33081870072)) (q (w 0x1940b68059055e 0x22bc0de87b11056 0x41c638867f0ce6 0x71c3ea80df1126) (w 0x127c30388648033 0x643f785fb1136 0xc439803b1216 0x37c44981bd020e))) (q (q (w 0x26200cc1c70faa 0x174c2ee837b078e 0xc43988810032 0x37c449802d020e) (w 0x211200cc1c70faa 0x176c1bd83c71a3a 0x41c00188730ba6 0x224c01681c70faa)) (q (w 0xe600c845501be 0x25144d683950685 0x1184027827f095a 0x4fc3c0876108c6) (w 0x194c347811d0272 0x41c415887f087a 0x226422a804b005a 0x71c3ea81bd0072)))) (q (q (q (w 0xc43983c70032 0x2e4a01cc0df1126 0xe401dc8571456 0x64025802d0006) (w 0x211468e803a8073 0x12c00c84550072 0x1a6200cc02d0006 0x28bc47680e7015e)) (q (w 0x4d43b087810e7a 0xb400c8133025a 0xe0018873020e 0x12d200ccb7d00a5) (w 0x127c246402d8542 0xee062878c8073 0x127c3ff84a70c1d 0x13e0c8851e8097))) (q (q (w 0x7aa02cc2bd023d 0x1bc1fc406587be 0x149c4658a6c80d3 0x2661ed8a7680ff) (w 0x238204ec5271679 0x13ba053c9dd0bce 0x1722054c14716b2 0x54427640ad8512)) (q (w 0x156465b40cb898a 0x281c40940cd828e 0x29fc286868c81bf 0x43659e8a68820f) (w 0x5400b410f8a4e 0x2ccc27d416d8022 0x5be299894f14be 0x41e536810b020d)))))) (q (q (q (q (q (w 0x1f8427d814b1081 0x19fc45785fb0bee 0x7fc10987c512f6 0x41c5b1872d09b2) (w 0x1fe462385670ad2 0x5bc2938b3d0216 0x9f453685bd0b8a 0xffc487414b9636)) (q (w 0x4c00780090aca 0x192c0f58a7f1836 0x5bc28685c50296 0x29b40858527167a) (w 0x5be2868cb08297 0x223a0bac44314d1 0x64400d41878b9a 0x666472802a832f))) (q (q (w 0x23ba0cfc8eb0ee9 0x686057862b124a 0x28240578b3b11dd 0x86c0cc40af909a) (w 0x114093801b0ea6 0x49e09081c10eea 0x280401e89f10c8d 0x2f6448288ef04d2)) (q (w 0xb455c859d051e 0x794093884d00a6 0x48442888130382 0xc0c220879a805b) (w 0xb6090802d198a 0x49409680af0ea5 0x2be01687fb0056 0x1dd401688eb0055)))) (q (q (q (w 0x6843a94127815e 0x1dd4093884d0266 0xb401587fb015e 0x4842f08c7c805b) (w 0x3364397812b0eea 0x3364462802d109a 0x2be0168121109a 0x49e090800518fd)) (q (w 0x1d4c09182e70ee9 0x2bc016872f0146 0xa2c18581af024e 0x2a1c3a940a38242) (w 0x28c64e87750246 0x28e057802d0e5e 0x484051859d00a5 0x1fec094819e8147))) (q (q (w 0x1cbc05780a30056 0x127c26e402d805a 0x2be33f88be8147 0x2fa2093c52b0b11) (w 0x129c272419984c6 0x50c23c419f85a2 0x312c2b58b1a8343 0xeec1b18296837b)) (q (w 0x129c3be41c18772 0x5c411841c59122 0x30c48e41c782e6 0x76e10481f283b3) (w 0xa3c2ce88590615 0x2662b0809883c3 0x7966388631109d 0x1572101c66b07e5))))) (q (q (q (q (w 0x84c1ce42318bfe 0x5241598306849b 0x914044426398ea 0x173c0014089848e) (w 0xbdc47c8ca884cf 0x22605f808884d7 0x58a13fc209137d 0x58e3e58a8d02a2)) (q (w 0x6f2140c3a10ca1 0x9bc123823f0bf6 0xeec274896c837b 0x21c429c8a568517) (w 0x95443842978ffe 0x212c2538ac284ab 0x1fec42d87750e5e 0xefc133895110a6))) (q (q (w 0x9bc2f6862709d6 0xeb4556429b848e 0x23ac1318a010536 0x3cc061801104de) (w 0x13ec28c85090bf6 0x98e0448273048e 0x216c3ba82d109c9 0x99c4a888530ff6)) (q (w 0x8d431589731566 0x8d43e9801a846b 0x1041c1856d03de 0x734079811b0242) (w 0x1445ba815a83df 0x1ca028c1e900aa 0x46c090815b046a 0x1560798005036e)))) (q (q (q (w 0x1242fd82d903dd 0x734079811b00a2 0x15416a81ee846b 0x14402483b5046a) (w 0x17ec1ce81cd04c6 0x147c28c8a650a12 0x9cc11f811b0caa 0x3cc05880c3037a)) (q (w 0x14612384fb0112 0x30c00284fb15f9 0x91c139808900a2 0x1072028c6070c0a) (w 0x1561eb85ed085a 0x2262da8beb10e1 0x8fc1ce82931839 0x287442a41bd80a2))) (q (q (w 0xa3c5338c50839b 0x38c3bc41ef8ba6 0x217443788771076 0x203a071c9730fce) (w 0x19c46504235876e 0x5fc64d81ea847f 0x98e1ac8108848f 0xd7a137c28918f5)) (q (w 0xa2412185c10aba 0xab604e88288537 0x7862ce82d703c1 0xace5138cd317cd) (w 0xaf6029828f13b9 0x147a161c20f1281 0x186c3e18d2705ba 0x259c2e9821515b2))))))) (q (q (q (q (q (q (w 0x2de4046880f051e 0xb0c0c8894100a6 0x52460442c3857a 0x8c1a581671256) (w 0x257406781fd0516 0x1f0c13085eb06da 0x33dc5cb808d0b3a 0x14c147819116f2)) (q (w 0x6445bc41678436 0x85410781670c36 0x174c15e82c31282 0xef20b3c053051e) (w 0x144c14542159176 0x14c1478a810bd6 0xd1c0a484828437 0x33c219828b1a46))) (q (q (w 0x8540a483f884c3 0x6429685130776 0x8842ce821b04c2 0x259c0d28c2103ce) (w 0xa2e0108053051e 0xc2c4b08149113d 0x99c0a4884c857b 0xcf421685bf14f6)) (q (w 0x2a042968513042a 0x6c02289670032 0x14c147830b144e 0x2584130821a8033) (w 0xa3c4b380190616 0x2aea00cc28b00a6 0x14c1478d2f0436 0x11a4426421b82f2)))) (q (q (q (w 0x144c11888b904ce 0x259c54085eb0a22 0x2132130ca27051e 0x171c13383dd1296) (w 0x259c0ac82610b82 0xa2e5138053051e 0x144c1dd83ad04c1 0x167413481991502)) (q (w 0x114029828f12ce 0x86c022828b144e 0x66139801b0032 0xc0c18581e71841) (w 0x167430d8cf68437 0x25840a282270442 0x89e5bc828f0ba6 0xc2c67b81e70c35))) (q (q (w 0xa3c2e983030b3a 0x2da451b426196f2 0xa2e3f382c119ee 0x165a113c22700a5) (w 0x2a5437b87191326 0x1de443b8539059a 0x21c443781bf0276 0x7fc022828f0fce)) (q (w 0x17f42fa814915f2 0xa3c57c8cc1172e 0x6c00c822700a6 0x21dc4b989ba8587) (w 0x1c3c09d85f50bfe 0x21c4437828b0ce6 0xb0467b85fd0292 0x8ec022828f0586))))) (q (q (q (q (w 0x6c00c805316f2 0xb0e0d88d288517 0x16741858abb19ee 0x645bc82270516) (w 0x33fa00cc053051e 0x6446f428b83ce 0x1f641828cfe859f 0x2aea16bc1590606)) (q (w 0x52416cc30b034a 0x19e453e8a8285b7 0x217443980e10dfe 0x180c2fe887712e6) (w 0x21da16ec7790bee 0xb34070885d0bf2 0x198c33a82ab0562 0xb7443781bf03e6))) (q (q (w 0x227c09d80450ef2 0x8ec13c818505b2 0x14c147801904ee 0x11416788710fce) (w 0x6600c8a470036 0xc2c181825f0515 0x4ee14785d30b3a 0x6402281491075)) (q (w 0x146a12fc1670036 0x9e42f58d270b4e 0xb6467b81b1051a 0xa3c12f859d1576) (w 0x6c602981670032 0x14c0d8828f0d4d 0x6c00c80451076 0xb6c5bc41b182ce)))) (q (q (q (w 0x20ec029828f0362 0x59c00d80450032 0x8c4237861c8363 0x9a40cc8a810a22) (w 0xc0c09d81e7188e 0x5642ce830b04c2 0x11400c883b0362 0x14c14781670036)) (q (w 0xc1410d859c8033 0x2be209dc28f12ce 0xc1a0acc2e30442 0x312a0b3c2870102) (w 0x2de413c808d12ca 0x23600c8053051e 0x29fc1dc854702a5 0xab462585c70c96))) (q (q (w 0xa3c4b385750a4e 0x842c78c208363 0x163c67f402184ee 0x259c2e98af90042) (w 0x88c60f4021851e 0x6c414789670042 0x8600c808d00a6 0x14c37885fd1705)) (q (w 0x8600c80210452 0x241c2778b1508fd 0x14a046c3df147e 0x8600c8021033a) (w 0xc2c1768223188d 0x52414785f30b3a 0x6c6010801900a6 0x840d880451075)))))) (q (q (q (q (q (w 0x6600c89430036 0x6ac37d40218bf6 0xad41698c5b04ea 0x1804029828f05aa) (w 0x6c60a282328357 0xafc2898a0502c9 0x5f40f186fb185e 0xa3c13a81930362)) (q (w 0x6c657c88ab03c2 0x15428984531809 0x1441228d1104f2 0x181c43981ab0362) (w 0x11440d883b0c02 0x84029828f0036 0x6f45f840218032 0xa3c4b380211846))) (q (q (w 0x9e2010c01900a6 0x1461478b7900a2 0x84029814903c1 0x180400c40218032) (w 0x524067854280ab 0x3384625837f0b32 0x9dc02a860509f6 0x7840ce8c13037a)) (q (w 0x8400c828f12ce 0x145408e401980a6 0x48400287270262 0x15619b82ca8043) (w 0x262a067c4671541 0x6740a5413181e6 0x6761ec89bc8297 0x14520d5c0e71229)))) (q (q (q (w 0x72446d41b19362 0x86e04e8246837b 0x1fa110c4a7086d 0x274083407f813a) (w 0x88e0f08260820f 0x12ca114ca3f1435 0x2cf40ba4245896e 0x60e0c184e682eb)) (q (w 0x80a123c31b06e9 0x90c11842038666 0x97e0ff82bc8463 0x2b8209dc13b0445) (w 0xcdc1014223813a 0x8c62e082308407 0x1de2130c5a50899 0x17d4440428781c2))) (q (q (w 0x14bc30f89088517 0x14a146c053051e 0xac614681ef83de 0x6c03081490e65) (w 0xa3c00c8b9502b2 0x17d45cb415980a6 0x14c028828f02fa 0x90c693805e82fb)) (q (w 0x2de400c83b10052 0xa6029828f04f2 0x46c0ea8baf17c5 0x174c53382671026) (w 0x11dc237836d0542 0x144411881911576 0x9a4540819902ce 0xa3c18581e703de))))) (q (q (q (q (w 0x2de202fc0530b3a 0xc2c0d288ab0586 0x17e029805f051e 0x2b9428f854903ad) (w 0x17e0a4805e82cf 0x4ec55d41998bf6 0x14c14781930292 0x4ee02f8199051a)) (q (w 0x2de40be82d70465 0x14c14785d30276 0x4ee02f8199051a 0x6440f785f70051) (w 0xa3409d8029972a 0x17c029828f0332 0x2d7c17182b08277 0x17c09d8af9176e))) (q (q (w 0xa202fc053051e 0xa61468053051e 0xa41828145056d 0xb8c0ac859c8277) (w 0x6c022813b03de 0x17ec029828d0052 0x14c1478a9e8053 0x17c00d80451036)) (q (w 0x144c2298c068277 0x11413982491a22 0x254014805f0036 0x1e8c03e8053051e) (w 0x6c022813b0326 0x1f602f8053051e 0x25744d0802302cd 0x6445f889dd00a2)))) (q (q (q (w 0x1f603e8053051e 0x1460298051044d 0x14409dca850031 0x14602f801b008a) (w 0x1f0c6938bef0a3d 0x25ac1078ad90c36 0x2de413c80511282 0x174c53380190762)) (q (w 0x340088053051e 0x11409d405180fa 0x17c02881910036 0xa3c2fe8c3682b3) (w 0x16720b3c02900a6 0x17ac0b38269028a 0x301a0b3c053051e 0xa3c0a282311276))) (q (q (w 0x64400d804502b2 0x2a04029805f00a2 0x5142ce890504d2 0x5645e781670a22) (w 0x1f40068005031a 0x14c14785d314ce 0x8f20a2c02900a2 0x184406e84b10b2a)) (q (w 0x25e45b488a11376 0xb3433a86df0e22 0x198c12f81f281bb 0x16c43781bf01ba) (w 0x5645e78779028a 0xa3c2e98a670fce 0x1f4006800500a6 0x21dc438818d030a)))))))) (q (q (q (q (q (q (q (w 0x1440c8801b008a 0x62014c02900be 0x1140f080199512 0x14402f81910036) (w 0xc2a014c02900a6 0x114029828f0032 0xa4116813a8033 0xa200cc0450032)) (q (w 0x6600c801b1286 0xc2c0f382ed03dd 0x14c147859d0232 0x6600c81490052) (w 0x116c673849f0ea9 0xa621e84e109be 0x1163a482850fe1 0x1c9c3a087910e61))) (q (q (w 0x69452c40518e4a 0x16e5c5886880a7 0x14202fc3bf03d5 0x2122028c7330b6a) (w 0xb443f9407d893e 0x20e206ec1570ed6 0x864126407d80fa 0x4ee09c8ab88233)) (q (w 0x15c20a2c2c90f51 0x2f5c0fa41579792 0x56658f83e116e6 0x1e320b3c3df1255) (w 0x13aa0bec0f501e2 0x1fc465819d018e 0x15629383df00aa 0x1db4090802102ad)))) (q (q (q (w 0x863ff87270256 0x1fe21888a506f1 0x6a015c0190055 0x4a439940c78412) (w 0x4ae3e887790ffe 0x55e65783ed02c5 0x1a244b78b9d05e5 0x18520b1c7190e2a)) (q (w 0xfc4101418d843a 0x27ec4e7419996b2 0x662065c4c50196 0x2a3436c89d107c2) (w 0x160c30c82288333 0x75614a8c8e834b 0x11fa0f0c5cf10a1 0x11fa0f7c7f71002))) (q (q (w 0x7d6262877b0ee2 0x1fe2101c5cf0055 0x2102107c773058e 0x2cd42bd421d837e) (w 0x8a6104857a844f 0x2a6a05ac2950169 0xbdc0ee807b04a6 0x1a2408080ff05ea)) (q (w 0x4e439f407b8c92 0x16344a640ff8f06 0x77606189168203 0x75438e422d873e) (w 0x1cd403d81250256 0x164c116872701f6 0x1bfc309823b0b66 0x1b0447d86350e1e))))) (q (q (q (q (w 0x3840df8b670036 0x1c9c16884a70442 0xe941b3407b8032 0xcdc04c412b96c6) (w 0x102c235844e8133 0x1d5c096874a845b 0x4943bc42318e86 0x8f63e589d48467)) (q (w 0x9361f083df07d5 0x1a7c05a8035004d 0xd3c0c980bf1572 0x9e34d852d0a5e) (w 0x1e343fd85cd1012 0xfac4df40358032 0x180403c4253900a 0x97e300826680f3))) (q (q (w 0x2b7a09bc1371571 0x13444024267800e 0x1a2a134c7ff0e4e 0x26c27842738412) (w 0x4cc0d8409b8ce2 0x5e60bc89ca8363 0xa3605c80bf0d5d 0xa3e45f88f31761)) (q (w 0x330a150c5ff0005 0xac63f8888f1332 0xa15ac5fd0005 0x39c36142b78c02) (w 0x98456e42bd81d2 0x122c3d3833d06c2 0x1edc536894f067a 0x2745e3812b1616)))) (q (q (q (w 0x306c55142618a4e 0x252c05942bf983e 0x192c4528a5c8587 0x47a165c0b30586) (w 0x8343a042cf81d2 0xb4e58e82f9112e 0x19f437584a90f19 0xb56481869d0d2a)) (q (w 0x1c7a10ac34b0429 0x2c0a03dc73100f6 0x13c57e802300b2 0x4f45e440238322) (w 0xb6622d893085af 0x2e620ccc1510331 0x2d64065811300ae 0x15e26284ef151a))) (q (q (w 0x28a2065c1b509dd 0x9da089c1fb119a 0x149c0ba41b5852a 0x97448b42db83d6) (w 0xb7605889dc84bb 0xb7e1de8047071d 0xe02170c1911655 0x30cc0ba42e387a6)) (q (w 0x1a82173c52706ce 0x1fec0fd81ad0846 0x3640e581d30b6e 0x640c888010fee) (w 0x6449c41cb97e2 0x90401d8b0085db 0xbfc06c81d31946 0x195c0c880191002)))))) (q (q (q (q (q (w 0xbb44a085fd0396 0xee00c87bf0bfa 0x13c0c88d270f85 0x72c52989388397) (w 0x1efc0c8803b09f6 0x3458089370032 0x29e40fd81d71946 0xec27d81911002)) (q (w 0x72e15c80190f7e 0x7ea0e9c019126d 0x64440082891946 0x13ec0e58bf1124e) (w 0x74c00c87bf0076 0xee00c87bf01b2 0x2fc44a082430231 0x74e00c8c928397))) (q (q (w 0x64573826f0471 0x34c40d686ee8483 0xec0e988090482 0x6440fd80d903c6) (w 0x14a0e9c0190f7e 0x9060c881fb0186 0x2b9c0eec24303b9 0x7ec0f181d30482)) (q (w 0x643df819101b2 0x77401d41d38076 0x1efc108821715ce 0x202464981d30032) (w 0x2b9c1218bf10512 0x643df8211042e 0x1efc4a081d30076 0x163c175403b8032)))) (q (q (q (w 0x776070876c83a7 0x78e3ad8a8b0ea1 0x17f4108c5cb0005 0x84210bc46f0ec6) (w 0x11bc3b182418c02 0xbb62e582a08573 0x84217dc46f0ec6 0xc0e23787630bea)) (q (w 0x1b042c386891531 0x1ebc07084910a9a 0x1d0a182c2c9094e 0x5243a58305047a) (w 0x1d242368ae90242 0xbec3aa83770572 0x1d9410b875d03c6 0x1d3c233868d0606))) (q (q (w 0xb0c10843078eb6 0x1d3c3ad868d060e 0xbec237876308ce 0x58c4d982268423) (w 0xf2c01d82c9041a 0x1d0c0cc871d00c2 0x8443af854f0f5e 0x1d541bb83030eca)) (q (w 0x1d6c15c874905f6 0x1d7423787630e9e 0x1ce20ccc1e3042e 0x1c640b1868905e2) (w 0x1d0a0b1c5d90c22 0x5243a541e3827a 0x52609086891426 0x2b6a106c4130595))))) (q (q (q (q (w 0x1134215820d048a 0x2c4c695420d89d6 0xd244e182c30006 0x6643ad84eb041a) (w 0x18143a4420d8e9e 0x129c0a48c81059a 0x664276876503c6 0x13ec1388aa28293)) (q (w 0x9f42d98a110292 0x2c6c5368b130d8e 0x5260cc875b18be 0x102427d8ac71a55) (w 0x83434681490eaa 0xc3ad81990e9e 0x207c0a487550c06 0x1d3c3ad820d0d1a))) (q (q (w 0x78e2fa81498332 0x34aa106c5f90291 0x2bac23f8b650216 0x6640a4874f0eb6) (w 0x5260f1820d0006 0x48455c8bc90a1d 0x45608a82ef0462 0x203a0ccc5a9089d)) (q (w 0x78e18b831913d2 0xa106c5fb0fd1 0x40c15f42118bea 0x4543a5410383d6) (w 0x89e14a82dc842f 0x223a118cb470fb5 0x84c60742458f66 0x92e2c6824a8573)))) (q (q (q (w 0xa121c2430005 0x163427d42c38b62 0xbbe2d3800285bb 0xa178c5ab0005) (w 0x167c00142fb8b5a 0xc1e2c6841c8607 0xa185c5bd0005 0x10440014325881e)) (q (w 0xca62c6841a864f 0x18221a1c58d083d 0x16fc00143478b1a 0x92612480028693) (w 0x27ba1a7c58d126d 0x163456d43558b1a 0xd7e3db800286bb 0xa1b0c7090005))) (q (q (w 0x163458141a38346 0xda61b8800286c7 0xdea1b6c58d1601 0x16342c843718b1a) (w 0xde62c686a286eb 0xa1bdc58d17e5 0x1634043425184a2 0xdfe2c6893c810f)) (q (w 0x29e21a6c58d0699 0x2cc00143818b1a 0xe0e2c686c68167 0xa17fc58d05fd) (w 0x16346124385929e 0x9be13780028713 0xa1c7c58d186d 0x16341eb421b8436))))))) (q (q (q (q (q (q (w 0xa6e14d8002872b 0x99a165c2cb0005 0x163401142678b1a 0x8b611680028047) (w 0xa130c2610005 0x16342d7439d9796 0x72e0e580028743 0xa1d2c4f90005)) (q (w 0x13243f640038206 0x21840df81da8207 0x6621d4c7e510c6 0x246c0b080b708ea) (w 0x4cc29440b7852a 0x1640128a6082c3 0xc1a02cc0c1000e 0x3cc59f40c18dfa))) (q (q (w 0xd7202cc05901de 0x11542f741998bc6 0x16602c88d0860f 0x38425382cd1991) (w 0xd7659b86fe859b 0x1db204fc09f0221 0xed640187f90442 0x1e0a1dbc9c10405)) (q (w 0x6a1e0c87505d2 0x640c887fd0752 0x319410843a9830a 0x98c2bc43c38bf2) (w 0x55c39842638af6 0x494097885d0eee 0x205c42f81210cf6 0x113a1e9c7550ffa)))) (q (q (q (w 0x173c01580c306fe 0xb742fd851916d6 0x6a1ebc5f70422 0xea40c888af015e) (w 0x9f414a83d307ae 0xf0c43185f70bf6 0x2be2fc80190ffa 0x21720ccc5130331)) (q (w 0x20e422a846f1762 0x170c0cc845f0be2 0x1ddc2a684c70c42 0xb0416282c704c6) (w 0xf4c45f8c710f9e 0xac57180b70eaa 0x19fc37682090b9e 0x199c457801b11e2))) (q (q (w 0x84416e83a90322 0x218c40b879d10be 0x174c2fd87e50bee 0x17e400c87fd0786) (w 0x11241014199815e 0x147c13c8c830f86 0x17ec1e180af0332 0x2be2fb821105ba)) (q (w 0x66610885fb0405 0x98e13d836506d9 0x251a08ac1330229 0x349c13c43c3878e) (w 0x146428f8a5316d6 0x17dc10882dd0332 0xb442578a728333 0xcc61988d0c87a7))))) (q (q (q (q (w 0xf5e19e83a70109 0xbaa1ecc5cf0569 0xb0417b41e783ce 0xfb613e897a87b7) (w 0x1d3a0fac1f50c41 0xfbe3fb8771024a 0x21720eec1dd0ff9 0x3844334287850e)) (q (w 0x173c01643f38f06 0x18ac548878c87f3 0x85c3ff81610daa 0x5861fc84c50242) (w 0x28f205dc0bb1339 0x48450a80bb1306 0x6410b81610266 0x8ca05dc4c507f2))) (q (q (w 0x2f4c3ff41618266 0xdc20b0c21702c2 0x1c9c2ac89d713a2 0x1db43a581ef0246) (w 0x58426083ef1002 0x4943bd41ef8176 0xf408d42178eb6 0x2d64090805d00e2)) (q (w 0xfbc10b80cd06de 0x85c23f81f902c2 0x58425e84c103de 0x17600c80bb07de) (w 0x2ee63882090f31 0x4320f7cba30305 0xb72086c3350a12 0x4d43c6423383a2)))) (q (q (q (w 0x1dfa1b7c0170f46 0x432036c7ed00da 0x99415f410d8a0e 0x8641098b1b14da) (w 0xa2461d82fc8427 0x73a086c10d0526 0x36432a88d905c2 0x73e513819100f2)) (q (w 0x40608782230201 0x73c0c882330045 0x73e101801b021f 0x86606e89c51015) (w 0x19c2119c62b121d 0xce41208885019e 0x6040bd82b70f3e 0x7d4444424182fe))) (q (q (w 0xcd416082c9058e 0xb320fac50b0a1a 0x1a0433988fb0e22 0x1dec10b8a130cfe) (w 0x5fc0c0817b15ce 0xb0c1368518842f 0x85c09e8bc90832 0xa2c3dd82b510f2)) (q (w 0x7544b3827d03c2 0x142419d850d0a0e 0x5fc12087e910be 0x5fc5b7817b0302) (w 0x8ba0eac17b0302 0x23840598bc71966 0x27fc44285cb08be 0x14240bf817b0a0e)))))) (q (q (q (q (q (w 0x58c33741e183aa 0xad43dd88790a9e 0x27fc44285cb0516 0x1fa40fa881d0f4a) (w 0x5fc0c0817b15ce 0x7540f0887d0482 0x141c28488e10036 0x21f44ff8141018e)) (q (w 0x2b9c28381d503c2 0x31e0bf818102f6 0x1e7c4ff888505da 0x58e0bf818102f6) (w 0x31e0b182a1018d 0x16820b1c8e10035 0x141c28485190326 0x142428388e083ab))) (q (q (w 0x7fc32f80a283c3 0xa545b18455022a 0x172c4428a6706aa 0x2b9c28585090676) (w 0x5ec3dd80c710da 0x181c42f818102fe 0x9f42e58a6683eb 0x13da0fac2b703ea)) (q (w 0x138422a867114ea 0x4d4590868711e2 0x7fc10f873707ea 0xcd42c18bc7077e) (w 0x2b9c28585090672 0x5ec3dd80c710da 0x7d43f4818102fe 0x23c4151875a842f)))) (q (q (q (w 0x9f41798687052a 0x1a441aa896708aa 0x31c43685090676 0x5ec3dd8ae70592) (w 0x1dea120c18102fe 0xddc0df86f9152e 0x132c43c849f174e 0x90415082b510be)) (q (w 0x2b9c16480c710da 0x6040bf817b0f76 0xf8c037806b107e 0x2f1c1df81ff045e) (w 0xbac28585090b06 0x5fc0bd81f50fd2 0x1ae10b801b0302 0x1d6c0c281330cc1))) (q (q (w 0x221453382950a32 0x6fc5e381ff0b96 0x141c00d85f710f2 0x6040bd8ae70a12) (w 0x1ac063886d02fe 0x173c53a885083eb 0x160c5e3821f07ea 0x142419c833503ea)) (q (w 0x2b420fac0c70a16 0x115402e883f067e 0x29b414a8a750a2e 0x173c4428a6710a2) (w 0x142428685070b96 0x69443c885f077e 0x18842fb877b0976 0x14340fa82c1058e))))) (q (q (q (q (w 0x5ec573850b0a12 0x31c436817f0302 0x834035821100d6 0x314133405d80d6) (w 0x696062834c80d7 0x115408a833f17a1 0x19c414a8517107e 0x172c4428a6714ea)) (q (w 0x5ec57385090a0e 0x31c436817f0302 0x173c428805d10fa 0x8442fb80af10f2) (w 0x4cc48f41f580ba 0xbcc3ad883f0d0e 0x9f414a845f08aa 0x2214533885106aa))) (q (q (w 0x82415a85cb0b9e 0x142419d85070036 0x17443e80c710da 0x2b9c0fa87bb0592) (w 0x1fa40bf818102f6 0x836284850711c2 0x2ddc5e48ab90465 0x48409681350ef6)) (q (w 0x21e40f0801b0952 0x1fa40fa87bb041a 0x13f419d8339066a 0x5ec5738821103a) (w 0x31c436817f0302 0x238a02ec05d10fa 0x75442840c7852a 0x6402e82b70b9e)))) (q (q (q (w 0xadc303834280bb 0x5fe1cd84de82f7 0x37610c80dd0fb5 0x23c27584951619) (w 0xca415041818186 0x604464842903ab 0x1f220c0c0c3011e 0x248c489899907e6)) (q (w 0x7861a182110b9a 0x7820fac5cf0649 0x4840fa8343056e 0x10ac21484ed027a) (w 0x23c0bd802a83c3 0x258c431420d8186 0xc9433987ed1292 0x173c33f817b0422))) (q (q (w 0x2b2417c888b0efe 0x17a42f6852104fa 0x4f4090842d03c2 0x6c215842909da) (w 0xad4301834283c3 0x202c0258990842f 0xd0c3fe821101ba 0x7d44028803027a)) (q (w 0x6c12681e102f6 0x13b41ef83bf0032 0xc6c486842b0852 0xbfc178404b80ba) (w 0x7ec4f18239190e 0x5ec06c81910392 0x83410b804b1416 0xf8448683df0852))))))))) (q (q (q (q (q (q (q (q (w 0x6405f80c30302 0x12e02e808f0636 0x4120c0c1d50831 0x604199833700d2) (w 0x282c14f811b1282 0x2fc025808f0636 0xa414b40698186 0x1a14343896f11e2)) (q (w 0x954036886283ab 0x1b617b8c71148a 0x20143ed85a31015 0x32ea0f0c7ff1006) (w 0x19cc29085cd0bd2 0x7560b0867f03aa 0x75403681e10ed9 0xfec192821101ba))) (q (q (w 0x5ec1df801b041a 0x10b4214808f0186 0x18ac0b0831b07ba 0x1a405880190096) (w 0x85c10685cf00ba 0x602036c08f0186 0x12c047806d12ea 0x148428c406d8186)) (q (w 0x1a7422d813304e6 0x145451280350f46 0x2fc025808f0ed2 0x1a400d820d0186) (w 0x1b61df806d03ab 0x78627089190889 0x1d343ac84a90e95 0x116c201820519ce)))) (q (q (q (w 0xf6c13441f584aa 0x25cc57d811107d6 0x1acc34486c509ba 0x8440fa84450d6e) (w 0x46c020842f0242 0xcfc1a18419161a 0xeec64682370772 0x6402583fb014a)) (q (w 0x5ec00d820d0162 0x1b4537808f0186 0x1b7459041f580d2 0x84429c88770a7e) (w 0xd0c08d83730242 0x82464682370772 0x6fc43880190ffe 0x23c061817b0fce))) (q (q (w 0x7d443780690036 0x7d6025806d14de 0x1cc03b81390501 0x5c1dd83b9003e) (w 0x1a740e381d507a2 0x7d43d1817302e2 0x23c18d806900da 0x2fc05880190096)) (q (w 0x1b613e827480d3 0x3f403b81390519 0x25ec06481ff002e 0x1b1426e82f915aa) (w 0x1adc35986890c8a 0x29419f801f088a 0x6c0b880b107f6 0x4cc106845b130a))))) (q (q (q (q (w 0xd418d89a100da 0x2fc3b485150186 0x5a00fc3bb011e 0xefc1f184e10372) (w 0x116c099806d003e 0x145401a89a10036 0x23c18d89850ed2 0x1a410680c3017e)) (q (w 0xd65368b7e803f 0x192c2708429085a 0x17409a831b077e 0x81426b855480db) (w 0x11140148ce716fe 0xeec1a1833f0422 0x1acc478806d191a 0x5ec1fd867f0d0e))) (q (q (w 0x10bc5a2406d826a 0x1064586811b0082 0x10664682370772 0x91c0228b211225) (w 0x173c02e827d0422 0x10432583d50852 0x1b417c82f70582 0xc6c0338135040e)) (q (w 0x10602e817b0032 0x10a42168a6d073d 0x17418d83e30c96 0x25cc57d89cc80db) (w 0x111435986c509ba 0x10b40908a6d08ba 0x106408d833f0422 0x8dc1dd84470686)))) (q (q (q (w 0xfec052806d191a 0x30c058804b011e 0x1b600f8069041a 0x35419f803503c1) (w 0x10b408283bf0b02 0x6c4a081810852 0xfec05281350082 0x1a410680b10096)) (q (w 0x1b404780c3003e 0x84460682d8806b 0xdcc1c383430ffa 0x782020c01907f6) (w 0xee41de83bf067e 0x10943a5845b0082 0x7c0368067006a 0x12c04783fb014a))) (q (q (w 0x83406180b10032 0x25ec1c882f8803f 0x111414286b70d12 0x10b4536845d10ea) (w 0xf8c32587330852 0xfec18d80a50772 0x643ff8069041a 0x12c00f80b10eae)) (q (w 0x29b40ec403580ba 0x111c20c8041885a 0x1e8c03480c3070e 0x12c05f808f003e) (w 0xd41f1842480cf 0x6419f80670772 0xd602580690162 0xeec32584290081)))))) (q (q (q (q (q (w 0xc6c034801f006a 0x288a00fc05d0096 0xd61e889bf0d9a 0x11fa020c05d0679) (w 0x174486404b80ba 0x1a602e89d080cf 0x1a32036c05d1169 0x174690407780ba)) (q (w 0x32602e89d6811f 0x4a06ac05d11a9 0x174007401380ba 0x2602e8008801f) (w 0x2c2a07ec05d0c9d 0x174574417180ba 0x60602e834482f7 0x22da0dcc05d0759))) (q (q (w 0x1745ac41c780ba 0x78602e864a83ab 0x32ba0fac05d1391 0x1744e1420780ba) (w 0x85e02e87ca841b 0x60a10cc05d07d1 0x174066418380ba 0x2a602e80a8819b)) (q (w 0x1b620e0c05d0381 0x1740d0423380ba 0x8de02e8ca28343 0x1fa120c05d183d) (w 0x1740ac407f80ba 0x15602e805482b3 0x4620abc05d02ad 0x17404c411980ba)))) (q (q (q (w 0x91e02e82ca8133 0x8f2126c05d057d 0x17402b423d80ba 0x99602e8ad680af) (w 0x32aa133c05d0741 0x1740e5426980ba 0xe02e80028397 0x7ba136c05d07ad)) (q (w 0x17410941ef80ba 0x29ec00f8d1c80bb 0x18dc109c171003f 0xc4c18880388503) (w 0xa2e10888328073 0x1a2146c46f003d 0x234c3b742a385c6 0x124c15fc0db01c2))) (q (q (w 0x2042161c3130622 0x127c52a42cb8b9a 0xefc40c84250072 0x934001821b0ad2) (w 0x2c6c0a68833052a 0x149c137835f070a 0xa8440a8019061a 0xc4c188817e8007)) (q (w 0xb6624f828a82ff 0x2064394813502fe 0x1fd418680770432 0xefc15088150032) (w 0xa8416c8814826b 0x8b422c881085b3 0x45436280b109b6 0xb64246817f11f6))))) (q (q (q (q (w 0x1fd4189831109aa 0x5fe15088150032 0xa8418682470595 0xc4418783b2845b) (w 0x38409e876e848f 0x91c35286bb0926 0xadc3ee822d09da 0x5fc40c83df101a)) (q (w 0x20541898311026a 0xefc001882f0542 0x91e00f82ca845b 0x12140dd80d90f81) (w 0xc54188849f0dc6 0xb6615088150626 0x85c09083050edd 0x206427584f10ae6))) (q (q (w 0x208c108883305b2 0x203415b87dd056a 0x643fa830d0622 0x91c11682a1102a) (w 0x8f2001c003105e 0x129c40c876f0ae6 0xc3418886e3093e 0x20544198313062a)) (q (w 0x6fc15a88230542 0x1f7415a88230f82 0x8f43b7422d856e 0x1c4401c82cd1032) (w 0x19fc340867311f6 0x7ec13e81ff05e6 0xb2411681910396 0xc3415b8aa50fba)))) (q (q (q (w 0x205441980190fea 0x8b615a88230542 0x5fc40c84670595 0x8b409a83bf0006) (w 0xe424f8282826b 0x20641b080768073 0xefc09a882f0072 0x20541868833045a)) (q (w 0x84400184550542 0x45422d89468007 0xc441878819078e 0xc41380190fea) (w 0xadc0eb40398e9a 0x3640e4800e80ef 0xa84532829b00ee 0x7bc18340778322))) (q (q (w 0x29412182ef088a 0x1b844ee8bf10d6a 0x6ec0e485411876 0xc54188830f01b2) (w 0x208c03b81d70626 0x204415b8191056a 0x15e42a7828a80ef 0x19a437681f30002)) (q (w 0x6fc2a086e50e36 0xc7c19083150622 0x82415b87dd0646 0xc41380190fea) (w 0x29415a8822814b 0x173441780770f82 0x286414540779022 0x209c18a83111046))))))) (q (q (q (q (q (q (w 0x30c0e340a58006 0x1de03b880d022b 0x234440888ed0071 0x124c17480db0ede) (w 0x206445186a50d76 0x1f741898311061e 0x1dc1508815056e 0x2052001c003104e)) (q (w 0xadc3ee82a1057e 0xad405240038006 0xc24986bd117a 0xa8440a83130622) (w 0x941ca84508007 0x39c1b6867d138e 0xc07680eb01d2 0x2042012c8d10186))) (q (q (w 0x9600180250b9e 0x133a01cc5cf0005 0xc4418783c308aa 0x29615d88d080ef) (w 0x149c36483650495 0x1ce209ac0030186 0x4d441388a31596 0x203405287dd058e)) (q (w 0xe44088311061e 0x1dbc09685cb105e 0x206400c87f5004a 0x204406181c70006) (w 0xf4c41940a58072 0x4b403b88270bf6 0xe440880190fea 0xecc02f882680ef)))) (q (q (q (w 0x1c0c33f89451146 0xa2412080770fba 0x45440685cb105e 0x9dc13d827d034e) (w 0xe440880c3014a 0x4b40018311061e 0x643fa80250ede 0xe440840259032)) (q (w 0x51c08e80c300bf 0x1de01280610e52 0xd2c00f8467011d 0x4d62e5882e814b) (w 0xe4408801f08de 0x940018077101a 0x30c04d87288073 0x13b4133876f0252))) (q (q (w 0x643fa830d08de 0x1de01281210006 0x43a01cc0390f81 0x16601c800300b2) (w 0x2b22087c1350005 0x484641827d12fa 0x13ac27687c3077e 0x148402588270332)) (q (w 0xb744708a391546 0x643fa830d0bee 0xe40c880250006 0x173c03b88108253) (w 0x286437286890e72 0x208c16e8aa3104e 0x643fa83150622 0x4d601c81910006))))) (q (q (q (q (w 0x1ce433f88fb0585 0x643fa805f00ee 0x30ec1c74025804a 0x2a8c15c85270732) (w 0x180c40a8025104e 0x4a441982c9026a 0x43c00180190fea 0x16401c81910fba)) (q (w 0x4ec315878c8007 0x84440540258356 0xec429b81bf076a 0x14bc149838e8073) (w 0x17e1a4848280b3 0x47a03bc0bd1a29 0x1c0a05ec0b901ce 0x1c6c605410f824a))) (q (q (w 0x4d622d84e08253 0x6a0bfcc491905 0x66c1274199922e 0x1a2431a82f705ea) (w 0x1b442c989ae8337 0x1dfc6718ab70da6 0x21c400d80bd197a 0x284422a80a70592)) (q (w 0xc0416e8897100a 0x2bc00c80c3082a 0x173c68d88550c06 0x181c3f684890542) (w 0x29c09081a8814f 0x4b44d184c2814f 0x20143bf87ed1182 0x4b644a80190206)))) (q (q (q (w 0x6d40968b2310e1 0x24c04880db0156 0x39c053800715ee 0x6441ce4007918e) (w 0x230467a84dc8123 0x127c47a8b1c8157 0x21c412a81c2825b 0x6ac09e8121136e)) (q (w 0x1c05388631792 0x222a0d3c019100a 0x19cc38882b5059a 0x22cc33f86810d7e) (w 0x1dfc0708125021e 0x225c13e82c9034e 0x173c10881a30122 0x1c3af8019100a))) (q (q (w 0x71c42a80a710c6 0x21c412a80aa834f 0x69e05c81a6836b 0xbe20f7c0e711a1) (w 0x244344827d136e 0x4d42e786d10346 0x21c404481ef10aa 0x1d7c0908139027a)) (q (w 0x6440281a7000e 0x22605c80e7022e 0x6d4055866505d1 0x2ae3bf886310e2) (w 0x45e05c8a35089d 0x222c00d89b70cdd 0x346c14282b50122 0x1eb408b846f112a)))))) (q (q (q (q (q (w 0x22cc35f88f10156 0x49407082a70206 0x1d7c3bf8019100a 0x1c04480b910c6) (w 0xa6208bc003014e 0x45c42a85cf0122 0x233c0d388430e76 0x22cc35f88f10156)) (q (w 0x2e44028103024a 0xa9c003875f0032 0x218c044877f01c2 0x267c3f64007814e) (w 0x97c3f64089800e 0x1e0448855000e 0x13c427684bf00cd 0x2265f8801a80cf))) (q (q (w 0x13ba053c5b90035 0x96a055c2330982 0xc33741038006 0xe00184a8822f) (w 0x5a2012c0190049 0x6427f41398032 0x7c1ca8a2082d3 0x1fcc27287ea834f)) (q (w 0xeda0dac7db0fda 0x8e20f7c2a1070e 0xb920f9c01905fe 0x7ba116c6c90512) (w 0x6441cc41ef8c0e 0x3cc07480dc8467 0x9e40d68182848f 0x1458b8b3903f6)))) (q (q (q (w 0x63c0e88279031e 0x140628202800b 0x1615a818f03a2 0x23ba0c1c9d91005) (w 0xd6c08441d18b9e 0xbdc17c8bb104ae 0x29b2084c67f0d8a 0x2772127c12b02e2)) (q (w 0x8ac093425584ba 0x10f406780de824f 0xe5422940df865a 0x48c3b6422b88a2) (w 0x8da091c1f90e4e 0x6b60fd81fd035a 0xca0fdc0391005 0xce0388075035e))) (q (q (w 0x6a03ac8cd0035 0xb1417b41af843e 0x312c67e8b1a843f 0x97613e811684b7) (w 0x6444ee82550359 0x5061c0814084bf 0x66a004c00915f9 0xa1408742678402)) (q (w 0x9ee1a08370821f 0x1b6a141c90106e1 0x36203ec84900fa 0xb72142c34b05be) (w 0xd2c1bc80cf05c6 0x33e2e58371003e 0xa2e00f834b0545 0x6a052c0a50055))))) (q (q (q (q (w 0x4242be425f84be 0x17340524109878e 0x4263768108814b 0x42214cc1410035) (w 0x5aa084c67f043e 0x160a08005053e 0x5061a085cd0059 0xdfa027c04f0035)) (q (w 0x11c0eb421f8896 0x1dc0b2404781b2 0x36634b81ef14a6 0x5fe0c8817f17c9) (w 0x6460ae81db0f59 0x15a0ebc4a10551 0x90c0d6405782a2 0x3140c7870104f2))) (q (q (w 0x14142818610818b 0x2c6c02e897e8487 0x5d416d822306ce 0x2c94126405d8a4e) (w 0x49e29381eb024e 0x8640ba84690215 0x42e04e8527024e 0x25cc06e8a7301c5)) (q (w 0x5c41c4844e824f 0x147a095c12b049e 0xa4c0434171843e 0x17dc16e810a810f) (w 0x129c2c9835c8217 0xb343b941759562 0xc5c03642199082 0x862036c31d0656)))) (q (q (q (w 0x86638886bb0cea 0x2122111c09d0501 0x84a10cc8390432 0x82c01a4213842a) (w 0x82e3f28725006b 0x7a10ac2190fc1 0x12bc3c9421988aa 0x44c00d424f8a9e)) (q (w 0x86610c8b7e8227 0x35e3f880d71139 0x22443be86ff10c1 0x239c0e084ee8503) (w 0x26413441c187be 0x5ac29a409987be 0x63e0c7801a84d3 0x6a117c1f1045d))) (q (q (w 0x72400d41fd83fa 0x416082801a8393 0x6a14dc9e50035 0x2bc400d42a392a6) (w 0xaee58c801a8553 0x6a15fcbe70035 0x62400d42c39872 0xb2e4fa801a8313)) (q (w 0x6a0c5c18b0035 0xacc00d41bd837a 0x46608c801a8567 0x6a0f8c1f10561) (w 0x72c00d40238046 0xac615c801a8397 0x6a15cc9a50035 0x7cc00d40918122)))))))) (q (q (q (q (q (q (w 0xa7e14f801a83e7 0x6a119c2330035 0x6b400d4227844e 0x95612a801a835b) (w 0x6a043c0870035 0x5fc00d4047808e 0x16002801a82ff 0x6a142c2850035)) (q (w 0x31400d406b80d6 0xb61a0802c8037 0x5ea004cc1b0011 0x29f40ba40c58166) (w 0x5460a8815682eb 0x4f403381b9040d 0x5ee0a3815880cf 0xec40f181210131))) (q (q (w 0x6e62408c968133 0xb663f6828f0fc1 0x33405583e700d1 0x57c0c84069828e) (w 0x1c9c1e882528157 0x28ac392415f900a 0xd2c234808e8323 0x4943bf408f803e)) (q (w 0xae408f42538ebe 0xfc40d780ca85b7 0x54e0a983b88197 0x784014847b06bd) (w 0xa62ba82ad077e 0x5ae0b581651545 0xa620d7c2b304bd 0xab60d7829985ba)))) (q (q (q (w 0x23c415584e10fcd 0xbdc33f86870ce6 0x224088823b0582 0x5e44ba81ad0142) (w 0xefc037815b114e 0x24ac08d81ff16fe 0x30c05881bb007e 0x2afc15c80470ade)) (q (w 0xec048825f09a6 0x6415682b5032e 0x8dc144817e8557 0x21c269856f0746) (w 0x80a043c19712ba 0xab6155808f811e 0x56c05081e70221 0x1bc4ba8179114e))) (q (q (w 0x11c08d892b007e 0xae40fe856f157e 0x84415a82270122 0x6415582ad032e) (w 0x79e159811c80df 0x79a113c5cf0059 0xae408d41e78242 0x4840cb81e70557)) (q (w 0xbec044406f80de 0x8e469882bb03cf 0x11c0e48b7303e6 0x6bc0fe8abf0ade) (w 0x1be0378019032e 0x2afc2b785810209 0x1bc0d782dd02c6 0x137448e4105832e))))) (q (q (q (q (w 0x27c343849d11e2 0x2045bf811305f2 0x46c05881ff03c2 0x6b455f8167007e) (w 0xb6c2b780470772 0xa8414281fd0572 0x65c4ae803b056a 0x1bc08281cb04fa)) (q (w 0xfc11981ac807f 0x1bc0cb81050396 0xad40cb82aa807f 0xfe082803f0242) (w 0x2fc08f813b154d 0x20600c818280df 0x2ae43d180b91661 0xaf4476409f8242))) (q (q (w 0xad408a8370820b 0x24c4d381de8227 0x114c0d38095081a 0x30c1bc8add01b2) (w 0xdc4418834b003e 0x7e08982dd0b96 0x13204ac1370209 0x23fc1e040d98f9e)) (q (w 0x10fc10c80951976 0x1b4204ac5cd007e 0x25405181c304ce 0xa844898c730592) (w 0x220c4048ca70422 0xac48e89230b9a 0x64089801f022a 0x256052801f807e)))) (q (q (q (w 0x7c14583710569 0xee2052c0951062 0x19fc1df871b18da 0xb242a78b210e1a) (w 0x82410881151226 0x33e4478895019e 0xfcc0c6898f0f91 0x244c11e82c91852)) (q (w 0x84408a82a106d2 0x329c06783df0506 0x1fc44048831014a 0xfc00c801f012a) (w 0x2564548160803f 0x860908021004a 0x2ae45e48a1504d1 0x33e0908094814b))) (q (q (w 0x5a409c83e30469 0x33c5e48a1506de 0x4160908ab90762 0x7a089c2270569) (w 0x22a43b141378282 0x4dc4048783024a 0x48400c806d014a 0x48408281c1003e)) (q (w 0x80a00fc019003e 0xb543d1406d851a 0x9641ac8102814b 0xa5c1d5861104fe) (w 0x127c25183930ffe 0x25bc2a7818d1356 0x19cc387867f0cee 0x1882081c1bf055e)))))) (q (q (q (q (q (w 0x159c0f5858f02de 0x88c10141058482 0xf540a94125803e 0x943b641378a4e) (w 0x200c405824f02be 0xfc00c87db100a 0x23e047801e8283 0x30c0d3415f856a)) (q (w 0x8442fc85cf0056 0x64052878a82c3 0x3740ee8102814b 0x1ff401a8727004a) (w 0x201440187ff1016 0x7bc2e980190fb6 0x44109802b0b9e 0x57c0138161014a))) (q (q (w 0x6d2081c01f007e 0x127c315816781ba 0x1fcc3f587e50416 0x5a60f7803f0032) (w 0x5be06d824711b9 0x1a2433480d905a5 0x134429d86d10aa6 0x1f343c2862b0e82)) (q (w 0x47c0588ce70eca 0x21a468c889102de 0x7bc00c87b9110e 0x3660b4803f0412) (w 0x10fc22b837d0919 0x1e440e183cf079a 0x90c001886118ee 0x19fc34088fb0e22)))) (q (q (q (w 0x5a406c82c91642 0xdc01f83b10412 0x2ada01bc02b03de 0x1b0436882e9087e) (w 0x804315819b0efe 0xb2443d85cf1372 0xe5c2ab88b081b3 0xd5c22b819504b2)) (q (w 0x198408b814504d6 0xb2406c87910386 0x225c65e888b093e 0xdc3d687ed10c6) (w 0xac2e781ef007e 0x61ac8000806f 0x1c3405d84a50946 0x6fc1648661028a))) (q (q (w 0x21bc42e88770412 0xdc3f388710a72 0x440f782130206 0x57c2e98161014a) (w 0xde00f8027007e 0x84410180b9038d 0x1c3c0a040d9806e 0x37415741038dda)) (q (w 0x19cc4f380db01ce 0x643ed80810206 0x287c01b4103807e 0x6ac24f81668283) (w 0x1fac0a0820b0fca 0x1c01f80190fe6 0x5060af803701b2 0x1dc01585cf0541))))) (q (q (q (w 0x346420180a280ef 0x23c40ed83a9037e 0x22fc33f8687115e 0xe7413e8295030a) (w 0x50403b85cf0346 0x364003803f0206 0x57c01b81150056 0x9740d14077803e)) (q (w 0x21dc10485cf0592 0x1f9c3d087ff10de 0x36408a802b00ee 0x640af8037000e) (w 0x49415a4037807e 0x1fc0824077806e 0x2745518a65164a 0x84458a82dd0a4e))) (w 0x7c01b83b10296 0x7f80ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4427691501836091097127),(1,2535581007247792759326507889188896),(2,614090803705532963496578146350),(3,16107331696),(4,7896134304038517014694),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,193),(13,118206560616494),(14,109962371203209),(15,16644694202),(16,123158187737121),(17,1017931177355272238),(18,10537279552),(19,16711803015),(20,479159448357465325708798246369597573488672),(21,14362820694),(22,704545),(23,896306371543924372040243961903),(24,534850550051387489403358281862),(25,62871522038249713900290182),(26,309519165923789312967598931985),(27,1080987069764288544),(28,3894608915651711632163347192307759),(29,524334),(31,13893058606),(32,116561924391106),(34,9150422813657874776121),(35,1053953925718523950),(37,1139534415615557826),(38,6125535305539773151177804836323362),(39,15168225326),(40,343044507239979073989135416893476788502544),(41,11879653526),(42,9187564045425270448322),(43,626470204061668939926913392785),(44,1135044007376003187),(45,9298212975317508284491),(46,75264524619585371485241488),(47,616568194535689516738900328562),(50,1121528813467590829),(51,1121520016166502557),(52,1139534415212855441),(53,968376183526678574),(54,1121520016166436979),(55,119859250864263),(58,132502292406318),(59,1058469071627436064),(60,13893066887),(61,539789010548616072404778049552),(62,5111707024241493631745852722085920),(63,1139533864920104992),(64,1053944571681431595),(65,4427745561524495343667),(66,66498742218954119836795020),(67,9187536996883363684398),(68,12349489198),(70,9335137992516180656288),(71,13893058675),(72,9865936942),(74,1008911880385953825),(76,9187564045425270448161),(77,75263934278739563174346897),(78,16712081603),(79,123154564120609),(82,41875550224953371491674454466557763616),(83,45337116582526592615710746),(84,1013430876666085521),(85,1360219033223684131),(86,1121502971991048330),(87,16980508762),(89,995415378846400626),(90,16711360647),(91,136903627587737),(93,34156139369243294849949728),(94,1286291),(96,594279228978066643760893263987),(98,596755109056655418712422350962),(99,136904768675993),(100,1121520016837673154),(101,8892344060107528740910),(102,1139534415279964305),(103,123158188490785),(105,616559126632667573607482916999),(106,9298280541963685699792),(107,63145348291008883589319002928257589277),(110,1135012671697158205),(111,123709488128120),(113,5111746643766496111482519551737903),(114,8633778871607937736737),(126,623997044324487271618218393794),(127,1116981226327212048),(128,76171514199762114736406643),(131,9335174030111239053528),(132,68457675951879373899496864219983527968),(133,9335174030109225132147),(134,1121513968785367212),(135,11806461178467112427545),(137,1925153),(139,2312459633631955943478551856406562),(140,1085466478256726062),(145,7084252369418885275673),(147,188591534561771718236160821019022611237883465508970528),(148,15237492543926395592746),(149,5111783787105498671742005539946611),(150,309514329630138468605683499040),(152,102814740168732),(154,12986944724889504055321),(155,9298280541963685585101),(156,1116999370014802054),(157,10537279623),(164,1085491219684065304),(166,136905372663977),(167,15101255825),(168,1121520015293784209),(169,9298244509318241714383),(170,57491443542417847953778846112267059206),(171,9187491965286881665169),(172,76170628652453336263655569),(177,15571107886),(178,873790146729820294),(179,41875550224943700085162548135566106656),(181,9187564022879979913350),(182,107212048482320),(184,8338896711247562326131),(185,873793445264703622),(186,563013181447299101),(187,873799493518246026),(188,1080969475833340048),(189,9298172442926432616593),(190,986393881913376832),(191,58639765268843141658468398),(192,9335174021313266729120),(195,136355146186839),(196,132502561038382),(197,9187491976285085048878),(198,37782916774041237999403034),(199,11208286254),(200,837753653397241872),(203,1368110),(204,11946606638),(206,15101190345),(207,309519165923762277076183547933),(208,1139534414675984537),(209,12349235314),(210,981902930159394931),(212,14698152083),(213,10537296017),(214,101716906524718),(216,5719170759724370239516),(217,8265105217604838694970),(218,41875550224943700084874300167228350496),(219,128103306305670),(220,1121528813467590809),(222,132502762119214),(226,9298212941231439978587),(228,95119232557102),(229,132503500111918),(230,39881180549390833732995647108125417504),(231,14362239022),(232,963850593868234867),(233,76171514199743421360849076),(234,1013426478418247825),(235,29319808766378283138105373),(236,136354475466848),(237,11142342363015744405542),(238,8043645193032022056987),(240,1085484072456282306),(241,132506252238926),(242,279807093454649707523289243680),(243,124806918717486),(245,136905372598445),(246,1117010369157660719),(247,14698537099),(248,41210814413729612334257904226591432730),(250,995413729243398294),(251,11584848044703789326362),(252,702645114417717281),(253,4746559263381889697719562751402031),(257,14362820723),(258,7896044216647773003834),(259,9187491972985744785565),(262,1013431426891710658),(263,7600923335263932358715),(264,2072690),(266,1032518163724700995380894203982),(267,1013431425616593053),(269,1121528813467312242),(270,8634004010904221769771),(271,7933050320630372941939),(272,37782879876059936313393181),(273,136905372655823),(275,942113),(276,13577312604387119996975),(277,8043748798918967836787),(278,1121523864994111669),(279,7084346956007787855919),(280,5111761502069282085085691826634816),(283,98967926169768),(286,1013424278791012509),(287,75263934278737916188688529),(288,98967590600871),(290,41210814262700928316155214492149743633),(291,1135012669616644157),(292,12013690994),(293,837768498751094899),(294,1121528810447405224),(296,873799493518180466),(297,8855139800492855009313),(298,12147933230),(301,616566985609856383613188612248),(303,1228846),(304,1121528812796248178),(305,968376185607340147),(306,9187564039927376658592),(310,4462655062553778140785109888090264),(311,136905372377202),(313,279805884528870633537433624608),(317,16643940385),(319,111225787599529898595065903),(320,777502515631912631258514415666),(323,8265123215508995792923),(326,136904298913999),(327,279803768576604373966018437152),(332,9150666053125850161198),(333,129203757473838),(334,14429692043),(335,10403012654),(336,1794162),(337,132504440086574),(340,132502762340398),(344,1085496714423746606),(346,1925234),(347,1532018),(348,1053944578527420462),(351,106662762463278),(353,14429913134),(357,16174620718),(358,940939013525403961419945697309),(359,10537320587),(362,343044507442738779007729504566237886537760),(363,15100780691),(364,39881018510468842743428384800391946272),(366,15705333875),(371,9187564040477468180656),(381,15235178610),(384,120411020517523),(385,16443531378),(388,856720401243413320762238025787),(389,139104933027954),(403,117112149532786),(407,1117005966950203439),(408,1117015867454496920),(416,1761313),(419,1135035763589070963),(420,136905641074802),(423,136352327688256),(425,963883583378350214),(431,1121528812863660146),(432,1121528813467639922),(433,12483354739),(435,136905372598448),(436,132505044328562),(437,136903225057464),(438,837760800223543411),(439,67706930105748257946779681),(440,16644751475),(442,117658214096924),(445,136353267212366),(447,950361787097858163),(449,9298280541962477658227),(453,113263389532298),(454,963883579619565615),(455,9298280537012527595635),(462,11141275762),(463,136353804320784),(466,8670933598224585375858),(468,91282754872022055330832474),(469,11806425149670160793647),(471,1008923428546789520),(482,8043483061248158343201),(492,1925207),(498,1139547611097473229),(501,1080969473349263407),(502,11806749408842458857489),(503,878307490923741217),(505,9150566931048664883227),(511,136904365957321),(515,4612095886679368613917),(523,6862891440529069260833),(530,1008911879848984609),(558,1117015863091470423),(569,12322906976431257542726),(588,16712106153),(612,8855301932278463569979),(614,74961702814824861019668632),(617,1392686),(625,309519165923766788373600247825),(626,309519165923766780676683456544),(650,10134568984),(657,1121523865262686420),(668,9298240005718076661856),(684,123709555286161),(695,11812519982),(699,9298140883638609731611),(703,8043618171438351753274),(706,1597526),(716,1135039612953764041),(717,1117005966950162479),(733,9187491965288492302489),(740,106664977121418),(789,10537279627),(793,1932159145617358880),(794,3547451),(797,927847086018789423),(816,19647258394225192691089440),(820,3547439),(825,3383611),(836,3547457),(846,1080944184179867760),(863,3514715),(868,136904768397462),(877,37783396411922745173442592),(878,2974017),(885,1053922586415644778),(904,3416445),(907,616567892008618259864667684896),(924,1441214007528095776),(930,684627416971264024),(931,12765561280206010277917),(963,14429667463),(965,837749804301860922),(966,864771402066083904),(968,309514329630138468605683433504),(971,927821796849270862),(981,1008919575893114927),(996,37781330205425513064038426),(998,29319808829428677921341469),(1003,279806791223248854758038175773),(1108,1310873),(1111,3383599),(1113,129360597014754399646646298),(1119,11806425149669892284448),(1120,8855419025868775497821),(1122,10738671751),(1127,15100723345),(1128,1761434),(1134,19647258443765338347929626),(1142,10537353369),(1144,3514721),(1147,136353804828750),(1149,3383643),(1153,1134987379708313724),(1157,29319845722916825407553568),(1160,11585302958295141015578),(1161,138555109851260),(1166,136354475982944),(1168,10134569046),(1169,136353804664890),(1172,58034342988732405725528122),(1174,968356393055764614),(1175,102814740168794),(1181,1761440),(1186,3383631),(1196,8855144300796162654320),(1201,94905289007702009469853725),(1207,3481969),(1209,1135030266030686301),(1213,11806208971939372072977),(1226,1008926723457204320),(1236,120410952917126),(1238,279807093454708262015361998880),(1244,1080943079768596527),(1245,14020088508102268911676),(1254,9298140877039728304144),(1257,14698070155),(1267,1261715),(1272,14698152075),(1275,14429692049),(1278,11585361481450796834863),(1280,15100756113),(1287,14027399334),(1288,1121520016703504534),(1290,10738704523),(1291,14698602630),(1299,1695939),(1305,16175087785),(1309,1261601),(1314,67707557569739948162424879),(1317,927843787483856943),(1319,309514329630133965006056054801),(1333,8043708243427744768027),(1334,136905574195416),(1337,616566981956874076480680198176),(1351,544757697290793403921059741836),(1353,10335895638),(1354,130873008645351149733797930),(1361,136905372745894),(1367,1080977169931173935),(1372,1310855),(1375,1053944578527281198),(1376,12349300883),(1377,309519165923766788923356061713),(1398,136353804419100),(1401,1950160347839561760),(1402,864793943195304000),(1403,1080966725309087856),(1405,10537353361),(1406,1017931177355690118),(1410,136903627710614),(1416,11141382291),(1421,136905372663992),(1423,9298172442926029996188),(1424,11806479192865622065184),(1426,139104932921525),(1439,118207299010694),(1445,1053921484756082735),(1454,12987016787981905813536),(1460,11585037196439035723823),(1465,123708951314577),(1471,1117015867252736089),(1474,1080981022584717456),(1476,986394982230483078),(1479,675620217716523094),(1480,8634085116382599127127),(1485,1843353),(1496,12987016787981637378080),(1497,1008925627905581208),(1508,10738704531),(1516,12349341843),(1522,873799492578656390),(1535,15705333939),(1556,9150566931049000927325),(1565,136904432885932),(1566,8633760842366491402264),(1570,1134986279256711215),(1573,136905574195384),(1578,837748700830187567),(1580,1116972981198831731),(1584,136354475171936),(1585,702640712008982556),(1592,11806425149670160719904),(1593,136354073329754),(1594,15101075610),(1602,117660630016064),(1604,12550643857),(1618,15100780694),(1619,9150639005135377129515),(1630,8855491099955487432747),(1631,1253409),(1638,136355549724784),(1651,9298122867041077305433),(1655,9298240005716868702286),(1668,66497856833785376934101131),(1676,9298212957725321977899),(1677,136355548913776),(1679,74961665925842512922214550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2a8c5c489e702c9 0xb741a381ef013a 0x1dc00f8037004e 0x3a468440a380fe) (w 0x18d400789630eda 0x10d436884990862 0x784014834906be 0xa843fe880b013a)) (q (w 0x1f6c401878d02a6 0x74c2938027007e 0x28c137807f0032 0xdc111802b00ee) (w 0x17c62540d9803e 0x1a244bd827d1636 0x1c9410284dd0da2 0x3741238afb11da))) (q (q (w 0x1f943c5849f14e6 0x9c01f80190fe6 0x28c1b482a100fe 0x36400f80370446) (w 0x40e04e816a80bf 0x1b44625868907d9 0x78401487410692 0x312a082c09d07c6)) (q (w 0xd2436882c915e6 0x54c0f08029020a 0x1dc01f80d900be 0x149c05182a100fe) (w 0xdc111802b013a 0x258c3b6405f803e 0x1f6c401880b0ffa 0x18d407380dd05ea)))) (q (q (q (w 0x10d436880970d12 0x784014832706be 0x9f4149824103d6 0x2e40d1839d0492) (w 0x274111802b00be 0x1fc05182a104de 0x7c01b803f0032 0x29141b3402980ee)) (q (w 0xd24625405f83fe 0x4dc08b80fd04fa 0x173c10888770592 0x21bc111802b00be) (w 0x1f9c40d87a10ffe 0x6401b80770052 0x1b4014c01f007e 0x129c0c64037803e))) (q (q (w 0x153c3b680dd03ba 0x200c04087fd00ce 0x1f6c3fb88051016 0x17e00f803f0032) (w 0x1fcc033857f02cd 0x84401f80190fbe 0xa401b82a1056a 0x4330406d803e)) (q (w 0x6fc05d84a50946 0x1df42a789bb04fe 0x610487850eee 0xfc68c857711b9) (w 0x1b415a82a100be 0xa401b821101ba 0xff404140778032 0xa040e287470c26))))) (q (q (q (q (w 0xea413a407f90c2 0x2da4166827d0476 0x403b807f022e 0x23ec388896f0156) (w 0x1a0434288af0ce6 0xfc10487390cfe 0x17c146802b0ba6 0x37403682b50542)) (q (w 0xa401b821100ce 0x26e203bc019003e 0x101c3e4837316e6 0x218c3bf8cbd01c2) (w 0xfc0338077112e 0x84415a82a100be 0x1b4014801f006e 0xf940a9403f944e))) (q (q (w 0x15401b83610082 0xfc0f183df0a4e 0x7c1d88029033a 0x4740d88afa8053) (w 0x2f2450a836f013e 0x2ae4067802101f6 0x16ea01bc1210043 0x5640fc803f852a)) (q (w 0x17a020c12100ce 0x44c04782110542 0x15600c8029006e 0xc2020c2a10081) (w 0x1d1428a8481052a 0xc645b9816d025e 0x1041958011002a 0x2ae4047821100aa)))) (q (q (q (w 0x7c00c80370242 0x35413240318052 0x2640f183df011a 0xa409080370062) (w 0x7e00c83b1003e 0xdc4014c0c304bd 0x80c03580870063 0x5c42f3844e806f)) (q (w 0x30c0cb82c302c6 0x80c01b82dd0062 0x30c0cb836c8063 0x1e443018866806f) (w 0x1063f885f7113a 0x329c0ed818504c5 0x82408488af0082 0xd3c1e387f10f6a))) (q (q (w 0xc400c837b0b96 0x2342020c0c3003e 0x9431d405582fa 0x1f5c035c76d00bf) (w 0x17dc40180550ffa 0x6400f87f90fb6 0xd8c00c805480db 0x1f6c0ba806a80ab)) (q (w 0x1c9a035c019003e 0x1ff203bc061004a 0x1b4405806b00aa 0x156018801906c6) (w 0x1f82035c363142d 0x1df2036c01f043a 0xf1c5ae84730942 0x23440ed80e900da)))))) (q (q (q (q (q (w 0x1a1c457894511e2 0x9dc13e88bf0cfe 0x144c116824b015e 0x2cfc1158185067e) (w 0x17dc1b180c306da 0x1b410788dc8103 0x7c00c87e114d6 0x113c22a828e80db)) (q (w 0x30c560809304fa 0x20405e806d11a2 0x1f82040c2090bee 0x113c5ae83fb0612) (w 0x1a1c22a88fb11e2 0x374638890b0cfe 0x82400f801912e6 0x2f414e8b3e8107))) (q (q (w 0x1ac0408083010f 0x30c020805506c6 0x346c020c2030062 0x22cc319807280ab) (w 0x132446080db007a 0x7fc4dc89f711a2 0x552035c0c3100a 0x1f3403186bf08c6)) (q (w 0x1dfc46080db1166 0x2abc4fb88d10992 0x31c3af801d00d6 0x285c431822b0a26) (w 0xdb41b18b050d3a 0x21ec3d680310186 0x1c3f68019100a 0x154020801f1086)))) (q (q (q (w 0x2654468401d8406 0x6fc2fb886e8083 0xb1c0ba88dd10ee 0x15642e8779050e) (w 0x10402a89f70f55 0x82400f87e706c6 0x7443880190ffe 0x1b1200ec2030062)) (q (w 0x31cc5d8888f0252 0x134c0dd88f70b9a 0x2c457e845d09ea 0x65c150825f017e) (w 0xa4015801f056a 0xa240d64031803a 0x15600e82b48083 0x134c0e48c3b03cd))) (q (q (w 0x97c05f8afd157e 0xa40188197056a 0x1ff2018c01d003e 0x9401c80638542) (w 0xad440180610e4e 0x7c00c87db0ff2 0xe602f803880d7 0x210400182111091)) (q (w 0x17e00f87e1107a 0x20c4fb806100a1 0xa8415a805f0422 0x6403582090186) (w 0x1ae00e801f0062 0x7c3fc80390fb5 0xad440140398032 0xc400e80738072))))) (q (q (q (q (w 0x7400c80630032 0x20600f88f680c7 0xb6402280610321 0x20400f87f10366) (w 0x20e018806b00c6 0x47c07f80db03ed 0x4243398061023a 0x8242e687b5194e)) (q (w 0x204015801d056a 0x20c018806b00c6 0x6fc15a81868107 0x2ac12b82c5009a) (w 0x1404344866918e2 0x2ec413980450da2 0x20c058845d051e 0xac00e8081078e))) (q (q (w 0xc4031820900d6 0x7415a805e808b 0x1d22026c03100c6 0x4d43f280ed11da) (w 0x794478849f01ba 0x9fc2a786f5135a 0x643f982b50fd6 0x1d9202fc211078e)) (q (w 0x37405a81e5187a 0x3c407a80ed014a 0x84400c845b023e 0x18c022804d056a) (w 0x74018806b0056 0x2c8468c81da808b 0x9e43448669030a 0xa3c5d8827d0da2)))) (q (q (q (w 0x84410480450103 0x18c026805f056a 0x74018806b0056 0x2e443ac8002808b) (w 0x372001c45b19ce 0x31c45908c450c56 0xc5d886d10d12 0x2fc05c80b105aa)) (q (w 0xad410882090032 0xac031804d00be 0x20e00e803100d6 0x18408e813f00a1) (w 0x84410480190006 0x18c026805f056a 0xc400f806b0056 0x2040418045003a))) (q (q (w 0x84402f82b50106 0xac0318209009a 0xe00e803100d6 0xc018c0291999) (w 0x4345ff8088808b 0x1a7457e84d30392 0x65c12f80bf0186 0x1c00f804500aa)) (q (w 0x7c55740458006 0xa82026c003008a 0x4ec4ac4051803a 0x32f41bb81d70efe) (w 0x14443182b51116 0x64402801d009a 0x7c42180070fda 0x14f2001c0450006))))))) (q (q (q (q (q (q (w 0x21dc29c8b210dba 0x134c0ff81bb0422 0x2bf42b7886f09ea 0x97c05f80c3074a) (w 0x643ff87e7032e 0x11600e8003003e 0xba026c21110ed 0x1461048b210dba)) (q (w 0x217415a886f009a 0x20ec3f3801d0542 0x1ffc4388045003e 0x9d2001c0190006) (w 0x9f40c2867313fa 0x31c408b86610cfe 0x4e200ec1bf0412 0xb5c50a80459572))) (q (q (w 0x1e1c59f404d827a 0x6a44f8804480ab 0x7c5254045828e 0x18e1638c6280bf) (w 0x1ae00f80190c75 0x30c15c80050749 0x233c50080bf0172 0x160cb8003003e)) (q (w 0x2063fe82b503f5 0x29a012c025008a 0x180c06182c707e6 0xa641b887f10f06) (w 0xc026803b0b96 0x17341e582448107 0x23dc491839f1226 0x84412f80c30056)))) (q (q (q (w 0xec0028083056a 0x200a002c031003e 0x1cc3fe40318072 0x1400c834f0542) (w 0x27dc06b87828073 0x23ec388832f008a 0x2c8433f86810ce6 0xdc400f8209113a)) (q (w 0xcba039c5cb0fe2 0x172c1b8807300d2 0x53c02f4073803e 0x1cc15a40839246) (w 0x23600180050072 0xb04163805715d9 0x223c028801d1226 0x23dc63985cd0f6a))) (q (q (w 0x7c022814f0056 0x1401c80730106 0x1982028c08d0006 0x6fc104801d02ba) (w 0x1b45a5806300af 0xa840618ca50412 0x1440f680638006 0xe40398083011a)) (q (w 0xe60028003003e 0xe4666814f155d 0x16001801f000a 0xe600c821101b9) (w 0x51c2ac820d09d9 0x1024289852280a3 0x30c508845106da 0x173c015846f0602))))) (q (q (q (q (w 0x26a039c003000a 0xac23781470186 0x20e00180050b9e 0x30400680931525) (w 0x1cc04180c31422 0x1400f85cf0056 0xa7c07c400d8006 0x233c50082a10116)) (q (w 0x11f410680a880e7 0x1c5a028c05108ee 0x8c41a483bf0412 0x64108823f09e2) (w 0x5440398147003e 0x340028051056a 0x1fc44840838006 0x25bc0558001003a))) (q (q (w 0x22bc33988fb0e22 0x31c433f86810d0a 0x127402581b50462 0x11f401580a90072) (w 0xad4041846f08ee 0x640a8807300a2 0xc00285d3003e 0x341504039801a)) (q (w 0xbec02080888097 0x97c05f80c315fa 0x184a020c01f032e 0x8a46778c450592) (w 0x1a14388896f00be 0x9f42d988bf0d02 0x85c296836b0bd2 0x81c27683bf093a)))) (q (q (q (w 0x844035801f027a 0x140068041056a 0xaa039c0390006 0x74031800100fe) (w 0x25bc055805f188a 0x22bc33988fb0e22 0x31c433f86810d0a 0x1ac03980dd00da)) (q (w 0x641f585d30422 0x12c15a80050082 0x1ff2031c039001a 0x72018c0190062) (w 0x1e5442088490592 0x17a036c01f0fc2 0x19cc05f81931222 0xb04175867f02e6))) (q (q (w 0x2b413e8a8f117e 0x9b406d80e904a2 0x4f410b823d074e 0x2039c019017a) (w 0x17c622801d00fe 0x23ec388896f0156 0x1a0434288af0ce6 0x1cc06e8c710cfe)) (q (w 0xac018821100da 0x11dc23e84810192 0xad4020806308de 0x6400680390096) (w 0x600285d30006 0x6fc1108211112d 0xad4021888b09a6 0xac34e85cf1402)))))) (q (q (q (q (q (w 0x53c55c877f10c6 0x140a3815100a2 0x210c00180070fda 0x122006c001003e) (w 0x8dc0f480470572 0x1a740c580090536 0x15bc05f80c302f2 0x7c00c819704be)) (q (w 0x40018007000a 0x40068aaf001a 0x17342c24001803e 0x1e00080059062) (w 0x15c10882c91069 0xac1ec88250b9e 0x13c00385d301be 0xc5c3fb87df1052))) (q (q (w 0x640018001063a 0xe45484248003 0x1e00081210032 0x260d5862b0271) (w 0x2ae400480190129 0xae2006c0010242 0x28040cb82bf0536 0x44c000401d919e)) (q (w 0xe611380008063 0x1fe2020ccbf0001 0x7c00c87db004a 0x30a40f84025803a) (w 0x173447b891307e6 0x105c1e2821101ba 0xc401c8041004a 0x240068045003a)))) (q (q (q (w 0x48400f80191572 0x36000802d0682 0x2c412f4007800e 0xc601d804d03f2) (w 0x17341cf812f0ec5 0x1c018804100d6 0x40168341001a 0x48400c8020800f)) (q (w 0x861298804801b 0x6dc23b81d500e1 0xca01cc5eb0bda 0xd2418581d5163e) (w 0x2f9408d803d0072 0x22a40ab805117b2 0x11dc0ea40339572 0x39201cc0cd0302))) (q (q (w 0x19fc45780ab022e 0x9f420b82090756 0x89c15a80330462 0x8400e803901ba) (w 0x6402881571152 0x1c0068121003e 0x3a40bb401d8002 0xfdc10b83a7010a)) (q (w 0x2e1416b803f06d6 0x5cc0864021840e 0xb5c0108ab9142a 0x1c0068341003e) (w 0x86000801d0242 0xce0fc81230e95 0x3400e803f0042 0x40908019000e))))) (q (q (q (q (w 0x3b425c849a800f 0x9f454a86e4803b 0xb240df8117005e 0x84415a8835104a) (w 0x205c02782090b9e 0xc5c18d831d003a 0x206c407878f0632 0x7c454874f0266)) (q (w 0x48401687df1052 0x1c00080190fee 0x48400388a907de 0x932000c0190002) (w 0x3240a681070ace 0x1e2938b2507ca 0xa9200ec01f065d 0x2c44180802181a2))) (q (q (w 0x30c01b82c304aa 0x180c16e8a330046 0x400f8019032e 0x40cb8074805b) (w 0x283c68f8352805f 0x28cc2a2858b075e 0x624151852b0522 0x6641bf80130232)) (q (w 0x5fc09c80b904aa 0x400f82b10536 0x2c42009c19706c6 0x87c22782550042) (w 0x8c06180370586 0x4c16e8a330a3e 0x7c00c802f032e 0x641a740138002)))) (q (q (q (w 0x274c0d481388043 0x126a011c0b1027e 0x105419881f50716 0x26a44e981390602) (w 0xdc4011801f0186 0x7c2cd402386c6 0x8e0098023005f 0x128444e85f703e1)) (q (w 0xfcc3c18175058e 0x172c1bd87f110ce 0x8c0098021003e 0x8663083630012) (w 0x4e010802f0025 0x1e0c03481751139 0xdc400487f110ce 0x1140a38ab90b96))) (q (q (w 0x18401640218026 0x7c2e588470e7e 0x30c1b840238042 0xfcc3c182c7014e) (w 0x172c3f88809009a 0x4e00980230032 0x4c2e580210039 0x21c101401384f6)) (q (w 0x56c49d401d86c6 0x11bc1c140218032 0x932003c0071422 0x42c0958059044a) (w 0xac06186c9003e 0x4c00085270b9e 0x8c00380208047 0x173c01580c3016e)))))))) (q (q (q (q (q (q (w 0x1e00e80010026 0x4e2004c06f0011 0x30c00382cf0036 0x6e00382a08027) (w 0x4b200ec0070569 0x31cc491839f0792 0x9f448e88f71226 0x72c04880130076)) (q (w 0x40038211003e 0x1aa009c01b0012 0x86009801b0012 0x211c42482c900f9) (w 0x2732011c01f0fc2 0x293c39f402d80c2 0xb2401686db10ce 0x1eac0118c55188a))) (q (q (w 0x7c00480130042 0x4e00d80070422 0x248c5bf87cd15d9 0x2c406181ff18e6) (w 0x65c12f856f03b2 0x2043fc40218076 0x1c00f80190fb6 0x1fc436d87f2805b)) (q (w 0x16c68c81d6805f 0x7c201bc78510d2 0xdc36d886707e6 0x740718023005e) (w 0x3744b98021005a 0x64108801b0026 0xea009c007003e 0x7c00c80250c76)))) (q (q (q (w 0x4a00ec0070026 0xb3403f4021809a 0x19cc47d87110b9a 0x244c639892315da) (w 0x30c33f86810056 0x72c13e825f05ea 0x37400e82a1056a 0x400382110042)) (q (w 0x53c52580238032 0x43a012c013003e 0x211c3b982150d02 0x1ec3a0402d803e) (w 0x940168b4b00c2 0x53c06281430292 0x4c15082b5003e 0x1c1088021003a))) (q (q (w 0x7c2009c0230002 0x2bb42e680e1094e 0x23dc4898c731246 0x37401180130056) (w 0x84415a82a10042 0x4e003801f0032 0x48400c80090005 0x6404a80130036)) (q (w 0x134001c0130242 0x765cd81f88013 0xc09080cb0061 0x1ff2010c0010026) (w 0x643ed87f903f6 0x1c1084023803e 0xfc45cd84cc804b 0x240128b1f0682))))) (q (q (q (q (w 0xc00d80130242 0x84011801d0002 0x6c00182b50012 0x8a001c0070026) (w 0x1fe401d801b00ee 0x1c15a801f0032 0x1540c782b88013 0x4e00382b5167e)) (q (w 0x1c06182cf0122 0x65c154810c803b 0x18ac08140218396 0x8e001800100de) (w 0xc003801f0041 0x7600e80218002 0x17241a8819301a5 0x28408880e9125a))) (q (q (w 0x8bc0f481eb075e 0x2cc13080b700a6 0x9400c81d30186 0x4001800704de) (w 0x7c00e80bd0046 0xfd40f5401d8036 0x166414a810d1766 0x1741818a6d1896)) (q (w 0x2f40128023003a 0xc15a801f0032 0x7600d8001000e 0x3e0de82cb001d) (w 0x3c04880130041 0x4001800704de 0x1fcc01b8848801f 0x9400780e3024e)))) (q (q (q (w 0x34004801b003a 0xc15a801f0032 0x28ca004c001000e 0x86c12684990606) (w 0x1c001800904de 0x27400240038002 0xa9c000c0010006 0x162fd80008007)) (q (w 0x2003c6050001 0x3cc000400981ee 0x3e0758000801b 0x2009c0ef0001) (w 0xadc000401b8c0e 0xe0018928803b 0x200fc92f0001 0x4c4000402195ea))) (q (q (w 0x9657b80008047 0x2015c0790001 0xa40e740019912 0xd441154029803a) (w 0x212a017cb3f005b 0x153c4d6849f0036 0x20dc42a800710a6 0x2344642884d10b6)) (q (w 0xc600280290b9e 0x321442681cd106d 0xa42e4827d005a 0x25cc2e78921171e) (w 0x34004800f0026 0xdd2018c0050062 0x139439782d10002 0x127c0038853006a)))))) (q (q (q (q (q (w 0x216c425884d10aa 0x1400d85cf190a 0x742000c02911a2 0x340098035967e) (w 0x89c01880270002 0x446883708003 0x24009802c8063 0x4c09c8371017e)) (q (w 0x60008031001a 0x1c00282dd0201 0x23441b888d10002 0x9c412d838e805b) (w 0xdc455183ff0a4e 0x406180b1000a 0x47c016800705ba 0x34061802e805b))) (q (q (w 0xdc2017c0130012 0x4002802f0202 0x600382dd005a 0x2400681a5167d) (w 0xc6000802d0026 0x4018802b03a1 0x64016800d0026 0x28041c680288003)) (q (w 0x216a016c00111a2 0x214c4258855033e 0xc664285cf06ea 0xb9c0328a33045d) (w 0x1450082dd0062 0x4033801b0052 0x1c01688d106e2 0xb663a80008037)))) (q (q (q (w 0x6e0168a3b0035 0x40a38ab90069 0xb600d8013001a 0x240c01284a709c5) (w 0x843758797002e 0x4c006801f0046 0x2fc508838c8063 0x2400980c10062)) (q (w 0xc600080290036 0xc4009800d0205 0x1c016801b000a 0xd40c98aa2806b) (w 0xb7401680050062 0x3462c402d800e 0xd600d80318026 0x6c016802f06e1))) (q (q (w 0xac01a402d8032 0x240c0cf80248057 0x7c01180210dd6 0x340148007004e) (w 0x140bd80330026 0x3c0008009005a 0x9c08140058036 0xb4009800d000a)) (q (w 0xb2002c0190036 0x1baa002c0050056 0x5c1df80031586 0x13c400c8025000e) (w 0x2424081b902f6 0x4c48184a7001e 0x7c011800d0342 0x40028143118a))))) (q (q (w 0x2314018801b005a 0x6c00080050286 0xe0058001803a 0x2002c0110001) (w 0x173c00e4007802a 0xc0008b3f1026 0x5000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4072,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1184,Z2076,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1411,Z2268,Z3615⟩,⟨Z695,Z1649,(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨(R u82 Z914 82),Z1881,Z2904,Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1222,Z2117,(R Z3229 u128 128)⟩,⟨(R Z509 u66 66),Z1439,Z2333,Z3665⟩,⟨Z777,(R u34 Z1715 34),Z2647,Z3899⟩,⟨(R u18 Z986 18),(R u98 Z1938 98),(R u125 Z2944 125),Z3999⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1264 91),(R u59 Z2178 59),Z3417⟩,⟨(R u79 Z556 79),Z1500,Z2369,Z3741⟩,⟨(R u79 Z809 79),Z1753,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨Z1043,Z2013,Z2995,Z4020⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4128,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1323 82),Z2236,Z3536⟩,⟨Z628,Z1540,(R (R Z2460 u47 47) u64 64),Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2782,Z3937⟩,⟨(R u18 Z1094 18),Z2046,(R Z3097 u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,Z2091,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1424 91),Z2276,Z3619⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u91 Z948 91),Z1894,(R (R Z2910 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨Z146,Z4096,Z146,Z146⟩,Z1226,(R u98 Z2145 98),Z3323⟩,⟨Z521,Z1455,Z2341,Z3688⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),(R u115 Z2679 115),Z3904⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2948,Z4004⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4113,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u91 Z1277 91),Z2205,Z3458⟩,⟨Z588,Z1504,Z2375,Z3760⟩,⟨(R u79 Z813 79),(R u115 Z1780 115),(R u125 Z2744 125),Z3924⟩,⟨Z1052,Z2020,Z3016,Z4024⟩⟩,⟨⟨⟨Z379,Z4132,Z379,Z379⟩,(R u82 Z1332 82),Z2252,Z3543⟩,⟨(R u79 Z646 79),Z1546,Z2479,Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2795,Z3943⟩,⟨(R u82 Z1114 82),Z2053,(R (R Z3118 u123 123) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4081,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1211,Z2100,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1428 91),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u115 Z2624 115),Z3874⟩,⟨(R u115 (R u91 Z961 91) 115),Z1905,(R u59 Z2915 59),Z3991⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4100,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1230,(R u98 Z2154 98),Z3335⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R Z1473 u31 31) u61 61),Z2348,Z3706⟩,⟨Z795,(R u98 Z1735 98),Z2690,Z3908⟩,⟨(R u82 Z1009 82),Z1958,(R Z2962 u123 123),Z4011⟩⟩,⟨⟨⟨Z276,Z4117,Z276,Z276⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨Z610,Z1516,Z2379,Z3764⟩,⟨Z818,(R u115 Z1792 115),Z2756,Z3928⟩,⟨Z1064,Z2031,(R u59 (R (R Z3042 u27 27) u51 51) 59),Z4029⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4137,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u91 Z1375 91),Z2256,Z3561⟩,⟨(R u79 Z657 79),Z1623,(R (R Z2486 u111 111) u128 128),Z3829⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z2804,Z3948⟩,⟨Z1129,Z2057,(R (R Z3122 u123 123) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1215,Z2112,(R u125 Z3211 125)⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,Z1433,(R u125 Z2319 125),Z3647⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3879⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R u59 Z2926 59),Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1234,(R u98 Z2161 98),Z3378⟩,⟨(R u91 (R u79 Z550 79) 91),(R u125 Z1491 125),Z2359,Z3733⟩,⟨(R u79 Z805 79),(R u98 Z1740 98),Z2710,Z3913⟩,⟨Z1021,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2978,Z4015⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u18 Z1303 18),Z2229,Z3505⟩,⟨Z617,Z1534,Z2453,Z3794⟩,⟨Z823,(R u34 Z1811 34),Z2768,Z3932⟩,⟨Z1076,Z2042,(R u59 Z3075 59),Z4033⟩⟩,⟨⟨⟨Z406,Z4144,Z406,Z406⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2262,Z3595⟩,⟨Z669,(R (R Z1631 u31 31) u64 64),(R u115 Z2525 115),Z3847⟩,⟨(R u82 Z907 82),Z1867,(R (R Z2881 u55 55) u64 64),Z3952⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2063,(R u127 (R u125 Z3153 125) 127),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4074,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1187,Z2077,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1412,Z2271,Z3616⟩,⟨Z701,(R Z1653 u95 95),(R u34 (R u18 Z2560 18) 34),Z3856⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,(R u34 Z2119 34),Z3317⟩,⟨(R Z510 u66 66),Z1440,Z2335,Z3680⟩,⟨Z788,(R u34 Z1716 34),Z2666,Z3900⟩,⟨Z995,(R u98 Z1942 98),(R u125 Z2945 125),Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1265 91),(R u59 Z2184 59),Z3434⟩,⟨(R u91 (R u79 Z557 79) 91),Z1501,Z2370,Z3756⟩,⟨(R u79 Z810 79),(R Z1770 u51 51),(R u125 Z2731 125),Z3918⟩,⟨Z1046,Z2016,Z3003,Z4021⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4129,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1325 82),Z2241,Z3538⟩,⟨Z637,Z1541,(R Z2461 u64 64),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2783,Z3938⟩,⟨(R u82 Z1103 82),Z2047,Z3111,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1192,Z2093,Z3177⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1425 91),Z2294,Z3620⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u115 Z950 115),Z1900,(R Z2911 u128 128),Z3986⟩⟩,⟨⟨⟨Z150,Z4097,Z150,Z150⟩,Z1227,(R u98 Z2148 98),Z3325⟩,⟨(R u79 Z539 79),(R (R Z1469 u31 31) u61 61),Z2343,Z3697⟩,⟨Z792,(R u98 Z1730 98),(R u115 Z2680 115),Z3905⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u125 Z2955 125),Z4008⟩⟩,⟨⟨⟨Z247,Z4114,Z247,Z247⟩,Z1286,Z2211,Z3488⟩,⟨Z590,Z1507,Z2376,Z3761⟩,⟨Z814,(R u115 Z1789 115),(R Z2749 u119 119),Z3925⟩,⟨Z1053,Z2021,(R u63 (R u59 Z3019 59) 63),Z4025⟩⟩,⟨⟨⟨Z395,Z4133,Z395,Z395⟩,(R u82 Z1334 82),Z2253,Z3553⟩,⟨(R u79 Z647 79),Z1548,(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2799,Z3945⟩,⟨(R u82 Z1115 82),Z2054,(R (R Z3119 u123 123) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2102,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1429 91),(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R u115 Z2630 115),Z3875⟩,⟨(R u115 (R u91 Z963 91) 115),(R u34 Z1910 34),(R u59 Z2916 59),Z3992⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4101,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1231,(R u98 Z2157 98),Z3337⟩,⟨(R u79 Z545 79),Z1479,Z2356,Z3716⟩,⟨Z796,(R u98 Z1736 98),Z2691,Z3909⟩,⟨(R u82 Z1010 82),(R (R Z1979 u47 47) u55 55),Z2965,Z4012⟩⟩,⟨⟨⟨Z277,Z4119,Z277,Z277⟩,(R u18 Z1296 18),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z611,Z1527,Z2380,Z3773⟩,⟨Z819,Z1794,Z2757,Z3929⟩,⟨Z1065,Z2039,Z3071,Z4030⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4138,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u91 Z1381 91),Z2257,Z3589⟩,⟨(R u79 Z658 79),(R (R Z1628 u31 31) u64 64),(R Z2487 u128 128),Z3830⟩,⟨(R u82 Z902 82),Z1852,Z2805,Z3949⟩,⟨(R (R Z1151 u31 31) u55 55),Z2058,(R Z3123 u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1216,Z2114,(R u125 Z3212 125)⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,Z1436,(R Z2324 u111 111),Z3651⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R (R u115 Z2644 115) u123 123),Z3881⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R u59 Z2927 59),Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4105,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1235,(R u98 Z2163 98),Z3385⟩,⟨(R u79 Z551 79),(R u125 Z1492 125),Z2365,Z3735⟩,⟨(R u79 Z806 79),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z1023,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2989,Z4016⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4123,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1306 18),Z2230,Z3508⟩,⟨Z618,Z1536,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z829,(R u34 Z1813 34),Z2778,Z3933⟩,⟨(R u18 Z1081 18),Z2043,(R u59 Z3079 59),Z4050⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2265,Z3596⟩,⟨Z671,Z1643,Z2539,Z3848⟩,⟨(R u82 Z909 82),Z1874,(R (R Z2883 u55 55) u64 64),Z3954⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2064,(R u127 (R u125 Z3154 125) 127),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4075,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1188,Z2083,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1413,Z2273,Z3617⟩,⟨Z703,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3857⟩,⟨Z917,Z1892,(R (R Z2907 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u34 Z2125 34),Z3319⟩,⟨Z512,Z1446,Z2337,Z3682⟩,⟨Z789,(R u34 Z1719 34),(R Z2671 u51 51),Z3902⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2946,Z4002⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1273 91),(R Z2192 u47 47),Z3439⟩,⟨(R u91 Z558 91),Z1502,Z2371,Z3758⟩,⟨(R u79 Z811 79),Z1777,Z2733,Z3921⟩,⟨Z1048,Z2018,Z3004,Z4022⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4130,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R u82 Z1329 82),Z2242,Z3540⟩,⟨Z638,Z1542,Z2474,Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2793,Z3939⟩,⟨(R u82 Z1109 82),Z2051,Z3112,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1202,Z2094,Z3197⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1426 91),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z720,Z1659,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u115 (R u91 Z952 91) 115),Z1901,Z2912,Z3988⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,Z1228,(R u98 Z2151 98),Z3327⟩,⟨(R u91 Z541 91),(R (R Z1470 u31 31) u61 61),Z2344,Z3703⟩,⟨Z793,(R u98 Z1731 98),(R u115 Z2681 115),Z3906⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R u125 Z2956 125),Z4009⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4115,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3489⟩,⟨Z591,Z1510,Z2377,Z3762⟩,⟨Z815,Z1790,Z2753,Z3926⟩,⟨Z1057,Z2025,(R u63 (R u59 Z3024 59) 63),Z4026⟩⟩,⟨⟨⟨Z397,Z4134,Z397,Z397⟩,(R u91 Z1369 91),Z2254,Z3559⟩,⟨(R u79 Z648 79),Z1551,(R (R Z2484 u111 111) u128 128),Z3826⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),Z2800,Z3946⟩,⟨(R u82 Z1120 82),Z2055,(R (R Z3120 u123 123) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1213,Z2103,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1430 91),(R u125 Z2308 125),Z3639⟩,⟨(R u79 Z751 79),(R u34 (R u1 Z1669 1) 34),(R u115 Z2636 115),Z3877⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2921,Z3993⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4102,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1232,(R u98 Z2158 98),Z3339⟩,⟨(R u91 Z546 91),(R u125 Z1480 125),Z2357,Z3719⟩,⟨Z797,(R u98 Z1737 98),Z2699,Z3910⟩,⟨(R u82 Z1011 82),Z1985,Z2966,Z4013⟩⟩,⟨⟨⟨Z281,Z4120,Z281,Z281⟩,(R u18 Z1297 18),Z2223,Z3496⟩,⟨Z612,Z1528,Z2435,Z3774⟩,⟨Z821,(R u34 Z1801 34),Z2761,Z3930⟩,⟨Z1070,Z2040,(R u59 Z3073 59),Z4031⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4139,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2259,Z3591⟩,⟨(R u79 Z659 79),(R (R Z1629 u31 31) u64 64),Z2488,Z3831⟩,⟨(R u82 Z903 82),Z1854,Z2859,Z3950⟩,⟨Z1156,Z2059,(R u127 (R u125 Z3151 125) 127),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2115,(R u125 Z3213 125)⟩,⟨⟨(R Z484 u2 2),Z4167,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1437,Z2329,Z3654⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3895⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u59 Z2928 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1259 u27 27),Z2170,Z3388⟩,⟨(R u91 Z554 91),(R u125 Z1493 125),Z2367,Z3738⟩,⟨(R u79 Z807 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨Z1037,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2992,Z4018⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1316 82),Z2233,Z3517⟩,⟨Z624,Z1538,(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z2779,Z3935⟩,⟨(R u18 Z1082 18),Z2044,(R u59 Z3080 59),Z4051⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,Z2266,Z3613⟩,⟨Z690,Z1644,Z2541,Z3849⟩,⟨(R u82 Z910 82),Z1875,(R (R Z2884 u55 55) u64 64),Z3956⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2065,(R u127 (R u125 Z3161 125) 127),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2088,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1421 91),Z2275,Z3618⟩,⟨Z716,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R (R Z941 u27 27) u51 51),Z1893,(R (R Z2909 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4095,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1225,(R u34 Z2135 34),Z3321⟩,⟨Z516,Z1447,Z2339,Z3684⟩,⟨Z790,(R u34 Z1720 34),(R u115 Z2678 115),Z3903⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2947,Z4003⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1274 91),Z2200,Z3452⟩,⟨Z567,Z1503,Z2374,Z3759⟩,⟨(R u79 Z812 79),(R u115 Z1778 115),(R u125 Z2734 125),Z3922⟩,⟨Z1051,Z2019,Z3007,Z4023⟩⟩,⟨⟨⟨Z353,Z4131,Z353,Z353⟩,(R u82 Z1331 82),Z2250,Z3542⟩,⟨(R u79 Z645 79),Z1545,Z2476,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z2794,Z3942⟩,⟨(R u82 Z1113 82),Z2052,Z3117,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1210,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1427 91),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R u115 Z2623 115),Z3873⟩,⟨(R u91 Z960 91),Z1903,(R u59 Z2914 59),Z3990⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,Z1229,(R u98 Z2152 98),Z3328⟩,⟨(R u79 Z543 79),(R (R Z1471 u31 31) u61 61),Z2345,Z3704⟩,⟨Z794,(R u98 Z1732 98),(R u115 Z2682 115),Z3907⟩,⟨(R u82 Z1008 82),Z1955,(R u125 Z2957 125),Z4010⟩⟩,⟨⟨⟨Z275,Z4116,Z275,Z275⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨Z598,Z1513,Z2378,Z3763⟩,⟨Z817,(R u115 Z1791 115),Z2755,Z3927⟩,⟨Z1063,Z2028,(R u63 (R u59 Z3030 59) 63),Z4027⟩⟩,⟨⟨⟨Z399,Z4136,Z399,Z399⟩,(R u91 Z1370 91),Z2255,Z3560⟩,⟨(R u79 Z656 79),Z1606,(R (R Z2485 u111 111) u128 128),Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),Z2802,Z3947⟩,⟨Z1126,Z2056,(R Z3121 u123 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4084,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1214,Z2106,(R u125 Z3209 125)⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,Z1432,Z2309,Z3644⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 (R u65 Z1689 65) 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3878⟩,⟨(R u18 Z973 18),(R u34 Z1917 34),Z2922,Z3994⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,Z1233,(R u98 Z2160 98),Z3341⟩,⟨(R u91 Z548 91),Z1490,Z2358,Z3724⟩,⟨(R u79 Z804 79),(R u98 Z1739 98),Z2700,Z3911⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z2977,Z4014⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u18 Z1299 18),Z2224,Z3498⟩,⟨Z616,Z1530,Z2446,Z3793⟩,⟨Z822,(R u34 Z1810 34),Z2762,Z3931⟩,⟨Z1074,Z2041,(R u59 Z3074 59),Z4032⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4140,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2261,Z3594⟩,⟨(R u79 Z660 79),(R (R Z1630 u31 31) u64 64),(R Z2512 u51 51),Z3832⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2880 u55 55) u64 64),Z3951⟩,⟨(R (R Z1177 u95 95) u119 119),Z2060,(R u127 (R u125 Z3152 125) 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,Z2116,Z3221⟩,⟨Z504,Z1438,Z2332,Z3661⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1714 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3896⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u125 Z2943 125),Z3998⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1262 91),(R u59 Z2173 59),Z3399⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1494 u95 95),Z2368,Z3739⟩,⟨(R u79 Z808 79),Z1746,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z1038,Z2011,Z2994,Z4019⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4126,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u82 Z1319 82),Z2235,Z3521⟩,⟨Z625,Z1539,(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z1824,Z2781,Z3936⟩,⟨(R u18 Z1087 18),Z2045,(R u59 Z3081 59),Z4052⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1406,Z2267,Z3614⟩,⟨Z694,Z1646,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u82 Z912 82),Z1880,Z2898,Z3957⟩,⟨Z1182,Z2070,(R u127 (R u125 Z3162 125) 127),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
