import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2536742 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225878470707) (lf 123709890977949) (lf 3195205)) (node (lf 5570224147) (lf 1414163272302936090) (lf 136905372803303) (lf 3539313)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 68727329415221) (lf 102265185058846)) (node (lf 12416589993) (lf 1777813) (lf 3293443) (lf 138555109113976))) (node (node (lf 13356032135) (lf 4094074931) (lf 6376054863) (lf 3162451)) (node (lf 47832446984211) (lf 4094074909) (lf 129758144512170) (lf 3416479)) (node (lf 10805829775) (lf 128657491869899) (lf 2039929) (lf 131953610063926)) (node (lf 129205167022219) (lf 12617996332616565440534) (lf 3408159) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 1396146674501828646) (lf 194621209362531) (lf 3408225)) (node (lf 963870386419851398) (lf 1499295) (lf 139104127639725) (lf 123154966773776)) (node (lf 123705863954589) (lf 113813011087502) (lf 68727329366077) (lf 131955220676686)) (node (lf 12684992653) (lf 16711885015) (lf 3244331) (lf 12684992653))) (node (node (lf 113809185431691) (lf 8120639543) (lf 127558852821190) (lf 3342697)) (node (lf 87421711769739) (lf 56630151028807) (lf 63228563054643) (lf 1966192)) (node (lf 56628540137479) (lf 16309215443) (lf 8658067577) (lf 131956428636256)) (node (lf 401425) (lf 120960977551514) (lf 3211577) (lf 401425)))) (node (node (node (lf 1204363) (lf 11289920813158069854226) (lf 16980386013) (lf 3162439)) (node (lf 12013707411) (lf 12550824091) (lf 131957033582760) (lf 3506547)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 1675407239156768820) (lf 126454441230366)) (node (lf 15637749897) (lf 1098999269854691476) (lf 3449251) (lf 15637749897))) (node (node (lf 2885804043) (lf 7852236853) (lf 53332555800609) (lf 3424599)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 1941613) (lf 3408255)) (node (lf 18144022470673) (lf 6241755211) (lf 13872528070710125199448) (lf 117660227125306)) (node (lf 1417261) (lf 118761685926086) (lf 3522847) (lf 1417261))) (node (node (lf 2080514063) (lf 12416639155) (lf 16242229475) (lf 3539297)) (node (lf 32437673631771) (lf 4094042145) (lf 138554573168812) (lf 136349106503696)) (node (lf 160532187676712) (lf 16175079569) (lf 14020102025498824769596) (lf 123159664394326)) (node (lf 3288686607) (lf 51133398278219) (lf 3457327) (lf 3288686607))) (node (node (lf 113810124955787) (lf 11511308765289750364200) (lf 127008761233574) (lf 3457387)) (node (lf 102814874558603) (lf 56630151012359) (lf 1666395090623021106) (lf 86871887822876)) (node (lf 127005875298439) (lf 16309182611) (lf 8658034801) (lf 128658296356966)) (node (lf 7583703085) (lf 68725987057755) (lf 3506491) (lf 7583703085)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 1135030266232520860) (lf 3244363)) (node (lf 12013756563) (lf 4094124085) (lf 59930564976683) (lf 3252619)) (node (lf 17044242358287) (lf 58829979607051) (lf 16980549875) (lf 138549069316126)) (node (lf 58827831877675) (lf 48934106587159) (lf 3383707) (lf 58827831877675))) (node (node (lf 5033517067) (lf 12685090997) (lf 12987084341976450662432) (lf 3359067)) (node (lf 118209782145171) (lf 139100906021037) (lf 68726792478765) (lf 3539327)) (node (lf 53328528793617) (lf 1695823) (lf 136905574121688) (lf 128655343566906)) (node (lf 4094042157) (lf 118211594469526) (lf 3227941) (lf 4094042157))) (node (node (lf 43432789794827) (lf 12282388647) (lf 57731273252903) (lf 3342691)) (node (lf 50029859659795) (lf 1441222253529727008) (lf 13577380161132188991536) (lf 1490998)) (node (lf 12081004712) (lf 16107962512) (lf 139104127525053) (lf 123159932829786)) (node (lf 166029477363726) (lf 12765570287955625000986) (lf 3277107) (lf 166029477363726))) (node (node (lf 9731956877) (lf 1531963) (lf 62129454243881) (lf 3309933)) (node (lf 120407194820747) (lf 127008023109831) (lf 133605898215603) (lf 119857237147676)) (node (lf 3825541159) (lf 133605361344659) (lf 1056881) (lf 138553901154406)) (node (lf 132503030833297) (lf 68725718605853) (lf 3375425) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 1089971177462849682) (lf 6510338079) (lf 3440975)) (node (lf 12147990677) (lf 33539064504349) (lf 1630361895557480490) (lf 3187075)) (node (lf 10551960965571011592206) (lf 129207314800843) (lf 139104933028021) (lf 119858981978166)) (node (lf 58827831861259) (lf 47834326425623) (lf 3162395) (lf 58827831861259))) (node (node (lf 11476885643) (lf 31339772796967) (lf 123709823844512) (lf 3178845)) (node (lf 819742003734659206) (lf 851282596235411612) (lf 13429788191944845393964) (lf 100065222246416)) (node (lf 6509830173) (lf 1504253957890424846) (lf 136904768684216) (lf 119860592590926)) (node (lf 11879686315) (lf 66526426882121) (lf 3162407) (lf 11879686315))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 1612345848116068390) (lf 3506535)) (node (lf 50031738707987) (lf 630857) (lf 16175145137) (lf 1785946)) (node (lf 56628540153895) (lf 63227757748243) (lf 139104060407996) (lf 136354072559706)) (node (lf 401453) (lf 120410684874907) (lf 3408183) (lf 401453))) (node (node (lf 6493974569610265067656) (lf 32439015923739) (lf 66528037642281) (lf 3408241)) (node (lf 1286173) (lf 117661570228358) (lf 133605831098546) (lf 131951865233436)) (node (lf 7046897705) (lf 2007251) (lf 3195139) (lf 136355548954736)) (node (lf 32439284441139) (lf 12839492372788972978204) (lf 3506497) (lf 32439284441139))))) (node (node (node (node (lf 141838208024582) (lf 63225610002451) (lf 16980353243) (lf 3227973)) (node (lf 3422773267) (lf 1414162721943142426) (lf 132506789404841) (lf 3359091)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 68727597867061) (lf 113260301500446)) (node (lf 15637815465) (lf 2007261) (lf 3326211) (lf 15637815465))) (node (node (lf 11275411590) (lf 7852171315) (lf 6376054815) (lf 3293523)) (node (lf 30238650327047) (lf 8389107765) (lf 1062978719843958954) (lf 3539325)) (node (lf 10671579287) (lf 119860593516682) (lf 66528306077785) (lf 136351656640566)) (node (lf 102266125508746) (lf 119311441748167) (lf 3440927) (lf 102266125508746))) (node (node (lf 95117487743115) (lf 1396146674501828630) (lf 194621209395299) (lf 3440993)) (node (lf 1269787) (lf 12483739806) (lf 139104396091565) (lf 126453501706256)) (node (lf 123705863954577) (lf 16175079631) (lf 68727329235005) (lf 133054732320846)) (node (lf 15906349229) (lf 136904298930391) (lf 3309867) (lf 15906349229))) (node (node (lf 87420906365063) (lf 66524279136297) (lf 127558852821158) (lf 3359083)) (node (lf 120407194837147) (lf 56630687899719) (lf 1666395641519816786) (lf 1982578)) (node (lf 10847144912192706764806) (lf 14430134419) (lf 8658067569) (lf 133055940280416)) (node (lf 925745) (lf 120410617757850) (lf 3359035) (lf 925745)))) (node (node (node (lf 9799024774) (lf 11289920815357093109778) (lf 15101304989) (lf 3293511)) (node (lf 10403111059) (lf 12550758555) (lf 136355080093864) (lf 3277173)) (node (lf 1302559) (lf 58829979639883) (lf 139104933028083) (lf 128653464518686)) (node (lf 1400875) (lf 1761367) (lf 3482023) (lf 1400875))) (node (node (lf 5033287691) (lf 12416622771) (lf 12987084341976450695256) (lf 3473751)) (node (lf 10256777031044682629126) (lf 103916399665309) (lf 68727060930667) (lf 3441023)) (node (lf 2214846493) (lf 7315497035) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 3288703019) (lf 118761685926038) (lf 3293473) (lf 3288703019))) (node (node (lf 43432789811215) (lf 101717107957911) (lf 16242262243) (lf 3162467)) (node (lf 50029859676187) (lf 3825606689) (lf 1974385) (lf 138548129792016)) (node (lf 1417385) (lf 16107962574) (lf 14020102025498287898684) (lf 131955757547606)) (node (lf 3288653839) (lf 51133398212635) (lf 3506479) (lf 3288653839))) (node (node (lf 113810124955783) (lf 136901614297269) (lf 1908841) (lf 3506539)) (node (lf 120407060603019) (lf 56630687883271) (lf 134706483716307) (lf 100066027552796)) (node (lf 100066833784966) (lf 133605361377491) (lf 8658034785) (lf 131956831289446)) (node (lf 3288670225) (lf 53332555816989) (lf 3522875) (lf 3288670225)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 6510338139) (lf 3293515)) (node (lf 14161240211) (lf 4094124077) (lf 1630362445917470794) (lf 3375481)) (node (lf 10551960966121102983190) (lf 12175256455500821782538) (lf 139104664576181) (lf 102266795671606)) (node (lf 3959775243) (lf 52232775720983) (lf 3244303) (lf 3959775243))) (node (node (lf 10403045515) (lf 16443187381) (lf 15101305049) (lf 3391835)) (node (lf 118208171532423) (lf 139100906021021) (lf 68727060930637) (lf 1179664)) (node (lf 6509830175) (lf 43435743043599) (lf 136905574121656) (lf 131953878499386)) (node (lf 7315267629) (lf 1777753) (lf 3260709) (lf 7315267629))) (node (node (lf 5301723147) (lf 12282388631) (lf 56631493189671) (lf 3408231)) (node (lf 32437673615371) (lf 1441222253529661472) (lf 1657395039200706608) (lf 1523770)) (node (lf 1368103) (lf 1728595) (lf 139104597410012) (lf 126458467762266)) (node (lf 166029477330958) (lf 12765570287955624935450) (lf 3309875) (lf 166029477330958))) (node (node (lf 10805715085) (lf 33539064487979) (lf 66527500755017) (lf 3342701)) (node (lf 120409073901723) (lf 118211393151111) (lf 134156727894226) (lf 123155772080156)) (node (lf 7046766631) (lf 1089990970954113170) (lf 1056865) (lf 131957099724906)) (node (lf 132503030800529) (lf 68725987057741) (lf 3408193) (lf 132503030800529)))) (node (node (node (lf 10134610055) (lf 1089973376486105234) (lf 6376087639) (lf 3457359)) (node (lf 1237015) (lf 68723570860085) (lf 130307900334283) (lf 3219847)) (node (lf 88521357615255) (lf 120410416439435) (lf 16712114357) (lf 123157516910646)) (node (lf 10994736881380184383498) (lf 12617996333166656897094) (lf 3293467) (lf 10994736881380184383498))) (node (node (lf 13624369291) (lf 31339772796951) (lf 1859683) (lf 3244381)) (node (lf 963857191810515078) (lf 1135011022429913260) (lf 13429788193594314162220) (lf 102264245534736)) (node (lf 6509830161) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 123159127523406)) (node (lf 12684992683) (lf 66526963769417) (lf 3211559) (lf 12684992683))) (node (node (lf 5301854223) (lf 1515577) (lf 1612345298024710182) (lf 3178857)) (node (lf 50031738707979) (lf 21743894600) (lf 132506990739632) (lf 1835104)) (node (lf 3691307015) (lf 63228026183699) (lf 1139544861982818492) (lf 138553095848026)) (node (lf 7583703085) (lf 120960977617098) (lf 3424567) (lf 7583703085))) (node (node (lf 1204243) (lf 11584825526706189451290) (lf 13282160193960348811304) (lf 3457393)) (node (lf 85837127663781805736280076) (lf 126457663250566) (lf 2007157) (lf 136349911810076)) (node (lf 11879653543) (lf 1728661) (lf 3227907) (lf 138554572243056)) (node (lf 63225610018867) (lf 12839492374438441746460) (lf 3522881) (lf 63225610018867))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 14832853149) (lf 3293509)) (node (lf 5570256915) (lf 12685107379) (lf 136904835915945) (lf 3391859)) (node (lf 8117414157133615939724) (lf 1663051) (lf 1675405039932162100) (lf 119857371365406)) (node (lf 12416524425) (lf 1810581) (lf 3350935) (lf 12416524425))) (node (node (lf 1138699) (lf 4094107701) (lf 6375989279) (lf 3342675)) (node (lf 47830836371463) (lf 8389107757) (lf 129758144315562) (lf 3359103)) (node (lf 720663361889681550) (lf 128656686538890) (lf 66528305946681) (lf 138550679928886)) (node (lf 128655344107691) (lf 119311441748119) (lf 3473695) (lf 128655344107691))) (node (node (lf 95118293082253) (lf 1396146674501730326) (lf 133606435250403) (lf 3490145)) (node (lf 17044376608787) (lf 4094107697) (lf 131957302050988) (lf 128652524994576)) (node (lf 123705863938193) (lf 15101190289) (lf 14020102025498824900700) (lf 136353267253326)) (node (lf 15906218125) (lf 16711950553) (lf 3326251) (lf 15906218125))) (node (node (lf 113809185431687) (lf 8120639541) (lf 1044962122311188646) (lf 3391851)) (node (lf 102814874558611) (lf 56630687948871) (lf 1666395641519816754) (lf 2031736)) (node (lf 127005875314855) (lf 16309248211) (lf 8658067553) (lf 136354475212896)) (node (lf 7583703057) (lf 1810525) (lf 3391803) (lf 7583703057)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 139103322218653) (lf 3342663)) (node (lf 12013723795) (lf 846779546229620890) (lf 136355549880488) (lf 3309941)) (node (lf 18144022454287) (lf 50033081278475) (lf 16712114419) (lf 131951999451166)) (node (lf 3959791659) (lf 52232775721043) (lf 3514795) (lf 3959791659))) (node (node (lf 2885902347) (lf 12685058227) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 62129722712141) (lf 3473791)) (node (lf 53328528793629) (lf 7315628109) (lf 13872528070710125068344) (lf 123157785346106)) (node (lf 4094009387) (lf 972895731106496662) (lf 3178789) (lf 4094009387))) (node (node (lf 5301739535) (lf 12416639143) (lf 1892455) (lf 3260771)) (node (lf 50031738724379) (lf 1441184869865881632) (lf 62129722695729) (lf 1277980)) (node (lf 1482921) (lf 15034073232) (lf 139104664527037) (lf 136353804124246)) (node (lf 2886000655) (lf 50033349713947) (lf 3522863) (lf 2886000655))) (node (node (lf 711647915559436422) (lf 136901614297257) (lf 66528037642343) (lf 3178861)) (node (lf 120409073885339) (lf 12027664488512367419398) (lf 134706483716275) (lf 102265050841116)) (node (lf 1384489) (lf 120410953375891) (lf 1056889) (lf 133056342933606)) (node (lf 7583703081) (lf 68725718605901) (lf 3277117) (lf 7583703081)))) (node (node (node (lf 2617434119) (lf 133603213598867) (lf 6510338135) (lf 3342667)) (node (lf 14161436819) (lf 4094124061) (lf 1630362445917470762) (lf 3424633)) (node (lf 10551960966121102983182) (lf 12175328513094859710474) (lf 16443662517) (lf 113261912113206)) (node (lf 7181131819) (lf 48934106488855) (lf 3162391) (lf 7181131819))) (node (node (lf 11476787339) (lf 16443220149) (lf 15101304993) (lf 3490139)) (node (lf 118209782210711) (lf 139100905971869) (lf 68727060930605) (lf 85771570872336)) (node (lf 2214830097) (lf 1504253957890457670) (lf 136905573990584) (lf 136351925076026)) (node (lf 7315365933) (lf 53332287348809) (lf 3309861) (lf 7315365933))) (node (node (lf 2080497671) (lf 100617327796375) (lf 1612345848116297798) (lf 3424615)) (node (lf 50029859659787) (lf 1441222253261226016) (lf 1657395039200673840) (lf 1687630)) (node (lf 3691323431) (lf 63228026216531) (lf 139104597409980) (lf 128657491050586)) (node (lf 166029074677774) (lf 12765570287405265141786) (lf 3326259) (lf 166029074677774))) (node (node (lf 11879456909) (lf 33539064487963) (lf 66527500754985) (lf 3285391)) (node (lf 120409073868939) (lf 127007486173319) (lf 134156727894194) (lf 126454307012636)) (node (lf 3825606697) (lf 1777875) (lf 3162371) (lf 136355146301546)) (node (lf 131953275011240) (lf 53332555702301) (lf 3440961) (lf 131953275011240)))) (node (node (node (lf 11208417415) (lf 1482805) (lf 6376087631) (lf 3490127)) (node (lf 30238650327059) (lf 68723570860077) (lf 130307900137643) (lf 3375485)) (node (lf 10805829787) (lf 129206509461643) (lf 16980549813) (lf 126456051843126)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3375389) (lf 129205167038635))) (node (node (lf 13624500363) (lf 31339772698647) (lf 63229100089443) (lf 3318163)) (node (lf 963870386419851410) (lf 1532087) (lf 139104396091627) (lf 113259361976336)) (node (lf 10625756950164884652048) (lf 13893198023) (lf 2072701) (lf 126457662455886)) (node (lf 15906218155) (lf 1549304248486510664) (lf 3309863) (lf 15906218155))) (node (node (lf 81605370651179753903570950) (lf 3825655861) (lf 128108608643271) (lf 3211625)) (node (lf 85232590831888008332066826) (lf 1630279) (lf 1990771) (lf 1884262)) (node (lf 6912663591) (lf 1522279352254488594) (lf 1056863) (lf 126458870415456)) (node (lf 401449) (lf 990912328639266970) (lf 3506487) (lf 401449))) (node (node (lf 1812127763) (lf 1414163272303001642) (lf 13282196222757367775272) (lf 3482023)) (node (lf 103914386186389) (lf 126458200121478) (lf 68727597867123) (lf 138548935098396)) (node (lf 12416524455) (lf 1810649) (lf 3260675) (lf 136355683172466)) (node (lf 63225878454323) (lf 15101305051) (lf 3547567) (lf 63225878454323))))) (node (node (node (node (lf 1204359) (lf 11289668611578937106450) (lf 139103053766813) (lf 3342661)) (node (lf 5570453523) (lf 12550824107) (lf 136905372803241) (lf 3424627)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 1675407238955417652) (lf 123155906297886)) (node (lf 15637881001) (lf 2007189) (lf 3416479) (lf 15637881001))) (node (node (lf 1812062219) (lf 7852204085) (lf 1843297) (lf 3359063)) (node (lf 47832447049751) (lf 8389107741) (lf 129207784521898) (lf 3383707)) (node (lf 1318945) (lf 128657491845258) (lf 66527500640313) (lf 113262180548666)) (node (lf 128654404575370) (lf 118211661586583) (lf 3490079) (lf 128654404575370))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 15705358563) (lf 3514795)) (node (lf 17044376608779) (lf 4094107681) (lf 138554371817644) (lf 131951059927056)) (node (lf 88521290514576) (lf 16174932113) (lf 14020102025498824900668) (lf 138552290541646)) (node (lf 3288686631) (lf 1794139) (lf 3359023) (lf 3288686631))) (node (node (lf 113810124972175) (lf 8120639529) (lf 127558852591782) (lf 3441003)) (node (lf 120407060603027) (lf 47834057990151) (lf 1666395641519685682) (lf 2064508)) (node (lf 127004935774343) (lf 14698569875) (lf 1056893) (lf 138553498501216)) (node (lf 3288702993) (lf 53332555817037) (lf 3473723) (lf 3288702993)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 16980353181) (lf 3162443)) (node (lf 14161207443) (lf 1548349) (lf 1925227) (lf 3342709)) (node (lf 18144022421519) (lf 58829174300683) (lf 136905641320629) (lf 136350046027806)) (node (lf 7181017131) (lf 48934106587207) (lf 3547567) (lf 7181017131))) (node (node (lf 5033385995) (lf 16443154611) (lf 12987084341976450695200) (lf 3211609)) (node (lf 118208171532435) (lf 103916399599773) (lf 62129722712109) (lf 3506559)) (node (lf 2214846481) (lf 7315496973) (lf 13872528070709319761976) (lf 126456320278586)) (node (lf 7315234859) (lf 118761685827734) (lf 3195173) (lf 7315234859))) (node (node (lf 2080497675) (lf 12416639127) (lf 57731273482279) (lf 3309923)) (node (lf 32437673615379) (lf 1441222253529727024) (lf 1657395039200706664) (lf 1294366)) (node (lf 1482925) (lf 16107815056) (lf 139104664395965) (lf 138552827412566)) (node (lf 166029477363750) (lf 12765570287955625001034) (lf 3162419) (lf 166029477363750))) (node (node (lf 1187857) (lf 101717040857256) (lf 62129454243913) (lf 3244397)) (node (lf 120407194820755) (lf 12027736546106405347334) (lf 134706483585203) (lf 113260167282716)) (node (lf 3288670247) (lf 133605092909203) (lf 8657969249) (lf 136354877866086)) (node (lf 7583703057) (lf 51133398229021) (lf 3350935) (lf 7583703057)))) (node (node (node (lf 4764917767) (lf 837769598330101906) (lf 6510338127) (lf 3359055)) (node (lf 10537312403) (lf 8389107771) (lf 1630362445917274154) (lf 3449251)) (node (lf 10551960966121102950414) (lf 12175328519691929477130) (lf 16980582645) (lf 117659958689846)) (node (lf 7181000715) (lf 52232641470487) (lf 3277079) (lf 7181000715))) (node (node (lf 13624270987) (lf 1499191) (lf 15101272225) (lf 3539291)) (node (lf 118209782145159) (lf 139100905906333) (lf 13429734148749316948012) (lf 86871082516496)) (node (lf 53328528777233) (lf 1504253957890457614) (lf 1121530463204868280) (lf 138550948364346)) (node (lf 7315234829) (lf 66526963769431) (lf 3326245) (lf 7315234829))) (node (node (lf 43432789794823) (lf 12282290327) (lf 1612345848116297766) (lf 3457383)) (node (lf 50031738740763) (lf 11806492700915523780640) (lf 16175177961) (lf 1753174)) (node (lf 6912548903) (lf 50033618214931) (lf 139104597278908) (lf 131956025983066)) (node (lf 1450033) (lf 121510733439179) (lf 3359031) (lf 1450033))) (node (node (lf 11879587985) (lf 33539064422427) (lf 66528037642313) (lf 3375473)) (node (lf 6862900449933387776138) (lf 127008023044231) (lf 134156727763122) (lf 128653330300956)) (node (lf 7046832169) (lf 1810643) (lf 3187075) (lf 138554169589866)) (node (lf 1466419) (lf 68725987057693) (lf 3473729) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 3825639475) (lf 6376087583) (lf 3539279)) (node (lf 47830836371475) (lf 68723570860061) (lf 129758144512202) (lf 3391869)) (node (lf 10805829783) (lf 129207314768011) (lf 1135043461982863540) (lf 128655075131446)) (node (lf 129204227498123) (lf 12617996333166656798742) (lf 3359007) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 30239992635415) (lf 194620672491619) (lf 3375457)) (node (lf 963870385950048390) (lf 1532063) (lf 132507057873069) (lf 119856431841296)) (node (lf 88521357631633) (lf 113813078204559) (lf 68727329366109) (lf 128656685744206)) (node (lf 12685025453) (lf 15101272279) (lf 3162411) (lf 12685025453))) (node (node (lf 87420906365067) (lf 3825655849) (lf 127008828350631) (lf 3309929)) (node (lf 87421711769747) (lf 47834058006599) (lf 64329148424243) (lf 1917034)) (node (lf 6912532487) (lf 14698602707) (lf 25636634718) (lf 128657893703776)) (node (lf 7583703081) (lf 120960977617050) (lf 3522871) (lf 7583703081))) (node (node (lf 3422740499) (lf 1414163272303001626) (lf 13282196226605859799080) (lf 3506545)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 66528306159669) (lf 100066161770526)) (node (lf 15637749927) (lf 2007257) (lf 3285391) (lf 138554706460786)) (node (lf 32439284424723) (lf 139103322218715) (lf 3178821) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7423c1c4170669 0x1a9c2cf47858092 0x1d923c3c5f10b3f 0x17c23c4c75d08da) (w 0x35c089478b8d4e 0x1cd420981330f1b 0x17ea3c7c7590e1e 0x16342fc45fb8b1e)) (q (w 0x1a523c8c5a705aa 0x1e562fa87938d2e 0x1cb23cbc1ef05a9 0x1114230479981ae) (w 0x1e7635385c68f37 0x1a5634a86970c85 0x1e7e09984190861 0x2a3d0c46d0a51))) (q (q (w 0x167c31f47a38036 0x1644352855e8f4b 0x1ea635386928f4f 0x18fc3d5c6a70d49) (w 0x10c43d7c55f0f5b 0x178e35385e28f63 0x116c32bc58b0cad 0x1eae3d586928f67)) (q (w 0x171a3dac7a10abe 0x1ea42eb45c78f16 0x1ede18c83da8f53 0x19da3dcc17f0919) (w 0x1ef635287bb8d4e 0x12823dfc58f0b51 0x1a4433747c18316 0x52425c85b10f87)))) (q (q (q (w 0x12e43e186028f8b 0x5740e747c385b6 0x1f260f182d48f8f 0x1ac23e5c6af0abd) (w 0x16a62d4855f0b1e 0x1f362e4867d0b49 0x4523e7c2950df1 0x1f4e09987d181ae)) (q (w 0x1b023eac19503a1 0x1ec23ebc133025e 0x1cb439a87d9876e 0x149c26a47db8e52) (w 0x19dc16a84310fbb 0x173a3efc5f10c7e 0x8242d685cf8d32 0x98412047e18292))) (q (q (w 0x1f9614b82ce8fc7 0x15523f3c22b042d 0x17c23f4c1bb037a 0x16cc0a447eb8bc6) (w 0xdd421c47ed8afe 0x142c27b47ef87be 0x1a7c35086408fe3 0x1fd632386448fe7)) (q (w 0x1fe621787f78bf2 0x1b6a30dc67d0c35 0x191c30e47fb8ae6 0x176a2e5c5cb0c3b) (w 0x1e9421745898b12 0x1a7c35085f28bb7 0x39c075800a8ffb 0x394074800a8fff))))) (q (q (q (q (w 0x18c6353863081d3 0x16342f448018c7e 0x179635085e49007 0x200c31a48058b42) (w 0x201e2b9872c9007 0x1d42404c5670ecd 0x1ffc395480b8ae6 0x161430340e981d2)) (q (w 0x10e2406c5b705b6 0x1aac2af480f8812 0x20461b583a88d57 0x74c409c58b0b91) (w 0x1a400548158bee 0x3bc078800a902f 0x175e35385d69033 0x7dc13f481b8be2))) (q (q (w 0x207e2c685dc903b 0x168c314c6970c51 0x189e35386269043 0x91a411c5890b45) (w 0x1ab240fc5a7103e 0x17262af85c90cfa 0x163c2e6482583a6 0x209e31486188b9b)) (q (w 0x1c6c38b83b70e45 0x20a6350869e8e2f 0x1d922d3c58d0b4d 0x16ba415c71b04c2) (w 0x17860a485e10d36 0x16362c68645085d 0x16cc105857f0ba1 0x16ce2ff82da8aff)))) (q (q (q (w 0x16160a485850b6d 0xf7a2dbc31b07c1 0x142c29a482d811e 0x16be2d78148905f) (w 0xb4a418c3a70681 0x105439448338fee 0xdb41d548358e5a 0x20e628584f4906f)) (q (w 0x128241dc4170da9 0x2054169483d888a 0x18fc3538616907f 0x210e35086329083) (w 0x14c23a6c56d0e99 0x186c2d248458a16 0x15942b08764908f 0x15a42b787649093))) (q (q (w 0x15cc2b687649097 0x213e18d83da909b 0x214614b82950df9 0x157c169878b0d49) (w 0x1cbc14a86f48d4b 0x214e23684588f17 0x9a23c8c791022d 0x10f438542698bc2)) (q (w 0x215621e875e8bc3 0x136a42bc3630755 0x32437a448b8916 0x1aba42cc72f0e12) (w 0x16a408b46af8c8e 0x1d842b587788b53 0x162c33d484b9096 0xec252844a90b7)))))) (q (q (q (q (q (w 0x1d9c1f8875090bb 0x70c252485f8de6 0x1a9c33148618376 0xa7c0ca82808cc7) (w 0x21960f082d490c7 0x1a0a433c6970d0d 0x131c26d46a78d4e 0x1c640ae875290d3)) (q (w 0x21b620c86ce90d7 0x1b6a437c6630d39 0x1ac40b486d90da 0x21c6349852e902f) (w 0x2cc439c0af0015 0x21de2f882d090eb 0x21e616887eb04fd 0x16b443dc6990ae9))) (q (q (w 0x65c43ec1490006 0x19c35d487f831e 0x1b5a440c7270e02 0x13f43874883882a) (w 0x221e3508684910b 0x176429683930485 0x1a142c885870d26 0x14b22c3c55d0d06)) (q (w 0xe5c1c682430f52 0xe362ae858709ce 0x194a1cbc19503a9 0x1b6a2c3c6850d42) (w 0x9843ba45919106 0x194e44287108bb3 0x15d62bb85750005 0x139a2bbc8290cf1)))) (q (q (q (w 0xbf41a0467989fa 0x1a1613086e48d07 0x1cd2441c7eb0501 0x20ec36d4885832a) (w 0x222620986d89077 0x22c005488b8db6 0x163e2c785ea911b 0x129a2f5c15d08b5)) (q (w 0xd02447c0390076 0xdc25348918632 0x13f41c64035806a 0xe3613082d4806f) (w 0x185a449c4bd0941 0x162c2fb46178f76 0x1eee27d85528b17 0x21e62ae829510f1))) (q (q (w 0x1cb22c5c58b0cf5 0xa3c2ab467b8402 0x154a44bc4fb112b 0x80443c4899897a) (w 0x227629184e29137 0x54244fc40307b5 0x1eea450c2ad0562 0x19a23ddc4e30952)) (q (w 0x179e2f386698cfa 0x19f62ac82350aa5 0x125a451c20104fd 0x1a8433248a5832a) (w 0x229e11682168ccb 0xa3c454c4a90ab1 0x1a1c34b86669157 0x9f2343c4e30926))))) (q (q (q (q (w 0xe0c2ac48ad8b1e 0x188634c8620915f 0x1b3a307c6990c1d 0x13f43a348b18846) (w 0x22d618c83e29167 0x155a3cbc55d0f2d 0x78436348b78a2e 0x12ac2a548b983c6)) (q (w 0x22f61df83aa9177 0x2a45fc2fb0761 0xcf41d748c18126 0xf8a461c8bd06ea) (w 0x12ac26948c586d6 0x195634b8654918f 0xeaa34bc2f10681 0xdd41d748c986fa))) (q (q (w 0x233617983b09197 0x2322467c2eb10fd 0x9ba468c3e106ee 0xcf41d448d38296) (w 0x235e3dd849291ab 0x14c246cc11f0871 0x8ac13748db89f6 0x14d40c3848891bb)) (q (w 0x60c29c48df8a62 0x238633484968307 0x238e2ab81c30989 0x107436c48e58aa6) (w 0x21ec2ff48e78daa 0x21f243dc2db0006 0x10e2474c1f903fe 0xeaa475c3ab06ee)))) (q (q (q (w 0x106c36c48c19182 0x23be235853291db 0x23c636a84210dad 0x154a406c80d0291) (w 0x23b436b48f386fe 0x23de0ae86dc91eb 0x10b247cc08f017d 0x191c33f48339066)) (q (w 0x23ee1b583aa8cff 0xf7c47ec38309e5 0x61c29a48ff86ca 0x12435c49018a62) (w 0x15fe2bf81489207 0x241605880b70015 0x99c19781b71019 0xb4407d854b04ca))) (q (q (w 0x3ee2f8859d0d3a 0x16820dbc21109f1 0x1eac296432f8d42 0x1eae27e859d8abe) (w 0x1aa23d7c7af0859 0x157c1e789079086 0x104c2b283e91213 0xc1c186887a9217)) (q (w 0xa9c06580fa921b 0xeaa07dc56d0256 0xec192490f8786 0x45a488c3df07b6) (w 0x542489c2431046 0xa9c16849158386 0x5141a749178ace 0x9e427449198872))))))) (q (q (q (q (q (q (w 0x12ac249491b8932 0xcbe1978632923b 0x18ce18580cb07a5 0x44a3d2c7a50861) (w 0x4a4366491f8192 0xbc41d849218d66 0x138c32386889247 0x17bc30a46898c6a)) (q (w 0x249600183150b06 0x13d2322c67f0c89 0x18bc1de467f8422 0xef616d86010d36) (w 0x90a300c46f099d 0x1e94089462f9046 0x249e24184628f4b 0x1abc316492982ca))) (q (q (w 0x24ae1cf86af8abe 0x68a496c6a90abd 0xfdc3d7492f837a 0x24ce1f487ae9263) (w 0x157c34f86a10d51 0xb6a350c5450d3f 0x1a742a346078c0e 0x13240b389268d53)) (q (w 0x135c298416782a2 0x13240de84a6924f 0x18b6323862c926b 0x1ac2495c0a71255) (w 0x157c14189378b1e 0x24ee18e800a9273 0x1ac42efc5fd0bbd 0xeaa2fec55f0486)))) (q (q (q (w 0x91a49ec3a9003e 0xbec1d4493f8bbe 0xf0c46f4941927a 0x251605381129287) (w 0x17fa3dec7bd0abd 0x17fe16d864b0d32 0x11524a3c26d02a1 0x18a41ce494988da)) (q (w 0x5f429c46438c86 0x13d24a5c48508c6 0x594231494d8492 0x83427a494f890a) (w 0x1417c49518a1e 0x180c16d49538646 0x118c01082f88c07 0x11a24abc46112ab))) (q (q (w 0x1ee4234495985ea 0x120429847b988c2 0x2576285855292b7 0xeb24afc0d70505) (w 0x13ec2a443ad85ba 0x143c10684f692c3 0x259606b83d292c7 0x157a16dc60505b5)) (q (w 0x10ec2794605883e 0x25a60d987c292cf 0x11fa34ac6950a51 0x5ce22a845b02e6) (w 0x24324b5c3c31281 0x191c31a496d86ae 0x191e07a83e28c6b 0xc8a49bc9370abd))))) (q (q (q (q (w 0x29c121496f800a 0x25ce201855292e3 0x128424f803d0645 0x24de49b827e92eb) (w 0x14444bbc4090aa5 0x25ee116815092f3 0x25f60f981f102a1 0xfa430287ad085d)) (q (w 0x157c48383d08c0b 0x241e1fe87b68f5b 0xcd24bfc46b09b5 0x234005498185ca) (w 0x261617883a89307 0x1e824c3c04b0229 0x15cc3cf47a18ad2 0x1e3620f878c8f3f))) (q (q (w 0x1f4a4c4c56f0861 0x102c48c47d38832 0x20ce2b988329233 0x1e92499c4131265) (w 0x106430247a58832 0x1f7e2b687de8c0b 0xa2c0c5810005 0x15e400145838b06)) (q (w 0x15ee2bd80028af3 0x522001c57d0005 0x16c40a4457d8b5a 0x5262da81488b5b) (w 0x157a2d8c6b10abd 0x1a64325455f8d5a 0x182634c86088b6b 0x16622cac6990b29)))) (q (q (q (w 0x1a642dc45998d32 0x16fe34c85be8b73 0x16ba2bcc69b0af1 0x1a442bd45af8d36) (w 0x16b634885ac8af7 0x1932301c6910c05 0x19d4001464b8cea 0x166e31e859a8007)) (q (w 0x182a2d5c63d0b55 0x18f4309460b8c7a 0x188e31e86228c27 0xb6a2c0c63d0b01) (w 0x17bc2e242db8c7a 0x17562f785d48b8b 0x1f922c1c5ef0b05 0x108c4a245ef8ace))) (q (q (w 0x193601c885c8c7b 0x24aa33ac5651265 0x159430246918846 0x1a6641a87da8c0b) (w 0x260234dc3b905b5 0x92c3f346ad8616 0x1ac614a82d08497 0x134a3edc7a70be1)) (q (w 0x162c26947e58f7a 0x21762c085d2906b 0x13e247ec37711f9 0x452495c4f506f2) (w 0x25da423c33b108e 0x27c2c148e391c6 0x45c4a2c0a51267 0x262e15285849303)))))) (q (q (q (q (q (w 0xb4a4c6c50d12b5 0x24b24c7c2970b16 0xd4c4b349919086 0x264e2c1865092cf) (w 0xb5241ac83505a5 0x160c31249958fb6 0x265e1a984f68c4b 0x12ac3f2499983ee)) (q (w 0x266e1a983de8fcb 0x26324cec2f70761 0x169c089499f878a 0x219c30c49a18f96) (w 0x18d432c461989c6 0xc2c1728455079e 0x268e3ed82d08cb3 0xb5e35185fb05ad))) (q (q (w 0x155a4d2c4df0a91 0x24d424f49a786f2 0xb9c16f890c9353 0x26b625e89749357) (w 0x12dc338c2db0ce1 0x16bc32e847a935f 0x124c334862a8cbb 0xc2c172843d0736)) (q (w 0x24f4446462b86aa 0x12cc40649b18756 0x12ac26749b3896a 0x26de1188150936b) (w 0x26e62c1860d05dd 0x154a4ddc51711c9 0xc644d449bd8a2e 0x2706061863c937f)))) (q (q (q (w 0xeaa4e1c48112ad 0x162c26a49c586a6 0x1a241e749c785a6 0x124c0d784ba8d13) (w 0x242618589089393 0x19ca4e5c5830c19 0xdf447949cd8b0a 0x12de33784b691e7)) (q (w 0x127a337c43b09c9 0xd8427949cf888a 0x274e0b2846693a3 0x13d24e8c51113a1) (w 0xca419a49d58a26 0xe7c040835c93af 0x23c00549d98736 0x2776073800a93b7))) (q (q (w 0xfe6301863b07f1 0x25a2301c0b71339 0x11b426784d5065a 0xcb419484928c77) (w 0x26762c2866092d3 0x10b24efc0630015 0x23124f0c5490fe6 0x8bc0a849e381d6)) (q (w 0x190e321842c93cb 0x44a4f3c2f7075d 0x17c416a49e98bb6 0x7b413385ee93d7) (w 0x27be14b86a493db 0x15224f8c2e50735 0xfc407d45258a4a 0x99c0f682ce81f7))))) (q (q (q (q (w 0x152c2a485031366 0x27d61df843893e7 0x139a4fbc09b1389 0x225c16849f986a6) (w 0x13ec29948978b3a 0x20a4168854904b6 0x10bc32486410bf6 0x27f605989e693f7)) (q (w 0x27ea4ffc0b3075d 0x183c2d949fb8902 0x28062c687ca8c1f 0xa7c21787f30a95) (w 0x840b547f387ee 0xd4c18288d69407 0x118246bc3df07c2 0x14d2501c4631406))) (q (q (w 0x9345014a058766 0x936231894b0a72 0x281e1ac809f0741 0x2502504c38312b5) (w 0xa5c1684a0b86ee 0x39e07383de941b 0x932507c29705a5 0x9ac2994a118902)) (q (w 0xab42ab4a138a32 0x219c2714a158a32 0x11ac22c4a178d56 0x252c0a84a198a62) (w 0xadc2ac4a1b897e 0x2b250fc4c1143b 0x14e2056c0030b2e 0x12f424384db0302)))) (q (q (q (w 0x263e4c784d48b2f 0x288615a82b702a1 0x1abe357835513e1 0x13e24f8c90102a1) (w 0xa5c4fd4a2386e2 0x289e0e18556944b 0x85a514c4a90aa9 0x8ac04882490512)) (q (w 0x143c10784f68513 0x28b626185549457 0x2e2126c4450499 0xbc42304a2f800a) (w 0x28ce1ba87b69463 0xd0251ac51711bd 0x1840054a3780c2 0xde43db4a3980ca))) (q (q (w 0x100c4de4a3b8706 0x28fe20283e0947b 0x290628081fb09c9 0x1522519c37d1465) (w 0x7b42c24a4389fa 0x56422b4a4583d2 0x29c08b4a4788ea 0x292e10f87e09493)) (q (w 0xd84526c50d09e5 0x29461b783aa949f 0x23ca126c4810499 0x17441034a53897a) (w 0x295e0cc849894ab 0x39a4acc16912b1 0xbd423340e786e2 0x1a542184a5982d2)))))))) (q (q (q (q (q (q (q (w 0x296e06a85828d2b 0x2976242826d0a65 0x49252fc3550739 0x200c1404a6181be) (w 0x298e28c85349007 0x29962a9837d0a61 0xa02533c61d0cd5 0x140c4d94a698b1e)) (q (w 0x29b606683d094d7 0x276a3dcc4450f71 0xbcc1d74a6f803a 0x15f42df819a94e3) (w 0xec419f83e294e7 0x1fe4507433f86da 0x111425347f987d2 0xbcc1ec834094eb))) (q (q (w 0xbcc46543d9919a 0x11e44d94a77919a 0x5c2c0447788ee 0x33c069858294f3) (w 0x99415182d094f7 0xb44113854894fb 0x7742be4a7f8546 0x3542c04a8183b2)) (q (w 0x103c45b4a8381a2 0x7640ee8148916f 0xdfc1ba84f2950b 0x155a544c445150f) (w 0xac4924a8b845a 0xf8404983da951b 0x2a462b987ca951f 0x24d64e784451269)))) (q (q (q (w 0x24722a2c5230a89 0x334431496792ce 0x32c20f81149527 0x4de09b86e8952b) (w 0x14c254bc40307bd 0x13ec29b4a998706 0x2a762d686109537 0xb4a54fc37d07bd)) (q (w 0xddc1f048839106 0x85a551c3e31543 0x13e42798aa5845e 0x2aa60de8150954f) (w 0x13e2555c4b10a8d 0x8bc27c4aad86d6 0x21f2557c36b09e6 0x85c27c4ab1835a))) (q (q (w 0x5aa557c36b155e 0x5ae230846902fe 0x1b024c9c9930885 0x7843b08ab3868e) (w 0x10ec24c4ab583c6 0x2a140c98580956f 0x129c497849e9573 0x2a7e54f83aa925f)) (q (w 0x11a2439c8730dad 0x10544394abb85e2 0x20ec03580690db6 0x205c41d4abd90da) (w 0xcfc36b481790da 0x1054445881701de 0x2af4436883b0db6 0x2c1ec86d4867f))))) (q (q (q (q (w 0x49407886db082e 0x1644436833f1116 0x3c441883e2902f 0x2cc20a88730636) (w 0x21b440b85910daa 0xcfc36d84171116 0x49405786d68b23 0x21b419f859101de)) (q (w 0x3be36d84151116 0x129a19fc2f102d5 0x206436c45918632 0x205e36d841310da) (w 0x20c60af815710f9 0x46c40b83d91111 0xf6636d80ef10da 0x205e18284a90949))) (q (q (w 0x17602e857b0b25 0xc6c4684593801e 0x2a7c1b68a770016 0x3bc436811f0db2) (w 0xf6636d841307b2 0x1b42444c5bf0af9 0x221c273488b8582 0x2af62e681ce91a3)) (q (w 0x248a55fc2010481 0x73a465c2f11196 0xf6441d45c78b8e 0x20ee0f08a0e87b3) (w 0x3bc436812107b1 0xf82077c4150dae 0x2fa090c0e3080e 0x191a1ecc0050012)))) (q (q (q (w 0x3bc36d44159542 0xde100803681df 0x191e0c6819310f9 0x2a5a436c15d0eb9) (w 0x269c54b4aa186ca 0x120423149a78806 0x7e414d827c9583 0x2b0e1e284388537)) (q (w 0x10f43aa4ac581de 0x15e42dd8162958f 0x2b2621e84e48af3 0x2b2e026805b0d6d) (w 0x2b2c38180490d79 0x2b3602d85a89597 0xe72436c86d0e35 0x3243774acf814e))) (q (q (w 0x1be2568c7270e06 0x2b4e399870d0192 0x128256ac0c90de5 0x237429a4ad7897e) (w 0x237627a8a871202 0x16c256cc56f099d 0x2b6e14b88ad915a 0x22ea56ec5810b85)) (q (w 0xa9c09a83f105ae 0x2b7e222846885af 0x154a570c44508c5 0x13042504a27944e) (w 0x147e457851e95c7 0x2b961f483eb0df9 0xcd2573c4bd09b5 0xfdc3ad4ae98616)))))) (q (q (q (q (q (w 0x1d0a572cae50de2 0x142c2aa47439166 0x2bae21e871c9167 0x217a4cbc4fb132d) (w 0x13142aa485f95ca 0xeac49e80b895cb 0x2bbe2b184ce95db 0x2bc618f80eb07c1)) (q (w 0x1342579c18109b5 0x2bde0f18af588da 0x209e1cd88270669 0x155257cc6090af9) (w 0x120426d48af915e 0x2bf601d80f695f7 0x2bfe28c82ad0aa9 0xf4a580c4bd0aa9))) (q (q (w 0xad42ab4b038616 0x11144a688dc960b 0x2c1e0ca8494929b 0x74a584c3e90e09) (w 0x1a3c28345cb8b96 0x2c3612b83ae9617 0x157a404c5731011 0x1b6a3d9c43d0f66)) (q (w 0x13a2587c6e5076e 0x1b5a2c3c4550b0e 0x2a7418a4b11961e 0x1024262855a862b) (w 0xd0c1a48aca9627 0x2341298aa4962b 0x2a1c1b083ab09e6 0x121c4344aa59256)))) (q (q (q (w 0xaf41608700962f 0x1adc09d87069633 0x10043f747d78fae 0x2c7602d87149637) (w 0x132428ec51d0aad 0xdfc2ab4b1f829e 0x14444b94b2186fa 0x283e2b38a0e92e7)) (q (w 0x231a4b2c41f12c9 0x158452148c78ac6 0x22ee2b188ba9487 0x297a567c423159d) (w 0x1074319441b8836 0x1ab620e86ac8c67 0x1f424c3c425130d 0x108c50347d1883e))) (q (q (w 0x297e2b08a7c940f 0x2a42524c4231491 0x15bc2174a7d8832 0x2bde2b48af69523) (w 0x1aba4dac56f1369 0x52c58b46af883a 0x1ed62b487b4962f 0x263a3d5c5610f55)) (q (w 0x104c3fc498f8ac6 0x29fe2b38a7e8ff3 0x209a16bc57105ad 0x15ac34a48278842) (w 0x108e21189808d2b 0x196234cc84b0d31 0x1c06046598842 0x15bc30040bd817a))))) (q (q (q (q (w 0x180620b8a908183 0x242241dc5671075 0x15943f9484b883a 0x1fe62b987f88fe7) (w 0x2b6a484c56713dd 0x7bc16b49818ace 0x18ae210862a85af 0x289231dc5690c75)) (q (w 0x15cc4fd49ef8ae6 0x289614a86a493f7 0x2a46002800701ed 0x255256dc3e507bd) (w 0x115a4aac79b088a 0xc645514b23887a 0x2c9e1728458964b 0x251a594c2fb075d))) (q (q (w 0x1234231494784d6 0x1dc423687809657 0x2cbe0158580965b 0x128424f803d0345) (w 0x2cce4ce847c9663 0x128211ac2350a65 0x11b43ba4b358992 0xae42ab4b378ed2)) (q (w 0x2cee17c84689673 0x2cf6002831d0d05 0xeaa59fc30b0931 0x147c5164b4186f2) (w 0x7c05d4b438986 0x2d1e27e86e4968b 0x1c8a2f6c7ed0bd9 0x11b42954b4989fa)))) (q (q (q (w 0x2d361b5893c9697 0x31e06380c50b05 0x14d25a7c0ed07c1 0x15dc4634b5192c2) (w 0x147c2aa45779176 0x119a262c4c516a7 0xdf429a4b5585ee 0xf8a5acc51716af)) (q (w 0xd4c56d4b5b860a 0x5960b28b3a95b7 0x1a7e2b0869f1485 0x265e1e889970a91) (w 0x1f2c3d386350d3a 0x2d7e56d84e696bb 0x14e25b0c2e50e05 0xee42944b6386fe))) (q (q (w 0x11de2b089b308ee 0xcea5b2c2010485 0x23d25b3c7cb0c3a 0xff41be8377130a) (w 0x12ac36f4b6981de 0x2db6137853496d7 0x4d415381ef138d 0x1b34372846d0aba)) (q (w 0x1acc47a86e71286 0x102437083830816 0x1b741a1834507fa 0x239a47ac0ef16d2) (w 0x23d607788f507fa 0x271e39e815d0e29 0x1f445b4c0c90de1 0x12045014b6f822a))))))) (q (q (q (q (q (q (w 0x2dce285853296e3 0x2dd639d830b0ea1 0x24f25b4c0d716d1 0x29c36b4b7786ee) (w 0x1c4c0ca871e96f3 0x2df62b58a0096f7 0x1ba25bfc56b0f61 0x1bb25c0c0cd01ae)) (q (w 0x2de43684b838196 0x2e16421863296f3 0x2e1e0e887cd0fa1 0x2e1a5c4c0490d65) (w 0x2af42d84b878092 0x1c8c0ae876e957b 0x2e361b58a9e9717 0x234005831b1281))) (q (q (w 0x2d3440884f708ba 0x23141be838311fa 0x20461b583df171a 0x157a423c425108d) (w 0x29c1224b8f8ac6 0x73c0148ab09723 0x83c4ea4b9383a6 0x2b8e0ce8ae293ab)) (q (w 0x91a5cac1e305a5 0x89c0a44b9783fe 0x16c39d4b9982e2 0x78402487909737) (w 0x281627d8a04973b 0x1f5438f815d0ed1 0x17bc3bb4b9f83a6 0x2e8e0c081f49743)))) (q (q (q (w 0x26525d2c4ab160d 0x84427b499584c2 0x2e9e17283388423 0xf4a3f2c5630fc9) (w 0x12408a48039006 0x6545c34ba981ae 0x262e151898a970f 0x66a5d5ca450d1d)) (q (w 0xfcc3034bad8052 0x89c5d58504975f 0x73c5d681d28a0b 0x2eb61dd84309757) (w 0x2cca5d8c3f305b5 0x440b14b3382f2 0x10aa5d9c1cf03a2 0x10407f45458a8a))) (q (q (w 0x15f42dc8bb2976b 0x1f0e19687c29767 0x26ca5dbc6690929 0x6cc4d74bb98776) (w 0x2eee0698574935f 0x12da5dec4810a65 0x16b61f984b78b5a 0x268a534ca690b61)) (q (w 0xf4a5dfc4190266 0x265a248c54b0922 0x15d24cbc8291086 0x16342f44bc18146) (w 0xa7c06483f704fe 0x2b9a2c6c5650832 0x2c8421c4bc38906 0x27e627d89f8978b))))) (q (q (q (q (w 0x4225e3c4fb1131 0x142c2ab4bc98702 0x2f362b48b4a9797 0x256a5e7c3eb1401) (w 0x15d25e8c4fb0766 0xc0423f4bd38326 0x9025eac45708b6 0x24e25ebc26302aa)) (q (w 0x91a5ecc0cf03fe 0x21f25edc1d50222 0x2f7e0ad8bdd82aa 0x9f4069829d17b6) (w 0x173414d8bd91272 0x2f662d8858f0bbe 0x2f8604e80a310f9 0x15f45ddc0cf1775))) (q (q (w 0x2f0604e8bc097c7 0x22b25f2c3bb0855 0x142427248ad832a 0x16d4347843f17cf) (w 0x13925f4c57d0b0a 0x193c0a4843f09fe 0x154027858097d7 0x2fbe0c681ce97db)) (q (w 0x155a5f8c095042d 0x6d42694bf38a22 0x2fb40a44bf58362 0x1f363e681d097ef) (w 0x265e1f480d7132d 0x2a8a59dc4451675 0x2a125fcc4a70072 0x20744cb4bfb9762)))) (q (q (q (w 0x54056481d81ae 0x2ff60ca827c932f 0xa0413e80831495 0x300613387c497ff) (w 0x14aa601c4891425 0x273425d45078a0e 0x301619584ba939b 0x301e19586730975)) (q (w 0x1614102868f17cd 0x199424c4c099062 0x2f52605c43d125a 0x12da606c5850cc2) (w 0x30461968c0f8366 0x1f42609c1e31211 0x2fb45424c1580b6 0x229618588a4982f))) (q (q (w 0x82a60cc2610dd5 0xfa43ac485d90ba 0x7841c64c1b8f02 0x307e5418148983b) (w 0x2a12610c2dd08cd 0x20c42e4c238b02 0x29c317863c90bb 0xaa62f682a88c5f)) (q (w 0xfa42a445ed8442 0x309e17285ea984b 0x2372614c25d0af9 0x2bea277c4ef09e2) (w 0x2a0a278c1c3037e 0x2c7437f4c2b80aa 0x30b634286d0963b 0x1b3a610c1531841)))))) (q (q (q (q (q (w 0x30be1c58b7996f2 0x1a92618c05b022d 0xe441e84c3383c6 0x142c4f84c358c6a) (w 0x1ef63de84d493e3 0x2092492c3291249 0x30d44d0482582ba 0x1ae261ac7af0f96)) (q (w 0xb440f086c904c2 0x12741924c3785a6 0x78c269403d807a 0x30e432286009873) (w 0x1b2c1f486be8c8b 0x2c2658487109877 0x181a61ec5750cd9 0x15cc3a443f587ea))) (q (q (w 0x30d606b8c348e93 0x66a61fc0d71341 0x7dc49b4c4195ba 0x1ce406686ee9887) (w 0x169c0e487d0988b 0xa5c3e5890914d2 0x7241404c4781ae 0x17a62fc85e905a6)) (q (w 0x2a52624c4810a71 0xbfc1774c4b8b4e 0x313e1f38a00989b 0x1c4a628c98b175d) (w 0x145c29a4c5381ae 0x2e1e0f08b8698ab 0x1ad2442c8850ee9 0x2f045404c57852a)))) (q (q (q (w 0x130415b88b298b3 0x15b40f1899498b7 0x2a042dc816298bb 0x311e2b38c468b73) (w 0x24da619c5711865 0x4ec35a4c5f8402 0x5745934c618272 0x9841db852e964f)) (q (w 0x12ac3a04c638ae6 0xdf40804c658e7e 0x306660c86fa98cf 0x31a638a82610e89) (w 0x1bba635c4070ab1 0xd542744c6d8272 0x4e45124c6f8402 0x70c4344a258ae6))) (q (q (w 0x7040804c7189b6 0x2543f341c18576 0x1522639c4f309ea 0x36c2c046a38d46) (w 0x313c3034c7581b2 0x13c02a810f0b06 0x257e0ca895e98ef 0xf52319c3eb0c65)) (q (w 0x1bb263cc0d50622 0x2c8a319c7310c66 0x2ea43624c7b82ba 0x1cd25d4c7310e16) (w 0x31f639787331696 0x176e1f585db1529 0x4c609681310d69 0x1e0437d8a930eb1))))) (q (q (q (q (w 0x218a549c7350eea 0x1e0437d870f0192 0x6543b94c7f8e6a 0x1f443884c818e66) (w 0x4dc35b4c838e6e 0x16c38041318262 0x4b448f41378e4e 0x321e09486f2990b)) (q (w 0x155a5d4cba90ea9 0x4cc3674c8996ae 0x1b3c09686cc9917 0x298e1358a62991b) (w 0x6f653a81bd139d 0x323e37783f70e8d 0x152a648c05b0da9 0x412632c74718ca))) (q (q (w 0x20ba649c0ff070a 0x2b444d04c95950e 0x12f45984c97959a 0xd601a8b3c9933) (w 0x1d6a641cc830eb5 0x1b3264dc73701ae 0x1dd264ec6d3190a 0x3ac1ee4c7f98fe)) (q (w 0x1e042c686fa87bb 0x6543bb458d8e6a 0xc7451b4c9f8e6e 0x32862468a30946f) (w 0x129a651c2f1075d 0x1e9c43841a18342 0x4dc06b873890e3 0x329608b811300b6)))) (q (q (q (w 0x2d02653c46d10e1 0x76c0a44ca986fe 0x1ef623687bc9957 0x32b639788ad0ed1) (w 0x1bc2657cbed0ba5 0x235a658c91f0f1a 0x12ac35048d7887a 0x1bdc45286ee9967)) (q (w 0x8c03c4cb58de2 0x1b240268744996f 0x8e0c480229973 0x30ba0c4c1c50991) (w 0x10845d34c2f846e 0x2ba620e8ae88843 0x31e25d3c4191909 0x15c43e44c79883e))) (q (q (w 0x2eb620b8bac8f93 0x2f9257ac56915e9 0x10244714be58ad6 0x2d0e0a78b4291c7) (w 0x27a25cec12f1739 0x15cc5df44198832 0x2b362128acc93d3 0x2d9a2edc4130bb5)) (q (w 0x15943d74b67883a 0x15162b58544977f 0x27ca40ec4131039 0x104c5e749f38ae2) (w 0x2f3e22284f28827 0x2f925d6c56b1759 0x15946124417882e 0x107620e8b0297cb))))))))) (q (q (q (q (q (q (q (q (w 0x30e2471c51111c5 0x15b460e4b038ae2 0x26562b68994983b 0x176a322c5710c89) (w 0x159440e45db825a 0x30960968412903b 0x22b449b80cd0ded 0x32ee27e86e6990b)) (q (w 0x1b325b0cb610e11 0x33437e4cbd8192 0x102c5e48438997f 0x1240948a949793) (w 0x1c44365875b0dfa 0x248649086ce9983 0x1d52661c1c31669 0x1d4a642c8ad190a))) (q (q (w 0x1cb2662c6f5019a 0x2952394c729076e 0x321c38340038006 0x1d3a098c1310d82) (w 0xbb23a7c767076e 0x16343b24a558c1a 0x9fc4cc8a6c8b1b 0x25024ccc5e30c62)) (q (w 0x26cc5774a6d86c2 0x2aec0bf8ca09367 0xdac1ed4aef9462 0x3286064827e990f) (w 0xefc4754cc7853e 0x16ec000816291d7 0x5bc000c5af0fc2 0xa040ea81b10442)))) (q (q (q (w 0x204c0ca87d512be 0x35c2d085a50bca 0x16ee5148af48b5f 0x1d824e5c9cb05d9) (w 0x1d2e3bc874b076e 0x1d62514c7290e69 0x2da43824cc987d6 0x16bc60a4ccb9702)) (q (w 0x2c441b45af80b6 0x33361608c8a906f 0x1a92667c38309ed 0x2ebc5d8898b150a) (w 0xc645474cd18f5e 0x33560758a3e99a7 0xb4a66bc2bf1915 0x30fc3a945c78b8e))) (q (q (w 0x190a66cc72f0e12 0xf8c1f0835307ca 0x78c3d387de8c87 0x336e18c892e8fbf) (w 0x1b5a3efcccd0fbd 0x33761d983b70756 0x1b3a3efc7df0dc1 0x1b6264ec09b193a)) (q (w 0x26c36786d30f1a 0x26c4d086ce99bf 0x338e1b084f699c3 0xf7a672c1330e05) (w 0x4cc3844ce7880e 0x33ae3ef86e499d3 0x1bea676c21d02a1 0x84c5114cef880e))))) (q (q (q (q (w 0x31de63b87d09447 0x2ca23edc7db10c9 0x11cc668486586ea 0x1eac52f852904ce) (w 0x17c4355879309fa 0xedc5bf4b298f4e 0x2d466f4cd18dae 0x2c240248c8299bf)) (q (w 0xd1c5be8c3b07d2 0x20c4068811499e3 0x99429384590396 0x1b3c35282d103b2) (w 0x19543e585a7004a 0xb743d385f10d56 0x31da679c3b3075e 0x1db466c8709040a))) (q (q (w 0xa3c6798cad0e5e 0xb0417d8cf10aae 0x33741d7837906ee 0x2dfc1d983bb19be) (w 0x33ac3e585a719a2 0x219445f42fb857a 0xb0444c8cf090cb 0x3374432837906ee)) (q (w 0x1f2c2d38b7f19be 0xaf417d8cd119d6 0x337c1b08cdc85f7 0x2dfc2d383b70dae) (w 0xbee15e82fb0f96 0x2a432c07b0015 0x1b5c66f8cdd06c6 0x1f2c2d387b1076e)))) (q (q (q (w 0x2d0a17dc2bd05f6 0x31de64c88930376 0x2fea17dc2fb0db1 0x242452f869f0776) (w 0x1e9c2f882971652 0x1e9c2f888969653 0x2fee04f887c912f 0x3262656c055009e)) (q (w 0x278264cc8930376 0x2ca43714cd189fa 0xaf436986e70dba 0x1b8c46b86de9653) (w 0x8bc54548d78dba 0x235c1f28a009517 0x1aac49688670cca 0xaf42248ceb18ee))) (q (q (w 0x1b5a46bc2fb1652 0x235c1ef836b0fb2 0x101464e47d985f6 0x1b5c1b583ab016a) (w 0x1f2c1d983b70b4e 0xbec46b82bd0f5e 0x27a23ecc7d907ca 0x6ac3f048d784b6)) (q (w 0x3276447800a9653 0x1a0a66cc30b0e79 0xae201dc03b0066 0xd7c1d54cdd8462) (w 0x1b5c40c8ce119bf 0x30c3d883b3076e 0x13e217dc2fb0fb2 0xf6a3ecc0910126)))))) (q (q (q (q (q (w 0x4ec359481987ca 0xbee66682fa99c3 0x289c59c4ccd8dca 0x22c645886d69673) (w 0xbd42244cf18582 0x1418c8891125e 0x33d605b8a7699e7 0x3ba67bc35f1221)) (q (w 0xd7c49e4cf9877e 0x1b5267dc0ef077e 0x33ec6784425884a 0x109621286ce99e3) (w 0x107e367841f0db1 0x33c600582c119e2 0x250a671c51119c5 0xd8445e4cfb8a1a))) (q (q (w 0x1e5c62b86ba99fb 0x3d420a479785a2 0x315e1b188bc882b 0xd7c46ac8d507b5) (w 0x33c467c883699ff 0x213a41bc41f1162 0xff441b88b106be 0xd7c4a0483781de)) (q (w 0x107c41b842499e3 0x16de07885b6906f 0x20da3cbc55d0f2d 0x78c40a48378582) (w 0x2c3423348158f92 0x244418f83da961b 0x340e1bb89849a03 0xefc682c3611309)))) (q (q (q (w 0x342641b86d09a0f 0x2352685c2610da1 0x22c41af842519f2 0x105618d8414884b) (w 0x238a20fc425083d 0x23d420f44258686 0x22c61fe80ee883f 0x14c4119818504dd)) (q (w 0x226c39a41858a72 0x1cba3bec77d0df6 0x49c3b686f51136 0x1db6077841f0282) (w 0x1aca46ac15d0fc5 0x7ec3f14d0d826a 0xeac08d83de9a1f 0xd94488411b883e))) (q (q (w 0x29460578a509a23 0x34343664d13883e 0x344e689800a9a1b 0x107c07780af18ad) (w 0x345608e83de98af 0x21f268bc2a71175 0xbcc4ff4d1982c2 0x218c38949ff883e)) (q (w 0x2c5a68dc71f0dd6 0x2dc4240846302f6 0x2c5e42886d282f7 0xf0c4c6836112d5) (w 0x146c137853892d7 0x256c4a584811a3b 0x341e68380ee9a3f 0x107c1df88d919f9))))) (q (q (q (q (w 0x1a1416b4d2181de 0x1b7c36886b30dc2 0x50436686e70db2 0xd141a1841f106e) (w 0x33e421c80ef11ce 0x3ba16bc8f501de 0xafc20f4d23884a 0x1cbc066876c9a4b)) (q (w 0x107c0a087530dea 0x33444d476d81de 0x1b6436886e30d9a 0x239c6918d250da6) (w 0x49c41b82d7185a 0x27d4077841f0282 0x23b436b88f501de 0x226e1a186e085af))) (q (q (w 0x203a692c0ef11ce 0x26144a14d27877e 0x250e1e183770706 0x20dc683844b067d) (w 0x3bc1e188e713fe 0xa9c3664d0785ae 0x231c34085fb05a6 0x1b7c694c1ef0aba)) (q (w 0x10e40a081270dce 0xd0c692841f1286 0x239c16b80ef0786 0x3bc47383450d66) (w 0xd0c1e18d07146a 0x1b5c07782d711ce 0x10d467b42d791da 0x27d221ac0ef05ae)))) (q (q (q (w 0x10d416b80ef07fa 0x226e44d80ee886b 0x22c407783bf19fd 0x23c421ac2d7086a) (w 0x34a244dc89b1287 0x33fe35986cd026a 0xd141b283df01c6 0x226c36f841f01de)) (q (w 0x341e47a82d71286 0x30b436980370dc5 0x1b4441b84350dae 0x1b9c3728d07106e) (w 0x2d9201bc41f057e 0x1b4437186d30726 0xe4e41b855d0a5a 0x1e4c1c9877d0e45))) (q (q (w 0x1b5c2f885f50bae 0x30c0798c2d0f2e 0x10e454b81270282 0x348c27d837f06f2) (w 0xd1444d803711ca 0x3bc47a89430686 0x10d416b841f106e 0x50467f86de806f)) (q (w 0x1b8437380ef083e 0x3bc4a183450686 0xdc16b88b1158a 0xe4e1fe8d1081e7) (w 0xffc01b83431375 0x3cc4a182d701de 0xefc5a68d12806f 0xdc0778c87063e))))))) (q (q (q (q (q (q (w 0x64c0c688e881e7 0x23d407988f085af 0x266c33c40f391ce 0x17c443c86a70186) (w 0x49c0a082d10d9a 0x30b414b8cf90872 0x1b9420f80ef0aba 0x1b8c41b86d10402)) (q (w 0x3cc47886e70da6 0x46a079c8f511ce 0xf0c21c811b86be 0x239c07988f101de) (w 0x3ce20f82bf11ea 0x241a21ac8f51a41 0x10d436b88ed06ca 0x175e07780f3006e))) (q (q (w 0x129c24f819f0991 0xbc419e8449125e 0xdc20f811f075e 0x3cc07784370686) (w 0x67e47686d70bae 0x261418e84491351 0x10e44ff83770016 0xd0c01b83bf18ae)) (q (w 0x175c079819f01de 0x1db20cfc8ed0dae 0xbd4448443782ba 0x16dc547800b00d6) (w 0xc644df844907fa 0xdc20f85d7033e 0xafc07780f30686 0x62c2e3406b883e)))) (q (q (q (w 0x67e4fa80ee81e7 0xffc0cf83bf0235 0x239c47880ef00d6 0x23b421a86d68237) (w 0x10dc14780f2833f 0x34242ab84a7185a 0x232c1bc8449146a 0x236409388c3117a)) (q (w 0xafc1df8d271172 0x107c41b855d11ea 0xd141a1803700d6 0x1b5c0cf80ef0236) (w 0x47421c40f391da 0xc641ff83e11466 0xdc035811b01e6 0x1c7a01bc0ef083e))) (q (q (w 0x65436f406b932a 0x3ce65f875a81df 0x178c3ea806b1525 0x214416685f10f3a) (w 0x265439a406b806e 0x1ae01b806b0e26 0x78403581350d99 0x78c370406b985a)) (q (w 0x15842b187788237 0xdc06b83d0823b 0xb3601b87ca833f 0x1d7a20fcce50e75) (w 0x322c36d44358266 0x15760998704886f 0x200a21ac4350e15 0x16de01b80cd053e))))) (q (q (q (q (w 0x9dc45d45c78616 0x18d434e8497083a 0x2e3c3e587a70cd2 0x175e01b84ab0ac6) (w 0x1eba3b6c41d0dbd 0x310c5ae477d806e 0x111447e4797806e 0x199455b8aa6906f)) (q (w 0x654425892d06a6 0x21e601b82710616 0x1bdc44dc0cd0f2d 0xa5c1f282c110f2) (w 0x22c61a486be90f3 0x9842fd8917026a 0x1d6416087190b62 0x21e601b88790de2))) (q (q (w 0x21e22e3c1950b8d 0x159c36a8a5112d6 0xc2c428880290f3 0x1ddc3ad80f3193e) (w 0x9c436a83e510f2 0x282a401c40b006e 0x200e4018851906e 0x16c431880516dd)) (q (w 0x24b2431c03716d2 0x210c2db86fb0ac2 0x2e04185841d032a 0x15843cb45b7806e) (w 0x16dc37b8775053e 0xf9436a896b1702 0x4a445845b79006 0x1c143aa86f110c6)))) (q (q (q (w 0x4a640186d50b6e 0x18dc3df83491981 0x1ddc3ad80f3083a 0x200c1f286d50252) (w 0x2422079c40b10a2 0x4fc1a64129806e 0x2ed22dbc0f30822 0x2c0918217045a)) (q (w 0xe141c183ab09ee 0x29442088b7706ee 0x9c4079834d0582 0x338436d41238b6e) (w 0xcbe197841c870b 0x1ebc4f488290a49 0x752292c037125a 0x16de01b815d0b92))) (q (q (w 0x2d422aec55d0ea1 0x10ec47e45c984b6 0x24b433284990c6f 0xc2c01b870b032a) (w 0x23f23d7c7030e16 0x21464c68803888e 0x1db23d7c1230f5d 0x35c1f2892d1086)) (q (w 0x1db63d786d5006e 0x3cc3b688511091 0x48e09186ce8edb 0x210c0cf83531281) (w 0xf940918037125a 0x1b6a091c76d106e 0x1b64091856501e6 0xa5c63240f38dce)))))) (q (q (q (q (q (w 0x1db614b87968247 0x1be437b830b0bad 0x48c3b680cd0816 0x3cc08e892d1052) (w 0x1aca2ebc03707ca 0x175c36c476d825e 0x1ebe25586e08baf 0x1dcc3ba841713e5)) (q (w 0xa5c2a587af0ebe 0x17ec41487f50246 0x4742d8892d0f96 0x3cc2eb83e5006e) (w 0x175e14f889a8247 0xf942eb840b0ddd 0x102c37c4849823a 0x3cc08e83e50bae))) (q (q (w 0x116468c86ea90a3 0x12d428182e10582 0x11b406d80d91702 0x1e5c2a5854913e6) (w 0x20dc14b89ed0dea 0xf942eb81231092 0x24b441485b10bf6 0x3cc08e86ab0caa)) (q (w 0x2126205803710a2 0x175c424840b0df5 0x2126079811d07ca 0x1d74428c41714d5) (w 0x1c6c0b0885290c7 0x52420b82e118ea 0xf3c18a886314d6 0x36c160894106a6)))) (q (q (q (w 0xdc25984b50a06 0x1c0c4288706862b 0x1b844f680d7062a 0x17ec3cb854b0a92) (w 0x24b441488430b62 0x1aac32a87cb0fea 0x1b9408e8297006e 0x3cc1f28849106e)) (q (w 0x47636c8123091e 0x20a42a587af0ee5 0x152c5b58037125a 0xdc4968829052e) (w 0x48e41b80f307ca 0xf9446f829712c1 0x48c01b892d1052 0x92a079c0f3023a))) (q (q (w 0x159c079411d811a 0x48e2f2881c81e7 0x1174279424b8b42 0x105e1d483158a62) (w 0x1b9a259c3770706 0x4ac36640f381e6 0x1ebe0d184a48f2f 0x2472079c37d01e5)) (q (w 0x305438347cb8616 0x15b43a2481d8ea2 0x21462b687589093 0x1e9a431c40901e5) (w 0xa543754879806e 0x26c6168c850bfa 0xddc67183ab03ee 0x103c01b884d0582))))) (q (q (q (q (w 0x10ba44dc0f310c6 0x111c4e8442f806e 0x1bcc09587069163 0x259438348bd991a) (w 0x2804461c75f16ea 0x21341f2892d1086 0x239e01b889b10c6 0x218c1f28c8b1185)) (q (w 0x213447389911136 0x218e36c803710c6 0x282c44dc44513a1 0xb3a431c0f310c6) (w 0x2c0c37048c383c6 0x142c1bb841691cf 0x3cc45880f310c6 0x282c285894c9163))) (q (q (w 0x3cc431882f1162 0x3344cc40f386fa 0x10ae01b842a90c7 0x1a92431c03710c5) (w 0x15b43c046a5806e 0x2e1449648b18ace 0x1aec026806a91db 0xd2405c82bf0e4e)) (q (w 0x13dc464808d04a6 0x3cc1bb838316ee 0x1e5c367406b8822 0x1ae1be806a8f2f) (w 0x259a478c0371345 0x32cc425866509f6 0x345a47ac30b125a 0x1bb439987cb10de)))) (q (q (q (w 0x242639387310e6e 0x242410882bf15d9 0x232427b843b011a 0xddc1c188fd077e) (w 0x104407983e500d6 0x8461df8a0a80d7 0x842484c0f30da5 0x1b64208806b106e)) (q (w 0x84601b88f480d7 0x104247ac5670eb5 0x2e5248ec06b12d6 0x12cc67d47fd8ffa) (w 0x1044035891d0786 0x104602d85b680d7 0x12ce361815d0d71 0x45248ec377199d))) (q (q (w 0x2632197c037065e 0x29fc611494386fa 0x17c404280a301aa 0x212c566832f1052) (w 0x16c4ca892d0f4e 0x1d7c3b287070e36 0xeb2197c0370e76 0x212c19d83ad86a6)) (q (w 0x28023d3c0370616 0xcbc1f28961806e 0x24242058809057e 0x1d9a197c3e500d6) (w 0x20241f2832f1402 0xaf401b806b0816 0x1d42197c9431212 0xcbc47a840b12c2)))))))) (q (q (q (q (q (q (q (w 0x1b6a197c06b07ca 0x3cc3698cd70816 0xcbe401806b065e 0x19dc34e85451369) (w 0x12ac33586630fea 0x18dc3e54545806e 0x1cd4205872d0a8a 0x1c9c39887370e66)) (q (w 0x8443b0454587ca 0x2582108c7670ebe 0xafc36a82111916 0x151420588b107ca) (w 0x846079806b065e 0x19dc30082c9118d 0x151633586630fea 0x1d843e5886f1175))) (q (q (w 0x15da31bc7670ebe 0x1cb43e581e30a8a 0x1c9c39887370e66 0x3940d3828c8a8b) (w 0x13b44698aed0012 0x117415f84170a72 0x151451583a9057a 0xcbc035840b0876)) (q (w 0x39610883e501e6 0x3920d3c0370671 0x2402072c37706fa 0x2e543bd43398706) (w 0xe8c0be8466882f 0x278427d84f70a66 0x10b432485fb082e 0xa3c15f82851916)))) (q (q (q (w 0x18dc01b83b3090a 0xa3c40483390daa 0x39415782ab02a2 0x1ac205843b0a8a) (w 0x8441f280f3065e 0x3963fe88ba80d7 0x200c36c806b11f9 0xddc1be894080d7)) (q (w 0x1ae035883701e7 0x8462c488f70481 0xaae36880370d56 0xabe3b5815d0e41) (w 0x1dac39084110e19 0x28ac4808b6c865f 0x1aa19cc3770706 0x23b438743a38812))) (q (q (w 0x104601b86fb0eea 0x1d1420bc03716f9 0xafc45e83e50e76 0x1e9a276c3a31212) (w 0x186c04d87e30396 0x157c4ca85fd0bbe 0x151601b82610b62 0x1c2c3af805b0bb5)) (q (w 0x338c1be81f70a8a 0x1bca2a2c3e5057e 0x10441f28545082e 0x22f442682bf07ca) (w 0xe8c484806b057e 0xe8e36886d909da 0xe8c079889b00d5 0x1046636873a8747))))) (q (q (q (q (w 0x1ae035840f0745 0xe8e3b281330e1d 0x22ba276c0370f59 0xdf419c4545897a) (w 0x242415e806b1212 0xce63a1874480d7 0x44a2bbc58d0e1d 0xdc08b4113806e)) (q (w 0xe6e01b839a822f 0x10b2218c0370861 0xdc08a442d806e 0x46601b8118822b) (w 0xf421e9c03707a5 0xdc1e743d1806e 0xe7e01b839e879f 0xe721d0c0370741))) (q (q (w 0xdc1ea439d806e 0xcde01b833687ab 0xcea19ac0370669 0xdc2d4433b806e) (w 0x16a601b87908b1b 0x20ca2edc0371225 0xdc4c44637806e 0x1d0e01b87aa8cc7)) (q (w 0x17f23c8c037123d 0xdc2ce45fd806e 0x16c601b85b08b3b 0x24b2355c0370d55) (w 0xdc2af47a7806e 0x1a2601b86888abf 0x27623d5c0371271 0xdc4d047ad806e)))) (q (q (q (w 0x1ff601b89d68f97 0x1fca401c03713dd 0xdc4fd47f3806e 0x1ec601b87b09013) (w 0x1eca419c0371301 0xdc50b47b3806e 0x1a5601b8694906f 0x1a823dac0370f69)) (q (w 0xdc34f46a1806e 0x21be01b89368d3f 0x1f9244dc0371329 0xdc5bf47e5806e) (w 0x124601b84909163 0x304a456c0371159 0xdc5ec48d3806e 0x23d601b8c0a91db))) (q (q (w 0x2af2484c037177d 0xdc61a4913806e 0x209601b8824923f 0x29a2496c037189d) (w 0xdc5ce4937806e 0x250e01b8a249273 0x31724b2c037188d 0xdc6194967806e)) (q (w 0x260601b8c5e92d7 0x329a4c4c0371751 0xdc6584991806e 0x21c601b8870932b) (w 0x32924ccc037192d 0xdc498499b806e 0x268601b8cd09263 0x1f6a17dc03705f5)))))) (q (q (q (q (q (w 0xdc4f047db806e 0x26d601b8cea9347 0x1ef23efc0370fbd 0xdc61f47bd806e) (w 0x276601b8c3093af 0x225a321c0370c85 0xdc6664897806e 0x2ef42408b62806f)) (q (w 0x27be62582cc93c3 0x1b9a4fdc6350599 0x18b41cf49ff8ace 0x282e12487e69403) (w 0x1434493895d13fd 0xe8250bc6e3078a 0xa7c3974a259042 0x10244ff4a518dea))) (q (q (w 0x6543aa4a17942e 0x29ae1fe8ac294d3 0x2e0a549c4d712e9 0x256a55bc1130f1a) (w 0x1e1c08a4abd86f2 0x215e0588856958b 0x19dc217832d09a5 0x2dc5384b4d8c7e)) (q (w 0x2d461bc853494e3 0x10ba5aec05b034d 0x32408a4b6387ce 0x1f363e6811696d7) (w 0x2db62cf863f0861 0x73a5b7c08510f5 0x5c45584b7782e2 0x74403e802d002a)))) (q (q (q (w 0x173408b811503a6 0x248a558c2250f7e 0x145c4ad4b7d86da 0x2106420842e96ff) (w 0x12e25c1c4bf15f5 0x2eca5c2c195141e 0x2ac41694b8f96ee 0xb3a558c5fb05aa)) (q (w 0x16040a4825d0522 0x5540ad818d0326 0x17ec2e681d303a2 0xb343fa842a973b) (w 0x4225d4c56b076e 0x1efc2d8407580ea 0x2f125d9c1190213 0x1a744f94bb5881a))) (q (q (w 0xa5c2d888790bf6 0x20a43d349f38ace 0x1040708100977f 0x2f160ca87aa8203) (w 0x1e125ecc2a71729 0x210c1ea41e583ca 0x302e19383408f0b 0x13b230bc617066d)) (q (w 0xd541ea4c1386aa 0x30c611885569847 0x1b82619c5190a6a 0x10f43ba4c358ae2) (w 0x310e2b686e4987f 0x12ea32cc43d0cb1 0x1efc08a4c47987a 0x15c43b04c4b8c3e))))) (q (q (q (q (w 0x15b439a4c4f8ae6 0x317628b853098af 0x14d262fc5730eb9 0x15cc3af4c65936e) (w 0x32161a187fa98db 0x30d2646c5730e35 0x201431e4c85990a 0x32962b98762992f)) (q (w 0x25ea653c56d0ee9 0x5f45e584f709e2 0x120423084670896 0x179c5fe497b977a) (w 0x10ec4038b070bcf 0xa3c25481f7050a 0x2f2c4ae84f709e6 0xe72658cc6d13fe))) (q (q (w 0x15cc39d48219042 0x6446234cb3990a 0x9b43f34c478332 0x13cc115809502a2) (w 0x9b642689ff1072 0x12a431589c318bd 0xf043a48cb30766 0x294c488880b18da)) (q (w 0x13cc6528c8506fa 0x2134627837506fe 0x32ce4ff88f313fe 0x294c6598cb10895) (w 0x21344ff837f06ea 0x329a627c37d189e 0x2122653cc4f078a 0x21266278c85078a)))) (q (q (q (w 0x313c2b683c50edd 0x7842e583369963 0x54c2b686c91972 0x135c3158cb108ca) (w 0xb741a48c850952 0xc2c3a68355104e 0x27fc5298ca71092 0x214447983b3189e)) (q (w 0xf14529844b1222 0x10cc64289ff077e 0x11961ba8c4f0dc6 0xa1424985e718ad) (w 0x13dc0fb8a870876 0x12a4428828f0616 0x25e465389110aae 0x285c529837f06ea))) (q (q (w 0x10cc424846509ba 0x11966278c8513fe 0x172e0da81af0501 0x30d22f3cc850da9) (w 0x51421c446588ca 0x10f430c462b881a 0x203a30cc3550d5a 0x102446c474d8286)) (q (w 0x10340a08438904f 0xeac41389fe9093 0xd4c36b86db08ca 0x2502413c57306aa) (w 0x153c4574c4f92b6 0x119464289ff189e 0x321428b8c4e98af 0xc8a653c46513fe))))))) (q (q (q (q (q (q (w 0x282c2528cb18012 0x54425e87e9057e 0x120427b84470456 0x211428584f3090e) (w 0x27fc50b8ca5105e 0x310c505c465190a 0x30d41a983c7104e 0x203c1ff8d14904f)) (q (w 0x11944ff884d10a2 0x145c493855290a3 0x27fc2328409142f 0x30d41a9882710a2) (w 0x32e64de89fe9967 0x321465c84bd1221 0x202c65fc40313fe 0xd4c41388511966))) (q (q (w 0x27fa413cc3513fe 0x21464268c35197e 0x27fc426846518b9 0xb9410085869967) (w 0x10f46468749100e 0xb041af8ca5142a 0x100c1b2815118be 0x32cc23584870902)) (q (w 0x30d426184bd18da 0x21444ff884d104e 0x26f420189fe8b0f 0x161e4ff884d0b0e) (w 0x214642683771971 0x11944ff826d105d 0xba463a426d909a 0x18d4346845507aa)))) (q (q (q (w 0x199c33585090caa 0x329421e84930d0e 0x87450a880704da 0x317c223851706ee) (w 0x11ac243848102a2 0x148461a89ff0a7a 0x9b6636830b109a 0xc2c21e88db0d0d)) (q (w 0x21342328845194a 0x2dfc62f450993fe 0x12f4636826d0a12 0x27fc42884a90986) (w 0x21344138c3508ca 0x2842136c5871016 0x22ba335c4bd0896 0x6040a88807837e))) (q (q (w 0x146429c866b15f6 0x11944ff895b0902 0x21341368a0b09ba 0x27fa0c0cc350b0e) (w 0x1862335cc85135a 0x329c2a9874909f6 0x31b462f880b13fe 0x13740c084490cd6)) (q (w 0x161c426826d1416 0x11ac2984619986a 0x1a243a484fb0cb2 0x10f430c83e518ae) (w 0x11943358c6d0616 0x112462f880b104e 0x9b450584dd0302 0x186661a8587109a))))) (q (q (q (q (w 0x11541728c4f0e91 0x11ac27d86670caa 0x10f428486870926 0x12a425e8c6d0616) (w 0x282c0c08c5f0c32 0x21342c3880b04da 0x30d42328c8513fe 0x135c62e4181904e)) (q (w 0x9b661a89ff08ca 0x604136851712ed 0x1bea0c0cc4313fe 0x312c19b426d8196) (w 0x2a5c18280c30a13 0x130c50e458787b6 0x252c2cb844a8c33 0x24022cbc487108a))) (q (q (w 0x310c23286598a2e 0xadc0a3466793fe 0xd2421c89ff0302 0x60623287fb186a) (w 0x604335c5170ab5 0x27fc61a84c31886 0x6063fd89ff0812 0x135c0a885190a61)) (q (w 0x1fec0c08409137a 0x119461a8c430cce 0xc2c284418193fe 0x6060c085e688cb) (w 0x4522f3c87913d5 0x209438946678092 0x155a343cb9f0e5e 0x201414046898806)))) (q (q (q (w 0x1fee1aa83a08e93 0x1f5c405c18111e1 0x209e1a38343051e 0x209e413825b18a9) (w 0x60439686b10de5 0x54426188ae909b 0x1caa413c659104e 0x8c429a4851956e)) (q (w 0x265442848db8a32 0x21444938afe90a3 0x10bc32487bf0a32 0x26c4648b789297) (w 0x25dc4a586da92ef 0x155c29a837704d6 0x1b3c46d88b70d12 0x1f5c0c088270a32))) (q (q (w 0x285a413c3470686 0x209e41388b787ca 0x31942438af30a75 0x1d8a243c5510a9e) (w 0x218c43b453b9302 0x33429d882f04b6 0x1cb420181350ea2 0x604360871b0de6)) (q (w 0x14ec63089608a77 0x153c24382b70562 0xd0c1608181051e 0x249c4574487868e) (w 0x22dc50b84870a2e 0x10ba243c6d5104e 0x216c2af453b87ca 0x179c42d87dc8a9f)))))) (q (q (q (q (q (w 0xfc42eb45518abe 0x1d8e31683a08baf 0x187408c83990675 0x21de46887a68fbb) (w 0xe8245bc05b0231 0xcce1ea81190666 0x10b2468c8e10abd 0x1c463348db87d2)) (q (w 0x8d6118823480e3 0x7d2470c45d0a61 0x14c20fac14d029e 0x19a42af494b9a3a) (w 0x158c43c86a892ef 0x144447246a98956 0x25604a8218932b 0x15fa4dec07f0afd))) (q (q (w 0x146457249eb8442 0x5dc32e49ff829e 0x282e11c8bd48cbb 0x1a92508c61d0599) (w 0xc2c4684a1783c2 0x110c32585d091a3 0x91422b807f0416 0x14ac281815d0482)) (q (w 0x82e3c985890caa 0x152a2e8c30b07a9 0x64443e464b977e 0x4541408029001e) (w 0x179416685a70f96 0xed43034a1d8f4e 0x1ab650886ac956f 0x2b962b283f712c1)))) (q (q (q (w 0xa54579c1810d49 0x28041664aff826a 0xa5c3254a0185ca 0x1a8627e86a08c97) (w 0x2bf61ed8afd07bd 0x1e9a5cfc12b0d61 0x25dc24c4bbf8302 0x25de09586f68933)) (q (w 0x1cca61ac2610e69 0x12da621c75701ae 0x24fc2d84c4b865a 0x52c261848a927f) (w 0x315e10087aa8917 0x331a62ec1e3039d 0x294c2434c5f900a 0x2d9440d8a0c98c3))) (q (q (w 0x31961ae83a09037 0x12822c5c58b1605 0x15f2633c5590376 0x4445e0827f0522) (w 0x17f45dd8c2898db 0x163c4748c6d0f96 0xb42614c1810b62 0x5bc0ba824104e6)) (q (w 0x28ec44c4c6d8302 0x2b141694c858806 0x2fe618c8bf8958b 0x20b230bc61709a5) (w 0x162c5ca408b8116 0xd2e48c834a8b17 0x2f0a416c1e309a9 0x1dc03a4c8d83ae))))) (q (q (q (q (w 0x1de28b853280eb 0x25d2652c05b0675 0x1d72653c4bd068e 0xdd429a485590aa) (w 0x1df456d839c9967 0x231a65cc6ab0c52 0xb943fd4cbf83c6 0x33061e2880e8ff7)) (q (w 0x1c32663c3c51469 0x2b243aa4ccd83c6 0x2b2656486f6999f 0x1dea668c1810599) (w 0x78c3a04cd783c6 0x2d461ba8b5099c3 0x1c1a62ac3c518a9 0x16c3844ce59612))) (q (q (w 0x33e6159879699d7 0x2aec34b831d0895 0x341e3e5870699ff 0x10e0028043196d) (w 0x1cdc37e8b6b0e21 0x42608487d09a13 0x1d9c39d85c70de5 0x217c39687510ebe)) (q (w 0x344e2058ac28b8f 0xfa448f4d15828a 0x14341378bbc9a2f 0x2ef268cc14b029e) (w 0xea135c26b0a1e 0x317c3c8403b800a 0x34765b586cc98bf 0x2f960cf84df17c9)))) (q (q (q (w 0x1b6a690c3530735 0x1f243704d238266 0x349e02a887e9a4b 0x10b2344c5170d11) (w 0xd7c54b442d876e 0x34ae1bf84389a53 0x22f2696c1e31901 0x142c2794d2f99ce)) (q (w 0x6760ce8ad69a63 0x2e52506c5671419 0x4fc0804b958ae2 0x236e2b288da8203) (w 0x244217dc56b05f5 0x213c6804d33909e 0x15c62b88bd8909f 0x10a5a6c56f1699))) (q (q (w 0x42c4cd40438296 0x268e2b289a29337 0x162a072c56301c9 0x159c40d45638ae6) (w 0x15962b289308b17 0x1ef240dc5611341 0x15bc3ef47bd8ad2 0x24c62b987b08fbf)) (q (w 0x14924d0c1af1709 0x15b444b45258ae6 0x161e20185868adb 0xbea44bc18105a5) (w 0x15a44c842fb8a42 0x1a862b086a08ad3 0x1ec22b3c5670c95 0xd0c549456f8ade)))))))))) (q (q (q (q (q (q (q (w 0x26462b58c248c97 0x2b124bdc89912f5 0x131a549c04903c2 0x111a263cafb1a32) (w 0x98437f4ac5890a 0x2f66699800a970b 0xcd2555c29d1555 0x294c4884c25860a)) (q (w 0x7843594d0186ea 0x34d6045800a9a33 0x13da69bcce512c1 0x143418a411d823a) (w 0x15e600a8578862b 0x92e14b824b0fa5 0x1cda0e0c1c10205 0x1c443bb875b0b5e))) (q (q (w 0x35c39345af8e8e 0x17423e9c7030e72 0x85427c45d181ae 0x87c42e4d3986de) (w 0x2f2c48a895c90bb 0x34ee5c2870e922b 0x1de261acc350e25 0x1c3a69ec72104c2)) (q (w 0x4525a5c7091696 0x18143734d3f8b4e 0x2f2c0e1895c8c0b 0x350e1308a0c9a83) (w 0x299e2498a67066d 0x1c1a5b6cb6d0229 0x2e6c3834d379a6e 0x35160d386d49737)))) (q (q (q (w 0x1d026a3c3e90e8d 0x2c126a4c70d00b6 0x351c39c4d4b8a26 0xdc410a84f69a8f) (w 0x3536172839a842b 0x353e28882850aad 0x129a6a8c1e10d7d 0x3352554c49f1552)) (q (w 0xb043eb4cd58636 0xa5c100877e9aa7 0x1c22141c2810506 0x278a3bfc71d014e) (w 0x218445949e3863e 0x254446e48618982 0x22341ef450f8a1e 0xdac49e831f0756))) (q (q (w 0xdd427b488d990e 0x144e0a885131516 0xd2a6aac0ed1635 0xdfc315434b8692) (w 0xd2e1a2834a9aaf 0xdf45044d59877e 0x52c28b848c9ab7 0x1c7c1c687749abb)) (q (w 0x22ce45986e2871b 0xcda20ec9fb0839 0x2e0437649fb8616 0x2da65b4872b0196) (w 0x1bba5c0c50b1201 0x169c3ee4d5f852a 0x35860ca89368fbb 0x1c626b1c2dd16b9))))) (q (q (q (q (w 0x4ac37c4c5398a6 0x1f743c24d658e1a 0x16c1858bbf19a2 0x1f761198c308f0b) (w 0x30c62cf863f085d 0x359e0668295126d 0x97c5408bef0af9 0x14c2db4bef84ba)) (q (w 0x2845cb4d698326 0x5e40b88456972f 0x319e2608c6682e3 0x28cc27b82890a69) (w 0xc64551850d06ca 0x20bc5c089b68513 0x11143ec49b79796 0x2fce2078bf29ad7))) (q (q (w 0x244c2f882390bdd 0xa5c0ca8879115a 0x20cc11c89129adb 0x35be43c85f10bde) (w 0x1b6a639cc730a69 0x1cba6b8c6cd0272 0x1c7a6b9c731087a 0xedc3d84aeb95d6)) (q (w 0x35de0ca87c69aeb 0xcea6bcc66108fd 0x30b41224d7b8c3a 0x35fe20087969afb) (w 0x22e24dbcd41136d 0x31ea6c0c3450686 0x142c5ab4d8388da 0x361e1f48ba89b0b)))) (q (q (q (w 0xd9454884050f6d 0x35c1ea4d89964a 0x153c26a4d8b86aa 0x6d454e83128a9f) (w 0x1245584a9d8656 0x24ce02789329b1b 0x179a6c6c1e11b19 0x194c5a54d8f83ae)) (q (w 0x1b1c024870c8ca7 0x2d2e3b686ce8d8f 0x179a6c8c8b90bcd 0x36342d84d938236) (w 0x1d8446987669b2b 0x364a6ccc72d1b2f 0x234c3734d938302 0x367615e86d29b37))) (q (q (w 0x181c3e589331561 0xed43708b4d0d9e 0x2ada499c8790b62 0x24cc5a686cf14f6) (w 0xb1449888790dc2 0xb0436b800d0302 0x367e4b586e09267 0x36746c986db1266)) (q (w 0x36762408a589267 0x153a6d0c2c1086d 0x11ac0c086e103c6 0x1e326cecd9d14b2) (w 0x283a6d1ca0d0f0e 0x6042d885fb1b02 0x331e1a18cc69b4b 0x1b4c6ce8da50dce)))))) (q (q (q (q (q (w 0x49c68987969b3b 0xaf41608d9d1b4b 0x369e02486ca9b3b 0x36a638489650ea5) (w 0xd1c0c087db0d65 0x36b66ce8da11b57 0x1b9c3598297142d 0xcc41d984870da6)) (q (w 0x14ca50bc3470302 0x103c28b855b09ae 0x4a4379828f0ece 0x1b0455a8aff0d4a) (w 0x285c3d883470e5a 0xaf46d08dad04b6 0x24c22adcd9d0302 0x6042d847b18766))) (q (q (w 0x367467a8932942f 0x156e6ce8da10ab6 0x179a466c0b71199 0x1544458493383c6) (w 0x2a4474455183c6 0xb3c2668546956b 0x99c29389b29b3b 0xd4c33c452784ca)) (q (w 0x26ce66184a08cf3 0x330e070805f0249 0x36860b583a7154d 0x34126d6c3c11319) (w 0x14d26d7c06b06fa 0xd8428683ab023a 0x36c61e08a6c823b 0xf3a661c13f1985)))) (q (q (q (w 0x23841d448019002 0x836106892a91c3 0x10763af841d0e75 0x36ce3ba81e30fc9) (w 0x2ee62668bb90d29 0x355c5e480451625 0x2c4e5fc8cda808b 0x15625a7c407169d)) (q (w 0xf525e4c2b10986 0x18d406887cb0102 0x210419b4cdb859a 0xf8c1ef830507ca) (w 0x18fc29d83da9083 0x454284859f060a 0x156229dc8410186 0x1fc56e403d807a))) (q (q (w 0x355e20188989083 0xcca6dac3c90669 0x23c2199c357013e 0x29144c586a9044e) (w 0x262c13088f0844f 0x2f0e5e18150948b 0x36de240834312ad 0x1f2c47882750bf9)) (q (w 0x100421c4db98302 0x36f606b81189b77 0x246a6dfc4f10575 0x101c1a983e1060a) (w 0x19c425d491b99ce 0xc040d984cd0977 0x157c32b8b231226 0x133621e84990656))))) (q (q (q (q (w 0x1aca338c2a70d3d 0x13f43544dc19ab2 0x7dc61682aa9b87 0x13f4371867f09ea) (w 0x111c372856109f6 0xd2468c82d28557 0x15241f28439024e 0x365436742d3877e)) (q (w 0x27d233fc1270282 0x3564359867f0816 0x1a7416982a70d9a 0x158415588790be2) (w 0x3702155c6e70dca 0xa9c5c986cd03c2 0x1fc11080a308ea 0x1f8c122852b05a6))) (q (q (w 0x17342ef86930d3a 0x15842d888790bf6 0xafc61686cf02ba 0x1b9415e86d10dce) (w 0xdac10a8aec85a7 0x35643b686a4842b 0x15fc36681d9054a 0x11cc23a807f01f6)) (q (w 0x177c10587e3048a 0x1b642d888790d56 0xafc61686cf042a 0x13ec27e85030dc6) (w 0x15841df815d05a6 0x123c13886e50dce 0x1b7415582bd0da2 0x82e5f681d481f7)))) (q (q (q (w 0x1b8c10ac34314d9 0xb4e1a180f28557 0x99421e84b70a8d 0x7ac41b83ed0d3a) (w 0x1a7c35288f103ce 0xd4c36c84fd10f2 0x25041af86e30d66 0xd0c10a81270692)) (q (w 0x1b4c14b82d30872 0xefc372856101f6 0x3ee36e86e70996 0x261c0f3c3cb066d) (w 0x1b340a086cf0096 0x1b7a169c12707e2 0x212c18283cb893e 0x186c42182d3079e))) (q (q (w 0x16c42af87a70f7e 0x1acc1a986d9124e 0x6041af83790892 0x10e410a83491282) (w 0x1b5407d86e7077e 0x49c2fd891681f7 0x3ee07980fa85a7 0x3ea1f6c8251115)) (q (w 0xfc433840fb8686 0x1e9e37186e50dce 0x1acc3d3867f0d99 0x1b9437385610692) (w 0x23c65088ae88f4f 0xf9420586710d99 0x1b8c37287a713ea 0xa9c35146718dce))))))) (q (q (q (q (w 0x1b3a169c3f105a6 0xb4c36681411272 0x10e437383490d66 0x243c0c0809b077e) (w 0x282455e825b09f6 0x3ec3388c4912b6 0x213c69a42d3877e 0xd7c1d5893d0ce3)) (q (w 0xefc16986d907fa 0xe4c47886d885a7 0x15862b086d50dbe 0x23f446c8d3915d9) (w 0x15842228aa5036e 0x1b941d583a905ba 0xd0c169898d06c2 0x3ee1df86e701f6))) (q (q (w 0x85a0dbc3ff1b5d 0xeac6a7808d04a6 0x6dc67183611516 0x6de1df80fb042a) (w 0x1b3436982b30ab1 0x299c06580d70952 0x1b7c21e830b08ca 0x203c09386d9135a)) (q (w 0x1b740db84490dc6 0xd2435986cf0096 0x3ec20483430daa 0xd7c2c34215877e) (w 0x1b3c025821505a7 0xd0c36a880f024e 0xefc07d83490d66 0xefc1a18cf08097)))) (q (q (w 0xefc1a18940842b 0x124c0d784ba88cb 0x212c33482e107de 0x10f424c855f11e2) (w 0x1b7c23283530616 0x60410a86d9135a 0x1b5402588490d9a 0x132c36e84490686)) (q (w 0x1b8c1df80fb0a7a 0x35f4368404b836e 0x11a404d80b502a6 0x16c416e85df075e) (w 0x60424788f10896 0x42b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(17,15637487750),(26,8671005666816961405067),(27,9150620989088540393569),(29,1035945575932190859),(30,9335043406478376927403),(33,6494033124651959435403),(34,626470204061668936626499461265),(37,132506588029143),(46,23575160368203281872273414),(53,1094496220117393614),(56,65590129379347033610133647),(58,8117414166479464726673),(59,139104932921528),(69,120960977133715),(74,1089987120515678387),(86,3173083187703512645638),(94,117659959279767),(96,13577312604388663763017),(99,1841989291971141638),(114,4612194984015327363104),(115,1094495670428213395),(116,707150362641645626),(119,15703957547),(121,126458670014670),(125,138554640179415),(128,8117283551094550700171),(132,4722776342873476685838),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,1288046537603203086),(141,1966129),(142,1121529912375304378),(144,1139531115805270173),(145,1032515439619671655611281924127),(148,68723436552224),(152,1008893188419747873),(155,927843788423381007),(164,222104838832168),(178,69823804974949733793865862),(179,76171071432868347151483015),(181,1040455772025569414),(184,1612345298024603689),(185,891425031574052344718489616454),(189,76171514199766513923932342),(192,129),(193,1121515066820534441),(194,1121523865061081225),(196,138554573168781),(206,1085496717980688557),(207,12765561280206010277919),(208,1058470170803527819),(211,183623744012302),(219,133606837854423),(222,1094503917571096749),(224,623988277582909994478114914452),(242,1360149212691685393),(243,12322843926036406820878),(250,16107610289),(261,14943222809884497272850),(262,133605830877365),(264,1896141890718720050),(266,5030636814508064433737985101094991),(275,1012673642373863717013515730976),(282,136904768463029),(293,73446855664506345344983054),(294,9187573055923731357912),(308,4427475312559356477480),(309,9187573055923462529205),(310,9150287688078612226075),(321,94909975088665088936460314),(324,1121529913650405583),(333,11585118260682304167978),(340,37478951172067865624117276),(341,8892366595151854493810),(343,1080990366620844071),(358,3506304),(361,76472638732846932825464846),(363,2176963526717664985094),(365,27179712584),(381,1035928528602734689),(394,9187573050424897978567),(407,594280738806936855076787576874),(409,7018560560291902968517781446934547),(410,183623744045126),(411,183623744045070),(412,9298276038911934242894),(413,1504245711217672206),(415,8523413693780991590534),(421,123709554925713),(450,15033565217),(454,792356587177355434948380983328),(457,1094503367412768974),(459,1360145915297710094),(461,1540279456911474758),(462,1540279456911474710),(463,1540279456911376406),(464,1540278906820018198),(465,1117015863494377505),(470,972895727079022663),(478,540480889323880520),(485,129757540335722),(487,1558296054712647754),(488,1558296054712647706),(489,1558296054712582170),(490,1558295504352788506),(492,117659959222411),(494,8117553796212875042955),(502,716142716408692750),(506,1837521980522823709),(508,4575211414528438370332),(520,1008919576698273825),(521,576514084724539421),(522,120410416308363),(523,66526963793952),(524,38689205310367193228328982),(525,12618090910408166268950),(526,579423645832091459789945266202),(527,1008919576832491553),(528,1504258906229694478),(529,123623216985036756824997898),(530,1139544312092827855),(533,1585337444088905816),(534,106390195037559124419862560),(535,1585337444088905760),(536,1585337444088872992),(538,1053965468711075873),(539,15033679905),(571,7626495532557135621407211530911784),(579,1139547611097399374),(581,9335169526511208628397),(584,63145347830456800377835441619514777626),(588,576519582752784426),(601,1035927979517337616),(603,33853944816841031007174696),(610,626472622208523650349258932396),(611,623997044398305785206686531760),(614,2596455473157795774643870345019430),(630,576511335945879578),(631,1121529912039489715),(632,1121528813870096557),(642,4427745561526441287729),(643,7627107077052457967525339045756980),(644,2914918847612801204238),(647,136905506963637),(649,9335146996967327236264),(654,139102986404021),(655,9150688575525389566132),(658,37783396411922744837668895),(659,111225787635561994752950329),(669,542281210535329703903845670926),(674,139104396075196),(679,70376328331312),(680,576527280341000224),(685,136903090692231),(686,1008926173902356513),(687,3473536),(689,508966138030817312),(690,563003285641101341),(691,68726725247035),(692,544997684231733304),(694,9335043359741414146080),(695,62128917250080),(696,1441220607818858525),(698,213856219643910),(699,5111781306086415294320222111416352),(700,30829600828698431701794826),(701,218254266155014),(702,213308745809960),(703,34456525915544702910005266),(704,222652312666118),(705,224851335921670),(706,224853617901608),(708,3449143),(709,37783174879837282938126358),(710,576478346570022926),(711,3547451),(712,1058470171944542378),(713,23575160390722379587903498),(714,3186967),(715,9335174030110903435433),(716,3186971),(717,3318043),(718,576527280542253112),(719,3383583),(723,3514655),(724,38687692479194765440761870),(725,3318049),(726,2535578531972398459317549885915176),(727,343043510197258061073494111458076421177376),(728,3539072),(729,26038861896),(730,3187043),(731,576517380843585550),(732,30829600882747125929402374),(733,911200342474988358849300062256),(735,3186987),(738,3350827),(739,623992510225402357358705999968),(740,940909693458729988909940834361),(741,1414190210337841178),(742,3547439),(743,3186995),(744,104576031409769848825667615),(746,3350835),(747,8965694149300729634845),(748,1117021357562339383),(749,16926990841650492131688462),(751,3547447),(752,8633787858466026315806),(753,3383611),(754,3416379),(755,70372502667296),(756,129359785335496606721720335),(757,1612345298024710199),(758,37478951172067315868303388),(759,1441220604195176496),(765,3547457),(766,576491542320398358),(767,23824269384),(768,12987016787981905813536),(769,1040449725516931207),(770,1134960438518480927),(771,27381039176),(772,3187015),(773,3318087),(775,22213656648),(777,3318091),(779,38689795678260987381022734),(780,1139543211641249949),(781,3481935),(782,3514703),(784,3187027),(785,3318099),(786,186368428949510),(787,3383639),(788,3449175),(789,1139534415279661201),(790,3514711),(791,26296202859679909463449626),(792,3383643),(793,7018293135022669957784852675117087),(794,3514715),(795,3579082729847909646368),(797,911161350079068966706804924488),(798,10551929453568162258970),(801,4442347877523953975019148354519062),(802,4169450602750603288608),(803,2176950011520534855686),(805,8892389117548709028058),(806,1090000867430719627),(809,62478827583198944797349875342035583006),(810,3449191),(811,3481959),(812,139104932790441),(814,33853797224871843798065196),(817,1585329197751664672),(818,3416427),(819,1288047087694594065),(820,3481963),(821,1139547610761887932),(823,1666456664482406450),(824,990912328638849158),(826,563003285842886688),(828,13651540942794041221170),(829,8264979077780931534899),(830,139104060407989),(831,1013398437381537809),(833,8486466158039661658246),(834,16643465271),(835,747786514375157185347024453646),(836,139104932815036),(840,4722762847470307696671),(842,4464634540575601393696),(843,1040449725315760270),(844,74962256262186366174445600),(845,1824024375511933004),(847,563016481593065532),(848,563016481593196636),(850,70372771102752),(851,3383667),(852,563013732679901244),(853,3440768),(854,4722848424660730306639),(855,38689869442725882091987023),(856,11806492700365767835677),(867,1080950781652107279),(907,9150593984536427307062),(916,8265105217604838694970),(929,563016481593032760),(932,1292566082363932698),(933,9150666047630171045977),(934,1139534415279677585),(935,9298167937122211668057),(945,1932092074401251350),(950,9663946783),(958,576514084792107040),(959,8486322015906839584791),(961,1504255607157899334),(962,3948013107173992423450),(963,2629919),(964,9150621011627119288416),(965,1035930179346415677),(966,10551947470165694996502),(967,708176663915671796788658708502),(968,10551803340134145040406),(969,3449209),(970,3088705),(971,10604478497),(972,8264979067335235330075),(973,1094503917638443206),(974,3383599),(975,193520556769311),(976,13872496542763753201752),(977,83022926962826),(978,38689205292352794718846998),(980,3088695),(981,576493191252230170),(982,103375628089504463544049734),(983,8707921659766498492554),(984,14563418144),(985,4722884455657577693222),(986,544999334170386520),(987,1058466873409683663),(988,9150679567226556440774),(989,111834973357709642949214290),(990,66528037625904),(991,3547423),(992,129758144512043),(993,4575283480919710171180),(994,37480722275684918531293224),(995,1360143716006101034),(996,175929444204576),(997,576478346570055702),(998,1771076599854733115406),(999,1080949679992578107),(1000,10551947470165694996494),(1001,8043708259925788049435),(1002,1360145915297792014),(1003,123155906691105),(1004,133605830647955),(1005,70372502536209),(1006,139102986379445),(1007,1080964524003958881),(1008,34456378341592113233592338),(1009,1396182408629731366),(1010,68727060914224),(1011,837771247731761298),(1012,139104596893867),(1013,2629947),(1014,220455571390504),(1015,1013430877135569050),(1016,1139547611231568050),(1017,4612172460517417549853),(1018,3514721),(1019,2892097),(1020,4612122917622981722144),(1021,103367400792108542871592982),(1022,1504253408134668358),(1023,120407060603014),(1024,1589821252104241226),(1025,616566985867709923647262515232),(1026,2580767),(1027,139104060055725),(1028,616566985867709923647262523424),(1029,4026990624),(1030,342313157588779048),(1031,139103322177696),(1032,1094502817254269082),(1033,3481903),(1034,508937546768842766),(1035,129204025663563),(1036,120410617757789),(1037,309521584070576447957808676896),(1038,708169410360627974136431861792),(1039,1292563332980850710),(1040,1292581477406097430),(1041,2547999),(1042,576517380843634702),(1043,9335174030109896728734),(1044,3416445),(1045,1117015865104793657),(1046,202318730371176),(1047,1139547611231617208),(1048,3800263490556664102922),(1049,68723436568618),(1050,4722875449005192904736),(1051,576524531696156754),(1052,1139547611231699122),(1053,1441220604194979857),(1054,1094504467595583658),(1055,4722636725238116909070),(1056,1346604327673872390),(1057,3416411),(1058,1139547611231748312),(1059,23879015370781403396653070),(1060,1139534415279677597),(1061,4722848418613416312911),(1062,96722330548270654896406560),(1063,120960977617035),(1064,86446239720617418101612566),(1065,13208413754460270542886),(1066,8634112177563386011744),(1067,118761685704851),(1068,8486340030308973068315),(1069,3481969),(1070,34456525938062699905761286),(1071,1135030266030686301),(1072,9335174031210683383981),(1073,1022612225890252600466699935773),(1074,9262120979),(1075,3449203),(1076,9298244509318241452204),(1077,1035947773277192231),(1078,1035951071812124711),(1079,576493741612089370),(1080,576527279736946744),(1081,716155363141926998),(1082,118208171532426),(1083,576524531696025650),(1084,3383424),(1085,342313155306799110),(1086,1918659564040838266886),(1087,3947837442596651810822),(1088,6862832853051513225232),(1089,38687840102695747849551898),(1090,1117021362931564587),(1091,3416435),(1092,164380478373928),(1093,1302582),(1094,8966176086696251818199),(1095,129207784136843),(1096,1058466322848465038),(1097,1139543212648317098),(1098,139104597278781),(1099,175925887369248),(1100,1139544862318485724),(1101,66524144861216),(1102,111830102944390724457275474),(1103,139102919475402),(1104,139100906021032),(1105,11585073225236054728730),(1106,13355929156955451023419),(1107,851282596369686674),(1108,139102986403949),(1109,139102985756733),(1110,576519580202524722),(1111,16980476092),(1112,66526963761184),(1113,1139547610761625714),(1114,1058466323049865370),(1115,1288072926217846806),(1116,16107307057),(1117,14020088508102268911676),(1118,123155906789409),(1119,8486470663288824971398),(1120,7969961798984629567622),(1121,1441222257086529592),(1122,1094495120404332698),(1123,1657393389933256752),(1124,121510464995478),(1125,127008023109782),(1126,968389382498607239),(1127,264950301456979708518854885394),(1128,4722852930459380867114),(1129,68727060520992),(1130,1396182411850997810),(1131,101711335620639),(1132,1013430876934234263),(1133,12987070831177367224352),(1134,1121530463943147702),(1135,1121530463741853912),(1136,75264635322574959376261330),(1137,1139544312495554785),(1138,1139544862251368668),(1139,24698028140),(1140,17833685210871661313736710),(1141,123709487841430),(1142,38690238179429178918912031),(1143,136905573728361),(1144,576519582283063366),(1145,16980476121),(1146,4722884455657577725994),(1147,15435489319),(1148,963886330949066886),(1149,1094495120471548054),(1150,16309305565),(1151,133605831172250),(1152,136905573990569),(1153,819734300642762767),(1154,118209782145162),(1155,1058469622188753103),(1156,563003285909995552),(1157,563003285842837578),(1158,3357663247022218690566),(1160,1053963273782313166),(1161,70371965747238),(1162,9335174031209676570792),(1163,1441220603993653277),(1164,1080987620124246173),(1165,503678055741790088286143465109240276279323),(1166,16309264562),(1167,316941969902793790093026131999),(1168,86871888756769),(1169,1040449725517127830),(1170,32039965665507386935296006),(1172,1085494518957400233),(1173,16309305522),(1174,576514084724908064),(1175,1058470170803519626),(1176,6510280736),(1177,70376327938080),(1178,9298253519816232853706),(1179,576493741612023834),(1180,576491540709556241),(1181,1058459725509836934),(1182,118761685926023),(1183,576490992228941846),(1184,1035946675981140174),(1185,53330273763357),(1186,1842020078430904330),(1187,136901614297260),(1188,13208413754460270772294),(1189,1121523865061081256),(1190,9187577560622870356153),(1191,1121523315976364201),(1192,1121529913046130869),(1193,981902380337029319),(1194,8966176093294126874830),(1195,1044962122311319758),(1196,1040455772629557383),(1197,1121530463808970968),(1198,1139547611231781084),(1199,11585037213481465954335),(1200,70375254491168),(1201,1121529911972389045),(1202,562999985160060959),(1203,66528037232672),(1204,1630361895557636173),(1205,7583793184),(1206,27506272503543844001349638),(1207,119860593516679),(1208,11437373169657520209951),(1209,139104530301147),(1210,1062978719844090062),(1211,1053928081825472543),(1212,139104530301153),(1213,626472924513770032253898473670),(1214,132503232192657),(1215,132506990280809),(1216,4722884429816101527578),(1217,98416425255046),(1218,1040450275608510671),(1220,708172432675303145588157923360),(1221,224858516987944),(1222,1121529914053157080),(1223,4612194982363845230624),(1224,544988887332937757),(1225,4206335084793312657414),(1226,1139544312495554780),(1227,3173083196499941277706),(1228,510087517066062512720043040790),(1229,86446239810705903323439126),(1230,198465338834984),(1231,1121529914053157089),(1232,901317066687058524539715936288),(1233,37783211944482009621430304),(1234,940873120095320660024565923891),(1235,139102919295130),(1236,1135039063265132746),(1237,3357699278018462670866),(1238,9335137998015014060238),(1239,4132561623149540081713),(1240,972895731106144394),(1241,9298240006267967348906),(1242,1117024661265186913),(1243,1139547611231650008),(1244,30830486416546749686562822),(1245,1139547611030438108),(1246,34456525915544702910005271),(1247,9298240006267967594703),(1248,10552235715936553009183),(1249,9187564043226314358990),(1250,118761685434451),(1251,1035941176207327271),(1252,7383693401798483610300883088785451),(1253,25994783138088232987738118),(1254,37480832969660159670714408),(1255,1094504467595583690),(1256,139104530219223),(1257,1044962120432017577),(1258,1139544311555645621),(1259,4722776342873476685846),(1260,1288072926284996630),(1261,116008611299462),(1262,986374640459923590),(1263,716152614832693386),(1264,136905372786872),(1265,8966176086146227085451),(1266,134702188298408),(1267,1040450275608019079),(1268,53330340937759),(1269,34456636623030742931537938),(1270,11806479223655571611689),(1271,4722776328030002585614),(1272,9335174031209408135340),(1273,4612231016110881308731),(1274,123709823836320),(1275,118761684885527),(1276,1666466566462398514),(1277,1504261105521385486),(1278,1040450275608092807),(1279,9335174029561348718773),(1280,4722830402015615115286),(1281,1044962122311057576),(1282,136901546647641),(1283,12618090908207934595091),(1284,1121528813870358744),(1285,59822521210098784730594229708680224808),(1286,1441220604195176480),(1287,1441220604195110944),(1289,1139547610493149365),(1290,1139547609687875765),(1291,432),(1292,108208048433055081739894822),(1293,616566986089566322167060824244),(1294,21269818298956882983922769333749760018),(1295,1139539913106366621),(1296,139100905865373),(1297,1094498968963309715),(1298,1292580927314640918),(1299,139104597278893),(1300,9150593984536695742522),(1301,1121529911972421813),(1302,1139544862318100653),(1303,819742003734659211),(1304,1044962122311327951),(1305,129207314882767),(1306,1139547611030405336),(1307,1058459725174284427),(1308,113809252556943),(1309,134705946779855),(1310,139104932954331),(1311,120410080518298),(1312,13651153627726985224245),(1313,14020088512500852293692),(1314,123617387985095180325027872),(1315,13208413748962376736809),(1316,10551929453568162258958),(1317,34456489031063754745643026),(1318,136905506963666),(1319,136905506963671),(1320,8486340029207381065789),(1321,139104396075225),(1322,15052930516600733884422),(1323,13355924648406880313355),(1324,1044962121035997319),(1325,15089846496904746254342),(1326,1121530463137489065),(1327,1441220608355901472),(1328,5903674262249538740366),(1329,1139547609419407541),(1330,1139547611298889960),(1332,1053962165612404779),(1333,136904298946720),(1335,116009685147786),(1336,972895730905047175),(1337,32038674276311596202786826),(1338,1094503917571096746),(1339,118211392749703),(1340,1823996883291488266),(1341,1842004685268148230),(1342,28723388447),(1343,14020966716625668972576),(1344,26038665265),(1345,1824007878944710662),(1346,27112407089),(1347,16309305561),(1348,133606435250393),(1349,139102986346675),(1350,32039412254177976394047494),(1351,120960977551507),(1352,837756402579759239),(1353,4722636716441554075665),(1354,10551947455322220896270),(1355,139102919475354),(1356,136904768725208),(1357,1121523865061097589),(1358,269898132273184108093777444874),(1359,986406529988247702),(1360,139104530161818),(1361,14698496154),(1362,133605831139514),(1363,8966135548799832473746),(1364,1058470170803470504),(1365,114852675792886373519155245),(1366,1094498968963571890),(1367,73450582456316567458594962),(1368,15975456854975201927182),(1369,1085490669390921744),(1370,215419400520867039493761458186),(1371,1837521980254511180),(1372,2176950014819271065606),(1373,1040455773166624934),(1374,1121528813870317779),(1375,11437499272096421175334),(1376,1121528813870399654),(1377,136904298954912),(1378,1121524965713928361),(1379,8634058074443668545626),(1380,916146356987535491015058538524),(1381,113260302041103),(1382,576504185160458262),(1383,12617969311018801094687),(1384,7600896314770914394139),(1385,8855274911783164182555),(1386,8264843959344266731547),(1387,1085496717980573866),(1388,1657386792527921249),(1389,120406858768467),(1390,164378196393990),(1391,1094503917571063974),(1392,1094503917638443174),(1393,1139539913509134509),(1394,68725986557981),(1395,1139543212648366256),(1397,8634112154473641828406),(1399,9150666051479267893455),(1400,1058466873409249419),(1401,4026925088),(1402,13577348635934797389872),(1403,1657391190910009447),(1404,179773641162792),(1405,1121528814205984944),(1406,66499000698567076326113426),(1407,32438814482449),(1408,1139544862318485692),(1409,24696987756),(1410,1139544860908757149),(1411,1630362445917470779),(1412,9298140884736309698590),(1413,1837536825540755508),(1414,8560329700476840362167),(1415,136354474958935),(1416,136354475982937),(1417,1058470171944542394),(1418,132506251935759),(1419,138550948626493),(1420,12281397278),(1421,1013430323420307610),(1422,927841589400092687),(1423,1080994217462300853),(1424,16980320444),(1425,13208386729564038815782),(1426,129207314800794),(1427,13208337187767973437495),(1428,282266651374322594358569009170),(1429,9150666051479267508390),(1430,9298276032309361516649),(1431,1823999081979174918),(1432,1062978719843827884),(1433,36271648864101102483046444),(1434,9298240006267967209642),(1435,9150639029324163661929),(1436,9335151500564874297500),(1437,73450914551752541345202310),(1438,8671005660219421343883),(1439,13355924648408021327914),(1440,134704671678614),(1441,9335169527061702738093),(1442,963879732268687506),(1443,136347831410803),(1444,9150404784419448447030),(1445,10604380193),(1446,15200626076826045120544),(1447,1139531115805499549),(1448,16711835832),(1449,9335169527061367193780),(1450,1044962121572728967),(1451,136905574031544),(1452,139104932831416),(1453,120410617364555),(1454,183623744012319),(1455,111833718681875605451677746),(1456,8486430102296889712670),(1457,12987084341976249245728),(1458,11437499272096421175318),(1459,4722776353871411855374),(1460,8043618172539943247899),(1461,10551803340134145040398),(1462,38689205292352794718846990),(1463,3062501829391696347142),(1464,9187564043226314096808),(1465,1139547611231748280),(1466,8265123242997524987979),(1467,1360118426768850985),(1468,117659959279639),(1469,1053944579600334891),(1470,8523382168583599734931),(1471,1139547611097522392),(1472,1139547611231617193),(1473,9187564045425672847533),(1474,819742001720664094),(1475,3948013091777675517969),(1476,9663930383),(1477,1117019163639873575),(1478,1094495120403939478),(1479,747746613439941906456316837930),(1480,11437373169657520111647),(1481,747734221765796387574675292166),(1482,175929444237344),(1483,11437373171306787553299),(1484,1819518574713471015),(1485,1008919576832638991),(1486,130870942605509095613153294),(1487,11806492700365767827485),(1488,96723363782084074471358512),(1489,131953811923116),(1490,13356005721448725102651),(1491,10551974491763392094230),(1492,66526963794007),(1493,91284894117785883143143462),(1494,12987052816778052313120),(1495,1837537373954220104),(1496,1824026575072108616),(1497,576477796478664718),(1498,1139534413400637597),(1499,1914089222441812010),(1500,20771641892937597656682705808196436000),(1501,1751932692720738310),(1502,1121530463808970936),(1503,416),(1504,1751930493697449994),(1505,76473450479741741410156716),(1506,576519580135342106),(1507,1139543212648267893),(1508,1139543211641364653),(1509,1139547611231649980),(1510,13872496542763753201720),(1511,1099011915513651410),(1512,1121528813869506649),(1513,1751932693525970950),(1514,891425031574052344718489354278),(1515,1396182408629731369),(1516,8634067138824708964486),(1517,767614100285683726121861111835),(1518,16624648679264642234662918),(1519,2029376059480547147786),(1520,16624648679265192862998538),(1521,17833574498879822037737478),(1522,517286689366230118061172669833153459150879),(1523,921139219441970303187357696050),(1524,61479310120983581885907971940762877992),(1525,8195009592078595304595239553302568),(1526,222653185146895),(1527,14316033520725496619046),(1528,950361788171845811),(1529,139104529907869),(1530,1657395039200321581),(1531,1918659564041710747663),(1532,1058470171944542347),(1533,215417284494804797527227973638),(1534,1414189110893436978),(1535,6368958884011645846577117779017768),(1536,307045703770685282121968681004),(1537,76473745650164369345388712),(1538,13429788193594314154028),(1539,15053101672080754696236),(1540,4125806661722910735585412702219999988033052682),(1541,8634058125027579117706),(1542,7261399777570449922909246547361830),(1543,33853944816841031007215656),(1544,33853944816850376856051752),(1545,4722884447410435317786),(1546,10551947481162623221791),(1547,234214120738668559),(1548,1116992773615460380),(1549,9298276025712023183453),(1550,1441218404903288849),(1551,27504981055796855435386886),(1552,127558851551271),(1553,12765664862997775466522),(1554,183632065585222),(1555,13208332681419566997559),(1556,1196798353319429846262175928238086),(1557,1824007878944710671),(1558,16644489273),(1559,86867257516055),(1560,1292603468309823520),(1561,1139547609688113333),(1562,1116994974383554617),(1563,96723215973965199523151904),(1564,202318730371180),(1565,9298140877039728304144),(1566,200662080110598),(1567,9150638968851158327395),(1568,32038674240282247750041606),(1569,8855419042361449373723),(1570,8043708243427744768027),(1571,2515296122368783587787465577086982),(1572,1121528813870317752),(1573,33853944816850376856010792),(1574,12027736552154121953286),(1575,75264635367604908268863694),(1576,4612122918723365871656),(1577,8043618185727237677083),(1578,139104932864184),(1579,4722884429266077171738),(1580,2029376062228789387274),(1581,9335174031210683146397),(1582,166033839439910),(1583,37781108803955435071840278),(1584,1139547611097555022),(1585,13872496536165609562167),(1586,846853145309220564801958363154),(1587,1139539913509404845),(1588,1117005969499996217),(1589,1139540462795194525),(1590,792375319070627035314632597536),(1591,111829881506892948957519927),(1592,9298244509318241558704),(1593,75264635376617605148655798),(1594,1824007880823758854),(1595,76473708765689471985008826),(1596,12765628834200420605963),(1597,13208386729564038815799),(1598,7626800101776549144912080545464376),(1599,777502516148493539412584661112),(1600,1080992565912535083),(1601,708177872841491411418101317646),(1602,1139543212648259791),(1603,1094495670428688586),(1604,1139547611298496696),(1605,10603995169),(1606,9335137998015349202993),(1607,9298086840441269624910),(1608,13824679951),(1609,846764701413228684),(1610,1139547611231699128),(1611,11621840609843316252698),(1612,9335137998015013822650),(1613,9298140900131283918875),(1614,1058470167649075334),(1615,1135035761441079339),(1616,11584825526706189361181),(1617,1040450275608486038),(1618,1504245711217672223),(1619,9335137998015014060177),(1620,16443433110),(1621,1819516375354712104),(1622,26296055236182226260647951),(1623,168777115385871),(1624,119860593516691),(1625,136905573949624),(1626,896339318646771018263444283420),(1627,53198934889708114599313542),(1628,542264285573855104046893105174),(1629,138546586230899),(1630,85765866643483),(1631,202318529044587),(1632,139104932864160),(1633,716158662482206859),(1634,8486484144393913065499),(1635,1139547610359275727),(1636,9150566911255912357917),(1637,981871590654828571),(1638,131951998935070),(1639,916146359274931756155043266610),(1640,428),(1641,1058466873409659027),(1642,120410416062603),(1643,138554572242993),(1644,8486430074260350001227),(1645,4722776351119813894163),(1646,851282596570955932),(1647,120411020517526),(1648,131955220398129),(1649,139104530129074),(1650,9298167939323516395550),(1651,1139531116342124698),(1652,1035914782559707169),(1653,1035914782559559695),(1654,11544100917),(1655,9335169515515353694236),(1657,73148683042801838890008711),(1658,118211393020039),(1659,1053963273782354126),(1660,1139514622124212257),(1661,9187573055373639950551),(1662,133605764030614),(1663,73148535450834849361936523),(1664,9335137989768207081678),(1665,1040453024454729935),(1666,1094501717541314767),(1667,67705675646060057011109910),(1668,708177871660773688811612012558),(1669,12214804537),(1670,10470162465),(1671,11437526324480443850790),(1672,1094503367077224654),(1673,136904298463389),(1674,136904298438801),(1675,316950432567998533234344591391),(1676,1179697),(1677,777497073694674804765800972314),(1678,10552240204141474078734),(1679,9187564043226314375350),(1680,1540347076943732806),(1681,15032655903),(1682,175937967030304),(1683,32340684329751772506767375),(1684,139102919516314),(1685,134705275699360),(1686,1080992565912018987),(1687,76472823218374094898806817),(1688,1139547611231699154),(1689,1053963273782313099),(1691,76170591758938248661172254),(1692,1094498968694907027),(1693,1116992773749678110),(1694,1117024661197946937),(1695,1932061834408574990),(1696,1139547611231649965),(1697,11806479223651947700256),(1698,183632266838030),(1699,9298140911124588765262),(1700,1080977170870697999),(1701,1139544311152943261),(1702,12618036865563303231567),(1704,119856431841329),(1705,123157584412705),(1706,1013430325232271517),(1707,1139544862318485723),(1708,123709487816849),(1709,136905372786909),(1710,1139545412007174317),(1711,927827290380279867),(1712,576519580202524698),(1713,183631797149727),(1714,1080950782457413665),(1715,576510784042254365),(1716,4722830397065933545483),(1717,1094503917570711699),(1718,4722929491650898485296),(1719,4722929465262350925866),(1720,15033663521),(1721,8634112156672665083962),(1722,576527279267176480),(1723,11142315362309506523184),(1724,15053083657681976754216),(1725,1932087675817869326),(1727,1013431426891366433),(1728,15101190193),(1729,108203325485551235583762487),(1730,1139547611231658168),(1731,563016480385097815),(1732,73450914497705496183816327),(1733,104576326557677776622018591),(1734,1950129009543340049),(1735,97315369451552),(1736,1080943083996512288),(1737,16106586144),(1738,70370891915281),(1739,9298240000211928178720),(1740,9298240000217968279584),(1741,138546048884768),(1742,7708107969703015840642138135560248),(1743,16106618912),(1744,4929197530297747504654025319661702),(1745,37782289436121743336136726),(1746,136904298446881),(1747,1134986279256317967),(1748,69521278119894782356971552),(1749,132505043140640),(1750,1121529914053157079),(1751,1094501717876883671),(1752,1121529913314828494),(1753,1117021358837923953),(1754,12322843926036675682374),(1755,9187564043226314449110),(1756,2176968032515577339926),(1757,1013430327178428573),(1758,10551947470165627813902),(1759,76171514199764861837590708),(1761,4612231017211802509372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536742,get4 s2536742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c44c811f1951 0x19fc0a3411f842a 0x203c2048b7f023e 0xd0c36a81b701f6) (w 0x1bc0c083bf0096 0x34a442789b08097 0x3ec1df83ff06be 0x1acc02586d881f7)) (q (w 0x1aca025c0fb0692 0x21243a686cd15fe 0xefc46981e30dce 0xafc369804b0dc2) (w 0x47e41e86e281f7 0x6de68183fd00d5 0x1b743de8cfb0dc9 0x12c37083bf036e))) (q (q (w 0x96c29c8c2c836f 0x8042a785fd08d6 0x23640f181b70dc6 0x3ec09381250136) (w 0x60402586e1077e 0x3ee36882bf0da6 0x1acc3a685d70dcd 0x1b8c0f1818115fe)) (q (w 0x1b6436682951302 0x3ec06180f101c2 0xafc36981810da2 0xb041df804b0dc2) (w 0x74c61081a681f7 0x153c409861b08d6 0x1b4441286dd0abe 0x1a436a88b90582)))) (q (q (q (w 0x1b8407d804700be 0x2e7207dc1810096 0x1b742d889fd10ca 0xefc4458181104a) (w 0x11c07d82bf0da6 0x50457f86cc836f 0x1b840f781b7024a 0x3ec43a86d30096)) (q (w 0x78c0db4215857e 0x8543598143024a 0x3ec43a804b0dc2 0x21d40a188ea836f) (w 0x1341f6421581f6 0x27f417986dd0daa 0xebc1d580930016 0x3ec0c083bf10ea))) (q (q (w 0x85435981ef036e 0x1b9a026c04b0dc2 0xb142dd4093852e 0x12c6cf40fb851e) (w 0x35646c686b2836f 0x1b3c0db82950d9a 0x8560c085b1009a 0x1e5c170c40d0871)) (q (w 0xefc10a83ed824e 0x4bc0944215809a 0x1e5c0db43ef83de 0xa5c1f786b31ab2) (w 0x12c37082150dce 0x2b20dbc04d0d9e 0xb2c26a4215840a 0x6dc36943ef8a56))))) (q (q (q (q (w 0xa5c2e48a0c836f 0x12ee2f88b9488cb 0x1b84205879712d5 0x1b3229cc04d0096) (w 0x1b9c29c82a70816 0xb4c36c42a78812 0xde447242d393de 0x1b3402d82d28a73)) (q (w 0x6041a2862b0daa 0x1341df83ed0d9e 0x134c6c6868085a7 0xacc454456183de) (w 0x10e435981470ac2 0x1b3c0c082d307da 0x1b840db82a7009a 0x1b320a3c3bf0096))) (q (q (w 0x36543598d590ae2 0x1b3c0c085b10bf6 0x1b9c02586e1009a 0xefc21c8127028e) (w 0x2b7c371404b854e 0xed44b68334809b 0xb9450083a1028f 0x6de166862d0c3a)) (q (w 0x1b94240882d0dc1 0xa9e233846b18c6 0x6dc33b86930dba 0x15cc15342d390f2) (w 0x10a41c883d0854f 0x24dc16489128ac3 0x16417381a68ae3 0xed421483cf121a)))) (q (q (q (w 0x161e1f385b28853 0x10a41d0807d0ac1 0x6da2b0c2e51a9a 0x15841c8842100b2) (w 0xb3430e862d0c6a 0x15866da842a836f 0x18741728cd10fea 0x16ee36d857319a2)) (q (w 0x2cc1d882dd0ac1 0x21c2ba45c986a6 0x35a4122824717de 0x1b4c368809b02ba) (w 0xd4c15f82c1117e 0x177c2e6844d0662 0x1b6c2b98c8b0b62 0x18742dd86d70b92))) (q (q (w 0x15cc6458cd10fea 0xba40d345bb8db6 0x334430e85bb00b2 0x6dc4a086d68b77) (w 0x15cc22685bb0766 0x6de19883530db6 0x16ee0aa829311d1 0x62c2b889370f56)) (q (w 0xc141e68059007e 0x334430e8335034e 0x1b4c2b982dd004a 0x38416086d1057e) (w 0x10436d8c8b00be 0x4022e4cd71070a 0xea42ebc37d0702 0xe146b883530b92)))))) (q (q (q (q (q (w 0x21ba2e4c6db1916 0x2e7419d82c9079a 0x80466885b10c3a 0x1b7c222892e879b) (w 0x187419d83050616 0xf34371833b99a2 0x1ec06f8125008e 0xec416e82f70016)) (q (w 0x1b4c36885c910ea 0x35c42b982bf0582 0xd4c09386db1916 0x330a1e6c1b70dba) (w 0x51c2b045c987b2 0xd54371833b00b2 0xb3430e88790c7e 0x2f4c48941478ae6))) (q (q (w 0x54c12282cb17de 0xb741738399054e 0xd5c15f86d3028e 0x177c2e681b70dba) (w 0x21e434986770b62 0x17242b986d70da2 0x1b6c6458d71079a 0xb2449b4147870a)) (q (w 0x14c0c980db173a 0x15d42c3842a81b7 0xe741cd801705be 0x187431686350852) (w 0x21e416680db0c7e 0x1b7a06dc5730b62 0x78c370854513f6 0x18742b985b1173a)))) (q (q (q (w 0x21cc0928047059a 0x49c005807b01b6 0x1b5a0dbcc8b0ae6 0x21d400f801d05a6) (w 0x3403181250136 0xb043688573036e 0x324a0dbcc8b024e 0x6de09381b70082)) (q (w 0x156425484bd11cd 0xf941ea830b0dbe 0xb3427686770c6a 0x6dc061857310f2) (w 0x13ec1008876836f 0x30b44ae85530dc6 0x78c58182cf0952 0x21e433b85b10bf6))) (q (q (w 0xde44a042d38ae6 0x154c26d848306fe 0x12f445286de85cf 0x1b840f982e70952) (w 0x19a419886d105a6 0xa3c20785730abe 0xb4e15b82b502a2 0x36c0ff80d910dd)) (q (w 0x1b442b982d30dae 0x6dc1478c8b0582 0xb040a382bf0da6 0xe1436d8c8b1ae2) (w 0x7640ee84b681b3 0x62c6b7829b03c6 0xc1c36f84a9094a 0x212c2b3858f060a))))) (q (q (q (q (w 0xfa42b985b11216 0x36437382bf0da6 0x322c16086d1028e 0x17ac36e40d98db6) (w 0x21d206dc2dd05e2 0x36c1d883a90bae 0x1b441b08aa50876 0xf2a0a3c2bf0582)) (q (w 0xcf436e8449087a 0x36e37182f101b6 0x35dc3e387c10dbd 0x232a0dbca310dba) (w 0x112c224831d10ea 0x12a406d8341036e 0x78c2a78c3908d6 0x1b440a383470dc2))) (q (q (w 0x21e433b85b10b9a 0x19c160855f0cae 0x1b9c207899480cf 0x1b7c1a386e1174a) (w 0x17206dc43b088a 0x78c62e88250326 0x116c17583470dc2 0x36c36e815d172e)) (q (w 0x1b5421d8c6f0dc6 0x195c2d885df0b9a 0x1aac433855f0cd2 0x12842548c3881b7) (w 0x31746bb818b0dbe 0x1b440ae857303c6 0x317424f80ee828f 0x118c2308153067a)))) (q (q (q (w 0x153c61c846b0952 0x1b840f181470dba 0x19c36b80db068e 0x4ec09982bf0da6) (w 0x19dc2d885cd0da2 0xb0406c86d510f2 0x15cc1c28c8b1ae2 0x14e467340678db6)) (q (w 0x132c25586e7080e 0x1b8206ccb250dbe 0x19a424b80d9068e 0x1b4c0ca83050abe) (w 0x2c9415f86df1546 0x19c36c80e30ae6 0xe1436d8c8b1ae2 0xb9415386dc81b3))) (q (q (w 0xd4c53783a105ba 0xf7a06dc09b0daa 0x1a4c31680db080a 0x15cc43c82cd0cee) (w 0x322c16086d101c6 0x2afc0e3827c81b7 0x101407340ef8402 0xb2416580ef0dc6)) (q (w 0x18c005807b173a 0x177c2c78125008e 0x38c2b985b101b6 0x49c64582c10da2) (w 0x19c36c82bf0da6 0x35c416086d70b92 0x3641c286db1916 0x4941b689de81b3))))))) (q (q (q (q (q (q (w 0x20ca06dc875153e 0x1b8c0c586e70402 0x278c18f803f080e 0x8c434414795e2) (w 0x78c02180790dc2 0x143738d6d03ae 0x1040a38d290dbe 0xafc36980db00be)) (q (w 0x19c36c80e301b2 0x322c6b882c10da2 0x1b6c09383850ae6 0x3660ca88ec80cf) (w 0x1b8a06dcaad0dc5 0x15ac21841238246 0xd0c680880e828f 0x7ec43f41b787fe))) (q (q (w 0x196c5ea42a78406 0x12c36b42d38aea 0xcee1ff83de85cf 0x1b521d4c4f90dc5) (w 0xe4c37143cb8686 0xf36474827c8727 0xd4c21d84e10751 0x138605382e68853)) (q (w 0x9fa27cc86717d1 0x1b8a14cc29903fa 0x16c6de45398fe2 0x15ae1e08a348ac3) (w 0x1a92166cd3f0599 0x60439987cf1aca 0x13b434e89a48ae7 0x16c60c0887910de)))) (q (q (q (w 0xb360c0805b0599 0x1d1c39c89650e4d 0x19a33fc2cd0b93 0x6044614427884e) (w 0x153e0c0854e8d47 0x1a96222864b12a9 0x20da3d3cb370ee5 0x1ef60c0835509fa)) (q (w 0x1f0606b829704fd 0xc3606a830d07a9 0x1cba199c0d10665 0xcda3f8c7331292) (w 0x14545e7482d9356 0xc6c20283dc8a2b 0x8040e6893e87bb 0x143a41ec18118ae))) (q (q (w 0xdac371450f888a 0x86e26e821a86d7 0x1b8a107c20f0dc5 0x13cc37144f589ea) (w 0x13de27b86e289e7 0x112a222c4450dc5 0x13ac371444b89ba 0xb560c082d489d7)) (q (w 0x862167c181059d 0x604218421989ba 0x142e28586e28863 0x14b2288c5110dc5) (w 0x604297452d8302 0x14a60c085288a5f 0x1b8a295c1810a55 0xd94371436186c2))))) (q (q (q (q (w 0xda61b486e286cb 0x1b8a1b9c4dd06e5 0xdbc371437186e2 0x134e0c084d286df) (w 0x152a267c181099d 0x604268454b8302 0x151e0c0854689a3 0x10aa217c181085d)) (q (w 0x6042a4442b8302 0x143628686e28a93 0xb42109c2130dc5 0x60426a42d18302) (w 0x16360c0858c89ab 0x19322d4c1810b51 0x2314371464d89ba 0x112626e84489097))) (q (q (w 0x1b8a3bec1810ef9 0x6042fe484f91fe 0x21964ae86e28bfb 0x1b8a3d2c1810f49) (w 0x25e4371487392c6 0x1a460c0869090eb 0x1b8a445c8e30dc5 0x274437148a5931a)) (q (w 0x1e6e3cd86e29153 0x167243cc18110f1 0x604355459d8302 0x157e0c0855e8d57) (w 0x1b8a3d5c1810f55 0x24ac37148c391fa 0x238e4b986e2918b 0x1b8a3e5c1810f95)))) (q (q (q (w 0x93437148e7949e 0x23ae4e786e2849b 0x1b8a357c1810d5d 0x2a1c37147b98f72) (w 0x23f654486e291db 0x1b8a073c0e70dc5 0x237437148ff955e 0x243e49a86e291bb)) (q (w 0x147a493caa10dc5 0x6043d9451f89ba 0x24ae4a686e28f67 0x1b8a41bc181106d) (w 0x255437148399072 0x24fe0c08960926b 0x2d0a20cc1810831 0x2a94371494989ba))) (q (q (w 0x255626e8b52929b 0x1b8a262c4dd0989 0x28ac371495d96e6 0x258e55386e292c3) (w 0x1b8a437c18110dd 0x2e3437148119022 0x25ce4ea86e292db 0x12424bcc18116cd)) (q (w 0x60445644918302 0x261e5e586e2915b 0x1b8a417c82f0dc5 0x604283495192a2) (w 0x104e0c084128a0f 0x1b8a4c6c18117e9 0x60447a499594ea 0x244e0c0891291eb)))))) (q (q (q (q (q (w 0x17a248fc181123d 0x60441245e98302 0x26960c08acc904b 0x24da496c1811259) (w 0x60449c49378302 0x20fe0c0883e9273 0x1b8a4d5c18118f9 0x6044c041bd837a)) (q (w 0x26c65e786e29303 0x21c24e7cc950dc5 0x6044cc48718302 0x1f6e0c087da9333) (w 0x1b8a4dac1811369 0x338c37149d19446 0x277e26e8c7693ab 0x190a4ebc18113ad))) (q (q (w 0x33f437146438302 0x27be26e8cf293c7 0x1b8a01bc181006d 0x1ac37147d98fb2) (w 0x16de0c085b680d7 0x1b8a508cd110dc5 0x218c3714a23990e 0x28ae62d86e290c7)) (q (w 0xcba276c18109d9 0x13bc371432f8302 0xce626e833889df 0x2ac2527c18116c5) (w 0x6046094a678302 0x179e0c085e694db 0x1a1a53ac1811739 0x34c437146878302)))) (q (q (q (w 0x211642286e2950f 0x315a544c181173d 0x60450e4a9f8302 0x1ac60c086b0943b) (w 0x1b8a550c181186d 0x6045004aa595c2 0x185e0c086169403 0x234224cc1810931)) (q (w 0x60435648d18302 0x10b60c0842c8d5b 0x2eca553c1811971 0x6046834aad8302) (w 0x2ac60c08d16955f 0x1b8a135c26b0dc5 0x267c37144c7898e 0x21de0c08876933f))) (q (q (w 0x2a4a566c4dd19fd 0x6045554a938302 0xc5618a86e29557 0x2db2526ca4d0dc5) (w 0x35043714adf8302 0x218643086e295c3 0x1b8a4f8c9f10dc5 0x352c371488d911a)) (q (w 0x245648a86e295d3 0x20d2576c1811acd 0x6045e248358302 0xa0e26e8282966f) (w 0x1b8a084c1810211 0x60469b4b439702 0xa2614486e296a7 0x1b8a5b1cd390dc5))))) (q (q (q (q (w 0x60461845138a26 0x92e12586e296cf 0x35a21c6c1810719 0x36bc3714b6d8302) (w 0x2e060c08d8e96e7 0x36525c6cbf30dc5 0x36143714b9d8302 0x83610686e2973f)) (q (w 0x1b8a5d2c1811ac1 0x60420e4bb39ad6 0x24ce0c08932883b 0x15425e2c1811b21) (w 0x368437145518302 0x194e0c086529797 0x1b8a5e7c1811b39 0x26dc3714bd39a0a))) (q (q (w 0x47608e86e2936f 0x363247dc8fb0dc5 0x137404a4bf38302 0x13766d686e2812b) (w 0x1b8a5facc730dc5 0x6046b64425884a 0x30866d886e29827 0x14ea618cd890dc5)) (q (w 0x60466d453b8302 0x220e0c08882986f 0x2912113c181044d 0x6046ba4a458302) (w 0x2cee59d86e29873 0x1b8a266c1810999 0x604478491d923a 0xfbe0c083ee91e3)))) (q (q (q (w 0x15c2232c18108c9 0x60406c45718302 0x60635286e281b3 0x1b8a28ac5150dc5) (w 0x6ac44b450f8a1e 0x8ec2be829304f6 0x163c2fd825f04ba 0x1a963e7873284f7)) (q (w 0x2cfa371ccc90ec9 0x13f429547cf887a 0xa7c248828098af 0x179a1f8c0cd07e2) (w 0xf044ad4491985a 0x157c21e8bb698b7 0x1d441db8758976f 0x1cc43d9872e98e7))) (q (q (w 0x31f63ea86de98ef 0x7f45fe822910ed 0x462643ca170b1e 0x11b4591481f903e) (w 0x300e0a68c029917 0x1cc43978c7b0e25 0x32e63458be6992b 0x2cda664c2010bf9)) (q (w 0x13ec2ce4cdb8402 0xdd41ed4ce389ee 0x106c31486aa99e3 0x33ee0158c2299e7) (w 0xaea67ec63f0861 0x13da67fc1bf057e 0x6fc15d4d018122 0x34160fb84f69a07)))))))) (q (q (q (q (q (q (q (w 0x10e2073c0e717b1 0x3c597440b8816 0x2f661f4893e965f 0x134a683c53f127d) (w 0x85a688c8790cee 0x345e5458557050a 0x17c2698c40315c1 0x1a141684d3590f2)) (q (w 0x238a69bca170bf6 0x8e427248e38986 0x34fe28b8a269a73 0x6dc3964d418806) (w 0x30d440581270272 0x3bc1674d4b8dda 0x177c2fd888504c2 0x285c100858f04fa))) (q (q (w 0x35044a482b1051e 0xa3c11b8d4b11c6 0x35044a482b70562 0x26043694d4b91c6) (w 0x355c1bc8a970186 0x252414782b11a96 0x19a471c8e31a82 0x289a6a0c127101e)) (q (w 0xdfe6a0837f06fa 0x35060a782b112a9 0x33026a5c4c310e9 0x103c30c4cc1824e) (w 0x353e0a58b709a9b 0x115c6acc6570abd 0x17f449f867a9ac3 0x19845058be68cf7)))) (q (q (q (w 0x97c3f685850d16 0xa3c457468b84ba 0x132c345880b1417 0xdfc26181a90a7a) (w 0x359e35588670caa 0x31826b4c1dd1819 0x35b64d68d6b8662 0x15526b7c37d090d)) (q (w 0x359c6b982b10a2e 0x11246b685210986 0xa3c4054d6791c6 0x130c4a48d41186a) (w 0x35c46b386dc9ae3 0x26026b3c37f046e 0x35c666286f5052a 0x62c4498ac70d15))) (q (q (w 0x228c13e8261019a 0x14f426582950d62 0x804224837f0352 0x195450b858f0bf6) (w 0x359c6b886ab10ce 0x1bda563c8e31a9a 0x35b45644d75887a 0x130c2aa894909f6)) (q (w 0x9846ba868a9593 0xa3c0dd880b1126 0x219c6b88ac71592 0x359c10086ab0caa) (w 0x6a429e84cb0892 0x6ee4718d4d06fe 0x2bcc60c81d715f5 0x19bc6a74ac79016))))) (q (q (q (q (w 0x130c2aa894909f6 0x2b26415884c8cdf 0x285c2fd84091099 0x359c204882a9acf) (w 0x359e11b83e5127e 0x289c27d82610a55 0x136c23586e51ace 0x80433784f1037e)) (q (w 0xdfc261823704e2 0x219c3c981bb1a9a 0x1514225466f8d56 0x1cb26b6cd4f09e2) (w 0x154c1f28409085e 0x1e4c3fa852b09f6 0x30d416885f50bf2 0x17d626d846b0e6a))) (q (q (w 0x1e56295879505a1 0xa3c0df866f0be9 0x6ec6b689491a82 0x6ee1bf84c3046e) (w 0x24fa2fac2610f29 0x1e56570866f87ca 0x24fc2fa86e3158d 0x35341bf88e3046e)) (q (w 0x130c24584db08d6 0x122c2fa87648917 0xdfc26184db08d6 0x218465882168917) (w 0x2fd41988447123a 0x2b84285837d090e 0x53c11b848b15f6 0x9c40dd88e30986)))) (q (q (q (w 0x136e1c185548917 0x122e26188070915 0x1cd40df897f0be9 0xdfc2618bc90ab2) (w 0x17d45c0897e8dc7 0x17d611b8735186a 0x130c2fa82b109b5 0x136e24586e306fe)) (q (w 0x22cc15887950e59 0xdfc261848b09b6 0x1fd4217448b8376 0x1e5461a82d10bf2) (w 0x359a26dc2b10e5a 0x130c2a98d4d0562 0xdfc24584fb145a 0x213412d882e8beb))) (q (q (w 0x1bcc43185f106fa 0x154c1f284db0ea2 0x1e5451682b10986 0x8dc24584fb0bea) (w 0x6ec6a6837f11c6 0x130c50581bb1a96 0x4ac06582cc8377 0x1c6408486fe8197)) (q (w 0x20f455642b18e26 0x122e16480ee86ff 0x74a26dc40900cd 0x2f042be815503be) (w 0xcec69745f5821e 0x1e5641081168dc7 0x78c2fb885b09a1 0x2344b64807972a)))))) (q (q (q (q (q (w 0x23647f80db0fb2 0xb423ecc4fb1a09 0x10bc12d86490bf6 0x20861f2837d0a6a) (w 0x364a41ec29317d1 0x165c4a5486180ce 0x218e60d87648b2f 0xb3a471c26105a1)) (q (w 0x21da47fca170bf6 0xd544c08a6d0a86 0x1fdc21649498402 0x12ac5db442d91c6) (w 0x282e23a852a92ff 0x1802516c1af0335 0x5146dd4ac787ca 0x1a603487a29793))) (q (q (w 0xd023d1c801085d 0x1632400c08f1472 0x200404d8b4b008e 0x1632400c3410d9e) (w 0x1f5a51cc6b30092 0x26c3678a390096 0x2f4e5668bd29473 0x36625fac9330e65)) (q (w 0x23945a88bd3006e 0xde41bb82bd04ae 0x29c41a28347086e 0x28e4030824f074a) (w 0x29c40058801063a 0x2c42030c08f074a 0x18a41ce8b89068a 0x156c36b858d0d56)))) (q (q (q (w 0x23c1a9809b0176 0xd92030c0610d9e 0x6c23488910896 0x95e1a28b4a8177) (w 0x1860308801886e 0x2d123b1c76319a1 0x1860478061074e 0x1e0251ccc51127d)) (q (w 0x30ec217474f8e9e 0xc143d14a718d82 0x1e8e00d801f0682 0x1e8a05ec0610179) (w 0x2c243d14b4587d2 0x1b6a3d1c7070e0a 0x226436c86e7168a 0xd4c05c87d706a2))) (q (q (w 0xddc047837900c2 0x2c265a286d886a3 0x1e8c36c86050db5 0x23c03080b906a6) (w 0x2aec24d85528c0b 0x30b449947a3946a 0x1e8c5c4c6e1168b 0x6c1a383410c0a)) (q (w 0x23c1bc80610172 0x2f41d283a706ee 0x28dc21b8a6f06a2 0xd7c05e83a706a2) (w 0xd7c05e4351817a 0x1840478a2e874b 0x181628588de80c3 0x7963bd8c9f03c9))))) (q (q (q (q (w 0x23c005801b1815 0x1841a883a5074e 0x12c05e401b817a 0x34ec499401b8036) (w 0xdd446c40618e1a 0x2a8a05ec3770036 0xb0400d43518636 0x189e3138cfc874b)) (q (w 0x1b6a3d1c3470d65 0x189c1ce48d9817a 0xd4c04d86d71622 0x2d446164627817a) (w 0xe946d58a2f84b6 0x6c05989da946f 0x26c517824493b7 0x28bc4994a6f91ee))) (q (q (w 0x1aac2c48a6f0e42 0x112c1b04a2f874a 0x2cc1d28a2f067e 0x28dc4ed831d0036) (w 0x7405d832693b7 0xe9405f83d9003e 0x237a05dc9db011e 0x2364313837506f2)) (q (w 0x2ee4ed8a370176 0x189c4db8b090dcd 0x2ec18c837506e6 0x23644ed80bf06ee) (w 0x2ee1d2808f06a6 0x23e2034c0690681 0x7e1d2801f074e 0x53450184d7163d)))) (q (q (q (w 0x23140d08217114e 0x2fe22288eb0016 0x2ec00f808f00d1 0x6542db401b8036) (w 0x6c05e8066803f 0x1a63e886d88037 0x1d8c042862506b9 0x1f2c013805705ca)) (q (w 0x1414579408f8b1a 0x69a05dc6a91016 0x8f42f340bd905a 0x261400d8ca28343) (w 0x15121b9c3c106bb 0xe9e47183a5851e 0xd721ecca3306b9 0x26c20c44d794a6))) (q (q (w 0x6b453945059192 0x189e2228b128c4b 0x26ea354c3c306b9 0xf94282482d8806) (w 0x229e1e089b68a0b 0x3282232c3b308c9 0xefc1ae48d9852a 0x12fc286848c91bf)) (q (w 0x8bc1438151023e 0x5fc27983a912c6 0x5a422280070f36 0x192c3dc417f809a) (w 0x1e6c22288c509de 0x5fe026816902fe 0x5aa1d4c50d11b9 0x29320b5c17f088a))))))) (q (q (q (q (q (q (w 0x944462417f86d2 0x5ae0b5804d088a 0x12fe46282130015 0x23f4286892b0a69) (w 0x2c18e893489df 0x52c595848d0042 0x254a325c4450992 0xda41b0864b0686)) (q (w 0x13bc0b58995023e 0x31a42ed87148f37 0x45c2d2861b194a 0x26c09386cf162a) (w 0x258c1d589f5057e 0x27940b3892905f2 0x47c16e8ad70686 0x5ac47e8995060a))) (q (q (w 0x13cc46281f71186 0x13bc3cd8515088a 0x123412a8a0282cf 0x192c0a583ab1656) (w 0x265408f81670992 0x1114462816b11fa 0xc8a0b3c79b09de 0x26540b38009067a)) (q (w 0x246415c416782d6 0x155c5458285067a 0x59c44984c10a22 0x265447e88c51186) (w 0x59e0b58445023e 0xd3c31585111671 0x1b8215cc8c31516 0x118c6c0846b0a9e)))) (q (q (q (w 0x26c41b480bf04a2 0xae417a84090a22 0x59c24e8445050e 0x23140b588fd097a) (w 0x25d205fc875088a 0x5ac22288eb067a 0x604143894c82d7 0x1114462890f0686)) (q (w 0x59c0b5849d017e 0x14406a8114817f 0x59e03588a680a3 0x5ae089878705a1) (w 0x60622a83ad09d1 0x94608a878705a9 0xa1e14784030ab1 0x3de1f08a8f01ed))) (q (q (w 0x271a15cc3d71191 0xd7c44f433d99d6 0xf5e18c884a875b 0x44a24ec0d70db1) (w 0x9c42e44ef8e92 0x18f452482471722 0x2572279c7bf0bbe 0x24fa2edc9cf158a)) (q (w 0x7b415483eb0592 0x2c45be43eb83d2 0x78c0ee89cc8163 0xefc44647498366) (w 0x1e6e47e89e68f0f 0x1c843bc8d430e65 0xd841d5484b8ef6 0x34f4405488d91fa))))) (q (q (q (q (w 0x229e43c85f1172a 0x23ae3a08c691265 0x23e650b805b14cd 0x243e02c80530ae9) (w 0x2466166802d1781 0x1ccc48c82bf0e19 0x2a0448781d504e6 0x90444d807f0442)) (q (w 0xabc3bc8d3d048a 0x16244758b450e42 0x229c2af88130d56 0x253604d88ca9257) (w 0x4fc53049538dae 0x1540e584f2930b 0x29c2c68a170bce 0x45c615811289e7))) (q (q (w 0x34400989b89363 0x1f2c3b183b5004e 0x26e61aa8cf30b1a 0x11cc22a82ff0a51) (w 0x15344778ad8938f 0x1ff443d454d8952 0x25e41e783d5004e 0xf3e1aa83b9121a)) (q (w 0x161a0a3c3b7028d 0xbfc47848ef9782 0x187419b48f18b0e 0x2744005490d99a2) (w 0x90c411811292f3 0x7417b804c9047 0x1874668401d8f36 0x1a94405479b96ba)))) (q (q (q (w 0x169c0e48b6a939b 0x1c346688573126e 0x359435286f90e66 0xb440ba8bfe8ae7) (w 0x1a962fd858f112e 0x20a427b84fb0a91 0x1e4462f85a103ee 0x11ea3c8c29f014e)) (q (w 0x305c489447b8cc2 0x273e2af8813072e 0x23624edc43d0ee5 0x122a402cba7100a) (w 0x4940238a750596 0x187405e448b824e 0x2bc44649e599a2 0x27d614b877a93cf))) (q (q (w 0x272618589c9167d 0x1f662ce87d90bf9 0x1f7a517c10b16d1 0x4b420947df8996) (w 0x104e0858998825b 0x5340c3821b04b1 0x3ac2b94187891a 0xaf418d83e30186)) (q (w 0x1efc50b43e38582 0x28de5ce86ba9333 0x225c530c27703a1 0x17ec2e6811514df) (w 0x29ce6688a170b4e 0x1ccc39b80e50e61 0x2cf412988c881cb 0xcc461891d088e)))))) (q (q (q (q (q (w 0xd9400480eb15fa 0x94e16082bd06a2 0x39413f85e30975 0xf943cb80c307c6) (w 0xe44ca889f162e 0x94c1c184f703ee 0x240758afd0636 0xd441b282c1057a)) (q (w 0x1c2c54986c481cb 0x2cdc61c872c87c7 0xd1c4ad857707c6 0xe0c27b81f701ca) (w 0x265434b86d706fa 0x227c1fe8b1704a6 0xcc1b28afd0f2e 0xd44061803901d6))) (q (q (w 0xc6c00482bd0582 0x94e0978b1881cb 0x1aec1298b9d1631 0x17ec41d4253868e) (w 0xd1c1a18d53142e 0xb7469083dc8977 0x2b041a186d70e9e 0x54c0238acd08d2)) (q (w 0x2bfc48987d50dfa 0x18b42e684bb03c2 0x3940ca8cd1142e 0x94c072844b0dbe) (w 0x2e940618aa288d3 0x11a436586c5052e 0x1054129831b068e 0xe2c01d8aa284a7)))) (q (q (q (w 0x10c436d44698636 0x2b5439644bb8766 0x24fa2bbc707155e 0x2d42bb48199032) (w 0x12ec1d5809b1032 0xe141af8cd10fea 0xd1c1a1835f07ba 0xc6c12984690dae)) (q (w 0x2a4c38340b5857a 0x2a4c38842538d82 0x1fcc35a43dd8d96 0x1fcc37444698d76) (w 0xf742348a930e02 0x24841a184a904a6 0x30c075864d162e 0x2fe416084151546))) (q (q (w 0x39418d8347016a 0x3c43cb8b171b3e 0x2d615e8cd506a2 0x39605a831b0759) (w 0x1e5c1298b0f1261 0x2c4c47283470686 0x298c118825908be 0x155c59c828f045a)) (q (w 0x1b5c07580c30582 0xec1a0837919e2 0x39405a83db0036 0xd44019831b057a) (w 0x18f205ac0b50806 0x1dd2072c0a7144a 0x1ddc38f87311a86 0xf76053858c8463))))) (q (q (q (q (w 0x1b044368049103d 0xd1c09886cf0a0a 0x85c04d814f0992 0x100c48e88c903ee) (w 0x1b44511836b120e 0x2fe42528b3d0892 0x30c05a831b0012 0x3d401980eb0072)) (q (w 0x1c4210bc35101e2 0x105638386e915ca 0x1b1425987b30d85 0x33442d384150cce) (w 0xb74046835f113e 0xd041a181310d06 0x2d418d8005068e 0x3d401980eb0186))) (q (q (w 0x85c223835101e2 0x111c046803a8263 0x2d41a880f5042e 0x185425683128077) (w 0x1c4c2c18b070932 0x2bac38f872116f6 0x2efc33280a7013e 0x1c94254828688bf)) (q (w 0x346c3898b070502 0x30c575871f16f6 0x199450b858f01d6 0x2d41a880f5177e) (w 0x29543d94287842e 0x32540ae858308de 0x11a666d87330e5e 0x117c143809d0dbe)))) (q (q (q (w 0x169c32a8115001e 0xec66886ab0f96 0x30c01283c70662 0xd4407a82170262) (w 0x3c6324287816a 0x15f4474862105d6 0x6c431681df0dae 0x244c046822103fe)) (q (w 0x1eac5d28cd10b6e 0x1c340ca815d19b6 0x1bfc38587090e02 0x1b4a0efc447078e) (w 0x1b4436b80a706fe 0x9405a80c303be 0x85c01d813101e2 0x91a22fc35101ea))) (q (q (w 0x57423484bb8406 0x2ab4397873100aa 0x195450b85df06fe 0xa642fa45058d56) (w 0x1a1c39886f703b6 0x274051810f08d2 0x195422f838b0a0a 0x285c35585cd0b1e)) (q (w 0xa1c36886e10076 0xcc410b813103be 0x3ac06180b5004a 0xee1a880f101ea) (w 0xd4407880eb1179 0x4c41a289208263 0x4c61a880f101d6 0x76e1a880f10d9d))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c3bb87910ded 0x242439b41df966e 0x14dc0ef8a290e5a 0xe0c27b81f70fce) (w 0x11741f283fd06fa 0xd9444f89631a66 0x3d407580c30012 0xcc34b86d70682)) (q (w 0x26540ed8131016a 0xec1a880390636 0x1c4c44a89368073 0xd4c1bc80e516f6) (w 0xb74061889f0806 0x1b5c0ed81310682 0xcc18d803b0d2e 0x77e1a880f5016a))) (q (q (w 0x1c4c392829f126d 0x1f2a10bcb7b0dd6 0x30c0ef8217014e 0x76c09880f501d6) (w 0xc6c01d86970dae 0x77e05a83510066 0x1cb43b3820118bd 0x241c1f284190de6)) (q (w 0x3941a9889f0f6e 0x3d407580c3014e 0x76c098834105ba 0x77c34b86d70072) (w 0xec1a880330636 0x240c4cc81148073 0x14c439140e5868a 0xe4072871b1872)))) (q (q (q (w 0x2fe422e8a331476 0x1b5c09881db03be 0xcc01d86970682 0xc6c05a83510186) (w 0xcc669800a8067 0x1ff41da83f88073 0x157c30d893f0f3e 0xf7a01dc8790c7e)) (q (w 0x356459140b586d6 0x3d616686d481cb 0x98429684df0485 0x19dc22784d08263) (w 0x292a0edc8791226 0x99c2be41df8356 0x297c57985e7054a 0x1b6210bc8790be2))) (q (q (w 0x2834365424392ca 0xa6609486e6850f 0x295a18dcad30ae5 0x113c283430f861e) (w 0x1d243478bb7092a 0xa5c14882c50b0a 0x21ea1a8c55f0cd2 0x10664568ba50106)) (q (w 0x117613e802d04fd 0x117e437823b0f95 0xa7614e85cb0a95 0x1c02234c44512c5) (w 0x4cc38844d18266 0x2d94163827c89bf 0x1aac50b85890b1e 0x13345db45058402))))) (q (q (q (q (w 0xfa45b387d0899b 0x29404f8a5a8a0f 0x163408a83e7156e 0x33442d3893f1262) (w 0xb946bd8cd087cf 0x8941818b328a6f 0x18fc44b82d50cc6 0x1fac47145738be2)) (q (w 0x2eb447745779146 0x17d62d387f500a2 0x147230ac65d0a55 0x15b228ec2b5081e) (w 0xca449f462187ca 0x1936668861d066e 0x135426981b50ae5 0x79e0f384168d0f))) (q (q (w 0x169c0288bc10b65 0xf0408e469799a2 0x1e462c486aa823b 0x1b523d5c7e50dcd) (w 0x12c36d47e5868e 0x9fc16b89368fcf 0x12da16bca170b1e 0xdbc68047eb835e)) (q (w 0xebc1ba83b086df 0x1b0c09d875c8fe7 0x206602580668ffb 0x1cb240fcce90eb9) (w 0x137c3b344d189a2 0x22561d9835c89bf 0xfc0d281b90085 0xfe070805f0082)))) (q (q (q (w 0x1cfa0d2c2970d3d 0x332c4c041b98f36 0x1bb409587009187 0x23be6d987809193) (w 0x241e4c082c71991 0xa3248ec50d09ed 0x2f3c29542198432 0x16dc487857c9243)) (q (w 0xa4c13981dd0e8e 0x7e440585e7052e 0x9040fb89d503fe 0x1e440ae8819157e) (w 0x68c19184a48f23 0x24aa512c1bb097a 0x1b7a51dc8190ad6 0x289416b82c51aee))) (q (q (w 0x1134061800d1476 0x1e4450b85cd04be 0x38c15f82c114ee 0x18c09f80b3024a) (w 0x24c16b4a258016 0x343c8825f144a 0x2cc09280c314ee 0x1b440058063027e)) (q (w 0xa3c59047918582 0x2dd41858ba51a8e 0x2894498875e944b 0x30c40c83d107aa) (w 0x27f41d98cd10c6a 0x4fc09280e314ee 0xbdc1d8835300c6 0x24c43a843d18166)))))) (q (q (q (q (q (w 0x20644fe83b307a2 0x4fc059812501c6 0x1ac45543d180c6 0x6544688ba50ee2) (w 0x1d4c3b48bd919b6 0x20641e8875d0e7a 0x4fc09280c301c6 0xf46059806314ee)) (q (w 0x15644c384bd1255 0x5440b682d7051e 0x20640358ae9143e 0xc8c49748ab801a) (w 0x1dc4455844911a3 0x20643ae875317b2 0xbde17b87f29157 0x1e4416083d11156))) (q (q (w 0x4fc09280c301c6 0x2c059806314ee 0xf4616086d1057e 0x116a17bc0b305ed) (w 0xd844b1843b1ab2 0x1cbc0ae87f305ba 0xb0438980b305ee 0xb744688c768f23)) (q (w 0x5743c887f30892 0xf4438982f70e5e 0x2cc53b812501c6 0xb0409f800b00c6) (w 0x2ce1b18063857e 0x261409f809700e1 0x2cc05783ab01be 0x8c0c2406380c6)))) (q (q (q (w 0x7cc26c894a8047 0x402038c02300f2 0x25e031837706f6 0xfc19084050169) (w 0x38400482c108d2 0x19ec3684009827e 0x30b404d881907ca 0xafc16080631986)) (q (w 0x33fc02182ba815f 0xfa021c05f027e 0x26402188990642 0x4041ef8105070e) (w 0xd1c4a08009015e 0x38415f813f012e 0x4fc03880630082 0x10402f80050582))) (q (q (w 0x229a004c0630bae 0x10440c8c93051e 0xfe160813f01c2 0x10e0a681f5196d) (w 0x6fc5108ba30305 0xfc01180791a06 0x175c00480431926 0x1402f80e10082)) (q (w 0x4fc16082bf00c6 0x29bc01388308013 0x173443c85f11226 0x299c50b4023942e) (w 0x13b2020c1e3007f 0x1a5a021c7cb13ee 0x21e431f89d7149e 0x18e55b843080bf))))) (q (q (q (q (w 0x1c62d9860905dd 0x1eca03cc0d10f95 0xc4a04bc0110026 0xbc24c409985b2) (w 0x80412340af805a 0x3460ba8b768167 0x26da06fc90f1501 0x7dc21440e18806)) (q (w 0x38e0ae8c27048e 0x1df2080c41b0eb1 0xa4c5c741058c42 0x60e1498896827f) (w 0xe720c2c4451359 0x1e4c2c486290262 0x6fe0cc85748263 0x1cea0fac3651499))) (q (q (w 0x1d7215dca011262 0x1df215dc2bb1262 0x31e42ba42d987ca 0x8041aa872a85ef) (w 0xc863cc87508627 0x24b46118a8d0229 0xd8e66886350b4e 0x4021bdc0c315bd)) (q (w 0x2afa080c6290262 0xf46235852f0f52 0x24c2059c0a70165 0x251455b441b9452) (w 0x10a649889b9125a 0x3344214863518f1 0x136616d8b988863 0x161c04f80a505ed)))) (q (q (q (w 0x1c3c3ba8355123e 0xedc5148c730f1e 0x42217bc6d7076a 0x1c4c629842919f6) (w 0x14be66886350e36 0x29c31e89b90641 0x1b5c66885a70a5e 0x2ee14b80ba8a5f)) (q (w 0xedc3b7808f0e89 0x76435242bb8576 0x175e52f8a808b0f 0x18260ea8d2d03a5) (w 0xadc44b8c8d02a1 0xad62a2828f056a 0x1a5a15bc0d70da5 0x293c39a8713175a))) (q (q (w 0x23c2310ccd10fea 0x1c8c3ba89311782 0x19ee66885a700a2 0x1c9230ac2a50c29) (w 0x24fc43183e90bea 0x1d9a2faccd10f96 0x1cd234bc71b1a86 0xb343e8832103ce)) (q (w 0x16c668861d0b4e 0x20dc5e384de83cf 0x160c328843f0f7a 0xc3405283e5086a) (w 0xccc2b0819f0ba2 0x1b5c26883a306aa 0x210c22681e71032 0x18b42d3810b177e))))))) (q (q (q (q (q (q (w 0x5443d430d99a2 0xc5c00b8ca48ac3 0x9e45f586130b02 0x15841cb861383aa) (w 0x34c06781dd03b2 0x1934166899b14de 0x15743958759175a 0x173402d830d0ea2)) (q (w 0x169c30e87f50bf6 0x2efc6688a17110e 0xc36198844d0216 0x15d2310c6210e59) (w 0x1c7c2d9830b186e 0x17c66885a700a2 0x293c49f867b175a 0x45402b87cb0fea))) (q (q (w 0x5422d9ccd10b4e 0x1e1421a451d8a3a 0x206436b8331030a 0x7dc46241858216) (w 0x1e1421a84450f82 0x2efc2f2818509be 0x206436b84d101ae 0x1b64186810b03ce)) (q (w 0x79e27086d0830b 0x1b4c186c0d70599 0x1e0414b88a28cf7 0xd243b647918e46) (w 0x1b640c2867b0f27 0x13862708822830b 0x226233dc6d10402 0x1b5c377840f1952)))) (q (q (q (w 0x13c3a284291322 0x1f2c04d87270212 0x1e641a4873a8f33 0x1c9c3e981091596) (w 0x1aea3ccc44d0216 0x208e5ce87a9868e 0x29b404f89251845 0x13c02a88cb0dae)) (q (w 0x275c08486350136 0x208c431c0d719a2 0x1e660c28799091e 0x52454282670bcd) (w 0x8140fe829317da 0x4242c7895f174a 0x1f4c3a2873f142e 0x21ee0c2810b0e4e))) (q (q (w 0x2aca455c7991046 0x12446586d70852 0x275c084809b009e 0x61445588d1889a) (w 0x21ec1a1879910f6 0xe9c38a47998f32 0x664614487b8e8a 0x2afc051829302de)) (q (w 0x4242bb889b153e 0x1cfc38a8c6913ae 0x42c39387d30e8a 0x1b6a2bbca170bbe) (w 0x1722455c3b31262 0x225436b45c9830a 0x30e41f48909112b 0x234439a87370e5a))))) (q (q (q (q (w 0xd0c3cc85c9030a 0x1d1a2e4c7990b92 0x1c9c3a287151a86 0x30d43a187368f33) (w 0x25344eb48d18e6a 0x24260c286d491e3 0x24962078ca90aad 0x2b7a4a2c9650f01)) (q (w 0x248a4a6c3471b4e 0x25943bb4963920a 0x264624189d2930b 0x23ca4e9cc990a89) (w 0x2dcc59085130386 0x70e178899106ba 0x2e92289c44513a5 0x247c3af86f3052a))) (q (q (w 0x21f24c8c40f01ae 0xf944c849f784ce 0x2e941f149918dae 0x14444c88557051e) (w 0x70c06b8343068e 0x2424289810b0da6 0x42c16141c38b92 0x5420e1c1c307c7)) (q (w 0x111418e820d037a 0x11144948959097e 0x1cb451488da837b 0xd1c4b286ca841b) (w 0x6f43698985170e 0x6f62e481c31212 0x26c3d28da30ecd 0xecc1b08c2d1246)))) (q (q (q (w 0x1b4c1a180d706ba 0x6f448481c30b92 0x29c6168da2863b 0x1b5c0e186e70da2) (w 0x1b6418e86d3037a 0xecc0a983d0837b 0x70e1ae8abb1462 0xc763ac81470ea1)) (q (w 0xf4636a83470ed9 0x1cca0c2c1bd030a 0x1cd40dec72d0aa2 0x144e18686d4897f) (w 0x17e02f83bb1261 0x2ed22e4c1850dc1 0x44402047a5828a 0x1ccc484c2cd134a))) (q (q (w 0x26460c289858e4e 0x2e542f8859f1829 0x1b64289899093fb 0x232c21486d68a27) (w 0x28a24c8c09b009e 0x275a500c3b306ba 0xcc422681091322 0x2e3a50fc7651323)) (q (w 0x9941498a21832a 0x1f245ca81e310c6 0x113450b85fb0b9a 0x1b5a431c2370662) (w 0x28961d983b706ba 0x61450f88630dc1 0x1d6250fc6d30a26 0x1d440c287570aa2)))))) (q (q (q (q (q (w 0xd143634a1f943e 0x1bea363c10b0212 0xa3c14a86c90f4a 0x25142fd8b950092) (w 0x1b844318a170212 0x61428986d3143e 0x24c439648638db2 0xd741d988f1128b)) (q (w 0x144c198844d0a5e 0x28044a2452f90c6 0x30e444a893091e3 0x144c29787590ea2) (w 0x80461684e08a5f 0x138639a872301ae 0x172427089670e25 0x138244ac8630a5e))) (q (q (w 0x225406b867b1a16 0x138636c852f10c6 0xfea297c0a7120d 0x18e4328843f0f7a) (w 0x1c21fdc5750b06 0x33cc08c82ff0026 0x285c3df88b70ec6 0x334431a83d50652)) (q (w 0xfea038ca6d06aa 0x27c0e887d50062 0x78c038810f014a 0x18d41ea83290dca) (w 0x285c6688a6d0b9a 0x35c1aa812b0266 0x206436b85c90da6 0xc636c844d09c2)))) (q (q (q (w 0x1b221eac57309a9 0x1e0437d87a5170e 0xfee1478297052a 0x17c42f188850501) (w 0x35c3ba83fb172a 0x1cd42a8872c87f7 0x24b433689a089c3 0x1d942698b8f0aea)) (q (w 0xa4c499822503c6 0x285c2e685fb12d6 0x27c4fb88790cee 0x13c04d888d0dae) (w 0x275c112829300aa 0x1384499896b0212 0x2270c237089a 0x244c06882930522))) (q (q (w 0x2e543e4895f03c6 0x17ec2e6858f110a 0x8dc2268775142e 0x232c5fd86d68ae7) (w 0x99413382930136 0x29cc02a804f13ae 0x15cc499896b03c6 0x61437084e111e2)) (q (w 0x1cca270c5130062 0x32b436b45738d8e 0x994133829311be 0x25ac0f18a7313ae) (w 0x15cc36983fb1266 0xc40c284e1017e 0x24c21fdc6d90a26 0x1cca270c71b0e2e))))) (q (q (q (q (w 0x30e4415451392ce 0xfec5a285c88ae7 0x172661c86d687f7 0x62c59d896f1329) (w 0x17340e981d102a6 0x1d840f1805b142e 0x206408580bf083e 0x1e1436a441f8266)) (q (w 0x1b4c06b841f0dbe 0xc440c86d7030a 0x10da20fc6d907f6 0xfec018810b017e) (w 0x423c854e8c73 0x2e942b882930522 0x10d40f18195166e 0x13441d187610642))) (q (q (w 0xc40858185089a 0x18e411b83fb0266 0x11e61a2876c8003 0x620f83fb0002) (w 0x44351804f0b75 0x17f42fd85df1722 0xc844158aad142e 0x4cc08584d10ec2)) (q (w 0x206436b86d1014e 0xa4c5fb87d4883f 0x2e840ff81f902aa 0x9842fe8b910d46) (w 0x78c369888b11de 0x285c2fd85cd0bbe 0x206436b86d1014e 0x431c841f0dc2)))) (q (q (q (w 0x60c2803107f6 0x34c06785610c25 0x17342c68cd10c3a 0xb340ec81dd142e) (w 0x10ba018cbad0c9a 0xde454b418587e6 0x2ec435043fb9aae 0x1cdc52f8a85096e)) (q (w 0x19340ee81d907f6 0x2eb4061813714ce 0x1c9c39a872d059a 0x17ec265848f0216) (w 0x107e43c863f142e 0x14040fe8b5f14fd 0x7740ec8a0d04d2 0xad402d8a730f02))) (q (q (w 0xb3406180c90df6 0x285c2fd82370e8a 0x2efc44388790d3a 0x184e0e489368b77) (w 0xf7c57980c3022a 0x22642ac8379051e 0x285c3df84bd0806 0x18fc01887468c73)) (q (w 0x16b42a3403190f2 0xa5c27e8a5f0d3e 0x29bc0ee81d90062 0x1a7450b85cd0bf6) (w 0x175c094403190f2 0x16c02a87471776 0x1a7c62585468b5b 0x1d9c14b84fd14be)))))))) (q (q (q (q (q (q (q (w 0x29bc01881dd03b2 0x285c2e685fb0b5a 0x4a2018c8790d3a 0x4543a382970c26) (w 0x16ec31c8031059a 0x2efc3df8887083e 0x41e3844d142e 0x107e1f184cb091e)) (q (w 0x16ee094889b0e49 0xb345df88870061 0x175e4be8bc28063 0x1a4c1dd82a30c29) (w 0x30d443c88d11016 0x184e39a873709fa 0x8f42e6891917dd 0x269450b880b1066))) (q (q (w 0x1c8c3c08201052e 0x18e620f84be8c2b 0x21e41eac67707a9 0x19ee3bc844d0526) (w 0x1f0c1fc80c90b95 0x18043318303065a 0x178c42d87f509aa 0x20d42f885f70bf2)) (q (w 0x123c1e3867b172a 0x1de40f187790a7a 0x154420f86e08b97 0x18e420f80010b96) (w 0x358c23345cb8daa 0x20fc235861f02a6 0x78c14b898f14ce 0x119e02d87790f02)))) (q (q (q (w 0x113423385510061 0x107c000848f078e 0x119e36a85cb0c72 0x1c6a2e5c9090ec1) (w 0x172c39d45f792ce 0x107e20f84670b97 0xb32233c445109d 0x423386398186)) (q (w 0x61455b441f883e 0x1f2c02b863f14f6 0x119e2c6893110f2 0x60e2f8818307a9) (w 0x2945dd82651501 0x26941668a731016 0x223c408467b80b6 0x36c12a8983154a))) (q (q (w 0x956222888d003a 0x1a5220fc41f0da9 0x1a5601c8a5908d6 0xf942028b171035) (w 0x253234ac4fd0d2a 0x321418c8a3f0186 0x1a8416c80f68d43 0x321436b83b70d2a)) (q (w 0xc64019810b07b2 0x3dc1f2869e85b3 0x3de39682970216 0x28fc061834704a5) (w 0x1d9c396829701ee 0x42c3728c8505b2 0x107c00080330632 0x94e023837a81ef))))) (q (q (q (q (w 0x1bec55189ef13b9 0x78c0208943008e 0x1de439a80330632 0x107c00082d98eca) (w 0x94c4f7437b81ee 0x1a562a886e084a7 0x1bca1bdc0f706f6 0xa5455189ef13ba)) (q (w 0x1d84020896b008e 0xc6407b837b0e5a 0x3de000841f0066 0x30c6428c970f21) (w 0x29c40286fb147e 0x1d941ec82010dae 0xc6407b87350e46 0x27021bdc41f0002))) (q (q (w 0x29c09886430b46 0x280438983d90dae 0x30c31746438632 0x1c9451f820104c2) (w 0x1c92317c297162e 0x18bc1db881b085a 0xe412983e0885b 0x1b5c21683b707ca)) (q (w 0x3dc32183d9190a 0xdec20f80010632 0x1d9c053858a84a7 0x20ac1ec8c850dae) (w 0x107c129872d0e36 0x4c2129c0f70002 0x17dc3b04131814e 0x3dc12982d90d2a)))) (q (q (q (w 0x107c3138001083e 0x1a7c39b40f78002 0xf9420083ff162e 0x94c31c83e084a7) (w 0xa5c54942538e4e 0xb3444c86bd0e8e 0xf6c06183790692 0x94e12983fd07c2)) (q (w 0xc1436a805b1219 0x3dc00086e504a6 0x29ca16cc98504a7 0xb64129805b0236) (w 0x30b440542538daa 0xf6c182850885b3 0xff442783650186 0x94c36a844500b6))) (q (q (w 0x2a42129c00101ee 0x249c1a781650c56 0x111447e8957091a 0x52c598416584aa) (w 0x5a40268b2b0c96 0x274412a892f0016 0x2ecc2344255888a 0xd3e222884f06ca)) (q (w 0x6c6698343030d 0xe40b48a590f6e 0x29c1bf401b87fa 0x6c12886d1186a) (w 0x22e41a087b9008e 0xd1417a80c30686 0x1b5c1fe803907c2 0x3dc12983190096)))))) (q (q (q (q (q (w 0xa5c52140f78002 0x42c21b80f6830f 0x12a40f1861684a3 0x33c4479830500b6) (w 0x49c17086e10daa 0x42c3cb84010f26 0x94e00080f704a2 0x13f427281fd08ed)) (q (w 0x1aac43388790d26 0x62c0f181d085eb 0xbd421d84a100b6 0x17344f685470952) (w 0x21e450b85f10d3a 0x1b9c370829709fa 0x9443c986d70dca 0x1b4c36a80f71032))) (q (q (w 0xdfc35d425384a6 0x1b441a280c3014e 0x94c18c801b07c2 0x100409788190dae) (w 0x3dc128810b0f2e 0x59412a401b8002 0x10043c98af1069e 0x42c07b82510f2e)) (q (w 0x1eda0b2c01b0002 0x100400d816506ca 0x408582510f2e 0x16c684401b81ee) (w 0x163c63f869f0e8e 0x42c6688a170b4e 0x42018b1701ef 0x23420b2c3e50036)))) (q (q (q (w 0x10bc6cc42519452 0x592129c8790c7e 0x1d9a0b2c001080a 0x22f40998407034a) (w 0xf940b284d10746 0x181a0b2c0010216 0x19346528017018e 0xf84209805b060a)) (q (w 0x18743fa80c3175a 0x1cb43768a7d059a 0x59400087270e6a 0x764012887c818f) (w 0x2bcc0b4800b03ba 0x26c04f80a504b2 0x8743ee8a8b051e 0x1b5c59c85570826))) (q (q (w 0x41af836706f2 0x69600d80011222 0x33c1cb864d0ac1 0xb3402d8bad01a6) (w 0x18fc2268c8f0062 0x95650b85cd10f2 0x1d7c37980c91749 0x163c63f841304aa)) (q (w 0x69458b8a1701ee 0x41e3810b018e 0x31e26581650036 0xe5a07bc6190a39) (w 0x33c02d89a5132e 0x1d143ba82cd01a6 0xe2c50b85cd046e 0x1f540b7857884ab))))) (q (q (q (q (w 0x26941cb80d3019e 0x113401882cd00b6 0xc650b85cd046e 0x2eec4e780150b19) (w 0x24dc54082050b5a 0xa5c0948a5f1066 0xc439f8747032a 0x954018c8790be2)) (q (w 0x31c07b84cb078e 0x40b2844b1252 0x108c03142558036 0x614069811105eb) (w 0x1d943c082cd08ce 0x169c43c863f0e8a 0x95436b803119a2 0x24a407b84cb078e))) (q (q (w 0x59406386d30896 0x2362018c0010036 0x1cd439186fb0402 0x80414b88ac818f) (w 0x8c439a87230f02 0xc400d88790be2 0x1c4c309889a8463 0x33dc00042558e5a)) (q (w 0xb621b3c01b02ca 0x24441bc8557051e 0x94461c869685b3 0xd9c36b82d90462) (w 0x401888790be2 0x742018c1650036 0x16c0f181830f3a 0x1cd43b28779110a)))) (q (q (q (w 0x15841cb41658e8a 0x34c06781e30ee6 0x26945d68a730c9a 0x285c2e6805b059a) (w 0x1d02118c8790c7e 0x8c611882518aa2 0x1d8416ccb9b0081 0x42c0b281bd0462)) (q (w 0xc6018801b089a 0x1b4441580a71991 0x42c21b803082cb 0x6145d686068063) (w 0x8c61a386c8837b 0x58a1b3ca1717e6 0x1545f68b930b7a 0xcc058800a82c7))) (q (q (w 0x58c57940b192b2 0x16e44e7416394e6 0x654133826502c6 0x1b5c61c836682c7) (w 0x6c22580310162 0x2fcc55940b18002 0x2c60188a170162 0x70e36882610385)) (q (w 0x1b5c1db81310da1 0x594355844b0386 0x2c447881c30dae 0xc400d844b06ce) (w 0x1cd4442813e8163 0x2bbc34c4165844a 0x6c22580b10062 0x30e4510875e86cf))))))) (q (q (q (w 0x8940b283670526 0x1b8449981e312d6 0x173436b844d046e 0xc40588aef142e) (w 0xe820b2c01b0896 0x18341a983b505de 0x30c53d8ce7154e 0x2cc31e8a490022)) (q (w 0x1c8c06388ef014e 0x18b42d387650ef2 0x163c355858919a2 0x4c427040b3942e) (w 0x25c2098c6ab076e 0x4c438d882b0402 0x16240b288f10166 0x2c457786d70d56))) (w 0x6c2258001089a 0x42c21b80310662 0x63 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019715812147231),(1,17531416866987303042629638),(4,1008924524702572689),(13,1117021915707818015),(14,1058472920454586482),(15,481941788937347086),(17,2089234281818564469141735863443474),(24,9150625515231645687839),(25,14698537099),(26,8671005666816961405067),(27,1117019163707097185),(28,1058466873409659014),(29,2515258978424469526963627099414556),(30,9335043406478376927403),(31,26390426804238),(32,62124554706958),(33,65289926773522866186215450),(34,626470204061668936626499461265),(37,1843415),(38,1058472919313989746),(40,10551947481160811274251),(46,23575160368203281872273414),(47,299610809315850919508059619359),(48,9150666024536668110878),(49,15054128484547981574176),(51,1835041),(52,10552519427318371049486),(53,995415378846400626),(56,34760380859587022448443414),(58,8117414166479464726673),(59,139104932921528),(60,409845160357314579),(69,120960977133715),(70,8338914727845095194738),(71,282281462117727569246406565910),(73,16911933499),(74,950359589014364275),(75,517972787932028935),(76,12175256455500754657290),(86,3173083187703512645638),(87,58830448975883),(90,990912328974418034),(93,37783359595007339110293536),(94,12322834916638128750606),(95,1058472921126355058),(96,13577312604388663763017),(99,777501304935043455967577399327),(101,50033080918045),(104,166030081343529),(108,4612167936026800963615),(109,1017933926738837618),(111,355812961153073167),(112,1139547609621004402),(113,886458763679773548575596142614),(114,517972787999858726),(115,70730278001252016575266930),(116,707150362641645626),(119,777520040665260331767880409137),(121,126458670014670),(122,113251845398554),(123,1139543211641208989),(125,911200342474686613275548295225),(128,1042420474522404676952757035030),(130,9334597490184164933664),(132,409860003831472142),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,1288046537603203086),(141,1966129),(142,136903627587698),(143,1062978720179241074),(144,1139531115805270173),(145,1032479775902164654429017956383),(148,68723436552224),(150,53332421107741),(155,927843788423381007),(159,6125540258509114407266811015200810),(163,1585333595798167584),(164,222104838832168),(177,411081205984400295908836160149955408969734),(179,9335174017465445892210),(181,2213861508018545573910),(184,1612345298024603689),(185,891425031574052344718489616454),(189,76171514199766513923932342),(191,136904365465714),(192,61484056442545548688442607980019204146),(193,1020098864315165366542743765024),(194,1585335794821341216),(195,14020088512500852293691),(196,138554573168781),(206,1085496717980688557),(207,12765561280206010277919),(208,247724370401951767),(210,42041865976274466765668857322498424863),(211,183623744012302),(219,1139543211977171104),(220,1053955569616470047),(221,139104395567159),(222,123323420671536547729367072),(223,14352048806944638648326),(224,623988277582909994478114914452),(225,571996610391686210433418420283),(237,4169450606049607680042),(239,282267558142474281625288245266),(242,747791954910496507633370128401),(243,123707272192023),(250,136904366055538),(261,14943222809884497272850),(262,7140022266452615480466820164960288),(263,102816485367922),(264,1896141890718720050),(265,100617327632498),(266,284752203117718200870749945862),(267,1747465383017054240),(268,465521978768795551508016021619),(269,837768498751094899),(275,123617277250579845555224608),(280,1117025212631547920),(282,136904768463029),(289,981853442203189279),(293,37783138157505163081015310),(294,9187564045425673175154),(296,8855364963430786777120),(297,9298240000217968246816),(298,343045836467895623486319381243539615072288),(299,123708950954017),(308,4427475312559356477480),(309,9187564043223428407410),(310,9150287688078612226075),(317,1072173342002614473207792746519),(321,94909974516707936260407322),(323,96723363376734269283237904),(324,1121525514530054258),(332,138542424916000),(333,11585118260682304167978),(334,114859537981668596111482906),(339,34760565164878382554742790),(340,37478951172067865624117276),(341,8892366595151854493810),(343,1080990366620844071),(344,65893320177534707198853134),(346,96723400707168349325598752),(347,102260688543771),(348,995415928602189974),(349,337598327834219589059138279401768351948822),(358,43432857034778),(359,175925887434800),(360,175925887434784),(361,59485386977857125768418501220448157702),(362,175925618933792),(363,2213875031462415384582),(364,67707446668608472093032479),(365,27179712584),(368,1139534415279685789),(371,1843286),(378,7140116311507520428161423647031306),(379,31608162251443157933511146419649506518672821919776),(381,1035928528602734689),(390,409871000759697439),(391,13355924648407215857675),(393,65893319875754501448589363),(394,9187518998982629580914),(397,1080966175754780784),(398,106394622720074096650674208),(400,8265123232001669980187),(407,72544035498893657992978474),(409,856757880895007686586643243027),(410,183623744045126),(411,183623744045070),(412,9298276019114752237646),(413,1139534415481421978),(414,69520835506141546326319119),(415,8523413693780991590534),(421,123709554925713),(423,8671010166566418825330),(424,4192704811769860604822781497773401088194838567),(430,127008090284239),(432,14430134386),(433,156547503022194906266844678020992598163462),(434,14698569842),(436,14161174642),(437,120410953375858),(439,1098996516981465202),(440,120410684416114),(441,136904701567183),(450,15033565217),(454,96723216208173269390852128),(457,1053966022561349746),(459,1360145915297710094),(461,1540279456911474758),(462,1540279456911474710),(463,1540279456911376406),(464,1540278906820018198),(466,139104396075069),(467,96723400707168341942788128),(468,136904365752434),(470,139102919516362),(478,540480889323880520),(485,16175079502),(486,6368825186185023938097789209231366),(487,471006293541859169428238257925715126272006),(488,132496385908767),(489,1558296054712582170),(490,1020098864315165366542005534752),(491,8670956121173276180594),(494,391843406298734606),(497,12483739679),(499,3579078225696647274510),(501,307043285476256632853909372977),(502,1139534415279669281),(503,113652604392412726822764577),(504,940939013525403961419945697309),(506,1837521980522823709),(508,4575211414528438370332),(509,1139543212648259738),(517,123709554950301),(520,1008919576698273825),(521,7600896313663080882198),(522,9298167906338032844830),(523,66526963793952),(524,32341569904082696754249734),(525,74961665921324612059611168),(526,70730425516595134570651674),(528,1504258906229694478),(530,1139539363686375538),(531,794657),(532,2332729673507765141262236626706442),(533,193520556802136),(535,193520556802080),(536,19109822909804844224770099352256643103),(538,1053965468711075873),(539,15033679905),(546,129208120270962),(548,15436898419),(549,15705333875),(558,1414163272303001611),(559,18136064266755552825303066),(562,940931153109499728501596971040),(563,309514329482560009116032688150),(572,123708949930015),(573,15053047625036465766440),(579,1139547611097399374),(581,589421237993840665280265473181736889491474),(584,136351656050720),(588,58830449360938),(590,119850727104539),(601,1035927979517337616),(603,33853944816841031007174696),(605,11437499269896189689875),(607,9150666047628291555360),(610,626472622134709627167352127603),(611,623997044324487282061900906610),(614,37480943641132247355310118),(615,202317723697256),(616,1008908581716049953),(617,202317723697200),(618,202317723664432),(619,9335137998015349579983),(620,4316880426405959401511),(621,16980353057),(622,1121528813870309490),(623,1135030262003892257),(629,134705409843314),(630,50583642456090),(631,18136064199188913963876374),(632,1121528813870096557),(633,34457595853725325345423391),(634,134155586650226),(635,134154512908402),(636,69953138594112420575669741950050074664),(642,4243016879570600337430),(643,37782510941167465194053646),(645,139104933027954),(646,16712114290),(647,1121525515335147634),(648,16980549746),(649,8855274891435621933088),(650,1058472920119418994),(655,9150688572223633391731),(658,37783396411922744837668895),(659,111225787635561994752950329),(660,1693419988130267224),(661,1693419988130267192),(662,1693419988130136120),(663,34759827313132031034253338),(667,463918595677175822),(668,1139547609016713330),(669,66196436693304502038814734),(674,139104396075196),(675,1711436585663037500),(676,1711436585662906428),(677,1711436585126035516),(678,911200342659676513356296888417),(679,7584153648),(680,66528037576736),(685,136903090692231),(686,1008926173902356513),(687,424),(689,508966138030817312),(690,563003285641101341),(691,68726725247035),(692,544997684231733304),(693,1139547611030405335),(694,9335043359741414146080),(695,62128917250080),(696,265735470309449754),(697,74961665777173689184755744),(698,213856219643910),(699,337598992326523045658965520909663547424799),(701,218254266155014),(702,213308745809960),(703,34456525915544702910005266),(704,222652312666118),(705,224851335921670),(706,224853617901608),(707,1072090530620873365907384385568),(708,3449143),(710,17594266599438),(711,3547451),(712,1058470171944542378),(713,23575160390722379587903498),(714,3186967),(715,76473745654669071705899190),(716,3186971),(717,3318043),(718,66528238829624),(719,3383583),(723,3514655),(724,2066251526631850164238),(725,3318049),(726,6490995057212478455270882060492815),(727,343043510197258061073494111458076421177376),(728,37783175028475312430604314),(729,41210814403819140659564535569700872218),(730,3187043),(731,56628540162062),(733,9297978734806208741408),(735,3186987),(738,3350827),(739,623992510225402357358705999968),(740,117655865139232),(741,8855446074953256140831),(742,3547439),(743,3186995),(744,104576031409769848825667615),(746,3350835),(747,76473450479741741410123921),(748,1117021357562339383),(749,9335174026259458236530),(751,3547447),(752,8633787858466026315806),(753,3383611),(754,3416379),(755,3758489632),(756,15790683175510759129103),(757,1612345298024710199),(758,37478951172067315868303388),(759,1441220604195176496),(762,343045836467974851647948093761057403953178),(763,8264961066682098122784),(765,3547457),(766,30790016974870),(767,23824269384),(768,12987016787981905813536),(769,1040449725516931207),(770,9335174029561080512626),(772,11142914413086481104910),(773,3318087),(775,22213656648),(778,5111781293390259024451766847799327),(781,3481935),(782,3514703),(784,41210611589652314130810148616587698199),(785,3318099),(786,32038784983802034270830602),(788,3449175),(790,3514711),(792,3383643),(793,7018293135022669957784852675117087),(794,3514715),(795,3579082729847909646368),(797,911161350079068966706804924488),(798,10551929453568162258970),(802,4169450602750603288608),(803,2176950011520534855686),(806,436892599731879950),(809,7626810007714714941075601494573086),(810,3449191),(811,3481959),(812,139104932790441),(814,33853797224871843798065196),(817,1585329197751664672),(818,3416427),(819,1288047087694594065),(820,3481963),(821,1139547610761887932),(823,14831853600),(824,990912328638849158),(826,563003285842886688),(828,13651540942794041221170),(829,36573216132628717867630623),(830,139104060407989),(831,76170370343981555338436634),(833,8486466158039661658246),(834,16643465271),(835,8357263916845346266568619284889632),(836,139104932815036),(837,503677388511116232134092336718140674596908),(840,396364600662482975),(842,131949516300320),(845,1824024375511933004),(847,563016481593065532),(849,175929444237368),(850,1072090530620873365907048841248),(851,3383667),(852,1121523315909517519),(853,420),(854,481941791085092943),(855,4243215057748501389391),(856,1441184320109936669),(881,9335038905074752634913),(916,8265105217604838694970),(929,563016481593032760),(932,558506282278354993),(933,9150666047630171045977),(934,1139534415279677585),(935,9298276029016866521177),(945,47834259308566),(950,9663946783),(958,53332488683552),(959,8486322015906839584791),(961,1504255607157899334),(963,8670983145520625279090),(964,9150621011627119288416),(965,1035930179346415677),(966,10551947470165694996502),(967,708176663915671796788658708502),(969,132506250911775),(970,26599578134303431016497166),(971,10604478497),(972,792357796619792001923417751584),(973,5302173727),(975,193520556769311),(976,13872496542763753201752),(977,16174931984),(979,9150666053128802877545),(980,1085481322132488208),(981,138546049278000),(982,103375628089504463544049734),(983,8707921659766498492554),(984,14563418144),(985,517972787932479526),(986,544999334170386520),(987,1058466873409683663),(989,111834973357709642949214290),(991,3547423),(992,11585118278274758623263),(994,37480722275684918531293224),(995,1360143716006101034),(996,175929444204576),(997,17594266632214),(998,1771076599854733115406),(999,109412029908202684592807978),(1000,10551947470165694996494),(1001,8043708259925788049435),(1002,1360145915297792014),(1003,123155906691105),(1004,63473070155292609173970966),(1005,3758358545),(1007,100613435039841),(1008,34456378341592113233592338),(1009,1396182408629731366),(1010,16174424142),(1011,1761376),(1012,139104596893867),(1013,33853944816841031007166504),(1014,220455571390504),(1015,1013430877135569050),(1016,886437612163849164542370693178),(1017,14430027926),(1018,3514721),(1019,2892097),(1020,4612122917622981722144),(1021,103367400792108542871592982),(1022,1035951069262037025),(1023,120407060603014),(1024,13892829217),(1025,616566985867709923647262515232),(1027,508966138500579360),(1028,616566985867709923647262523424),(1029,4026990624),(1030,342313157588779048),(1031,139103322177696),(1033,3481903),(1034,508937546768842766),(1035,129204025663563),(1036,1761313),(1038,708169410360627974136431861792),(1039,1035951070201561121),(1040,9187577548518980026400),(1041,8892262990909343531039),(1042,56628540211214),(1043,9335174030109896728734),(1044,3416445),(1046,1139547611030438107),(1047,1139547609419415666),(1048,3800263490556664102922),(1049,68723436568618),(1051,63779392733266),(1052,1139547610090455154),(1053,1441220604194979857),(1054,503638508511097502809358146676074482122792),(1056,1346604327673872390),(1057,3416411),(1058,1139547610493419634),(1059,23879015370781403396653070),(1060,1139534415279677597),(1061,792357796619945124310748626976),(1062,96722330548270654896406560),(1063,124259512041586),(1064,86446239720617418101612566),(1065,13208413754460270542886),(1066,8634112177563386011744),(1067,118761685704851),(1068,8486340030308973068315),(1069,3481969),(1070,34456525938062699905761286),(1071,1135030266030686301),(1072,16107962424),(1074,1139547610761887858),(1075,3449203),(1076,9298244509318241452204),(1077,1035947773277192231),(1078,1035951071812124711),(1079,32989308665882),(1080,66527433523256),(1081,1121511768218574962),(1082,139104060448882),(1083,63779392602162),(1084,413),(1085,6490997545790706143291930548224032),(1086,1918659564040838266886),(1087,3947837442596651810822),(1088,6862832853051513225232),(1089,2213875027614258954266),(1090,1117021362931564587),(1091,3416435),(1092,164380478373928),(1093,1139542662825386098),(1094,1058472920454709362),(1095,129207784136843),(1096,1058466322848465038),(1097,1139543212648317098),(1099,175925887369248),(1100,1139544862318485724),(1101,66524144861216),(1102,111830102944390724457275474),(1103,139102919475402),(1104,139100906021032),(1105,11585073225236054728730),(1106,1121528813870317682),(1107,1117024661197520928),(1108,139103389278322),(1109,15034163232),(1110,58827899101234),(1111,16980476092),(1112,66526963761184),(1113,1139547610761625714),(1114,1058466323049865370),(1116,16107307057),(1117,14020088508102268911676),(1118,123155906789409),(1119,8486470663288824971398),(1120,7969961798984629567622),(1121,65892287042749350055206967),(1122,15168061554),(1123,1657393389933256752),(1124,837756402578964513),(1125,127008023109782),(1126,968389382498607239),(1127,264950301456979708518854885394),(1128,76171477058551791911370810),(1129,68727060520992),(1130,1396182411850997810),(1131,101711335620639),(1132,1414162721943052317),(1133,12987070831177367224352),(1134,1121530462801936498),(1135,127008694264015),(1136,75264635322574959376261330),(1137,1441218405239021600),(1138,1139544862251368668),(1139,136904366022770),(1140,17833685210871661313736710),(1141,9150666037732418633760),(1142,15168381042),(1143,1135043461243666545),(1146,517972787932512298),(1147,15435489319),(1148,43433930784799),(1149,986407080079573106),(1150,129208120189042),(1151,4026990640),(1152,136905573990569),(1153,819734300642762767),(1154,118209782145162),(1156,62127708831775),(1157,563003285842837578),(1159,213860313350159),(1160,1053963273782313166),(1161,3221569574),(1162,9335174018562608398450),(1163,1441220603993653277),(1165,503678055741790088286143465109240276279323),(1166,136903291977842),(1167,29319845736439718850330655),(1168,7708246677015855167254775164534840),(1169,1040449725517127830),(1170,1139528915842474134),(1171,139102919016562),(1172,1085494518957400233),(1173,9150666050928169631776),(1174,53332421484576),(1175,1058470170803519626),(1176,6510280736),(1177,7583760416),(1178,8671014676764995207282),(1179,32989308600346),(1180,30788406132753),(1181,1058459725509836934),(1182,118761685926023),(1183,6510313504),(1184,1035946675981140174),(1186,1008908577018429472),(1187,136901614297260),(1188,37783175023969513712836634),(1189,1121523865061081256),(1191,1121523315976364201),(1192,1121520564311597170),(1193,127007485247511),(1194,9335169523759611019379),(1195,1044962122311319758),(1197,1121530463808970968),(1198,1139547610493157490),(1199,11585037213481465954335),(1200,1121511768487010418),(1201,8523364151436311453834),(1202,562999985160060959),(1203,66528037232672),(1204,1630361895557636173),(1205,7583793184),(1206,986406526230118514),(1208,11437373169657520209951),(1209,1139534963089514610),(1210,1062978719844090062),(1211,1053928081825472543),(1212,8338914710249687531634),(1213,626472924513770032253898473670),(1215,4612203994514123972650),(1216,517946946456313882),(1218,8855364999162297057311),(1219,1139547609687883890),(1220,708172432675303145588157923360),(1221,224858516987944),(1222,202317723312173),(1224,571990864304198780211976994847),(1225,4206335084793312657414),(1228,287),(1229,86446239810705903323439126),(1230,198465338834984),(1231,1121528813870391410),(1233,37783211944482009621430304),(1234,43432857034774),(1235,139102919295130),(1236,1135039063265132746),(1237,931005871798895159290219675704),(1238,9335137998015014060238),(1239,4132561623149540081713),(1240,14943150779228091572246),(1241,9298240006267967348906),(1242,136355549470817),(1243,1139547609688113266),(1244,2332729673507765141262236626706454),(1245,1139547611030438108),(1246,34456525915544702910005271),(1247,9298240006267967594703),(1249,9187564043226314358990),(1250,118761685434451),(1251,113652235457531251960594505),(1252,7383693401798483610300884095459404),(1253,25994783138088232987738118),(1254,8855274910680699306016),(1255,32340942624702301068320786),(1256,1017933924591100018),(1257,1139543212648317114),(1258,139102650777714),(1259,409860003831472150),(1260,1288072926284996630),(1261,8855491060922825105507),(1263,76473708761182573218447475),(1264,136905372786872),(1265,123709487759474),(1266,409875400148271118),(1267,8671010164365583343730),(1268,53330340937759),(1269,34456636623030742931537938),(1270,11806479223655571611689),(1272,9335174016363585175666),(1273,4612231016110881308731),(1274,1135039055009390651),(1276,1666466566462398514),(1277,1504261105521385486),(1278,34155512067352049194631199),(1279,9335174029561348718773),(1281,1044962122311057576),(1282,136901546647641),(1283,12618090908207934595091),(1284,1121528813870358744),(1285,13872496542763081728041),(1286,1441220604195176480),(1287,1441220604195110944),(1288,1053963273782280306),(1289,1139547610493149365),(1290,1139547609687875765),(1291,432),(1292,108208048433055081739894822),(1293,616566986089566322167060824244),(1294,2170366398229017461856369264246802),(1296,6125552650300996912119509047181356),(1297,990912328974811250),(1298,1040445321497026649),(1299,139104597278893),(1300,9150593984536695742522),(1301,9335174026808475754610),(1302,10994750418568285085706),(1303,981886983817388059),(1305,129207314882767),(1306,1139547611030405336),(1307,837748699420688415),(1308,4612122907177755410464),(1310,139104932954331),(1312,13651153627726985224245),(1314,15089999668771979329568),(1315,13208413748962376736809),(1319,1585320401255899168),(1320,8486340029207381065789),(1321,139104396075225),(1326,1121530463137489065),(1327,1441220608355901472),(1328,11142108172536653242382),(1330,1139547611298889960),(1331,1950085029078229006),(1332,1053962165612404779),(1333,136904298946720),(1334,517964540790104090),(1335,96725207668329622987300878),(1336,106394770294026689950515216),(1337,265738768441663502),(1338,15975146110450277695502),(1339,118211392749703),(1340,1823996883291488266),(1341,1842004685268148230),(1343,14020966716625668972576),(1344,26038665265),(1345,1824007878944710662),(1346,27112407089),(1347,1139547610090717298),(1348,1441184320109928477),(1349,139102986346675),(1350,32039412254177976394047494),(1352,837756402579759239),(1354,10551947455322220896270),(1355,139102919475354),(1356,136904768725208),(1357,1121523865061097589),(1358,269898132273184108093777444874),(1359,517946396431958042),(1360,11807033199946923212832),(1361,14698496154),(1364,1058470170803470504),(1365,14020088509751536082989),(1366,17044175241230),(1368,37782510941182860168790047),(1370,215419400520867039493761458186),(1371,1837521980254511180),(1372,2176950014819271065606),(1374,1121528813870317779),(1375,11437499272096421175334),(1376,1121528813870399654),(1377,136904298954912),(1379,12987503185538090393632),(1380,792356586808438597562869219360),(1381,113260302041103),(1383,12617969311018801094687),(1384,7600896314770914394139),(1386,8264843959344266731547),(1388,1657386792527921249),(1389,120406858768467),(1390,164378196393990),(1392,1139547609687761010),(1393,1139539913509134509),(1395,1139543212648366256),(1397,8634112154473641828406),(1398,50031738830877),(1399,9150666051479267893455),(1401,4026925088),(1402,13577348635934797389872),(1403,1657391190910009447),(1404,179773641162792),(1405,1121528814205984944),(1408,1139544862318485692),(1409,24696987756),(1410,1139544860908757149),(1411,1630362445917470779),(1413,1837536825540755508),(1414,8560329700476840362167),(1416,136354475982937),(1417,1058470171944542394),(1418,132506251935759),(1419,138550948626493),(1421,1013430323420307610),(1422,927841589400092687),(1424,16980320444),(1426,129207314800794),(1427,13208337187767973437495),(1428,282266651374322594358569009170),(1430,9298276032309361516649),(1431,1823999082314743823),(1432,1062978719843827884),(1434,9298240006267967209642),(1435,58827831918618),(1439,13355924648408021327914),(1440,134704671678614),(1441,1139547609419292786),(1442,136351656583200),(1443,136347831410803),(1444,9150404784419448447030),(1445,10604380193),(1446,15200626076826045120544),(1447,1139531115805499549),(1448,16711835832),(1449,9298167939323515895838),(1450,1044962121572728967),(1451,136905574031544),(1452,139104932831416),(1453,120410617364555),(1454,183623744012319),(1456,8486430102296889712670),(1457,1017931725836279922),(1458,11437499272096421175318),(1462,463914196288331787),(1463,3062501829391696347142),(1464,9187564043226314096808),(1465,1040453024588947570),(1466,8265123242997524987979),(1468,117659959279639),(1469,1053944579600334891),(1471,1139547611097522392),(1472,11878727712),(1473,9187564045425672847533),(1474,819742001720664094),(1475,3948013091777675517969),(1476,136355549462560),(1477,1117019163639873575),(1478,139100838666354),(1480,11437373169657520111647),(1481,747734221765796387574675292166),(1482,175929444237344),(1483,11437373171306787553299),(1485,1008919576832638991),(1486,2147737617),(1487,1139547609754959986),(1490,58827899101210),(1492,66526963794007),(1493,91284894117785883143143462),(1494,12987052816778052313120),(1495,1837537373954220104),(1496,1824026575072108616),(1499,517973337956999210),(1500,20771641892937597656682705808196436000),(1501,1751932692720738310),(1502,1121530463808970936),(1503,416),(1504,1751930493697449994),(1506,131951059468320),(1508,1013430327178403985),(1509,4685796232327918672635962653196402),(1510,13872496542763753201720),(1512,1121528813869506649),(1514,891425031574052344718489354278),(1515,1396182408629731369),(1516,68725987041312),(1517,767614100285683726121861111835),(1518,16624648679264642234662918),(1519,2029376059480547147786),(1520,16624648679265192862998538),(1521,17833574498879822037737478),(1522,517286689366230118061172669833153459150879),(1523,921139219441970303187357696050),(1524,61479310120983581885907971940762877992),(1525,8195009592078595304595239553302568),(1526,222653185146895),(1527,14316033520725496619046),(1528,950361788171845811),(1529,238046415151121),(1530,1080966169043075104),(1531,1918659564041710747663),(1534,1414189110893436978),(1536,307045703770685282121968681004),(1537,9335174029561080242357),(1538,13429788193594314154028),(1539,15053101672080754696236),(1540,4125806661722910735585412702219999988033052682),(1542,7261399777570449922909246547361830),(1543,33853944816841031007215656),(1544,33853944816850376856051752),(1545,563008781253271600),(1546,10551947481162623221791),(1547,234214120738668559),(1548,1116992773615460380),(1549,9298276025712023183453),(1550,1441218404903288849),(1551,27504981055796855435386886),(1552,1121522765482541170),(1553,12765664862997775466522),(1554,183632065585222),(1555,13208332681419566997559),(1556,1196798353319429846262175928238086),(1558,16644489273),(1559,86867257516055),(1560,71032472508611136848978034),(1561,1139547609688113333),(1562,1116994974383554617),(1563,409868250168680467),(1564,66526963752992),(1566,200662080110598),(1567,9150638968851158327395),(1568,32038674240282247750041606),(1569,8855419042361449373723),(1570,8043708243427744768027),(1571,2515296122368783587787465577086982),(1572,1121528813870317752),(1574,12027736552154121953286),(1575,75264635367604908268863694),(1577,8043618185727237677083),(1578,139104932864184),(1579,13872514559911175979064),(1580,2029376062228789387274),(1581,1121530463808970967),(1582,166033839439910),(1584,1139547611097555022),(1585,13872496536165609562167),(1587,1139539913509404845),(1588,1117005969499996217),(1589,1139540462795194525),(1590,792375319070627035314632597536),(1591,111829881506892948957519927),(1592,9298244509318241558704),(1593,9150593986729276547159),(1594,1824007880823758854),(1595,70730646787462470421659686),(1597,13208386729564038815799),(1598,1360215734286155790),(1600,1080992565912535083),(1601,708177872841491411418101317646),(1602,1139543212648259791),(1603,517972786523103285),(1604,1139547611298496696),(1605,108203325485551235583762470),(1607,9298086840441269624910),(1608,13824679951),(1610,886435798775119776134854410298),(1613,9298140900131283918875),(1614,1058470167649075334),(1615,1135035761441079339),(1618,1504245711217672223),(1619,9335137998015014060177),(1620,16443433110),(1621,1819516375354712104),(1623,168777115385871),(1625,136905573949624),(1626,896339318646771018263444283420),(1628,990463861641951598581708652594),(1629,138546586230899),(1630,85765866643483),(1631,202318529044587),(1632,139104932864033),(1634,8486484144393913065499),(1635,1139547610359275727),(1638,131951998935070),(1639,916146359274931756155043266610),(1640,428),(1643,138554572242993),(1644,8486430074260350001227),(1645,517972784979566618),(1646,851282596570955932),(1647,120411020517526),(1648,131955220398129),(1649,7748434218219788238904),(1650,9298167939323516395550),(1651,1139531116342124698),(1654,11544100917),(1655,9335169515515353694236),(1656,120960977674442),(1658,118211393020039),(1660,1139514622124212257),(1667,563014282167197728),(1670,10470162465),(1671,11437526324480443850790),(1672,7584186416),(1673,136904298463389),(1674,136904298438801),(1675,9335151500564605853842),(1676,1179697),(1678,10552240204141474078734),(1679,9187564043226314375350),(1681,15032655903),(1682,175937967030304),(1683,32340684329751772506767375),(1684,139102919516314),(1685,134705275699360),(1688,1139547609620652146),(1690,321),(1691,136343468826656),(1692,111829918476946136319320103),(1693,1116992773749678110),(1694,1117024661197946937),(1695,139104932823213),(1697,11806479223651947700256),(1698,183632266838030),(1699,9298140911124588765262),(1700,1080977170870697999),(1703,9187564043226314096813),(1704,119856431841329),(1706,1013430325232271517),(1709,136905372786909),(1710,1139545412007174317),(1711,927827290380279867),(1712,57181517660198),(1716,7261399777570449922909246882938918),(1717,1139547611097555151),(1719,1139547611097440334),(1721,8634112156672665083962),(1723,11142315362309506523184),(1724,15053083657681976754216),(1727,1013431426891366433),(1729,108203325485551235583762487),(1731,563016480385097815),(1733,104576326557677776622018591),(1739,9298240000211928178720),(1740,9298240000217968279584),(1741,138546048884768),(1743,16106618912),(1746,136904298446881),(1748,69521278119894782356971552),(1755,9187564043226314449110),(1756,2176968032515577339926),(1759,76171514199764861837590708),(1761,4612231017211802509372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c6019836b12c5 0x32414a845f1511 0x2d2059c8790be2 0x1df43e583e50186) (w 0x180c20280e68263 0x32f416640e786d6 0x357c5d241658da6 0x59439f8ad105df)) (q (w 0x39c369801b0216 0x172401880010036 0x14ea073c6db0dca 0x42c16c416580b6) (w 0x42c21b80e685b3 0x10ec27a40e787c6 0x405885c886cf 0xc437280e70db6))) (q (q (w 0x1f62018c10b086e 0xecc13089230136 0x2c61ae86d106d6 0x91a018c03107c5) (w 0x26c09840e784f2 0xbc41b583b30762 0x3dc0d2413186ba 0x24a4018800107fe)) (q (w 0x351207bc01b0896 0x42c58a858d072a 0x14a20d2ccd10c3a 0x21e434981a51976) (w 0x12c36b895708d6 0xc422586e501ee 0x24243bc40f78036 0x2f2456541a58e8a)))) (q (q (q (w 0x169c08581170826 0x58c3e442f199a2 0xe543cd81b90e82 0xecc178809f014a) (w 0x17c40188001089a 0x69450b85cd10f2 0x1b520dcc01b130a 0x2eec54042f1934a)) (q (w 0x32441bdc11514de 0x15b413282f1014a 0xffc02586d70372 0x169c43c85f1046e) (w 0x69450b85cd19a2 0x401880f7130a 0x45c2d687ca8373 0x33442d388790be2))) (q (q (w 0x16c469874686ff 0xe5a1d1c10b1a92 0x1dcc5068163002a 0x29bc06781e319ae) (w 0x6e41bf83a3022a 0x173407b81a5130a 0x334450b85f10b4e 0x6c11b844d10f2)) (q (w 0xc400d839281ef 0x239207bc00101ee 0x58e1ff81b71a56 0x2c6c67880eb0649) (w 0x42c3cb84010872 0x49c018801b0002 0xc41a180eb81ee 0x15642548b0281ef))))) (q (q (q (q (w 0x19dc1ff896b051e 0xc407b86e110f2 0x79436541b78002 0x285c2e68a3711a6) (w 0x1b8401881b7068a 0x3de07b801b01d6 0x2c0c36284ab0d95 0x1e4c370812f068a)) (q (w 0x21e433b812702c6 0x4018801b01ee 0xa5c2c3400181d6 0x1dec64080318252) (w 0xb0a075ca170e66 0x23ba000c10b0002 0x202a07bcd3d04c2 0x18cc3964163962e))) (q (q (w 0x1d420dbc72b0e4e 0xb3417741b9883a 0x1d445ba8c2283cb 0x1d7c09686f685df) (w 0x28bc0db81e50eaa 0x30f2096ccd10c6a 0xbec4e48c37001a 0x35cc527830b00a2)) (q (w 0x1cd439687310e26 0x21e431f872b0e4e 0x1cfa1bfccd10b4e 0x33442d38755182a) (w 0xa3c46b82588747 0x3cc58285570436 0xdc003802106f2 0x1cea01bc3af0756)))) (q (q (q (w 0xd4c01b87510ba2 0xde66886350756 0x30dc2498057188d 0x6e44b48109167e) (w 0x1d441908b750e76 0x26c01b87b110aa 0x132c29e83a31336 0x11244d68cd10b4e)) (q (w 0x42c17b8930806f 0x15e66886350b4e 0xe8c02b832105dd 0x26b436b8cd10c6a) (w 0x199401b80010892 0x16ca01bc001177e 0x1c6438d871518a6 0x1994096837f006e))) (q (q (w 0x422489ad177e 0x277a01bc4cb0a7a 0x2b202bc0010892 0x269416680af00fa) (w 0xbec20d800d0716 0x1cb439887131ae6 0x1062079c7270e6a 0xe5c5d6835102be)) (q (w 0x1bec0ec81dd032a 0x34c3268a730dee 0xb3402d88590192 0x1a4c31f80010216) (w 0x4b650b85cd10f2 0x42c39f8ad103c9 0xb340968ad48373 0x15c079812d8372)))))) (q (q (q (q (q (w 0x321c54041b98002 0x5c17d85750eea 0xc141928ca5000a 0x34c0678a7307c2) (w 0x2694166805b0186 0x2eda0f2ccd10c3a 0x1cf40ca843d0f76 0x1aac43381e50e7e)) (q (w 0xdea0f2c91106a6 0x2e6c643839702be 0xd4c0f2875f0eba 0x42c0dc84071222) (w 0x33442d388790be2 0x15c0798a170b9a 0x28720dcc001006e 0x27a45db826704f2))) (q (q (w 0x155c2a9828f0952 0x138c10281fd09f6 0x101c488835309d2 0x1c8c38f8aeb025a) (w 0x3cc0dc871d0e36 0xdc02b86ab10ce 0x34d41d340378002 0x1bc2096c73501e7)) (q (w 0x228c0598d5f00be 0x28bc0db8ac9018e 0x18d443c85f1046e 0x17e50b858f19a2) (w 0x291c2fe81ab0bd9 0x188444d88e30f9e 0x1cc461a872f1ae6 0x8dc39587270e6a)))) (q (q (q (w 0x1aac32a88790be2 0x3e40008bbf0cca 0x35c2d9405f80be 0x6e62bb8738836f) (w 0x1d4c3aa805b003d 0x6e440e8237036e 0x33442d3823700be 0x10ba00fc0010216)) (q (w 0x17e150858507ea 0xaa427f822109c9 0x2eb452381b100be 0x1cbc6b9889b11c6) (w 0x14f439387350e5a 0x195443c863f0be2 0x21f20d8c6ab10ce 0x5640b0830f013a))) (q (q (w 0x10f46dc82910526 0x1bdc60c88e30fc6 0x17c411b80c70dea 0x163c355858910f2) (w 0x5660598201142e 0x238c2ec843d0edd 0x13ec2ab828f1016 0x24441a984e909ce)) (q (w 0x1aac43388790be2 0x101c0ac86ee82c3 0x6c410080b302c2 0x15c5df8665003e) (w 0x7e29e8001006e 0x30dc62340379046 0x42400784990926 0xe2c1de40b393ae))))) (q (q (q (q (w 0x24c422a82f70606 0x2cc182834105ba 0x169c31a86550cca 0x1aac5df892d008e) (w 0x1dd40848cd1087a 0x408587590ede 0xbcc2e441598996 0x58600283270682)) (q (w 0x1943e88d5114e5 0x33442d38161008e 0x14f4000815905f6 0x19601b8057003e) (w 0x1d7c1a38b870d81 0xf2444e41618ea2 0xb7420b88b108aa 0x199405983050682))) (q (q (w 0x2efc496865510ce 0x2bac15880470d56 0x19438e87190e3e 0x4085816102b2) (w 0x15c00f84cb0a7a 0x8044af4065806e 0x602059ca170b1e 0x1d4c667843d0a46)) (q (w 0x1b5c1d986df0166 0x219c04d80a71262 0x8043558db90caa 0x14f4000815904c2) (w 0xdc0328057003e 0xc8466d875e82b3 0xdc02b806502b2 0x1dd4442849880cb)))) (q (q (q (w 0x32467783e082b3 0x2640b941618186 0xd0432d861105ba 0x11c01585750af6) (w 0x1f2c08a80a5013e 0xc141d686d702c2 0x169c1e383310996 0x564355865519a2)) (q (w 0x43b78775087a 0x5660618d288133 0x23620b0ccf505f5 0x32a42a941b1842a) (w 0x12a40d886eb080e 0x2bac24c84930332 0x45404d800f02c2 0x169c1c581590f96))) (q (q (w 0x56650b858f19a2 0x6662be81bf092d 0x56636f81590b91 0x56418283ad0b91) (w 0xeb4182819882b3 0x1b7c04e86d70952 0x25c400a816f115e 0xa3c14882931b72)) (q (w 0x226c47182610fc6 0x162433281590402 0x21e43558bbf0be2 0xdc03280990002) (w 0x1bca00fc01f00ae 0xde06180c91236 0xfaa00fc01f0db5 0x226c47189ab09fe))))))) (q (q (q (q (q (q (w 0x1f7c032c713186a 0x1cac43c85f10d26 0x439a872d0e66 0x310a04cc01f0a7a) (w 0xb3412841598aa2 0x56600f81a502b2 0x42c0ac881d0e75 0xd8a0acccd10b4e)) (q (w 0x9ec3e44199813e 0x2a7c04e80290aea 0x42400789b50e46 0x1d643bc878f01ae) (w 0x21e42f88a170216 0x17220d8ccd10b4e 0x30020dbc2fb19ea 0x24cc57b82910526))) (q (q (w 0x1c64390892d114e 0x443c86770e3a 0x2f8c0e581148373 0xa44149801502de) (w 0x98447187e31b72 0x6dc0dc82011136 0x169c43c85f10362 0x4355858919a2)) (q (w 0x27c1948a8c8363 0x6e60078a6d1b16 0x12a428f822f04b1 0x54c14780fb04b6) (w 0x214c4b5893315ee 0x21e433b87f305ba 0x1b5c2fb86ab0caa 0x4244eb809b0372)))) (q (q (q (w 0xc843b2875d0ec2 0x56419881b10ea2 0x14f40008cd10c6a 0x26604c848f003e) (w 0x3ee2248b130349 0xb3406980cf0159 0x8dc17d800d134a 0x18ea0acc38b0e82)) (q (w 0x3ea0d8c601175a 0x400f80990d2a 0x7962248b12837f 0x86e0df801f0b95) (w 0xc6424f84a9099d 0x21e423686770436 0x3ec0df875d0ec2 0x26400f80010892))) (q (q (w 0x3ee00f89b48133 0x1cd439980650e55 0x19643c86930be2 0x1d643ba80b30e45) (w 0x13c2b982148167 0x275c04b893312be 0x1c7c38e87190562 0x1b8450b858f0216)) (q (w 0x3ec29e80650166 0x259c00f80010132 0x3ec03280b30dc2 0x400f80990a7a) (w 0xa44102883080cb 0x25ac4af804f095e 0x1d840848c8b15ee 0x1d7c39687650eba))))) (q (q (q (q (w 0x21e433b80650ea2 0x285c2c786ab0caa 0x196000801f0132 0x12fc0ac874b1261) (w 0x40d28551034a 0x10f40c040b3803e 0x1b5c04d83b30dbe 0x2cc49540fb9262)) (q (w 0x1da2059c001003e 0x2be417641099442 0xeec00c81e90452 0x226c4718c391356) (w 0x25143f88c8b148e 0x1cbc6b98713186a 0x17c439a87310e66 0x1aac32a88790d26))) (q (q (w 0x139427d88e48033 0x31c21e8201080e 0x219c3b787750e46 0x31e50b858f0d56) (w 0x5663b589670e39 0x1264148804f1539 0x10457b818182ae 0x2bac6458b7b114e)) (q (w 0x21e419886770e3e 0x4355865502b2 0x30e407d8db8834b 0x11b40d2820104c2) (w 0x6406381590dc2 0x19540598331136a 0x7c04c86ab10ce 0x6603283c70002)))) (q (q (q (w 0x2bdc0ca818112d5 0xb6419888790cee 0x1d8401b8c8b022a 0x1d7c39687650eba) (w 0x1941e3801910aa 0x169c32a88670cca 0x26466886ab177e 0x1caa00cc001003e)) (q (w 0x19639b801f97b2 0x1d6404ccbd90f01 0x24dc13387ea8167 0x283452f854714f6) (w 0x13f40c281bd052e 0x17c4265830d0eb6 0x31e43c869d0c7e 0x31c6a381870e8d))) (q (q (w 0x19405982fb001a 0x1cea063c8790d3a 0x169c3a8872d182a 0x35c2fa40fb99a2) (w 0x1d6c6a1871882b3 0x31c059879902b2 0x21e42f880fb00ca 0x19e2059c0190002)) (q (w 0x30c03e83df040e 0x24bc15c89a5059a 0x8dc17d8005016e 0x282c52240058892) (w 0x17540028713186a 0x106c27e81bd14be 0x1cd439b872f0e4e 0x21e4349863f0be2)))))) (q (q (q (q (q (w 0x400c86ab10ce 0x29fc56d8876800b 0x30c134850103fa 0x4a40ba82cd03b2) (w 0x17c43c08745141a 0x31e11b88790d3a 0xa5c09489af0a8d 0x2eb437384fd030a)) (q (w 0x1a7431f84cb091e 0xfcc60740fb90f2 0x15240acc54704ce 0xa5c506812914be) (w 0x31c07d87470672 0x1a742f884cb091e 0x80446a40c790f2 0x303a07dc7710e4a))) (q (q (w 0x297c0c0c54704ce 0x13f40c28297141a 0x1e6430a85bb01f6 0x17c42658005018e) (w 0x162443c869d0c7e 0x123c05980190d56 0x99c60840058002 0x4a452f85490a8e)) (q (w 0x1d9c27e8297141a 0x14059c72d0eca 0x6443c85f10d3a 0x16c2002c4cb091e) (w 0x1e043ac8c1b01ae 0x1cd43c082971626 0x2f640f2872a818f 0x31b45f040fb8e6e)))) (q (q (q (w 0xa0c14882930052 0x5842dd872511c6 0x320c4eb8c390dae 0x17c4085875b1936) (w 0x162466885a710f2 0x58650b858f0d56 0x283452f81590a49 0x58427e82970252)) (q (w 0x2c4c43c869d0be2 0x123c22480c701f6 0x17c434e80b30002 0x132c247801910f2) (w 0x2f943e04005800a 0x17cc2f186311052 0x1b9a059c2970be2 0x149c29540c78032))) (q (q (w 0x1ed433b86930776 0x1cbc23684fd10f2 0x3ee39a87330e6e 0x6c43a38b1302c1) (w 0x1dec43c863f0cee 0x123c22487710f02 0x234c3ab415981f6 0x61e46986e082c3)) (q (w 0x1400080fb02b2 0x24fa002c6db0032 0x28e207dc5d31762 0x3ec10388e3148e) (w 0x297c4e384e5010e 0x17ec349865510ce 0x13f441b88790d56 0x1cdc3978d73142e))))) (q (q (q (q (w 0x12c424a40fb8e6a 0x20c44e741598322 0x22b406980cf03fa 0x5643ba8885174a) (w 0x1dd421e8bbf0cca 0x3ec06382970ede 0x5660008019000a 0x1a741f982650301)) (q (w 0x21e409485251016 0x2f8c5d24181852e 0x99c2a381b30302 0x4a4405869d04ca) (w 0x132c17d800d10f2 0x271c406400d852e 0x99c5558aeb0e3a 0x19541f9826104ca))) (q (q (w 0x202c0c086930d3a 0xa5c43c86ab0a4a 0x56427e800d09fa 0x1407d84cb018e) (w 0x2eba006c0010032 0x22ec11384ab0182 0x19dc3b787750ef2 0x1dca060c8790d3a)) (q (w 0x10f44e340c79772 0x370c3b58159901a 0x151c1f981b3018e 0x30427e8a5f0a4a) (w 0xa5c0948a0d02ea 0x1a4c34e86550dce 0x3443c86ab0be2 0x1400c800101f6)))) (q (q (q (w 0x5d44b4880c801b 0x1a7c52f89c71556 0x1a7432a86651016 0xa5c09485f10d26) (w 0x13f443c86ab177e 0x1cb43b2875d0ece 0x1400688550ebe 0x1262002c0010032)) (q (w 0x2f9c1398495180a 0xa4c2c286730d1e 0x3635588670522 0x340bb816f01c9) (w 0x6621e880b0bce 0x1f2c08a8b2f0931 0x2f9c102827504e6 0xa4c2c281490d1e))) (q (q (w 0x219c66885a70522 0xecc1a540c18d56 0x15e02b86e6818f 0xb14539805b0795) (w 0x301c24c40fb800a 0x10f40ca8585160e 0x7741a486c50d86 0xa4c07d85e703c2)) (q (w 0x15c26580050522 0x1b4c0008bbf0cca 0x2bcc1a48d1880af 0x135202bc00500ae) (w 0x1b7407dc46d058a 0x2f34370416f8dc2 0x1b34206855709f6 0xa3c43c86930dba)))))))) (q (q (q (q (q (q (q (w 0x21e433b816f052a 0x402b86e51b3e 0x11202bc6d3000a 0x15c3734045828a) (w 0x151c0ba8c1080af 0xa5c0948a0d0d3e 0x1b9427e8a5f0da6 0x15c43c85f10d3a)) (q (w 0xe20a2c48f0996 0x56436e416f8802 0x195443c86930dbe 0x151c19681b30d56) (w 0x1a7c34e817504ca 0x13f443c81291016 0x51437286d3052e 0x1b5a0a2c0570002))) (q (q (w 0x12c3d081490d36 0xcb40d986e10dba 0x1a740ba82650a8e 0x4a4405869f0d26) (w 0x1b4c14b84fd10f2 0x40a280050dca 0x7f450e400580ae 0x15e3e5886f00fe)) (q (w 0x19dc4b580fb1265 0x1274369414590f2 0x1bec1b28ce682b3 0x60606480c30f02) (w 0x64619d8ce70de5 0x6042e4836b152d 0x140ac80c30da6 0x64400283648303)))) (q (q (q (w 0x1b4c0c080c30192 0x444047415982b2 0x564373408f8a6e 0x25b405b82fa82b3) (w 0x60622388a8816f 0x33442d386670f45 0x3ec39e40f581ea 0x35241668b950f92)) (q (w 0x21e433b85f10216 0x15b20c8c999022a 0x40c841a58766 0x6dc0ac86e501ea) (w 0x1d720c8c0010dca 0x26c37089e3028a 0xa4c1338bf6828b 0x1b844b589330522))) (q (q (w 0x6440a286d7013e 0x33443e585a7022a 0x1b9407a80050002 0x3d45c481590da6) (w 0x233400540f582b2 0x5164e8803306d6 0x202c0ba809f03bd 0x4a43e5893710de)) (q (w 0x824657811482b3 0x169c03f821f0323 0x334440587cb10de 0x3d43698297093a) (w 0x10a0d8c005046e 0x10e1f486750766 0x17c43698c2d1419 0x6c407a81b390f2))))) (q (q (q (q (w 0x15d454282168363 0x17c452f804f17da 0x101437d41b790f2 0x6fc05b87e6837f) (w 0x108205ac0c3016a 0x18743a282bb0222 0x2de3b2876f19a2 0x2dc18c866f07c1)) (q (w 0x2de3b280c3078e 0x2dc0dfc8850b0d 0x285c09486d7046e 0x2de14b80c9016a) (w 0x23c3a28319037d 0x2dc20083e1060a 0x8dc1e3876f0df6 0x285c09486d70186))) (q (q (w 0x23e14b80c9016a 0x19ea05bc447109d 0x2c9405b41bf852e 0x1b5c04781bf0daa) (w 0x406180c9016a 0x3d436981b1000a 0x5d40d58268811f 0x17c413f8a0f043e)) (q (w 0x13bc2d0859f0bca 0x2d614b811302d6 0x288c182805b108d 0xec4548840505ba) (w 0x2d404d896d117e 0xdac08582370662 0xecc27d89a2816b 0x1edc47d836f07ca)))) (q (q (q (w 0x111c482800b07ae 0x1d140198145119a 0x2d61b58297016a 0x13ec3c383e50a91) (w 0x7dc06d84f7088e 0xdac2f2882904fe 0x26c1df88fa816f 0x1d9405b85a10226)) (q (w 0x2ca205ac297016a 0x24dc0ba826500fe 0x4a440587cb10de 0x2d614b8237016a) (w 0x23c05a81590dad 0x411b86d3052e 0x6cc0d880f5000a 0x2941e7400581ea))) (q (q (w 0x1abc17283330ff6 0x18d4316861d0b4e 0x348c002408f99a2 0xccc08789e4816b) (w 0x1dbc3ac87450ff6 0x18d431685a70dae 0x1b7205bc81919a2 0x23c36c40db8002)) (q (w 0x2dc40c86d701b6 0x11e436a8001000a 0x152a047c0b5000a 0x248205bc3d3102e) (w 0x108207ac2650a06 0xb2c26a410f821e 0x49c17083b30ad2 0x1e5c37086e708da)))))) (q (q (q (q (q (w 0x1e4c43c86770216 0x1405a80db0dca 0xee434887e0828b 0x27cc14e80f505c6) (w 0x1b4c14b89ed0f82 0x1a4c2f884ed06ae 0x285c2c788790d3a 0x133c29f83ee81eb)) (q (w 0x1a4c33b86d701ea 0x1b84236881910f2 0x1b9415b8793028a 0x1406d80b5011e) (w 0xd941ef408f8db2 0xf6a07ac4010186 0x10041d08353184a 0x206436b82e5021e))) (q (q (w 0x1b54668862d0c3a 0x2d4085879701b6 0x2d412b808f000a 0x2bca002c0050216) (w 0x23e57381d7074a 0x12f405ac51714c9 0x704039810681b7 0x1f2c4288dbf0186)) (q (w 0x256c04d8233070e 0xf0455e83ab1892 0x146ad8cd10b4e 0x1cac14b875a80e7) (w 0x13ec40584e306aa 0x219c624895b04b6 0x255c21d88ab0d56 0xd3406d80730dae)))) (q (q (q (w 0x2dfa087c0050902 0x51624089570782 0xd340a280731385 0x1ce002810f0896) (w 0x111447e8a1b12e9 0x1c17c410f8a1e 0x14e44bd89471a2e 0x1e2408533144e)) (q (w 0x171a0a2c25b1701 0x56642f8b171012 0x56408380c30cfd 0x31c411b81c50b5e) (w 0x5142638afb10d2 0xe041ba8533000e 0x143445283c106fa 0x42c2408073021e))) (q (q (w 0x14d2003c44d000a 0xb741d78517049e 0x30542d2861b034e 0x1b5436c805b0da6) (w 0x10c41b140738782 0xe445ae87390fa6 0x18740858931072a 0x169c4cd809f014a)) (q (w 0x1cc2e586d719a2 0x1400383e3089a 0xa5c0598b9480e7 0x1d0439387471a8e) (w 0x1d8414b89fc8167 0x1cb439d87510ece 0x43e0f682d4820f 0x1d5c3bd805b0a0d))))) (q (q (q (q (w 0x30542cf8182828b 0x1b64226852103c6 0x1ce20a2c6d3028a 0x2ce08381450166) (w 0x2ca0a2cbd90e6d 0x1ce003800500e6 0x1ac059c7b1136d 0x247c1f280b280d7)) (q (w 0x1b64369806b0dae 0x3524125406b8db6 0x1fe2059c10b0ef6 0xb343a3415983c6) (w 0x2cc06b815902d7 0x5843ad40b3828a 0x41c059872b02b3 0x14003807300d6))) (q (q (w 0x1ae12f810e800f 0x19b42ba82e91949 0x199452780511392 0x30dc31f85a70c3a) (w 0x21e4668830b177e 0x1cbc3938d730e62 0x5c4006805680a3 0x10f432a86650032)) (q (w 0x1cf439f86ab177e 0x35c18680050a42 0x132c29e89ad00a2 0x35c0b5400d8892) (w 0xfa42d84051828a 0x51406b8051052e 0x4dc1f3400d801a 0x111c47640518216)))) (q (q (q (w 0xf944db889900af 0x59c36b8051123e 0x1ce0a280518a16 0x67a028c0510dcd) (w 0x18d404d83b3138a 0x19042f4878d11b6 0x35c12581230b42 0x2ac436b83e9052e)) (q (w 0x1c006807300a2 0x2612003c6d9000a 0x3600386d5061a 0x3439c89090ead) (w 0x2192003c6db000e 0xf0455e400d897a 0x2d52028cd5b07be 0xf045a0407382d2))) (q (q (w 0x29740a840b398b6 0x41e135850b1a62 0xdf429d84eb12b5 0x1a02087c48112ae) (w 0xecc586412394ce 0x19245ae879f05ba 0x16c08a87bf0c3e 0x4de24080510186)) (q (w 0x1204047844b1385 0x27845c18946828b 0x112c02d8a7303ae 0x1b4c00381371386) (w 0xf042434137800a 0x14403987fe82c3 0x1d1c4018c8f0902 0x96c4f0416182c2))))))) (q (q (q (q (q (q (w 0x17c43a3816b941a 0x4dc0b08879028a 0x4de3698005000e 0x16c0f1812309a9) (w 0x51623586e10247 0xbfc194860f062d 0x2d7419b879f085e 0x2c30f8649004a)) (q (w 0x78c29d836d14ce 0x51403986e100b6 0x1c2478137078e 0x48c09b86e080e7) (w 0xb74230412388d6 0x78c533861f16ba 0x48c225805b0dc2 0x2fa2039c13700e6))) (q (q (w 0xa4c13a83d503da 0x1b845ca82970522 0x1b4c2268521091e 0x219c43c85f1026e) (w 0x48e00282cd0d56 0x15bc01d83951349 0x1b5c1e3853d0dc2 0x29453d80628077)) (q (w 0x2963bd8467030a 0x1ddc184832d092d 0xed414b827707f2 0x2942b78b950c02) (w 0x18fc2f883c70076 0x1b5c16680c910f2 0x1cc5df86650246 0xee09b86d3000e)))) (q (q (q (w 0xa3c14b86890e8d 0x1d0443c85f1172a 0x1c00281370076 0xdac0b2403b8da6) (w 0x1341b2831480e7 0xc7c47e800b02d2 0x253c4e889511552 0x43c508404d888a)) (q (w 0x1b82052c04d00b6 0x14052805b0082 0x1ce003803b00e6 0x1d1c40183e51421) (w 0x18da052c04d020e 0x3261f284071abe 0x12a4509846b100d 0x261c4328151051e))) (q (q (w 0xecc0f180c915c2 0x32628580e114ba 0x1d0406480bb0e8d 0x134039873f014a) (w 0x1429086d30076 0xf044a0403b800e 0xec002804d86be 0x34c17a4007800e)) (q (w 0x169c02d82cd0c9a 0x1b5c43c8cd10c7e 0x1e36a86d3000e 0xdac28583c1189d) (w 0xf8c00386da8077 0x1ce4198770800f 0x21e433b868715e5 0x14d407e8cdc814b))))) (q (q (q (q (w 0x34a41af83890982 0x100c51e85170d12 0xa4c61440c98782 0x1044b580d300aa) (w 0x21e42f8806b19b6 0x3f65f78abe81c3 0xeac49e83830ce1 0x1d02083c35f11c2)) (q (w 0x1eda087c74711a6 0x48e6ad8a33157a 0x21da09bc3b30815 0x434530414589f6) (w 0x57407385b682c3 0x206436b80a7021a 0x224461882fc81cf 0x1fc110819082cb))) (q (q (w 0x2cdc5d287cb0b4e 0xd1c35f416999a2 0x28c04e89ca8307 0x25fc2664191814e) (w 0x91c02a82a6833f 0x69e35585890b1a 0x80c0fd88cf033d 0x32541238c7708e2)) (q (w 0x1cc4389872f02ba 0x67e35586550b12 0x154123885d0489 0x31020d8c02702ba) (w 0x16dc412802d0356 0x6ce04e80a30222 0x177c08981b1022d 0xd5448541138f7e)))) (q (q (q (w 0x1cac10687368363 0xa040c580b6837f 0x1d4c3978a51198a 0x3c418f8aa2816f) (w 0xdb404583aa81e3 0x2a407187628117 0x309c5b68b971326 0x177c247815d05ca)) (q (w 0x7063558655142e 0x10ec24c8305113d 0x2360ca808d06d6 0x15220e2c43f09d1) (w 0xfdc14f8565140a 0x2a1a0efc8790d3a 0x12620f2c83917e2 0x219c274835316b6))) (q (q (w 0xfc435f41e98d56 0x1b5a0f6c6cb0d6a 0x31bc22241fd9032 0x191c13e42098876) (w 0x85600286ce841b 0x2734004874b0209 0x8541308967178a 0x85c4b38760842f)) (q (w 0x3cc10bc6e500ce 0x115c235808e81e7 0x2e2c3b786ab0caa 0x274c21d823701e6) (w 0x202a10dc067042e 0x27d44534227852e 0x86c11b86d312ce 0x2a42c0422980ce)))))) (q (q (q (q (q (w 0x8a611486e4845f 0x1b2a119c4430bd5 0x9843ed824b868e 0x89c3ed87a8849f) (w 0x984114821b049e 0x8a60048a28844f 0x7ac23a86bb10e2 0x18fc58b81bd148a)) (q (w 0x1c9c44d88791016 0x7ae130872f0e6e 0x9143f18ab50dad 0x1b2c5b6815d0012) (w 0x2c5c14b87990ee2 0x7640ee85f10bbe 0x226c43c8a171016 0x85411b81eb0fb6))) (q (q (w 0x1b6c11382610436 0x49402385b683d7 0x7aa10dc0c304f2 0x86c16b41eb80ce) (w 0x91404d80a9044f 0x285c2ef815d0fc6 0x93e13088ff03ba 0x26c05481dd044d)) (q (w 0x177c12288ff0482 0x7ac3724227942e 0x9461a48b4a83d7 0x285c2ef8b790489) (w 0x212420681a484af 0x273212cc261034b 0x96612c826112ce 0x12f44e9844910e9)))) (q (q (q (w 0x96610a81eb04b2 0x1b2a133c3490d75 0x1f6c1338a0d0692 0x17c44b3884b04c2) (w 0x9640f5823710f2 0x15c4139824e83d7 0x91404d86d30436 0x57450b85df0482)) (q (w 0x7ac0fe8127042a 0xd2436141eb84c2 0x7ac36e421b83c2 0xd2455041eb8dca) (w 0x27e44a04259852e 0x1545c942698a6a 0x2e5c0548b9284d7 0x9cc13ac15d048e))) (q (q (w 0x9e611b82c284e7 0x20943e380290c49 0x9d45f4427b8e5e 0x89413d82010526) (w 0x78c4b5806b1266 0x177c2e688790be2 0x1b843558867142e 0x1484247856b0dae)) (q (w 0x261a13ac1eb0a7a 0x24cc147825b173e 0x9d4370827f92d6 0x2a42ba428383d6) (w 0x21040cd429d972e 0x914014800f035a 0x20943e38abf0482 0x5545f4429f82ba))))) (q (q (q (q (w 0x8041498abf0522 0x78c351829f0e5e 0xa9e0ae8d608543 0x1a8a141c0670505) (w 0xfb214fc1e3053e 0x97413d42b1878a 0x2fd40f1896b00d6 0x173443c85f10e66)) (q (w 0xf0c134427b942e 0x7ac660828284d3 0x3c2ba427584ea 0x5744128b97048e) (w 0x9f40c68be90afa 0xb1c12f825d08ba 0x8040fe81e30542 0x9d41e286048543))) (q (q (w 0x2a6a13ac1eb0506 0xd4c22c887708d6 0x26c1d783ab05ba 0x195450b85df048e) (w 0x234c38842838d56 0x366c37042b78e1a 0x9ee247827b04ea 0x62c18284a90945)) (q (w 0x3394419890b0ace 0xd544a480d70e0e 0x80426f81fd0aba 0xae6033827a81af) (w 0x21e42f882a10ef5 0x285c2c785df0b9a 0x122a15dc6ab10ce 0x177c0fe809b0142)))) (q (q (q (w 0xd640e242d58b1e 0x16142be85750ca2 0x49c68988c8838b 0x1c4464d852e85af) (w 0x35fc21c42d983fa 0x230a170c127078a 0xb6616c82971a26 0xae413a82d705c2)) (q (w 0x344a171c12703d6 0x11742ba42e98282 0x2fbc1238b970152 0xb8e171827a85df) (w 0x30c16a88f7048d 0x80415d82971302 0x177c13d82e30da6 0x7ac290848f142e))) (q (q (w 0x25943ab427584ea 0x12dc2b342bb91a6 0x1dc40e0874685c7 0x16d4009823285e7) (w 0x20940c98bef00ba 0x2e5c11382cb0f8e 0x17340fe812702ba 0x1aac32a8a170bbe)) (q (w 0x7f424781c10216 0xba41a28d0c8027 0x7ac15c827b1b4a 0x4c09a86ee80bb) (w 0x1b72009c1fd0382 0x1b4c09ac6d50382 0x9d413d81fd00ba 0x13c5e080fc80bb))))))))) (q (q (q (q (q (q (q (q (w 0x320c3ad89d702ba 0x2d4a07ec7110ee2 0x1174123857d1782 0x5740ec81dd04ba) (w 0x36a40948a0d052e 0x1b4c1008b1301fa 0x1efc2e688790be2 0x35ac50b858f0bbe)) (q (w 0x3f60f5805d0892 0x35ac3968b1300c9 0x7ac02e84490467 0x1d440ef80dc84eb) (w 0xfa4232867483bf 0x9ee43c869d0be2 0x1f415cc1df0db6 0x71c2be82470b32))) (q (q (w 0x96c12e898108ba 0xa5c41981d903ba 0x2c4c3738129141a 0x3f408582750402) (w 0x17c402e84491ad6 0x285c2c785df10f2 0xa240f540fd83d6 0x31843968737003e)) (q (w 0xcc402e81eb01fa 0x89412f8272803f 0x173457985e70f8e 0x92a139ca170bbe) (w 0x47436b827303c2 0x1741988c610ee2 0x10ec153411d83d6 0x237429986dd08d6)))) (q (q (q (w 0x474506825b0a1a 0x21e42f880fd003e 0x1caa00fc1eb046e 0x3f639687370362) (w 0x1741a18067003d 0x2fbc14e8246803f 0x1c9c1728334823b 0x6c6668861d0e5e)) (q (w 0x2afc5cb890f17dd 0x1d1c3b8815d0a6e 0x2e5c117824684e7 0x9740c981c7150a) (w 0x9cc50688330252 0x173443c85f10402 0xc140d88a170bbe 0x13436b80f1125e))) (q (q (w 0x11244e9801f03d6 0x77a0d8c27900ba 0x91c03e859b04f6 0x64c0e38981150a) (w 0xa5c094825b04ba 0x8043738a0d1066 0x177c43c85f100ca 0x6c436d810b142e)) (q (w 0x11244e981eb04f2 0x30840c9c06700ba 0x17fa0d8c1eb003e 0x61449884430606) (w 0x1c9c39b8c27164e 0x21e431f872d0e5e 0x18a0efc6ab0caa 0x7042c2875d030a))))) (q (q (q (q (w 0x97c12e81d90daa 0x77c1798a0d0252 0x21e431f85f1091e 0x6c436b8193003e) (w 0xa9c410875c80c7 0x22cc21d846b051e 0x274c285808f10ca 0x7ac02e8063097a)) (q (w 0x309c39340638326 0x19c031408f8e5e 0xd243ed828680c7 0x21e42f8826904b6) (w 0x4720c2c6ab10ce 0x20cc506845d038e 0x1b5c37382970252 0x163c3698201030a))) (q (q (w 0x285c2f885cd0bbe 0x7ac22489d310f2 0x476031801f00ba 0xaaa006c4090019) (w 0x10ec1d441858786 0x19540c286d7011e 0x18c02e801f0d56 0x64e08e823703d6)) (q (w 0x64c0c281350dad 0x7c02e81eb023a 0x574123411d80c6 0x177c4618cc505aa) (w 0x26040618201142e 0x1b4c37382971a26 0x29ac00f8449135a 0x174031811d024e)))) (q (q (q (w 0x13ec46e413583d6 0x23c39b843b0a92 0xf940068b1703fa 0x195443c869d1586) (w 0x49c11b8d130d56 0x4d4031805d023a 0x2da0c2c1eb003e 0x18d40c282f30026)) (q (w 0x285c668869d0b1e 0x2c5c3cb83e510f2 0x4d40068d131586 0x47409381fd14d6) (w 0x7ac02e801f00c6 0x4e1fe8038801b 0x7e1d387f7028d 0x7342c08027153d))) (q (q (w 0x2afc5eb8a750292 0x2a405082930522 0x17f40fe88ff0bbe 0x24cc0f18201142e) (w 0x1c3c5c2870d0e02 0x144c39a405d846e 0x2de4b386e080c7 0x97c12e829309f1)) (q (w 0x234c08ec96b0d56 0x123c05b87791266 0x18c100800d089a 0xb240e68a7480c7) (w 0x122c061886f153e 0x163c04d80a1157e 0x7f450b85fd0bbe 0x3bc2f741358402)))))) (q (q (q (q (q (w 0xa5c2fd85df0b1e 0x98409a86d281df 0x18c006801b00ba 0x16041ac84e8828f) (w 0x91c2da815b087e 0x63416a81490afa 0x21bc13e845d0186 0x9742ef858f10ce)) (q (w 0x285c35582c704be 0x51c39a8201026a 0x123c02e806303fa 0x176006801b089a) (w 0x8dc09682550e69 0x18e265800d089a 0x1d9c36580090b91 0x3074096cb170e22))) (q (q (w 0x17c41d388e31a86 0x3400d806310f2 0x99a031c05d0dca 0x17411b8c350fb6) (w 0x350c373414780c6 0x1d345504185874e 0xad437d8a53052a 0x61438782590f02)) (q (w 0x18c0a388790be2 0x174006801b046e 0x2a40ad824680c7 0x1b945eb8bea828f) (w 0x11740c681470b02 0x13ec580828f04fa 0x219c27484e506b2 0x285c35585df0b1e)))) (q (q (q (w 0x8040fe844d091e 0x7120c2c9d30876 0x320c9c45d031a 0x1b4c031805d030a) (w 0x4d4077871080bb 0x1743428185942e 0x1b4c031800d0036 0x22344f38bca80bb)) (q (w 0x1d82031c445003a 0x98436b89331872 0x274c49987788363 0x706006805d088a) (w 0x2d3414987c509a5 0x78c43c88a70cee 0x70412f825d0ef2 0x123c07987350eca))) (q (q (w 0x17422289d30a7a 0x2fa079c237001a 0x3407981c1869e 0x1d9a079c05d046e) (w 0x202c0df82971872 0x1b5c43c82610c7e 0xd3c00d86cf00c6 0x3cc11b800d00ba)) (q (w 0x1d6404c87648037 0x174079834f0036 0x340e08237001a 0x704033805d046e) (w 0x6e006823700ba 0x6a02ec4031865 0xddc47040638192 0x14641e08c330133))))) (q (q (q (q (w 0x145c04c8a268193 0xf0432c40998782 0x11ac56c86e081e7 0x21e433b82371406) (w 0x7062428956837f 0x70451e84a9037d 0x6fe006801b1626 0x3224370854d0cf9)) (q (w 0x1df433b825b07ca 0x1741d9887910c2 0x17600d81510a32 0x13ec299825b10c1) (w 0x219c369820109ca 0x3400d84850d56 0x1742608a3c8383 0x18c0df843b0382))) (q (q (w 0x133c370405d8036 0x19dc11b8a0308d6 0x5f403b406390f2 0x18a03bc48508c6) (w 0x6c59880770952 0x145c3f44063801a 0x6c03184c10942 0x324079815080c7)) (q (w 0x3404c800d0036 0x82436c40998036 0x3404c86d70da6 0x1aac433805d00c6) (w 0x80408e893280bb 0x123c02e872d0ec2 0x3429e8521089a 0x120406d405d8036)))) (q (q (q (w 0x176006801b00ba 0x219c2728313106d 0x19c02e40638d56 0x5442048c3280bb) (w 0x319a03bc3c500ee 0x30ca03bc0770812 0xf1432c4099878a 0x1741ff809902a2)) (q (w 0x1741ff8d3f0036 0x102404c40c98036 0x13ec031409982a2 0xf1407989010dae) (w 0x32402e80770876 0x17404c800d0036 0x35744a540638036 0xf140dd814b144e))) (q (q (w 0x8dc00d805d00c6 0x2cc202ec05d0812 0x3272031c05d0992 0x356c1e080510116) (w 0x48c23089c30042 0x6c03184811582 0x78c0524021801a 0xcc18c87ae80a3)) (q (w 0x1e0c1c7866280c7 0x283c55c883280ef 0x43c03b877b0a02 0x21e431f85f11b32) (w 0x177c0a38cd10c3a 0x13a41ac84e5142e 0x1de35588670402 0xb1c12e825f0419))))))) (q (q (q (q (q (q (w 0x80450b858f026a 0x2661e081068117 0x51c27483590115 0xc14369820100ee) (w 0x18c07881a3094a 0x1aac2ef88670586 0x1b5c264843b142e 0x6c02e80210132)) (q (w 0xf6a031c237001a 0x2bca03bcabd1412 0xe0403a8b1700ce 0x54411a851b12b6) (w 0xd340eb81f31ab6 0x18c091848115f6 0x1d6006801b00ba 0x126c03b837d19e1))) (q (q (w 0x3400d806300ea 0x19439640218042 0x35c104855c80c7 0x196355886703fa) (w 0x25ac035825d1079 0x8043bd80759266 0x17c4433818700ef 0x123c045c8790d56)) (q (w 0x343698521089a 0x134204cc05d0036 0x19602e800d00ca 0xd0404d82dd0ec5) (w 0x3f40618305024a 0xfa41aa888114da 0x1cb439b872b0276 0x42c0fe81270662)))) (q (q (q (w 0x97c0c9827c814b 0x51c0c282c704ba 0x1aac2ef858f10ce 0x32610081fd142e) (w 0x264032810b014a 0x174006844d091e 0x77412e82e2814b 0x4a407783e9031a)) (q (w 0x1dc4698a4f1066 0x3664031820102b2 0x1484006844d091e 0x18fc2f88a1700ba) (w 0x6c355886710f2 0x2eac0aa847c80ef 0x2adc16d85c50cbe 0x153c18384b5076a))) (q (q (w 0x78c1f48b030856 0x1cdc395872701fa 0x42c06487330e5a 0x173403b81fd00ca) (w 0x21e450b863f0cee 0x34226848f014a 0x8402e801b0a42 0x1de02e86e680cb)) (q (w 0x1b6c06bc3e91005 0x1b6203bc0770db2 0x1dc36940d781ae 0x6c0328021001a) (w 0x1c1c4b2875080ef 0x21e42f8816a81b7 0x3ce1a3838481e3 0x1d4410488670d55))))) (q (q (q (q (w 0x3cc4e186d3084e 0x19403b881903fa 0x8600d800d0042 0x134c5d585411a71) (w 0x19dc2e688670b7e 0x21e450b86ab0afa 0x78c4b5825d04be 0x123c39987371266)) (q (w 0x2c4c21d808b00ba 0x1484226848f014a 0x6a402e800d0036 0x31bc3a840658042) (w 0x283c2f886a701ae 0x1b5c21d86d30dce 0x2e0c1b98d4f03ae 0x6c11b80650246))) (q (q (w 0x196010805d001a 0x1de39980510e59 0x1dc0c380510ef5 0x6c02e844d0a42) (w 0x113403b8d97001a 0x174006801b0a42 0x2e0c0f8834c80a3 0x3400d806500a2)) (q (w 0x134a010c0670042 0x5040b140518952 0x3124561825b04f2 0x26424083c51532) (w 0x6c010805d001a 0xb8409382d880cb 0x19400d802105ae 0x324369402180ba)))) (q (q (q (w 0x113424780210216 0x86032805d001a 0x6c01084450751 0x1daa006c237001a) (w 0x3436f401b93b6 0x1c2c68989768043 0x80c65c405d824e 0x25c032c87f0fda)) (q (w 0x9743048c5d035a 0x5742368471172a 0x3254398873317ea 0x17c411b872f1ae6) (w 0x195450b85cd10f2 0x1de00686ab10ce 0x5746bb82c5157d 0x21aa045c201115a))) (q (q (w 0x56c2548c7518d6 0x1ac62e84d30292 0x22c3b5878b03c6 0x22b414782910526) (w 0x804010819519b6 0x19dc2f8823700ee 0x285c2ef85cd10f2 0x88c41b40218a7a)) (q (w 0x31741cc887f09d2 0x17ac23880a90142 0x1cc4399819f02ba 0x8dc3978d73192a) (w 0x219c32a8a170b9a 0xa7a03bc00d0d56 0x1dcc3b482a104c2 0x177c2e688790be2)))))) (q (q (q (q (q (w 0x1aac4338a170b1e 0x7f403b853d001a 0xb543bf40998042 0x336c04585050186) (w 0x7f403b8099032a 0x177c2e682370042 0x32fc39b4021942e 0x21e433b87310e66)) (q (w 0x1dca03bc021001a 0x8400680999b36 0x22c03940a580ee 0x7f2039c201032a) (w 0x3bc14b815d05de 0x1cc3bb8769014a 0x163c01080770402 0x3450b85cd0bbe))) (q (q (w 0x600080608043 0x1ce46980e10eed 0x1cc3bd80d90ee5 0x1b3a039c201056e) (w 0x9741498be901c2 0x17c403587c912d6 0x80429e852110f2 0x2f7a03bc6ab10ce)) (q (w 0x34c06782910526 0x1c3466d88ad17b6 0x80403b87731902 0x42ef844d0da6) (w 0x285c2e682370042 0x1cc3694001801a 0xe32000c00d0002 0x2d12039c77303c6)))) (q (q (q (w 0x2445c4077846e 0x1be43bc889b0362 0x8dc453829500ee 0x17c403a8772814b) (w 0x1aac433820110f2 0x2140a2855480eb 0x56c01384a90aea 0x31743ea857d09a6)) (q (w 0x19dc2f881e300d6 0x65450b85cd10f2 0xa4c148828f19b6 0x1b84064c201115a) (w 0x1134052852100ea 0x22e444d40a58a7a 0x32437c8779008a 0x229c039828f052a))) (q (q (w 0x11643c85f1046e 0x32414a82e90df1 0x1142908075115a 0x84226853d014a) (w 0x1b4c1008001001a 0x20cc66b82988003 0x404c8201032a 0x2f72000c00d0da6)) (q (w 0x317414882930142 0x336c45680270a0a 0x173436f8c7d032a 0x285c2ef8201028e) (w 0x860f181fd001a 0xb240b082d50e19 0x336c45685050186 0x80401087731902))))) (q (q (q (q (w 0x3450b85cd0da6 0x8b44ff40018002 0x3411b883903ca 0x2b1c43240218002) (w 0x158c2fc84a90fea 0x12a43224045972a 0xa3c4c388b307ca 0x78c6884045808a)) (q (w 0x286050890e80eb 0x19741a982df0735 0x2ff40fb81f919c6 0x21c40fe82c903b2) (w 0x17f2052ca170b1e 0x286474857d0142 0x1d2416782391225 0x22cc1478bfd03f2))) (q (q (w 0x199458384a90656 0x2efc24c85f10b1e 0x1b7c0ca8879142e 0x14f410b80210876) (w 0x863698001001a 0x202c50681ef0259 0x17c407b88ef0bce 0x1b4c11b88790dc2)) (q (w 0x19c002800d0042 0x8601086e68193 0x1b8429080bb0dbd 0x84064800d0002) (w 0x304c36f40218da6 0x3260ad82448177 0x222a010c0670041 0x600680210002)))) (q (q (q (w 0x1b9a010c0a90191 0x436981e30176 0x2aa000c6e1001a 0x15f44988595076e) (w 0x540028d370526 0x17f450b85df0fc6 0x1a1435840158402 0x57468740ab8df6)) (q (w 0x41205dc72f0552 0x2436b80c9876e 0x2ec55f886d0966 0x1f6c10a853d046e) (w 0x285c2ef82611016 0x3e444d81dd03b2 0x1aec11489308177 0x269c18e40d38e5a))) (q (q (w 0x35e11b81c30dae 0x1b5c18e83250241 0x15d401280d7124a 0x2a7c061807d18ea) (w 0x56c0e38a810292 0xa445b28abf0136 0x1f6c10a80bb01a6 0x285c2ef8cd10fea)) (q (w 0xa3c44d81dd03b2 0x3422582611016 0x17e02f86ec804b 0x2d9466d807d0029) (w 0x1b7c1dd805f0522 0x34012884d1262 0x33443fa82611016 0x285c2ef88790be2)))))))) (q (q (q (q (w 0x5644d81dd03b2 0x4141db81810dad 0x2e32012c00d04c2 0x34e40580bb851e) (w 0xe5a06bc01504c2 0x9442640d9921e 0x98443c85f101ae 0x23465a4025802a)) (q (w 0x12a402f82950dee 0x1b5c0128a25115e 0x213408280c90776 0x774147801501ae) (w 0x1fd42f8866503b2 0x21e45df889b1016 0x984006823719a2 0x8e406c40158dca))) (q (q (w 0x2bcc4568a8103fe 0x9612e8a170b9a 0x35cc09d87a9011d 0x7f400081350e5a) (w 0x764489405f801a 0x1fc054857f10fe 0x11d43f182450446 0x28a4631815d0b3a)) (q (w 0x1a4c130872d0e5e 0x23650b85df10f2 0x49c1a3824f0ff9 0x35dc36e408f83fa) (w 0x285c2e6808f0592 0x1aac32a805f011a 0x7f4000821504c2 0x3400a86df1032)))) (q (q (q (w 0x93c052873c811f 0x98447f81fd024e 0xedc127875c8153 0x1b7c0fe81270152) (w 0x14c0aa80a08153 0x244c39e80118022 0xa4c1488d770faa 0x9840fe80a90592)) (q (w 0x1b7c0ca8a170b9a 0x195402f808d011e 0x132c66886ab0c5a 0x7f440c82150002) (w 0x98400680150dbe 0x2c1c0fb836680bf 0x154c14784a9115a 0xc041cd408d8aae))) (q (w 0x318c671865d06a6 0x98443c8693076e 0x5242d5813c811f 0x7740fb81f9011e) (w 0x23fc45681e103b2 0x23e13086df03fa 0x113426580f90176 0x143))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107651127),(1,17531416866987303042629638),(2,16644522015),(3,1008919578711162911),(4,1008924524702572689),(6,15772106807),(8,1764765247877624539345450481016847),(9,1058469622188728454),(10,9335169517162406010912),(12,60150082125198666234387639801284591648),(13,8855491124144945102947),(14,1058472920454586482),(15,626470506329548904037286862880),(16,1396163716999208967),(17,2089234281818564469141735863443474),(18,32341680530503393593450528),(24,130870832172744832287326240),(25,14698537099),(26,8671005666816961405067),(27,4126130632636845968780883073984488857063907355),(28,1058466873409659014),(29,76473745654661923806494834),(30,9335043406478376927403),(31,26390426804238),(32,62124554706958),(33,64984374927203939310100506),(34,76473745082646489094283296),(37,1843415),(38,1121522765751050446),(40,202326045237296),(43,128658297266290),(46,9187532514725823594529),(47,76473708711636927318532151),(48,9150666024536668110878),(49,9298167939325395157024),(50,4125806661722910745488932868929089597750968326),(51,1835041),(52,10552519427318371049486),(53,1441214006856851488),(56,34760380859587022448443414),(57,96723216235223459558146080),(58,925804),(59,136347025596448),(60,409845160357314579),(69,93702893371527069541294135),(70,109417121826624500352770107),(71,3813745953351060463875477033554223809259880476),(73,16911933499),(74,950359589014364275),(75,517972787932028935),(76,9298240005710157406240),(80,3813771834751800575771230874723051947717566494),(82,31240946848219931657663148329811354825838192631841),(85,96723215856858410441433120),(86,3173083187703512645638),(87,58830448975883),(88,69823546725036851175825522),(89,1121528813870309526),(90,139104932954344),(91,131949515956256),(94,12322834916638128750606),(95,1058472921126355058),(96,20605468108577185647608628124340977695),(99,123705595404377),(101,50033080918045),(104,166030081343529),(105,1139497025038385184),(109,67707889390472838192259104),(111,355812961153073167),(113,886458763679773548575596142614),(114,517972787999858726),(115,93695551315155562006831131),(116,707150362641645626),(117,623994323982922495006081466400),(120,9187564043219535093792),(122,1013430323218628635),(125,13577348635934461501497),(128,1042420474522404676952757035030),(132,50183103494211076549645555246727299116),(137,1072090532207288853195393327126),(138,1288047087694594062),(139,1288047087694561294),(140,1288046537603203086),(141,1966129),(143,1062978720179241074),(148,68723436552224),(152,571994494771501847447356047391),(154,5866582561836136587297),(155,123705796829273),(159,6125540258509114407266811015200810),(164,222104838832168),(178,4766935775472798587265940704051314),(179,9335174017465445892210),(180,34458333727990772299718682),(183,8670983144970063683718),(184,1612345298024603689),(185,891425031574052344718489616454),(189,76171514199766513923932342),(191,136904365465714),(192,1139539364021985394),(193,1085487370855989264),(194,76166569652601759235055646),(196,138554573168781),(200,23576710133417695275835402),(204,156547503022194906266844678020992598204422),(206,1085496717980688557),(208,247724370401951767),(210,76472859841617125133713440),(211,2332742040212665789989130447609878),(217,32040334510305874335195159),(219,37783396119155231135227910),(220,470969905621178990970224987483604441554959),(221,139104395567159),(222,123323420671536547729367072),(237,4169450606049607680042),(242,76473745587089785239273586),(243,123707272192023),(244,66194370739048437453832234),(246,63145348291008882482235112238170464272),(250,136904366055538),(254,704545),(261,14943222809884497272850),(263,102816485367922),(264,1896141890718720050),(265,100617327632498),(266,16644522142),(268,465521978768795551508016021619),(269,1085493969133813809),(275,3245579232649809877552921831727142),(280,1117025212631547920),(281,5050916749440932328456276146602016),(289,981853442203189279),(293,1135039611141062672),(294,9187564045425673175154),(295,396188871837227353909527797815),(296,132506251935777),(297,9298240000217968246816),(299,7896026205545046663206),(307,1085491217737138192),(309,6125438744705404007011740865937423),(310,9150287688078612226075),(316,12483543095),(317,9187041551993199353888),(319,1139547602573729824),(321,5050854846392788943917650935169062),(324,1121525514530054258),(333,11585118260682304167978),(335,6491138687271034112440052677541943),(340,37478951172067865624117276),(343,1080990366620844071),(344,1139547610023182369),(346,96723400707168349325598752),(347,9298239963925561212958),(348,3144744031453077020537101868754269906988580874),(349,8855419008822787964959),(358,43432857034778),(360,175925887434784),(361,59485386977857125768418501220448157702),(371,1843286),(372,136904298455197),(376,113251845398550),(397,1080966175754780784),(400,8265123232001669980187),(407,72544035498893657992978474),(414,69520835506141546326319119),(415,8523413693780991590534),(430,127008090284239),(432,14430134386),(436,14161174642),(440,120410684416114),(441,136904701567183),(450,15033565217),(454,96723216208173269390852128),(457,1053966022561349746),(459,1360145915297710094),(462,1540279456911474710),(463,1540279456911376406),(464,1540278906820018198),(466,139104396075069),(467,96723400707168341942788128),(486,6368825186185023938097789209231366),(488,132496385908767),(489,1558296054712582170),(491,8670956121173276180594),(494,391843406298734606),(502,1139534415279669281),(509,1139543212648259738),(520,1008919576698273825),(522,9298167906338032844830),(530,1139539363686375538),(532,2332729673507765141262236626706442),(538,1053965468711075873),(539,15033679905),(546,129208120270962),(548,15436898419),(549,15705333875),(573,15053047625036465766440),(584,136351656050720),(588,58830449360938),(601,1035927979517337616),(605,11437499269896189689875),(610,626472622134709627167352127603),(611,623997044324487282061900906610),(614,37480943641132247355310118),(615,202317723697256),(617,202317723697200),(619,9335137998015349579983),(620,4316880426405959401511),(621,16980353057),(622,1121528813870309490),(623,1135030262003892257),(632,1121528813870096557),(633,34457595853725325345423391),(636,69953138594112420575669741950050074664),(645,139104933027954),(646,16712114290),(648,16980549746),(650,1058472920119418994),(661,1693419988130267192),(662,1693419988130136120),(667,463918595677175822),(668,1139547609016713330),(674,139104396075196),(675,1711436585663037500),(679,7584153648),(685,136903090692231),(687,424),(693,1139547611030405335),(698,213856219643910),(701,218254266155014),(702,213308745809960),(704,222652312666118),(705,224851335921670),(706,224853617901608),(708,3449143),(710,17594266599438),(711,3547451),(712,1058470171944542378),(713,23575160390722379587903498),(715,76473745654669071705899190),(716,3186971),(718,66528238829624),(719,3383583),(723,3514655),(724,2066251526631850164238),(730,3187043),(731,56628540162062),(735,3186987),(742,3547439),(743,3186995),(747,76473450479741741410123921),(748,1117021357562339383),(749,9335174026259458236530),(751,3547447),(752,8633787858466026315806),(754,3416379),(755,3758489632),(757,1612345298024710199),(759,1441220604195176496),(765,3547457),(766,30790016974870),(773,3318087),(782,3514703),(785,3318099),(788,3449175),(790,3514711),(794,3514715),(798,10551929453568162258970),(809,7626810007714714941075601494573086),(810,3449191),(811,3481959),(814,33853797224871843798065196),(818,3416427),(819,1288047087694594065),(820,3481963),(821,1139547610761887932),(833,8486466158039661658246),(834,16643465271),(837,503677388511116232134092336718140674596908),(847,563016481593065532),(850,1072090530620873365907048841248),(852,1121523315909517519),(853,420),(854,481941791085092943),(856,1441184320109936669),(881,9335038905074752634913),(916,8265105217604838694970),(929,563016481593032760),(932,558506282278354993),(935,9298276029016866521177),(950,9663946783),(959,8486322015906839584791),(964,9150621011627119288416),(970,26599578134303431016497166),(971,10604478497),(977,16174931984),(979,9150666053128802877545),(981,138546049278000),(982,103375628089504463544049734),(984,14563418144),(985,517972787932479526),(991,3547423),(995,1360143716006101034),(996,175929444204576),(997,17594266632214),(998,1771076599854733115406),(1002,1360145915297792014),(1003,123155906691105),(1005,3758358545),(1009,1396182408629731366),(1010,16174424142),(1011,1761376),(1015,1013430877135569050),(1018,3514721),(1024,13892829217),(1029,4026990624),(1031,139103322177696),(1033,3481903),(1034,508937546768842766),(1036,1761313),(1039,1035951070201561121),(1041,8892262990909343531039),(1042,56628540211214),(1043,9335174030109896728734),(1046,1139547611030438107),(1047,1139547609419415666),(1048,3800263490556664102922),(1049,68723436568618),(1051,63779392733266),(1052,1139547610090455154),(1053,1441220604194979857),(1057,3416411),(1058,1139547610493419634),(1060,1139534415279677597),(1062,96722330548270654896406560),(1063,124259512041586),(1066,8634112177563386011744),(1067,118761685704851),(1069,3481969),(1075,3449203),(1077,1035947773277192231),(1078,1035951071812124711),(1080,66527433523256),(1081,1121511768218574962),(1083,63779392602162),(1084,413),(1085,6490997545790706143291930548224032),(1086,1918659564040838266886),(1087,3947837442596651810822),(1089,2213875027614258954266),(1090,1117021362931564587),(1091,3416435),(1092,164380478373928),(1094,1058472920454709362),(1095,129207784136843),(1097,1139543212648317098),(1099,175925887369248),(1101,66524144861216),(1104,139100906021032),(1107,1117024661197520928),(1110,58827899101234),(1111,16980476092),(1114,1058466323049865370),(1118,123155906789409),(1120,7969961798984629567622),(1122,15168061554),(1123,1657393389933256752),(1125,127008023109782),(1128,76171477058551791911370810),(1129,68727060520992),(1135,127008694264015),(1137,1441218405239021600),(1139,136904366022770),(1141,9150666037732418633760),(1142,15168381042),(1146,517972787932512298),(1147,15435489319),(1148,43433930784799),(1150,129208120189042),(1151,4026990640),(1153,819734300642762767),(1156,62127708831775),(1159,213860313350159),(1161,3221569574),(1162,9335174018562608398450),(1163,1441220603993653277),(1166,136903291977842),(1169,1040449725517127830),(1171,139102919016562),(1173,9150666050928169631776),(1175,1058470170803519626),(1176,6510280736),(1177,7583760416),(1178,8671014676764995207282),(1179,32989308600346),(1180,30788406132753),(1181,1058459725509836934),(1191,1121523315976364201),(1192,1121520564311597170),(1193,127007485247511),(1194,9335169523759611019379),(1198,1139547610493157490),(1200,1121511768487010418),(1202,562999985160060959),(1203,66528037232672),(1205,7583793184),(1206,986406526230118514),(1209,1139534963089514610),(1212,8338914710249687531634),(1215,4612203994514123972650),(1220,708172432675303145588157923360),(1221,224858516987944),(1222,202317723312173),(1224,571990864304198780211976994847),(1230,198465338834984),(1231,1121528813870391410),(1234,43432857034774),(1236,1135039063265132746),(1238,9335137998015014060238),(1240,14943150779228091572246),(1241,9298240006267967348906),(1243,1139547609688113266),(1244,2332729673507765141262236626706454),(1245,1139547611030438108),(1246,34456525915544702910005271),(1247,9298240006267967594703),(1249,9187564043226314358990),(1251,113652235457531251960594505),(1258,139102650777714),(1260,1288072926284996630),(1264,136905372786872),(1269,34456636623030742931537938),(1272,9335174016363585175666),(1277,1504261105521385486),(1279,9335174029561348718773),(1283,12618090908207934595091),(1286,1441220604195176480),(1287,1441220604195110944),(1289,1139547610493149365),(1290,1139547609687875765),(1291,432),(1292,108208048433055081739894822),(1301,9335174026808475754610),(1302,10994750418568285085706),(1306,1139547611030405336),(1310,139104932954331),(1312,13651153627726985224245),(1315,13208413748962376736809),(1321,139104396075225),(1326,1121530463137489065),(1327,1441220608355901472),(1331,1950085029078229006),(1332,1053962165612404779),(1333,136904298946720),(1336,106394770294026689950515216),(1337,265738768441663502),(1339,118211392749703),(1340,1823996883291488266),(1344,26038665265),(1345,1824007878944710662),(1346,27112407089),(1347,1139547610090717298),(1349,139102986346675),(1354,10551947455322220896270),(1360,11807033199946923212832),(1364,1058470170803470504),(1366,17044175241230),(1381,113260302041103),(1383,12617969311018801094687),(1390,164378196393990),(1392,1139547609687761010),(1393,1139539913509134509),(1397,8634112154473641828406),(1398,50031738830877),(1399,9150666051479267893455),(1401,4026925088),(1402,13577348635934797389872),(1405,1121528814205984944),(1413,1837536825540755508),(1416,136354475982937),(1417,1058470171944542394),(1418,132506251935759),(1419,138550948626493),(1422,927841589400092687),(1424,16980320444),(1426,129207314800794),(1430,9298276032309361516649),(1434,9298240006267967209642),(1435,58827831918618),(1441,1139547609419292786),(1443,136347831410803),(1444,9150404784419448447030),(1445,10604380193),(1446,15200626076826045120544),(1447,1139531115805499549),(1448,16711835832),(1449,9298167939323515895838),(1451,136905574031544),(1452,139104932831416),(1456,8486430102296889712670),(1457,1017931725836279922),(1463,3062501829391696347142),(1464,9187564043226314096808),(1465,1040453024588947570),(1468,117659959279639),(1474,819742001720664094),(1475,3948013091777675517969),(1476,136355549462560),(1477,1117019163639873575),(1478,139100838666354),(1480,11437373169657520111647),(1481,747734221765796387574675292166),(1482,175929444237344),(1486,2147737617),(1487,1139547609754959986),(1490,58827899101210),(1492,66526963794007),(1493,91284894117785883143143462),(1495,1837537373954220104),(1499,517973337956999210),(1502,1121530463808970936),(1503,416),(1504,1751930493697449994),(1512,1121528813869506649),(1514,891425031574052344718489354278),(1516,68725987041312),(1520,16624648679265192862998538),(1523,921139219441970303187357696050),(1525,8195009592078595304595239553302568),(1526,222653185146895),(1529,238046415151121),(1530,1080966169043075104),(1537,9335174029561080242357),(1540,4125806661722910735585412702219999988033052682),(1542,7261399777570449922909246547361830),(1545,563008781253271600),(1547,234214120738668559),(1551,27504981055796855435386886),(1553,12765664862997775466522),(1558,16644489273),(1559,86867257516055),(1563,409868250168680467),(1567,9150638968851158327395),(1569,8855419042361449373723),(1570,8043708243427744768027),(1574,12027736552154121953286),(1578,139104932864184),(1579,13872514559911175979064),(1580,2029376062228789387274),(1582,166033839439910),(1585,13872496536165609562167),(1588,1117005969499996217),(1593,9150593986729276547159),(1597,13208386729564038815799),(1600,1080992565912535083),(1601,708177872841491411418101317646),(1602,1139543212648259791),(1604,1139547611298496696),(1605,108203325485551235583762470),(1608,13824679951),(1613,9298140900131283918875),(1615,1135035761441079339),(1618,1504245711217672223),(1619,9335137998015014060177),(1621,1819516375354712104),(1625,136905573949624),(1631,202318529044587),(1634,8486484144393913065499),(1635,1139547610359275727),(1638,131951998935070),(1640,428),(1644,8486430074260350001227),(1645,517972784979566618),(1647,120411020517526),(1648,131955220398129),(1650,9298167939323516395550),(1654,11544100917),(1660,1139514622124212257),(1667,563014282167197728),(1671,11437526324480443850790),(1672,7584186416),(1673,136904298463389),(1674,136904298438801),(1676,1179697),(1678,10552240204141474078734),(1679,9187564043226314375350),(1682,175937967030304),(1683,32340684329751772506767375),(1691,136343468826656),(1693,1116992773749678110),(1694,1117024661197946937),(1700,1080977170870697999),(1706,1013430325232271517),(1716,7261399777570449922909246882938918),(1717,1139547611097555151),(1719,1139547611097440334),(1721,8634112156672665083962),(1723,11142315362309506523184),(1724,15053083657681976754216),(1729,108203325485551235583762487),(1731,563016480385097815),(1733,104576326557677776622018591),(1740,9298240000217968279584),(1746,136904298446881),(1755,9187564043226314449110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536742 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334052892718e5 0x23fc5d2808f0186 0x98436f81fd0996 0x44489408f889a) (w 0xb2414982910faa 0xe141a38411011e 0x1b4c0ca81350142 0x854002826100be)) (q (w 0x334431686df03fa 0x540008a170b9a 0xb1c4564011801a 0x1b9200ac1350402) (w 0xd2435a40118022 0x17c413386b1034a 0x4410a88790fb6 0x1b2202fc2610002))) (q (q (w 0x40a047c1e10692 0x10340a088490702 0xa3c14a80c30df6 0x4410a8d3719b6) (w 0x3402f87750e6a 0x2ac34280d28143 0x1cd443c85f10142 0x10cc046405f80be)) (q (w 0xecc2ce84fb0dbe 0x2efc3328135101e 0x17c3698127001a 0x1b9413082150022) (w 0x8ac5cf8a8a8023 0x11fa02fc83903ca 0x7643e340a1933a 0x5f44f040a5831e)))) (q (q (q (w 0x2a6240846316e2 0x1b7a01dc03b02cd 0x285c2ef85cd0116 0x22e369800d0dba) (w 0x3411b844700be 0x103c046405f8022 0x96c498875f109a 0x142c422895d0766)) (q (w 0x17c24080a90896 0x21e45df85f10cca 0x400682370da6 0x112c054408d8022) (w 0x4008800d046e 0x20e454581e48157 0x8dc223808b0812 0x2ee0468011001a))) (q (q (w 0x2ec24083c50b2d 0x440008237011a 0x2ee052868a811b 0x19a055c0ab00bd) (w 0x12040558845078a 0x4008808d00be 0x1b4c0498d368023 0xa8c6b4405f8022)) (q (w 0x21e42f882d10bce 0x3032046c6ab0caa 0x7744de409384be 0x179c12082450546) (w 0x177c43c85f105a2 0x4437340ab942e 0x33622381f48193 0x1d1a069c00d0116))))) (q (q (q (q (w 0x241a386d70d5a 0x34c3ad8aed0dfa 0x1dc46bb81e10d96 0x285c2e68777193e) (w 0x9e4369800d0022 0x17a004c00100be 0x35e006808b019a 0xe5c2cc80270571)) (q (w 0x22b40ff82391502 0x285c2e686df174a 0x97412d8129052e 0x36643c85f1141a) (w 0x3863af827b0ea9 0x17c00480d701b1 0x9e408586d3001a 0x1d6c57686fc8013))) (q (q (w 0x4464f80d305d2 0x2413c86d3001a 0x50c35940d380be 0xd1462240d794d6) (w 0x2e9401282e903da 0x283441d80d70dbe 0x2402f80d3052e 0x1a742f886d304f2)) (q (w 0x18d450b858f10f2 0x26006801119a2 0x7f4093815d044d 0x9144878592804b) (w 0x7fc54080e7004e 0x5742db8ba50596 0xa5c60988330536 0x1f5c26f881f00de)))) (q (q (q (w 0x65450b858f0bbe 0x1be1658226804f 0x1dc46bb815d0592 0x372069c1fd024e) (w 0xd1c057849919b2 0x1d7436184410272 0x2a0401285b50b32 0x2e9416581e103fe)) (q (w 0xa5c60988330536 0x654013810b01a6 0x22c00086df0da6 0x4450b858f0b9a) (w 0x2013c009001a 0x22e013800904a2 0x1ddc3ba8297049d 0x35dc14b806e81af))) (q (q (w 0x49c0ae80d701a6 0x86c609406f83fa 0x173403787690ee2 0x4400086d3142e) (w 0x22c0138009001a 0x3314165802480df 0x1b7c0698ba51826 0x344c5358b170da6)) (q (w 0x340088a170b9a 0x49c013806f0116 0x5dc48940098012 0x96131815510e2) (w 0x197431183010f59 0x11ea013c1d9150a 0x150c5d4406f9316 0x18b41e3802711fe)))))) (q (q (q (q (q (w 0x14b42818c6319a2 0x9e43c869304c2 0x23440138d870e55 0x8dc39b872d0e52) (w 0x4004844d0996 0x17c0fe88190022 0x22e2c28b0a804f 0x22b447f81f903b2)) (q (w 0xa4c148808a81a7 0x1d3c296802501a6 0x65413088790d26 0x2bc01083cc804b) (w 0x161432880218882 0xa6c0ec81dd174a 0x6140128c13052e 0x11341308027032a))) (q (q (w 0x163c2ef80050012 0x7f440c8011142e 0x9602f800d0dbe 0x7745d285b50041) (w 0x5454082cb03b2 0x221460982970536 0x9439a87810e1e 0x14004844d0dbe)) (q (w 0x4450b858f0bbe 0x5602f81fd001a 0xa6c04180df0179 0x6545d288ad0d7e) (w 0xd2436f86bd0726 0xa5c2f781e10686 0x98436981850192 0x163c43c85f1000a)))) (q (q (q (w 0x7f4668861d142e 0x34008801500be 0x23c60940058002 0x1439a87810eea) (w 0x40068011002a 0x24c45e88546800b 0x21e434e8afb0952 0x179c0eb84c6802b)) (q (w 0x2ef2010c17b0896 0x8412d80258a1a 0x44000817b0896 0x3400282370012) (w 0xf0c68f401180ce 0x1411b844b1b6e 0x400680090022 0x40048005133e))) (q (q (w 0x1636880018022 0x215a004c03312f1 0xda448e400d8782 0x21e433b80fa8023) (w 0x852010c8a71266 0x12013c0050582 0xa4409f405f8582 0x285c4b589330b9a)) (q (w 0x22e0ca806783c6 0x23e000875f0ec2 0x19b423884b9099d 0x15402785750afa) (w 0x1ec5a682910526 0x2c0f1896b0082 0x19dc6c587530eae 0x9dc01140bd90f2))))) (q (q (q (q (w 0x308c03d82910526 0x1c1400581e312d6 0x1d42011c70d0e12 0xc140118d8b017a) (w 0xd45df892f1086 0x156c29e856b0dae 0x2c4c2478027000a 0xeaa011c6d30892)) (q (w 0x6e436b83c116a2 0x24cc3e5825b0136 0x320c3bd8c9b0eb6 0x334415d88430b4e) (w 0x123c0138331177e 0x8c5a984491626 0x8e2248b130da6 0x1ccc01ac27f004d))) (q (q (w 0x3a41eb8164817b 0x2c5c0238bd90e56 0x142ad896b0082 0x1cdc3998701004e) (w 0x2f6011872d017a 0xc6c51587b113e1 0x300c01180350ec2 0x4201ac027000a)) (q (w 0x156c019800b0426 0x1b9a064c0270023 0x324069c2b70576 0xd405e80050046) (w 0xd620180388047 0x26e402a81110331 0x1c04396872b0082 0x1b6205ec3310e66)))) (q (q (q (w 0x129418286cf1b16 0x19c269818b0952 0x2efc43c88430cee 0xd4226800103c6) (w 0x142ad83730dae 0x2f4064c6e1004e 0x156c01a83730dae 0x11342478027000a)) (q (w 0xf9412940358046 0x9c002855b0072 0xdcc36b4039806a 0x11342478027017a) (w 0x1d6a05ec0390046 0x8c15d8d991322 0xadc05e8039006a 0x2aa201ac035017a))) (q (q (w 0x253c4a8817f1276 0x156c0118035088a 0x331c011c027000a 0x345458b4035804e) (w 0x285c5f98af30d76 0x9c399870103c6 0x1b8458b896a8073 0x9c002855b02de)) (q (w 0x8a05ec0350046 0x2f406980350072 0x3243694035806a 0x156c00940bd806a) (w 0x6e2009c027000a 0x1043e58bbf1086 0xaec3bd8c9b0eb6 0xcc405e8039056e))))))) (q (q (q (q (q (q (w 0x9c35486d7091e 0x2fc01180350026 0x4e01180350026 0x9c0098da5086e) (w 0xc3468be68027 0x8e02a804f17da 0xd601380131059 0x5c44bf807b1a4d)) (q (w 0x35cc39b800b0082 0x1aac32a87310e5e 0x2f6499896b044a 0x13c64f88311225) (w 0xa4c469810900f6 0x89405e800b14e6 0x285c4b589330b9a 0x1c0205ec1e30002))) (q (q (w 0x4c01a80bd056e 0x14013855b0dc2 0x1fc27440358066 0x894011807906b6) (w 0x2efc4b58041110e 0x1c046b98bf50e56 0x9c29080010e66 0x11c42a740bd8026)) (q (w 0x1b7a064cbed0292 0x33e10280cf166e 0x89414980c90211 0x78c4b5893314e6) (w 0x32650b85cd0002 0x6406880c10501 0x32043b9801b1886 0x173406780c90ed6)))) (q (q (q (w 0x2efc50b85e50cca 0x2f400980270a42 0x33e29e80c9806a 0x55c44383111811) (w 0x2efc24c82250526 0x6542f38af31226 0x1784382870b03c6 0x2f4067870d0e12)) (q (w 0x4c01385210a7a 0x32fc39940bd806a 0x32433b82bb0e62 0xd45a9801310f2) (w 0x156c0044035817a 0x32ca004c447004e 0x24cc2858a8704b6 0x111c013873300c6))) (q (q (w 0x3264768a34817b 0x262067c027088e 0xaec0678c9b02d2 0xd40008009017a) (w 0x1c42004c0050026 0x1c0438688d30192 0x9c22380350012 0x10a439540098026)) (q (w 0x1b5c4638737105a 0x78c020804f06e6 0xcc439887330e5a 0x9c43c8677089a) (w 0x19c4168c9e806b 0x113400086e111a6 0x29a403340bd804e 0x32622680011322))))) (q (q (q (q (w 0x2f406489910ead 0xd62268035011e 0x78c463827f0e6d 0x21e433b87310e66) (w 0x9fc64f408f804e 0x113400088d300ce 0xd404786e1004e 0x26da01ac0130012)) (q (w 0x2b8205ec37506ee 0x9240a8882f06fa 0x142c52e853910e6 0x1c34045870a8193) (w 0x2422680350e02 0x302004c0130002 0x17340ca843d01a2 0x96c62a4035942e))) (q (q (w 0x22e00480271266 0x24cc04c80350ee1 0x9c29088d312d6 0x1b8404580390026) (w 0x327c03340998012 0x17c40f18039141e 0x22c04c844d10f2 0x2400980010dc2)) (q (w 0x22e64d81688073 0x1410983711239 0x156c019800b004e 0x23a04cc027000a) (w 0x1b2a047c0390026 0x220c5c38b171a2a 0x326c3ad8c9f0eee 0xaec04740c1804e)))) (q (q (q (w 0x109406080390132 0x2401c80990026 0x109407581e3011e 0x2400980010072) (w 0x2466380268073 0x19e22680668013 0x40338009056d 0x4c38581950e1a)) (q (w 0x10dc004c0390e02 0x2600480271b4a 0x4e01384490466 0x35ac01ccb9d0495) (w 0x4c12180270012 0x209a009c4491626 0x19e01380090f62 0x6401b8035126d))) (q (q (w 0x654033875d10aa 0x2efc33288870dbe 0x14f400984cb0a42 0xde36980270012) (w 0x2401b83471311 0x23e0098cd10b4e 0x6600c80351749 0x23c033875d0642)) (q (w 0x132c2908bbf0cca 0x1b4c01380090a7a 0x208c0044035806e 0x19e1a386c4806f) (w 0x1a0a047c009173a 0x156c1a3806d001a 0x1dc441d86c2801b 0x2c006830511ea)))))) (q (q (q (q (q (w 0x23c0ca855b068e 0x1443c85f1006e 0xd400980270012 0x3843bb400b8066) (w 0x326c00c8770801b 0x60a00cc0270a42 0x3400c89651076 0x21e433285f100c6)) (q (w 0x2c00484cb177e 0x2e01380350026 0x54426184f10cd5 0xdf46b5844b129e) (w 0x4e24088271426 0x9c41180f10071 0x14004800b0026 0x35ac004400b804e))) (q (q (w 0x9c4138057004e 0xa2401340138012 0xce00986e68033 0x76435281c900d1) (w 0x169c01982970252 0xdc0008cd1142e 0x22a00cc00b0032 0x340ca80310002)) (q (w 0x640668001142e 0xdc013800b0026 0x4e47e824c801b 0x6641383750191) (w 0x464d81690eed 0x36c0eb80148003 0x208c0008129052e 0x4c00280110032)))) (q (q (q (w 0x2c0138009001a 0x600483430d9e 0x9c0008da5086e 0x2d5c48a400180be) (w 0x16c68e40058bb6 0x24404480fe8013 0x1e00080068017 0x245398d151a31)) (q (w 0x1b5466885a700b6 0x1c10a80010da6 0x344c21b40018d9e 0x85400081270f2e) (w 0x9943a4400180be 0x261388000800f 0x363b7897f0f01 0x1ddc3d385d918ad))) (q (q (w 0x21e4349871f0eea 0x3600687788023 0x2009c20f0001 0x3b40004015855a) (w 0x9e14680008033 0x66a018c2b30001 0x2410340338012 0xde15e8000806b)) (q (w 0x201cc2bf0001 0xa1400040578516 0x18e50a800080bf 0x2034c0091755) (w 0x25cc000406d92c2 0x22e00482a88113 0x2047c8a10001 0x674000409195c6))))) (q (q (q (q (w 0x3066aa80008133 0x2064ccf90001 0x2400140cf96c6 0x3460048a2c8007) (w 0x13ca069cb4f0001 0x86400040d78012 0x36600481b28003 0x44a06dc00913d5)) (q (w 0x2405540dd8012 0x2600480228157 0xc406984070079 0x20457584e88047) (w 0x138a01ec09d00fe 0x1fe57587251692 0x1c92069cc3f0edd 0x1bfa06fc71d12fe))) (q (q (w 0x4c0a840e19136 0x64432d81728027 0x38438740e79782 0x1c7c06f872081d3) (w 0x1c4448b86e881bf 0x1e5a075c70f170a 0x3c3e540c18182 0x3e66885a7022a)) (q (w 0x1b42076c5830379 0x2cb463d40ef848a 0x3c639287710eee 0x1c72079c2110d55) (w 0x24cc5c582610042 0x862af881318ba 0x1b7207bc6e10316 0x62c07cc1e30f8e)))) (q (q (q (w 0x3ee368855f1026 0x1c341578d3d1721 0x7f436880fb01fb 0x3de355858901ee) (w 0x31740e887c70679 0xcbc3a040fb83c6 0x157c40986d101f6 0x1b8207fc449137e)) (q (w 0x43403840218042 0x1f1c43587090efe 0x204c0f18c5d03a2 0x3f436881fd0abe) (w 0x3405b80de80e3 0x36408a400d8022 0x73413540b78b1a 0x24cc0f18041044a))) (q (q (w 0x54403d816d0dc2 0x229c14780010122 0x157c03088130042 0x23dc40a40df8892) (w 0x37e07b80de8207 0x524082c179099d 0x2554083c1a90952 0x13c03d8581098a)) (q (w 0x894020800100aa 0x19dc4538933051e 0x37c03086e110f2 0x30b414f40df81ee) (w 0x204c2c486d10dba 0x21e42af86ab0be2 0xc43f788bc8213 0x1b8c26d8095004e)))))))) (q (q (q (q (q (q (q (w 0xfb43c44095824e 0x40436e83b318f6 0x42e0fe80a70266 0x42c3848d830e1d) (w 0x195c2c480fd0212 0x1b4404a855f0d56 0x25607b80df03fa 0x37e25081071669)) (q (w 0x3c4255810510fd 0x2fb406f8011001a 0x299c000805500f6 0x24cc0f1828f044a) (w 0x18433b8657114e 0x112443c855f142e 0x186370809501ee 0x9a06fc9b3004d))) (q (q (w 0x26cc0c480010016 0x112409586cd0942 0x34ec329400b824e 0x1b7457a86e4820b) (w 0x21e433b84ab03c6 0x414005801101e2 0x1840fe86d101fa 0x1aac34986570b12)) (q (w 0x3dc04a88790abe 0x403d8b928017 0x2560c581cd00c3 0xa3c2f8806b01f2) (w 0x1544b58933044a 0x157c4098a1714ce 0x22078c87903c6 0x133c0ed8451140e)))) (q (q (q (w 0x31740f188790cee 0x26c207bc55f1026 0x6d40a48831013e 0x157c4098c5d01ee) (w 0x13c4b58933044a 0x2540f18a1714ce 0x1c640a886d702da 0x1c5459280910ad6)) (q (w 0x299c02a80f10e3a 0x2c290844911f2 0x18b42d38a170a7a 0x204c5df888719a2) (w 0x24cc112828f0abe 0x1a2048c1e312d6 0x3de0d6809f9112 0x1bfc0ae87c700d6))) (q (q (w 0x17c424780910e12 0x24cc112855f1026 0x24643c81e312d6 0x1c640c5808303d1) (w 0xf403c80010f96 0x2bac38f800900f6 0x2c2908a6701e2 0x2efc4438a170a7a)) (q (w 0x25ac4998225051e 0x182004c09103c6 0x2094035818b012e 0x1bfc385815d0f8e) (w 0x89404880090e12 0x25ac49981e3051e 0x21e42af85f11026 0x6bc44480d08013))))) (q (q (q (q (w 0x1e65c98af280c3 0x1d4a004c0090dc1 0x26fc3e582a5183e 0x1f1c07d81a10ee2) (w 0x17c4035896b1226 0x10402a893304ba 0x157c409887903c6 0x10402a80950123)) (q (w 0x24cc035828f04ba 0x17c422481e312d6 0x1b442af881310f2 0xa42df8032812b) (w 0x74c15282a30afa 0x78c4b5806b18ba 0x1c2437f871102ba 0x157c2f88813012a))) (q (q (w 0x1dc204ac48f10f2 0x2068c769118e 0x1f1c5c9818b00f6 0x97402a80d102ba) (w 0x24cc0358a67051e 0x17c450b81e312d6 0x157c40988790cee 0x1c9465f871e81e3)) (q (w 0x3c643c867701e2 0x3e63858cbf0e21 0x25443c867701e2 0x7ec12e8240812b) (w 0x2bcc152806881e3 0x15ec5f685c1150a 0x1d5c4d48305186e 0x352402a804f137e)))) (q (q (q (w 0x1c343bd848f016e 0x23207dc55f1026 0x6c3b980a50126 0x162407880fb011b) (w 0x1aac2d388130cae 0x1dec1578cd10abe 0x2404a87210ed6 0x2600585210892)) (q (w 0x37a049c2b1086d 0x345437a40958316 0x37e0ae84b310da 0x91c62e81f70129) (w 0x4cc095812f01be 0x1b440fe8449014e 0x1aac2c4855f1026 0x10d204ac6e10d9e))) (q (q (w 0x80c02a887f00ba 0x317412381d304be 0x4bc06f8b9101e2 0x29c0f181330256) (w 0x157c40986d103fa 0x3e402ec6ab0b12 0x21e433b8093012a 0x2600580090dc2)) (q (w 0x17c455083fb194d 0x2554147844910f2 0x2fb2005c009097a 0x1dd454287e30406) (w 0x41626687b281bf 0x204c2db87c701be 0x1aac2c480f10abe 0x28c0ee887e81bf)))))) (q (q (q (q (q (w 0x163441280b7007a 0x3c44338cd10b4e 0x1a2a083c6ab0b12 0x2bcc44d81ad01a6) (w 0x37c08381c90bce 0x219c2af86570996 0x21fc10540df8d56 0x9141018a850146)) (q (w 0x9843f1889b02da 0x37c3b7876902a2 0x14f40dd88f701e2 0x1aac2c4855f1026) (w 0x2bcc00382d08217 0x12a41958955051e 0x17c429e8bb70932 0x71c533400790f2))) (q (q (w 0xb94056410d839a 0x163438a803d002e 0x1aac43381c9068e 0x1c7c0cb8bf30d72) (w 0x2bac50b810d08b6 0x2b638e855f0cae 0x2b447c83470e29 0x1c7c5f986b9000e)) (q (w 0x42c38e8aeb0e46 0x2400586cf142e 0x12f451e89ac800f 0xd1c39f400b9ad6) (w 0x12408280ad8d8a 0x42e0ae85b700b6 0x2b42f3843d0175 0x41c02d80490392)))) (q (q (q (w 0x1484265815d0216 0x219c2af86571026 0x1b4429e86dd0d56 0x1124003800b0d9e) (w 0x13c62c40078012 0x226c05b80f1048a 0x33442d3878104c2 0x2e0ae86ab0b12)) (q (w 0x2b666885a7016d 0x91402a809d036d 0x57424780ad185a 0x91205bc6ab0b12) (w 0x3c444d8a811782 0x16c355858918d2 0x2dc00540bb809e 0x1d1205bc48f000e))) (q (q (w 0x16c02480b70462 0x2de004848f015a 0x14ac037c30300dd 0x984471816d0e86) (w 0x1dbc3b8815109fa 0x21e42f88693016e 0x2404c80070996 0x1bc29640b78892)) (q (w 0x17c434988e30a56 0x243c381406f84c2 0x9c0c585b7068e 0x15f43f181f70406) (w 0x1adc14782a30b12 0x202c0b686ab03b2 0x5440ae80e10fb6 0x1c243878711170a))))) (q (q (q (q (w 0x2404c8007016e 0x22d463440b78892 0xbc2958719194a 0x20c422784531506) (w 0xca070c72302be 0xd4c07081d5005a 0x173c01a887709ca 0x7645428a810b7e)) (q (w 0x163408a8a6700fa 0x18742d38a17091e 0x204c43c869319a2 0xd635588670abe) (w 0x297c01a83471639 0x21e45ce85f10d72 0x1bfc39287231692 0x1c00480b70e3a))) (q (q (w 0x63c5f081a6806b 0x1ecc52384cd032e 0x157c32b8777087a 0x1aac2c4815d1a1e) (w 0x16045238148816f 0x28c0cb818f087a 0x16342db80ad007a 0x343c433855f0cae)) (q (w 0x386355858902ba 0x28c0bb819705a5 0x163441285b7007a 0x57422b86ab10ce) (w 0x6da085c55f0cae 0x1543558867007a 0x2dc130824501c2 0x2de0ae86ab0b12)))) (q (q (q (w 0x1b2402d83470e89 0x34c3ba8b9d0216 0x1ba05bc4cb016e 0x1dc427e889b03ba) (w 0x21e426580b70ede 0x12c4015887c816f 0x16dc5db8499012e 0x2de05b86ce8057)) (q (w 0x1a7c2a3832d16dd 0x34e04380030442 0x34c0af80170f65 0x169c2c68115015e) (w 0x219c272869d19a2 0x157c32b89c70d56 0x1a7a069c8790d26 0x160c38d8221175e))) (q (q (w 0x13c58e83430006 0x271c04380d300aa 0x1c8c5a4871f09ca 0x1bfc03f872515d6) (w 0x195c43380b70e3a 0x21e42af86ab0d26 0xe0038009006a 0x29c36b83c10505)) (q (w 0x574120824704b6 0x2e4201ac6ab0b12 0x2f5418082ed02f2 0x21e0ae85eb08ae) (w 0xebc1bc82dd1431 0x29c36b83c10756 0x29c2070c15d0136 0x1e2086cb15068e))))))) (q (q (q (q (q (q (w 0x1542ba825f1502 0x123c0568813009e 0x91401a81fb0406 0x16242af865701c2) (w 0xc36e815d0d56 0x10f408540798d9e 0x10f403340e1815a 0x160c32f860d010e)) (q (w 0x132c01a820317da 0x16242af86570a42 0x13c02d80550d56 0x21fc015410b8092) (w 0x91c041821f02e2 0xc0407387cb048a 0x1d1c21e8c7b0f66 0x16c027810b0e7e))) (q (q (w 0x132c0ae80e100aa 0x16242af86570a42 0x39e36e802b8d56 0x16dc0bb818f0141) (w 0xd4c41b40a1904a 0x124c2028d0707be 0xc145a98707082a 0x157c3348341162a)) (q (w 0x1c242f087110e16 0x1345a94047808e 0x11c5b086d7162a 0xb741808a410142) (w 0x1c442f08c7b0bd6 0x219c07387090e16 0x1e42af86ab0cae 0xc29080070996)))) (q (q (q (w 0x160c6bc40038012 0x74c00b830102ee 0x1b42003c7b301ca 0xb2c41240038006) (w 0x1e64448032808f 0x4640ba81ab005a 0x7f405388250b6e 0x16c1e840e5891e)) (q (w 0x91412381fb01ca 0x334435585a70b12 0x7f436880a702ba 0x39636e80090006) (w 0x10f4130817117a9 0x1b5408584cb0bb2 0x11c02d8bed0cbe 0x57412282470406))) (q (q (w 0x195c0fe86d1014e 0x1b7435585890abe 0x1b3c001800901ca 0x12440e480208007) (w 0x1dba004c48f015a 0x26004876b12ce 0x5341e084890a61 0x96c5ac40218a32)) (q (w 0x57401086d71722 0x1b7403186ab0b12 0x2cd2004c0030012 0x7744894021829e) (w 0x1124048404782aa 0x169c0ae80fa81cb 0x62c072876b19a2 0x87422480090042))))) (q (q (q (q (w 0x3dc62e40098006 0x78c4b587c904be 0x1c24386815d01cb 0x17c4001821d0012) (w 0x123c2af881310f2 0xc040c840098da2 0x31ec3d9819701cf 0x1cc62e8331034e)) (q (w 0x24ac37087c904be 0x21e42f8801513fe 0x5742af86571026 0x24240c881a681ef) (w 0x31ec180819708e2 0x5743d9855f0cae 0x4400686e101f7 0x3ec0278078801b))) (q (q (w 0x97c62e8107035a 0x21e42f8896b0f92 0x1e60ae855f1026 0x148403c808d0ef5) (w 0x8740ae80f7001a 0x362af86571026 0xa3c06889ff0edd 0x78c4b587c904c2)) (q (w 0x19dc2f8800d0ed6 0x204274400d90f2 0x25c43f8203048e 0x11c40f18c5d104a) (w 0x1c2c2f0815d18f6 0x87400687090e1a 0x16242af86571026 0x2436886ab10ce)))) (q (q (q (w 0x57448940098006 0x157c40981d0801b 0xb456e803280f3 0x9c1478896805b) (w 0x340c5803503ee 0x21f2040c8790be2 0xc10e80350406 0x7640ee804f00aa)) (q (w 0x1b74040848f015a 0x206152809e806b 0x5742f38af304be 0x123c005855f1026) (w 0x27e04e84ba811b 0x2340ee81d910fa 0x2b402a804f006a 0x5742478003043a))) (q (q (w 0x1b3c36e86ab0b12 0xd400a8544806b 0x1a201ac0090006 0xd436840698b86) (w 0xcc0d68896806b 0x18343308087087a 0x16c2bd85830b82 0x574265809f00aa)) (q (w 0x209436780290a42 0x195c43c85f1001a 0x1b7435585890abe 0xa60048035016e) (w 0x87404f8c1701c1 0x57435585890996 0x7740ec8c0c8067 0x148401480330bc2)))))) (q (q (q (q (q (w 0x132c001821d016e 0xd42af86570012 0x35ba014c6dd02ba 0x1b3c03180e100b6) (w 0x1b3a019c4cb0a42 0xa429e803301be 0x2400186dd02ba 0xf44184029806a)) (q (w 0x74c2c68197031e 0x219c2af881300f2 0xd1c48140338d56 0x1bfc03ccb1d00c7) (w 0x1c0ec8830810f 0x1e265821d0a42 0x1c8c03f8b4901a5 0xcc01e80af000e))) (q (q (w 0x1c94043858d022a 0x204c66885a7043a 0x1c7435588670abe 0x1e38f8aeb0dfe) (w 0x1c7410e80790065 0x116a019c71f0dfe 0x2bc2c08831002e 0x169c2c68115007a)) (q (w 0x219c2af865719a2 0x133422d40178d56 0x2a1400b81cb0392 0x1c29e803303b2) (w 0x1c7437f8aeb0e3e 0xd42af86570052 0x1e001821d0012 0x1b74412805b0fc9)))) (q (q (q (w 0x1c36886cf0eda 0x5e1658b908013 0x1b740ae86ab0b12 0xa600386d103fa) (w 0x1c240ae82cb04ad 0x1c36888190052 0x3fc03840098012 0x62c35580950b12)) (q (w 0x7f400184490042 0x8600480070da2 0x1b440fe810901f9 0x1aac2c48007091e) (w 0x1c01080930012 0x97c43f80108043 0x2e4404f805500ba 0x7f43558589043a))) (q (q (w 0x2094006815d0006 0x8400386d10dba 0x19dc37080f90012 0x46010800910f2) (w 0x1624368801703f9 0x5740088ccd0d56 0x2400386d10dba 0x1c3c04f85808023)) (q (w 0x322c238814905d6 0x31ec05287b3032e 0x57407e810918ba 0x4400a86dd13fe) (w 0x1aac40986570b12 0x1b4400480210abe 0xc10e800703fa 0x1e27e806e8007))))) (q (q (q (q (w 0x261e08a771181 0xd1c02481b70d91 0x3c44780090016 0x27404d848f015a) (w 0xb3436a80c30f96 0x1f2c05386d70186 0x112400180c30dba 0xf4c1a18ce48023)) (q (w 0x129c2c883050e0a 0x5e22480030186 0x340f083470d6d 0x3638480170316) (w 0x6436b804d01d5 0x129c18283230a6e 0xc44785b70316 0x1c0c43c85f10892))) (q (q (w 0x1c246688635001a 0x38c1d040178022 0x1c245b08c2f0043 0x13419140298e06) (w 0x11244478057094e 0x90410185808067 0xcc0748d3b150a 0x14c02c80290dae)) (q (w 0x3c40068703002e 0x18b431a86570b12 0x574668855f0d56 0x3600180110e12) (w 0x1c54008c3470d71 0x3437f82cd173a 0x182006c0030186 0x1d4048806b0546)))) (q (q (q (w 0x123c3b8876b12d6 0x2200bc8790be2 0x78c0344009911e 0x229c3708bed054a) (w 0x204c24780090016 0x1f2c04e809b0abe 0x169c31e86d7022a 0x260ae80c319a2)) (q (w 0x2e0f1806b1725 0x246a480f1172a 0x274027801702ba 0x11243e5800f022a) (w 0x33442d380030186 0x157c40988790be2 0x2600686ab0b12 0x2e540f1806b0101))) (q (q (w 0x1c44386815d01e2 0x17c424780090e12 0x16242af881310f2 0x26368800d0d56) (w 0x3622480571125 0x1ac12e823d1725 0x1f245ca81e3002f 0x3c400540298ed6)) (q (w 0x5742b586e1114e 0x21e42f8800f0052 0x1aac2c4855f1026 0x1f2c05386d7013a) (w 0xc0618009001a 0x642004c6d10d9e 0x31ec3d986c908e6 0xac0ae86df068e))))))))) (q (q (q (q (q (q (q (w 0x642005c55f0cae 0x3663d87b308de 0x6c2f580e708ad 0x3e0ae855f0cae) (w 0x3c0ae800d0dbd 0xb342af86570016 0x45402787cb0cce 0x1b740618cd10b4e)) (q (w 0x1eca005c0030012 0x1cfc00dcc7b01ce 0x1b740ae800b0053 0x1f2c166855f0cae) (w 0x33442d38115009e 0x1b3c00180c30012 0x195c00d80668017 0xa200dc15d0abe))) (q (q (w 0x574006402982ba 0x3407880e4801b 0x574014801b001e 0xb3408a804f0dba) (w 0x17c406187cb0cce 0x177c3df85cd10f2 0x363558655142e 0x226c2f3817900c9)) (q (w 0x31ec43380970392 0x4140c786ab0caa 0x285c2ef815d01e2 0x9141018a78801f) (w 0x2a1405082610fc6 0x3c400781d303c6 0x65c50b85df0b9a 0x195463d8301020a)))) (q (q (q (w 0x17840ae87b30d56 0x14f400687090e16 0x1b4400480030016 0x1f2400b896a8007) (w 0x1b5c465874119c2 0x1f2c31e809b013a 0x21e42f8805b00aa 0x2650b85cd0f7e)) (q (w 0x23a005c37315dd 0x62c0d3802702da 0x285c2ef824703ee 0x11c65581ce801b) (w 0x9145f6821f001a 0x17342ef809f048e 0x9742fe400d942e 0x154027887d03f6))) (q (q (w 0x1362007c1550222 0x17f41ce887705fe 0x3c0418085140e 0x72c68884af095a) (w 0x30c668862d001a 0x2c36b86e10222 0x3600180090896 0x1bba007c98d0291)) (q (w 0x31439c80010046 0x3c5f689b100f6 0x1ac12e828f13fe 0x1d0447587c912d6) (w 0x21e433b85f100b6 0x4440618a170f7e 0x1d54541800e8003 0x25ac035882d04ba))))) (q (q (q (q (w 0x343b980730f92 0x15400180090002 0x643c86770be2 0x97c43f8a85039d) (w 0x8c2006c24501e2 0x2fb400681cb1136 0x177c2e6804900aa 0x44422580a9142e)) (q (w 0x20c34285fc801b 0x112c0548111001a 0x1f2c31e8952801b 0x3400bca170f7e) (w 0x2ec0e5889a801b 0x91200dc05b0e8a 0xe342ec80238396 0x6c00b800d0222))) (q (q (w 0x17c42ef80010152 0x112c0018879142e 0x16040788a848003 0x177c0ea81d3032e) (w 0x17342c680a3013a 0x8f4692400d942e 0x163443c85f1001a 0x340208772801b)) (q (w 0x5e0d081d2801b 0x125c0178ced10f9 0x120c14788af0952 0x8f40e3846305a2) (w 0x7740ec81bb02a6 0x754078887e8037 0x3400b81dd0036 0x177c43c85f10896)))) (q (q (q (w 0x28c04e8bbf0cca 0x285c3df81150b9a 0xc00086df0b1a 0x21ea000c6d10d9e) (w 0x45c4d2859f0be2 0x6e5298cde801b 0x1512013c3a51015 0x167c54a86ef0062)) (q (w 0xa643d87390be2 0x98412e823b09f1 0x9c35581d903ba 0xa4247853d11f2) (w 0x29c36b801b089a 0x1b3c001800d0136 0x542eb400d8002 0xc0068acb0a8a))) (q (q (w 0x2d2006c0010376 0x425e800d0902 0x46c00b400d8006 0x6e50b858d0b9a) (w 0x324400680278d9e 0xf7436b400d8d9e 0x281c6268ace8053 0x3c3058bed06b2)) (q (w 0x97c12e862d0cee 0x24cc4b58cd110f2 0xae370800f80aa 0xdcc36b8d6b0052) (w 0x1b3c0018001089a 0x1b82017c00d0662 0xc00084d700ee 0xa4018c02f001a)))))) (q (q (q (q (q (w 0xc226802b0d9e 0x1b5c00683310d9e 0x177c011402b8062 0x8e3428a170922) (w 0xe9c3ac82b504d9 0x321450b87cb0bf6 0xc436b80a70056 0x4367800d005e)) (q (w 0x2902000c6d10006 0x2a0c3278a85087e 0x163404d80b2801b 0x6ac016402b8052) (w 0x1b92016c1d303aa 0xecc37386850e86 0x2faa017c09b19be 0x2a0c471808b03f6))) (q (q (w 0xc63ad87810196 0x774003800d0eb1 0x340188746801b 0x5c0ec81dd005e) (w 0x17ec2e68867022a 0x21e435580a30b4e 0x11342c68cd1142e 0xac01484cb091e)) (q (w 0x1b3c01380010006 0x6a006c6cf1922 0x21fc0ea401b9922 0x1b92013c25d047a) (w 0x113400b81dd000e 0x285c2e6858d10f2 0x112c0bd84cb0dce 0x4001801b1922)))) (q (q (q (w 0xb2003c6cf001a 0x10ec1a984e9047e 0x45436b800b1246 0x26c04e80a70146) (w 0x16342d385cd10ce 0x123c6688a170d56 0x112c0058028801b 0xdcc011400b801a)) (q (w 0x3a006c003000e 0x3436b86e10662 0x2c22680090222 0x20da004c003000e) (w 0xd4c19f843b168e 0xdcc4918a770dce 0x163404d80a70dae 0x60018001000e))) (q (q (w 0x2400080490f45 0xdc36886cf000e 0xe00a89fe8003 0x10dc00081270181) (w 0x1e5c00040078002 0x2e21b80008013 0x49c35581370201 0x1c0fe86d1014e)) (q (w 0x2c00480011b4a 0x601c86cf006e 0x2d0a003c2e50041 0x17c644826f1642) (w 0x142c05e806d0a72 0x155a004c0370002 0x33c05c400b8a22 0x3600e8445111a))))) (q (q (q (q (w 0x3e0f18c910b51 0x43cb80c91719 0x1b845bc800e802b 0x216c028811e801f) (w 0x27643e685a50316 0x1b840f1800100b6 0x345bc86cf0daa 0x11144e184370002)) (q (w 0x3a00bc001001a 0x120c49a400f886e 0x111404c851502a2 0xd4c64887948037) (w 0x30b4588800f0036 0x1b5c3678437002e 0x3e000800d16f2 0x405f844503e9))) (q (q (w 0x1b3c4d288ea802f 0x1e5c00c884e8037 0x6600080bf088a 0x24d424180131189) (w 0x5c00c801b0132 0x11140068b79001e 0x2b436e400d8002 0x1b54247805b0da2)) (q (w 0x3e00684370d9e 0x18a42c480070db9 0x168c36880078caa 0x1c173401393b2) (w 0x79c4ec85a30da2 0x1b3c007800d0daa 0x18b4063839e800f 0x57417282450bba)))) (q (q (q (w 0x2de46898c2d0dba 0x1e5c3688b4b0daa 0x1c093881903fa 0x1e01b800d001e) (w 0xec37080450db5 0x2dcc005400d8002 0xa3c061809b12da 0x30b440582cd134a)) (q (w 0x2e36a8001001a 0xbc2002c50b0009 0x10dc005800f96f2 0x5e47c86d48017) (w 0x1b6c37380ed0dc9 0x1b4436c80a301aa 0x30c03e809b12da 0x334416689a50fea))) (q (q (w 0x40f186e109ba 0x2c21b80170daa 0x21fa005c437001e 0x202c2db80f30442) (w 0x1b7436f815102da 0x6ec4d2809d0146 0x111c04481030dc2 0x16c00080070016)) (q (w 0x1b4421b800d185a 0x9c055400d8daa 0x23e42e681d903ba 0x23dc37386df142e) (w 0x44d2809d0146 0x3436a86d100b6 0x360058437000e 0x1b545bc80130dad))))))) (q (q (q (q (q (w 0x1b3c21b800b001a 0x36007804b0017 0x187407a89fb0db1 0x16c36f8cd1155a) (w 0x20643cb86d516f2 0x2c0038001001a 0x1e01c80370d9e 0xdd429c805f1641)) (q (w 0xdc0048b888017 0x3602f89d48013 0x1c3a007c0010a8a 0x4e37f8707003e) (w 0x1b5c00989390f45 0x35ac1a18c2d16f2 0x1c01b8009001e 0x3e06e8a168013))) (q (q (w 0xdc09880b10ec9 0x2c82009c00106e6 0x1c1ae8001001a 0x3600480010302) (w 0x9bc5a1837d1375 0x40018037000a 0x35c36740038012 0xc61686d70da2)) (q (w 0xe0008037001a 0xc000800b104d 0x406b4003800e 0x1b3c01b80058da2) (w 0x340018c2d0dae 0x26fa001c015006e 0x78c3d54009888a 0x24005c6df0dc2)))) (q (q (q (w 0x2600380030002 0x1b6c3738bd90db1 0x40018009017e 0x18a004c0030016) (w 0x401b858d01ae 0xdcc36b802504b6 0xdcc5bc86cf0002 0x2600380370012)) (q (w 0x406680010511 0x1b72005c009000e 0x1b44006c001001e 0x1b7406c8042801f) (w 0x2e4a00ac7e70dce 0x89447b809d04be 0xfc2e680550da2 0x3c50b893312d6))) (q (q (w 0x1b8436781e3006e 0x5436c400f8012 0x239a00ac48f001a 0x560008015088e) (w 0xdc00a8b9d0021 0x24007800b0006 0x1b3a005c6cf000e 0x1b4401b8b79001a)) (q (w 0x2601b80090016 0x2e00388df0025 0x30b400580050dad 0x248a002c0370012) (w 0x4342c6809b06c2 0x24cc3ed863f0dc2 0x1b42005c00110f2 0x1400586d701ae))))) (q (q (w 0xdc0048c2d0006 0xe3678001000e 0x179c2c681cb01dd 0x1601b8a170bbe) (w 0x404e80db01e5 0x7640ee80050da2 0xc61685e71016 0x636780370012)) (w 0xe40008801000d 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h32 h55 h59 h61 h76 h95 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u97 := (R u106 (R u98 Z1732 98) 106)
  have u100 := (R u106 (R u98 Z1736 98) 106)
  have u102 := (R u106 (R u98 Z1739 98) 106)
  have u114 := (R u106 (R u98 Z1742 98) 106)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u106 Z2117 106)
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
  have u50 := (R (R Z3932 u12 12) u76 76)
  have good : Claims4 f s2536742 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1248,Z2359,Z3633⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),Z2678,Z3832⟩,⟨Z719,(R u34 Z1802 34),Z2972,Z3965⟩,⟨(R u82 Z1007 82),(R u106 (R u98 Z2158 98) 106),Z3325,Z4167⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),(R u63 Z2399 63),Z3697⟩,⟨Z528,(R u32 Z1512 32),(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨(R u95 Z758 95),(R (R Z1899 u97 97) u102 102),Z3071,Z4046⟩,⟨Z1069,(R Z2196 u59 59),Z3462,Z1069⟩⟩,⟨⟨Z275,(R (R Z1363 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3759⟩,⟨(R Z563 u76 76),(R u127 (R u95 Z1598 95) 127),Z2788,Z3909⟩,⟨Z807,(R (R Z2010 u111 111) u119 119),Z3195,Z4110⟩,⟨(R u82 Z1119 82),(R u106 Z2252 106),Z3521,(R u82 Z1119 82)⟩⟩,⟨⟨Z330,(R u32 Z1401 32),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨Z646,Z1752,Z2932,(R (R Z3936 u12 12) u76 76)⟩,⟨Z937,(R u106 Z2093 106),(R u63 Z3265 63),Z4137⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z2326 u111 111) u125 125),Z3582,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1259 u17 17),(R u106 Z2367 106),Z3642⟩,⟨(R u65 Z440 65),(R u95 Z1485 95),(R (R Z2696 u100 100) u114 114),Z3840⟩,⟨Z723,Z1855,(R (R Z2991 u42 42) u50 50),Z3975⟩,⟨(R u82 Z1012 82),(R u106 Z2166 106),Z3333,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2448,Z3719⟩,⟨Z532,Z1525,Z2753,Z3882⟩,⟨Z779,(R u34 Z1910 34),(R Z3092 u59 59),Z4054⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3467,Z1076⟩⟩,⟨⟨(R u23 Z308 23),(R u95 Z1368 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨Z621,(R u32 Z1620 32),(R (R Z2805 u102 102) u114 114),Z3916⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u104 Z2057 104),(R Z3200 u61 61),Z4115⟩,⟨(R u23 Z1132 23),Z2281,Z3540,(R u23 Z1132 23)⟩⟩,⟨⟨Z341,(R Z1418 u12 12),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨Z652,Z1765,(R (R Z2938 u59 59) u61 61),Z3940⟩,⟨Z963,(R u106 Z2100 106),(R u63 Z3269 63),Z4153⟩,⟨(R u32 Z1197 32),Z2332,Z3595,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,(R Z2379 u102 102),Z3665⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),Z2710,Z3854⟩,⟨Z735,Z1872,(R u106 Z2997 106),Z3980⟩,⟨Z1032,Z2174,Z3341,Z1032⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1325 82),(R Z2460 u40 40),Z3733⟩,⟨Z554,Z1535,Z2762,Z3886⟩,⟨Z786,Z1958,(R (R Z3118 u123 123) u128 128),Z4060⟩,⟨(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),Z3491,(R u18 Z1087 18)⟩⟩,⟨⟨Z315,(R u95 Z1378 95),Z2604,Z3774⟩,⟨Z631,(R u32 (R Z1629 u31 31) 32),(R Z2881 u55 55),(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u104 (R (R Z2063 u100 100) u102 102) 104),Z3223,Z4124⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2299 u61 61),Z3559,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u104 Z383 104),Z1447,Z2654,Z3816⟩,⟨Z659,Z1789,Z2958,Z3951⟩,⟨(R u18 Z972 18),Z2109,(R u63 (R u32 Z3273 32) 63),Z4157⟩,⟨Z1224,Z2339,Z3614,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1285 u81 81),(R u63 Z2392 63),Z3683⟩,⟨(R u106 Z504 106),Z1506,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R Z750 u31 31),Z1892,Z3004,Z4040⟩,⟨Z1043,Z2185,Z3441,Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R (R Z2484 u111 111) u128 128),Z3742⟩,⟨(R Z559 u76 76),(R Z1547 u96 96),(R Z2778 u50 50),Z3901⟩,⟨(R u32 Z793 32),(R (R Z1983 u40 40) u55 55),(R (R Z3122 u123 123) u128 128),Z4104⟩,⟨(R u82 Z1103 82),Z2231,Z3498,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 Z319 23),(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨Z637,(R u34 Z1719 34),(R u104 Z2904 104),(R (R Z3930 u12 12) u76 76)⟩,⟨Z926,Z2080,(R (R Z3227 u125 125) u128 128),Z4131⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2320,Z3574,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨Z400,Z1464,Z2665,Z3827⟩,⟨Z671,(R (R Z1794 u97 97) u100 100),(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨(R u18 Z985 18),(R u106 (R u98 Z2151 98) 106),Z3319,Z4163⟩,⟨Z1236,(R Z2354 u42 42),Z3618,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1251,(R u106 Z2361 106),Z3635⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2680,Z3833⟩,⟨Z720,(R u34 Z1813 34),Z2978,Z3969⟩,⟨(R u82 Z1009 82),(R u106 (R u98 Z2160 98) 106),Z3327,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u18 Z1297 18),(R u63 Z2401 63),Z3704⟩,⟨Z529,(R u32 Z1513 32),(R Z2749 u119 119),Z3879⟩,⟨(R u95 Z762 95),(R (R Z1900 u97 97) u102 102),Z3085,Z4048⟩,⟨(R (R Z1070 u81 81) u87 87),Z2198,Z3463,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨Z276,(R (R Z1364 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3760⟩,⟨Z618,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2794,Z3912⟩,⟨Z812,(R u104 Z2045 104),Z3196,Z4111⟩,⟨(R u82 Z1120 82),Z2255,Z3524,(R u82 Z1120 82)⟩⟩,⟨⟨Z331,Z1403,(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨Z648,Z1754,(R (R Z2933 u59 59) u61 61),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z941 u17 17),(R u106 Z2094 106),(R u63 Z3266 63),Z4138⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z2328 u111 111) u125 125),Z3589,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1260 u17 17),(R u106 Z2368 106),Z3649⟩,⟨(R u65 Z443 65),(R u95 Z1487 95),(R (R Z2697 u100 100) u114 114),Z3847⟩,⟨Z724,Z1866,Z2992,Z3976⟩,⟨Z1023,Z2170,Z3335,Z1023⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),(R Z2456 u40 40),Z3721⟩,⟨(R Z534 u12 12),Z1532,Z2755,Z3883⟩,⟨(R u32 Z780 32),(R u34 Z1911 34),(R Z3093 u59 59),Z4055⟩,⟨(R u18 Z1077 18),(R (R Z2219 u111 111) u123 123),Z3473,(R u18 Z1077 18)⟩⟩,⟨⟨Z309,Z1370,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨Z622,(R u32 Z1623 32),Z2859,Z3917⟩,⟨(R u82 Z906 82),(R u104 (R (R Z2058 u100 100) u102 102) 104),(R Z3201 u61 61),Z4120⟩,⟨(R u23 Z1135 23),Z2285,Z3542,(R u23 Z1135 23)⟩⟩,⟨⟨Z344,Z1424,Z2647,Z3808⟩,⟨Z653,Z1766,Z2946,Z3944⟩,⟨(R (R Z964 u81 81) u87 87),Z2102,(R u63 Z3270 63),Z4154⟩,⟨(R u32 Z1199 32),Z2333,Z3596,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,(R u63 Z2385 63),Z3668⟩,⟨(R u65 Z450 65),(R u32 Z1502 32),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R Z747 u31 31),(R Z1874 u33 33),Z2998,Z4034⟩,⟨(R u23 Z1037 23),Z2177,Z3385,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R u104 Z2472 104),Z3735⟩,⟨Z556,Z1536,Z2767,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u32 Z787 32),Z1971,(R (R Z3119 u123 123) u128 128),Z4061⟩,⟨(R u18 Z1089 18),Z2223,Z3493,(R u18 Z1089 18)⟩⟩,⟨⟨(R u23 Z316 23),(R u95 Z1379 95),Z2610,Z3786⟩,⟨Z632,(R u32 (R Z1630 u31 31) 32),(R (R Z2883 u40 40) u55 55),(R (R Z3924 u12 12) u76 76)⟩,⟨Z917,Z2064,(R (R Z3224 u125 125) u128 128),Z4127⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2300 u61 61),Z3560,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u104 Z394 104),Z1452,Z2655,Z3817⟩,⟨Z660,Z1790,(R (R Z2959 u123 123) u125 125),Z3952⟩,⟨(R u18 Z974 18),(R Z2116 u97 97),(R u63 (R u32 Z3274 32) 63),Z4158⟩,⟨Z1227,Z2343,Z3615,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1286 u81 81),(R u63 Z2394 63),Z3684⟩,⟨Z512,Z1507,Z2732,Z3868⟩,⟨Z751,Z1893,(R u106 Z3007 106),Z4041⟩,⟨(R Z1048 u17 17),(R Z2191 u59 59),Z3447,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,Z2488,Z3745⟩,⟨(R Z560 u76 76),(R Z1548 u96 96),(R Z2779 u50 50),Z3902⟩,⟨(R u32 Z797 32),(R Z1984 u55 55),(R Z3123 u128 128),Z4105⟩,⟨(R u82 Z1107 82),Z2240,Z3500,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1394,(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨Z638,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u42 42) u50 50),(R (R Z2907 u119 119) u128 128),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u23 Z934 23),Z2083,(R Z3229 u128 128),Z4132⟩,⟨(R u23 Z1186 23),(R (R Z2323 u111 111) u125 125),Z3575,(R u23 Z1186 23)⟩⟩,⟨⟨Z406,(R Z1468 u31 31),(R Z2670 u50 50),Z3829⟩,⟨Z695,(R (R Z1795 u97 97) u100 100),Z2965,Z3959⟩,⟨(R u82 Z997 82),(R u106 (R u98 Z2152 98) 106),Z3321,Z4164⟩,⟨Z1239,(R Z2355 u42 42),Z3619,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,(R u106 Z2362 106),Z3639⟩,⟨(R u1 Z424 1),(R u95 Z1474 95),Z2682,Z3835⟩,⟨Z721,Z1852,(R (R Z2989 u42 42) u50 50),Z3971⟩,⟨(R u82 Z1010 82),(R u106 (R u98 Z2161 98) 106),Z3328,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R u63 Z2402 63),Z3706⟩,⟨Z530,(R u32 Z1515 32),(R (R Z2750 u119 119) u125 125),Z3880⟩,⟨(R Z772 u111 111),(R (R Z1901 u97 97) u102 102),Z3087,Z4049⟩,⟨(R (R Z1071 u81 81) u87 87),Z2200,Z3464,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨Z287,(R (R Z1366 u31 31) u59 59),Z2525,Z3762⟩,⟨Z619,(R u32 Z1617 32),(R (R Z2802 u102 102) u114 114),Z3913⟩,⟨Z818,(R u104 Z2046 104),(R Z3198 u61 61),Z4112⟩,⟨(R u82 Z1121 82),(R u106 Z2261 106),Z3525,(R u82 Z1121 82)⟩⟩,⟨⟨Z333,(R u32 Z1407 32),(R Z2643 u119 119),Z3803⟩,⟨Z650,Z1763,(R (R Z2934 u59 59) u61 61),(R (R Z3938 u12 12) u76 76)⟩,⟨Z952,(R u106 Z2096 106),(R u63 Z3267 63),Z4139⟩,⟨(R u23 Z1192 23),Z2329,Z3591,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨Z88,Z1265,Z2371,Z3651⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),(R (R Z2699 u100 100) u114 114),Z3848⟩,⟨Z726,Z1867,(R u106 Z2994 106),Z3977⟩,⟨(R u23 Z1025 23),Z2171,Z3337,(R u23 Z1025 23)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2458,Z3722⟩,⟨(R Z536 u12 12),Z1533,Z2756,Z3884⟩,⟨Z781,(R u34 Z1922 34),(R Z3094 u59 59),Z4056⟩,⟨(R u18 Z1081 18),(R Z2220 u123 123),Z3488,(R u18 Z1081 18)⟩⟩,⟨⟨(R u23 Z310 23),(R u95 Z1372 95),Z2594,Z3771⟩,⟨Z628,(R u32 (R Z1627 u31 31) 32),Z2872,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u82 Z907 82),(R u104 (R (R Z2059 u100 100) u102 102) 104),Z3221,Z4122⟩,⟨(R u23 Z1141 23),Z2294,Z3543,(R u23 Z1141 23)⟩⟩,⟨⟨(R Z347 u87 87),Z1429,Z2652,Z3810⟩,⟨Z654,(R Z1768 u33 33),Z2947,Z3945⟩,⟨Z970,Z2103,(R u63 (R u32 Z3271 32) 63),Z4155⟩,⟨(R u32 Z1200 32),Z2337,Z3602,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1280,(R u63 Z2388 63),Z3670⟩,⟨(R u65 Z452 65),(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R Z748 u31 31),(R Z1875 u33 33),(R u106 Z3001 106),Z4038⟩,⟨(R u23 Z1038 23),Z2179,Z3422,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u104 Z2476 104),Z3739⟩,⟨Z557,Z1545,Z2768,Z3896⟩,⟨(R u32 Z791 32),(R (R Z1979 u40 40) u55 55),(R (R Z3120 u123 123) u128 128),Z4063⟩,⟨(R u18 Z1094 18),Z2228,Z3495,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 Z317 23),Z1381,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z633,(R u32 (R Z1631 u31 31) 32),(R (R Z2884 u40 40) u55 55),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u23 Z922 23),Z2076,(R (R Z3225 u125 125) u128 128),Z4128⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2302 u61 61),Z3561,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u104 Z395 104),Z1453,Z2656,Z3823⟩,⟨Z664,Z1791,(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u18 Z981 18),(R u106 (R u98 Z2145 98) 106),Z3317,Z4160⟩,⟨(R (R Z1230 u87 87) u96 96),Z2344,Z3616,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1288,(R u63 Z2396 63),Z3686⟩,⟨Z524,Z1509,Z2736,Z3873⟩,⟨(R u95 Z753 95),Z1894,(R u106 Z3010 106),Z4044⟩,⟨Z1058,(R Z2193 u59 59),Z3451,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1349,Z2499,Z3756⟩,⟨(R Z561 u76 76),(R u127 (R u95 Z1592 95) 127),Z2781,Z3906⟩,⟨(R Z799 u12 12),(R u104 Z1985 104),Z3177,Z4108⟩,⟨(R u82 Z1109 82),(R (R Z2247 u12 12) u42 42),Z3505,(R u82 Z1109 82)⟩⟩,⟨⟨Z322,(R u32 Z1395 32),Z2623,Z3794⟩,⟨Z640,Z1746,Z2912,(R (R Z3934 u12 12) u76 76)⟩,⟨(R u23 Z935 23),(R (R Z2089 u33 33) u42 42),(R u63 Z3235 63),Z4135⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z2324 u111 111),Z3578,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),(R Z2671 u50 50),Z3830⟩,⟨Z703,(R (R Z1796 u97 97) u100 100),Z2966,Z3960⟩,⟨(R u82 Z998 82),(R u106 (R u98 Z2154 98) 106),Z3323,Z4165⟩,⟨Z1242,(R u106 Z2356 106),Z3620,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u17 17),Z2365,Z3641⟩,⟨(R u1 Z426 1),(R u95 Z1484 95),Z2691,Z3837⟩,⟨Z722,Z1854,(R (R Z2990 u42 42) u50 50),Z3972⟩,⟨(R u82 Z1011 82),(R u106 (R u98 Z2163 98) 106),Z3331,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2435,Z3716⟩,⟨Z531,(R u32 Z1516 32),(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨Z777,(R (R Z1903 u97 97) u102 102),Z3091,Z4053⟩,⟨(R (R Z1072 u81 81) u87 87),Z2211,Z3465,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z620,(R u32 Z1618 32),(R (R Z2804 u102 102) u114 114),Z3914⟩,⟨(R (R Z824 u76 76) u96 96),(R u104 Z2047 104),(R Z3199 u61 61),Z4113⟩,⟨(R u23 Z1130 23),Z2276,Z3536,(R u23 Z1130 23)⟩⟩,⟨⟨Z335,(R u32 Z1412 32),(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨Z651,Z1764,(R (R Z2935 u59 59) u61 61),(R (R Z3939 u12 12) u76 76)⟩,⟨Z953,(R u106 Z2097 106),(R u63 (R u32 Z3268 32) 63),Z4140⟩,⟨(R u32 Z1196 32),Z2331,Z3594,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,(R u106 Z2374 106),Z3661⟩,⟨(R u65 Z447 65),Z1500,Z2700,Z3849⟩,⟨Z729,Z1868,Z2995,Z3979⟩,⟨(R u23 Z1027 23),Z2172,Z3339,(R u23 Z1027 23)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R Z2459 u40 40),Z3726⟩,⟨Z551,Z1534,Z2757,Z3885⟩,⟨(R u32 Z785 32),(R u34 Z1924 34),(R Z3096 u59 59),Z4059⟩,⟨(R u18 Z1083 18),(R (R Z2221 u111 111) u123 123),Z3489,(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z314 23),(R u95 Z1373 95),Z2598,Z3773⟩,⟨Z630,(R u32 (R Z1628 u31 31) 32),(R (R Z2880 u40 40) u55 55),(R (R Z3919 u12 12) u76 76)⟩,⟨(R u82 Z910 82),(R u104 (R (R Z2060 u100 100) u102 102) 104),Z3222,Z4123⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2297 u61 61),Z3553,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z353,(R (R Z1441 u76 76) u96 96),Z2653,Z3813⟩,⟨Z657,(R Z1769 u33 33),Z2948,Z3949⟩,⟨(R u18 Z971 18),Z2106,(R u63 Z3272 63),Z4156⟩,⟨(R u32 Z1202 32),Z2338,Z3613,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1282 u81 81),(R u63 Z2390 63),Z3680⟩,⟨(R u106 Z492 106),(R u32 Z1504 32),(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨(R Z749 u31 31),(R Z1877 u33 33),(R u106 Z3003 106),Z4039⟩,⟨(R u23 Z1039 23),Z2183,Z3427,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u104 Z2479 104),Z3741⟩,⟨Z558,Z1546,(R Z2776 u50 50),Z3897⟩,⟨Z792,(R (R Z1982 u40 40) u55 55),(R Z3121 u123 123),Z4064⟩,⟨(R u18 Z1095 18),Z2229,Z3496,(R u18 Z1095 18)⟩⟩,⟨⟨Z318,(R u95 Z1384 95),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z634,(R u32 Z1632 32),(R u104 Z2897 104),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u23 Z924 23),Z2077,(R (R Z3226 u125 125) u128 128),Z4129⟩,⟨Z1182,Z2307,Z3572,Z1182⟩⟩,⟨⟨(R u104 Z399 104),Z1455,Z2664,Z3826⟩,⟨Z665,Z1792,(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u18 Z983 18),(R u106 (R u98 Z2148 98) 106),Z3318,Z4161⟩,⟨Z1235,Z2345,Z3617,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R u63 Z2398 63),Z3688⟩,⟨Z525,Z1510,(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨(R u95 Z756 95),Z1898,(R Z3013 u114 114),Z4045⟩,⟨Z1059,(R Z2195 u59 59),Z3460,Z1059⟩⟩,⟨⟨Z244,Z1355,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3758⟩,⟨(R Z562 u76 76),(R u127 (R u95 Z1595 95) 127),Z2783,Z3908⟩,⟨Z805,Z1997,Z3194,Z4109⟩,⟨(R u82 Z1113 82),(R u106 Z2250 106),Z3517,(R u82 Z1113 82)⟩⟩,⟨⟨Z328,(R u32 Z1399 32),Z2636,Z3799⟩,⟨Z645,Z1751,Z2922,(R (R Z3935 u12 12) u76 76)⟩,⟨(R u23 Z936 23),(R u106 Z2091 106),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4136⟩,⟨(R u23 Z1189 23),(R (R Z2325 u111 111) u125 125),Z3579,(R u23 Z1189 23)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R Z2673 u50 50),Z3831⟩,⟨Z718,(R u34 Z1801 34),Z2969,Z3964⟩,⟨(R u82 Z1000 82),(R u106 (R u98 Z2157 98) 106),Z3324,Z4166⟩,⟨Z1247,Z2358,Z3632,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
