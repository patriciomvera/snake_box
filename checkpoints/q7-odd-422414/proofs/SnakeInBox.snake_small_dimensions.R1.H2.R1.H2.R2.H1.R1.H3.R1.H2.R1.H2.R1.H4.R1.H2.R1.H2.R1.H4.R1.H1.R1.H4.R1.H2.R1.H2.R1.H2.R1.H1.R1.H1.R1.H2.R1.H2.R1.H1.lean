import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8120639543) (lf 6376054863) (lf 3359031)) (node (lf 99516339626131) (lf 47834058006599) (lf 58830516477995) (lf 3457393)) (node (lf 368681) (lf 100949364644900102929432590) (lf 134706483716275) (lf 16241639538)) (node (lf 91277957943850287122169894) (lf 47834326425623) (lf 68727329366109) (lf 131953878499386))) (node (node (lf 13355835527) (lf 33539064487979) (lf 827491) (lf 3342661)) (node (lf 819742003734659206) (lf 963883583378350214) (lf 68727060930637) (lf 3539321)) (node (lf 56628540137479) (lf 14027448525) (lf 136905641320661) (lf 14630469667)) (node (lf 63225878454323) (lf 5973401685) (lf 1056879) (lf 14362001475))) (node (node (lf 95118293049483) (lf 106115557187765) (lf 128108608643239) (lf 3490135)) (node (lf 102814874558611) (lf 58829979623499) (lf 7449960551) (lf 1294492)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 7986667575) (lf 548910)) (node (lf 4094074931) (lf 52233044189211) (lf 3293443) (lf 138552290541646))) (node (node (lf 1812127763) (lf 4228309039) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 990895282651873420) (lf 7315497035) (lf 132506789224625) (lf 16644276344)) (node (lf 4094009387) (lf 14564368595) (lf 136904768684216) (lf 119858981978166)) (node (lf 65424633258023) (lf 990912328639266970) (lf 3309861) (lf 15435874405)))) (node (node (node (lf 1204363) (lf 136901614297269) (lf 1802448) (lf 3506487)) (node (lf 5838659603) (lf 56630151012359) (lf 13355938164155175485482) (lf 3391859)) (node (lf 1482915) (lf 114912858267791) (lf 133605898215603) (lf 1335342)) (node (lf 1450033) (lf 103367511432038389123694614) (lf 14020102025498824900668) (lf 1572931))) (node (node (lf 4899282953) (lf 11584834534455804051482) (lf 1892455) (lf 3408207)) (node (lf 963870386419851398) (lf 5973286983) (lf 139104396091627) (lf 3391869)) (node (lf 127005875298439) (lf 16174948559) (lf 1117027414004367540) (lf 15436374118)) (node (lf 92484965266054652776169490) (lf 8120901705) (lf 974943) (lf 16107044931))) (node (node (lf 3154239499) (lf 103916399665309) (lf 127558852821158) (lf 3440987)) (node (lf 102815008776339) (lf 99740291179273090748661770) (lf 7449927727) (lf 12215091254)) (node (lf 1400875) (lf 133605361361107) (lf 113643749955258445950943320) (lf 827438)) (node (lf 12416622771) (lf 50033349713947) (lf 3449251) (lf 128657222615126))) (node (node (lf 5570256915) (lf 12953551024) (lf 136904835915977) (lf 3359083)) (node (lf 10671571094) (lf 14832738507) (lf 132506722107568) (lf 1294382)) (node (lf 11879686315) (lf 16443449557) (lf 2072795) (lf 131953610063926)) (node (lf 93696104730988573316399126) (lf 14832853205) (lf 3326247) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 136902151184565) (lf 63229100089443) (lf 3440955)) (node (lf 47832446984199) (lf 127007486189767) (lf 15772442827) (lf 3539315)) (node (lf 98967590600866) (lf 114363102478478) (lf 66528306159701) (lf 12483584058)) (node (lf 7583703087) (lf 118211661586583) (lf 16980484317) (lf 1572965))) (node (node (lf 5033517067) (lf 12685107355) (lf 65427989127239) (lf 3539279)) (node (lf 1269787) (lf 14027399367) (lf 139104396091565) (lf 3539325)) (node (lf 1384489) (lf 1728595) (lf 8121147495) (lf 16107462768)) (node (lf 102816619585683) (lf 16711885015) (lf 778303) (lf 117661569302606))) (node (node (lf 5301985295) (lf 106115557073053) (lf 127008761233574) (lf 3514795)) (node (lf 120409073901723) (lf 120410282221707) (lf 62129722695761) (lf 13825704014)) (node (lf 58827831894059) (lf 133605092909203) (lf 113643749955257345633878072) (lf 16241279022)) (node (lf 12416622741) (lf 12765570287405265141786) (lf 3383707) (lf 138552827412566))) (node (node (lf 12013707411) (lf 680003) (lf 132506789159081) (lf 3539307)) (node (lf 319523) (lf 14027432077) (lf 13651122103080490647634) (lf 1294403)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 1990843) (lf 12886425658)) (node (lf 100617327796375) (lf 16980353237) (lf 3359023) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 1116998273120764072) (lf 133606435250403) (lf 3350935)) (node (lf 100615985488007) (lf 127008023109831) (lf 62129722712141) (lf 3408249)) (node (lf 56628540153895) (lf 62127843434573) (lf 68727597867093) (lf 13825064995)) (node (lf 105564995944616) (lf 118761685827734) (lf 139104664395965) (lf 16241918066))) (node (node (lf 11476787339) (lf 1548349) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 87421711769747) (lf 15638077641) (lf 7584211051) (lf 3441023)) (node (lf 7046832169) (lf 50033618214931) (lf 7986896983) (lf 16912769148)) (node (lf 8929061901273753084066) (lf 1117012018962530504) (lf 8658034801) (lf 128656685744206))) (node (node (lf 5435940877) (lf 9298023808194401632412) (lf 66527500754985) (lf 3359079)) (node (lf 121508719730843) (lf 981897982156300426) (lf 111225898279995991730552880) (lf 15436316774)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 136904835801273) (lf 12886392886)) (node (lf 1499191) (lf 14698569931) (lf 3178789) (lf 131956025983066))) (node (node (lf 12013756563) (lf 1745097) (lf 1117020816129196200) (lf 3285391)) (node (lf 1368227) (lf 52232104534087) (lf 16443662563) (lf 1294437)) (node (lf 34637770743847) (lf 52232775720983) (lf 1135040162709586106) (lf 119859250413626)) (node (lf 100617260679318) (lf 16980353181) (lf 3506479) (lf 136355146301546))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 8120639541) (lf 14832836817) (lf 3408183)) (node (lf 116560313360530) (lf 56630687899719) (lf 13355938164705535475786) (lf 3482023)) (node (lf 10773348927599370633250) (lf 100949364644899552838074382) (lf 16309313747) (lf 16644292728)) (node (lf 91277957943850287122169870) (lf 103367511432038939215151174) (lf 68727329366077) (lf 133053390143546))) (node (node (lf 11208417415) (lf 33539064487963) (lf 860261) (lf 3293511)) (node (lf 963857191810515078) (lf 1035941177416278150) (lf 68727060930605) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 132505178595533) (lf 136905641320629) (lf 14631067738)) (node (lf 32439284424723) (lf 66526426882121) (lf 1056863) (lf 14630469699))) (node (node (lf 112710479093899) (lf 106115557187757) (lf 128108608413863) (lf 3539287)) (node (lf 120407060603027) (lf 58829979639883) (lf 7449960527) (lf 1277987)) (node (lf 12416589993) (lf 120410953392339) (lf 2039929) (lf 13825065006)) (node (lf 7852171315) (lf 51133398278171) (lf 3326211) (lf 119861129461846))) (node (node (lf 3422740499) (lf 106115557171377) (lf 136905372803303) (lf 3228009)) (node (lf 990895282651824268) (lf 7315529805) (lf 132506990739664) (lf 16912711804)) (node (lf 7315234859) (lf 14832804051) (lf 1121530463204868280) (lf 12214640694)) (node (lf 93696104730989123407855654) (lf 1810525) (lf 3326245) (lf 15704342629)))) (node (node (node (lf 1335435) (lf 106115288719529) (lf 1769680) (lf 3522871)) (node (lf 5838659591) (lf 98531217785703672605851654) (lf 15906726115) (lf 3424627)) (node (lf 1417385) (lf 113813078204559) (lf 1099011914909499570) (lf 12214255651)) (node (lf 3288719405) (lf 119311441748167) (lf 14020102025498824769596) (lf 13825998926))) (node (node (lf 1138699) (lf 11584834534455803985946) (lf 65427989127267) (lf 3440975)) (node (lf 466967) (lf 7047028807) (lf 132507057873101) (lf 3416479)) (node (lf 819747502366670982) (lf 16174948557) (lf 1135041812513849524) (lf 15704342563)) (node (lf 92487031301390908245950482) (lf 14564384981) (lf 974911) (lf 16241279043))) (node (node (lf 5301723147) (lf 103916399599773) (lf 1044962122311188646) (lf 3473755)) (node (lf 120407194820755) (lf 120410416455883) (lf 7449731119) (lf 12483526714)) (node (lf 32438747504683) (lf 120410819158163) (lf 113643749955258445950943288) (lf 15435874350)) (node (lf 12685058227) (lf 12765570287955625001034) (lf 3482023) (lf 131955757547606))) (node (node (lf 5570453523) (lf 12953518256) (lf 136904835915945) (lf 3391851)) (node (lf 10671571086) (lf 15906480331) (lf 1085497268139327664) (lf 12215107638)) (node (lf 12684992683) (lf 14564368533) (lf 2072763) (lf 133053121708086)) (node (lf 101717107957927) (lf 14832853197) (lf 3162411) (lf 128658296356966)))) (node (node (node (lf 1543626759) (lf 136902151184553) (lf 106993846205060452603936802) (lf 3473723)) (node (lf 100615985488019) (lf 113812943986823) (lf 1062978719843958954) (lf 3277173)) (node (lf 1368103) (lf 114363102445710) (lf 66528306159669) (lf 1572899)) (node (lf 7583703085) (lf 118761685926086) (lf 16980484285) (lf 15436611686))) (node (node (lf 9597722763) (lf 102816351084699) (lf 57731273252903) (lf 3162451)) (node (lf 50031738707987) (lf 14564270279) (lf 1080994218401956012) (lf 3359103)) (node (lf 3288670247) (lf 50033618231379) (lf 8121147479) (lf 16241279011)) (node (lf 133603213631667) (lf 136903762043081) (lf 14093888997944969642046) (lf 119860592590926))) (node (node (lf 113810124955787) (lf 139101174472877) (lf 1908841) (lf 3162467)) (node (lf 6862900449933387776138) (lf 129207314800843) (lf 111225898279995991999184976) (lf 14362574934)) (node (lf 58827026554891) (lf 981902380739747986) (lf 136905641238745) (lf 16643981358)) (node (lf 16443187381) (lf 14832853203) (lf 3227925) (lf 14630559834))) (node (node (lf 10403111059) (lf 811075) (lf 136904835670185) (lf 3178861)) (node (lf 352291) (lf 15906611405) (lf 13651122103080490647602) (lf 13825720398)) (node (lf 12684992653) (lf 1761367) (lf 1925339) (lf 12482797626)) (node (lf 101167352135846) (lf 14832803997) (lf 3408175) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 1531963) (lf 128658297348258) (lf 3547567)) (node (lf 118208171532423) (lf 118211393151111) (lf 62129722712109) (lf 3424633)) (node (lf 30239724199943) (lf 7583965263) (lf 68727597867061) (lf 13825761358)) (node (lf 131953275011240) (lf 118211594469526) (lf 139104127525053) (lf 16644571256))) (node (node (lf 13624270987) (lf 68723570860085) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 87421711769739) (lf 15638143177) (lf 7584211047) (lf 3473791)) (node (lf 7046897705) (lf 63227757748243) (lf 7986896951) (lf 12214255662)) (node (lf 8929043885775664726162) (lf 1794139) (lf 3162371) (lf 131955220676686))) (node (node (lf 663567) (lf 9298010295745849426076) (lf 66528037642313) (lf 3408231)) (node (lf 846763051944411276) (lf 1053962173263995018) (lf 132507057856721) (lf 15704752234)) (node (lf 837764100167843978) (lf 6241820755) (lf 136905574121688) (lf 12214362166)) (node (lf 31339772796951) (lf 120410684874907) (lf 3195173) (lf 133055537627226))) (node (node (lf 14161240211) (lf 1745101) (lf 1117024664621220008) (lf 3375473)) (node (lf 1400995) (lf 61028197556295) (lf 16443662547) (lf 15436333158)) (node (lf 25841409253391) (lf 48934106488855) (lf 2072701) (lf 12483076154)) (node (lf 1515577) (lf 9298154428528259072156) (lf 3522863) (lf 138554169589866))))) (node (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 8120639529) (lf 14765719760) (lf 3424567)) (node (lf 1237015) (lf 56630687948871) (lf 13355938164705535475754) (lf 3539313)) (node (lf 1384611) (lf 114912858300615) (lf 16309313715) (lf 16912728188)) (node (lf 91277957943850287122137102) (lf 103367511432038939215151126) (lf 68727329235005) (lf 136351925076026))) (node (node (lf 13355901063) (lf 33539064422427) (lf 893029) (lf 3342667)) (node (lf 963870386419851410) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 14027448521) (lf 139104933028053) (lf 1335397)) (node (lf 63225878470707) (lf 8120901719) (lf 1056831) (lf 15435874371))) (node (node (lf 112161729912970) (lf 106115557187741) (lf 127008828350631) (lf 3359067)) (node (lf 102814874558603) (lf 50033081278475) (lf 7449960495) (lf 1335452)) (node (lf 15637815465) (lf 133605092925651) (lf 66528440393833) (lf 14362001454)) (node (lf 4094107701) (lf 51133398212635) (lf 3350935) (lf 14362124374))) (node (node (lf 5570224147) (lf 106115490054320) (lf 132506789404873) (lf 3309929)) (node (lf 87421577519247) (lf 7315628109) (lf 132506990739632) (lf 1294371)) (node (lf 7315365933) (lf 16443416787) (lf 2072819) (lf 126456051843126)) (node (lf 93696104730989123407855638) (lf 68725718605909) (lf 3162407) (lf 16107044965)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 14765719760) (lf 3359035)) (node (lf 5838921751) (lf 98531217821732469624815622) (lf 130307900334283) (lf 3473779)) (node (lf 1482921) (lf 114363102478534) (lf 2007157) (lf 12215148598)) (node (lf 62125695688749) (lf 119311441748119) (lf 14020102025498287898684) (lf 14362869846))) (node (node (lf 5033287691) (lf 11584834533905444192282) (lf 57731273482311) (lf 3457359)) (node (lf 729145) (lf 7047094345) (lf 132507057873069) (lf 3441021)) (node (lf 1035920284480454790) (lf 16174948553) (lf 1135043461982617780) (lf 15704809578)) (node (lf 102816619602099) (lf 136903762043093) (lf 909407) (lf 16643981379))) (node (node (lf 3154239495) (lf 106115557138589) (lf 1044962122311188646) (lf 3490139)) (node (lf 102815008776331) (lf 129206509478091) (lf 1974385) (lf 1573020)) (node (lf 58827831877675) (lf 133605361377491) (lf 113643749955258445950812216) (lf 15704342574)) (node (lf 16443154611) (lf 12765570287955625000986) (lf 3514795) (lf 133055269191766))) (node (node (lf 10134659219) (lf 581699) (lf 136905372803273) (lf 3457387)) (node (lf 10671538318) (lf 14832771277) (lf 1990771) (lf 12483543098)) (node (lf 12685025453) (lf 16443482325) (lf 1990891) (lf 136351656640566)) (node (lf 101717107957911) (lf 16980353243) (lf 3309867) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 864792845495992488) (lf 106994141352965631956762658) (lf 3522875)) (node (lf 118208171532435) (lf 127008023060679) (lf 1941613) (lf 3252619)) (node (lf 30239724216359) (lf 113813011087502) (lf 68727329415253) (lf 1573027)) (node (lf 132504104607917) (lf 972895731106496662) (lf 16980353213) (lf 15705047146))) (node (node (lf 10403029131) (lf 12550824091) (lf 65427854647335) (lf 3293523)) (node (lf 50031738707979) (lf 15638012103) (lf 1135037413930401964) (lf 3383707)) (node (lf 3825541159) (lf 63228026200147) (lf 8121147447) (lf 16241680498)) (node (lf 133602945163411) (lf 16711885013) (lf 8658067577) (lf 13825253454))) (node (node (lf 113810124955783) (lf 139101174472861) (lf 66528037642343) (lf 3309923)) (node (lf 8043618171440365453450) (lf 120410416439435) (lf 111225898279995991999184944) (lf 14631010394)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 136905641238713) (lf 16912449582)) (node (lf 12685058197) (lf 121510733439131) (lf 3522841) (lf 126458467762266))) (node (node (lf 12013723795) (lf 11953940565911115726914) (lf 1117024664621465768) (lf 3244397)) (node (lf 417827) (lf 14832738445) (lf 13651122103080490516530) (lf 14362591318)) (node (lf 15906349229) (lf 52232775721043) (lf 1925307) (lf 113262180548666)) (node (lf 101167352135830) (lf 16980353229) (lf 3440943) (lf 131957099724906)))) (node (node (node (lf 10134610055) (lf 34638710399027) (lf 133056343859362) (lf 3178821)) (node (lf 118209782210711) (lf 127007486173319) (lf 68726792478797) (lf 3449251)) (node (lf 56628540203047) (lf 7583965261) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 1466419) (lf 1777753) (lf 1139544861982818492) (lf 16913006716))) (node (node (lf 11476885643) (lf 68723570860077) (lf 108203214782563297027211302) (lf 3424599)) (node (lf 102815008792731) (lf 1663051) (lf 7584211023) (lf 3506559)) (node (lf 11879653543) (lf 63228026183699) (lf 7986798679) (lf 12482723886)) (node (lf 8929061900174174208146) (lf 52233044189267) (lf 3187075) (lf 133054732320846))) (node (node (lf 663601) (lf 4228341815) (lf 66528037642281) (lf 3424615)) (node (lf 990878240020267148) (lf 1679437) (lf 132507057856689) (lf 16107405424)) (node (lf 1053936882281627786) (lf 7852433491) (lf 136905574121656) (lf 113261912113206)) (node (lf 31339772698647) (lf 14698569883) (lf 3227941) (lf 136354072559706))) (node (node (lf 14161436819) (lf 14228750536) (lf 1925227) (lf 3408241)) (node (lf 1466531) (lf 100949364644900102929465414) (lf 16443662515) (lf 15704768618)) (node (lf 34637770711055) (lf 52232641470535) (lf 70926889558125) (lf 126456320278586)) (node (lf 66524279136309) (lf 6376087639) (lf 3162419) (lf 133057014022256))))) (node (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 106115288719541) (lf 1802456) (lf 3473719)) (node (lf 3691175955) (lf 47834057990151) (lf 13355938164705535279146) (lf 3359091)) (node (lf 1417379) (lf 114912858300559) (lf 16309182643) (lf 376867)) (node (lf 91277957943849737030778894) (lf 103367511432038939215052822) (lf 14020102025498824900700) (lf 138550948364346))) (node (node (lf 13356032135) (lf 11584834534455804051498) (lf 958565) (lf 3359055)) (node (lf 963870385950048390) (lf 1646665) (lf 110016824881924623227781164) (lf 3375485)) (node (lf 127005875314855) (lf 132505178595529) (lf 139104933028021) (lf 15435874339)) (node (lf 63225610002451) (lf 8120901717) (lf 974959) (lf 15704342595))) (node (node (lf 1171471) (lf 139101174472891) (lf 127558852821190) (lf 3391835)) (node (lf 120407060603019) (lf 58829979607051) (lf 7449927759) (lf 1277998)) (node (lf 15637881001) (lf 118211795902611) (lf 66528306077753) (lf 14630469678)) (node (lf 7852204085) (lf 52232909905947) (lf 3416479) (lf 126458199326806))) (node (node (lf 3422773267) (lf 12953551032) (lf 132506789404841) (lf 3342697)) (node (lf 87421510402190) (lf 14027432139) (lf 132506990543024) (lf 1335454)) (node (lf 90673421238059478307651596) (lf 14832836821) (lf 2072811) (lf 128655075131446)) (node (lf 93696104730989123407757334) (lf 68725718605901) (lf 3309863) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 136901614297257) (lf 1859683) (lf 3391803)) (node (lf 47832446984211) (lf 118211393167559) (lf 15906726091) (lf 3506547)) (node (lf 1482925) (lf 936862535504150670) (lf 68727597867123) (lf 12482723875)) (node (lf 62125695688745) (lf 119311441649815) (lf 16980549853) (lf 14631305306))) (node (node (lf 5033385995) (lf 12685107379) (lf 57731273482279) (lf 3490127)) (node (lf 10330573028832359645192) (lf 7047159881) (lf 139104396091597) (lf 3473789)) (node (lf 1035927981061849222) (lf 1080978823360118984) (lf 8121147507) (lf 16107044899)) (node (lf 133602945179827) (lf 14564384969) (lf 909375) (lf 16912449603))) (node (node (lf 5301723143) (lf 139101174472885) (lf 127558852591782) (lf 3318163)) (node (lf 120407194820747) (lf 113813212455051) (lf 62129856946281) (lf 1278019)) (node (lf 32438747488267) (lf 120410953375891) (lf 113643749955258445145505848) (lf 16107044910)) (node (lf 12685090997) (lf 12765570287955624935450) (lf 3547567) (lf 136353804124246))) (node (node (lf 10403094675) (lf 614467) (lf 136905372803241) (lf 3506539)) (node (lf 87421510402190) (lf 15906513101) (lf 64329148424243) (lf 1573022)) (node (lf 11879686285) (lf 14832803989) (lf 1990875) (lf 138550679928886)) (node (lf 101717107859607) (lf 14832853149) (lf 3457325) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 1116994424628740264) (lf 106994141370980030466244642) (lf 3326269)) (node (lf 118209782145171) (lf 118210990497927) (lf 68727060930667) (lf 3375481)) (node (lf 56628003282983) (lf 1712209) (lf 68727329415221) (lf 1335363)) (node (lf 132504104607913) (lf 118761685926038) (lf 139104664527069) (lf 16107700336))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 108203214782563847118798918) (lf 3342675)) (node (lf 1270046982567772170) (lf 14564335817) (lf 1135039063399170220) (lf 3408255)) (node (lf 7046766631) (lf 63228026216531) (lf 7986896999) (lf 16644333688)) (node (lf 6863008549520194945170) (lf 16711885001) (lf 8658067569) (lf 126457662455886))) (node (node (lf 113259295359110) (lf 9298023808194401697948) (lf 66527500755017) (lf 3342691)) (node (lf 8043618172539877081226) (lf 129206509461643) (lf 111225898279995991998988336) (lf 1278053)) (node (lf 90067113590792198824411146) (lf 1089990970819895442) (lf 136905641107641) (lf 102266795671606)) (node (lf 16443220149) (lf 14832853195) (lf 3244315) (lf 128657491050586))) (node (node (lf 14161207443) (lf 1679561) (lf 1080992019110232232) (lf 3309933)) (node (lf 811043) (lf 1695823) (lf 13651122102529593851954) (lf 14631026778)) (node (lf 8707709976289488486540) (lf 52232775721031) (lf 1794235) (lf 117660227125306)) (node (lf 101167352037526) (lf 14832738461) (lf 3457327) (lf 133056611369066)))) (node (node (node (lf 11208351879) (lf 34638710399019) (lf 133056612294818) (lf 3293509)) (node (lf 118209782145159) (lf 127008023044231) (lf 68726792478765) (lf 3473785)) (node (lf 56628003266567) (lf 7583965257) (lf 139104933028083) (lf 14362632278)) (node (lf 32439284441139) (lf 66526426882133) (lf 1056887) (lf 13825065027))) (node (node (lf 13624369291) (lf 1423171021246464044) (lf 128108608643271) (lf 3473751)) (node (lf 120407194837147) (lf 50033081294923) (lf 7584210991) (lf 3539327)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 7986798647) (lf 1572910)) (node (lf 1482805) (lf 52233044189259) (lf 3227907) (lf 136353267253326))) (node (node (lf 1204243) (lf 4228341807) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 990895282651873428) (lf 5436448843) (lf 132507057660081) (lf 16241623154)) (node (lf 1417261) (lf 7852466261) (lf 136905573990584) (lf 117659958689846)) (node (lf 30239992635415) (lf 14698504347) (lf 3260709) (lf 138553095848026))) (node (node (lf 1243039680132456466) (lf 1630279) (lf 59930565173291) (lf 3441009)) (node (lf 1859747) (lf 100949364644900102929465358) (lf 134706483716307) (lf 16107421808)) (node (lf 91276186993368266130636814) (lf 52232641470487) (lf 70926889558077) (lf 128655343566906)) (node (lf 66524279136297) (lf 6376087631) (lf 3309875) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa404c34d0725 0x12f43db480b8322 0x9cc21b480d8976 0x3dc21c480f84da) (w 0xadc13e481181e2 0x205629884369027 0x1d2a40bc80b09b1 0x1d3a40cc7ed097e)) (q (w 0x206640c84bb0992 0x17d240dc6b50cb1 0x207e32e881d8d3a 0x19fa410c69d0d35) (w 0x1364411c69b0d3a 0x209e20c8446904b 0x1522414c6b50be1 0x16ca415c4550a62))) (q (q (w 0x1a5a416c5d10d66 0x1a6c2a6482f8d6a 0x1ad435948318b92 0x20d640d86969067) (w 0x12ec22a882b086e 0x1ad430648378a62 0x20e62e5865e8c1b 0x20f634f883b887a)) (q (w 0x1a5a41fc13f03e9 0x20bc30048339066 0x210e0a0847a9083 0x204a422c01d0625) (w 0x2126189884785ce 0x1acc425c6b50cf5 0x213608e81808d67 0x16ca427c8290cf5)))) (q (q (q (w 0x2140fa48518d7a 0x215612f873e90a7 0x215e29885330f8d 0x216625c84c10fd9) (w 0x215c3f8853d0f9d 0x1d4c299874490af 0x14cc2a0876c90b7 0x1f3c29a875e90bb)) (q (w 0x212418a485d90ba 0x14c429a87649093 0x1db429f87f090bf 0x115440b485f90be) (w 0x21860a88182902f 0x17f2431c6e90dda 0x40c0d585d90d46 0x17f604e80ee8357))) (q (q (w 0x219615a844308f1 0x14b2433c2cf0619 0x8ec2c4486983a6 0x1352435c5b50a36) (w 0xe62436c18f08ba 0x1962437c2b1056e 0x208c26a48719096 0x21ce24b84550a9e)) (q (w 0x21d629884c10b6a 0x138a43bc1c9036d 0xca427148798952 0x174e34a85d290f7) (w 0x102a43ec361108d 0x1c7c007487f8652 0x220e2e886a69103 0x1aec316c6830c59))))) (q (q (q (q (w 0x221e196840a910b 0x17e4317c6510c5d 0x222e2e486049113 0x1bb2446c3fd0ded) (w 0x31c007488f84ba 0x1ad432248918186 0xfe412a80e28c8b 0x2256355860e9127)) (q (w 0x1f42391c723001d 0x3a44bc7df07fa 0x1c5400748998e72 0x1c46388800e9137) (w 0x99c135816d04b5 0x227e2e28620913b 0x9f2450c5e304ea 0xfd41f888a3864a))) (q (q (w 0xc32452c4070816 0xfac45148a78532 0x1ae635c85b29147 0x22a61fa83f104f9) (w 0x1f0a455c17104d1 0x1eca456c3ff0802 0x17da457c72300a6 0x22ce0c288b18b96)) (q (w 0x9f245ac1fb03cd 0x22e63c588b78642 0x22ee37984010de9 0x22f63af83fd0ec1) (w 0x32c45fc0cf001d 0x100438f87c31183 0x1ad430048c387fe 0x231e42081e6918b)))) (q (q (q (w 0x18f22e6c5cd0c11 0x1ad431c463d8d3a 0xe1c464c6970c73 0x14cc40348cb8a9a) (w 0x1c3400748cd8fa2 0x17dc34186ba8e1b 0x233e0c285f78b66 0x6142fdc5cf0bf5)) (q (w 0x18f431546438c86 0x234e180838711a3 0x157246ac6ab0d51 0xfa413e48d7828a) (w 0x236e02980ea91b3 0x1c7c08848dd819a 0x1ce639c81108e3f 0x237e3aa84bf1001))) (q (q (w 0x23863b782610ea9 0x238e3bb85330f09 0x239637f84bd0de5 0x239e25f84c908bd) (w 0x23a63cb84bd0f15 0x171608185c50bc5 0xe5a2f1c51f0abd 0x14c44d48eb869e)) (q (w 0x23be029874291db 0x23c607c80fd03f1 0x1cfa476c8ed0f15 0x32444d48f384c2) (w 0x32400748f5819a 0x14e43cc48f7819a 0x225430148f98f1a 0x23f60f4822911f7)))))) (q (q (q (q (q (w 0x3a2441c8830c4d 0x1ad431348ff8196 0x240e19688a89203 0x1c12323c6ab0c8d) (w 0x240c37f49058b6a 0x16d43cd49078e0a 0x9f419584049213 0x1584292846d1152)) (q (w 0x197421d490b8abe 0x1f041948800921b 0x244628f855a921f 0x1022489c5b90f35) (w 0x9f445489158656 0x243248cc797122f 0x118c3e3490d8b92 0x20e431f491b8f96))) (q (q (w 0x1d2c231874e923b 0x207640e8604923f 0x6541344921830a 0xc34174827c9247) (w 0x249e19089258812 0x24a6374825f0dd9 0x1bf2446c88d0de9 0x1bca495c6ff0972)) (q (w 0x1f52496c6fb098e 0x24c63f7892f866e 0x15c43c783370f31 0x132c3c549338aee) (w 0x10ea49bc73f126b 0x1c24007493988aa 0x32c1fe878e9277 0x230e46188ed0f1a)))) (q (q (q (w 0x3a478c8f1001d 0x104437e471b8e36 0x4b249fc701127b 0xae423c494181f2) (w 0x1fd24a1c4e709ca 0x1f324a2c4c10976 0x1af24a3c53d0a6e 0xaec27446bd8ca2)) (q (w 0x172c3404949856e 0x1fd4262874e8d03 0x12fc25c874c9297 0xbbc25b494b9296) (w 0x253635a8668896f 0x208c2a7494f8d2e 0xa74189495189a6 0x42c087821692a7))) (q (q (w 0x1a2e34e868a92ab 0x1354334c84b0cd1 0x1ad635a868692af 0x13a427282ef0969) (w 0x12124adc14712b3 0x50c0cc46698cd2 0x1d8408e87d492bb 0x258635a867a92bf)) (q (w 0x258e34486ab0c05 0x153a4b2c1cf04b5 0x172435649678d2e 0x3a34dc69b0b16) (w 0x25424b4c09b012a 0x16b42d1849708aa 0x1cc04d88be92a3 0x1a6245fc0ed01d6))))) (q (q (q (q (w 0x20740f1496b91aa 0x6940a8818712db 0x16ea4b7c5b10b5a 0x42ec89718d46) (w 0x143c38149738206 0x25de355868892eb 0x7924bcc6b50d2d 0x25ee2d884f312c6)) (q (w 0x180c2a6837903c9 0x1a242e885c70d2e 0xde62d885a30d0e 0xdd40f288410a99) (w 0x168c1bc84f506fe 0x5440c343798b62 0x171e04980e886ff 0x258c0f446878196))) (q (q (w 0x196a4b1c5b109e6 0x1c1232dc6890d56 0x16ec000497592ea 0xac415245bb8b7a) (w 0x20c641886ac8b7b 0x19f24bec0bf01d5 0x94189497f91aa 0x143c10083789303)) (q (w 0x261628784f49307 0x261e0f388410a9d 0x16f618a85bd0621 0x1aac2f9498985aa) (w 0x1d4a307c60f1317 0x79a4c6c78502a2 0xc9c13e498f823a 0x16c40d2822c9323)))) (q (q (q (w 0x265608e81869327 0x3ba2e7c5cf0c29 0x47421e4615810a 0x107607f841c932f) (w 0x181a4ccc05501d9 0x143c1bc499b8b96 0x267e03b80e8933b 0x189a4d0c4550a9d)) (q (w 0x23ec0f1484b9096 0x26960d284f69347 0x269e01e803901d5 0x26562d885ad1329) (w 0x1a22294c3690a51 0x1a0c33646899316 0x197a4d4c6130cdb 0x694114499b9336))) (q (q (w 0x26b60a884869357 0x26a624389a90455 0x180c4d7c6ab0cd5 0x26ce01180ec9363) (w 0x12ca4dac3270625 0x173c11344b389be 0x26de23284e289bf 0x19aa427c84f0305)) (q (w 0x12240c1866b9316 0x3a24c5c5b10b5a 0x2c407449b9812a 0x26f608e896c9377) (w 0xcfc30e86a30c65 0x143c3e0463384ea 0x228e1f488a2937f 0x10124e0c4070816))))))) (q (q (q (q (q (q (w 0x15449d49c38652 0x271e0c484d6938b 0x27262d485a31341 0x1e3a4e5c4970b19) (w 0x27363c683fd0ae6 0xf824d9c0551365 0xc8413e83e90696 0x15446188ed064a)) (q (w 0x1e2c3778315061a 0x1e341fe878f0802 0xc2407586ee9187 0x1e34200878b1186) (w 0x273c1b08404939f 0x230c01388c107c2 0xff43c787150dde 0x138c3cb49cf8f1a))) (q (q (w 0x273c4cf835493a3 0x230c01388c107c2 0x1e3c2b787150dde 0x102a4cfc78d07fa) (w 0x9f419289cf8566 0x1e2c4cf83e907d6 0x1e341fe878f0802 0x8043cd48c39186)) (q (w 0x274e07686ee933f 0x6443cb49d58046 0xed44c1879a93af 0xc14148840504fa) (w 0xff43c782cb0b52 0x3ba4c1c4010f16 0x111a4ecc0550046 0x4bc09589830282)))) (q (q (q (w 0x273438a841f07ae 0xf7c4ec85690f3a 0x1bbc200878b1186 0x15bc3cc8759034a) (w 0xff43c785770ee2 0x276400785c70f1a 0x1e3c46182d507be 0x1bbc20083fd0f16)) (q (w 0x9f2461c7150f1a 0xe6c1cb828f0756 0x273604e86ee9307 0x2744ecc8c101d1) (w 0x276e1ff86ef0f1e 0x277646187150f16 0x277e01f807b001d 0x27861d7828f0731))) (q (q (w 0x3a418589df0735 0x27744e686ef01da 0x10224e6c8c30e2a 0x277613e82e9108e) (w 0xe641cd8361075e 0x273401188c3004e 0x275600f89d4939b 0x276a4efc49709ad)) (q (w 0x276e4ea88c30e2a 0x3a232ec69d0cb9 0x278e461869d813a 0x1e441fc83f1281) (w 0x278c076809d11da 0x1e2c4ea839b0532 0x278e461809d13b6 0x278c03d88ed01d9))))) (q (q (q (q (w 0x230c04e89db13aa 0x279e14c831493cb 0x7d409f88a70259 0x23b41a3807d1172) (w 0x27844f189e501de 0x27344618715013a 0x4b64ed878b13aa 0x22e63c583251171)) (q (w 0x1bba4e6c3eb04f9 0xa64097412d825a 0xeac38a839313ab 0x230c09682f71172) (w 0x8c013839493b7 0x230c45c83ab13b6 0x9c1cd49db85ee 0xd9c13e49e38046))) (q (q (w 0xbb4437839713cb 0x4b438a812e93d3 0x27ae46189db114e 0x27ac00f8027061d) (w 0x7c45f49db93b6 0x181c208883a93d7 0x9fc14a81e90f26 0xebc1cb8393010a)) (q (w 0x44c2d885ad0b52 0x236409687591186 0xfac3ca8771034a 0xf843cc85730aee) (w 0x1e3c4f588c10ade 0x276c3c583ff0dde 0x4b43ac88c30e2a 0x276e147830c9077)))) (q (q (q (w 0x11c100896f0e7d 0xe341d880ef0f36 0x1d6446181130b52 0xf743778407025a) (w 0x1dc42b9879507a6 0x20ec1a687990aee 0x154097496f9186 0x22e43778311114e)) (q (w 0x25bc3c783ff0f16 0x25be09688c30e2a 0x23b63c5805511d9 0x23b418a802713a9) (w 0x1e3c1ff878b0dde 0x1c544b78343068e 0x20ee41d812d1186 0x4b4461871513a9))) (q (q (w 0x2304073496f804e 0x101a4eac715004e 0x4bc14a827d07d2 0x27544b4838f05a2) (w 0x1e2c1ff86ef0f1e 0x4b4461871512de 0xe5a4b7c0271076 0xc2c4eac2a30566)) (q (w 0x9c01d800f069e 0x189e417862693d7 0xa541cb83ab13b9 0x1e3c4b4834f13d6) (w 0x1e2c00783ff0dde 0x9c4b7830b0076 0x20be41d88c30e2a 0xd3c1cd80950ddd)))))) (q (q (q (q (q (w 0x25be41788c3069f 0x9f4166841f088d 0xe6c0a08351068e 0x1e2c37789690256) (w 0x4b44b7878f07fe 0x20ec01d800f105e 0x27824b7c8c30e2a 0xeec16c86ef12d2)) (q (w 0x9dc41d88c30e2a 0x27741a7878e93bb 0x3c41788c312de 0x4bc38a883b0076) (w 0x3ba1a7c12d0e2a 0xeac1ca496f8196 0x1e2c18988b9068e 0x25a44b7878f07fe))) (q (q (w 0x3c1a7882f1186 0xe4a4b7c6ef0e2a 0xffc3c783af07b2 0xf66461883b105e) (w 0xf643c583250625 0x4aa1ecc34f105e 0xd1420f84470282 0x22e41d5812f0726)) (q (w 0x1c5417b831305ae 0xd3c417812d1186 0xe4a096c83b12de 0xb4413e83430756) (w 0x20bc46183ff0f1e 0x4be41d896f07b2 0x4b6097812d0f15 0xe62097c363080d)))) (q (q (q (w 0x20ec46189e310fa 0xd3e0968023105e 0x60421c847f09a9 0x20bc1a7831287b3) (w 0x27421a7c12d003e 0x11fe2a789c908a6 0xffc37788bf0f1d 0x4b400f834f0f16)) (q (w 0x11e2096c7151186 0xd3e27184e7028a 0x20be1d583af04f9 0x7ec10081f70eb1) (w 0x21f614d839a9077 0xe6417382b104f9 0x20740c048bf880a 0xca4273481d83ce))) (q (q (w 0x25be1db827c9187 0x249a4e8c9790a99 0xc2c4eec27704f6 0x20bc20549eb93a6) (w 0xff43c689eb13db 0x27ae4e983070f1e 0x1b324f7c82f0729 0x10244f589f187de)) (q (w 0x8624f5c9d3060e 0xf6c07449f38216 0xffc3c786ef0736 0x27ac3c584010f1a) (w 0xf6c01089d887b7 0x1e3c37789d30e2a 0xf6e4f5878b07fe 0x13d24e9c82f080d))))) (q (q (q (q (w 0x5443b849d992f2 0x1bbc1ee80e893d7 0x27de05f86cc93eb 0xc524fac9f50735) (w 0x27e61f088c100aa 0xc5445c834b11d9 0x1e2c4fc878b061a 0x27d43c686ef0802)) (q (w 0xe621a5c3db0e2a 0xc3c19089f5905e 0x27f645c830c93f7 0x1e344fd88ed068e) (w 0xffc3c583db07fa 0xe6c1a5878f0dde 0xd2c3c783fd0f1a 0x27ee1b1827c8697))) (q (q (w 0xd2c176839b10de 0x27fe1ed878b061a 0xfac4f783d501d1 0x27fc1ff86ef0f1e) (w 0xfa44fe49ef8696 0x10041fe878b0f1e 0xf6c1a589ef0f1a 0x15840e9852a8697)) (q (w 0x27c43c749ef8ab6 0x27fe1f489cc93fb 0x11fa4fec9fd0811 0x1e5223fc5a90b46) (w 0x5240a8840f0926 0x17c432c8187087a 0x20ec23f86970ba2 0x23dc179879b0ee2)))) (q (q (q (w 0x3a41ce882f0762 0x16c42d685a90816 0xa6c13f812d0e2a 0xf6c45387930e7e) (w 0xffc1a5878b008e 0xff43c686ef0812 0x1e4074447f93fa 0x1d6432cc1f90be3)) (q (w 0x4b4476847f023a 0x229c3c986ef0e7e 0xff43c683ff0f16 0x1bbc07683db13fa) (w 0x11fe1d2854c825b 0xd2c41dc30901d9 0x1e3a47bc78b025a 0x27de47b83ff13ee))) (q (q (w 0x27dc1f0838b080d 0xffc200878f0f1a 0x1bbc1a583db11ee 0x1e2c41d86ee87b7) (w 0x9f41f4878f07fe 0x4b415883db05da 0x10443ca412d8696 0x23ec0f2434b8f26)) (q (w 0x1c544b486ee87b7 0xb444e948f7825a 0x23ee47b89f107c2 0x23dc47d80cf0ddd) (w 0xe344f8840691ef 0x79a47bc8f7025a 0x14342ad48fb9336 0x17d432f83d89337)))))))) (q (q (q (q (q (q (q (w 0x17442e485cb0cf6 0x79c30086050c0e 0x16a42d1820108aa 0xf6608e85b10b5a) (w 0xe3c41782cf061d 0x1c544b4878b0816 0x1bbc04a83ff11da 0x172609688f70f1e)) (q (w 0x156c2af814708ed 0xc5401f80ea8b97 0x23b438a89690ba3 0x1e2c09686ef012a) (w 0x180647b878f07fe 0x168c26c88710875 0x1582302c5ad0b52 0x6441ec465f828a))) (q (q (w 0x27c61b6840692d3 0x114c22a879b0ab6 0x1cfc405811d0c0a 0x180413f82990f26) (w 0x22e419483ab0f2e 0x2743ac85c9062e 0x1e3c1ff878b0dde 0x121a2e4c12d11ee)) (q (w 0xc1c07546018cda 0x1e2c1eb83df0812 0x1e341fe878f0802 0x13521efc5c90dde) (w 0x23b40754605885e 0x1bbc096807707ba 0x1e341fe878f0802 0x9446048f78b92)))) (q (q (q (w 0xc32460c3e113f2 0xfac45c827d139e 0xf7c47b88c107d2 0x10041fe878b0f1e) (w 0x4b42e4878d0dde 0xc9445b412d8e2a 0x12dc0ba88aa87bf 0x1726194830c896f)) (q (w 0x1c5639183fd1101 0x1e4455c83f03f1 0x9aa45bc09301d2 0xffc36a48c18312) (w 0x264c0d283da91ef 0x9a21edc5b10b52 0x27de13589cf839e 0x27e6086810f0336))) (q (q (w 0x187247bc8f70da1 0x25c613a800112e2 0x99a4fec3f711ed 0x280643b81b70396) (w 0x280e0cf81a312e5 0x28162cc81d70a59 0x281e3df83ff0fb9 0x2826123824507f5)) (q (w 0x1c6a082c105001d 0x3a505c72307fe 0x50c10b46c58d8a 0x9f2506c26904ce) (w 0xffc3ae4a0f865a 0x6cc0fc4a118ec2 0x102c17684069427 0x9dc13d83b9142b))))) (q (q (q (q (w 0x1ecc1fe87b0942f 0x2ec3694a19915a 0x28761f986d49437 0x264a50fc4530ab9) (w 0x1cc0764a218c1e 0x10044404a2381d6 0x82c1334a258e36 0x22864508102944f)) (q (w 0x28a6135816d04cd 0x28ae20482b7080d 0x28b63dc84010f91 0x28be3a184010e89) (w 0x28c63e584010f75 0x102a519c4010da5 0x28cc3684a358572 0x1ddc1fe87789467))) (q (q (w 0x1f5c1ec87dc946f 0xf663a387d50fb2 0x28e63e383fd0fa9 0x28ee3a283fd0e8d) (w 0x1f6251ec4730ab5 0x29a51fc7cb07fa 0xacc1504a4180ee 0x291602980ec9487)) (q (w 0x291e2ad81470abd 0x20ce2d988330a99 0x1ada524c52f0a1e 0x16cc1e58a4b8c8e) (w 0xafc1628970949b 0xae4158844e857f 0x294617984b4949f 0x294e1c8838f06e1)))) (q (q (q (w 0x120a52ac19709c9 0x13a252bc4b9092e 0xccc4b84a5988c6 0xed44b743338672) (w 0x25be1958a0e8673 0x13a4271817114a1 0x9f41778492941f 0xe6a52dc2b7108e)) (q (w 0xdc1884a5d8532 0x18643124a5f807e 0xb2600082c90b86 0x7942e6c5cd0c81) (w 0x298609e89408c4b 0x9aa531c25504cd 0x1902532c1970416 0x16ca35ec5b30d7a))) (q (q (w 0x1aac35b4a678d6e 0x1aae2d986a98d52 0x188413a46b78b0e 0x29a635385888c43) (w 0x1012535c09d0dd1 0x14c0774a6d862e 0x29c626d855a94df 0x21c62698871086d)) (q (w 0x1632320c6510c81 0x27c2354c5b30d52 0xc5c17e49f186d2 0x29d62e786be94e7) (w 0x1b1a53bc5b3045a 0x134a384c7091122 0x206422a882b1046 0x182a411c74b0e9e)))))) (q (q (q (q (q (w 0x79435f860b8c36 0x23410088918b66 0x29ee1f986c694f3 0xc5c2694a7d86e2) (w 0xe4c012839694ff 0xc44010830c9503 0x2a160fd826a9507 0x2a0a543c14704d5)) (q (w 0x2f43634a898652 0x2a3601280ec9517 0xe4a547c60b03d1 0xe4a548ca810546) (w 0x2a0c1524a93873a 0xec42e54a95861a 0x2a661d88404952f 0x7cc0fa80231281))) (q (q (w 0x2a7617984089537 0x1872359c6b30b65 0x187613a86530d46 0x2052097c361025d) (w 0x82c0f9481588aa 0x112409f8560953f 0x49c2244aa188d6 0x134c4bf85869547)) (q (w 0x112401382a0954b 0x2aa62298aa7888e 0x1142555c29d08a1 0x156a421c4471086) (w 0x1ac1e64aad88c6 0x2abe1ef840a80d7 0x16dc558c5650ea9 0x2ad61668a949567)))) (q (q (q (w 0x3b255bc3e3080d 0xe742034ab9810a 0x187e30f82749577 0x9d613a889f0bd1) (w 0x118244fc2450d8d 0x2af621b843d026e 0x193255fc3b11521 0x29d42d9464d8ca2)) (q (w 0x29d612e873c8ca3 0x8a2560c3ab1521 0xc5c26c46518ca2 0x292c1e64ac38312) (w 0xd9c2054a4b8b66 0xa1417e4ac58812 0x2b262298548958f 0x138a565c2990725))) (q (q (w 0x3a43744acd88c6 0x2b4601b80ec959f 0xfdc3634ad381d2 0x1cec106873e95ab) (w 0x221644285b295af 0x157a56cc2670e7d 0x3fc20d4adb841a 0x6f607e81bc8837)) (q (w 0x107a095c0f90255 0x3f40dd441f81fe 0x56e07d815a8377 0x6e20aec0fb02b9) (w 0x3f40db41b981fa 0x21de07e8876836f 0x28124e2c0531389 0x16e44154a0586da))))) (q (q (q (q (w 0x117e211845e9057 0x562146c26d0519 0x108c230415981e6 0x1476213851c88c3) (w 0x48a0d4c0f50351 0x1094253412381e2 0x129621284a4894f 0xd0219fc271067d)) (q (w 0x3cc0ab434184e2 0x496078812482af 0x1052145c26d0515 0x3dc209441581ee) (w 0x105e07b84168827 0x21b2473c42311cd 0x16e441b486d8b72 0x280607e8a00906f))) (q (q (w 0xde20d5c0f50355 0x14cc4ce43798a76 0x258e29d8962933b 0x101a4bdc53b12f5) (w 0x9bc1644add87e6 0x218e49488628593 0x23f240bc4bb102d 0x16a44a848fd84ba)) (q (w 0xafe13782be92a3 0x21c2199c2710665 0x9dc49348718976 0x29e62a08a78924f) (w 0x22e0c5c10001 0x16fc00045c38b86 0x16fe2ec81028003 0x40a2ecc5db0205)))) (q (q (q (w 0x177c08145db8bba 0x40e2f081028bbb 0x16ca0b3c5ef02cd 0x1aec2d945df8d7e) (w 0x59e34181668b67 0x194a2eac61b0ba9 0x1a8c2f245e18d46 0x17ae35185ea8bcb)) (q (w 0x198a2ecc6a50bb1 0x1a5400045ef8d2a 0x176e34a85da8003 0x188a2eec6790bb9) (w 0x193c31a461b8c9e 0x170632785c08c47 0x17a230fc64f0c3d 0x186430b45e98c32))) (q (q (w 0x170e30c85c28c2f 0x3a07cc0f9001d 0x3fc00741098212 0x3ee07d800e81ff) (w 0x3a07ec0fd001d 0x1c5c0074107820e 0x18d6392800e8c33 0x3a327c6e7001d)) (q (w 0x1cd400746538e52 0x19e6398800e8cc7 0x3a341c737001d 0x1c088400f8e5a) (w 0x2e0058110800f 0x1052006c00d0221 0x9cc209411184e6 0x105613984168827))))))) (q (q (q (q (q (q (w 0x104a088c4210221 0x108420a44138842 0x105e0a08864882b 0x21b2259c2ef0965) (w 0x16e440b4695897e 0xe8c1cf861e8d47 0xe8e18b86a2873f 0x102a352c27f0619)) (q (w 0xb0c56346bb8762 0x134c24b8ab08d7f 0x15b43a684c108aa 0x1afe26086be8dcf) (w 0x24ea38bc6470c51 0x5b404c825b0176 0x9ac13380eb01da 0x153c3a181fb138a))) (q (q (w 0x19fc48088210d7e 0x1d3437384550cf6 0x2282392c53d0ada 0x146c22b845902be) (w 0x82c2a6854f000e 0xf9c00f81f703f6 0x2c401b83cf01fa 0xe1c04280ed01d2)) (q (w 0x18ac323863d1042 0xb0c14286bf0c52 0x1c943a783290e86 0xe7418b81af036a) (w 0x1cfc20384090e76 0x1d043a486e904ba 0x1d542b6874d0e0e 0x1022392c53d0e7a)))) (q (q (q (w 0x1cb63738729862e 0xca4398c6bf0e85 0x11e42744735862e 0x1cde25a81710216) (w 0x1d3c39a8817869e 0x16cc31686810e5a 0x13043a98a7b0e4a 0x1d343a3827d06b2)) (q (w 0x1d1429e8a3b0ada 0x97456b47258e96 0x1cd453d84048e5b 0x157c39685b30c5a) (w 0x14f439283b50b96 0x1d2c26087451476 0x15b43a6874704fa 0x27439d47258e7a))) (q (q (w 0x2196374873584ba 0x21da436ca7b080d 0xeac4364ac783da 0x1594285827d0e4a) (w 0x1c962b6841b0ae2 0x83443b807114f9 0x1d4c39f83b50abe 0x15c43aa87250b6a)) (q (w 0x9f420d850b0aca 0x4bc13e89f10ada 0xa8a038c56f04fa 0x3b41cd89c50042) (w 0x1cec0da83b910ca 0x2854374873d04ba 0x15b420d850b0ae2 0x24a2392c07104f6))))) (q (q (q (q (w 0x1dc03d857101d2 0x24ec00f81f890cb 0x97407480370e76 0x141c39e892901da) (w 0x21941a9838d0ae2 0x1c450a827b0e4a 0x2c00380fc8e4b 0x6d40a2816d13e3)) (q (w 0x99c135855d035e 0x1cfc12e872d0e76 0x1cb628585710e7a 0xec4396886506a5) (w 0x15b420d8a150e4a 0x1d3a392c07104f6 0x102418b832b0dce 0x16cc34086c707ee))) (q (q (w 0x1d342608a3b0dcf 0x1b9a396c5310ada 0x14c42b6874d0982 0x3a403c89c48dcf) (w 0xc84492838f01da 0x1b9c1ff87430dd2 0x142c3968a1504f6 0x15b43a380710836)) (q (w 0x1022396c74b0e4a 0x2b54204486587c6 0x1b9e373875294fb 0xe2c1c882e9117d) (w 0xc844e283130622 0x28ec3a183510dd2 0x1d4c39686e707fe 0x1d1c038827b0e96)))) (q (q (q (w 0xc8439846e78e4a 0x1b1c1fb8409062e 0x1304396c5b30c5a 0xec43a28a3b0a7a) (w 0x1d1c038874b142a 0x1b9c392856d0e9a 0x1c9650a80708dcf 0x29f2398c2f309cd)) (q (w 0x1d542db874f0656 0x1c43738565117f 0x25ae4b5882a8dcf 0x116622b84591141) (w 0x14b443481d715b1 0x1b9c038827b0aca 0x7cc04c8a608a5b 0x1cfc39d826b03ea))) (q (q (w 0x2b6639e892904ba 0x1d1451d853d0e5a 0x13f439283b10aae 0x1d2c260852d0ae2) (w 0x15b43a6874700e2 0x1dc455452d8dce 0x1acc26b4725800a 0x2b7e11284868e5b)) (q (w 0x1d543a783f51229 0x1c43a985b50b72 0x2b8428f88be95c3 0x17042ff407180e2) (w 0x1b9c038852c8bff 0x23241c240718ade 0xc84204452d8a9a 0xcac559874e8dcf)))))) (q (q (q (q (q (w 0x2b861658a94917f 0x37a571ca7b04f9 0x792572c245017a 0x23441814ae78c16) (w 0x2bae257834e95d3 0x11c576c0b101d5 0x2bc601d82da95df 0x1d0a579c313061a)) (q (w 0x5c425a4af59596 0x102257bc4e309d2 0x19b42d94af98652 0x1d343a7894b14ae) (w 0xd241a28a3a95f7 0xc5c40584d68693 0x113c0f7826a95fb 0x11c229818901da))) (q (q (w 0xbfc26984d704fe 0x26bc317867d05fa 0x84546466f8cde 0x103c4218aff9486) (w 0x97439d866f14ae 0x1d0c261873d1252 0x210a580c74f092e 0x18bc20782fd04fe)) (q (w 0x1d34261885115f6 0x2bec580873e95f7 0x2b741d5833910b6 0xb0c3a786c70636) (w 0x1d542b787470e86 0x1c413e85710aca 0x2ab2580c56d0e9a 0x4a407c4b038a42)))) (q (q (q (w 0x3a40fc80370172 0xcc06e4b0581da 0x3fa583c0bb01d6 0x141458280990126) (w 0x2c261288268960b 0x3f423384e1000e 0x142c55381af036a 0x1b1c2048b07160a)) (q (w 0x24a412e873f0e76 0x2c2e2b8873d00e2 0xf3c1e883e70665 0x12c37480eb0162) (w 0xbfc1438281008e 0x1d24204831705fa 0x191c3178b0d8e0e 0x216c5858a6710a2))) (q (q (w 0xd8419c83690e8a 0x2c0420383ab06d6 0x1d0c26182c314f6 0x1d5413e856d0e9a) (w 0x29ee2b787470aca 0x210c0da829d1275 0x1c45838b050a16 0x1cf412e873b1252)) (q (w 0x1632580c6c70ae2 0x9a4310823907ce 0x116c0c481930b8a 0x2bf426984d708ba) (w 0x1d043a48409062e 0x19ec4358afd8e0e 0x2c04533882d11aa 0x1d343a7894b092e))))) (q (q (q (q (w 0x1cf42b287550ada 0x1d4c2b787470ae2 0xce41b4885b15f2 0xeac1b3836b06c2) (w 0x9f41ac8a7b10da 0xffc1d58af494f7 0x1d1c53d83491476 0xd2613e80710ade)) (q (w 0x210a53dc85b15f5 0x120c57ac27f081e 0x19ec480894d05fa 0x2c0618b880b09ae) (w 0x134c554c40f1551 0x24044d7867b14ae 0xd4a585c4970c52 0x2b541a44b0f80ee))) (q (q (w 0x1b40ea80829623 0x75607480dd01c2 0x83404c812903ed 0x24ec12e873f0e76) (w 0x2f405d80b90e7a 0x25fc2c44b1383aa 0x34003893a962b 0x113a58cc00b162f)) (q (w 0x9fc2298b1b8226 0xe140588614963b 0xa04374833307a2 0xbf402380170096) (w 0x191c317864105fe 0x1d0c53388510586 0xc5c19583211296 0x1d3416e87070e92)))) (q (q (q (w 0x804419404b873a 0x1406a4b1f8a6a 0x2c8e04e8a169643 0x8406a8b051085) (w 0xcac1908057000a 0x3a401b8b110812 0x97439d8b2301da 0xeec1a480711252)) (q (w 0x1aa2582c5710e7a 0x1d343a7894b092e 0x15c01088428d53 0x75452b80bb081e) (w 0x125c337809d01da 0x1b1c29a873b0dd2 0xb0c5808afb14f6 0x1d3c4a58743092e))) (q (q (w 0xc5c178832b0642 0x1d341a4827b00e2 0x1d4c2b287550ada 0x2c442048b11160a) (w 0x6d404981f48cdf 0x66c086825a94f7 0xbc41958b1315f7 0x5b4494827b05da)) (q (w 0x157422081f29603 0x96c29181cb0a16 0xd4c580840907ee 0x99c135816d14f6) (w 0x1cfc39d83b1041a 0x9ec494825d142a 0x26449d44418e7a 0x75407680bb00e6))))))))) (q (q (q (q (q (q (q (q (w 0x150437480470e76 0x1d14585804b05fe 0x110413d8a150762 0xc5c03883bb0cde) (w 0x1b1c4a582f105da 0x15c419087430586 0x1d541a4832b0e9e 0x12e2b6874d0aca)) (q (w 0x29f2220c463141d 0x1cb2025c3490096 0x15bc3a3466f892e 0xcc41c2404b8096) (w 0x2c0609e81f28e5b 0x254582c3510735 0xc8414c8313138a 0x28ec1ff87430dd2))) (q (q (w 0xa7c1cd4b0b8e8e 0x12c2b78b0a9623 0x2c0a025c0710692 0x1d3c3a98349876a) (w 0x9f455885b70b6a 0x1d4a558c0710096 0x1d543a785b50882 0x1c42b688a91566)) (q (w 0x1c60258ab1117e 0x12c55888bf0811 0x8e4134404b80e2 0xc0245fc18900e3) (w 0x13e263804f0512 0xbf2144c33d057d 0x125c16185871106 0x2342964883897a)))) (q (q (q (w 0x2ac60fd82668a5b 0x24a2559c1891509 0xc4a39ac73d0e6a 0x2c2e01d8003054a) (w 0x101a589ca9505b6 0x24c49d4b2395c6 0x125c4114b258132 0x67442948238a1e)) (q (w 0x7ec39d84f5070a 0x292458f89770c82 0x143c2978a6710a2 0x14b6100852c90a7) (w 0xafa34dc69b0a99 0x187c3324b1f8502 0x13c455485488ccb 0x187c33b4aa98a5e))) (q (q (w 0x117a593c165094a 0x18fa22fc5d90cc2 0x10441c184830cda 0x176619b82c3050a) (w 0x295a330c8230e9d 0x143c208882b129e 0x11ec0a28a869047 0x2ca604c80ec929f)) (q (w 0x6540cb824d162d 0xafa58bc26b04ce 0x2c3414382810112 0x18e43228383070a) (w 0x7ec2a686971202 0x1d24583832f162e 0x16bc1b583590e0e 0x102419b87430dd2))))) (q (q (q (q (w 0x9f41d5874515c6 0x143c2978b23073a 0x1b1c3a9804b0ea2 0x2c5e0238ab8961b) (w 0x18b431e82ff070a 0x37a325c64b0c92 0xf4405886c704aa 0x159c3a682c30c96)) (q (w 0x16bc3748b0d0eaa 0xdac1ce87530a5e 0xcdc5718409062e 0x9f459183ab0e8a) (w 0x2c363a1804b0ea2 0x2aa42b3850f0ea9 0x130c3a58aa98e9a 0x25dc35c8697098e))) (q (q (w 0x14bc31d863d0c72 0x130c5544b2b8e86 0x1924325868b1042 0xafc07480b107a2) (w 0x214044874b0dd2 0xe1414382850502 0x14bc38387490706 0x19263a18745066e)) (q (w 0x19245958b0d0e7d 0xc5c1ce875306b2 0x1d1419b8ae30812 0x1d4413e8b230756) (w 0x128445046498096 0x116c57e864b8946 0x15342a48203040a 0x1d2433d86970d4e)))) (q (q (q (w 0xca43a787070e82 0x82c4a04aa98812 0x210c0fa81f900aa 0x214207819d01da) (w 0xe1427884f504fe 0x2aa431c86b50706 0x143c296873b0dd2 0xe743a9852f06b2)) (q (w 0x2c8c1d58745066e 0xca4025875104fa 0x16bc57184090c92 0x9ac0c484d89553) (w 0x66a57ec1fb0a8e 0x2c36135826702da 0xc2409380ed03de 0x11543a588430892))) (q (q (w 0x2cae3a7875308a6 0x19ec34b8afd0a9d 0x1d2c141862095fb 0xb1c16088430b86) (w 0xf4413f80890116 0x18e43228383070a 0xa0e38387410e92 0xb0634b8afd0a91)) (q (w 0x2c457ec08501d1 0x18e41418385165b 0x97439d8b2b0582 0x1d3420f873d1252) (w 0x2aa43aa85670ad6 0xe743a9852f06b2 0xeac3a28337062e 0x12c3a8827d1646)))))) (q (q (q (q (q (w 0x102432483290e9e 0xa0e39f85af15c6 0x9fc554c41f1085 0x11541c185670e96) (w 0x214c160863d0eaa 0x1d4c297882d0d72 0x99a429c74f0ea2 0x2cbe2c48b2b8472)) (q (w 0x15242a684cf03f6 0x13c2267c6970d4e 0x18e435a838315ea 0x159c3aa850f099e) (w 0x14bc429894b1032 0x1cfc3a787510ea6 0xcdc32483290506 0x1d141ce804b0ea2))) (q (q (w 0xc5c13e8b230756 0x2a9a141cae30812 0x19263a98661129e 0x65c0e5800d0379) (w 0x9ac1338ad902da 0x153422981fb154e 0x12c3a8852f0a92 0x67427948538e7e)) (q (w 0x2a9c3a58ad90822 0x12c3a8826b09c2 0x2c5c1c3494f8e7e 0x33c02b4ad98602) (w 0x4a40f780e901da 0x9fc142874b08a2 0x18e435a894f15b2 0x192442986971202)))) (q (q (q (w 0x24a412e873f0e76 0x1cf418b87450a5e 0x1d4c02587510a1e 0x2282324c7430986) (w 0x162422b849d093e 0x99c55382390e96 0x8142a4873f08a6 0x1a5c35381fb0406)) (q (w 0x130c324882d1066 0x1c1c3a087490e86 0x12c3a8850f0a5e 0x32c49d44578ea6) (w 0x1c241f04649819e 0x19844218305053a 0x107c3aa84570652 0x15cc2bb85690e9a))) (q (q (w 0x102418b82830e8e 0x1d443a98ae306b2 0xeac1b0839d0096 0xf82141c27d1646) (w 0x210c182829d0c92 0x1d3420f87550cc2 0x28bc2b985690652 0xd8418b8a3b0dd2)) (q (w 0x101c204839d0756 0x2b8c13e804b0ea2 0x9a2141c2830ea6 0x134a22bc1950486) (w 0xed459146498d66 0xe5a330c27d0506 0x14342af47098662 0x253e50a866090a7))))) (q (q (q (q (w 0xd5c392c07d0e49 0x2bd656a866095c7 0x99c03781d10105 0x24a412280e301c2) (w 0x841cd406f8dde 0x24ec591c0ed162f 0x2f405d83570e6a 0x285c03781d50172)) (q (w 0x2bd420482f10d8e 0x1be330827b0096 0x228257ac45309c5 0x162c2c483e50946) (w 0x80c22d82670472 0xb0446a81fb040a 0x1cfc533882d1492 0xc5c195874f097a))) (q (q (w 0x1d242878ad50812 0x198416e87070e82 0x1d443a9852f0e86 0xe8a101c39d0096) (w 0x210c3a584550582 0x18bc33d82fd04fe 0xb0c3a78851105a 0x107c18b832b0986)) (q (w 0x14bc2b384090e9a 0xfd402587510ea6 0x1bc10187550cc2 0x253c1ce87470e86) (w 0x80e143897080df 0xe8e26182c31499 0x112200bc0170519 0x2142146c4530226)))) (q (q (q (w 0x125c2c349718a5e 0x2cc612a8268949b 0xe641c9807706ad 0x162c0b284a49667) (w 0x119422344a58b0e 0x104c2794b35852a 0x2ce614a8446966f 0x5e17f801705f9)) (q (w 0xa1c1c380130605 0xb400985c29677 0x2c62009c30105fa 0x19542094b3d849a) (w 0x2c4604f8b10967f 0x12922f7c5ef0ce9 0x293233bc61f0cee 0x3440744b418a1e))) (q (q (w 0x114415a84489687 0x2bd657a8436968b 0x9f25a3c29f0731 0xaec43c4b49852e) (w 0xfbc3634b4b856e 0x2d3e4b78408969b 0x13d41e682230b15 0x299c345864711aa)) (q (w 0xaec57b4b518d72 0xa0c196840516a7 0x9a2141c573122a 0x8e439f831b138e) (w 0xa0c3a784970b12 0x1d4c3aa87510a1e 0x16cc3408a6711aa 0x216c2b9874d0986))))))) (q (q (q (q (q (q (w 0xacc2234283969a 0x25bc271840b0916 0x12f43a5874f08ca 0x28ac1f18b51098e) (w 0x15e419b806f04f2 0x1d4428782830e8e 0x1d143aa875305ee 0x12a141c73d10b6)) (q (w 0x271e1418b4d1456 0x102a5a8c56d0505 0x9e44b7827716a6 0x2d565a882830096) (w 0xb0c24b8adf079d 0x1d545a8874d0d52 0x191c4e387470e7a 0x1d3c25e8a67135e))) (q (q (w 0x28aa354c85b16aa 0xa0c02586a907c6 0x1aa648a86608507 0xfac3a383370745) (w 0x15d43a686a907c6 0x1d4442d87450cc2 0x271e2ba82828d53 0x2d3a56fc5770505)) (q (w 0x1d1c19b83a307c6 0x9e44e3874d15be 0xa0c42d87450d52 0xa141c146a98ea2) (w 0x2b7e2b88282938f 0x15dc03746a98d52 0x28aa5a8c28305ee 0x15d43a64b55969a)))) (q (q (q (w 0x28ac1f18b4116af 0x299c46a828316a2 0x216c354874f097a 0xa0e3a987550ea2) (w 0xa0a354c5e10221 0x1284269428395be 0xeac20343198632 0xcac3304adf969e)) (q (w 0x2cca5a8c405065a 0x2d6e13c8b598562 0x1bc5aec3af110d 0x9e414a8b3296bf) (w 0x9dc2328af696c3 0x2d9656f828296c7 0x19845b283eb16bd 0xa0c5ae828305ee))) (q (q (w 0x125c2b9874c96bb 0x7ec13382390b12 0x143c203839d1492 0x14bc53388d50e9e) (w 0x1d443a984bd0e7e 0x1bc5ae874f0eaa 0xfac0374b5d85ee 0x2d7617b866116ba)) (q (w 0x102a5afcb4d1456 0x2d741d78b5f16b6 0xe9c1604b5d8506 0x1c1c3a480b3057e) (w 0x28241344b5f897a 0x13640c48b5f0e7a 0x1a041e683cb009e 0x16cc41686470c5e))))) (q (q (q (q (w 0x14c422a8a6710a2 0x13e3a384bd07c6 0xe8c29a8a6b0e75 0x13c3a588270e9a) (w 0xe4c198834d0e8e 0xc5c15c82b110de 0x221c20583e30e9e 0x9dc39f8753080e)) (q (w 0x12c1d782a704f2 0x1ba027c28316ba 0x1b1a037ca2b0ad2 0xbdc037828387f2) (w 0x6cc0f9404f809e 0x209e04d8b4680df 0x27ba504c09b0731 0x8341324a6b856a))) (q (q (w 0x111c013812a96bb 0x7240de4b5f8892 0x4a45b2c1f903ee 0xe742af4b678132) (w 0xeb413e4b6983f6 0x11a422343ad8766 0x2ce62348b388767 0x2a9a5b5c09f168d)) (q (w 0x27ba5b6c4470566 0x118c5568b6f86da 0xd9c176881296e3 0x9e423689ee9027) (w 0x2dd625584e296e7 0x4aa5bbc46913dd 0x1134011813f03de 0x8242ae4b798732)))) (q (q (q (w 0x17042f34b7b8a4e 0xae44f741238246 0x2d3420345e784f2 0x17ac0ab4b4d8e8e) (w 0x1a2c27841578b7e 0xfb420345eb8d72 0x134c229844696fb 0x9fc14284970e96)) (q (w 0xc5c4b78ad90e9e 0x19ec1da839d0812 0x2144320862f105a 0x1d1429c874d0986) (w 0x1ba43aa804f0762 0xce42b9841f07d6 0x1d440278b4d0e8e 0x7e256cc7470ad2))) (q (q (w 0x114c21d4b4d8362 0x2e060eb852a96ff 0x1582107c20f0ac1 0x12a423784e50286) (w 0x198456a8b509707 0x198256ac04f16e6 0x4a5a8c27904f6 0x187c140838900c6)) (q (w 0x48a009c6550cae 0x4cc00c81df058a 0xe2421d82fd00c6 0x13d40098413050a) (w 0x1364269858109e2 0x1d043a483e50636 0xc6419b85390e0e 0x2ddc4a74013897a)))))) (q (q (q (q (q (w 0x2b3a00cc04f16a2 0x1d2c1428389010a 0x4c1e680b10032 0x1904326865d0d16) (w 0x214435c867b0c5e 0x1d3c22984bd105a 0x13c23e8ad513de 0xcdc29c875516a2)) (q (w 0x247a009cad90ea2 0x253a091c4c7097a 0x2b641dd8b33056a 0x4c3a28b5113de) (w 0x4342954013809e 0x159c009413388ee 0xa1459987448027 0x114c4f741df84fe))) (q (q (w 0x1ae432e81df086e 0x643a585370822 0x1d3426187510776 0x2d440278ad90026) (w 0xb1645484068033 0xc6602784690032 0x1d4419b8ab70745 0x1606009874d15b2)) (q (w 0x22a413f8a731531 0x16043a28b6116f2 0x107c1dd88510c5e 0x4c3a682c30986) (w 0xc642b0801915b2 0x14ec56b4581809e 0x1d4418c85610b02 0x17bc2534319809e)))) (q (q (q (w 0xb8c2688163157a 0x10dc2418489055a 0x18bc32e89af05fa 0x77c42886b914ce) (w 0xc643a585370822 0xb0c5a880190af6 0x1d24009874d0986 0x2b641dd804f0a86)) (q (w 0xcd414440138ea2 0x145403382be8033 0x6600c84f109ee 0x58e29b8337138d) (w 0x13d420985150c39 0x1cec0fa819d09ee 0xe0c042808d0502 0x19043458163070a))) (q (q (w 0x156409188510d72 0xb741ce87410e92 0x1d1419b85390672 0x1d44009804f0762) (w 0xa0400c412395b2 0xe0c1e583cd0116 0x1904326868b070a 0xcdc29c88510d72)) (q (w 0x77e4b78b748033 0xafc37489bb07a1 0x214044808b0502 0x19341f283850706) (w 0x12f442880190c82 0x2db420781df0e9e 0xe7417b87070e92 0xcdc29c833916a2))))) (q (q (q (q (w 0x4c02783b10e8a 0x11f40918ad90ea2 0x131c35e81628033 0x159c3aa41238a72) (w 0x1d14091874b0032 0x2b64009839d0762 0x2b3a00cc04f0ea2 0xe141e880850162)) (q (w 0xb0c42886410c9a 0xcdc00c874d0986 0xe741d887450a72 0x13c3a88ad90026) (w 0x665508b5e8027 0x28d2144c2b716c5 0x13c009804b076e 0xafe1db840a855b))) (q (q (w 0x1d2a18cc24304c9 0x220c2238aa50862 0x102c3a682b1092e 0x12f43aa856d09f2) (w 0xedc156855b0a1a 0x10c602780130096 0x1d1a253c4191671 0x15b400944318862)) (q (w 0x1a9c2c384970e9a 0x143425e8431105a 0x12c1db82ad0ab6 0x15bc3aa804f0026) (w 0x1d3a156c31b0026 0x12c1db82ad110e 0xedc55b804f0026 0xab602780130096)))) (q (q (q (w 0x156c15c82830809 0x4c02583b70a3e 0x282009c2ad009e 0xaf4352404f8006) (w 0x18e432283830796 0xab60a284768143 0x111a218c50d0ab9 0xacc54a44d18532)) (q (w 0x21141cc4515861a 0x118c4a045818536 0xa3c59945ef88de 0x143c2c5461d84f2) (w 0x2116198839a8d4b 0x220e129824f1631 0x4aa050c3370141 0xba44f2491f803e))) (q (q (w 0x26ee229844e929f 0xc42396c0850e59 0xb5c18849c7808e 0x29ce04b8396946b) (w 0xbac2714aa586a2 0x2b3e166830c957b 0x142a4c8c3231321 0x11b457b4ad583da)) (q (w 0x276a56bc27d064e 0xd441cb49db864e 0x2ad613b8ab495b3 0xa644538af10625) (w 0x2ce61478af295e3 0xbac39b4b7584ee 0x6de0e581b68e6f 0x9a25bbc1d704cd)))))))) (q (q (q (q (q (q (q (w 0x2af457b4b7982ea 0x1cde39b834e957b 0xe1a5c2c2e913f5 0x11a42ad4b8784fe) (w 0xe6c18583e09713 0x2aae0948aaa9717 0x2b2a5c6c36106ad 0x2e3e14c839900ee)) (q (w 0x2e4603d807314b9 0x2e4e22382bb1085 0x4aa1d9c2910765 0xcdc1c24b95827a) (w 0x2e6619b8382972f 0x2d445cdc3df0811 0x14b25cec0130e86 0x1d425cfc50f066e))) (q (q (w 0x171c39d8b9f0ada 0xc4c37489c50172 0x1d4c3a2885b15e6 0xe7419c882f0566) (w 0x1d0c5a883df0816 0xfdc33087550026 0x1b1c5ce83ef0e8e 0x2e76454840890b7)) (q (w 0x159c42d4ba1876e 0xf7c5ce885a9747 0x2e96009874316a2 0x9dc5d3c2b315e5) (w 0x2d441ef8ba3174a 0x7ca5d1c0130e86 0x2d2c5794ba5833a 0x102a5a5c2770566)))) (q (q (q (w 0x1d0c5a883df1746 0xfb42044ba38026 0xf7c42d8ba31753 0x4e009874316a2) (w 0x9f242dc88304cd 0x29f419c4ba386da 0x102c00985b50ea6 0xed44364a7d8eaa)) (q (w 0x29f42da875312de 0x4c3aa85b70e9e 0x29f65d0840a90db 0x4c2dc875310da) (w 0x2eae0a2826a9743 0x15642a9859d1106 0x58c46886be975b 0x1d3420f8aa70e96))) (q (q (w 0x1d443a287430ace 0x12c1778bad175f 0xadc19c83b11026 0x101a5d6c317073a) (w 0x1cfc5d08bad0506 0x1d1c3a785b90ea6 0x10225d0c86d0026 0x220a5d6c86d0506)) (q (w 0x138426d859d150e 0xda41d5873f175e 0x25bc1f88317073a 0xfc4203832d0096) (w 0x21b45d08bad12de 0x173c11548838e8e 0x9f417984e29743 0xbcc5668514975b))))) (q (q (q (q (w 0xce41d8840905d2 0x1d3c19485b50ea6 0x102c44180130b6e 0x1d542db874f0652) (w 0x1b9a5d7c0131106 0x1b9e1db83391152 0x1d3a5d8cbaf1106 0x1d4c44185b915f2)) (q (w 0x2d2c45480131762 0x1d4c2dc874f0652 0x2ebc44180131762 0x220e4418baf114a) (w 0xce41da83eb169d 0x16dc2da874f0ea6 0x2ebc2b48754975f 0xce2009c8830026))) (q (q (w 0xfb457c4baf8642 0x2ece10985609763 0x4c4418b7d10d9 0x6545bc84e48027) (w 0x99c1b68b8090db 0xda429548838abe 0x1a6a5bec55d16f3 0x1a6e2d585a50a1e)) (q (w 0x2ed615d814508f5 0x2ede28d85190c95 0x2ee6011807701f1 0x1cea5ddc0b90e19) (w 0x740744bbd897e 0xe641b08848977f 0x192a5e0c87d0536 0x277a5e1c45b08ba)))) (q (q (q (w 0x2ec5dd49df8972 0xfdc1f9827c9777 0x2f1e29b882c978b 0x2f26006800b0e19) (w 0x1cea5e5c50f09e1 0x159420f4bcd8996 0x13043b28879088e 0xacc15d88790ece)) (q (w 0x7c5ca4879856e 0x1d94264873a972b 0x138c5ca848d0896 0x2f3e3ae830d09d2) (w 0x2f3c5decbbd0ed1 0x1d9443c8288979f 0x1d9c25c84c10ed2 0x2f343ae8849179e))) (q (q (w 0x9e415d82b3056e 0x21e61a88a5c8513 0x2f3e3b384c50e75 0x10225e4c0071791) (w 0x12ac13e8bd186ce 0x2ba5e9cbcf0512 0x214102802900fe 0x7041cd86770bb6)) (q (w 0x13cc198833d066a 0x17842e9841309e2 0xb7425286730cea 0x1d8c385875b105e) (w 0x161c0b285a7073a 0x21942d0850f0b16 0x1a642ea86b511aa 0x10a42a486a10d2e)))))) (q (q (q (q (q (w 0x143c271834f08a6 0x16841ce854317a6 0x133423e82890b4e 0x2f3c2b3876f0ed6) (w 0xa41d8876c8053 0x2ad4263875c8053 0xce40ef84630eca 0x1fe0148bcf076a)) (q (w 0x2d43ae82fb07a1 0x19545ca85c10626 0x103c209806308a2 0xe1427884f50036) (w 0x18e432286b51732 0x114c21485490d2e 0x143c27184e7069e 0xcdc03f876d17a6))) (q (q (w 0x1dbc3ab80290ebe 0x1c2c3ad85670aea 0x16b42d385a1073a 0x1dac5e7847d0512) (w 0xa42b987608053 0x2ef45e7856d179e 0x9ac4e782168053 0x1d74194802880ff)) (q (w 0xd4a014cbbd179a 0x133c3ac40af86c2 0x2ebc3b4876d0a1e 0x169c2d0839d0652) (w 0xe745cc863917a2 0x16b42d3802904fe 0x9f41fb8b9a85f7 0xa643af86c905f6)))) (q (q (q (w 0x1dbc01482890eca 0x1d842b6876b0ace 0xec41a740298ae6 0x12961948ab50956) (w 0x9f441782fb0ebd 0x159c3b78289094a 0x15cc3b0856d0ed6 0xa425d87690852)) (q (w 0xa261b389cc8053 0xce2014c029179d 0x1d7217dc3b503be 0x3aa014c029179a) (w 0xd8458744a5817a 0x174e17382da899f 0x17561428ae902c5 0x2f222edc24d04cd))) (q (q (w 0x10ea339c251049a 0xe6233ac54f106a 0x9045e446778042 0x5b427348358486) (w 0x273e179834e939b 0x37406f81730089 0x2c3e29c8b9695d3 0x272257ac83915e9)) (q (w 0xf82463c11d118e 0xc3418a8813006e 0x2dbc2ad4b9785aa 0x2ef60d284f296df) (w 0x4ce4f781330b95 0xc324b0c96109a5 0x196c2784bcd864e 0xe4c5dc83988cb7))))) (q (q (q (q (w 0x114c0898986979f 0x3f24c3c44708a2 0x60a5e8c075003a 0x5444274bd38bf6) (w 0x25447f484f93be 0x5260a4899291ff 0x3f24c9cb8d0731 0x33c0754bd580ea)) (q (w 0x174e2e9831297af 0xe6a5ecc2b30545 0x64c08149d593aa 0x174602985d097b7) (w 0x111c22881410255 0x2f7e307822a97bb 0xe625f0c09b01d9 0x2f8e14d887d06c2))) (q (q (w 0x16a42d685b11039 0x2ca602a8b28903b 0x89a4d1c9a30451 0x6f2307c1830c1e) (w 0x2f960fc81f7040e 0x16b42d88a210305 0x19ae33584869443 0x11425f3c2bb089d)) (q (w 0x44c5274be98532 0x2fb614c8bdc97d7 0x43409f81bd03e9 0xe6a5f7cb651282) (w 0x45c4b94bf19326 0x10442784bf3823e 0x2fde0d284f497eb 0x13d25fcc28f0265)))) (q (q (q (w 0x17ec0c04bfb92ee 0x2ffe0d281e297fb 0x30061b0838b1091 0x25ce139842112e5) (w 0x113a601c1950631 0x16645c04c058532 0xe5c0108bd8980f 0x7c5b24bd98736)) (q (w 0x842284c0997de 0x16c43074c0b803e 0xd9c1cb460f8b5a 0x21bc59c4c0d868e) (w 0x24c4404c0f84ee 0x240534c118132 0x30440774c138006 0x305e0d2899c982b))) (q (q (w 0x60411381131749 0x2f525d2c5fb0b9e 0x30660fb81f30132 0xc4a4dac2931369) (w 0x306e1938af7056a 0x89a60ec4630891 0x67e12e819f0476 0x9460fc0730e29)) (q (w 0x286407680eb0626 0xfdc36a4c21911a 0xacc612c27d1847 0x309e204840b06ce) (w 0x15b43ee86a50fb5 0x309c4938af30672 0x11c0c285f311aa 0xd9c2ca87df1842))))))) (q (q (q (q (q (q (w 0x168c205840907c6 0x8e450c85ad0b62 0x249e135818904ce 0x80416088c503cd) (w 0x2ebc3ee8455011a 0x16b42d885a3073a 0x28fc18b83fd0b52 0x1f5a613ca190652)) (q (w 0xe942ba820112a2 0x1f7c1f987dd04b6 0x309c45284070ac2 0xc5c135826702da) (w 0xca451f83fd07be 0x307c0754c299432 0x113c184829d01da 0x5146148a39183f))) (q (q (w 0xca4586810d027a 0x22343c7826b124e 0x307a493c3fd1432 0x2234586826b028a) (w 0xb6a60fca190652 0x307c0964c298922 0x249c08e8a390226 0x254e02a8952983f)) (q (w 0x10241b383fd1849 0xa445f34c25983e 0x28e40898c2517cf 0x102c50c8927023a) (w 0x17c40fa4927983e 0x30964468c1f8126 0x306461289b30e45 0x286444689270ec2)))) (q (q (q (w 0x154075492787fa 0x22924d9c72301aa 0x16c446346e78dce 0x24c38a48c78b52) (w 0x1b52612c88d0132 0x3a402a88af0172 0x1f7a615cc2501da 0x22a2616c7db0a1e)) (q (w 0x30ac4464c2f8522 0x30ae1fe8a19115a 0x15d43ed81a5146d 0x309c56e4c318ada) (w 0x15d451c89b3023a 0xc5461482db08a2 0xf7c3918023004a 0x3ac61080730642))) (q (q (w 0x22f41fe8a1901da 0x26ce446812d1856 0x30c43ed899d0fbd 0x26761fe856d0ace) (w 0x159451b884f0fbd 0x26743eb841f0ae2 0x2344638a391086 0x168c1ce8baf0fba)) (q (w 0x22f40fd85ad0b62 0x28fc19283fd062e 0x101a463ca190652 0x28fc0c888c7143a) (w 0x11c19483df0612 0xce2463ca1907fa 0xff44ce87dd1846 0xff436a499d83f6))))) (q (q (q (q (w 0x21414883d8943b 0x3a419c827d15e6 0x64450e80b907ee 0x15445688af099a) (w 0x10244ce83671432 0xff44d988c70816 0x249c61588bd111a 0x156415d83b887b3)) (q (w 0xd9c1ec8a3f141e 0x231c2058409133a 0x249c61588bd1366 0xfd45d388a887b3) (w 0x102c204899d07b2 0x249c50c89b3118e 0x2d021eccc2b117a 0x2ebc20448319062))) (q (q (w 0xb6a457c407115b 0x16a45fa48bd85d2 0x249e15a82a4918f 0x16220bbc1770015) (w 0xacc152499d892e 0x287605d80ea9367 0x22341ec80530daa 0xf6651d83fd1432)) (q (w 0x138a51bc41109e5 0x1443794a3988da 0x2fd61d888ba95bb 0x1d62610c31b09b1) (w 0x98437548f391e6 0x309e14484089847 0x134a615c0bd01d1 0x308c3744c318b6e)))) (q (q (q (w 0x137e26f85de9847 0xc0421d817d1059 0xa1429e89011036 0x17b62e085ec82fb) (w 0x30ce00580070cc5 0x30d600580070e21 0x30de386825d0e21 0x29d2447c88f0dd5)) (q (w 0x1c5c17f4a7584c2 0x90c1308b189873 0x3461a4c3b906a 0x8dc2b881ba986b) (w 0x30f61b183568377 0x2c3274c3f87aa 0x212c17f4c41800e 0x310e18d82c313be))) (q (q (w 0x226a620c00d1881 0x3116003800b001a 0x16c42d785a51885 0x311e00f89409887) (w 0xa82624c8550ee1 0xa143c64c4b968a 0x10642244c4d8f26 0x314613f8450989f)) (q (w 0x2f621a9c36306a5 0xd3406a4bd99622 0x315604e80ec98a7 0x4fc02b8a5d188d) (w 0x1ec03c81f918aa 0x274568809d11e2 0x311e4b784e895a3 0x2b4604e8ad101d1)))))) (q (q (q (q (w 0x2664076850717b1 0x312400281f917ca 0x3b25f2c09d15a2 0x2745f28c57803e) (w 0x9443654ad195a2 0x31665dd86c897cb 0x1cea62dc4a909c9 0x9745688c5d84be)) (q (w 0x2f6e30f8bda98bf 0x31862e286570221 0xbfa631c2c305f9 0x2e44dc4c658586) (w 0x102417880e298cf 0x29d43ab4c6987ee 0x26e2568cad118be 0x9c4c949b98192))) (q (q (w 0x27447849e393c6 0x844109800698bf 0x31b605e86c498d7 0x31be11b81c90375) (w 0x3a2638c34704f9 0x278c4784c738462 0x26e46398237019a 0x15dc47981eb013a)) (q (w 0x2f624f1cad10ae2 0x23c402a80211326 0x284c07480cd01a2 0x23cc04e89e3169a) (w 0x23cc04e80ed15a2 0x31ce4dc8ad093c7 0x7e263ac69d11e5 0x33411988f118ae)))) (w 0x2744f18c7318ea 0x119cad111e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,6308741166),(11,55501881161928667857851224503502848072),(12,9187523510829668040886),(20,119309226336310),(37,16309092398),(39,819742003734659211),(53,104575551798932477927702547),(55,1094477526137757862),(56,12953452605),(63,1116998822675218600),(80,68625614536136685305107811785943744599),(87,981904030141407378),(124,91819019944070),(125,94018043199622),(126,98416089710726),(127,124804368777350),(129,14905419600110310195234),(130,92918531571846),(131,95117554827398),(132,99515601338502),(136,194621209362531),(145,2596433186609757704566984049025086),(146,10847144912192706764806),(149,100066833784966),(150,1572959),(151,1745107),(153,623997044361407791259610415304),(164,94906986144187786790887450),(171,2028384577127457100133599765872650),(172,10994736881380184383498),(173,102266125508746),(174,128654404575370),(177,846785747288966696202599587919),(179,128452353101016640017219596),(187,584364524697841970863217410187),(190,68623991703203793867019610954752712751),(207,11585118260682304167978),(212,11289668611578937106450),(213,282280554095039643588122443794),(219,851282596369686674),(220,1089973376620331187),(221,56826413423925238221193362),(222,1089973376486105234),(234,8117522242974917017740),(239,1085496718383546573),(257,136127403826747570550662301185919206703114),(263,1121523865061089449),(281,968379485417365567),(314,10884029409635961733186),(321,16980353070),(324,121510733488328),(325,12027736546106405347334),(326,127008760471591),(342,1080992019110232241),(351,16711811273),(352,68459156604925896643979146964113227856),(354,16980312264),(356,262466865186225991416331452422),(381,1121528814138884313),(396,869297544769175725),(409,2028466291749516060052333485178886),(412,16711885004),(415,12470404365078758055954),(416,12470512451469814947858),(420,1121529914053157077),(421,1053968769527734371),(423,9150670557827942711496),(425,995415378779332754),(444,299616552599009877521965965362),(447,747749033136291575730863915022),(463,122408203798455938494070850),(465,2596440615458919240968511177744446),(470,136903762043084),(473,1121523315976560841),(492,119861129502807),(493,284754923200821343185946230806),(495,14228791503),(521,194620672491619),(522,194621209395299),(523,136355079839911),(525,15705358563),(526,16242229475),(527,16242262243),(536,136904768422005),(544,76171514199766513923891408),(555,132504104689837),(556,20106703344301110340738612848971055138),(559,2271889873848535090615370251567138),(560,13282196226605859799080),(575,113643749955258445950804024),(594,102815008792718),(595,9187573052624927908041),(601,1067481768574460076),(603,1135039063399211201),(615,981904030141407383),(616,1044962122311327951),(623,2596440616365613470554450263687210),(650,8486479672687237652682),(654,13724936103172250435636),(660,1117027414004408500),(662,2596448046424512622935184346071095),(704,972895730972352647),(729,15643415500136571977790),(733,14351864145614343323654),(734,8486466158039661658246),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,100615985512595),(740,132505044336838),(741,9187577558973267247304),(742,2810167),(743,3547451),(744,113812742332555),(745,70730204160228680669446282),(746,19109883759508628563991927120401612814),(748,160632387070454846713121323066775227261007),(749,106115221594269),(750,14794739135668052885538),(751,15938563405315924803646),(752,3187043),(753,1139547611231617208),(754,3186983),(755,9298280542512233455817),(756,3350823),(757,2596440618179777179421165010698302),(758,11031450212346624032774),(759,1121528814004134022),(760,98416962224275),(763,11179303434298860486718),(765,3547439),(766,968374535870169230),(767,11326598117525976858630),(768,15680227917992938782762),(770,7464243680950084947617844184875047),(773,3547447),(774,3383611),(775,235226743528457478738983337998),(778,87421510336535),(779,3350845),(780,80273610948675),(781,3318087),(782,8929206035155875651785),(783,14942313105852063088706),(784,15052993570294320398402),(785,3318099),(786,103669742742809814099181590),(787,3088719),(790,3481935),(791,3514703),(793,2028463815567242959403672777801746),(794,80273610948709),(796,3383639),(798,3449175),(800,3514711),(801,103669447594900236162875406),(802,3383643),(803,3416411),(804,2596440617272898338265555314278462),(805,20771479616325677961960456857401491490),(806,3514715),(807,86871217619078),(808,2596440616365613470554450263687194),(809,1035908187906162790),(812,824250001945444499),(813,13245293733458880512082),(814,3449191),(815,1121515066820534441),(816,112163608854574),(817,1089951383434608754),(818,13318999627365622546498),(820,13614192581737469198378),(821,11179222364007808188458),(822,3481963),(823,21270183525947115909783397579920752688),(825,7121294492848293650486),(826,21270102396307794387358044236804456486),(827,972895727079514247),(828,1080944184179867760),(832,3481969),(833,1116972981198831736),(835,120408805466259),(836,3039535),(837,3449203),(842,13577348635934796931113),(845,309521584070553927758970847288),(846,118209782210714),(849,13577668395906722750544),(850,114852675792889122835365948),(852,213862662848611),(853,14056995509797550538814),(857,13614273652028521300030),(858,3383667),(859,2596457949944826978045973163114558),(860,15495841547546895564862),(861,16711868624),(862,12655042960195624615998),(863,826976288808761382545797021775),(866,85771705991302),(883,16980582607),(900,118761685434451),(902,819735405792378934),(904,837749804301860922),(906,8043744266731232739423),(907,2842959),(909,927821796849270862),(911,963869287847886934),(913,981864992377716826),(914,126457998663827),(916,1802321),(918,103370942783158321096097879),(920,1085489020191482032),(922,968376184599994414),(923,623996742093032377856596467912),(924,1135006073687965820),(1028,1094495120471548102),(1029,12885827633),(1030,126457662546031),(1031,13208400242012188368963),(1032,13208400242012188368931),(1033,14832836817),(1034,108203325476542386793103430),(1035,623996742093032377856596476104),(1036,16108011631),(1037,3383655),(1038,235225534455054903770786086934),(1039,2941231),(1040,3449209),(1041,309521584070648513799190675530),(1042,113945981374128907373641776),(1043,1040450275608092807),(1044,3383599),(1045,13872496542763753201752),(1046,15237587130514961842238),(1047,14564384972),(1048,174245343505418383557977420959663006613560),(1049,2596448046424512694996076985827384),(1050,7121294495598012334134),(1051,36574286196931022469922886),(1052,3481959),(1053,941366134929875094),(1054,113945612425732785607065638),(1055,8486326530505945825414),(1056,3088695),(1057,9150666051479267770566),(1058,118210788769875),(1059,119311240405195),(1060,977397681265098894),(1061,3023183),(1062,747749032988717620942231429162),(1063,174245343343139296966760895555639070547982),(1064,15790989452726248390718),(1065,136903694680181),(1066,12885418043),(1067,136354878636151),(1068,131956831281259),(1069,1139516820946223150),(1070,136353804632183),(1071,136354878374007),(1072,747749033136291575730931097614),(1073,91280762281329144088625166),(1074,1704029),(1075,936862535705477259),(1076,1135043461982617785),(1077,14020088512500382261301),(1078,132506721984685),(1079,118211527385238),(1080,2596440617272824533274312479211590),(1081,174245343505418382651098561784156973891632),(1082,309521583996834513706558095408),(1083,837771247731761298),(1084,8966158069548157419667),(1085,132506990739663),(1086,968389382498336903),(1087,16175005903),(1088,963850593868234838),(1089,76171514204262965718819000),(1090,12359895055016271790142),(1091,16175005897),(1092,2744623),(1093,3449143),(1094,119861130018911),(1095,102266796490815),(1096,2596440616365613470552250971996182),(1097,1139516819134120076),(1098,3416379),(1099,1135026967227105375),(1100,1134987379708313724),(1101,105562915291270),(1102,9298028310144627409052),(1103,106115557187630),(1104,2028448957264014187371642338213922),(1105,121510733422799),(1106,16980312271),(1107,1040449725382910154),(1108,16980353224),(1109,1035928531555762310),(1110,136903963386063),(1111,16711909583),(1112,3481903),(1113,128452426897000134244352014),(1114,93698576846899878155304982),(1115,1035928530280669318),(1116,116562259869774),(1117,117661569892447),(1118,1053963823470960778),(1119,12952510513),(1120,12953518129),(1121,132506990534832),(1122,3383607),(1123,111829918476951087208980562),(1124,3088727),(1125,21270102396309607407085030162209112086),(1126,1135043459901522039),(1127,2596440616365613470547852388515854),(1128,2810191),(1129,19608344235643237772854602090714152974),(1130,3416445),(1131,1121530459983323305),(1132,121510733381832),(1133,113810125045899),(1134,113812004135051),(1135,138554572243055),(1136,138550679928895),(1137,1117010367815278650),(1138,131955221053551),(1139,13282155690358707970088),(1140,131955221332079),(1141,986407080079573139),(1142,864778549428609102),(1143,716150965162065966),(1144,824241204979908742),(1145,12886392895),(1146,864793943463911558),(1147,119860593131615),(1148,133055269830775),(1149,108505446021268330797907990),(1150,292171985335607490481387421718),(1151,120410952949907),(1152,3383631),(1153,139104395960529),(1154,138549069357177),(1155,995410427218198640),(1156,136352327803005),(1157,1139547611097399480),(1158,127243796441494256620191782),(1159,1135022013384884302),(1160,1139547611231748312),(1161,136352327802993),(1162,16175038669),(1163,139104395886792),(1164,1139527267380625520),(1165,9187528005075795230806),(1166,2941271),(1167,100066833784975),(1168,93998041037983202765225998),(1169,132504104698029),(1170,954877484105007302),(1171,1049465171377447046),(1172,12483543103),(1173,131957100101743),(1174,126457662914671),(1175,8486484121853924925523),(1176,8929260079443331440723),(1177,105565666336851),(1178,113262583472175),(1179,13825998959),(1180,886401642488316187993707167782),(1181,80273610948654),(1182,1053929181941653603),(1183,1089999763288154211),(1184,126455112851590),(1185,9150670557827942449320),(1186,131957099716711),(1187,133055269232743),(1188,132505715417264),(1189,16108044399),(1190,3383659),(1191,121510599155912),(1192,2535600816102068336287974356025400),(1193,1040445877024710791),(1194,136351858475181),(1195,109714741005477705530802224),(1196,9298244509318241452204),(1197,76171219020309195453202601),(1198,105565532856492),(1199,8486484158686758821927),(1200,112132592644706963880214608),(1201,287236849347511855016967454742),(1202,9298010295746184970396),(1203,124524082331790107717861432),(1204,299615645609533294565730410518),(1205,14056963983500848717912),(1206,91580484546663522352119846),(1207,16174973137),(1208,129359785610246975551946814),(1209,245127845437653925773738852358),(1210,1135043456143368307),(1211,3416435),(1212,3088755),(1213,287236849347511855567058911254),(1214,120407194837134),(1215,3121521),(1216,936862532081139847),(1217,968389382498779286),(1218,111830250545372059864285234),(1219,314458461742062114861015342403120494206998),(1220,69521315265629591570571398),(1221,264948790594866604011866636302),(1222,1116994970223206443),(1223,767558491468922935149192405014),(1224,132505379938511),(1225,73148055835491134084399250),(1226,91277699838055891182370830),(1227,886400735498758529246915125295),(1228,113810125013127),(1229,136904768684149),(1230,114852675792886373922201660),(1231,136352327213111),(1232,930969599633477187580793126968),(1233,2393477855931832759431817549103130),(1234,111829992263922432835280951),(1235,11476918411),(1236,2231332483791665460843981494894618),(1237,94904919870141509616984090),(1238,109411845445267745006903343),(1239,3416427),(1240,2974007),(1241,1035947225669755014),(1242,1085481323139809415),(1243,1085497268072218825),(1244,118210050646163),(1245,127006881923177),(1246,750227330918927611300604690479),(1247,9298086821201158496334),(1248,14698610895),(1249,132505916866767),(1250,932332543839166510),(1251,114363102478351),(1252,113643491664804369251631160),(1253,114852675792884724251983932),(1254,1085497266528559277),(1255,74962293182699961126068424),(1256,112132592680740159482429496),(1257,14765711564),(1258,8486470663288824971398),(1259,131954280636463),(1260,13909376520112424239154),(1261,1085485721589465289),(1262,13893214406),(1263,111225898334040836727767088),(1264,118211393167510),(1266,121510599164104),(1267,1040449725315760270),(1268,995413729243439254),(1269,864793390217551915),(1270,14430109900),(1271,9298280542513307254996),(1272,810746350761476242),(1273,1116998273120764077),(1274,118211191816342),(1275,12953493680),(1276,16107708597),(1277,121510196510920),(1278,995415378242412639),(1279,14832853192),(1280,869296994879168658),(1281,16616688732438838669006218255830958086),(1282,136355885326525),(1283,1117012568180719711),(1284,972895730300870791),(1285,8043708237934213775455),(1286,1116998823077920948),(1287,9298244509318241820880),(1288,981897980679020598),(1289,1094477526070509718),(1290,1769677),(1291,16644751565),(1292,119861130412127),(1293,963857741834707030),(1294,87421711663243),(1295,136905573728361),(1296,2332712330861091518368676564910094),(1297,10671513742),(1298,7896134285344537362527),(1299,106115490046121),(1300,12953518253),(1301,1802441),(1302,1053959974374162527),(1303,117661569376302),(1304,1080981572138434655),(1305,117661569876063),(1306,1058460275534053515),(1307,111829992268435379989569586),(1308,1121528814205796553),(1309,119861129502766),(1310,1121530462131003561),(1311,1080983771698561119),(1312,963886330949066886),(1313,977398780709625990),(1314,113810125013131),(1315,136905573990569),(1316,2596457950851484449261100640747576),(1317,2596440616365613605679483058634778),(1318,114852675792886373922201692),(1319,127007620407462),(1320,1135037413930541228),(1321,73752592532275843088703636),(1322,1085497268139204777),(1323,13356005721448725102666),(1324,1121528813870252208),(1325,8670987647470515396778),(1326,1040449725517127830),(1327,114363102093451),(1328,126455716831366),(1329,139101174431901),(1330,132504104657065),(1331,15348267594957219151934),(1332,15200693646216236204092),(1333,76171514204260216671379655),(1334,14765719633),(1335,932332544376094859),(1336,9187577559523492823249),(1337,972895731106373779),(1338,12482764855),(1339,2596440616365613470553899903827994),(1340,316949224121807775320701853746),(1341,1094475876803010707),(1342,16980582608),(1343,111228886720091576758796392),(1344,118761685926023),(1345,114363102478471),(1346,12953452601),(1347,128106058088617),(1348,132505044336775),(1349,102815008776238),(1350,109412078436487),(1351,130870573684138420438614038),(1352,8486475169637500305608),(1353,118211594469465),(1354,8486466158589753508040),(1355,9187577558973267239112),(1356,136903963369680),(1357,1035929081647349928),(1358,15906504909),(1359,869295345343209638),(1360,1121523315976634537),(1361,1044962122311065769),(1362,1094493471136735379),(1363,8560329705974331457736),(1364,74962330121231253187920070),(1365,1040455772629557383),(1366,1121530463808970968),(1367,14497251535),(1368,12953550905),(1369,12952477745),(1370,8671005660219488985293),(1371,1769565),(1372,10671472663),(1373,1802329),(1374,9298244509318241714379),(1375,9187514494833246453960),(1376,8486470664938361307336),(1377,111228886940776205038501992),(1378,1745104),(1379,837771247530205330),(1380,113647623803040771750133848),(1381,1040450275608510671),(1382,1121528814205984976),(1383,1058460275534569670),(1384,968376186882482239),(1385,10671538315),(1386,73753441132041179422449815),(1387,76171514199766512648708300),(1388,1094493471136465043),(1389,1121530462130938039),(1390,113260301246479),(1391,16175038679),(1392,69521315265630145689002184),(1393,8929260079450714431671),(1394,8117436689975294009492),(1395,130870573684138970530070550),(1396,8117486213078185050250),(1397,76473708761179823231574216),(1398,10671472667),(1399,10670530575),(1400,70730683825120790760251596),(1401,8634058125577939419334),(1402,8620620839985193217753103737831494),(1403,9298244509318241714380),(1404,16175038671),(1405,76171181924159614625349788),(1406,10671570967),(1407,977398780709626015),(1408,828762948696940713),(1409,9187573055923462799573),(1410,1094492920239800467),(1411,990879339733221515),(1412,106114684657821),(1413,69521130771167260804972683),(1414,131954348851368),(1415,103367400751576146292432918),(1416,1040449725516931207),(1417,579425459663930110651060027592),(1418,13614273655877214765116),(1419,968389378673074311),(1420,98967590600750),(1421,127558852591655),(1422,127000640020519),(1423,16617195862012337906097615151594356742),(1424,8043618171440365387911),(1425,968389379277111431),(1426,824246153117777966),(1427,2271899778577775247328590166507581),(1428,113811735699591),(1429,12953518141),(1430,10670530583),(1431,114855074135334932053917804),(1432,139101174366365),(1433,8929206035155875692742),(1434,1085494518957662409),(1435,916182623360171380288575553586),(1436,70730204196260227071967433),(1437,56831271436799871424332747846074318855),(1438,7121294487350735511598),(1439,222108463186019),(1440,940873120095347694268727517276),(1441,120409073901718),(1442,127008761258150),(1443,1040450275608019079),(1444,968390481809039495),(1445,76473450403172853042766025),(1446,842273746773524627),(1447,16175038676),(1448,14295236654),(1449,76171219020326789786992841),(1450,14698487854),(1451,12550225966),(1452,73148055839996933675032777),(1453,8929206035155875668169),(1454,1121502422705299632),(1455,1044962122311057576),(1456,8929264583050610270409),(1457,9298244509318174605513),(1458,8929061901822569136274),(1459,73148535320217265558929543),(1460,136905572950073),(1461,1040450275608289415),(1462,8560329705974532849870),(1463,9298280542513307295960),(1464,76171514204273961841959128),(1465,9298280542513911234761),(1466,8634058129426297249993),(1467,134703127920821),(1468,1135041812513890484),(1469,1139547610493149365),(1470,76171514204269013099806900),(1471,108207457569732895869288486),(1472,1135041812513849533),(1473,9335174030111171870889),(1474,121510196502728),(1475,103370499912668569821437974),(1476,1121530463137759433),(1477,544759813907237043329574289551),(1478,1089990971155439762),(1479,1040450275608486035),(1480,1040449725315375251),(1481,9150666051479267909830),(1482,100067437764751),(1483,8080651300866537078923),(1484,846786654426053264943509856326),(1485,14765686991),(1486,16980246728),(1487,21270183533376267487179089808993214519),(1488,15975159623998677270554),(1489,134705007132872),(1490,71948197688344945654431659903735423018),(1491,70730204205267426326708425),(1492,16980336848),(1493,128106058154153),(1494,8892375600151817486536),(1495,136903761993935),(1496,139104395944143),(1497,1121523865061171369),(1498,1117024664621359281),(1499,20771641895413477735266988153133924386),(1500,116009685147786),(1501,6715331001493094449206),(1502,111829992268435379385229367),(1503,87421510344839),(1504,968387729405624455),(1505,20771641885508748347590385332159676450),(1506,14832697501),(1507,124826313759667769133744190),(1508,819754099772031030),(1509,111830250545372059864416338),(1510,1085481323207401670),(1511,972895730300936330),(1512,98416425296010),(1513,130870278536229392593797134),(1514,98416425255046),(1515,120407194714251),(1516,64987511364639414771900551),(1517,18777373889419200718953646369133625378),(1518,1040455772025569414),(1519,11179006164834193850394),(1520,118208171458695),(1521,968391031765778567),(1522,869298644414996538),(1523,1040450824827379878),(1524,1040455773166624934),(1525,127007620407335),(1526,8523413693780991590534),(1527,73148498426729117535846534),(1528,8929206034604978520210),(1529,17115838850114959986196219847254360074),(1530,1121515618052587615),(1531,111829992268435378311487543),(1532,41875732786451682312181585703694098631),(1533,15385116046009188368434),(1534,130870278536229392593797158),(1535,767558491911644794567556259878),(1536,977399330801049742),(1537,1085473625619234989),(1538,1044962121573064870),(1539,1103514964445528253),(1540,73148498426729117535846543),(1541,127008760782983),(1542,995413729444282515),(1543,8634058129426230091926),(1544,7896030709700805869654),(1545,117659959222411),(1546,64684283573870651220508758),(1547,309521584070567438007828676663),(1548,828762947891486858),(1549,76171219020321291960393870),(1550,1121528813870399654),(1551,101167351980179),(1552,111225898279995991730544688),(1553,12215107647),(1554,8043744287073070301279),(1555,120411087569096),(1556,1022436975872401546),(1557,102815008792726),(1558,9298249004114326233178),(1559,1139537714150498503),(1560,111225787599531549741875280),(1561,8929034874177625145458),(1562,837768498281513018),(1563,6863008530825745580095),(1564,104878373558647647747260430),(1565,58337644507938917847466047),(1566,1089992620489990290),(1567,1089992620019769490),(1568,98967590600862),(1569,309519165923762284773838815246),(1570,105565197271208),(1571,132506722140336),(1572,12886425663),(1573,69823804974949734867583110),(1574,1035945574924935239),(1575,1094503917638443174),(1576,127008760971335),(1577,601703846640862854327546560650),(1578,118209782210702),(1580,819742553758810166),(1581,1139543212648366256),(1582,100059786469430),(1583,7932924197847889428614),(1584,282281160255261575416230772770),(1585,826977195650700046106884694086),(1586,826977195650700046106884694030),(1587,118208171581587),(1588,112712559599764),(1589,1121502422503882887),(1590,6899798441130074390662),(1591,56826413437437136614932626),(1592,968389932053233811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278e1cc802101dd 0x1d8262bc05701dd 0x1c32639c74704c2 0x1ef2386c93b04c2) (w 0x143c3fb493b937e 0x317e62f870c937f 0x1b1a5f8c57117e1 0x2fc263ac6c904c2)) (q (w 0x3b4074802101a2 0x2fc656889b90136 0x31de2038a1507f5 0x274119824518e9) (w 0x2fc462f80cd01d2 0x8da119cad11372 0x8cc6374c798392 0x3a4075809d0072))) (q (q (w 0x26e45f88c5f019a 0x15d40ae423395a2 0x2b460e4810f046e 0x16c42d585a5173d) (w 0x9843a74b9f874a 0x9843a24bf18ed2 0x2f463a4c5f8ebe 0x8cc6098ad118df)) (q (w 0x3ac5e8823695a3 0x2c640b48a8b17a3 0x304c47982690286 0x310a63acad10466) (w 0x2f43644c7b80a2 0x2f240b48bd118fb 0x31d413082690286 0x8cc60988f315a2)))) (q (q (q (w 0x8dc03a81ba95a3 0x31d6208876497a3 0x1b2263ecc7d1845 0x3a45688c7f848a) (w 0x31f661188f318fa 0x31f41308a8b1845 0x3a444f8ad09517 0x31f41308c2311e6)) (q (w 0x90461d489f9516 0x2e042ae4a8b91e6 0x1d445cf8b510ea6 0x23840a286c904c2) (w 0x9ac13382451516 0x23cc2d285710ad6 0x317c2bb8c73113e 0x1c36611870d1372))) (q (q (w 0x3aa568c0e91845 0x2b466118ad1003a 0x2d5a5c0cc7f11e5 0x2e0413087431886) (w 0x2fc4075804700a6 0x9ac0c488e1032e 0x15dc639889f1846 0x23cc1238ad10e1a)) (q (w 0x227c47982671516 0x99a386cc2318de 0xbd4022489f8482 0x102a17ac0db01be) (w 0x9e41fd48e1873a 0x2b465158a8b84ee 0x1b025abc21304d5 0x125c37e4b81848a))))) (q (q (q (q (w 0xe741f18830973f 0x16ac2d2840b0812 0xf8c55d48318a1e 0x30ee18b88e097e3) (w 0x15d42b8841f0891 0x317e298882c9887 0x31be249856d0839 0x1352639c4bf09b1)) (q (w 0x234417e4c7d88aa 0x91c1324c7f8706 0x9e44b78b629903 0x320e23184e496c7) (w 0x13aa642c3b7110d 0x28f42b085970286 0x15ec4548907076e 0x10122cbc46f099a))) (q (q (w 0x165c203490792de 0xce41958a7c947b 0x158410986ee990f 0x321e620846f190e) (w 0x157c644c2110ddd 0x28f651e8c410a4e 0x28f423683b5122d 0x322e2578338922f)) (q (w 0x32262938c890ab9 0x245c64485971881 0x16740e7855c8b2f 0x165c6438c8b0a4e) (w 0x1bda2cbca3d122e 0xb0c1e749178586 0x101c1b68c76947b 0x14dc32d8436990f)))) (q (q (q (w 0x2ccc00282a2886f 0x125c324465b86ae 0xaec23d46498b6e 0x322e2ac81471913) (w 0x612646c1510909 0xe942964c8f9112 0x12ac232827c8a5b 0x324e1f187289923)) (q (w 0x95e12b810f04b1 0x2bca12cc20d0631 0xc6654a82a505d2 0x1db264ac3a50f09) (w 0xae423d4c97874a 0x97612e8c5c9933 0x1a0a62ec3f30da5 0x5d44a14c9b874a))) (q (q (w 0x327e1068560993b 0x1962650c0f91831 0x9ec19746598126 0x33c07c4ca384f2) (w 0xb0c3fd4ca58196 0xfac16883e0994f 0xe4c15a8a9085a3 0x7cc03a81bc856b)) (q (w 0x2744374ca983ee 0x327c3a983a50e8a 0x2854205827d0572 0x3124494839d16a2) (w 0x97c2d2821b04ba 0x9441268c409893 0x65c0ca8c409957 0x32be2b68700995b)))))) (q (q (q (q (q (w 0x32c6654822f03e5 0x256260dc2771835 0x340074cb388de 0x84c1088c6b0016) (w 0x12ec62f869698d7 0x6545e44c5f9056 0x25bc0cd4cb5832e 0x21862628860996f)) (q (w 0xf6265cc3af0511 0x5c425943d986e6 0x133e1c684ce8967 0x30fa603c36d180d) (w 0x2746084c3f80f6 0x277e2db89de9823 0x28e24f8c00d13e1 0x16d43524327864e))) (q (q (w 0x272e2db89ca8d4b 0x1afa587c3fd161d 0xadc5ad46bf87fe 0x58e1ff816296b7) (w 0x2d2a5ccc5391731 0x17f460a4b4b856e 0x25ce07b8972982b 0x2d9a610c4bd1841)) (q (w 0xffc0914b67800a 0x14b62a0852c8247 0x32ca5ecc01d17b1 0x16e462f4cb38216) (w 0x29262da8a4898bf 0x2b8259dc4011675 0x10943254ae184ee 0x175626385d48c97)))) (q (q (q (w 0x2eda5e1c4231785 0x3c45f94425884a 0x11662118458976f 0x31fa324c4b90c91) (w 0x14e42ec4bf38802 0x31fe00f80568bb3 0x5f2427c4c5109d 0x16e4160417d8996)) (q (w 0x2e9612f8ba48583 0x2a24c3c535130d 0x2e62052c0a5000a 0x131464640a987fa) (w 0x2d062dc8b409733 0x17521d1c3ff0745 0x10042ec45d58802 0x213e2db884e8bb3))) (q (q (w 0x2820bec40102f9 0xbc2ff40a187fa 0x18404581c30352 0x13dc27883cd0796) (w 0x16ac2088337161e 0x7458b41a98b62 0xc00280d28387 0xff633986c881a7)) (q (w 0x17fe133824d0d91 0x93404080b905e9 0x8442ff40818012 0x17fe208843885eb) (w 0x99258bc0031641 0x249c1864b21840e 0x32ee13b84b4991b 0x10ea65ec3390815))))) (q (q (q (q (w 0xb0c2ea443b850a 0x8342a787528bab 0x81c58c4cbf83f6 0x9a41288cc18416) (w 0x144a04cc384d6 0x72c6588cc5837a 0x3326106826a998f 0x332e3e082850fe5)) (q (w 0xe62666c1cb03e9 0x740fb4ccf8546 0x32ee65d847899a3 0x171a669ccab0d81) (w 0x6d40fc4cd58172 0x125c2424cd78126 0x974664885499b3 0x337607486ee99b7))) (q (q (w 0x2d162248b4508f5 0x337e3f98455100d 0x279620489e50815 0x9ec1b1832f0809) (w 0x15bc3a84ce184f2 0x2b4451583e30d36 0x8cc11c8a170cc2 0x15ec13582691986)) (q (w 0x215412e8c490b4a 0x336c3a9821b1252 0x94c6604cc384be 0x330c3aa826b04d2) (w 0x2a1412f885504ba 0x3304133485590aa 0x16fc35484849987 0x16344358b41043e)))) (q (q (q (w 0x19ec33e894d11aa 0x16bc2d2849713be 0x1d2438388550312 0xcdc4ec421f84be) (w 0x1a6c3a3854d043a 0x15b43a885730a1e 0x1d4c0fd8c490b56 0x198451583e30e8a)) (q (w 0x9741068233142e 0x24a412f873f0b4a 0x15bc579421d8436 0x20c43a182b30ea2) (w 0x87c18b831b0816 0x7ec214821d0e9a 0x198451583e30ea6 0x9741068233142e))) (q (q (w 0x24a412f873f0b4a 0x107c223421f8436 0xa0e14187548d53 0x11743308a2b043e) (w 0x8341198753142e 0x21540af816d04ce 0x86c494873f04ba 0x1b1a10fc25f0b4a)) (q (w 0x1c1e12f873f14c6 0x113c56881271679 0x99c02582b30ade 0x276618b840b1982) (w 0x111c2bc82b30511 0x102c20489d9083e 0x1abc34084d7062e 0x16bc3a684971396))))))) (q (q (q (q (q (q (w 0x8e42d288550312 0x1c1c3aa821b04ce 0x97c12e873f1982 0x276612f86c68e0f) (w 0x2c6459ec13d1961 0x1c1c2b689d9049a 0x1cfc660826710aa 0x32a2383c25f04ba)) (q (w 0x32dc0868cdb827a 0xf8c2048a2b0096 0x2d4410f8cc10e0e 0x1cfc10d88550b4a) (w 0x87e229825d04be 0x2bdc671c57307f5 0x1cd450b896f169e 0x72c126855d03ea))) (q (q (w 0x2d4442d826703ae 0x3304229821b0b4a 0x6540cb8b1904ba 0x215439f821f0e9e) (w 0x169465f421f84be 0x1cfc12e8c490b56 0x2c1c5924cbf84be 0x1c1c0fb808307c6)) (q (w 0x5b458c8145027a 0x21542ed8c1f04ce 0x1d3c39f89d904ba 0x16945a8821b1252) (w 0x874579470784be 0xfbc18b82910eaa 0x28ac26c874307f2 0x1a7c33086811842)))) (q (q (q (w 0x8341198cbf142e 0x16bc2d2874f0e0e 0x87c42a818904ba 0x1cfc10d892913b2) (w 0x176c58c421d84be 0x8740ca81971982 0x1cfc42a825d13b2 0x1544da421d84be)) (q (w 0x2c642ed86c6843f 0x9740ca81971982 0x1c1e12f873f10aa 0x2c96086810f0335) (w 0x23bc18d828511a5 0x2ec3a280eb008e 0x7dc60c80850e6a 0x99c0b68b19027a))) (q (q (w 0x16c42d785ab13b2 0x2c943a7874b1892 0x24a439f821d0e0e 0x86c12f825d10aa) (w 0x15b405087508e6b 0x234e624825f0b56 0x234c3a684970505 0x30841f183170e86)) (q (w 0x1a0451584d909aa 0x285c34b869f0cc2 0x1d4c3a28455197e 0x169439a820d0466) (w 0x21540c4825d0b5e 0x1d2c39f821b1252 0x1d1c383874f043a 0xcc02b421d84be))))) (q (q (q (q (w 0x171c0ea89c519a2 0x4f41f780bf12fa 0x2c940b68b1904b6 0x1982141c2670ad2) (w 0x8341198a1716aa 0x1c1c10e8b510506 0x24a442a825d0b4a 0x87612f873f0436)) (q (w 0x99a12ec0991941 0x1154401425f849e 0x11543fc42838fde 0x3434147078fd6) (w 0x114239ac0070016 0xb5c2de48559896 0x24c07748d38006 0x27165bb855c91df))) (q (q (w 0x2766285856d0835 0x16325aac5db0db1 0x143c3e84b77884a 0xb0c2444c498f9a) (w 0x328610382669897 0x328212cc19504b1 0x32fe61189290482 0x82c6204cc1995a)) (q (w 0x24a4135845719cb 0x308e6608cbf1846 0x277a65fc33709e1 0x20ba418c831062e) (w 0x11546104cc187ee 0x192e18f864a99cf 0x1a0c44c850f1865 0x33a6003800b001a)))) (q (q (q (w 0x1c005800d01fd 0x33b60d689f099d7 0x2c677c00d01f1 0x33ce1b2852a99e3) (w 0x33d6400850f0ff9 0x1db20abc16102ad 0x1c0267bc76b0a1e 0x325c3af4cf992ea)) (q (w 0x33ee1b68132992f 0x2a0267ec4550a95 0x25fc4ef4cff869a 0x9240d6823692ff) (w 0x91406082368493 0x340e10682669a03 0x193a682c0370c9d 0x82c3774d07803a))) (q (q (w 0x9a40c488309a13 0x308c37f869f0d02 0xe5c61f84069063 0x2d140f581ef046e) (w 0xe9422a86f50df6 0x20c42a6854b073a 0x1bf420f870512ea 0x15c438085750ad6)) (q (w 0x1bfc0fd85ab0b4a 0x90c10687031846 0x87437682071882 0x7ac0b4826883d7) (w 0x1bb41038c410486 0xc6c4ef41eb843a 0x342e1d28b0e9063 0x1c3468481eb0ddd)))))) (q (q (q (q (q (w 0x33420f5c21d0dda 0xec40514cd1803e 0x6cc0d6852a9a13 0x92606282489a1b) (w 0x87437682450ddd 0x746824d0f8d82 0x343c0f582669a0b 0x32ec4ac41eb8dde)) (q (w 0x343e04b81f49977 0x33b2688c6391a15 0x344e0fa81f7024e 0x1a9268ac12710a9) (w 0x327a355c5b50d56 0x345e2378b7d96fa 0x1bca355c52f0d55 0x15b437e4d19850a))) (q (q (w 0x2de42b04d1b8e02 0x84c2358d1d8aba 0x3486109855c9a3f 0x33aa691c1a503c9) (w 0x34862ae8d210422 0x3a692c2150abd 0x349e006800b000e 0x3ee006800701f5)) (q (w 0x3400580070e35 0x1edc08e875c9a53 0x132426287ea9a57 0x4c10e873c9a5b) (w 0x54433588608e7b 0x2d7a335c21d098a 0x1a240c04d2f88c6 0x114c218468989e6)))) (q (q (q (w 0x20e4345843909e6 0x184c3088411023a 0x54469782270ca6 0x14ec0ec821d098a) (w 0x159c6938b19034a 0x30cc1238c350472 0x2c0038ceb0aca 0x99c1278253001a)) (q (w 0x10c40f98bc88863 0x27c4006800701f2 0x99c12782530016 0x147e28f855c8863) (w 0x1df43bc85d50eed 0x26a22eac77f0f06 0x26a610e8151098a 0x34c610e82610ead))) (q (q (w 0x2d5a2ecc4c10bb1 0x10c62188d33832e 0x78a69ac8a90819 0x104408e8b991362) (w 0x26c60d282610a76 0x1184170835d0cc9 0x13dc27982ab0272 0x60421c843d0912)) (q (w 0x132420881511362 0x181c33688391162 0x6940f1860312ee 0xb86130853f023a) (w 0x30d4170856718d5 0x194c2b28c330ad6 0x150c26686350c32 0x84c1068bc903f6))))) (q (q (q (q (w 0x84400384310422 0x84c00584310426 0x84400684310422 0x83469784310426) (w 0x10c4108821319d6 0x10c410982111632 0x10c64fd8a8085c3 0xb84230c2531245)) (q (w 0x186602887bc85c3 0x1d9a31ac53f0fdd 0xe5a332c75702a2 0x14a420349b1810a) (w 0x1594170859d03a6 0x3400386c493f7 0xd40224d378016 0x102201ac0e301be))) (q (q (w 0x8745ff4d398966 0x34ee1ff86f297ff 0x1d72631c4c318c5 0x9a2632c76718ca) (w 0x27ee2b389fb1a72 0x98c69cc59309c9 0x164448184e29a7b 0x194a481cd3d13f6)) (q (w 0x27ee005800d000e 0x34e64818d3904c9 0x93c2c9887b1a51 0x65c48183ff04ce) (w 0x10e243dcd39032a 0x19742798bff0a8e 0x17cc2fa89771116 0x694208811d0302)))) (q (q (q (w 0x1d843ee87d502a2 0x217c3eb87db0ef2 0x1fe269ecd2d1a62 0x346194d3f8402) (w 0x60c44482fe9867 0x34a416180511a83 0x138c0a883170652 0x99c1278593186a)) (q (w 0x65c0ca885b1a5a 0x15ac4818d390312 0x97c6934d438ace 0x34c469e887b1a86) (w 0x15ac1708b5f10b6 0x15942b3841f0ad2 0x6540cb81891206 0x331c133485b9a72))) (q (q (w 0x34e40cb85651536 0x1b0243dc56b1206 0x34e6481826704aa 0x7d4194838f16d9) (w 0x16540de84e3080e 0x99c60f824f0b26 0x107c22389030ad6 0x21ec69c85650ace)) (q (w 0x2ff42ef459390b6 0x1db408e87f08b2b 0xac415b880890b7 0x8742db85b29013) (w 0x194610e865090f7 0x40a481c36910d1 0x2ff62138135038e 0x2eca69cc20d03e5)))))))) (q (q (q (q (q (q (q (w 0xcdc5fb4d3d88d6 0x14ec2a087cc97ef 0xe401981769a87 0x351608e87ea82ef) (w 0x351e0c288610ece 0x321e203858f190d 0x352626584c50f71 0xc026a5c4971731)) (q (w 0x27ca6a6c285098e 0xa4c18949f3821e 0x19ba149c3df00aa 0x2d126a7c5b70636) (w 0x272c3e54d518226 0x143c28d8c609aa7 0x60c00a81249aab 0x7f42e241258302))) (q (q (w 0x3044404d5783fe 0x13542a385888183 0x16fc2f281248a8f 0x1f346248bbc8bcb) (w 0xef41ad86329ab3 0x18ce3368484877b 0x2152337c4b90cdd 0xb545dc4d5b9816)) (q (w 0x2ee6231855c85ab 0x12e424b863310f5 0x2e865d085de9abb 0x357e45d82d31119) (w 0x1c7a6b0c34912dd 0xc845704d6384a2 0x27dc5ab8d629acb 0x9346b14d6784d2)))) (q (q (q (w 0x148c108855e9ac7 0x35ae04288fc9ad3 0x35b63288b2d1121 0x316a6b7cd630da5) (w 0xd7428e4c5b88ce 0x2d3c1da840686bb 0x38e1b580e28a3b 0x12ca4d5c21d1355)) (q (w 0x12ce204859d0ace 0x74c25983f90da5 0x35ce10882669ae3 0x1c7a6bacd670da5) (w 0x122c00c4d7784a6 0x1ec419482fb159a 0x1f2c3e487c71236 0x12fc26284c90996))) (q (q (w 0xd2462340198e8a 0x35e63e387cb1236 0x18432b814f0b85 0x26ac20982270236) (w 0x35640d28bff1a46 0x87438e87a10f9a 0x35ee24e845880c3 0x139c4a482f304f9)) (q (w 0x127c0888b989afb 0x5fe4b6817e9aff 0x7fe0ff811503c5 0x2b224b6cbfd166d) (w 0x12544e184e3073a 0x1a9c352858907c6 0x89c308860d1042 0x1f2a564c329043a))))) (q (q (q (q (w 0x230e24a84971186 0x61c0c4811d1af1 0x35f42044b378306 0xfbc4574bfd958a) (w 0x46c08a8a029b03 0x1f226c1c14b029e 0x361e2628d858ada 0x1c7a6c4c20103cd)) (q (w 0x65c0ca8d631ae6 0x4540248a029b17 0x6240c081830236 0x8ac11e86d31ace) (w 0x1c743e287a114ee 0x177c2fd8a67112a 0x34845af4d8d843a 0x246c6418197032a))) (q (q (w 0x272c28684950f96 0x363e3e3858b0b1a 0x874262815109bd 0x359e6c58d6689bf) (w 0x170c50186571afd 0x61c08e811b022a 0x15b43e4815109be 0x299c2ef89af0bf6)) (q (w 0x87438e87c50f42 0x2cc05a8d8709da 0xacc2b68af29aff 0xfcc1ef827d0816) (w 0x22040368a1715d2 0x1b4c6bf8a1900a6 0x11c3e785b50f86 0x2c407580e9003a)))) (q (q (q (w 0x2acc0f3406d8ade 0x11c0428d7f830a 0x36126c5c0eb01d2 0x299c44a822b02a2) (w 0x1f3c2da8d87043a 0x1f4437a885d00da 0x36463bb875f0e8a 0x6126c9c1fb03c9)) (q (w 0x365e0768d95808e 0x268a0c7c18f0849 0x25544b249a3843a 0x9ac04288b49b33) (w 0x604023818901da 0x265608e8995116b 0x163245ac8b5030d 0x183435389a9077e))) (q (q (w 0xefe10e81510456 0x2184204894f138d 0x6245b1832910fe 0xefc24b88c30f96) (w 0x184c45887c31432 0x8743e481510456 0x26543e3856f0fa2 0x184c30888b11116)) (q (w 0x15b43e481510456 0x1d7c10e806d1b22 0x1bd43c68d870eee 0x1f3c2da885d0e8a) (w 0x11c0bf406d8fa2 0x2c4112822301d6 0x2664440417f843a 0xdc05f80b91432)))))) (q (q (q (q (q (w 0x214111c0e901da 0x22c444585b303ce 0xb424443bf8bea 0x17840f281111406) (w 0x45407685bf010a 0x604023811d0236 0x26bc2fd860b10c2 0x54410e8a670bbe)) (q (w 0x26a61df81809187 0x254c22783291931 0x288c05d8881004a 0x16ea4e3c0ed01d6) (w 0x262c44082c700be 0x271c023805300aa 0x17843e18a190222 0x4543e385bf0ade))) (q (q (w 0x26a4089811d0236 0x15b43e481511186 0x99c36981890286 0x8f411d820104d2) (w 0x21742da806d0472 0x1c743e287a10f9e 0x1ddc3e8875f043a 0x1bd43c68d8709da)) (q (w 0x359c369406d8e8a 0x22c443d82c78f96 0x2254058822a9317 0x22d4023860301d6) (w 0x22d60a8821d030e 0x1b4c1e08d671aa5 0x2354115856f0f86 0x22d42f9898b112a)))) (q (q (q (w 0x4742b687c902a2 0x280a1e0cd87043a 0x137c3368487005e 0x16dc43d8497031a) (w 0x3ac0238183166e 0x1c743e287a10162 0x22d408a811b043a 0x15b43e481511316)) (q (w 0x13e469049a99b0e 0x35e448d81950892 0x26a46c685b70f96 0x361c4c588b50226) (w 0x1f1c2b687c902a2 0xf7c65e43c18782 0x1b4c4c5c3f307ee 0x28644e3c8af1353))) (q (q (w 0x1f441e0856f166f 0x1e844618d848783 0x361c276871d0f8a 0x262c45748c38b6e) (w 0x15bc6a9ca191a43 0x7ec6b387cb1186 0x9a413386d30312 0xf0411c823d0476)) (q (w 0x6446bc43c18fa2 0x361c10e81810312 0x14fc2b687c902a2 0x1e343af806d0782) (w 0x230e3a287770dea 0xcac3e5819113bd 0x101c2048339062e 0x1a043538d8f07c6))))) (q (q (q (q (w 0x35e63a286130c1a 0x10245d78c1300ad 0x23546c783e3080e 0x3a4461801d0be6) (w 0x89c05881e101d6 0x1f4410e8d790456 0x15b43e481510b3e 0x1d7c03683c10a7e)) (q (w 0x1d143bb86f50f1a 0x102c1fb83389b0b 0x7841164d878812 0x173c07588c30162) (w 0x213c34280470bf6 0x1f2c6c3831713be 0x9a436981891ace 0x1f240a88d850472))) (q (q (w 0x87403683c10ada 0x1ddc3e887450ebe 0x299a036c6f50f1a 0x2254458888b132a) (w 0x87411386130c22 0x2c46c541e18992 0xf062ef86510c16 0x230e08e84c9043a)) (q (w 0x26560768aed1ad5 0x2ff61948bfd10fd 0x6140c481910f96 0x15cc50c8995008e) (w 0x474264821d1186 0x7860f081510f92 0x222c4d58b2d03d1 0x230e2f985f5112a)))) (q (q (q (w 0x350c10e811d03c2 0x35ae3af87cd034a 0x35642df85e10825 0x182c35a81bf03fe) (w 0x65435886a70e3e 0xf8c6be86a5032e 0x2b2456284090296 0x1f2c3d8832910fe)) (q (w 0x1c743e284bf0996 0x1f340d28d43043a 0x7fe62487d10b6a 0x350c10e84df0782) (w 0x1f442da87cd034a 0xd6c311833e8783 0x1a9432a83c700d2 0x25dc46a841309ea))) (q (q (w 0x362c042860312c6 0xcfe2d680b101d2 0x9ac07681891b29 0x268c47e81fb010a) (w 0xf042d688b5067e 0x6946a187d1043a 0x25ca19fcc490f9a 0x53c0a581fd00d2)) (q (w 0x89c0308d5909ea 0x194444a89770c16 0x137c0ff8a670bbe 0x1f340d28d43043a) (w 0x46c62487d10b6a 0x364c1354061822a 0x183c30881891116 0x1f0a0ffc21d044e))))))) (q (q (q (q (q (q (w 0x25ea1adc0b30ae6 0x16fc32a81fd0826 0x52c1ad85bb0b82 0x11c04281ff029e) (w 0x1e8405880eb01d2 0x1f240d2871d0f8a 0xe74100854c83fb 0x1a9c35283e3080e)) (q (w 0x7fe308860d1042 0x1f346a181fd1356 0x7fc11343c18b6a 0x16d40d2821d02a2) (w 0x874461833e83ff 0xcfe3e681a51a86 0x46c08a83c100c1 0x1f346b581ff067e))) (q (q (w 0x1f442da875f1a86 0x1f2a030c7cf1892 0x28641ce845510fe 0x177c4be854d0a96) (w 0x231430580470d2e 0x4741df8bff030a 0x1f2a0ffc21d0992 0x17141f9845d12de)) (q (w 0xe7432b84070816 0x15342a581510826 0x25dc34b822d1ab2 0x5fc30188c5112a) (w 0x87438e87c517fe 0x7fc11d823d034a 0x80436982690312 0x350c2da8c490472)))) (q (q (q (w 0x239a0bfc7d10f9a 0x299c2a6854b055e 0xabe35a89770d2e 0x5444488b2d14ed) (w 0xabc6ac8413098a 0x1f340d28d43043a 0xabe62487d10b6a 0x5444308aef07b5)) (q (w 0x25ec30384131162 0xabc111808503ca 0x4542e286570cce 0x1b4c0c481ff02fe) (w 0x8f411d820104d2 0x16d462480610472 0x87438e87c50f9e 0x1f340d28d430fa2))) (q (q (w 0x87446140618ebe 0x7402b417f834a 0x7842db82c683ff 0x350c3e8811d02fe) (w 0x1843af87cd034a 0x1bd43bb874500da 0x6246ba41e18f1a 0x5fc4ca8047030a)) (q (w 0x2242157c1a5043a 0x21432a814b12da 0x1a2c07485c1044e 0x2c41ad80b50b9e) (w 0x1e8432885df0d72 0x46c0d2821d0e3a 0x64430742c78f92 0x2cdc163433f808e))))) (q (q (q (q (w 0xabc3e485730f86 0x350c030801903c2 0x1e3437a806d0f9a 0xb1e3a2875f0eee) (w 0xb1c0a88d79044d 0x1f340d287d1043a 0x1b403081e10ebe 0x1ddc3a2878d0dea)) (q (w 0xbec5b78406858f 0x1f2c48d8449083e 0xabc08982c70b6e 0x1f343e881e10f8e) (w 0x18400c875f1a86 0x1bd43bb874500da 0x34843d841e18f1a 0x8741df818500a2))) (q (q (w 0x13cc2c184d6855f 0x1ae4416868b0cf6 0x104c2b98d530b6e 0xb1e6c383170f92) (w 0x213c023897d0af1 0x16fc2f082c708fa 0x16dc157811d022a 0x359c6c387cb062e)) (q (w 0x99c369818903f6 0x8e411e823b04d2 0x694030801903c2 0x1bd403687cd1a86) (w 0x1c743e287d10f1a 0x1d143af8777043a 0x13da030c5650033 0x35da036c4f306ba)))) (q (q (q (w 0x293c4db41e1849e 0x104c28984f28477 0x139a157c6550206 0x15943e642c78952) (w 0xefe1b38d7c86bb 0xd763af81a506b9 0x1dda1e0c1950f95 0x1f221aec01906ba)) (q (w 0x159c3e443c789be 0x2254116815107b7 0x13141ed4583843a 0x178612a86d287b7) (w 0x11c0c2818904d2 0xf6c10e80b101d6 0x50c4aa819a8c1b 0x160a307c26704d2))) (q (q (w 0x181c30188b10c1a 0x21743af821d03c6 0x8746b645838e8a 0x199e19484e88c47) (w 0x286219fc33f0f96 0x7840a3833f0ad2 0x28840c4826904d6 0x3b407480470162)) (q (w 0x184444581e5010a 0x21743af821d044e 0x170219fc6f50f9a 0x1a2c0f282af010e) (w 0x144c08140879116 0x26ac1ad81fd0b82 0x52c3e480870c22 0x188c19f8151029e)))))) (q (q (q (q (q (w 0x87438e87c50f42 0x1f3442e87cf0ebe 0x1c7a0fec6f507b6 0x25540a1833f9ae2) (w 0x7f411c826704d2 0x160c08e811b022a 0x7f63a286f50ebe 0x1d7c4d1817f0c19)) (q (w 0xabc1ad85c082ff 0x5440a7814b0f92 0x180c44a8977044e 0x2c4074808503ca) (w 0x87438e87c50f42 0x112c010805686b7 0x316c274841f0652 0x9a413581e1028e))) (q (q (w 0x53c0a5808683c3 0x7840c4818310c2 0x3b40748047006e 0x22c444581e5010a) (w 0xd6c11486130c22 0x47408d81150f8e 0x1f143d0817f0226 0x21743af821d0e3a)) (q (w 0x1d1437a83db0f9a 0x1f3c0fe85b90f96 0x50c0ca833e810f 0x21c11c826704d2) (w 0x1f3c0fe85b90f96 0x1e341ae80610402 0x643af87770f9e 0x7862ab8406810f)))) (q (q (q (w 0x298c36941fd8966 0x293c454433f83f6 0x1784134826703fa 0x5fc089811d0f8e) (w 0x350c37a8a7d034a 0x2ffa0bfc7cd0ebe 0x1f1a1adc21d1242 0xd6c089811d089e)) (q (w 0xae415887b100a2 0x6240fe88a9064a 0x5fc11c826904ce 0x29f417087cb097e) (w 0xcfc3e6875f1a86 0x1ddc043878d00c2 0x89a00cc0190e8a 0x10446ae406182a2))) (q (q (w 0x5fe20884f6810f 0xab20fec52f0f99 0xab62f1851f0576 0x149c23b82bb0abd) (w 0x51c551433f96f6 0x218402380ec86b7 0x7ca1aec5fb043a 0xd021edc1cb039e)) (q (w 0x11c413e43418c6e 0x132c16189ac88e3 0x178621584d48b07 0x178e0a88bdf10c1) (w 0x183610684631535 0x188e42c89450fd5 0x18de29985391005 0xe2238ec33709e9))))) (q (q (q (q (w 0x265a3a2c26d04e2 0x5b46414859850a 0x12e43dd48b582ea 0x13243db48c38986) (w 0xdb468648e78996 0x150429e876491fb 0x3ee00580fa9243 0x233a359c6b318e5)) (q (w 0x2d7a4a2c4c9023a 0x14fc4a24963827a 0x132c25f87ba928b 0x25ce07c81f292db) (w 0x35324bdc0510f15 0x5624cac11d191e 0x169c38e41598bda 0x1c760938ca88bdb))) (q (q (w 0x268e21384230a91 0x26b636485350dc1 0x2c9a510c4630ac1 0x162e2c3858b05c6) (w 0x302564cced1535 0x7344f840c1818a 0xc00280d6839b 0x31c061871a81af)) (q (w 0x25ce07e8972964f 0x31ca4c6c98d0ff1 0x34342af4b2d9786 0x14ec0d28650966f) (w 0x18dc0fe87ce97bf 0x18de29d8cae83fb 0x10f221dc11d0875 0x150442c4c49850a)))) (q (q (q (w 0x1ee424b87ba90b3 0x1f1c29c87ee98b7 0x3433c4947928e 0x13da647c00b000e) (w 0x117a676c1a5066e 0x5d44ac445f822a 0x2d42e04d5389ca 0x148c2ae40b38166)) (q (w 0x31460898c50816b 0x13926acc4af1599 0x5a407d4d6782ea 0x1c0429d86ea81f7) (w 0x14ec29b87649ad7 0x35b431a876a9adb 0x35c608e85fe8c6b 0x35d63dc81630fd5))) (q (q (w 0xf2624483c909ed 0x1fac3fa8cfd0ff1 0x35e60ca8cea9aef 0x35f63ee85350ec1) (w 0x3616129824f0e69 0x1ee26c5c1910dfd 0x1fd26c6c77510c2 0x201a6c7c78102a2)) (q (w 0x1bfa6c8c76f0a6a 0x364e3768705109e 0x1eea6cac1910f01 0x189c17f4d9b8322) (w 0x1d5c29a87848c4f 0x367e29987be9b3b 0x1cd26d0c4bf0cf1 0x1c3914da3840e))))))))) (q (q (q (q (q (q (q (q (w 0x1c7a391c00d0016 0x1bc5be4da58a66 0x82c086813d028a 0x367e6cf87b080df) (w 0x369e37085330da5 0x30ca6d4c0510f65 0x14cc3ff4dab9492 0xf6c6544dad8f96)) (q (w 0x1ecc6d482fe9b5f 0xdbc04143cf879e 0x2e4a06dc0db01c2 0x2b2c04b8b9701fe) (w 0xdbe5888a5d0532 0x2e5e0ca8d6704c9 0x210a6b3cb930731 0x297414c8c0f0a06))) (q (q (w 0x27c07f4a5d8ada 0x36ac39a4c0f812e 0x14c43f74dab8e72 0x14dc4014db18a5e) (w 0x21e29b80869b67 0x36d64008a490ff9 0x1fea6b3c2991acd 0x229a6dbc78702a2)) (q (w 0x32645658b6105aa 0xa642688b931086 0x21c3ff42d5968a 0x200c3f887f9131a) (w 0x1c72043c785100e 0x9fc422471d821a 0x9645644845810a 0x36cc3f84259841a)))) (q (q (q (w 0x36d43ff4ac99b62 0x4340938cb09b63 0x996105819704ca 0x32c6105810d1a2d) (w 0xf1a68bc2990731 0x33ba1e3c77710ae 0x259a677c00b000e 0x36ce22a8967905a)) (q (w 0x25626dac2991091 0x36e6085819708ce 0x290a1b7c34d06dd 0x66a6ddc025071e) (w 0x103c6a84dbd82e2 0x35460a88d5d0b2a 0x16526aec641161d 0x36fe08981510a5e))) (q (q (w 0x327a596cb2d09ad 0x12fc5964dc188c6 0x61421a8300965b 0x19ec2fd8901105a) (w 0x6442648c210d0a 0x370e0e58a9a886b 0x1ace29884550d65 0x331654d8cc51951)) (q (w 0x371654d81af13e1 0x371e3be84df0fd5 0x37263c284df0ff1 0x28da6e5c4550c91) (w 0x37363fe87f519ea 0x26724dfc497137d 0x1fcc3f787eb0a1e 0x125c35b499d8fda))))) (q (q (q (q (w 0x49c0a284489b9f 0x272c3ec45058a0a 0x236e05d88da9ba3 0x25ca0adc9a702b5) (w 0x3a407680bb19a2 0x306212eca7b04ba 0x11324d3c9730252 0x2e4447845098a12)) (q (w 0x196253dc03700ae 0x3525c8c0051282 0x3fc5a24dd3806e 0x259a6eac09303de) (w 0x8745244dd7843a 0x198c34187111132 0x248e12889229bb3 0x2740748a7b01d9))) (q (q (w 0x10602080da9bb7 0x37545a280bb19d6 0x36846ec4ddd83de 0x30d410e8daa9b43) (w 0x14c06d896d04a2 0x368405d80eb0066 0x30240764dd999aa 0x378604e8b911bbf)) (q (w 0x1efa6f1c093020d 0x8d40774de580a2 0x379e0948c0b03f2 0x8a2072c0e51a09) (w 0x8741154229843a 0x8b610e822c8457 0x2182113c21d044d 0x14ec5ff4861843a)))) (q (q (q (w 0x34162008d4c97ff 0x2f1a631c3ff18c5 0x43c0404bc7843a 0x11fe299847e8103) (w 0x348a68fc10d1a3d 0x11bc3064d238a76 0x31f62dc8c7c8c1b 0x21622f1c21d0bc5)) (q (w 0xb846584859898e 0x33360e78ccc9963 0x55a670c36119c1 0x874427415781e6) (w 0x353607b8d54909f 0x360a1dec2710779 0x9844a24d5581ea 0x10ee263843a928b))) (q (q (w 0x29da6c1c0991bc5 0x132c6a04a77843a 0x351e10e8d469a83 0x2e82501c0f51405) (w 0x14c433a4ba1843a 0x2df61068b7c8ceb 0xa4a050c5390141 0x130c6a7429384f2)) (q (w 0x265626389949a9f 0x37326c9c1eb1b25 0x16d45964dcd8a62 0xabe29782ae965b) (w 0x3920d4c21d0351 0x12ec40a40e580e6 0x348e10e8d22902b 0x28f263ec4bb18f9)))))) (q (q (q (q (q (w 0x8740304a3d87fe 0x179e15b85e680c3 0x2fda6a6c4271a99 0x14f421d4bf78a82) (w 0x33b62a08cec8877 0x19ba6a3cd2d1a8d 0x9844ca466f8b6e 0x379c06688f0932b)) (q (w 0x378e04e89b901d2 0x1eec3db893b1055 0x1ffc6e687ec9bcf 0x37a602980fc9b9b) (w 0x9b43d580a90f41 0x1f2c67a847e9bd7 0x90459e4ded8ffe 0x2cf6133826b161a))) (q (q (w 0x36c134816f0335 0x82c05e824519aa 0x844c94def840e 0x1446cf49938386) (w 0x36966d287349be3 0x97a0aec16902b9 0x624598425f840e 0x37ce26f86da9663)) (q (w 0x3784604820b183d 0x23c26fac09d01da 0x3b401b8c1f19a2 0x192a6fbc09d01d2) (w 0x136428d8519040a 0x8162a4854f09aa 0x1bea325c84b1a09 0x192c6104d199a32)))) (q (q (q (w 0x12140bc84388c97 0x159c4a541798822 0x37ee0c88d8e9bf3 0x206c4a681791059) (w 0x12fc24b8c7d0cf6 0x307e60f89a682f3 0x1b6a6fec71d1619 0x1b6436e845502f2)) (q (w 0x380622a81789bff 0x62437081fd1bfd 0x37fe59e8def04d2 0x37fa701c2431a6d) (w 0x81c1058e030aea 0x20926ffcb3d1bde 0x2096562854f062e 0x337c13e8191074a))) (q (q (w 0x380e40c88071002 0xe940c882831049 0x37fc40187fd04fa 0x7ec6f78ad11c06) (w 0x20642bb81fd167a 0x15d43e44825942e 0x1f2c0c8845502f2 0x1f443e787cd0f8e)) (q (w 0xee20bcc1fd104a 0x37fe2058825958a 0x112422381ef1075 0x2b4423d8dff065e) (w 0x107c59e820b1bde 0x285c2bb81790aea 0x20ee1978dfe82f3 0x34443bc4b3d942e))))) (q (q (q (q (w 0x1aac352821d0d4e 0xdac58381048d4b 0x34462038a2b0772 0x380e685821d0d79) (w 0x1f1c3e58e010f91 0x2c9466d4e058fa2 0x381e0bc826b161a 0x1dfa4bfc97f1681)) (q (w 0x2fc45244e0993be 0x37b45e386969c17 0x15e2706c7810fda 0xe946eb4e0f82f2) (w 0x3aa6ebc78719be 0xc1c5c88e1181aa 0x5a4183c49305ae 0x5ac1834e138336))) (q (q (w 0x12dc709826912ca 0x285c5688dff065e 0x2ca4083416b8416 0x36c05d849305b2) (w 0x66c6de816f02d2 0x292439c42d984d2 0x30d439a821d074a 0x335416c82511ac6)) (q (w 0x5e450b8e0f02d6 0x82c0fd8819083a 0x1dfa0b5ce07040e 0x20ca16cc77d1c02) (w 0xb64183c21d074a 0x20647028dd70a1e 0x38340fe80870322 0x32543bb42d99032)))) (q (q (q (w 0x1aac10e869b12cb 0x5ac2b982d88d37 0x5ae70381fb02f2 0xe9410e828312cd) (w 0x1f3440187830ffa 0x206470381fb02d6 0x2d120b5c17903fa 0xb6610580e903de)) (q (w 0x33c6d0cc9b1b41 0x37f40fd8b6705b2 0x375c06788809baf 0x37f45b3868705b2) (w 0x20ea16cc41f0af2 0x36c6c18ad100a6 0x81c50b80eb01d2 0x232a41dc26902de))) (q (q (w 0x380a465c50f074a 0x232c3c387df11be 0x7bc227827f0dc2 0x2b44076847b010a) (w 0x82c0fd80bb006e 0x7ec5b38da10ae6 0x232c50d88809197 0x15cc5b381fd1076)) (q (w 0x82c134819b05b2 0x20ee0bc816b1bfa 0x2924465c21d0d95 0x286c25f86dc9437) (w 0x22cc43d4a1b874a 0x1ffc3c284bf043a 0x87446748b39436 0x237e0c4878711be))))))) (q (q (q (q (q (q (w 0x11c46f88b30da5 0x196466a8a230226 0x7f413481891076 0x5e40b58dfd03f6) (w 0x2cf41288ad09077 0x37545a2805319d6 0x82c07580e903de 0x286c37048b3840e)) (q (w 0x12fc35e8d0a91bf 0x1e1c40087df043a 0x3b404288df100e 0x326a35ec0d5006e) (w 0x1af635e8dd90176 0x64410e84bf119d 0x237c02387871002 0x196466a8a230226))) (q (q (w 0x20ec4598d6f0d7a 0x82c0fd8b6703fa 0xb642b98dfd040e 0x1b7a16cc17902d6) (w 0x1f3440183a51bb2 0x7ec105820705b2 0x5e40b58b671bfa 0x1cd4183871e82d7)) (q (w 0x5e60fe8c3519d2 0x21407480bd1a6d 0x11fc34b86391a16 0x33a439a87230e3e) (w 0xb660fd82071866 0x99c12282411a6d 0x299422b857705b2 0x10241f180a085b3)))) (q (q (q (w 0x132c34b8d290652 0x1c7c0bc83a508fe 0x30cc67487350e46 0x9a40fd8207032a) (w 0x5ac16c8a6504ce 0xc1e01b80568143 0xca407680e919a2 0xf8c6858409010a)) (q (w 0x8e44b886ab0c82 0x3e422586528d7b 0xa4c15d82b30016 0x34a443f83291bfe) (w 0x87435e84cb0992 0x1c7c12d8c3519aa 0x1ce467587350e46 0xa4e135816d14ca))) (q (q (w 0x1c843d9833b0405 0xe1c01582ab05ca 0x16245878745070a 0x18f408485491346) (w 0x1ae41ac86970d4e 0x101c10e83b9105a 0x24c35283e30d96 0x80e1d2850f010a)) (q (w 0xe9410e8d5d12e1 0x2b4410187870fbe 0x1b8411c8ccd010a 0x26466880ec8407) (w 0x80c26586d085cb 0x37fc19486d303fa 0xb9414985db15a2 0x80e0b582d90142))))) (q (q (q (q (w 0x80c61985db0dbd 0x5ac532826b02da 0x232c41942038142 0x1392149c50f074a) (w 0x8744b386a588a6 0x1b841498787074a 0x7f40bc892302ea 0x37fc19486d08527)) (q (w 0x252441246bd95a2 0x248c694887f0652 0x35bc14984cb0d7a 0x30cc49186de8527) (w 0x7ec10382630526 0x2840b582d914ca 0x2c1c02b40a18406 0x28ac19483b906d6))) (q (q (w 0x25f41f78409080e 0xaec2b98a0e8407 0xa4e20584091bfe 0xec35ec36107c1) (w 0x33c1f480eb080e 0xf82390c71112de 0x33c412c0eb0076 0xee41b081091077)) (q (w 0xfa44b748b3880e 0xa4c19688b31197 0xb940b6820304b6 0x80e343826704d6) (w 0x5e426285731a4d 0x13ac15d8dfe8527 0x382c34d48cf8816 0xe94352854e8d37)))) (q (q (q (w 0x101a34dc69b0fa2 0x33c1f482bd0d7a 0x1a0c352c96f05fe 0x18b434d8de50f7e) (w 0x87441685b30d2e 0x233c19483170e42 0x2645b38dde8d37 0x1ef431686a491bf)) (q (w 0x1a6c2d986630c32 0x874194831703fa 0x352234dc8cf0e42 0xca446f869b0ae6) (w 0x9a411c8175119e 0x7ec1038293032a 0xb6405086870406 0x3402050c16b14ca))) (q (q (w 0x292466f416b8362 0x33e4419420392ce 0x99c0fd840b073a 0x19bc37e429383fa) (w 0x7ac0fe85750e0a 0x38c20342d9862e 0xb6414940e387e6 0x37b413481890e06)) (q (w 0x7ac0fe882d0d2e 0xa4e050826703f6 0xa4a16cc5751295 0xa4e05082d91702) (w 0x7ac38283a51491 0x7ec38186f50e02 0x2c3234dc0a104ce 0x5e2352c26b19b6)))))) (q (q (q (q (q (w 0x94435281fb0416 0x28414986c1049a 0x12fc37f41798d36 0x1cd20bcc0a102f2) (w 0x334a149c2430482 0x1a6e0bc8a650142 0x99c13482071959 0x28634d81790142)) (q (w 0x2c00680f91a71 0x1bc0bcc9f1000e 0x2df2037c16d0482 0x2c3434dc10d028a) (w 0x1a96050820d04d6 0x72c0eb860d0ab9 0x118c66241d7841a 0x1a6c35281d716fa))) (q (q (w 0x834681826b00de 0x5f416040a18142 0x1f520bec4550636 0x18361c38b0f050a) (w 0xc1e076830701d1 0x1fc46f283171a09 0x18341ce83a50816 0x21846ba87d68d4b)) (q (w 0x36344c683a50baa 0x17560f58add0306 0x91c12f8cdb04d5 0x95469b80a104ce) (w 0x28412f826704a6 0x6a41f184b28e43 0x18e432286b50a52 0x153c3ba8697114a)))) (q (q (q (w 0x1e0c134845502fa 0x87438787730f0a 0x2e4c61784b282fb 0x7bc18388a50a52) (w 0x5f43be8b4516ce 0x1e0464a877f0ef2 0x76410e89290eee 0x82c2b581fb03fa)) (q (w 0x5f6134841f04be 0x6a620385290965 0x237e45282b30ba1 0x22a2352c6a50da1) (w 0x264352810711be 0xfe45c88ddf010a 0x1ae431e85b30c5a 0xfb40cd856702fa))) (q (q (w 0x82c134856b0352 0x7f439080a104be 0x44c0f78d968d4b 0x2d1435286d291bf) (w 0x16cc45883f911be 0xfb42b3841f02fa 0x82c13481890352 0x7f439080a104be)) (q (w 0x22941ef8ba68d4b 0x237e1f883ed1152 0x1ae431e8a170baa 0xfb437a85b31162) (w 0x237c56e45d583fa 0x17545a28113030a 0x22c420f8a170d4a 0xfb42b3817d0b66))))) (q (q (q (q (w 0x9a42b581890352 0x28412f87210416 0x186443045d583fa 0x17543c187f711be) (w 0x159c0be85b31162 0x6a41f68a1703fa 0x1c8413481890ad6 0x34da0bec0a104be)) (q (w 0x5f412985d584aa 0x97c390820b1bf2 0xfe469b417d8142 0x299423082690352) (w 0x118453285d504be 0x5f6050825f02fa 0x94c654813d19dd 0x834681826b048e))) (q (q (w 0x286050825f02fa 0x49416f827304e9 0x5444ef8d4b090e 0x349a0bec21d092e) (w 0x116c28c817d0ada 0x19b4211845d08aa 0x259c41986811162 0x30d41d2821d10f6)) (q (w 0x1ce439a871f191e 0x81c0fd80a103b2 0xf7c07186ca84eb 0x102c5d38dfe8847) (w 0x31ec3ba84230bab 0x8743bf8a170ef2 0x15b410e87810ade 0x2282211c21d0f0e)))) (q (q (q (w 0x146422e845b063a 0x11fc102866f0a36 0x1c3c3c08c950efe 0x1e143c3877b0ee6) (w 0x20b434b867b0eee 0x116c28c817c8d4b 0x268c66f845d08aa 0x1a5c33d89671066)) (q (w 0x22c453389af105a 0x25261d287218b66 0x1fc424b86051a95 0x5442ca8949100e) (w 0x299c4d7882d0cf6 0x1fac1d28db28c0b 0x31f2302c6050ff2 0x1f3c3e387c9092e))) (q (q (w 0x20b433d86050fa2 0x25262108c608c0b 0x125c6a5869510d6 0x114c5c3844e9437) (w 0x1ae431e83a512ce 0x1c141ae80850fa2 0x1a9c33d85df1436 0x10a453389af105a)) (q (w 0x5442ca80f10226 0x2df46a8880696fb 0x2cb418e861e96fb 0x146422e845b0206) (w 0xe9423f89670a36 0x1f2439587a70fc6 0x18145be87f90ff6 0x20b434b867b03b2)))))))) (q (q (q (q (q (q (w 0x10cc155828a8c0b 0x4dc08183870c36 0x146c0428051009a 0xd74430859512ce) (w 0x1fd46c783a508fe 0x1f2c39787e50dfe 0x1a9430287ff1002 0x177c34b863d1162)) (q (w 0x4de41686b90b66 0x4da145c31b1a09 0x57c0b784230ada 0x15c40c484ed04ea) (w 0x289c134826703f6 0x285c2ea42ab8142 0xf7c0718da68847 0x17562b6856f0846))) (q (q (w 0x37c4302c31b109d 0x1f242ea86a59b3e 0x17562b688cd11c6 0x108c1ef80e30dc1) (w 0x1fe4352856d0ade 0x233447185d50a66 0x36940b78dad0ada 0x6241038a270556)) (q (w 0x28413382690ae2 0x17562b6894a8557 0x7e2155c0a10556 0x32b2352c50b0e5a) (w 0x11c35281ed01da 0x18f4458811310c2 0x1ae42d985950a1a 0x87426281511066)))) (q (q (q (w 0x1c7c61a8d27074a 0x65439a8da519d6 0x9a40fd82070312 0xaac2b6857104ce) (w 0x3442155c0a1144e 0x24a44e582e507c6 0x19ec33e882d11aa 0x1e1c3bf849718fa)) (q (w 0xe9410242e58472 0x1cac3d3867b0d2e 0x87426f882d0ff6 0xf1c6e3845505ca) (w 0x5b4086825b0312 0x2a7c0ce8dc9036a 0x2841318571027a 0x2a7c28282ab0472))) (q (q (w 0x1fd2102c0a1027a 0x814172c78109be 0x8e409e8a9f033a 0x2c3405082ab0ae2) (w 0x2a7a102c2ab04c6 0x215c1e3c13d0a0a 0x36941268da68a0b 0x5b410285050d4b)) (q (w 0x192a102c0a10556 0x1dd422a80510636 0x1ddc3c287810efa 0x192e3a287a08a0b) (w 0x816050856d0409 0x82c396cbe51869 0x814135857113ee 0x4da3a2c0a10556))))) (q (q (q (q (w 0x57c0fd84ed043a 0x15c43a2820b04ea 0x4de102826b0142 0x19c4b381390355) (w 0x8ac0af83a50a36 0x363c1728c8f08fe 0x1ffc40087cb0fca 0x1a5c44a81370322)) (q (w 0x1d1410e882d14ce 0x27dc11c84ed03b2 0x9ac2b8820b03f6 0x19e05082ab040a) (w 0x19c6d282511b4d 0x814135820b13ee 0x1754050856d0556 0x93436540678142))) (q (q (w 0xaac135816d186a 0x2840338a650ae2 0xb0c313854e826f 0x15bc436877908a6) (w 0xc5c194877500a2 0x30d464a8175119e 0x4dc0fd820704c6 0x1ddc47187850efe)) (q (w 0x29942b8856d0556 0x1b6a09bc0a100ce 0x2e940a88d27049a 0x62410e82390bbe) (w 0x5b4352826b02da 0x29942b682ab04d6 0x4e609b80a100ce 0x285c64e84b51285)))) (q (q (q (w 0x19c53280a10ada 0x6ae155813904c6 0x2c00680f910a9 0x1f22006cceb000e) (w 0xe943694205874a 0x21b4370845312ce 0x37fc194800d1246 0x15b453281ab16c6)) (q (w 0x4dc10e80a100ce 0x3609c820703f6 0x346d289231b4d 0x19c5328139040e) (w 0x105c1ed8d26801b 0xefc507892502da 0x21fc1948409158a 0x13146968d4916c6))) (q (q (w 0x19c2b68a65001a 0x2842b280a10556 0x1fb426387ba801b 0x19a463e4067901a) (w 0x1f343e38411092e 0xa0a050c3a50fa2 0x1f1a09bc9670406 0x90c58c4139874a)) (q (w 0x250a0d5c73d0482 0x15dc56842039976 0x9d650b800d0cc2 0x99c0098def03d5) (w 0x9d60068275048a 0x1cf2141c1371b61 0x330a13ac00d04ea 0x1cf20d5ca650356)))))) (q (q (q (q (q (w 0x3413a81ab08ae 0xaae25d8db284eb 0x8e44e58c9309a5 0x1a7c13488d50d02) (w 0x21d42a781890d32 0x317a172c455092e 0x31cc4df831711c2 0x1bfc382845518fa)) (q (w 0x6244ce84b583d6 0x1a9c33d82670472 0x1b8416c81eb105a 0x175613a8ac91bee) (w 0x41c50a8431080d 0x344066839d15a2 0x8cc07482830336 0x2b2416c8b91013a))) (q (q (w 0x70422c443183f6 0x1cbc3d48dcd0fda 0x35dc2c3866f093a 0x57c28786ab0a96) (w 0xd640cd87050e02 0xc5c1f1857718ee 0x25dc1ce840b080e 0x299c14186970d4e)) (q (w 0x2b2421881eb105a 0x7ec0c4827505b2 0x10c62ea86e10416 0x4d401881c502ad) (w 0x120c24285890a96 0x253446a88210872 0x19ec33e867f1036 0x125c208850f09aa)))) (q (q (q (w 0x1d2c3a8874d08aa 0x1d3c3a487530eaa 0x2d6c13e41579592 0x102c20383f307de) (w 0x20c6344459942a 0x36ac0b4827d02d6 0x11641ce83ab075e 0x81c1058def03d6)) (q (w 0x10c4122826703f6 0x86c13a818902ae 0x8cc0f5415785b2 0x1624353882d02d7) (w 0x1ce46938ce9092e 0x8e4121820b191e 0x9d44fb826904d6 0x15d40ab8ac905b2))) (q (q (w 0xb660c887ec82af 0x27ea0abc57102ad 0x323c674854b08aa 0x4f466244319592) (w 0x4346e1449d9952 0x55c1358267093a 0x116425a86d88bab 0x20b4141867b073a)) (q (w 0x9d439e8de11252 0x7ec56481570c46 0x21c2ea81890416 0x8cc494408782ae) (w 0x121c16f861e896b 0x134c1d481510206 0x26fc3fb87830d2a 0xd7c213850f0a36))))) (q (q (q (q (w 0x126408b88a08c4f 0x10441d484850872 0x20143fd8db70a26 0x152c213835f0c4e) (w 0x45e22a880f1022 0xe9c0d08d7b1731 0x37343c0854b0822 0x1ea44008cf50fea)) (q (w 0x1b6408b87fd0e5e 0xe74218815f08b2 0x1a5c4d789770cba 0x299c35c82830cf6) (w 0x9d439e84b5105a 0x7ec56481570c46 0x45e2ea820b040e 0x45c39a8b090dc1))) (q (q (w 0x1754103820b010e 0x55c6fb8928810f 0xfdc12d411784ea 0x102c204816d105e) (w 0x624639831704ce 0xd7c0868dc486bf 0x1154133826b02da 0x4c311882d0cf6)) (q (w 0x21c0ab8275022e 0x286c11e8ba4822f 0x13b40c4801302a2 0x1a9c135821d0e4e) (w 0x177c41686810cda 0x1df43f5821d10f6 0x55c31181170fe6 0x15145974117810e)))) (q (q (q (w 0x17560a88ba486bf 0x99c11c86278e7a 0xd7c26a86850cc3 0x62424b85310efa) (w 0xd7c33086b086bf 0x14c43f5877d0312 0x45c29887f304d6 0x198208bc1570c46)) (q (w 0x8742ef87f50312 0x188c3f685310f02 0x45e0ab811704d6 0x11541558c3b09b1) (w 0x5f21afc82d0cf6 0x286c1d483a70202 0x1fcc3be87eb0e42 0x26bc1af87270fc2))) (q (q (w 0x299c2fd867b0d4e 0x1cf425a85df105a 0x55c311827503b2 0x6240fd808709da) (w 0x1ac1164101822e 0x16142b787d50166 0x1542035c7a50e4e 0x1704035858717e2)) (q (w 0x121c088802d0caa 0x19144a688211732 0x1a5422e867b0cfe 0x21840c080150bca) (w 0x1c9c27685fb0b9e 0x21ac0a887e10f4a 0xac23d092e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,74961296891865898507026479),(7,1053922586415644778),(9,6308741166),(10,11955105370083898644414886472190824635931015336259686129262484335538602031),(11,55501881161928667857851224503502848072),(12,117660227911766),(20,119309226336310),(26,8117486230121823314068),(32,56826155128963164183609483),(37,16309092398),(39,819742003734659211),(48,11585037196439035723823),(51,131956832059503),(54,7545972485668620737230982064013362),(55,76171513983568989845381297),(56,12953452605),(63,1116998822675218600),(64,869294244556415123),(67,41875712504042078808148152644327702622),(80,343044839668662548627110787678300207972394),(82,117659959279767),(84,12618090910408166268998),(87,981904030141407378),(89,122407096840672632358789126),(90,1121529913448792245),(96,7896048723000072126550),(105,837756402579759239),(107,981886983952621703),(109,6936786505969716838540),(113,117110606110860),(114,10403111055),(124,91819019944070),(125,98967926169768),(126,98416089710726),(127,124804368777350),(128,23021416407076295587387329268404651040055820689502),(129,14905419600110310195234),(130,92918531571846),(131,95117554827398),(132,99515601338502),(136,194621209362531),(139,343045836792533033898283981842658920177758),(145,316947410474810426097557692478),(146,50184320141681686332046676450519367720),(149,100066833784966),(150,1572959),(151,1745107),(153,623997044361407791259610415304),(155,23021416409797887839772881932641884934977096237112),(156,1035945570160394329),(164,94906986144187786790887450),(171,5111781310923742043900258867478622),(172,2150098843603310626698781677142022),(173,102266125508767),(174,128654740119690),(177,103367400792108542938767439),(179,128452353101016640017219596),(181,14429921343),(187,71333560143779537324466315),(188,9187347844052834156712),(191,111829992263927382047080498),(199,20771641895413477735140884063891873826),(207,11585118260682304167978),(212,76473708765677923958423729),(213,8892199938872943820846),(219,851282596369686674),(220,1089973376620331187),(221,56826413423925238221193362),(222,1089973376486105234),(225,118211594018951),(230,134702188298408),(234,8117522242974917017740),(235,9187564022333110149301),(239,1085496718383546573),(240,136905641132217),(245,1294399),(254,136355683942519),(255,113259832270986),(257,623996742093032377854448730280),(258,1053959968669909081),(263,1121523865061089449),(270,516155),(271,1085481323139948679),(273,7895922622210169888854),(275,1414163272303001642),(276,1414163272303001626),(277,1414163272302936090),(278,1414162721943142426),(281,118209916428351),(285,1085497268072161446),(292,6899906541816393212043),(299,1135012671898730652),(300,75264524637588223847489704),(302,8965946382770263793802),(303,139101174423733),(306,8929309626192165789865),(314,76171477184658633355427934),(321,23021416409799551443590724717382225411979642126392),(324,121510733488328),(325,12322934004626561294350),(326,127008760471591),(329,9150454359204419666040),(341,2596448046424401983006437336924216),(342,76473745663680668939780273),(343,549957784193497929607120731413282958934050),(346,8597218685024632193230),(351,16711811273),(352,8356830638134012355363544593268816),(354,16980312264),(355,1139543212648169648),(356,262466865186225991416331452422),(360,986403780873633931),(362,5030636817228700979763500968902807),(364,1080990361251618863),(368,139104932995265),(370,262719257446497870061138661117230351843384),(378,1121502422302629942),(381,1121528814138884313),(387,113260369199238),(396,4746653366473757432139193024839814),(403,1121528814205788361),(409,2028466291749516060052333485178886),(412,16711885004),(415,626472924366146514227314466984),(416,15053056621789152174098),(420,1121529914053157077),(421,1053968769527734371),(423,9150670557827942711496),(425,995415378779332754),(429,1040455771153162409),(430,130872086713497819736834095),(439,614091710584567812377789718711),(444,299616552599009877521965965362),(447,747749033136291575730863915022),(463,122408203798455938494070850),(465,316948317316753594907674402878),(470,136903762043084),(473,1121523315976560841),(478,247616723276773655335487995922),(479,1085489020795486384),(480,7896075755594160406614),(483,8966158057451919122601),(484,503678053003407286058384147794367854493723),(487,471006295509478211812182361387403978334234),(492,14630510679),(493,103916131229862),(495,14228791503),(510,869298644146520118),(521,194620672491619),(522,194621209395299),(523,136355079839911),(525,15705358563),(526,16242229475),(527,16242262243),(529,9150639022733872726223),(530,2535600817311215543840439949131810),(536,4192883143160590263317100614335748457022562360),(538,21269940102366528084781210146603130894),(539,287236849790274271574143680582),(541,108202698242195238399959087),(544,76171514199766513923891408),(555,132504104689837),(556,133055404236957),(559,152463948567078497995445275019153089290274),(560,139104395731117),(568,1085495617529675945),(575,13872528070710125060152),(590,73148498426729669506531505),(594,102815008792718),(595,9187573052624927908041),(601,1139544860908814513),(602,118209983750207),(603,1135039063399211201),(615,119861331779735),(616,1044962122311327951),(623,316948317316762585062955171887),(642,41210936217154371664440373595106312239),(644,73450803871286449283686566),(650,8486479672687237652682),(654,16712081628),(655,1139547611231748280),(660,1117027414004408500),(662,38690090862203210962714679),(675,517290344804090521445893640713561082110000),(704,972895730972352647),(705,109411771653779054783848495),(709,4237315833064222388369022851401518292576829506),(713,139104396050625),(714,2596440616365613470547852388548646),(715,1139547611097039006),(729,15643415500136571977790),(733,14351864145614343323654),(734,8486466158039661658246),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,100615985512595),(740,132505044336838),(741,9187577558973267247304),(742,2810167),(743,3547451),(744,113812742332555),(745,70730204160228680669446282),(746,8782738975628045326493972966015023),(748,284758853980834210783664201807),(749,106115221594269),(750,14794739135668052885538),(751,15938563405315924803646),(752,7464243682763584366514178506907696),(753,32340979549718945017839630),(755,1135044011537080521),(756,3350823),(757,2596440618179777179421165010698302),(758,111829918476953285426864178),(759,1121528814004134022),(760,98416962224275),(763,11179303434298860486718),(765,3547439),(766,968374535870169230),(767,886400735683257500131486654502),(768,15680227917992938782762),(770,309519165923708230582187450382),(773,3547447),(774,56829162313791518134114214813972946966),(775,1117024661936767158),(778,87421510336535),(779,3350845),(780,1089984367172116495),(781,3318087),(782,8929206035155875651785),(783,14942313105852063088706),(784,15052993570294320398402),(785,131957100691567),(786,103669742742809814099181590),(787,71948238255662097703650354831336890416),(790,3481935),(791,3514703),(793,15680227917992938979370),(794,133056343490679),(795,129203220439095),(796,3383639),(798,3449175),(800,3514711),(801,103669447594900236162875406),(802,3383643),(803,3416411),(804,309520677302469803284835729470),(805,12618536781615085412374),(806,3514715),(807,86871217619078),(808,316948317427443049505212481562),(809,1035908187906162790),(812,100616455315603),(813,4908912642396202648349303235002568),(814,3449191),(815,1121515066820534441),(817,1089951383434608754),(818,8633913996085943459883),(819,132506722099376),(821,32644945066125572801159182),(822,3481963),(823,309520677302469797786337919024),(825,7121294492848293650486),(826,2596448044006218302380552472690726),(827,972895727079514247),(828,1080944184179867760),(832,3481969),(833,1116972981198831736),(835,120408805466259),(836,160632553325371316884425004354507932778534),(837,3449203),(842,13577348635934796931113),(845,76171514204247570341306537),(846,118209782210714),(849,13577668395906722750544),(852,1089999768255258822),(853,309521584070634995852744572988),(857,21270102383928393957570216545164329007),(858,3383667),(859,2596457949944826978045973163114558),(860,15495841547546895564862),(861,16711868624),(862,8117553800061904306330),(863,100949254004974105169363023),(866,85771705991302),(883,16980582607),(899,9150639029324163661929),(900,118761685434451),(902,12550848575),(904,837749804301860922),(906,8043744266731232739423),(907,2842959),(909,927821796849270862),(910,8929264565456276480169),(911,963869287847886934),(913,981883686357368922),(914,126457998663827),(916,1802321),(918,7121294495048122302522),(920,1085489020191482032),(922,1116991675178483832),(923,623996742093032377856596467912),(924,1135006073687965820),(926,12483018798),(1028,1094495120404390089),(1029,12885827633),(1031,13208400242012188368963),(1032,13208400242012188368931),(1033,14832836817),(1034,13208413754460270772294),(1035,623996742093032377856596476104),(1036,16108011631),(1037,3383655),(1038,235225534455054903770786086934),(1039,2941231),(1040,3449209),(1041,309521584070648513799190675530),(1042,8117553796209989337227),(1043,1040450275608092807),(1044,3383599),(1045,13872496542763753201752),(1046,15237587130514961842238),(1047,14564384972),(1048,13577366650333239566384),(1049,2596448046424512694996076985827384),(1050,7121294495598012334134),(1051,36574286196931022469922886),(1052,3481959),(1053,990912328638914699),(1054,113945612425732785607065638),(1055,8486326530505945825414),(1056,3088695),(1057,9150666051479267770566),(1058,118203070603287),(1059,119311240405195),(1060,977397681265098894),(1061,3023183),(1062,747749032988717620942231429162),(1063,309519165923712734181814820878),(1064,15790989452726248390718),(1065,136903694680181),(1066,8523413693231168536710),(1067,136354878636151),(1068,108202661326189092844003375),(1069,9150620988537844391975),(1070,136353804632183),(1071,136354878374007),(1072,11142315338119512449038),(1073,91280762281329144088625166),(1074,1704029),(1075,936862535705477259),(1076,1135043461982617785),(1077,14020088512500382261301),(1078,132506721984685),(1079,118211527385238),(1080,2596440617272824533274312479211590),(1081,174245343505418382651098561784156973891632),(1083,837771247731761298),(1084,8966158069548157419667),(1085,128150749096656005726191675),(1086,968389382498336903),(1087,16175005903),(1088,963850593868234838),(1089,76171514204262965718819000),(1090,12359895055016271790142),(1091,16175005897),(1092,2744623),(1093,3449143),(1094,119861130018911),(1095,102266796490815),(1096,2596440616365613470552250971996182),(1097,1139516819134120076),(1098,3416379),(1099,1135026967227105375),(1100,1134987379708313724),(1101,105562915291270),(1102,9298028310144627409052),(1103,106115422945461),(1105,121510733422799),(1106,16980312271),(1107,1040449725382910154),(1108,16980353224),(1109,1035928531555762310),(1110,136903963386063),(1111,16711909583),(1112,3481903),(1113,5030582341519484563643810884763782),(1114,1121528813870096557),(1115,1035928530280669318),(1116,116562259869774),(1117,117661569892447),(1118,1053963823470960778),(1119,12952510513),(1120,12953518129),(1121,131955220668523),(1122,3383607),(1123,111829918476951087208980562),(1124,3088727),(1125,132505984000209),(1128,2810191),(1129,8671005660219421343883),(1130,3416445),(1131,1121530459983323305),(1132,121510733381832),(1133,113810125070475),(1134,113812004135051),(1135,1139539363417940172),(1138,131955221053551),(1139,126457662529583),(1140,131955221332079),(1141,986407080079573139),(1142,864778549428609102),(1143,824246153319178382),(1144,824241204979908742),(1145,12886392895),(1146,864793943463911558),(1147,119860593131615),(1148,133055269830775),(1149,108505446021268330797907990),(1150,9298262516566905512115),(1151,120410952949907),(1152,3383631),(1153,1135043461982658745),(1154,138549069357177),(1155,132505916866772),(1156,136352327803005),(1157,1139547611097399480),(1158,127243796441494256620191782),(1159,1135022013384884302),(1160,1139547611231748312),(1161,136352327802993),(1162,16175038669),(1163,981871587366658123),(1164,1139527267380625520),(1165,9187528005075795230806),(1166,2941271),(1167,100066833784975),(1168,126456051982423),(1169,132504104575133),(1170,954877484105007302),(1171,1049465171377447046),(1172,12483543103),(1173,131957100101743),(1174,126457662914671),(1175,8486484121853924925523),(1176,8929260079443331440723),(1177,105565666336851),(1178,113262583472175),(1179,13825998959),(1180,886401642488316187993707167782),(1181,9298248997517256466510),(1182,1053929181941653603),(1183,1089999763288154211),(1184,126455112851590),(1186,38689426680315922522431502),(1187,133056343752823),(1188,34458149440692921592774690),(1189,16108044399),(1190,3383659),(1191,121510599155912),(1192,2535600816102068336287974356025400),(1193,1040445877024710791),(1194,136351858475181),(1195,109714741005477705530802224),(1196,9298244509318241452204),(1197,76171219020309195453202601),(1198,105565532856492),(1199,8486484158686758821927),(1200,112132592644706963880214608),(1201,8560329705972183736487),(1202,1117010367815032890),(1203,2596448046424291307045594706985016),(1204,299615645609533294565730410518),(1205,14056963983500848717912),(1206,131955220668463),(1207,16174973137),(1208,129359785610246975551946814),(1209,828762946549137542),(1210,1135043456143368307),(1211,3416435),(1212,3088755),(1213,113262582947855),(1214,120407194837134),(1215,309521584070648513798452412464),(1216,936862532081139847),(1217,968389382498779286),(1218,111830250545372059864285234),(1219,38386042693122816755359914631568482326),(1220,69521315265629591570571398),(1221,136904030412957),(1222,1117021362931564587),(1223,767558491468922935149192405014),(1224,132505379938511),(1225,73148055835457595490033799),(1226,2089320948200596116642836349575182),(1227,886400735498758529246915125295),(1228,113810125013127),(1229,136904768684149),(1231,136352327213111),(1232,930969599633477187580793126968),(1233,13872528070710259392600),(1234,111829992263922432835280951),(1235,8523224525001234464906),(1236,1121517817613115478),(1237,11585073225236054728730),(1238,136351656935543),(1239,3416427),(1240,118761685925911),(1241,1035947225669755014),(1242,1085481323139809415),(1243,1085497268072218825),(1244,118210050646163),(1245,127006881923177),(1246,750227330918927611300604690479),(1248,14698610895),(1249,132505916866767),(1250,1121523863517593781),(1251,136903560650838),(1252,113643491664804369251631160),(1253,14020088508102268911676),(1254,1085497266528559277),(1255,74962293182699961126068424),(1256,112132592680740159482429496),(1257,14765711564),(1258,8486470663288824971398),(1259,131954280636463),(1260,1099011915177935026),(1261,1085485721589465289),(1262,13893214406),(1263,13577366650333239574576),(1264,118211393167510),(1265,7969961801183921356935),(1266,13960315080),(1267,1040449725315760270),(1268,995413729243439254),(1269,864793390217551915),(1270,14430109900),(1271,9298280542513307254996),(1272,98968060395688),(1273,136352328261805),(1274,118211191816342),(1275,12953493680),(1276,16107708597),(1277,1035926881885814886),(1278,995415378242412639),(1279,14832853192),(1280,869296994879168658),(1281,2028404386284037923462673126735878),(1282,136355885326525),(1283,1117012568180719711),(1284,972895730300870791),(1285,8043708237934213775455),(1286,1116998823077920948),(1287,9298244509318241820880),(1288,981897980679020598),(1289,1094477526070509718),(1290,1769677),(1291,16644751565),(1292,119861130412127),(1293,34714767716475112885402438281566097306805923577890),(1294,87421711663243),(1295,136905573728361),(1296,1121528813870317752),(1297,10671513742),(1298,7896134285344537362527),(1300,12953518253),(1301,1802441),(1302,1053959974374162527),(1303,117661569376302),(1304,1080981572138434655),(1305,117661569876063),(1306,1058460275534053515),(1307,111829992268435379989569586),(1308,1121528814205796553),(1309,119861129502766),(1310,12765628834750780792858),(1311,1080983771698561119),(1312,963886330949066886),(1313,977398780709625990),(1314,113810125013131),(1315,136905573990569),(1316,309521584070634995852476137528),(1317,2596440616365613605679483058634778),(1318,114852675792886373922201692),(1319,127007620407462),(1320,1135037413930541228),(1321,73752592532275843088703636),(1322,1085497268139204777),(1323,13356005721448725102666),(1324,1121528813870252208),(1325,8670987647470515396778),(1326,614091710584567811828033904790),(1327,114363102093451),(1328,126455716831366),(1329,139101174431901),(1330,132504104657065),(1331,15348267594957219151934),(1332,15200693646216236204092),(1333,76171514204260216671379655),(1334,14765719633),(1335,932332544376094859),(1336,9187577559523492823249),(1337,972895731106373779),(1338,12482764855),(1339,316948317427443048954852622362),(1340,316949224121807775320701853746),(1341,69823399006940483973931142),(1342,16980582608),(1343,111228886720091576758796392),(1344,118761685926023),(1345,114363102478471),(1346,12953452601),(1347,128106058088617),(1348,132505044336775),(1349,1135028616763613340),(1350,109412078436487),(1351,130870573684138420438614038),(1352,8486475169637500305608),(1353,118211594469465),(1354,8486466158589753508040),(1355,9187577558973267239112),(1356,136903963369680),(1357,1035929081647349928),(1358,15906504909),(1360,1121523315976634537),(1361,1044962122311065769),(1362,1094493471136735379),(1363,8560329705974331457736),(1364,74962330121231253187920070),(1365,1040455772629557383),(1366,1121530463808970968),(1367,14497251535),(1368,12953550905),(1369,12952477745),(1370,8671005660219488985293),(1371,1769565),(1372,10671472663),(1373,1802329),(1374,9298244509318241714379),(1375,9187514494833246453960),(1376,8486470664938361307336),(1377,111228886940776205038501992),(1378,1745104),(1379,837771247530205330),(1380,136355684073591),(1381,1040450275608510671),(1382,1121528814205984976),(1383,1058460275534569670),(1384,138553096478876),(1385,10671538315),(1386,73753441132041179422449815),(1387,76171514199766512648708300),(1388,1094493471136465043),(1389,1121530462130938039),(1390,113260301246479),(1391,16175038679),(1392,8486488679886492393677),(1393,8929260079450714431671),(1394,8117436689975294009492),(1395,130870573684138970530070550),(1396,8117486213078185050250),(1397,76473708761179823231574216),(1398,10671472667),(1399,10670530575),(1400,70730683825120790760251596),(1401,8634058125577939419334),(1402,8620620839985193217753103737831494),(1403,9298244509318241714380),(1404,16175038671),(1405,76171181924159614625349788),(1406,10671570967),(1407,977398780709626015),(1408,828762948696940713),(1409,9187573055923462799573),(1410,1094492920239800467),(1411,990879339733221515),(1413,69521130771167260804972683),(1414,131954348851368),(1415,12618090910408166268950),(1416,1040449725516931207),(1417,579425459663930110651060027592),(1418,13614273655877214765116),(1419,981886983818403975),(1421,127558852591655),(1422,127000640020519),(1423,16617195862012337906097615151594356742),(1424,869298094457921712),(1425,968389379277111431),(1426,16107610289),(1427,8080601732130087682126),(1428,113811735699591),(1429,12953518141),(1430,500916415749506919409726149589796422803490),(1432,139101174210609),(1433,8929206035155875692742),(1434,1085494518957662409),(1435,623997043402050974995499638963),(1436,70730204196260227071967433),(1437,6937411064062484277705970576605191),(1438,1117024663346200776),(1439,222108463186019),(1440,114852565094406983399596124),(1441,120409073901718),(1442,9150666051479267508390),(1443,1040450275608019079),(1444,968390481809039495),(1445,9335137988668561154249),(1446,842273746773524627),(1447,16175038676),(1448,14295236654),(1449,76171219020326789786992841),(1450,1035934029516808294),(1451,136902151110825),(1452,73148055839996933675032777),(1453,1089990971021205705),(1454,1121502422705299632),(1455,1044962122311057576),(1456,8929264583050610270409),(1457,1135039612953878729),(1458,8929061901822569136274),(1459,8929264565456209174663),(1460,136905572950073),(1461,1040450275608289415),(1462,8560329705974532849870),(1463,9298280542513307295960),(1464,76171514204273961841959128),(1465,9298280542513911234761),(1466,8634058129426297249993),(1467,4237315833064323812798556827553779309965803554),(1468,1135041812513890484),(1469,1139547610493149365),(1471,108207457569732895869288486),(1473,9335174030111171870889),(1474,121510196502728),(1476,1121530463137759433),(1477,544759813907237043329574289551),(1478,1089990971155439762),(1479,1040450275608486035),(1480,1035928530884747411),(1481,9150666051479267909830),(1482,100067437764751),(1483,1085495066498629805),(1484,13355929156955920621615),(1485,14765686991),(1486,16980246728),(1487,1053929182612824173),(1488,316948317427443049505212416026),(1489,134705007132872),(1492,16980336848),(1493,128106058154153),(1494,8892375600151817486536),(1495,136903761993935),(1496,139104395944143),(1497,1121523865061171369),(1498,1117024664621359281),(1499,2089335797133173826439968242941962),(1500,1121530463808970936),(1501,6715331001493094449206),(1502,111829992268435379385229367),(1503,87421510344839),(1504,968387729405624455),(1505,2535600816102142132265419658395682),(1506,14832697501),(1507,124826313759667769133744187),(1508,819754099772031030),(1509,111830250545372059864416338),(1510,1085481323207401670),(1511,972895730300936330),(1512,56826413423925238221193367),(1513,130870278536229392593797134),(1514,98416425255046),(1515,120407194714251),(1516,7933045820878834753671),(1517,18777373889419200718953646369133625378),(1518,1040455772025569414),(1519,316947410733078338533331492890),(1520,118208171458695),(1521,968391031765778567),(1522,869298644414996538),(1523,1040450824827379878),(1524,1040455773166624934),(1525,127007620407335),(1526,8523413693780991590534),(1527,73148498426729117535846534),(1528,761945),(1529,2393596706639118028016075976294470),(1530,1121515618052587615),(1531,111829918476942290041921591),(1532,41875732786451682312181585703694098631),(1533,15385116046009188368434),(1534,16174932144),(1535,11437499272096421175334),(1536,977399330801049742),(1537,1085473625619234989),(1538,1044962121573064870),(1539,134706416558269),(1540,73148498426729117535846543),(1541,127008760782983),(1542,995413729444282515),(1543,1022435325195247754),(1544,824246153117778006),(1545,117659959222411),(1546,6752224487990373728342),(1547,309521584070567438007828676663),(1548,828762947891486858),(1549,9298244509316563935374),(1550,1121528813870399654),(1551,1040432681274564746),(1552,13577380161131920351280),(1553,132504104452159),(1554,8043744287073070301279),(1555,120411087569096),(1556,1022436975872401546),(1557,102815008792726),(1558,9298249004114326233178),(1560,111225787599531549741875280),(1561,1089970077414260850),(1562,837768498281513018),(1563,6863008530825745580095),(1564,104878373558647647747260430),(1565,729169),(1566,1089992620489990290),(1567,133055739748507),(1568,98967590600862),(1569,127558852501670),(1570,105565197271208),(1571,132506722140336),(1572,886400735498758529248056172582),(1573,109411845440759198718222378),(1574,1035945574924935239),(1575,1094503917638443174),(1576,127008760193063),(1577,601703846640862854327546560650),(1578,118209782210702),(1579,7600774715381549973638),(1580,819742553758810166),(1581,8855491110951476633678),(1582,121510397911126),(1583,36574286196931022201487422),(1585,12322906976431257542726),(1586,55500015417953798553689371923616022542),(1587,118208171581587),(1588,112712559599764),(1589,9187532497135450030186),(1590,6899798441130074390662),(1591,1062978720112394410),(1592,968389932053233811),(1593,111225898279992691584794671),(1594,8486321992267675230262),(1595,1135026967362044060),(1596,6936818046562083356826),(1598,13577348635934797389872),(1599,113260906012810),(1600,1139516821147680944),(1601,1121528814205984944),(1602,16712081609),(1603,134704805904540),(1604,1117024664621359272),(1605,131957033476281),(1606,70428415458710739180142726),(1607,1080962878159519856),(1608,8892398125847945208020),(1610,1116994968142667834),(1611,1117010367546597430),(1612,1117024664621293736),(1615,1121523865061171383),(1616,106115490046133),(1617,131955691233486),(1618,986380138286637190),(1619,9298212923638247186507),(1620,8929061902373466046630),(1621,869298643206914205),(1623,15771877490),(1624,9187568552321285021865),(1625,9298280541963685331113),(1626,8892199938323725557814),(1627,954878031847325864),(1628,121510733488343),(1630,16711811276),(1631,111829992268435379385491543),(1632,121510599254173),(1634,73148498426729669506531496),(1635,599232499222458924788975296680),(1636,136902151168176),(1637,9298194954321929101383),(1639,69521204589668203077222534),(1640,101167351849095),(1641,106115557032094),(1642,100615985537171),(1643,1094475325906346131),(1644,109412398870109605912657962),(1646,12886163606),(1647,9298276032309361516649),(1648,131955691249870),(1649,9298217480572309700764),(1650,7121276479000345411742),(1651,111225898316026437949841456),(1652,76171477310752275358351477),(1653,124806650757288),(1654,111829881506892948957519927),(1655,98967590600871),(1656,810742502202335366),(1657,1135041812513841332),(1658,9298249016208954138736),(1659,9150675031733708955702),(1661,5111783788315420822729688700616904),(1662,930969599633477189230731780152),(1663,1094495120471548039),(1664,7121285483450149871763),(1665,136902151209143),(1666,12322888959833724805134),(1667,711651764051501194),(1668,9187455916698049331334),(1669,12618117945200271351830),(1670,9298262511619103187123),(1671,968375087236792467),(1672,614084758301595080260999856262),(1673,8523238036351483216022),(1674,69823804974949733793865862),(1675,1040450275608486038),(1676,1035941174596788295),(1677,10604134506),(1678,9298280542513306992820),(1679,9298280542513239957673),(1680,16711803037),(1681,11437499272096421175318),(1682,75264635255001721230229672),(1683,1053941280395296874),(1684,927840490828922958),(1685,8486430115490425069607),(1686,128658296397871),(1687,9187564043226314096808),(1688,102266795712559),(1689,136905372475561),(1690,139102718132424),(1691,98967590600860),(1692,1121502422369714342),(1693,113260301639771),(1694,1121523315305357481),(1695,1117021357562339383),(1696,1906744597028558015456429025345550),(1697,133055269232695),(1698,8634112112688173015079),(1699,747786514375139103323181146126),(1700,128656685785135),(1701,109412398870107956040917039),(1702,37783396502000237560561704),(1703,309520677302469797786270810160),(1705,9298244509318241558704),(1706,247607957310063223079140941863),(1707,123617129618052973334986786),(1708,9335174030110903369933),(1709,8523413693231168536719),(1711,1058463573800632415),(1712,1121529914053157073),(1713,7896075762190894997590),(1714,1035948325181448397),(1715,74962256293718162583183510),(1716,1121529912375124149),(1717,133053122068599),(1718,126456051982451),(1719,963876435814318166),(1720,7261394826717245441077138673819695),(1721,136902151209141),(1724,8892353066758370107560),(1726,1117012566570098778),(1727,422000317253601815870578056889876724498446),(1728,136903896195229),(1730,9335169500120178032760),(1731,16711811229),(1732,93696215663658443332698134),(1733,131951998935087),(1735,8855491099955487432747),(1736,1135043457754038391),(1737,5111761487559958194503351561216014),(1738,1080966169043017775),(1740,76171477072064794515128476),(1741,1080977165501472815),(1742,1116994974384054330),(1745,74960522092586008640290936),(1748,981897974504611855),(1749,343045836832964138050997446689752428822584),(1751,8929075414271926919334),(1754,8523373161384681005198),(1755,9298212957725321977899),(1756,9298244509318174482601),(1757,119310837670039),(1758,131957301584040),(1759,227329891205575773747796523444759796514863),(1760,9187564043225643098295),(1761,8486353555403318927528),(1765,2535600817613446989753942297673790),(1766,7505115550093248009750285254524978),(1767,21270183525948022714842090940706553918),(1768,940906973449409311594649436220),(1769,8043618171440365453455),(1773,1040449723704795270),(1774,22655951782504966552481102094264663777514475372678),(1775,73148498426729118139859090),(1777,8523413693779649421471),(1778,1117005965338992655),(1779,7626810005901695470844333410418766),(1780,7637758278270027161734),(1781,12618662935181008764995),(1785,4746470123236728000490308653957167),(1786,73148498557339006703952031),(1787,118209849516191),(1788,16980508783),(1789,8855491099951259574315),(1790,73148867564278074932920503),(1791,136353804845256),(1796,911194597937239145633626406960),(1800,65893320073950822432620682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5433886851435 0x5639384ed047a 0x253411583c5090d 0x1f54342867b0b9e) (w 0x16242a2856f09aa 0x14c42d580151396 0x195a00ac151092e 0x1a5408881250bd2)) (q (w 0x17ec4a686811732 0x5435886a70d5e 0x1fac24b873d02a2 0x16ac29887f30efa) (w 0x188c0ec81890202 0x7ec04384ed02ae 0x2b541cb4015822e 0x545f28268805b))) (q (q (w 0x45c1058207186a 0x30ec324406b82ae 0x7ec035821d0556 0x1b6a035c455022e) (w 0x1ac693826904a2 0x5408b820b040e 0xfec1a2802c80d7 0x9a450a840704a2)) (q (w 0xe742a5850d0ade 0x87441682ab0d2e 0x115403587870e72 0x55c20d862304ea) (w 0x82c10381fb010e 0x27ea016c015022e 0x1ae36c826904a2 0x45c1058207005a)))) (q (q (q (w 0x14c4035402d802a 0x82c1038015005a 0x315437f4015822e 0x62439e8861008e) (w 0x17ec36e825104d2 0x323c298821d0bbe 0x543fa87ed0f02 0x9d408b82070416)) (q (w 0x189a00ac1570c46 0x99c13582390312 0xb63c2821d0bbe 0x26346a5842f0b29) (w 0x9a40c484d50e7a 0x81c105873504a2 0x1a0433686e1005a 0x125c3c2821d10f6))) (q (q (w 0xb640387ff0ff2 0x135439e842b1a95 0x352a035c4970312 0x175433886850bc2) (w 0x9ac11c81890e7a 0x1ffc24b878504ce 0x31543814087900e 0x19ec0354101808e)) (q (w 0x21842f98829135e 0x9a40c4873d0202 0x81c105873504a2 0x1fe401686e1010e) (w 0x201c3ff87f10f0a 0x55c13a8623002a 0xb6197840a802b 0x5b409e8dc304b5))))) (q (q (q (q (w 0x55c133826b1b5e 0x28a44fc825a80d7 0x15b4035408784ce 0x63c269406b802a) (w 0x203c408854b18e6 0xea436c811788aa 0xa0c1ce840b062e 0x874416869703f6)) (q (w 0x1b2c43d88390d02 0x1cf4564815700d6 0x1b72035c6dd02ae 0x1b8c03586d90976) (w 0x102c18b811680d7 0xea433d86970cba 0xaac41686b9073a 0x15b403541258a62))) (q (q (w 0x93424e406b802a 0x1ac0bec26704d6 0x12d4092418f82ae 0x4960fd877d0e7a) (w 0x87409b839d08b1 0x55c0358ac9024a 0x20640c781fb04ea 0x4946fa86fe824b)) (q (w 0x9a2092c15704ea 0xe74128840b1586 0x81c105854f0862 0x19ec34b817d03f6) (w 0x1e1c40284bb178e 0x49440087f319be 0x15b403581571592 0x37d4381406b802a)))) (q (q (q (w 0x15b4035815704ea 0x50416a4015802a 0x1ae2688be91ace 0x1bf46c58d4f0de5) (w 0x4de0b58012824b 0x1c720a0c1910c09 0xc6c6c941578416 0x2b7437e8d8b0de6)) (q (w 0xb650a802c831f 0x344c2268295071e 0x5b45868127028a 0x107c035826704d6) (w 0x37f413a80150aea 0x2e345a34127802a 0x3b40688a7b17b2 0xa5604e89b901d2))) (q (q (w 0x1c14380852f0249 0x4dc0b581258dfe 0x107c0358295024e 0x49e13a80150aea) (w 0x49216acb671bb5 0x2e821afc41f00d6 0x49c16a407180e2 0x27d2093c275002a)) (q (w 0xa6422789dd03de 0x49e09386c08857 0x70a217c16d15f5 0x10c601b800518a6) (w 0xe6c22289030a15 0xd4432c8aa5036a 0x3b401b843111e2 0x2972218c09d01d2)))))) (q (q (q (q (q (w 0xa641b7844f03de 0x21c21886c083df 0x5413a81270ae2 0xa540f58124810f) (w 0x9142ba8267026e 0x15d42b8841f00d6 0x496043801504ea 0x335407480bb11e1)) (q (w 0xd7a093cb67013a 0x9d4043812703d6 0x4de00a81250e7a 0x12441868c990855) (w 0x9f21afc29900d6 0xe740718a1516c2 0x31041348a4902de 0x7ec0f58cab0e02))) (q (q (w 0xd7c4b68573040e 0x1cf40ab8dfd026e 0x540438125024e 0x21c093870504ea) (w 0x49e0928275002a 0x4de6558ca11881 0x30cc61a8dbf1a4d 0x9ac1268daf0312)) (q (w 0x14240fc435f84ce 0x2d1c094829f1916 0x2ec07688f10386 0x2746fb8cd501d2) (w 0x63e0c786fe8857 0xf1e13583c71619 0x11ec64c827715e1 0x63c2b6836f03de)))) (q (q (q (w 0x15b439e83c70416 0x49c13a80150856 0x1c0a043c087024a 0x15d420f806b052a) (w 0x49416a8702824b 0x4960438275002a 0xc5c15e88a70f7d 0x404427866b0282)) (q (w 0x1fe43c284970322 0x1d4c092856d0ae2 0x1ffc403801504ea 0xe7433b4015810e) (w 0x5ac0668dab11e2 0x3a407681fb040e 0x21e04e8df71372 0x99c54d824113e1))) (q (q (w 0x221c1988a908203 0xe7420885eb10fe 0x349c6198ce913f6 0x4960fd82071b56) (w 0x34b40438c230202 0x15d453284570356 0x21e564801504ea 0x1b02080c2070bb5)) (q (w 0x49e13a80871bea 0x2b2413a812506bd 0x49600a892314ca 0x5ae133824d1989) (w 0x101c54883f315c5 0x36ac1ce887f110e 0x37d461181250ae6 0x5ac10381fb0e7a))))) (q (q (q (q (w 0x49c4918275010e 0x27ec264801514ca 0x49c491816b040e 0x54043873d14ca) (w 0xa4c6508734810f 0x5f2092ca6508ae 0x49437089231b46 0x21e00a808714ca)) (q (w 0xb542ba841f1bc5 0x9d404386c1024b 0x5ae4918136824f 0x21c0928265024e) (w 0x9f2043c275002a 0x15cc1f483eb16c6 0x2e442b78dd2824b 0x1b0404e80e901da))) (q (q (w 0x21c00a857114ca 0x624038412784ea 0x274074835d0162 0x1c610e85df02a2) (w 0x349c4fd8531026e 0x248c0808c350e6a 0x1cf46968a65024e 0x9d4043856d0ae2)) (q (w 0x33ac6054127802a 0x2e401b892311e2 0x3a407682070862 0x15b46dc809d1bee) (w 0x4dc0b586c0826f 0x15b409385711b72 0x5600a8275010e 0x52043c4c30f6d)))) (q (q (q (w 0xfd446f41278ad6 0x2b7443186fc82d7 0x17ec0d4816b02fb 0x127449482630bbe) (w 0x37e40c4825f1bea 0x2b2439e800d002a 0x94c672416b824e 0x9a412f8df504d6)) (q (w 0x1cf4006801502d6 0x5ae00a8567024e 0x5aa0f7cb011535 0x2c820b5c0150aca) (w 0x1c46204265849e 0x349c61a87350a62 0x299412f846113f6 0x1cf400685671a5a))) (q (q (w 0x1c60b58127002a 0x32093c05110c1 0x36038873d05aa 0xfe412a81a904d1) (w 0x97c00686c100e3 0x3502006c0150ad6 0x1594006416b8586 0x8cc6fb400d802a)) (q (w 0x6a665280ea802b 0x23aa119c1b51a1d 0x92c11b4275812e 0x6c404b88aa852b) (w 0x7e403e8b6485ab 0xd7641f8b4c80fb 0x23c21afc0c918d9 0x8621b7c0cb1822))))))) (q (q (q (q (q (q (w 0x8664b981050212 0x26c21e3c71718c5 0x1594481442b873a 0xd8466744318a16) (w 0x13da222c35704f2 0x1e5222cc0f501ee 0xd7223dc7930982 0xcdc0bf435d8362)) (q (w 0x111622289d482ff 0x3cc07a8a770e1d 0x1276575827c8923 0xc3413b82eb069d) (w 0x21c3f544b595e6 0x130426387b8810f 0x130437e4087810e 0xdc2de44d18df6))) (q (q (w 0x33c1b744d5807e 0xec45b5436f86e6 0xc8461484508a13 0x1544a9829d062a) (w 0x4a4001888d1432 0x360406945458a12 0x34c2b78b6681a7 0x4b22a2c5450aee)) (q (w 0x151445d89a7041a 0x151600280030a12 0x377a069cb2901a5 0x2642a28551800a) (w 0x34e2b780d31176 0x34a2a2c3391381 0xf5420340d38aee 0x34c04f83b1072e)))) (q (q (q (w 0xc612899881a7 0x34c1eaca19111a 0x35e07680d68bab 0x8406b823503f1) (w 0x27c1d88399004e 0x3a2069c0d30baa 0xce22eac0d30132 0x125c4ab45e18596)) (q (w 0x17962d685a31a96 0x22ec6b285451175 0x15cc20f8aab0baa 0x15162ea88bb0ade) (w 0xfac48385690265 0xe641a1829704fa 0xec4284839719fe 0x305214bc545013e))) (q (q (w 0xc4468a1900aa 0x142614b83d901a6 0x30542a2cd3b0ded 0xec41cc829b0042) (w 0xa5c1ec8509013e 0xd52069c00301a6 0x2fc519429799c2 0x2644cc809901d2)) (q (w 0x17562f287048a13 0xca44da85690e6d 0x362c2ea45e59512 0x1044360810100e2) (w 0x1bfc37d870108aa 0x1bf406987030dda 0x34c2f285090ae6 0x22ec09685730dd2))))) (q (q (q (q (w 0x107c555856f0a12 0x142445d85730ade 0x742b78b648a13 0x14260028509003e) (w 0x16b41ba8377086d 0xdde2bb850886eb 0xc841658c09061d 0xe642b78005105e)) (q (w 0xc3e1bb809f0536 0x2a041cc83431691 0x63c3744437905e 0xc3e2b4830f031f) (w 0x1ba43828d8b10e5 0x16b42d186ff0dfa 0x27446e645098b52 0x17562d485a319ea))) (q (q (w 0x1542187c577061d 0x3ba2a8c377013e 0xc3c2a880d1177e 0x3be2b78377013e) (w 0x27c21b83eb1229 0x1142077c0ef06ee 0x2c4414f834d083e 0x15cc1bb80ef0252)) (q (w 0x2d22187c3d501df 0x20bc5408399068a 0x7ec2b2850886ef 0x1bec069870303ee) (w 0x27c14d8399073a 0x7c60043d5861e 0xa6c1cc887d07aa 0x21f41ab830f013e)))) (q (q (q (w 0x3bc2a28be3000a 0x7e21eac30f013e 0x3b400f81c30a0e 0x17f221bc30f013e) (w 0xc3c04f80ef01ae 0x1f541ff87b681af 0x179621b83d48aa3 0x145f1835710f9)) (q (w 0x181600289928bd3 0x27c07785e501da 0x1eea1eac3d5061e 0x15122f2c7d907fe) (w 0x15b41ea4437886e 0x1814076854487ab 0x3bc1ea86278bd2 0x12d21eac30f013e))) (q (q (w 0xddc19584370536 0xc3c07780d3013e 0xffc61640d387aa 0x34c31343779276) (w 0x34e187809f01de 0x35c2a243d58ada 0x15d41ea85e90c0a 0xc3c04f80ef01a6)) (q (w 0xd5c281845081a7 0x2c445b5829f0756 0x3bc18780d30252 0xfbc36040d3800a) (w 0x3be0678a6e81af 0x14c094c4d501d5 0x286444680d3184a 0x14c45b80d4861f)))))) (q (q (q (q (q (w 0x15c407680e90446 0x34c4468a19061e 0xf7c186430f87b2 0x10de1d5838f07ab) (w 0xf5226ac03b0625 0x20ba1eac3450722 0x193c205838f10ce 0x2742a280d3012e)) (q (w 0x189e2908a96812f 0x101c330c3f30d81 0x25c19083df105e 0x15bc187809d0a8a) (w 0x14240fd889c812f 0x1426096840907ee 0xc841ef83451305 0xec41d588688cd3))) (q (q (w 0xd4455282330a16 0x141c45541b5836a 0x22ac0d785088467 0x260c1ce83b10e06) (w 0x15942b68233072e 0x34c37d86690ae2 0x6be2b7830f012e 0x106c0da8a4511e1)) (q (w 0x34c0d785650ada 0x6be2b7830f012e 0x25c0d7823313a9 0x25e069856f061e) (w 0x1a5c1be86b5118d 0x25d41ba882b106e 0x1c0c22a8701127e 0x31c44c141af8dfa)))) (q (q (q (w 0xcc4549423393c2 0x2054463854904fe 0x1ab440d86b51042 0x10442d485a30d4e) (w 0xfbc362450788aa 0x19ae1fb86c08a13 0x231a283c5071681 0xd0c54846718662)) (q (w 0x20aa099c1330cef 0x1c0c28788c712f2 0x141a33fc39d0762 0xebc30e45078a1e) (w 0x19c633883928c3b 0x1a7c28a868114fd 0xe74411882b057a 0x115424b85ad0b46))) (q (q (w 0x1bfc0d786f48d2b 0x15a42b980970df6 0x7ec0898674835f 0x23c403c81f503f2) (w 0x9fc1c583e1006e 0xb2c1888437061a 0x34c2d685a3105e 0xeac1ef8455073a)) (q (w 0x19d61d782890e06 0x7ec089883d0a99 0x23c403c81f503f2 0x9fc1c58b8b006e) (w 0xb2c188830d086e 0x16a42d685a3105e 0xa241ef839d01a6 0x1fd467a87fd0822))))) (q (q (q (q (w 0x15a42b986750ffe 0x1b620fcc3af0756 0x2e2c01b88f10186 0xc4418684370716) (w 0xf7c069882f0596 0xeac1d781f90512 0x9f20fcc1af012e 0xfa41e98393051e)) (q (w 0x6bc0fc840707d6 0xf8459386d083f3 0x208c19882f9057a 0x10441ce867f106e) (w 0x1ad433842f98a1e 0x134c438867b04fe 0xf8c17c8405062e 0x10442878507092e))) (q (q (w 0x1c04382870308aa 0x7e437d86ff0dfa 0x16a42d685a3035e 0x15a42b9809701a6) (w 0x27ba0fcc8af035f 0xbe61ef8339191a 0xbe41d88bf90725 0xfac1f483d307ae)) (q (w 0x15a404b80d303f2 0x15a409941f9835e 0x10141e982b48267 0x4cc13c85e713de) (w 0x6bc0fc88bb17ea 0x1512099c0970ad2 0x101c44683ab1736 0x231a0fcc133035f)))) (q (q (q (w 0x16b42d1849712c2 0xbe6335882e856b 0x4cc44681f90816 0x19c433083de8ce3) (w 0x4ce099854503f2 0x7e63e784010f7d 0x194c331850f0d29 0x226433c8683001e)) (q (w 0xc5c1be82b48cc3 0x10442028375106e 0x198c330850f08aa 0x2204341800f0ca6) (w 0x4ca15ac8990cf2 0x14c4c4437d8d0e 0x34c1be82b50cc3 0x25c2b485730266))) (q (q (w 0x10441ba896a856b 0x143c24b858708aa 0x1a0c00786530cc6 0x168c44c86791102) (w 0xf5c2de80530d0e 0x34c2b982b507c6 0xad62b48133012e 0x2741b7c36f01d1)) (q (w 0x4cc06982b506eb 0x33c14b8824856b 0x4cc04b80d3144a 0x2f5c0994671856a) (w 0xad4069837d144a 0x1b646738de68ceb 0x28c42d685a30142 0x208433d81f9145a)))))))) (q (q (q (q (q (q (q (w 0x54443085f51052 0x15cc0c88505145a 0x19d40238577145e 0x28c41be867107de) (w 0xad42b480970b46 0x28609980d306ea 0x198428442b5915e 0x1a1c09980d3056a)) (q (w 0x9d447842b58266 0xad404e83b101de 0x3be050813301a6 0x102c13ac5e7065d) (w 0x33c14b82d10672 0x25c0698687144a 0x3bc05085690266 0xd0c53582a2852f))) (q (q (w 0x2741d889d50732 0x15a405080ef052e 0x286099809701a6 0x4cc02980d30251) (w 0x171c05c86d281df 0xf6406981299102 0xad606988b6852f 0x28409980ef052d)) (q (w 0x23c415a813281df 0x4cc077809d01a6 0x4cc077809d148a 0x111403d85c681df) (w 0x3bc50c809d13aa 0x34c04b81330142 0x2234050cbb1012f 0xa246af8b5281df)))) (q (q (q (w 0x2b8443f84090a2a 0x25c077888d0652 0xeac1d7849c81df 0x205a099c3290762) (w 0x12d4147834f05e6 0xebc54e834e8513 0x25c41783b10652 0x3be04b887f01de)) (q (w 0xb4c39b82bb1579 0xf5c4e183390a2a 0x15cc57b8927061a 0xca40698d650142) (w 0xb8421140a1812e 0x25c19485670f1a 0x2bda14bc0a107b2 0x12d449382a504ee))) (q (q (w 0xd9c66a83fa856b 0xb5c38a43438812 0x2ad443f85150686 0x25c19480d3056a) (w 0xad614b80a101de 0xb3c38a8c2506b9 0xca406983390a2a 0xd0e15a80a1012e)) (q (w 0xd0c4e18b730631 0x25c19480d30af2 0xad414b80a1061e 0x2ad419c887e8143) (w 0xca415a80a1052f 0x34c1b740a1812e 0xad607780a1013a 0x4ce19481331a69))))) (q (q (q (q (w 0x3f416a81b50af1 0x106c18888ab00a6 0x20bc1a784ab05d6 0xca415a80d30762) (w 0x3bc04e89e10266 0x37a207ec0970142 0x2e1418888ab0e4a 0x278407e89c3072e)) (q (w 0xca407780a1013a 0x2862050c09701a6 0x205a077c0a11752 0x10241f58a0f0576) (w 0xedc61340fd9432 0x3bc2b980fd0267 0x102c0508a19012e 0x1a1c41d8a2481df))) (q (q (w 0xfa445d80d306c2 0xfa420380fd9432 0x25c50c80ef12de 0xfac4f640ef8142) (w 0x1dd41ff8778836b 0x1f7c1ff87c0856b 0xebc4e7882e85ab 0x25c204840b0762)) (q (w 0x20bc33b430f81de 0x3bc050854512de 0x25c187832b065a 0xd0c04e89f48687) (w 0xc3c196832b0546 0x34c04b80a101de 0x2861eb830c812f 0xfa4077c27d0522)))) (q (q (q (w 0x22ec446840907d6 0x3bc04b430f812e 0x3be20483e907d6 0x14c51a43438846) (w 0x33545458dfe86bb 0xd0c2b3835d0e2a 0x3bc187840901a6 0x307c106878c8687)) (q (w 0xedc4a7831100a6 0xf6420584090686 0x3be04b830f01de 0x107c2058a431725) (w 0x286404b856f0ae6 0x9f415f80d301de 0x286420483eb07d2 0x494204430f81de))) (q (q (w 0x286418785690687 0x2fa2077c09701de 0xa645c78bcf01fe 0x3fc6078b04861f) (w 0x2b7c421436f883e 0x20bc4a78acf06de 0xec18783b1075e 0x34c45382990626)) (q (w 0x2aa21b7c0ef012e 0x10221bac34d0716 0x1d1a0dac0ef036a 0x19621bec74307fe) (w 0x3b401b88f118fe 0x151404e80d301d2 0x3be077836f036a 0x9f41f489d31175)))))) (q (q (q (q (q (w 0xca42a2832b065a 0x15cc0c741b581de 0x15a42a281b50aee 0xc844e9418f8a8a) (w 0xf5e077818f06df 0x31e44680c70d81 0x31c32780c30d81 0x2e4c1b0830507c2)) (q (w 0x223404b80d3175e 0x63c07783df036a 0x22342b9841f080e 0x228c61e40c387ae) (w 0x100c04b8b8f1596 0x228c44640c781de 0x30c0c780ef018e 0x20bc1a28aca8187))) (q (q (w 0x63c190809707be 0x2232063c0c301de 0x30e06180c70ade 0x25c06180d31bb5) (w 0x289406783e0818f 0x3f4343884706aa 0x286406180ef01a6 0x1aa207ec407018e)) (q (w 0x9f415c82b10ae6 0x286407e83eb07d2 0x3f606380ef012e 0x6a40f98c8b0891) (w 0x210c4598309037a 0x31c069827d076a 0xc8419280970652 0x15cc20f857701fa)))) (q (q (q (w 0x63e06180ef0d0e 0x101a0dac35b0e39 0xc8419288d9031e 0x1b4a0c7c0ef01fa) (w 0x9f4203836b160e 0x30c0778321064a 0x31c0c783d901fa 0x63c1ec80d30252)) (q (w 0x9f462e80c3018e 0xc94190818f07b2 0x3f607780c701fa 0x31c50c41298ade) (w 0x27433440c78252 0x358c0808ddc831f 0x88c5838d1104ba 0x22bc1b586d319aa))) (q (q (w 0x63c3c683df080e 0x3bc06980c70652 0x30c09483d901fa 0x31741ef4097812e) (w 0xf6404b80c7031e 0x3bc06180fd0252 0x22ea061c6eb012f 0xa3426940c795be)) (q (w 0x1a34305868103c6 0x168c10089850d22 0x34e2d485ad0b62 0x194210845b0779) (w 0x348c2798b4109a6 0x182c35a88d50d02 0x1a8434b86990d3e 0x143c10080d30a9a))))) (q (q (q (q (w 0xec4417870305ba 0x16b42d18407073a 0x69445d83730b52 0x1bfc24b83170186) (w 0x1bb420f8409018e 0x15cc37e87010aee 0x2542032c5690e0a 0xe741d887030402)) (q (w 0x1bfc03286fb080e 0x1bf42048317018e 0x22ec2b485730e0a 0x7ec69140658186) (w 0xeac1ef40c7810a 0x694100837881a7 0x1bac38089750e06 0x34c00c86ed175e))) (q (q (w 0x15a403280970812 0x305a032c4070aee 0x2e5427340d38402 0x2fa46da8af105d6) (w 0xb3441740ef914e 0x19603281ae81fb 0x1aa094c3b1080d 0x1bd2077c41f01de)) (q (w 0x15bc032418f811a 0x6f61b7840880cb 0x1bea032c065035d 0x35c03241af8a0e) (w 0x229c1748af081af 0xca4111c28903e7 0x35c2a2888d00ca 0x1bfc03581ae8513)))) (q (q (q (w 0xf8c37e841f0512 0x22a438287010e06 0x19444685450c3a 0x229c1a741af81ae) (w 0xca44f282e905e6 0x35c2a28065111a 0x27943358064851b 0x35c44685450c3a)) (q (w 0xd6e10080c285bb 0xd6c2a588411a45 0x1bec2ba84550dda 0xd8c4f48acb010a) (w 0x1bfc16e840307be 0x1c1428781af051a 0x16a42d1861d1152 0x30c2a2888d00ca))) (q (q (w 0x6be06b87010e06 0xa2445483f51671 0x35c2a2888d00ca 0x1bec172812c8513) (w 0xe744a788a70402 0x15142d485ad0b46 0x1bf444687030186 0x22a438282890dfe)) (q (w 0x2dd420580d700ca 0xa2606b8545111a 0x674342835b15cd 0x106c22a850b09a6) (w 0x1c1456584970df6 0x1bfc1a2836d010a 0xca41ef8669114a 0x1bf414483170806))))))) (q (q (q (q (q (q (w 0x16a42d685b10b46 0x1c0c061854500ca 0x15b406b888d035e 0x33ec2e540c3835e) (w 0x223435d80c2835f 0x2b2c2e5428981ae 0xf7c146c36306da 0xec41448329064a)) (q (w 0x35c44685450186 0x1440a0406580ca 0x1d4c3c287ff0187 0x35e3df88070ff2) (w 0x19405d804303a9 0x3b400f844e8283 0xa26032809b053e 0xb763dc83ff0fad))) (q (q (w 0x102465c89fd105d 0x27fc204435b8816 0x1f021adc35b1432 0x2814133436f8802) (w 0x35403c850b0862 0xe2c20d80e900a6 0x249445384370622 0xd6c2058bc5129e)) (q (w 0x4b40328571158a 0xe2e5e286e086f3 0x3a1bcc3790811 0x194c44c86790a0e) (w 0x14c2bc89b90cc6 0x88c4a783111506 0x2b1420480ef07c6 0xd6c03280970816)))) (q (q (q (w 0xe2c20440ef86f2 0x3be5ce80ef0447 0xde6032809515b1 0x56c08789551139) (w 0x10245e282f30926 0x229c20e812d0aea 0x25c07e882f0ace 0x102c2b6835b00ca)) (q (w 0x25411940ef81de 0x309c077423380ca 0x2d12077cdff0816 0x1f6a1adc0f9020a) (w 0x102a1c5c7bd07fe 0x3bc50c83bd875e 0xef61de80ee87af 0xef400c85750845))) (q (q (w 0xf5e1eb83d9012e 0x1ef21b7c36f0fa1 0x28ca1f4c7cd0802 0xf5c0778a2b07de) (w 0xacc05043bd877a 0xef41eb80ef0816 0x10043ae40a18812 0x142a077c0970ebe)) (q (w 0x14841a2855f10ee 0x19414d8a08877b 0xf5e2318b6c8537 0x118c224813d1965) (w 0x26a450c43ff9a5e 0x102c20483b107b2 0x4cc205441d8142 0x23da050c41d0142))))) (q (q (q (q (w 0x2fac40e4133978a 0x25a40c881510aa2 0x21bc042832d0bca 0x284410080a11432) (w 0x15c415a837d012e 0xb7450c813316b6 0xe4a1beca070142 0xae4158855b09f6)) (q (w 0xdf40998b5b083b 0x4ce50c80a10806 0x9aa1becadf1431 0x282c1448bb51916) (w 0x23dc0a081d50172 0x20bc4a882f10aa2 0x4b4203839d0756 0x28418b80650402))) (q (q (w 0x281c04b8a111432 0xb74099837d0bca 0xa7c183414185aa 0xa260328b93071e) (w 0x348c40a884509ed 0xb04462881b0d6a 0xa242a884550822 0x15ac15a81a5025a)) (q (w 0x107c1c58407073a 0x16a42d682010aca 0x284450c80a1062e 0xdf42f28a07012e) (w 0x5060a082dd0266 0xec45818345157d 0x286409481408513 0x2e141ea41338266)))) (q (q (q (w 0x194565830f148a 0x284201829b064a 0xd8c1b6850a8283 0x15c4500827d05ab) (w 0xde40a0841b025a 0x100c1928321012e 0x85a0a0c1330142 0x3341338109020a)) (q (w 0x4b407585790462 0x8cc1b183930612 0x19404b814107be 0x284201829b0642) (w 0x28420188a50266 0x50609981bd0266 0xca451f81911475 0xdac57242318142))) (q (q (w 0x25fc1f184070da6 0x15c444b87cd0462 0x28fc1ef812d0ad6 0x5043e780190f92) (w 0xf6418b8065012e 0x50605081330652 0xa32118cbc5080d 0xf7c203828d8762)) (q (w 0x4cc0508329064a 0x3b214dc1410762 0xc5216eca23014e 0x271c0a042db85b6) (w 0x4ce14d83d90266 0x27fc56f41418ade 0x38214dc0a1065a 0xac41c94379817e)))))) (q (q (q (q (q (w 0x100c4ff83d306fb 0x33c33c43d38142 0xdd45c983e1053e 0xeac42382010baa) (w 0xf4c2038a2b073a 0x1ffc3fe8781034a 0x25c2bb829b0ed2 0x15bc20f88ff0142)) (q (w 0x198a14dc13300ca 0xdd414f83e1019e 0x80417287ef1726 0x168c3b588030fee) (w 0x133404b85a90b5a 0x211c1ce8a2b083e 0xf4c20383ab0142 0xb96099806511fe))) (q (q (w 0x1a042c488bf13bd 0x168c34c869f11aa 0xdd624b80a1062e 0x62411c8b1513bd) (w 0x15340fd826b04ce 0x16a42d1849706ea 0x3a1bac0a1062e 0x3b407481c3019e)) (q (w 0x348c27a80850662 0x1a8434b860b0d6a 0x1dfc0d282010a9a 0x168c28783750ece) (w 0x15dc47f80970b52 0x2c8a0e1c13300ca 0x33c34183d58136 0x10c603288ff07c2)))) (q (q (q (w 0xf761ee838d01d1 0x211c17281c30862 0xf4c203839d0756 0x4cc0508065025a) (w 0x22620a0c1410536 0x23fc1f080cf07aa 0xeac42383dd00ca 0x1940a083d3080e)) (q (w 0x9a20a0c1330142 0x5020e1c26b1b32 0x179a0a0c1330ad2 0x2841f689ff1012) (w 0x4cc0a083b1080e 0x4cc1f78a330283 0x28409988a30537 0x100460b877485cb))) (q (q (w 0xdbc10085770032 0xfa40fc80ef012e 0x15a40a081330ade 0xdd409641f98266) (w 0x1ff4069878087a7 0xca43b4856f0aee 0x4cc48780970142 0x1ffc0a087cb05ee)) (q (w 0x15a405081f90652 0xa7416e40d38266 0x2343f789870612 0x16c42d187f712a2) (w 0x28418b8065012e 0x107c06981f90282 0x305c1ba877e87ab 0x6406983d50a1e))))) (q (q (q (q (w 0x4b410080970282 0xe7409985770ade 0xf4a1bac2e5080e 0x25c1ba876719ee) (w 0xe74099856f01a6 0x1d4a1bac2e5080e 0x263411343d38322 0x7940fd82670472)) (q (w 0x277c342860b0b9e 0x694096808d07a6 0x1db43fc88030f0a 0xc5c2d485b106ea) (w 0x642b780d30142 0x25c0a081330aee 0xc2414e81a883cb 0x1fcc2298b930892))) (q (q (w 0x231434b89c90a9e 0x1e1c100808d1a46 0x794403876f100a 0x107c00c8407073a) (w 0x16a42d1856f0aee 0x5040998065012e 0x2840fc832905ca 0x34e099856901a6)) (q (w 0x34c09988a3115d 0x64451741a98142 0xc5c2d685a309ae 0x28ba0f2c1410142) (w 0x7ec133823900c2 0x1a1430585cf1a46 0x15bc1f481a503ca 0x28c451680ef0266)))) (q (q (q (w 0x34c20383b5169e 0xed45a78c5b0282 0x1dd4046829b080e 0x100406980ef06de) (w 0x4b404b81410032 0x15a409985770352 0x3be2b680d38266 0x286447b8bc516b6)) (q (w 0x4ce06985730142 0x3a452d80b10291 0x348c2798085081e 0x1a5c30585cf0d6a) (w 0xe741d5854d0d42 0xe2c1bb81a5080e 0x168c503820101de 0x34c05080650b52))) (q (q (w 0x25c5088a190266 0x4cc50c8129056a 0x3bc2b980d281df 0x4b2077c0d30aea) (w 0x35401e8c6f096e 0xe4c184830501d6 0x2f1411983631596 0xc84069806507be)) (q (w 0xf6400c83250652 0x28420180ef012e 0x284077832113a6 0x15cc04b83d90032) (w 0x15d4069403d81a6 0xf60698567007a 0x31dc06a80951819 0x226c10b826680cb))))))))) (q (q (q (q (q (q (q (q (w 0x27404d81050212 0x21bc13e409781da 0x2e406c809701ca 0x25e176806507e6) (w 0x2863fc8de50bc5 0x79c3d387e31aa9 0x2e846f9888b02a2 0x34e01e85350d72)) (q (w 0x1d9c077c0510bc5 0x3bc3e0412d8eba 0x4b406985b50ff6 0xf32069cd490142) (w 0x9bc6d485c30682 0x79c1e781830236 0x22c431682210346 0x16cc448888b0c8e))) (q (q (w 0xf424886b914ce 0x352418b83e30d92 0x36dc028816a81df 0xf43fd87c10fbe) (w 0x5062da86e08267 0x4cc06989ad01de 0xf1c51e40d3862e 0x3be3bc87750efe)) (q (w 0x1b340c48db900fd 0xac058801301a6 0x1fe01e821d0176 0x4b2069c99f0eb1) (w 0x8e400980a10402 0x34c13582670312 0x874058807f03f6 0x16d4400407f807a)))) (q (q (q (w 0x1fc19740a18b72 0x2a441c9827f01de 0xd641b18085013a 0xdc5458c7701da) (w 0xf8c1b980970176 0x15c42b6856509da 0x102c17683170162 0x10fc04e83bc80ff)) (q (w 0x156c00489e90726 0x1941b182890c4e 0x10745e2827d190e 0x159420582ed00fe) (w 0x278c47840658ae2 0xb5203fc09d154a 0x25404d8bd501fe 0x1942b280e918ee))) (q (q (w 0x217c6e58682812f 0x293c647841d0ca6 0x226461b827d12de 0x3e40848107001e) (w 0xc5c04a809b020a 0xfcc1fb840b01d2 0x15b42b2807f012e 0x3e01e80650ae2)) (q (w 0x1fe46184bd0fe9 0x1b6a04bcdd10fad 0xc0431885fb10c2 0xc5c01e8d490da2) (w 0x14d42da888481df 0x1d5c3ba87850602 0x25640c4813301de 0x280416a843f10da))))) (q (q (q (q (w 0x34c46a4827f0d9a 0x12c1448a910726 0xcbc04e804706c6 0x3a40758c77062e) (w 0x1594545840b142a 0x3c00485710ada 0x1fd2025c03d00ca 0x25e08b80970746)) (q (w 0x8e404b898f0edd 0xb64135826903f6 0x35240c489d71b36 0x38246c740978142) (w 0x25c09981831a8e 0x197446a86811162 0x299c2d988211116 0x35c050885f0d72))) (q (q (w 0xf439e8d491a62 0xcc42818447083a 0xa9c15c82b10726 0x21404e896f065e) (w 0x102c0748047062e 0x12c1f98a1d07ee 0x15941f18065001e 0xe62007c5710ada)) (q (w 0x1ffa025c021003a 0x34032c5b50b6e 0x3c3604097807a 0xfcc4b7840a81af) (w 0x1bf207cc0d701df 0x217c37b86f30746 0x1941988503088e 0xae4158841d0726)))) (q (q (q (w 0x2f142b8888f0ada 0x3c06b83e30816 0x3c2b2870501f2 0x107400686ee81f3) (w 0xf437f8bc50b6e 0x35c07780f90816 0x3c2b28705001e 0xe6402582a2801f)) (q (w 0x35ca06bc09d0bfa 0x22fc4e540f9849a 0x19ec35384d7022f 0x2bbc51e412d892e) (w 0x130c480864505fe 0x1b32099c03d0586 0x3c1d78149978a 0x68e5e286c082d7))) (q (q (w 0x1b240d4c20112cd 0x87401e86e1135a 0x6a20f2c6e30282 0x35240f241a98a6a) (w 0x65c23c873d026e 0x283c1df8bc508a6 0x159420183b1075e 0x3c1ce85710ada)) (q (w 0x21ea0f2c16b007a 0x26b40a884970c02 0x1b54161873d0dba 0x1b6c371803d012e) (w 0xebc5e286d100fe 0x8944e540978762 0x19343538487147a 0x21ec428882d0cda)))))) (q (q (q (q (q (w 0xf424b85b7043a 0x15940f2809683f3 0x5ac00785710ada 0x350204bc00f05f2) (w 0x45c4ef41e580a2 0x1d5c69881a8822f 0x1e141a785b5026e 0x114c3c3839d0762)) (q (w 0x15942b88a0f0576 0x137439e803d0ada 0x15b42b28a0f077e 0x4de01e85711026) (w 0x16dc26181330259 0x1e1c3c083e30636 0x130c2b28779026e 0x1bb42b685710efe))) (q (q (w 0x3c04b877502d6 0x148c556400f8ae2 0x14fc2fb8186812f 0x1cc2096c03d023a) (w 0x131c3c9413385da 0xbb44e741378f16 0x6a6237820e82d7 0x1ee20fcc2c303f1)) (q (w 0x2b1a03fc8c300fe 0x16dc3cb420f80ea 0x8965cf86fe8443 0x8ce109865f16ad) (w 0x160a144c0a1100d 0x724133429b892e 0xad61618a56853b 0x1eea172c9130f2d)))) (q (q (q (w 0x1fd217cc7bf0b72 0x1f62182c7f90b72 0x1b82190c7dd0b72 0x1fb21a0c6dd0b72) (w 0x22a21a7c7f10b72 0x24243ce436f875e 0xdde1b18ac086eb 0x792032c0650511)) (q (w 0x1e543cb82c30636 0x12120f2c03d13ae 0x1fc3e087b918b6 0x886110879c8513) (w 0x1bf21c5c03d1495 0x50c15643bd922e 0xb0c61c83ca878f 0xddc32d43cf807a))) (q (q (w 0x1efa1e9c00f1522 0x14ec40143d59276 0x14bc3b643d98a6a 0x2d821eec3d90ed6) (w 0xe0a1f4cbc51982 0xf41e64383807a 0xf2e01e83ca879b 0xe221c3c03d070d)) (q (w 0xf41c24389807a 0xf4601e83d0870b 0xc0217fc03d05fd 0xf417e4301807a) (w 0xc0e01e830285fb 0x2242200c03d1491 0xf453c441d807a 0x10de01e882c8863))))) (q (q (q (q (w 0x177a222c03d1065 0xf435c4491807a 0x13ee01e8a66896f 0x16ca281c03d10a1) (w 0xf400b4505807a 0x141e01e852c802f 0x25c2284c03d14ed 0xf4009452d807a)) (q (w 0x151601e86488027 0x317a2a8c03d0bd5 0xf46324589807a 0x16a601e8d408b47) (w 0x1cf22d6c03d0d6d 0xf435545b1807a 0x171e01e86508b67 0x137a2eac03d1a9d))) (q (q (w 0xf433744df807a 0x165601e85948bbf 0x26522f2c03d1289 0xf45d045eb807a) (w 0x180601e8bde8bef 0xaaa141c03d0505 0xf46e742ab807a 0x10d601e84348c3b)) (q (w 0x6aa306c03d0c19 0xf44b341ab807a 0x192e01e864a8c93 0x1aca006c03d0019) (w 0x2c41e8403d807a 0x19464ff83d28c9f 0x34cc49180f91865 0x196e3cc86df0cb3)))) (q (q (q (w 0x2eca32fc0510025 0x19041c3466188de 0x63e0c786ea8cd3 0xec419485e10a29) (w 0x167c31283848bc3 0x190c1c346258b4a 0x16842cf808d023a 0xc45e46438b4a)) (q (w 0x52218cc319152a 0x102c0a4c51d076e 0x5dc03c80d48cd7 0x83c37780ed01d2) (w 0xb542b881c904ae 0x29c4270856d0836 0xd242ad8a470abe 0x100c4b78bc50a42))) (q (q (w 0x147432d866b065a 0x5de64289fe81ab 0x1b0206ac51d01aa 0x83c03c825781d2) (w 0xd8c20d850b1402 0x31dc56d8aad0abe 0x14742b280d5190e 0x248c32d85710ada)) (q (w 0xd2632d856501aa 0x27c416a8bc518ed 0x221c330834919d6 0x14742b280d51ad2) (w 0xb5632d856f0cb6 0x133c00283070d81 0x22740e5850b015e 0x154c2ac8bc504ce))))))) (q (q (q (q (q (q (w 0x283c4a785150836 0x3542b685710882 0xedc1d8865b0aca 0x15bc28e82d50806) (w 0x14432142d58cb6 0x9646638a9a8693 0x154e02885ea899f 0x1d821a4c2850691)) (q (w 0x190e3ea87c30876 0x196e64785b70e71 0x1812330c2130422 0x26c6b5466b803a) (w 0x17a60ec8d430bd2 0xeb420f8bcf17d1 0x17a414c82cb05a6 0x18d46a183d90006))) (q (q (w 0x107c5ee42cb83b2 0xc3c1d682cd05a7 0xb5c16942cd8532 0xa641ec82cb059a) (w 0xb2e0ec86351a86 0xb2c4f380531ad5 0xb366a181d90c6a 0xf62025c04b061d)) (q (w 0x12a169cd430762 0xb2c4f382d3059a 0x12e0ec86351a86 0x22a4165c3ed16b5) (w 0xfa2166c4070816 0x74c10a42d387de 0xc3e13f830085af 0x3b404d80950cc5)))) (q (q (q (w 0x2d8419743e9943a 0x18d41d88a150816 0xf646a1804b03b2 0x101c2f389fe8097) (w 0x113a2f4c40b059a 0x5442d4430f861e 0x17a4025466f8586 0xf646a184cd0762)) (q (w 0x8540a18c468097 0x17a60e982e10a4a 0x28842f48b7115bd 0x1ff423183b1155a) (w 0xf646a186350096 0x37043cc404b83b2 0x10221ecc04b0ed6 0xce417d832b0882))) (q (q (w 0x35621ecc46307b2 0x12c456644418656 0x6a42928c3312de 0x2dec2208339155a) (w 0x12c3b5846307b2 0x251c1d882cc8353 0xddc56f42cd8352 0xb345b9832912de)) (q (w 0x102c0d489470762 0x6a60d489470762 0xa36192828d07bd 0x37f4166c24700dd) (w 0x3445b243d9841a 0xa8c03d802706ae 0x2a5c1b283df01ae 0xe5c1cc81a910de))))) (q (q (q (q (w 0x1c04025876b013a 0xec420589470762 0xf6413540d7928e 0x6a43cc820d1a06) (w 0x35e06b804b0ed6 0x1e620d4c3bf0815 0x1dac2cf80d7001a 0x12c44e6404b8096)) (q (w 0xa8e2928aac81af 0x5c6566817114b1 0x10dc22286a716ed 0x8743a884bf06cb) (w 0x91461987830262 0x176c133823904a2 0xf6602587330f56 0x1e0c098821d06c9))) (q (q (w 0x8e41268245042e 0x80402587330f56 0xf6430788030ed6 0xa9c006876b0402) (w 0x201426680a1178a 0xf8c6c3880307f2 0x12fc00943658812 0xe741b283d98b5e)) (q (w 0x394302866286cb 0x75405c80bb017e 0xfa441783ab05e2 0x3961b288130e02) (w 0x8c01289bb0fdd 0x198c4cc803d0c92 0x1dac57482010172 0x16e41b5800d160e)))) (q (q (q (w 0x200c50b8b3d0772 0x13341ce87010096 0xd9415b8813062e 0x3943a8819107b2) (w 0x1fdc68f8c6e87d3 0x9442f1815b1866 0x1e0c63488930472 0x2c405c80bd0106)) (q (w 0xbbc178861903aa 0xce41da8baf05ce 0xd94409870101f2 0x1e0a173c7510322) (w 0xfa41b5821d15ca 0xadc07282e70772 0x39638083651026 0x17dc3058d5503cd))) (q (q (w 0x87426584310922 0x1dac0fd8013011a 0x65c53285b504d6 0x2c410e8c33100a) (w 0x1e0c11c824d04aa 0x2b9401a87bd15d2 0x285c1b58329160e 0x2b7c5a784090f9a)) (q (w 0x248c02587ab0fce 0x3943fe86591006 0x65c1df42e78e02 0x16340b0845e86cb) (w 0x17ec3538183030a 0x179424884370c92 0x1f9c3de86190996 0x9842da804b0e66)))))) (q (q (q (q (q (w 0x87c2e8866282c3 0x1d44271849502c2 0x6fc04089f70312 0x1dac10083651866) (w 0xacc15d85b5001a 0xfe45e28805054e 0x200c17383e30806 0x3943fe86591246)) (q (w 0x1fba072c701073a 0xc040898433089e 0x64430c81851842 0x19ec00987bd097a) (w 0x124421b862f0bf6 0x20142db804b0a06 0x5863de84bd07f2 0x1e0c3868c9f0019))) (q (q (w 0x1ff42db8161043a 0x201419282b10572 0xfe45e280ef062e 0x1b7c07284070816) (w 0x54428440e58f32 0x11c25286cc82c3 0xe2431f862d0606 0x8743b885af0b56)) (q (w 0x87e14282c30dde 0x8743b88c2b0d99 0x87e10f80850dde 0xc52173cb0f0f1d) (w 0xa5462243658ba6 0x8743b88249018a 0x232423f42498d9a 0x1e3c10f8794852b)))) (q (q (q (w 0x1dc42bb85751266 0x143c14a421f843a 0x24c38642959a16 0xfa6377821d0ee2) (w 0x345442a81f10491 0xe420f821f0f26 0x3ac2b8805311da 0x26444d88f506e6)) (q (w 0x1dc4479857507d2 0xbfa0f8c6ef043a 0xbfa10fc97b0636 0x7c466e42499096) (w 0x7c405e86cc83e3 0x7c6377821d0ee2 0x7c43c680150e19 0x5610e87710dde))) (q (q (w 0xf420f8c3370715 0x554199438b866e 0xfa620887f88667 0x110623182fb1559) (w 0x526110814906e9 0x1542ac85ef1831 0x17241898abd059e 0x52443f445f8656)) (q (w 0x524205447f8442 0x2c40428cdc8ba3 0x191c31e83cd0712 0x341419b86290c56) (w 0x27fc3c9878f050a 0x13b42cf83e316e2 0x1e340a4837501aa 0xcb418b847f0f16))))) (q (q (q (q (w 0x61400945d38442 0x5242e984068bc7 0x1b022e9c0470ba2 0xf341c480b10c2a) (w 0x18a431586470c7a 0x34144bd80128bd3 0xc5c2d2859f0bd2 0xa145e283e30ba6)) (q (w 0x5242768b710f26 0x1e3c19b847f0f16 0x1e342e8832d13fe 0x101c1ba822101aa) (w 0x2dc41bb447f8292 0x2dcc194896f15be 0x52406a84ed08fe 0x524205822106ea))) (q (q (w 0x2ad20a4c8a501ab 0xc9c4c8827d159a 0x11bc0a184e88443 0x12bc2368b12864f) (w 0xb1c2738a5909d2 0x16742b38318858f 0x11b423184dd0aaa 0x6943c04375858e)) (q (w 0x11fe1db82e486ef 0x3541f682b70811 0x35423f8b4b0292 0xca45ce42b78292) (w 0x22e215bc2b701aa 0x24741c2447f85ee 0x167c08e808d0872 0x11fc53e45558b42)))) (q (q (q (w 0x35415b82e5076a 0xade3c581498292 0x58c24a8af50c7d 0x16842cf82850bb2) (w 0x69434441638822 0x16942d0859f023a 0x17462b2879888ff 0x25ec17f8889030d)) (q (w 0x11443b8811302a2 0x9fc14287930ad6 0xb0c3c6833717e6 0x1e5420f85690f1e) (w 0x167c1d582b70ace 0xe740a480d50b42 0x1e642d28013062e 0xcb448c80d48ba7))) (q (q (w 0x3542b285d3099a 0x176604687588ba7 0x2db22f4c5d31589 0x181613e882f0576) (w 0x181430ac3f50811 0x3542e985e90292 0x1e4c0b1878c8c0b 0x1e3c302849d075e)) (q (w 0x159c2b48795083e 0x17a42e9839d01aa 0x58e0a4878b0f32 0x189224ec3e30795) (w 0x29f40b145e9834a 0x3542b285d301aa 0x191c05b83d082c7 0x417f85d70c52)))))))) (q (q (q (q (q (q (w 0x25ec0a881530636 0x1c4c3c4879703ca 0xb0c23e81490b42 0x22419b85a50026) (w 0xb941d8878d0116 0x58c3cb400182c6 0x4c0a485a1043e 0xe1431f862d0b4a)) (q (w 0xcdc1ce859f0002 0x58c17283b10f1a 0x606a85d10586 0x35400085690f1d) (w 0x1e542b380d48003 0x1b32000c2b70002 0x2de06a808b87f2 0x605b8001080d))) (q (q (w 0x101a05bc3e31479 0x221c16240d587f2 0x2a845c1841e8293 0x9f20a9c46f1222) (w 0x2b3467584af0766 0x149c3c5899102e2 0x54e55682a302a6 0x12c419385271889)) (q (w 0x58e27185610ab6 0x58c23784b11889 0x58c2378c4483cb 0x9f42928d24843f) (w 0xc4458582cf0bfa 0x41c377805314be 0x87c0b1846f08da 0x1c9453983748547)))) (q (q (q (w 0x15942b585691952 0x85215bc4e714c2 0x17943ab421588de 0x242a162cd470efa) (w 0x58c15182b7042a 0x35e0f2821f01ae 0x270a0f2c2e91505 0x58c23685690632)) (q (w 0x35e06b85810ace 0x165a10ac3370799 0xd1c0848a5f14de 0xb1c579837114a6) (w 0x74408785690b22 0x11b4257827d09ba 0x35c293855f0952 0x664273421f82c6))) (q (q (w 0x11bc1ba8581043e 0x157c0e78569021e 0x35e0b180d70a4e 0x35a0b1c3370711) (w 0xb6a06bc32902a6 0x9e2f780270006 0x54e279868b096d 0x111a06bc0d70f15)) (q (w 0x14120cccaa70562 0x16dc3e0421f8d02 0xade32083888547 0x1292163cbfb09f5) (w 0xf02167c0bd177e 0x1f3c006871f0b72 0x99c681820b05b7 0xb3c00c810104d2))))) (q (q (q (q (w 0xb96369878d0dea 0xb946b1820b19a1 0xb3c00c8c1101da 0xc3c686d30dea) (w 0xc6665181d485cb 0x346c385610806 0x287401b803300a6 0x33543e888810b6e)) (q (w 0x1f2c17286d304aa 0x82c135814514ca 0xb6a193cd6f0dea 0x99c681820b040e) (w 0x3a216dc32704d2 0x1bd405e832797a2 0x6410880fb0da6 0x9a4133814305b6))) (q (q (w 0xd1c16d8a0c868f 0x3a404080a6868f 0xd1c36980c10dea 0x30616d801905ca) (w 0x6406082450da5 0x13a200cc78d05b6 0x15043b340c188ce 0x84405a42db8f92)) (q (w 0x156c16b8560816b 0xb96336850485af 0x125c2db843714d1 0x107c09f8b5e868f) (w 0x140a1b8c5751886 0x2de451043758c5e 0x132442643b39772 0xf4648287028783)))) (q (q (q (w 0x1d5a223c3f90d91 0xc32233c21d0e1a 0x37ec0c344a985d2 0x217c4d044af830a) (w 0x12c63b685b90eca 0x3ea274c3750d7d 0x3ee13482670286 0x131c14286690a05)) (q (w 0x149610e8436898f 0x253a293c50f0b59 0xc4418982b38566 0x1024159840a8b2f) (w 0x192159c3110626 0x1b7420483f91b0e 0x174e51480008ba3 0x17421b8c57106e1))) (q (q (w 0x1c241e645d1862e 0x400a84fa8baf 0xb9617284888c0b 0x166e0ba859b14a1) (w 0x1422312ca8f0921 0x3362284c53b034a 0x1bc13545a78b4e 0x12a037c20d1a06)) (q (w 0x12ac11046358a6e 0x92612484d68443 0x1ba255c813077d 0xaec59b406f8ad6) (w 0x6cc68e847704f2 0x1bc44d463f835a 0x10440a946598362 0x966658825882a7)))))) (q (q (q (w 0x1fcc3f682d90ba9 0x5fc3d846638fd6 0x1ecc3de87b90f6e 0xd842af4669928e) (w 0x12a338ccf306aa 0x7b413546758a72 0x19dc1668d028cef 0xb3632c80990dde)) (q (w 0xb9e3cc82e70f19 0x10e428b833d176d 0x24fc37b84f309ee 0x1be437885750aee) (w 0x20e426486350e02 0x1324302850512ee 0x57c60180010026 0x11bc37d89f10c6a))) (q (q (w 0x34741d9870508a6 0xb3401581ad033a 0xae0d981eb03da 0xae01582e10ddd) (w 0x1f5a051c3ad0145 0x10219ec7db146e 0xac06681b10496 0x347423789f1059a)) (w 0x1060d681ed0366 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1572993),(3,98967590600839),(5,98967590600843),(6,136352395354240),(7,1094496220117393614),(9,507950),(10,1572927),(11,6775131977774495552084508932653128),(12,1753174),(19,5050916749138959100948054231277710),(20,119309226336310),(21,75264524443927941775343767),(22,131955892535496),(26,8117486230121823314068),(30,2596448044913134028016010284892207),(32,623997044324275586490933944471),(37,16241320050),(39,819742003734659211),(48,11585037196439035723823),(50,138555110064257),(51,131956832059503),(53,74962330121229603585056975),(54,7545972485668620737230982064013362),(55,136902151200951),(56,9335169527058481447069),(62,8929174493463661822102),(63,131957100494959),(64,869294244556415123),(67,128658297176175),(69,16980353216),(75,9187573055923462799541),(80,138554572284025),(81,75263639076759851607670918),(82,117659959279767),(84,12618090910408166268998),(87,981904030141407378),(89,122407096840672632358789126),(90,1121529913448865973),(91,12766142253354638237722),(96,1085494517749383337),(97,4612194984014454939695),(99,11437814574651831443511),(105,136352328237113),(106,16980312221),(107,9335174030109896605774),(109,6936786505969716838540),(113,117110606110860),(114,1982578),(119,132505983975581),(124,136902151151773),(125,106115490021547),(126,1058465223873781963),(127,124804368777350),(128,106115154485405),(129,14905419600110310195234),(130,92918531571846),(131,95117554827398),(132,99515601338502),(136,194621209362531),(139,940945658153299779342303985744),(145,316947410474810426097557692478),(146,1135039612752470235),(147,11142315349115366932527),(148,16711909591),(149,100066833784966),(150,316945899317405285277269049358),(151,1745107),(153,132505983885488),(155,126457663193199),(156,1035945570160394329),(160,136349911883901),(164,16980517080),(169,2596440618179777179426113416839218),(171,8929264569304701395113),(172,2150098843603310626698781677142022),(173,102266125508767),(174,128654740119690),(176,316948317427501595750008479770),(177,103367511526616180657274902),(179,128452353101016640017219596),(181,9150670554528803823816),(184,1121528813870252205),(187,136905372704987),(188,9187347844052834156712),(190,747786513489713456613618483247),(191,916111296626093113730287722546),(199,117659959279639),(204,8560329705974331482318),(207,11585118260682304167978),(209,14832697502),(212,132505983910064),(213,1085473625350701102),(215,623997044361407791259945992392),(218,8929264587446643253417),(219,851282596369686674),(220,1089973376620331187),(221,56826413423925238221193362),(222,14765711567),(225,76171477090079192823234716),(230,134702188298408),(234,8117522242974917017740),(235,9187564022333110149301),(239,1085496718383546573),(240,136905641132217),(242,995409880751382663),(245,1294399),(247,1035929081647349937),(248,2596440617877361176008128568213530),(249,70730683838633239379574991),(252,2535593388461943322483516661948475),(254,136355683942519),(255,113259832270986),(257,623996742093032377854448730280),(258,1053959968669909081),(263,102266997989527),(266,12765664863547799822362),(268,9150449852303505703046),(270,516155),(271,1661898639163637822),(272,75264524660117768534352077),(273,136353402126456),(274,1080992564033593453),(275,1414163272303001642),(276,1414163272303001626),(277,1414163272302936090),(278,1414162721943142426),(280,14497153181),(281,136903694753961),(285,1085497268072161446),(292,2596428236965737206661004799639566),(299,10470244502),(300,75264561580636308535468215),(302,8965946382770263793802),(303,139101174423733),(306,1139516820879220912),(314,76171514204273410609627340),(321,2810231495336859307078945888352322437582929976),(324,896344759624742151614636867626),(325,12322934004626561294350),(326,9187559534128390611151),(329,9150454359204419666040),(330,316950433453550337364362461206),(331,75264524660126564761600207),(333,896306371543924372040243961903),(334,106115490029747),(337,1135020364452995150),(341,316949224417041257690812629048),(342,76473745663680668939780273),(343,549957784193497929607120731413282958934050),(345,13960339598),(346,109412398870107956041179215),(347,15827837887833084313622),(351,16711811273),(352,8356830638134012355363544593268816),(354,6125867125761287662362824324538382),(355,316948317648898581471236177970),(356,262466865186225991416331452422),(357,9335142493917321765065),(358,9187320822455002652810),(359,102815008792711),(360,986403780873633931),(361,1089998118249488541),(362,16712081522),(363,9187523502581048852648),(364,1080990361251618863),(365,1053959972763656298),(366,963870386486886534),(368,139104932995265),(370,316948317427501617192095957034),(371,103372086783084849256923158),(378,1121502422302629942),(380,1117024662808698958),(381,1121528814138884313),(382,12322920481182758551622),(383,12322920481182758551566),(384,12322920481182758518798),(385,12322920480632667160590),(386,1117024664687747178),(387,113260369199238),(391,827014072463315092195213172750),(396,594277717488728188311731126412),(400,1117024663614005338),(403,56826413423925238221234330),(409,145657470238023674397888280710453490106374),(412,16711885004),(414,7505090787060335940274012853846066),(415,626472924366146514227314466984),(416,136355549249665),(417,1135039612752453840),(419,309520677413177292624264413244),(420,319419663222502001200085729327),(421,1053968769527734371),(423,1117024664419311718),(425,995415378779332754),(429,74962256293718157952106630),(430,1058460275534192779),(431,842260551895695494),(434,8634058125027579117706),(439,139103053750487),(440,1044962119693836470),(442,1508776251833040958),(443,8855274888140710928435),(444,8117553784115361456268),(446,972895731106586825),(447,747749033136291575730863915022),(449,12618104419557713788998),(450,12618104419557713788950),(451,12618104419557713690646),(452,12618104419007622332438),(453,12765664862997775466522),(463,122408203798455938494070850),(465,316948317316753594907674402878),(470,136903762043084),(473,76171514204273961841655988),(478,1053962170175971403),(479,1085489020795486384),(480,91277699689437103546294314),(483,76473745663680668939722921),(484,503678053003407286058384147794367854493723),(485,1558296054712647754),(486,1558296054712647706),(487,272379150803069134022225027086),(488,138555109392513),(489,69521389070625237620080840),(490,9298276038911934242894),(491,75264524642109967430238414),(492,925807),(493,103916131229862),(494,136355683680375),(495,14228791503),(500,9150638968851158327395),(510,869298644146520118),(511,76171514199766513923932342),(512,37783396492997435614281784),(521,194620672491619),(522,194621209395299),(523,136355079839911),(525,15705358563),(526,316948317427298932117844934678),(527,16242262243),(529,9150639022733872726223),(530,2535600817311215543840439949131810),(533,118211593576471),(535,9298239980976515457180),(536,38690090835177763229851698),(538,2596428235152164009798323136749582),(539,1860057022767939646),(541,108202698242195238399959087),(544,1121530463809003751),(546,316949224417054772337985437752),(547,139103053463606),(555,132504104689837),(556,1666396741031313443),(559,41875732783973988365225519398541254815),(560,139104395731117),(563,12214329398),(568,1085495617529675945),(573,128658297061487),(575,21436154476303134535663187721095340074),(584,1945625415687979070),(590,1558366973212639306),(594,102815008792718),(595,9187573052624927908041),(596,995409880751382726),(597,132505983983792),(599,6125881982250684582245295167160334),(600,931005871429744064899861381174),(601,1139544860908814513),(602,614091105900292572028834799814),(603,1891582220159533118),(611,316948317169161625720263786518),(615,5050919227134547062969875196993704),(616,128658296782959),(618,936862535571259531),(623,38689980141187678482087983),(628,21270041529271036072468445132751495230),(637,1873567821650051134),(641,1927611017178497086),(642,1909596618669015102),(643,4722911482202070597687),(644,38689869474233485082574874),(650,8486479672687237652682),(654,16712081628),(655,1139547611231748280),(658,1860057022767939643),(659,2596457950851595152252338470355006),(660,1117027414004408500),(662,15790989454375851507774),(674,37783285803524145908678718),(675,517290344804090521445893640713561082110000),(680,316948317648898581472310083646),(681,31133049948876931300982831),(682,2616688361532692657066124222324783),(704,972895730972352647),(705,109411771653779054783848495),(708,4464634545523806371902),(709,4237315833064222388369022851401518292576829506),(713,139104396050625),(714,316948317427298927719261487142),(715,995414828620832910),(717,130307833176253),(721,6774904225824438300009259652792334),(723,109412398897132852944322602),(724,198094285300995605387404460046),(726,316950433342874386968502566974),(728,1523758),(729,37783396492997435882717244),(733,14351864145614343323654),(734,8486466158039661658246),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,38689980154698477364199450),(740,132505044336838),(741,9187577558973267247304),(742,2810167),(743,3547451),(744,131950053294161),(745,12349448321),(746,37783285803524144230809648),(747,104580053358461655569883162),(748,105565330792471),(749,106115221594269),(750,14794739135668052885538),(751,37783285803524144297918512),(752,9187564042676088807631),(753,11142328850567661928462),(754,4722830383871055749134),(755,1135044011537080521),(756,2616715591679679256470698315931670),(757,255041945181199821217651351566),(758,111829918476953285426864178),(759,1121528814004134022),(760,98416962224275),(763,38689980154698477364133914),(765,3547439),(766,968374535870169230),(767,886400735683257500131486654502),(768,38689869474234035106930714),(773,3547447),(774,6937153602757753678477440510976022),(775,1117024661936767158),(778,16980246733),(779,3350845),(780,1089984367172116495),(781,3318087),(782,2596457949944826991557872429269054),(783,14942313105852063088706),(784,15052993570294320398402),(785,131957100691567),(786,316948317427298931567753478166),(787,75264598469620857803808968),(790,3481935),(791,3514703),(793,15680227917992938979370),(795,129203220439095),(796,3383639),(798,3449175),(799,5111783786803820587637561634480296),(800,3514711),(801,7261672156419722481872720093634607),(802,3383643),(803,3416411),(804,316949224417027747441686331448),(805,1540348728224276502),(806,3514715),(807,1558330689328922698),(808,8486497688185728516296),(809,1035908187906162790),(813,9298239976027773534337),(814,3449191),(815,5302108175),(816,76171514195240371220742273),(817,5111761502069724410577208442601519),(818,8633913996085943459883),(819,132506722099376),(820,7505090787060779112545627602010162),(821,1089990971020664967),(822,3481963),(823,2170443156859309931684232843091982),(824,623997044361290687221790572690),(825,7121294492848293650486),(826,16241320023),(833,1116972981198831736),(837,3449203),(845,76171514204247570341306537),(846,118209782210714),(849,13577668395906722750544),(858,3383667),(861,16711868624),(862,8117553800061904306330),(883,16980582607),(899,9150639029324163661929),(902,12550848575),(904,837749804301860922),(909,927821796849270862),(913,981883686357368922),(916,1802321),(918,7121294495048122302522),(922,1116991675178483832),(923,623996742093032377856596467912),(924,1135006073687965820),(1028,1094495120404390089),(1029,12885827633),(1033,14832836817),(1034,13208413754460270772294),(1036,16108011631),(1039,2941231),(1043,1040450275608092807),(1047,14564384972),(1048,13577366650333239566384),(1050,7121294495598012334134),(1052,3481959),(1060,977397681265098894),(1065,136903694680181),(1066,8523413693231168536710),(1067,136354878636151),(1068,108202661326189092844003375),(1069,9150620988537844391975),(1070,136353804632183),(1071,136354878374007),(1072,11142315338119512449038),(1074,1704029),(1077,14020088512500382261301),(1078,132506721984685),(1083,837771247731761298),(1084,8966158069548157419667),(1086,968389382498336903),(1087,16175005903),(1089,76171514204262965718819000),(1091,16175005897),(1093,3449143),(1098,3416379),(1100,1134987379708313724),(1101,105562915291270),(1102,9298028310144627409052),(1103,106115422945461),(1106,16980312271),(1107,1040449725382910154),(1108,16980353224),(1109,1035928531555762310),(1110,136903963386063),(1112,3481903),(1114,1121528813870096557),(1120,12953518129),(1125,132505984000209),(1128,2810191),(1129,8671005660219421343883),(1130,3416445),(1131,1121530459983323305),(1133,113810125070475),(1134,113812004135051),(1138,131955221053551),(1139,126457662529583),(1140,131955221332079),(1142,864778549428609102),(1143,824246153319178382),(1146,864793943463911558),(1148,133055269830775),(1149,108505446021268330797907990),(1150,9298262516566905512115),(1152,3383631),(1158,127243796441494256620191782),(1159,1135022013384884302),(1160,1139547611231748312),(1165,9187528005075795230806),(1167,100066833784975),(1168,126456051982423),(1169,132504104575133),(1170,954877484105007302),(1171,1049465171377447046),(1173,131957100101743),(1174,126457662914671),(1175,8486484121853924925523),(1176,8929260079443331440723),(1177,105565666336851),(1178,113262583472175),(1179,13825998959),(1180,886401642488316187993707167782),(1182,1053929181941653603),(1184,126455112851590),(1187,133056343752823),(1188,34458149440692921592774690),(1189,16108044399),(1190,3383659),(1191,121510599155912),(1193,1040445877024710791),(1194,136351858475181),(1197,76171219020309195453202601),(1198,105565532856492),(1199,8486484158686758821927),(1201,8560329705972183736487),(1202,1117010367815032890),(1206,131955220668463),(1207,16174973137),(1210,1135043456143368307),(1211,3416435),(1213,113262582947855),(1214,120407194837134),(1216,936862532081139847),(1218,111830250545372059864285234),(1221,136904030412957),(1222,1117021362931564587),(1224,132505379938511),(1227,886400735498758529246915125295),(1228,113810125013127),(1229,136904768684149),(1233,13872528070710259392600),(1234,111829992263922432835280951),(1237,11585073225236054728730),(1238,136351656935543),(1239,3416427),(1241,1035947225669755014),(1243,1085497268072218825),(1245,127006881923177),(1246,750227330918927611300604690479),(1248,14698610895),(1249,132505916866767),(1250,1121523863517593781),(1258,8486470663288824971398),(1259,131954280636463),(1260,1099011915177935026),(1261,1085485721589465289),(1262,13893214406),(1263,13577366650333239574576),(1267,1040449725315760270),(1268,995413729243439254),(1269,864793390217551915),(1270,14430109900),(1272,98968060395688),(1273,136352328261805),(1275,12953493680),(1277,1035926881885814886),(1279,14832853192),(1280,869296994879168658),(1281,2028404386284037923462673126735878),(1286,1116998823077920948),(1287,9298244509318241820880),(1289,1094477526070509718),(1290,1769677),(1291,16644751565),(1293,34714767716475112885402438281566097306805923577890),(1294,87421711663243),(1295,136905573728361),(1296,1121528813870317752),(1297,10671513742),(1301,1802441),(1307,111829992268435379989569586),(1308,1121528814205796553),(1310,12765628834750780792858),(1312,963886330949066886),(1318,114852675792886373922201692),(1320,1135037413930541228),(1322,1085497268139204777),(1323,13356005721448725102666),(1324,1121528813870252208),(1327,114363102093451),(1328,126455716831366),(1329,139101174431901),(1330,132504104657065),(1334,14765719633),(1338,12482764855),(1342,16980582608),(1346,12953452601),(1347,128106058088617),(1349,1135028616763613340),(1350,109412078436487),(1352,8486475169637500305608),(1356,136903963369680),(1357,1035929081647349928),(1361,1044962122311065769),(1363,8560329705974331457736),(1366,1121530463808970968),(1367,14497251535),(1368,12953550905),(1369,12952477745),(1370,8671005660219488985293),(1371,1769565),(1372,10671472663),(1373,1802329),(1378,1745104),(1380,136355684073591),(1381,1040450275608510671),(1382,1121528814205984976),(1383,1058460275534569670),(1384,138553096478876),(1385,10671538315),(1387,76171514199766512648708300),(1390,113260301246479),(1391,16175038679),(1396,8117486213078185050250),(1398,10671472667),(1399,10670530575),(1401,8634058125577939419334),(1403,9298244509318241714380),(1404,16175038671),(1406,10671570967),(1407,977398780709626015),(1409,9187573055923462799573),(1411,990879339733221515),(1414,131954348851368),(1415,12618090910408166268950),(1419,981886983818403975),(1421,127558852591655),(1422,127000640020519),(1423,16617195862012337906097615151594356742),(1426,16107610289),(1428,113811735699591),(1429,12953518141),(1430,500916415749506919409726149589796422803490),(1432,139101174210609),(1433,8929206035155875692742),(1434,1085494518957662409),(1437,6937411064062484277705970576605191),(1439,222108463186019),(1440,114852565094406983399596124),(1441,120409073901718),(1442,9150666051479267508390),(1445,9335137988668561154249),(1447,16175038676),(1448,14295236654),(1450,1035934029516808294),(1451,136902151110825),(1452,73148055839996933675032777),(1453,1089990971021205705),(1454,1121502422705299632),(1455,1044962122311057576),(1457,1135039612953878729),(1459,8929264565456209174663),(1460,136905572950073),(1463,9298280542513307295960),(1464,76171514204273961841959128),(1465,9298280542513911234761),(1468,1135041812513890484),(1471,108207457569732895869288486),(1474,121510196502728),(1476,1121530463137759433),(1478,1089990971155439762),(1481,9150666051479267909830),(1482,100067437764751),(1483,1085495066498629805),(1484,13355929156955920621615),(1489,134705007132872),(1492,16980336848),(1493,128106058154153),(1494,8892375600151817486536),(1495,136903761993935),(1498,1117024664621359281),(1499,2089335797133173826439968242941962),(1500,1121530463808970936),(1501,6715331001493094449206),(1502,111829992268435379385229367),(1503,87421510344839),(1504,968387729405624455),(1505,2535600816102142132265419658395682),(1506,14832697501),(1508,819754099772031030),(1509,111830250545372059864416338),(1510,1085481323207401670),(1511,972895730300936330),(1512,56826413423925238221193367),(1513,130870278536229392593797134),(1516,7933045820878834753671),(1517,18777373889419200718953646369133625378),(1518,1040455772025569414),(1520,118208171458695),(1523,1040450824827379878),(1524,1040455773166624934),(1526,8523413693780991590534),(1527,73148498426729117535846534),(1528,761945),(1531,111829918476942290041921591),(1534,16174932144),(1535,11437499272096421175334),(1538,1044962121573064870),(1539,134706416558269),(1541,127008760782983),(1545,117659959222411),(1549,9298244509316563935374),(1550,1121528813870399654),(1551,1040432681274564746),(1552,13577380161131920351280),(1560,111225787599531549741875280),(1562,837768498281513018),(1565,729169),(1567,133055739748507),(1568,98967590600862),(1569,127558852501670),(1571,132506722140336),(1572,886400735498758529248056172582),(1573,109411845440759198718222378),(1574,1035945574924935239),(1575,1094503917638443174),(1576,127008760193063),(1579,7600774715381549973638),(1580,819742553758810166),(1585,12322906976431257542726),(1587,118208171581587),(1588,112712559599764),(1589,9187532497135450030186),(1593,111225898279992691584794671),(1594,8486321992267675230262),(1595,1135026967362044060),(1596,6936818046562083356826),(1598,13577348635934797389872),(1600,1139516821147680944),(1601,1121528814205984944),(1603,134704805904540),(1604,1117024664621359272),(1605,131957033476281),(1607,1080962878159519856),(1608,8892398125847945208020),(1610,1116994968142667834),(1611,1117010367546597430),(1612,1117024664621293736),(1616,106115490046133),(1617,131955691233486),(1619,9298212923638247186507),(1620,8929061902373466046630),(1623,15771877490),(1626,8892199938323725557814),(1627,954878031847325864),(1628,121510733488343),(1630,16711811276),(1631,111829992268435379385491543),(1632,121510599254173),(1634,73148498426729669506531496),(1636,136902151168176),(1637,9298194954321929101383),(1640,101167351849095),(1641,106115557032094),(1642,100615985537171),(1643,1094475325906346131),(1648,131955691249870),(1649,9298217480572309700764),(1653,124806650757288),(1654,111829881506892948957519927),(1655,98967590600871),(1656,810742502202335366),(1658,9298249016208954138736),(1662,930969599633477189230731780152),(1664,7121285483450149871763),(1665,136902151209143),(1666,12322888959833724805134),(1667,711651764051501194),(1668,9187455916698049331334),(1669,12618117945200271351830),(1670,9298262511619103187123),(1675,1040450275608486038),(1676,1035941174596788295),(1677,10604134506),(1678,9298280542513306992820),(1679,9298280542513239957673),(1680,16711803037),(1681,11437499272096421175318),(1683,1053941280395296874),(1684,927840490828922958),(1685,8486430115490425069607),(1687,9187564043226314096808),(1689,136905372475561),(1691,98967590600860),(1692,1121502422369714342),(1694,1121523315305357481),(1695,1117021357562339383),(1698,8634112112688173015079),(1699,747786514375139103323181146126),(1700,128656685785135),(1702,37783396502000237560561704),(1705,9298244509318241558704),(1706,247607957310063223079140941863),(1707,123617129618052973334986786),(1709,8523413693231168536719),(1712,1121529914053157073),(1718,126456051982451),(1720,7261394826717245441077138673819695),(1724,8892353066758370107560),(1726,1117012566570098778),(1727,422000317253601815870578056889876724498446),(1730,9335169500120178032760),(1731,16711811229),(1732,93696215663658443332698134),(1733,131951998935087),(1736,1135043457754038391),(1738,1080966169043017775),(1742,1116994974384054330),(1751,8929075414271926919334),(1754,8523373161384681005198),(1755,9298212957725321977899),(1756,9298244509318174482601),(1757,119310837670039),(1758,131957301584040),(1761,8486353555403318927528),(1778,1117005965338992655),(1781,12618662935181008764995),(1791,136353804845256),(1800,65893320073950822432620682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c26389310709 0x12dc31e868b0cd2 0xb4422f8087002a 0xe74000894704fa) (w 0x2140ce8041076a 0x11b40d88671019a 0x274001892704b2 0x347416685750056)) (q (w 0x6cc0f681ad0766 0x92e49884f48083 0x34141c483370c31 0x1fba168c285067a) (w 0x1f22125c2d10496 0x92c48d87cd146e 0x18f4345862f0cd2 0x542bb84b70a06))) (q (q (w 0x270c5a88317010e 0x143447e8d0d080a 0x42ba80410abe 0x34741d98259128e) (w 0x2140d681b3033a 0xac04e81ed099a 0x54281402b8ad6 0xe7442940418002)) (q (w 0x190434582e709ea 0x12fc19b8041096e 0x1e3447c873f0f1e 0x1e5c0008799002a) (w 0x2140d9819d00de 0x15dc04e802b03da 0x28c13a840c8497 0x3145e280e10086)))) (q (q (q (w 0x11cc051c6cd0006 0x18fc23480a2818b 0x6cc2b58d1d018a 0x92c16681ad0362) (w 0x8bc0f682670056 0x28e684855e8057 0x28c68488fd080d 0xb3412580030362)) (q (w 0xae01586e703da 0x32a2051c0870a05 0x2c32062c13d078e 0x35840b840e1841a) (w 0x6c618d8300835b 0x1d740d9c3df1b0d 0x29641b4896e83db 0xe1a125cbb91442))) (q (q (w 0xe3c4d94259811a 0xb461ed8d02859b 0x4f4678816d1a05 0x8341358023001a) (w 0x384006433d801a 0x157219ec33d021a 0x2c346d7814509fa 0xcf469c8d0304d6)) (q (w 0x27c219ec00d041a 0x72c135813d02da 0x8340fa81f71a06 0x2c3219ec33d001a) (w 0x3721b4c26b027a 0x82c1b4438f8162 0x32a45d5851e8767 0xece105810d0766))))) (q (q (q (q (w 0x6cc151c2a30f75 0xecc119889d076a 0x6ce105810d067a 0xda41d9c5651951) (w 0x43410581b300ca 0x40403841b3867a 0x100c1b784228417 0x15a42b285290966)) (q (w 0x9a4452825f0ace 0x97c647825306d3 0x36141b443c780ca 0xbe403283c70b72) (w 0x2c3217cc1b3067a 0x6ce17c820d0366 0x34e416885d313e1 0xf6c13342d1841a))) (q (q (w 0x16d439c42f9840e 0xbe41b4c735067b 0x21fc20483bf032a 0xb460d982d10652) (w 0xbe4135819513e1 0xb44006820d1a72 0x22d467842d18366 0x7d60fa8a9b0046)) (q (w 0x15b42b78323004d 0x17bc26784e719a2 0x27c45cb88b502ea 0x9e1068b5d03ea) (w 0x9e013819519dd 0x9c0fac1d71a05 0xbcc22184e2804f 0x40456883fb124a)))) (q (q (q (w 0x7c5308cf1024a 0x21fc56284090b2e 0x2bca092c1950652 0xbac24789410686) (w 0x105c189830d003e 0xca4092866709ce 0x29940d982d1004e 0x2d2c45440278366)) (q (w 0xca44528ba90812 0x9e0d98027024b 0x2994230825f1a51 0x1efa168c0270366) (w 0xbe600682eb8b6a 0x9ac0eb81951a51 0xbe41068a651a06 0x9c0d982d10f82))) (q (q (w 0x342b58064804f 0x7da0d9c02700de 0xae1068d390056 0xa4a0ebc06f004d) (w 0x3284168c241067a 0x49469442f986d2 0x299422b82f904be 0x75c0d98027001a)) (q (w 0x1e4c0a98798804f 0x311a0a9c0010f2a 0x9ec0ef41b388e2 0x77e066835e83af) (w 0xafa06bc2e101ad 0x198400042bf864a 0xc3613083c085f3 0x24e20d8c4bd0361)))))) (q (q (q (q (q (w 0x14bc4c2433d8976 0xd7e26183ce8687 0xaaa168c24705a1 0x9e431342ab8a62) (w 0x4b6264812c877f 0x19ba0b5c27702d5 0x14e40f843c1843a 0xa562da829483e3)) (q (w 0x149a1e3c4c11ae1 0x14f426343cf8a5e 0x92625e824887b7 0xf2221c5b70c39) (w 0x130c0fc403d8b72 0x117e26184e883f3 0x10d20a9c01502a5 0x28414144358636))) (q (q (w 0xa0e2358aa28143 0x192166c0250599 0x14c419e42f985f2 0x11c62618c4a867b) (w 0xaaa168c2d10001 0x98409642ab8b72 0xf1e29f83c6825b 0xd1a1e7c5b5079d)) (q (w 0x82419f43478972 0x5fe29b817e8413 0xf219fc4b90885 0x14f422f403d897e) (w 0x54e23d81528887 0x28221ac0510869 0x36d45e740a18a86 0x2fa460582990006)))) (q (q (q (w 0x13fc1c9445f97da 0x11ee6e1889c88e7 0x9a4103819506d1 0x1b8a247c06504ce) (w 0x341f685b507de 0x11ea263c3ef0dc2 0x80c39a82630202 0x123c149857310da)) (q (w 0x29942638a2b08f2 0x1b82149c00d00ca 0x13844fb83691246 0x15cc2b7841f154e) (w 0x10245328a2b0526 0x131c01382f715be 0x1b8a149c00d00ca 0x13844fb83691246))) (q (q (w 0xbdc56f8409154e 0xa4c2da84c7004e 0x15bc20f8db916c6 0x11ee00680650ae6) (w 0x80c10381cb03dd 0x16d4247886d0e72 0x131c51584790526 0x340328a6508f6)) (q (w 0x1f7a0f7c5690ae6 0x9a101c7dd0b6a 0x81e00685a50cbe 0x654134817509cd) (w 0x5060a086e282eb 0xa4e3c285b50f0d 0x118423dc1410019 0x191c05b44619246))))) (q (q (q (q (w 0x218418b85f30812 0x97c69b40b78782 0x11ee2308a6508f6 0x3405b8b3106d1) (w 0x1c8c0d58207004e 0x29940f7847b0202 0xda400640b788c2 0x11ec08085670357)) (q (w 0x36a0f7ca6508c2 0x15c12a80db8066 0x3a4006801d06d2 0x2c46208cd501d6) (w 0x30d40f78d27016e 0x11ec080802705ee 0x6aa05bc46114ca 0x11ec08080b70ad6))) (q (q (w 0x82a05bca6508c2 0x2dc00680650aca 0x1e042dc87848357 0x340d5834083df) (w 0x834062400d816e 0x55a05bc10d001a 0x34106846b0a3e 0x55e0bc800c818b)) (q (w 0x55c05bc0c5016d 0x34106826b04be 0x1b8c2db86dc82f3 0x5e40ab81010357) (w 0x1bc13585d3027a 0xeca103c00d041a 0x34015820d021e 0x34103802b02f2)))) (q (q (q (w 0x82e468838682f3 0x144665825f8516 0xbdc2db87d10fe6 0xa1410543b38b3e) (w 0x1f2c3f680511a0a 0x140414183b30ba2 0x1574009839d0762 0x167c01381450466)) (q (w 0x7dc0428d390b4a 0x6ac0808ca904d6 0x834103802b02f2 0x174c0ab402b801a) (w 0x5e40d581010056 0x32015c00d041a 0x8741ed40e181c2 0x4063c087cb0fda))) (q (q (w 0x341068b0704b9 0xf6c5e286fb02f3 0x9c00683b7073a 0x2f140bc86f4840f) (w 0x20c1db889d040e 0xa0c1da810d00ea 0x34e40a2855d0a02 0x4f40fb80850d36)) (q (w 0x8cc1d8820d04d6 0xac006806f01c2 0x14f4142825e8107 0x5e63be877700a2) (w 0x4040bc821d0105 0x157404285010506 0xe741d88d3903ee 0x4f434d81450b62))))))) (q (q (q (q (q (q (w 0x1bc13580e10466 0xac006820d004e 0xae664800c804f 0xab405b82091989) (w 0xac037800d041a 0x32041c00d004e 0x2dc070406f80de 0x55a037c02700de)) (q (w 0x9946408253018a 0x9c041806f16ba 0xa2a013c00d041a 0x55a037c53d06ea) (w 0xac0ca819703ea 0x1b34006c027001a 0xae00686ee804f 0x20e29a82010889))) (q (q (w 0x1c0a05bcca70fbd 0x1df2062c6fb19fa 0x2832070c7570a7e 0xa141c1410184aa) (w 0x18c01782c882af 0x32c44d402f8036 0x17341c44063819e 0x13140b040cb83d2)) (q (w 0xafc5d1840482c3 0xca40eb844105f6 0x204c5d6417988c6 0x2343b241d786ce) (w 0x1fb20abc157070a 0x276a0fac7bb0bd6 0x7de147899109aa 0x1bd40c783a507b5)))) (q (q (q (w 0x1644507420783d6 0x75c5b8420989c6 0xcdc283420b88c6 0xec443f8650841b) (w 0x4942b3808684bb 0x6442f5425f9032 0x7842ce426580a2 0xae4270847683c3)) (q (w 0xfc4234827c8507 0x102a145c40707ea 0x42c14582838506 0xa2c2c7855a8517) (w 0x18b4181428b880e 0xb0c17f42ad8a0a 0xb2624b8c30857f 0x94c134828b1419))) (q (q (w 0x17da1c4c00d021e 0x65c060440582a2 0x74c00681008183 0x1c0468c81628203) (w 0x1b620b1c6750dee 0x74e36e86e10b12 0x1f643fa817f0fd9 0x102a220c7cb0ffa)) (q (w 0x1c0a230cc891932 0x9c364446b874a 0x275c41840278402 0x15bc00744778f2e) (w 0x123e108889e88f7 0xb7e16f82e30905 0x4d609d81350871 0x4ee64182ef14b1))))) (q (q (q (q (w 0x35e2110c27b0441 0x31d43b342e39b72 0x131e5e284088907 0x2162267c4c506e9) (w 0x4b425b84810cba 0xa1426284cf0606 0x313429e82ac8903 0x1e3400a80010f26)) (q (w 0x4dc3c787950586 0xdec0f3413785ee 0x105432b8d570c92 0x182c28288390872) (w 0x35542fb42ad8922 0x50c4fd437b8b8e 0x28e46238af7095a 0x158413c896f04ee))) (q (q (w 0x2dcc236855b0a46 0x2efc4be4279876e 0x2ca43774415817e 0x277a21cc00d1136) (w 0x31ca236c79713ae 0x10e210fc4bf043e 0x21fa21cc0050006 0x11d623a84790576)) (q (w 0x1f4c3f38cbf0f89 0x31223cc4270842 0x5fc37e40c592ea 0x7920bfc6fb0dee) (w 0x19041c241e585da 0x133e00e8980895b 0x1b2204fc09f10f9 0x8f4366800d1aae)))) (q (q (q (w 0x135636186d70d96 0x11745e181c1055d 0x14bc2dc854b19fa 0x8fa0e0c4a30a1e) (w 0x7040e284d50436 0x1284310861f0c2e 0x16cc1e7868b0946 0x1b3c36186d7096e)) (q (w 0x143c297833f0b72 0x16e4013854c8383 0xf320e2c50f0a5e 0xf2c58780a9005e) (w 0x15cc36a85ed066e 0xbe36d86c30da6 0x3f41d583df114d 0x13c41988acb0153))) (q (q (w 0x1284017806b081e 0x235425e85870da2 0x18e432286b5086e 0x74c0e286970d32) (w 0x1b6c27685b9099a 0x1b84287852f067e 0x1ae25f86c6805f 0x1a5c1d483a70381)) (q (w 0x16e4017806b086e 0x1002017c6e10a5e 0xf8c37080271576 0x2d62017c06b005e) (w 0x229445483f1001e 0xd02035c40b080e 0x1ac1d8836f15be 0x3f619b85e880d7)))))) (q (q (q (q (q (w 0x1b2c07e85650dbd 0x1b24013856b011a 0x1b841ce86d3001a 0x1b541b9800105c2) (w 0x9c03586d2804f 0x235c69b40278ad2 0x16742e9826b049e 0x18ec4bb84f50a1a)) (q (w 0x3f419b8b0f03f6 0x1b7c0d285690daa 0xbbc2b585650d96 0x2341ce859f14fa) (w 0xec4369800d0d92 0x9c1a0833907ea 0x151437f40278002 0x254341406b8e0a))) (q (q (w 0x15bc02541c18136 0x15b402541c58a76 0x28744d641d38a76 0x150400c80ed0382) (w 0x12a11fc53503b2 0x1a0a157c53b0aca 0x15402981c110f2 0xcfe0078ade85df)) (q (w 0x12c42f823f05de 0x14d42a080190a76 0x4a1b9c1d9038a 0x125c18d82490322) (w 0xabc6c883730ffe 0x11c17787bf0586 0x35f40e987f9047e 0x167c381885f038a)))) (q (q (q (w 0x150400c85350b56 0x92629d804b03b2 0x12c1dd800f0251 0x150400c82f70a76) (w 0xec400c41298492 0xbbe1b982af8a82 0x4ec13e84f91669 0xac42398b34879b)) (q (w 0xb5a239caf704fa 0x15b4488809705c6 0xffc510814308c6 0x25e23189110ada) (w 0xbbc5818aad079a 0x7642a0801906e6 0x11ca16bc53b0096 0x2ab4488827d094e))) (q (q (w 0x118c09d83ad1606 0x33bc6758c1c8277 0x4ec1d8809685df 0x150400c853b0096) (w 0x8c5e0409783b2 0x4ee5f48bed123e 0x14d416b80970e05 0x157c10789d8812f)) (q (w 0x204c4f489910a42 0x14fc0ca879285af 0x83c2854373812e 0xdcc09943cd8abe) (w 0x1484291827d13f6 0x106c507846f079a 0xe5c06b828f0ada 0x3c16b82f70726))))) (q (q (q (q (w 0x25c42f853f038a 0x6429d804b0436 0x217c15781d90a82 0x1602099c1d9012e) (w 0x1bea0f2c1e5075a 0x7dc5c2831100a6 0xd144c881e50ca6 0x714007813306a2)) (q (w 0x14ec02585410032 0x76404b885f0a7e 0x641918a988267 0x25c0ec885f0a82) (w 0xf341cb41e58266 0x106c56b83450a42 0x7941d680d70ada 0x14ec02585410032))) (q (q (w 0x76404b885f0436 0x2a6400c40d785ee 0x4cc0ec885f0a82 0xd145484133812e) (w 0x7961d8896f065a 0x4ca0fbc37d1521 0x25c42f80d703ca 0x150400c853b0096)) (q (w 0x3c203409783b2 0x12c2a08019038a 0x150400c83b10a76 0x2aba06bc1d910be) (w 0x150400c83b1077e 0x217c04b853b0096 0x1ee2025c0d703b2 0x3dc4a440d780a2)))) (q (q (q (w 0x14fc0a885a7033e 0x253434285cf0a76 0x29d423341338cf6 0x67e00a800d0e1a) (w 0x101c63b836d0ab5 0x2b7c46589ec83cb 0xabe0a38d52851f 0x75c21f8c910925)) (q (w 0x15e45f38925129e 0xca4562840910fe 0xc8e246844a85af 0x6ca1a2c45b17b5) (w 0x8e455841b3832e 0x35541bd841d06a3 0x12442fd8183030a 0x7ec1bd81e686db))) (q (q (w 0x624134826b0472 0xdb6248860b06da 0x10220bbc1770a39 0xe9412c41a98352) (w 0xdce2cb840a84b3 0x662159c3290565 0x2f320b8c17108c6 0x12ac077437d8522)) (q (w 0x3447a869c875b 0xf36006873e877f 0x61a06dc0db01d5 0x5449b815112f6) (w 0x2adc1d1443f8226 0x42bb89330f1e 0x1e2c1ce800d002a 0x2bf417343a3801a)))))))) (q (q (q (q (q (q (q (w 0xc47a83a30aee 0x10432087950f1a 0xb9e006893711f2 0x107c001843f10a9) (w 0x447c84910bf6 0xe8e3ca8015126e 0x1dc221fc9d710c1 0x341e682e70746)) (q (w 0xe8e2b780e485cf 0xd1e297850f068d 0xdd6261837518c5 0xf36007880913fd) (w 0xbb413a82cb065d 0x18041e182c68597 0x14d428781a50b66 0x11ce006860e8787))) (q (q (w 0x12361f9896f1b0d 0x124e3fa851d0db6 0xdbe0a4836f15bd 0xdbc00c808d01f9) (w 0x1d9c1008149073a 0x1f5a251c001001a 0x392251c4a30ad2 0x36dc25184a78aca)) (q (w 0x1dfc249898d0b6a 0x31ac44f44a38fea 0x1fe469984571a4e 0x128c2b587fb0b6a) (w 0x2bfa251c0010fea 0x135669e844f0762 0x167c5ff80ab03d1 0x17d444581a50b4a)))) (q (q (q (w 0x13543f58d47023a 0x51428f805101ca 0x99c1278d27027a 0x1d9c460826b0ba6) (w 0xc1437387b9001a 0x42db87fb099a 0x36f420181e089ab 0x31ac129838904d2)) (q (w 0x1dfc37e84d50426 0xc1453e80010ad6 0x128c2db87fb099a 0x18f468584a68713) (w 0x14404682bf0c56 0x1dd42d08409062e 0x1de41b78019024a 0x304c0ff44a38ad2))) (q (q (w 0x7fe00680e901d6 0x2c5c1838073014d 0x1bb426ac00d03fe 0xdbc2b484a307f2) (w 0x19944c681ef024a 0xe240a88001001a 0xd7e19b835e8947 0x2ccc02880e50032)) (q (w 0x1de415c82b11222 0xfb41f888a90806 0x2c3a1f8c31707c6 0x15a43bc82bf11a2) (w 0x642b2808d01ca 0x101c1ce83b100a2 0x29f43ba831707e2 0x168433284a30dce))))) (q (q (q (q (w 0xe240a88001001a 0xfdc0a043f18ad6 0xec4032882f15be 0xaec10444a387e2) (w 0x100c1b383b909cf 0xcdc2aa43b980ca 0x15dc104872308a6 0x32d456689fb0822)) (q (w 0x400682d51a66 0x294412281ab09d3 0xe2413585d304ce 0x100c0008019073a) (w 0x13c61f884a30772 0xbcc0d5845709d1 0x641ce838907ee 0xfc425183b90806))) (q (q (w 0xedc1b3827d0002 0xbce1f884a30772 0x90c2cd84eb05f1 0x13c42ac82f304d2) (w 0x128c1dc84030002 0x41dc848f07e2 0x1fc2179c4a307e2 0x1db43df8de50bd6)) (q (w 0x243c2a987f28773 0xdc41dc85b50ede 0xc5c19484e1099a 0x624204821105f2) (w 0x43c12089f704ce 0x256a1dcc001001a 0x19422b8369032e 0x178439144e98002)))) (q (q (q (w 0x190442c8b0f1a52 0x79c30386091072 0x2344fd811d0822 0x115c6758bc907fe) (w 0x342d2859f05aa 0xa8a278c39d0002 0x1440fa44f9915a 0x1dba0fac2f70ed2)) (q (w 0x642db83b3011a 0x7d21d9c001001a 0x3400c83b30ba2 0x341b841f58002) (w 0x62427c81f50002 0x13c432d824304d2 0x7ec27485590426 0xbcc1dc839d0712))) (q (q (w 0xfc400084a30032 0xd2457c8d2883eb 0x32d467583ff13f6 0xee41ce81ab1a66) (w 0x34251801905e6 0x9ac0c485d307e2 0x40fa8267048a 0x1940cb83688693)) (q (w 0x7d413585d30692 0x128c00c82f30772 0x1f020fac3f10002 0x256c13542eb85d6) (w 0x392179c001032e 0x15c4028820306be 0x102c1f183171196 0x115c1b482eb0772)))))) (q (q (q (q (q (w 0x21621a4c87f0002 0x104408e808d11f6 0x7ec1088bc913f6 0x400685a50b3e) (w 0x301c141856286bf 0xa0e000826704d6 0x1441418a6d0bd5 0x624120883513f6)) (q (w 0x341af826b04ce 0xb54276800108ae 0xa0c2478d288507 0xb54276841f07fe) (w 0xe2400682f30692 0x21fc000845707e2 0xf34105428383ea 0xdc40fb42f38ca2))) (q (q (w 0xb444fb826709c2 0x422b800d06d2 0x7dc6dc865083ef 0x221c179896f06c6) (w 0xa0c00c840b080e 0x7d41f8800110fe 0xbb413a806483ef 0x16dc3b442758816)) (q (w 0xa0e000800d0ede 0x101c13a898b0355 0x7dc2b8806504eb 0x15e20fac3f103ea) (w 0x5dc16a81f789da 0x36dc14985b70f02 0xe240a883f103ea 0xbb62b880e483eb)))) (q (q (q (w 0xd2638285b70dfd 0x343b485b90ed9 0x207c1e3435f8002 0xe2650f8363861a) (w 0x15ac1d9c5650371 0x400682670392 0x27ec4de830c8773 0x32d4675836907fe)) (q (w 0x16942cf81fb0392 0x6240ce81f5001a 0xfc60008195032e 0x128e3b785b50ed9) (w 0x41dc83f104cd 0x83c2f888768773 0x34193420f801a 0x83c0e48001046a))) (q (q (w 0x99c17c834902d2 0x6e20b4c3b90002 0x40068565164a 0x28320e4c1690772) (w 0x15ac0e4420f801a 0x9a4000416982d2 0x107a0b4c1690393 0x8d61ff8bb90a02)) (q (w 0x400682470765 0x3a41a443278396 0x8bc0db807500f2 0x5a4000800d064e) (w 0x90c6998d36845f 0xb5427681b9048a 0x5a40e58001001a 0x3a41e841b9845e))))) (q (q (q (q (w 0x90c0db807500f2 0x72c000800d06d2 0x9aa0dcc1b902d2 0x128a157c001055e) (w 0x5a2193c001001a 0x6e611781b9055e 0xb5411a838913f5 0x32d41b48d27039a)) (q (w 0x624131816d032e 0x7d4000800d0372 0x6e611781690396 0x1e412a807504ad) (w 0x340b48247036e 0x2ffa0b4c1b90002 0x22c4445830d1566 0x69411386130c22))) (q (q (w 0x107a0dbc11d0002 0x3423183ff016a 0x85c4aa895a8373 0xff20e5c001001a) (w 0x72c16a8213036e 0x411c81f5001a 0x84c39641cb839e 0x40e781cb0526)) (q (w 0x14720e5c00104d6 0x84c69b41cd8956 0x9ac1208243048a 0xb420e7c0010396) (w 0x90c13581cf12b6 0x1fc20e5c0010396 0x36e40e7c7f30b6a 0x8be000824305a2)))) (q (q (q (w 0x34cc4fd8ceb07fd 0x341218241045e 0x27dc000422f8002 0x7360e6887e846b) (w 0x944275846f13f5 0xafc36c8495062e 0x7343db80510b06 0x184c316866d046a)) (q (w 0x5dc0d287d5044e 0xffc3be87650fd6 0x168416a84ed083e 0x8e40fa8001001a) (w 0x1b820e6c1cb045e 0x8be0008369049a 0x36e411782510dc1 0x16d40e581cf0002))) (q (q (w 0x9441b4422f839a 0x36e411786e3049a 0x40e581cd039e 0xca418841cb8392) (w 0x27ec1088b54839b 0xffc0e58195032e 0x3416a84ed083e 0xbd465a422f8002)) (q (w 0x340e5822f023a 0x17243ae42358002 0x1d8415e82c304fe 0x120c0bb8489087a) (w 0x16842cf87670eca 0x95e16a8001001a 0x123c69484710e45 0x2712131c0010aee))))))) (q (q (q (q (q (q (w 0xbd600082af8422 0x1ce461a857d08fd 0x9fc2e4826305ea 0x121421e8453057a) (w 0x167c20883630912 0x19742f989af05aa 0x16842d281810bea 0x197412b8493045e)) (q (w 0x6042f985f5135e 0x13b420f83ff046a 0x342d285a105aa 0x6240ca8197099a) (w 0x8be0fa80010396 0x9fc0ae800317b9 0xb0c0588303046e 0x400685a1147a))) (q (q (w 0x1fec2da87f882bb 0x191c317815c846b 0x1440c185f30bf2 0x37fc1f1813b05d6) (w 0x2d8c1b884e10812 0x8d400685a50b42 0x107c0fa818904ce 0xb442bb82030ae2)) (q (w 0x40e58195032e 0x12d209dc22f02d2 0x10f4175827f0652 0x17d44d7865d08e2) (w 0x47418684110be6 0x394101813b039e 0x16842cf85710aee 0xc9c0e5818903ea)))) (q (q (q (w 0x102209dc22f046a 0x5761948475141e 0x5a6072833f0031 0x11c41818411050a) (w 0x95e2d083bb0586 0x2b7c18b8d050031 0x139c20542638812 0x80c13188cb13fe)) (q (w 0x574175805104ae 0x17cc2fc89af0c5e 0x6240cb81cf061a 0x40e5832703ea) (w 0x5020aec22f046a 0x1ca41e04141978a 0x15bc20f8b5e84af 0x95c101840909c2))) (q (q (w 0x65c00680510282 0x8d400081cb0312 0x2d8c117813b0526 0x7cc50b413b82ba) (w 0x2b14204827d13fe 0x2d8c09d82eb0652 0x9a209dc22f02ba 0x4ec000859309c2)) (q (w 0x102c15d88a88283 0x4ec0a080010b26 0x34da0a0c1410812 0x50412a8253049e) (w 0x164a0a0c0010276 0x4ec0a08197150e 0x16dc3fa413b8002 0x16dc3ec41418ff6))))) (q (q (q (q (w 0x50416180b702bb 0x5060468282816f 0x72e56e86e70691 0x11220f9c1fb1619) (w 0xf24116422f92c6 0x167c44a89af12ee 0xfe4013422d8b42 0x36f40cd81e10516)) (q (w 0x409d82670286 0x1352013c00104d2 0x50e20383b10ad2 0x50c1f682cb09a9) (w 0x412a82470aca 0xef20a1c6e714fa 0x72c37985a90ad2 0x29f418b81431b16))) (q (q (w 0x4ec0fa85a50dce 0x4ec1a08027804e 0x9c000810d00e2 0xc32038c4a709da) (w 0x8e42f982690312 0x69420881b7045a 0x2d7c0f78321069e 0x4006856b0ad2)) (q (w 0x107c182835f03ea 0x9c23084a709da 0x2013c0710276 0x2fc05b40718466) (w 0x13e40ff80510b52 0x1c41d88403175e 0x9ac0c48d87062e 0xd240fa85a5161a)))) (q (q (q (w 0x409d802700ca 0x2dc1f7837880e3 0xf7c15180510b52 0xc5c0c4816f01c6) (w 0xbe41288d8704d2 0x7d400085a500e2 0x4ec013834900ca 0x9e09d80270356)) (q (w 0x1e1a038ca231c21 0x32a05bc7810b6e 0x167c0468285066e 0xe740f240cb8b4a) (w 0x1234321838708a6 0x182428e88390c82 0xa1406581e90c0e 0x15cc2d2859f023a))) (q (q (w 0x9c2b680e50ace 0x40068019011a 0x14745e286d88197 0x123436840e384f2) (w 0x69407180cb0a3a 0x9c2b680e50ace 0x147424686c88197 0x32e000800d0196)) (q (w 0x32c28e848d0d95 0x1472065c0270aea 0x159c23182fb16e2 0xa5a071c0270ada) (w 0x38c01380cb0652 0x221c1e984068197 0x38c06583b110fe 0xb2a065c0270ae6)))))) (q (q (q (q (q (w 0xec4203840b051a 0x4ee0ae87de81c7 0xa0c00081f301f9 0x2d5c29588d681fb) (w 0xed407e810d0426 0x50409d8275073a 0x32c05b80e30032 0x15cc2b3856d01ca)) (q (w 0x2de01380010aea 0x167c2fd860b1afd 0x32e00085a50b42 0x694071c56d01c9) (w 0x7ec13382410526 0x16942cf81e903ce 0x2dc1938001004e 0x175c10140fd9116))) (q (q (w 0xf8c0b5828f105e 0xc1a09dc06515be 0x15cc335815b05ae 0x2e5409d856d0aea) (w 0x3a407680190162 0x191c07e8085011a 0x9c00685f30bea 0x27dc03283d1021e)) (q (w 0x3f605b83270002 0x11c02882b305d5 0x27dc0c480fd030a 0x19400085a50b42) (w 0x159c01340fd816e 0x1b8a07ec0fd0277 0x44c2da823b178a 0x2dc193811d039e)))) (q (q (q (w 0xdac01a86e28283 0x43c195896f080e 0x5060a084090b6a 0x16d40a0824d0dc5) (w 0x13740d441418002 0x345af414389b6 0x50e0a1848b0002 0x4740e780270282)) (q (w 0x4ec05b80fd064e 0x73c0a180268283 0x2dc07e8327023a 0x138411141438276) (w 0x119405b800113ee 0x2dc193811d039e 0x1704034822882b7 0x52c0a7857f0206))) (q (q (w 0x25dc0c184f709e6 0x18c431485fb0b9e 0xc3c2d285a10b3e 0xa4c0d285a1081e) (w 0x345af832701ca 0x4540788113037e 0x1fa43d688070236 0xc9c08e81cf0ada)) (q (w 0xc5c27281890002 0x138c1948de505d6 0x50c07e813b02b6 0x15d40a080b7004e) (w 0x159c0324069804e 0x1a605b8069004e 0x85c09d85d306d1 0x2dc000800d00d2))))) (q (q (q (q (w 0x3f60d3815880d3 0x3f2081c0b707a1 0xa1c2b680e51356 0x3d4193847d04da) (w 0x61c018818b0602 0x22c444a82ff030a 0x32c30386030c62 0x7fc04680b103ce)) (q (w 0x16942d0859f0032 0xc5c13581fb064e 0x6a419482eb00a2 0x1940348001032e) (w 0x3a2018c0b7004e 0x15d412d40cb8136 0x4340188adf075a 0x1940cb80270216))) (q (q (w 0x40c11c8069016e 0x113c32840318002 0x80a07acadf0756 0x103c2bb84f7066e) (w 0x15b4225829301ca 0xa1405881cf0452 0x9fc07a801903fe 0x18b444a89770602)) (q (w 0xc40f186070c06 0xc9c2d285a10b3e 0x51c09f81fb0472 0x25bc196831704d6) (w 0x6a419482eb00a2 0x1a400081970206 0xc605b802700ca 0x4740e7848b0891)))) (q (q (q (w 0x4fc0a384e50062 0x65c013832704d6 0x1a400080b700ca 0x403281970392) (w 0x9c2b38069016e 0xec458780188003 0x40094027873a 0x1443ae40018b4a)) (q (w 0xc6c1324031801a 0x1a638387f480cb 0x419b850f0aa1 0xf9c25085ac816f) (w 0x1443ba40f58002 0x14438d40fd8ad6 0x114433187b68207 0x79c0118025023a))) (q (q (w 0x334042888b0206 0x3ac07684b70192 0x15c4072841f0a76 0x7ec6a48261008e) (w 0x34a2011c00104ce 0x8c22b810380a2 0x5ec31240238062 0x984284853b034a)) (q (w 0x3f4011413b8002 0x40c56e82430436 0x40e0288d2a81fb 0x5820a0c0510f75) (w 0x165408a8a0315da 0x2b74023877502a2 0x1ed43cf826112da 0x4024804d0f72))))))))) (q (q (q (q (q (q (q (q (w 0x42c0c4805101fa 0x43c018819502be 0x159408580228093 0xc4024853b01ca) (w 0x8e0b68add021e 0x4cc2fd81150301 0x1360a882610d0a 0x1344ef83170d75)) (q (w 0x1ee43e080230eea 0x5044b6815f0312 0x3942b285410032 0xc4024823f0a76) (w 0x1440ca8add008e 0x2c4042813a8047 0x12602380eb01da 0x25b407285750eea))) (q (q (w 0x654018856d15ba 0x1582011c0510046 0xd34072403196fe 0x3f628580e4809b) (w 0x107a099c41901c9 0x13b41ab413b89da 0x50e000854e8283 0x152a0acc0010a91)) (q (w 0x13b41aa415b8002 0x57e00084d682bb 0x16320b6c00109a5 0x1484072416f8002) (w 0x65600084d88317 0x10720d5c4ed11f1 0x284c07241b78002 0x7260008430837f)))) (q (q (q (w 0x10da0e5c4ed1665 0x422241cf8002 0x78e000849083c3 0x13ea0f2c001096d) (w 0x428141ef8002 0x7d6000850483e7 0x2dc2101c0010a59 0x13b45b3421b89da)) (q (w 0x8b627685e68447 0x48a11ac4ed16b5 0x13b444141238002 0x8fe2768bee8477) (w 0x30fa127c4ed16dd 0x4610425389da 0x96e2768cf484af 0x2de2131c4ed1a3d))) (q (q (w 0x426f426589da 0x9e6000859484eb 0x1792141c0011345 0x42c5428b8002) (w 0xa5e00085f68527 0x251a0fec4ed03f9 0x430042a389da 0x28627680a085a3)) (q (w 0x10d216ac4ed1591 0x13b46f542d78002 0xbd6000864885d7 0x1f217cc4ed0cd5) (w 0x13b40da407d89da 0xbfe27683dc836b 0x4b2007c00f01c9 0x13b40d7412d8002))))) (q (q (q (q (w 0xc0627683d4835f 0xb120f8c00103e1 0x428442c58002 0xc3662780e4860b) (w 0x392188c00107b5 0x417240b5816a 0xc86000852485cb 0x19a2193c0010885)) (q (w 0x13b40a9433f89da 0x6b60d680e482a7 0x28a1a0c4ed1719 0x416340a38002) (w 0x1be000806e858f 0x3921a4c4ed0881 0x4103434d88f6 0x5860008160840f))) (q (q (w 0x20a1a7c0011499 0x410640838002 0x58e2768162841b 0x1012105c4ed0415) (w 0x41bd43558002 0xd7e000848086af 0x87a1b1c4ed08f1 0x4062421f8002)) (q (w 0xda66b080e4818b 0x3921b6c00106d9 0x4156437999ae 0xb4e27682d2855b) (w 0xdd2173c4ed05cd 0x42a343758002 0x3961e680e486f7 0xf0a165c4ed0595)))) (q (q (q (w 0x202c2f140018002 0xe266708140870f 0x18ca085c10b12b5 0x4a1d6c1f50822) (w 0x4a1d9c5af098a 0x23540b743b9833e 0xeb629b83ac8777 0xf0e29784550bfd)) (q (w 0x1dfc3be83c70ead 0x5860d28160878f 0x9f613e82f103a9 0xeac1b58c1315d1) (w 0x1024074827d04f6 0xf2605f83ef1456 0x39c0b980330089 0x1d7206ec0dd01be))) (q (q (w 0x2eec1c58b1f1332 0x21404480dd0162 0x19341c183850036 0x6410183370c82) (w 0xeac1b5876d05fe 0x1d8c13d8359076a 0x119c014839d0e16 0x1bac36483c90ec2)) (q (w 0x2c3c31e81e48037 0x26c00c80898a72 0x26ec3b240dd810a 0x6429c8123043e) (w 0x84009819105f2 0x1da418b80ed003e 0x6c1ef875d169e 0x1d845dd80dd0812)))))) (q (q (q (q (q (w 0x1bac36484670792 0x6c13e839d0052 0x1b243758a2b0812 0x7ec59580d28027) (w 0x1dbc3b684010b66 0xf8c40983f91b0e 0x119c014839d0026 0x155c08040138d92)) (q (w 0x111c12a84070966 0x1d6412a826914c6 0x1a9c0b7401b8d92 0x1da40e781e1084a) (w 0x330415381b310ba 0xf8c5e283f706ce 0x1dbc233875b0e16 0xa41ce86c90036))) (q (q (w 0x1d9a06ec76d0262 0x1dbc08b84b1061a 0x1a9c34b867b0036 0x37c52a876881bf) (w 0x6c3b7816f092a 0x102418b8013073a 0x38c33240e78d4e 0x2ba4058822b0e76)) (q (w 0xdac0f18b070b9e 0x2b7c1958b4f10ba 0x1d5c009802908ce 0x2d5c06e8409048a) (w 0x8e4339826b03f6 0x1bac3ac86c904d2 0x277c43583448203 0xc343b384970592)))) (q (q (q (w 0x39c1f383e50962 0x1d8c33d86970d4e 0xa41ce875b0e16 0xf243b087590026) (w 0x4c400d876f0d92 0x1bac20483170eda 0x2eec0238be081cf 0xeac602827d0b46)) (q (w 0x24040e7830d10ba 0x1da415580e70eca 0x28ac20483170202 0x2d5c3ab876d01ba) (w 0x9140fd813f028e 0x9a413582390ce6 0x4c014839d08ce 0x1bac1e487610eb2))) (q (q (w 0x301442e40298d92 0x119c01e85df0eca 0xf63b6801b0ede 0x21841f183bb0be5) (w 0xf418b805b0812 0x1dbc24b80c30eba 0x38c3b3403d8036 0x1d5c39d803d01bb)) (q (w 0x8e43398245027a 0x1b240098a0d176a 0xa465a87690312 0x30c06e403d8eb2) (w 0x7b405e87570e76 0x361c1da8bc504fa 0x32d43b4803d076e 0x4c37587590052))))) (q (q (q (q (w 0xa6364801b0ede 0x38c205822d0461 0xf600d86c90052 0x23541a782b91335) (w 0x101c33e83e3178a 0xf43b3831713be 0x6c20581890ede 0x1da201ec0290d92)) (q (w 0x1b24203803d091a 0x3c0ff403d8052 0x283411c80d90b66 0x1d643ae8769097a) (w 0x2f141f78325065a 0x101c205876d07c6 0x1dbc23386eb007a 0xf601486c90036))) (q (q (w 0x325c42e81cf01bd 0x16cc0fd813f001e 0x9a411c867304d6 0xc943ae84bd0eb2) (w 0x2f141f783170572 0x119c203840b07c6 0x1db4364801b0ede 0x101a06cc03d0052)) (q (w 0x19ca06ec6c901de 0x1b243ac826916ae 0xf406e876901b2 0x93413440298052) (w 0x8d464b8400807b 0xcb43ae8769097a 0x102c5e283ef064a 0x6c3b78467080e)))) (q (q (q (w 0x99c108876d03f6 0xa43ac86c9049a 0x38c10440138026 0x11cc65b88870576) (w 0x31a401a8bc507e6 0x93407c85db03a2 0xa4087810d0d92 0x1d62009c7590026)) (q (w 0xa43648013007a 0xfdc19289ec8027 0x3a014c1bd178a 0x25c6ce403587de) (w 0x366028828a807b 0xa2a06ec0b105a1 0x25ec09b40df808e 0x16c43040e78f16))) (q (q (w 0x3e611a89ec80b7 0x40645483ed07ea 0x14ec0db80ad0111 0x11a42ae40ad811a) (w 0x80413386e10b32 0x14345c4410d83f6 0x2c3c2f686e1073a 0x180c32089771a16)) (q (w 0x97c0868d230c12 0x1b2c10e81a5015a 0x40400c856b011a 0x22c006801b1152) (w 0x6e1fc83ed0daa 0x1e4a045c13b0899 0xe1c0d88433089e 0x87c2fd862f08a6))))))) (q (q (q (q (q (q (w 0x132c00a81e303e6 0xc6c39f84cd13ae 0x1a7406882f8815b 0x7400f81bf0356) (w 0x7c0108047015a 0x26ec10f40ad91da 0xa2c3c982ed0a76 0x8402380150eb2)) (q (w 0x1cfc26689d7003e 0x2b605688ed0636 0x1bc3c9857505cd 0x541df82ed0f1a) (w 0x310a037c4cb05ee 0x17ec22983870226 0x132c00a81e3043e 0xc6c39f84cd13ae))) (q (q (w 0xe8c094878e802b 0x1bc3ac80150a76 0x23b439f80ad1136 0xa2c3c94015808e) (w 0x275c0378759002a 0x23b439f80ad1136 0x100200ac047099a 0x2243ef87dd0402)) (q (w 0x234691406f811a 0x40634581e4815b 0xb1a086c337058d 0x14ec16881f10b0a) (w 0x9a094c1a5066e 0xadc0f9413d831e 0x29601580a4828f 0x3820b7c0771a0d)))) (q (q (q (w 0x2e1420340e18096 0x5bc1898315064a 0x13c0528391071a 0xf7a015c0770056) (w 0xe34205404f825e 0x29602784cf1482 0x2bc1b0815d0745 0x29404e80770816)) (q (w 0xd0a015c04f0056 0x106c07e404f834a 0x50400740a581c6 0x3f60068bd0815f) (w 0x9e40f1810317a5 0x2f145a7410391ce 0x3622097c27b04ee 0x2c41aa4141811a))) (q (q (w 0x8e41bd415d8472 0x7ec13582670312 0x114c22786fa82df 0xbd4089827f0866) (w 0x182c100814104b2 0x14d40f9864103c6 0x150c37a846b03d6 0x320c0dc82e282e7)) (q (w 0x9cc5e541ab87fe 0x5443b982ed04e2 0x9bc0f282e50d16 0xecc29a826104e6) (w 0x6ce2b587af0e82 0x764176813b1a5d 0x1eb4170847d1b72 0x54417241b38366))))) (q (q (q (q (w 0x9cc13785b10766 0x345a0dcc773043a 0x6e20decacb0056 0x1e240d98773012e) (w 0x9c413989a48367 0x6cc07187a6837f 0x101c1ce82ea83a3 0x1e8c1e583e315be)) (q (w 0x1a3c320864d0ae6 0x1e9c138826f037e 0x7460e8853b0366 0x7440f0c5750ee5) (w 0x7d20d9c1b30f4e 0x47421e81d19072 0x7b63a084c903d7 0x7b2101c0510605))) (q (q (w 0x1e9429f827304da 0x8740f041ed8366 0x9840f541e183da 0x7843d384c10e82) (w 0x9b40d987a50a7e 0x9b44cb41b384e6 0x6cc3d484bf04e6 0x7d4316820283c3)) (q (w 0x7ae25f826f04da 0x19b452b85750f4d 0x984139826f03ea 0x1ebc0d987a9097e) (w 0x14ec17641ed8ad6 0x7aa0f6c74103da 0x30c3d741eb84c2 0x1dcc07187a7094e)))) (q (q (q (w 0x6cc3d481ed0a76 0x7ac3a042038e82 0x7ae10181b30f52 0x12fc1308101037d) (w 0x1dcc0d987a90e82 0x9840f9410183da 0x6cc3d48741097e 0xec40de41bf8c82)) (q (w 0x3842a082490f42 0x7ac3cf81ed03b2 0x6f41d5845e8407 0x7440f042098266) (w 0x9840ec82090f4a 0x6cc3d48741097e 0x1e9c08081eb0f3e 0x192a080c1ed0372))) (q (q (w 0x6fc08087a1011a 0xc6c17e41018406 0x1d6c00687888367 0x14345b441018202) (w 0x14ec16381b70112 0x26c04a88988373 0x240028c56837f 0x50a05cc0930172)) (q (w 0x312439341d188aa 0x3aa07bc0f101ee 0x4740a041e180ae 0xfcc1ef41eb833e) (w 0x27b20f6c40b080e 0x67c0c242038c2a 0x60e0cf8182830b 0x61a0c0c19f0301)))))) (q (q (q (q (q (w 0x67c0f34187833e 0x7a60cf81e883cf 0x6da104c19f0801 0x67c0e441b7833e) (w 0x73e0cf81ce8393 0x7920f1c19f03c5 0x67c0f741e5833e 0x7ce0cf81f283df)) (q (w 0xe7a0fac19f03e9 0x4042e042118202 0x87e08085c2843b 0x16ea115c1010c41) (w 0x67c09142318202 0x9860808bb68247 0x1622136c19f0a89 0x67c2d9426f833e))) (q (q (w 0x9ce0cf85d484e3 0x280a13bc19f0bbd 0x67c13c42a78202 0xa4e080829284f3) (w 0x282059c1010165 0x67c15540a1833e 0xade0cf82d68557 0xbd215cc1011659)) (q (w 0x67c0f842c7833e 0xb260cf84ae83e3 0xc4216bc19f079d 0x67c19342e3833e) (w 0x28e0cf80a285cb 0xd5a041c19f0105 0x67c1af42e78202 0x1ae0cf806a85d7)))) (q (q (q (w 0xdb2017c19f005d 0xab2080c101033e 0x67c00042ad833e 0x3d60cf80f48003) (w 0x2da17ac19f06e9 0x67c1c340b7833e 0xc360cf834685fb 0x51a081c19f0205)) (q (w 0x67c1d64147833e 0xc4e0cf837e8623 0x4a2037c19f00dd 0x67c0a04129833e) (w 0x6e60cf81b88283 0x432044c19f0111 0x764070410d833e 0xf60ec803c81c3))) (q (q (w 0xafa04fc09f17b1 0x2bc1a9419f8986 0xafe2608310815f 0x50212cc53304b1) (w 0x3450041418a66 0xb7600682dc8623 0x1472146c3290519 0x12e41e14315891a)) (q (w 0x58629d8160864b 0x8620f5c53103d5 0x24840ab4219801a 0xbae29e82ea82af) (w 0x28205bc533016d 0x340e140a18a5e 0x36e00480da8387 0x12b2193c8130d79))))) (q (q (q (q (w 0x20c0db81f309de 0x1bd2195c201011a 0x27ac3ca416382c6 0xd1e0718d48868b) (w 0x16fa1a7c2010f7d 0xf643cb42318462 0xd5e18d826c86a7 0xb1a1acc3770ed1)) (q (w 0x2ac0f4435f8402 0x2ae0d2853b17fe 0x6941688351036d 0xbe407143518a76) (w 0x1e1c100820886c3 0x279c36843678f0a 0x2ec26584c90db2 0x6021b6c03f006e))) (q (q (w 0x4740a881910bf6 0x1b6436d86dd03c6 0x279c07181cd0096 0x4041d882488097) (w 0x1b440078051080e 0x2141a886d70096 0xfc365836d01da 0x2c405d8037019e)) (q (w 0x1b6a01fc00d0026 0x6441e0804b81c6 0x1b2c36a86d10dba 0x2b7c1d5831704fa) (w 0xd342038a2b0812 0x3ac02980470746 0x288458640cf807e 0x4741d882330db2)))) (q (q (q (w 0x7ec10080ab0dc2 0x6940f181b70c16 0x34009853b0d96 0xeac66081d4869b) (w 0x8d611a8bc483ab 0x754203840b07de 0x3a404280cf069a 0x33e01f80eb0066)) (q (w 0x239c56f82d30da1 0x33c265834712da 0xfe01f80eb00a6 0xca414c8acf13d9) (w 0x1b4436e86db0db2 0x10541b08be0819f 0x319c265871b1a92 0xecc26480cf0052))) (q (q (w 0x11d2067c4cb097e 0x75c4a78197114e 0x2b7c0d483af0762 0x1b6214cc32910fe) (w 0x27040de807101be 0xaaa06fc3df0756 0x1b8436c834d8402 0xba41ce83b1114e)) (q (w 0x37c4f684090816 0x4c14c86dd0322 0xba06fc03f001a 0x1b8c1f5800f0762) (w 0x80c4f684090816 0x30c017804a85d3 0x9d436d404b8dc6 0x12c25381a50ace)))))))) (q (q (q (q (q (q (w 0xec412484730472 0x12a061c4cd0da2 0x101c072801b0596 0x4c36882e90186) (w 0x133406f86cb001a 0x11cc21781c28037 0x30e17c80568097 0x9d665c8071001e)) (q (w 0x1c402b8b170195 0x2b7c13a8a15051e 0xfc06f801b0dba 0x146c28c82b88037) (w 0xb9c3c380df8f02 0x2f84023818501e2 0x9ac5868189020a 0x78c2fd81cf0cf6))) (q (q (w 0x52c0a782a684eb 0x78c2e78229052e 0x1c3c6ca80de8453 0x41400882290f0e) (w 0x20c13a82170262 0x11cc11c800d0506 0x9240e786970cf6 0x44098822881bf)) (q (w 0x1a0c3c287e90e6a 0x954126825101be 0x9f423980b10472 0x131c124812f062e) (w 0xebc1d8882f1982 0x46633839d0756 0x8e40df82710381 0xac41658473072a)))) (q (q (q (w 0xd41f7896f015e 0x3541f183f3178a 0xa400884070816 0xfc067801b18ce) (w 0xba008c00d0026 0x1b8c36e82ed0a86 0x150c2398245048e 0x9c4371401b8022)) (q (w 0x67411b8239048a 0x15d401c8d49036e 0x3c075808507c6 0x334183836f15be) (w 0x14d42bb800311ba 0xe00680130402 0x77a01fc0cb03c1 0xfc06180ed0136))) (q (q (w 0xa6456f800f0aee 0x442bb801b0006 0x2a2c179832e8007 0x2854205856b051a) (w 0x15dc37083b1080e 0x36a001c0030022 0x99c02b803918f2 0x2f412282cf0052)) (q (w 0xe0088003094a 0xee2008c02f0db9 0xfbc07c40038006 0xa401a8bc507ee) (w 0x1bea00dc0030d82 0xaac0c2827f1636 0x1bfc6c586f30362 0x78c229862f0bf6))))) (q (q (q (q (w 0x25b456e82c703e6 0xec438182010a6a 0x6c2038adf073a 0xc1dc86c10052) (w 0x1b8a001c00d0026 0x10ac69140118022 0xd041cd401b8412 0xb1c3cd40358732)) (q (w 0x2b7c22980d312da 0xee42278cb90762 0x14ec076801f00aa 0x209c1ce80030026) (w 0x1404d829f006a 0x2bc2bb8222815f 0xa7c04d8005006a 0x2b7c00a86dc815f))) (q (q (w 0x3b4074800f017a 0x26c00280031332 0x1e5418d83c08187 0x23b43b887970f1e) (w 0x2b7c1dc89d7008e 0xc4cc80ed001e 0x38c061809b000a 0xa7c1cd804d000b)) (q (w 0x3a2026c0af0136 0xe5420380af84a6 0x15cc17c40c38136 0xb1403e809e8197) (w 0xee400f80470136 0x27fc56f89d71686 0x78c2fd83af0136 0xee402a88e70196)))) (q (q (q (w 0x8406183b105aa 0x3b417c804d0006 0xe8c002801f8136 0xc3774005803e) (w 0x1bfa002c005003f 0x8e41864021818a 0x14001889a809b 0x27e00186cc80fb)) (q (w 0x30e1f783c9080d 0xc074809d0d9a 0x7c002800300c6 0x101c11a800e80c7) (w 0x1b34062c82f03da 0x10c0ea40cb8006 0x103444d80438176 0x1400183f718ce))) (q (q (w 0x1f2001c09f13da 0x2b7c18c400598ce 0x1f41fb80ca80fb 0x2ec46d8a1d0066) (w 0x18c04f8003000a 0x1605783968007 0x8aa001c003003d 0xa2c1dc401f8b8a)) (q (w 0x143c0ac4033808e 0x27e06289ec80c7 0x2be156890d03c9 0xe4c0fd827f0061) (w 0xc6042802b03ce 0x1d9205dcb63154d 0x3163ae87610246 0x1eca037c06f0025)))))) (q (q (q (q (q (w 0x23431e80890c1a 0xb8a044c0c503ca 0x8e406e40c5811a 0x25dc1ac83488197) (w 0x33e151862303de 0x35607980f1030d 0x2bca06dc2830fd1 0x2a40de40dd8952)) (q (w 0x53424f84848153 0xb7c24c816c81bf 0x306c39b81cc81e7 0x257451040f98652) (w 0x6640b883d714b2 0x26ec163412f88c6 0xe943df41318226 0x5c61698ade82b3))) (q (q (w 0x13cc3ef850f0fb9 0x6761948422830f 0xb84006813b07fd 0x27044ff88ac837b) (w 0x95c58e81b0837f 0x28ac19741c1830a 0x5640e841cd8812 0x1eec3db87bf069e)) (q (w 0x624019837282b3 0xce19481a90812 0x1e120a1c2010285 0x1dd20d4c11d0282) (w 0x283a032c77d00ca 0x10246ff81d18576 0xa644e081770ad2 0xd343c241d58652)))) (q (q (q (w 0x6720f0c77d0f02 0x1452114c3150052 0x102406e83730616 0x376194829910fe) (w 0x89211ac14f0609 0x1c1400684950356 0x3a406382668357 0x58403080b10472)) (q (w 0x32c0744061834a 0x7a40fd808504ce 0x2cfa065c1a517fe 0x8960948ced0166) (w 0x62c11982cd1091 0xc440fd80a5161a 0x214015807303ce 0xb2402380eb01da))) (q (q (w 0x574134402b8772 0x9e4023818901d6 0x5440f185fb0626 0x16602c816680e7) (w 0x29650d8861047a 0x1c440aec11d0195 0x2f820b3c53b0ca6 0x1ec4ea418b85f2)) (q (w 0x62c0b3809501d2 0xee429d81e30c16 0x1de44af80ca80f7 0x14ec0f1860b001a) (w 0x9360e4801882cf 0x6a129c1a50391 0x6420986571aae 0x434279823d0662))))) (q (q (q (q (w 0x10a428780010686 0x1a2c0f1860b034a 0x61a11ec53b03ca 0x61e0d2853b19da) (w 0x118c43682af05dd 0x55411842559a66 0x1f0414480df0a2e 0x13cc27b833b0ad2)) (q (w 0x104408c8121067e 0x1ed438c81a50196 0x78c30587750f6e 0x7bc4d781e50d16) (w 0x1fe00c853b00fe 0x1bcc38182070df5 0x1ca06fc2e1001a 0x5561dc8121823a))) (q (q (w 0x8c63ee82010159 0x7a0a1c1430f09 0x5b4160849b0552 0x144c00c8203062e) (w 0x3cc279817f0a22 0x6942b48119102a 0x1b9437c8325127a 0x19ec37e84550dda)) (q (w 0x794345865d039e 0x1bec25d81ef135e 0xe741af401f81c2 0x39455d40f3914a) (w 0x81c10082030556 0x38400f80f30de6 0x3437d84550976 0x7e37f87030ace)))) (w 0x32a072c3a50655 0x173c30580611a8a 0x38403280f383c6 0x233))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,309521584070634994201329623095),(1,215),(2,8154433776307305365619),(3,98967590600839),(5,98967590600843),(6,1581239),(7,995415378846400626),(8,1135043461646614643),(9,1490998),(10,7084391984855759577201),(11,6775131977774495552084508932653128),(12,1753174),(13,51511946074702875080516385136190095415),(15,626472622134691615518024253495),(16,7626810007715084200239888692305976),(17,7600927850414807048207),(19,12618694462029278437398),(20,14430101661),(21,1900520476650168476825689921365693970614499822639379832870),(22,131955892535496),(23,1116978477884399729),(24,3992255382048566407686267835586610222437163046),(25,132505043525687),(26,8043748798918967836787),(30,1117025211222253623),(31,968387180253888650),(32,235308374212718),(33,8006855314620443500683),(36,48059044576246861186588687),(37,9298276037811550765212),(38,6973432276343803748459),(39,111830250545370408382062647),(44,1052281677378345610961861558287),(45,11142315350214878560303),(48,6369444196707518827883956657381423),(49,113643639274794003626524760),(50,569514684613682829866589151279),(51,131956832059503),(52,9150666053128802877545),(53,76171181784510638083342416),(54,7545972485668620737230982064013362),(55,623996741244247900056837619799),(56,8043618173089699971210),(57,477892914319413523803053350950),(61,313096003391376679762669686751029265023031),(62,544758604760038459029297774732),(63,2676407966338758599947234434083547316522434615),(64,869294244556415123),(65,544999333968937015),(67,128658297176175),(68,4665494012963407479791941919113303),(69,8634121188616502034547),(75,132499137585207),(79,119861197504669),(80,623994323835055808990247845944),(81,1927669298811748470),(82,1432403508107330042181900375915180327583513747116402656373032150712354),(84,129208120172751),(85,1396179110363324454),(86,11437499287489785298999),(87,11053922031468704976763639736124244695879919124514),(89,14942272559708702466054),(90,1121523863517569138),(91,37783396492997436285608023),(92,927842139223859347),(93,623994626214584628575316132046),(96,1085494517749522601),(97,120408738357405),(98,463919145969901623),(99,11437814574651831443511),(101,6288024870046337267467098356375590),(103,4868357730336064831845895062315120),(105,136352328237113),(106,1360147563759820814),(107,1053955569616281615),(108,463914196019839023),(109,1693489807252824152),(110,8892384612299277197505),(111,76473450457214399169437854),(112,126456320417847),(113,1925234),(114,4464643553823042494519),(115,70730646931632093450993711),(119,132505983975581),(121,38884584308810543486069907831453573167),(122,37783285817038243728416845),(123,108207346889268452538310691),(124,76171477306278366437564558),(125,106115490021547),(126,58337607614449670245531799),(127,124804368777350),(128,32070018995021360296151921829590777870),(129,69520835506119552469950506),(130,92918531571846),(131,95117554827398),(132,99515601338502),(133,9298244509315087335593),(134,35667591841231097664561202),(136,194621209362531),(139,940945658153299779342303985744),(140,2609500282237186028022907500954797106908291119),(144,3914898754104635587018803112239151),(145,4243215057748501389391),(146,16980517071),(147,11142315349115366932527),(148,309519770497352560928461611034),(149,100066833784966),(150,463901001343385614),(151,75264524642109967228846272),(152,571988144442560162220330123303),(153,129208120270962),(154,108203214782563297027104809),(155,70730646931632092510543886),(156,1035945570160394329),(157,15705333875),(158,846826250510321917073491386459),(160,1396182410777255974),(161,931005869806142351089466818615),(163,4353927045188724244502),(164,16980517080),(169,70730646814485720540799026),(170,477892914319413523806006239287),(171,103371643899028217363316815),(172,7626800101776549234978573588742199),(173,13872496543863466164280),(174,51511499735419594895090493924953219119),(175,13577312605488510795824),(176,4243233054552609906714),(177,846820508149572248926470168598),(179,38219726922011003491488329727490842671),(180,1085487370789077078),(181,1117025214175879373),(183,7708226831591831828404251013251129),(184,1085494518218989683),(185,963857189796954167),(186,132505111371949),(187,16712081627),(188,1121528814138876111),(190,747786513489713456613618483247),(192,11142328842871013457958),(193,11142328842871013457934),(194,11142328842871013425166),(195,7505115550092362003010017387044919),(197,981902926938169459),(199,117659959279639),(202,13577312605488242360368),(204,8560329705974331482318),(206,9150670556727625826511),(207,12322906976431257542670),(209,14832697502),(212,767597784620404591460509737007),(213,76171514168239664714203245),(214,1121528813869965426),(215,623997044287575774020696080499),(216,1504264403250888718),(217,12322934008474315079750),(218,8523413677836462268531),(219,4353927028144481910806),(220,5050604750767119311708061060972566),(221,56826413423925238221193362),(222,9187564044875917172851),(223,136903896195272),(224,61151262878699353175408754080036020238),(225,9298276011972557668508),(226,14697816119),(228,544996033890279474),(229,8043753311868605218931),(230,131956160970956),(231,27716927598),(232,76171219020328989414260937),(233,15771557943),(234,1085496167755276481),(235,1085495068377948360),(239,102815008776326),(240,74962256289192564199211063),(241,28991996014),(242,28186689646),(243,11437512781245968597014),(244,11437512780695877238806),(245,11437526317885521584175),(246,14497210525),(247,27918254190),(248,4243246583495850123290),(249,28723560558),(250,28455125102),(251,1135035763589070963),(252,309520677302469796687564628027),(254,136353804116083),(255,963883582908260506),(257,16980304080),(258,1053959968669909081),(259,7896026205549409132623),(260,4612231017211601027128),(261,76171514199764863985188979),(262,4464634546622512685111),(263,136352395395252),(264,14942407690241203429452),(266,12765664863547799822362),(268,1116993322700849286),(269,76171514199764863985320051),(270,1823976541990764550),(271,1841990940500246534),(272,9187564045424532250829),(273,8523233532200489115763),(274,4125808022021509517354526219082581796456775686),(275,1414163272303001642),(276,1085496167688167581),(277,1837523629186318408),(278,1135044009322422387),(279,1044962122311057585),(280,767597785801050257024663117879),(281,136903694753961),(282,34760675863359422613110795),(285,76171514109684623221391475),(286,314441678676837601050931217569038117298210),(287,69520097640877802478682227),(292,16643973175),(293,1121528813870055600),(294,963836848093192242),(295,9298280537015010918515),(297,4464630040273837580343),(298,136905372786881),(299,1657386792259280944),(300,1540297598853234743),(301,9298239943588489093232),(302,9187564042676223008968),(303,16980426863),(304,255045873156951779398740230154),(305,9298280536463375671411),(306,1135041810835865715),(310,4612217505313006092368),(311,544999334170386520),(313,4612217505313005887536),(315,4612217505313005895728),(316,4353927023745898463270),(318,66498742439654141413531802),(325,463901001410535438),(329,63140865388219903370051416335550390344),(330,37783396492986990186659862),(331,4353927030343773536282),(332,132505581248705),(333,896306371543924372040243961903),(334,106115490029747),(345,16174932110),(346,109412398870107956041179215),(347,508963939410370607),(351,517973337956999210),(352,8356830638134012355363544593268816),(354,747786514375157185341655736334),(355,4464643551073860780088),(356,747788327911460520292608425998),(357,75264487703579775886540915),(360,4243246565901516333082),(361,1040453024387145843),(362,136354877857907),(363,4612231017211601191004),(364,1080990361251618863),(365,1053959972763656298),(366,963876433800839302),(368,139104932995265),(370,3948067152569081397327),(371,2393596710264899259083445711986714),(373,32342566095827116572925966),(374,1532018),(375,9187564043223227007144),(378,4353913536588731244614),(381,1121528814138884313),(382,11142698173778813566990),(383,136351656632435),(384,9298276019114752237646),(385,12322920480632667160590),(387,113260369199238),(390,4612231017211802509372),(391,827014072463315092195213172750),(393,91277958146518317667762190),(394,16712081565),(400,227057070882875),(401,71637525826843542858285222),(403,8080651302515938771098),(405,36574359992918364182470711),(409,145657470238023674397888280710453490106374),(412,16711885004),(414,13208413754460270542886),(417,13651153631026661179442),(418,1053947878403596331),(419,113257348980783),(421,1053968769527734371),(422,544997684231733303),(423,1117005962520502327),(424,58334914042971209171419158),(425,16107700335),(426,35667370444245926192472090),(427,4612217505313006092367),(429,74962256293718157952106630),(430,1058460275534192779),(433,13651572516919498924133),(434,8634058125027579117706),(435,623996740063354535414136782903),(436,1121528813870260338),(439,16980517079),(440,1044962119693836470),(441,121509995208846),(444,824250001945419890),(446,1085494517682487497),(450,12618104419557713788950),(452,8855419056111653896307),(455,990878239617548315),(465,1794162),(473,909419),(476,46),(478,1053962170175971403),(480,264946674421302480245042307086),(483,7261682063565781206096727329161263),(495,14228791503),(500,9150638968851158327395),(511,76171514199766513923932342),(521,194620672491619),(522,120407194837127),(523,136355079839911),(529,9150639022733872726223),(540,13893034119),(541,108202698242195238399959087),(543,91282754682809839562121230),(555,132504104689837),(556,1666396741031313443),(566,111230030706461119770918959),(568,13355924648408021327914),(569,136355549552828),(571,111230030706461119770910767),(583,136902151200949),(590,1558366973212639306),(595,2072690),(616,128658296782959),(650,8486479672687237652682),(654,16712081628),(705,109411771653779054783848495),(715,995414828620832910),(734,8486466158039661658246),(741,9187577558973267247304),(743,3547451),(748,105565330792471),(750,14794739135668052885538),(765,3547439),(766,968374535870169230),(773,3547447),(781,3318087),(785,131957100691567),(790,3481935),(791,3514703),(795,129203220439095),(800,3514711),(806,3514715),(807,1558330689328922698),(808,8486497688185728516296),(809,1035908187906162790),(814,3449191),(837,3449203),(849,13577668395906722750544),(861,16711868624),(883,16980582607),(1033,14832836817),(1036,16108011631),(1047,14564384972),(1066,8523413693231168536710),(1067,136354878636151),(1069,9150620988537844391975),(1072,11142315338119512449038),(1074,1704029),(1087,16175005903),(1101,105562915291270),(1106,16980312271),(1109,1035928531555762310),(1112,3481903),(1129,8671005660219421343883),(1133,113810125070475),(1134,113812004135051),(1138,131955221053551),(1139,126457662529583),(1140,131955221332079),(1142,864778549428609102),(1143,824246153319178382),(1170,954877484105007302),(1173,131957100101743),(1174,126457662914671),(1175,8486484121853924925523),(1178,113262583472175),(1182,1053929181941653603),(1189,16108044399),(1191,121510599155912),(1193,1040445877024710791),(1198,105565532856492),(1202,1117010367815032890),(1206,131955220668463),(1210,1135043456143368307),(1213,113262582947855),(1214,120407194837134),(1222,1117021362931564587),(1228,113810125013127),(1239,3416427),(1243,1085497268072218825),(1248,14698610895),(1259,131954280636463),(1262,13893214406),(1270,14430109900),(1273,136352328261805),(1277,1035926881885814886),(1279,14832853192),(1291,16644751565),(1293,34714767716475112885402438281566097306805923577890),(1297,10671513742),(1301,1802441),(1310,12765628834750780792858),(1327,114363102093451),(1346,12953452601),(1349,1135028616763613340),(1350,109412078436487),(1370,8671005660219488985293),(1372,10671472663),(1378,1745104),(1382,1121528814205984976),(1384,138553096478876),(1385,10671538315),(1390,113260301246479),(1391,16175038679),(1396,8117486213078185050250),(1399,10670530575),(1414,131954348851368),(1415,12618090910408166268950),(1419,981886983818403975),(1422,127000640020519),(1423,16617195862012337906097615151594356742),(1428,113811735699591),(1437,6937411064062484277705970576605191),(1440,114852565094406983399596124),(1442,9150666051479267508390),(1447,16175038676),(1451,136902151110825),(1455,1044962122311057576),(1457,1135039612953878729),(1481,9150666051479267909830),(1484,13355929156955920621615),(1495,136903761993935),(1502,111829992268435379385229367),(1518,1040455772025569414),(1526,8523413693780991590534),(1528,761945),(1531,111829918476942290041921591),(1534,16174932144),(1551,1040432681274564746),(1565,729169),(1576,127008760193063),(1580,819742553758810166),(1585,12322906976431257542726),(1587,118208171581587),(1598,13577348635934797389872),(1603,134704805904540),(1605,131957033476281),(1610,1116994968142667834),(1617,131955691233486),(1623,15771877490),(1630,16711811276),(1632,121510599254173),(1641,106115557032094),(1642,100615985537171),(1649,9298217480572309700764),(1654,111829881506892948957519927),(1664,7121285483450149871763),(1669,12618117945200271351830),(1677,10604134506),(1680,16711803037),(1681,11437499272096421175318),(1687,9187564043226314096808),(1689,136905372475561),(1691,98967590600860),(1695,1117021357562339383),(1700,128656685785135),(1702,37783396502000237560561704),(1709,8523413693231168536719),(1718,126456051982451),(1731,16711811229),(1733,131951998935087),(1738,1080966169043017775),(1756,9298244509318174482601),(1757,119310837670039),(1791,136353804845256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1df43c28455078d 0x197400680f30f02 0x5b631180e103ca 0x7e00f817f8772) (w 0x17ec03980d70591 0x25940f040d783c6 0x9d612c87f884e3 0xa0e6c58add0515)) (q (w 0xec420382cb094d 0x348436042898d76 0x129c03b8388851b 0x9fc1d883990726) (w 0xc6c1728c630032 0x15a437b828d0de6 0x18bc37f86fb0dfa 0x3842b3862303e6))) (q (q (w 0x2261ce808880ef 0x6406781190771 0x188c00686e70512 0x1dc2b384a70ad2) (w 0x1c0c100802080ef 0x1bec25d81cf0d2e 0x8607180e10dfe 0x1e143ba84550875)) (q (w 0x42067c7810efa 0x32c13841198052 0x3840f1860b023a 0x1fcc2878bf68513) (w 0x59c144877d0fe2 0x1a2c1dc81190032 0x384010881903ca 0x65461d82c68233)))) (q (q (q (w 0x73c33d84550402 0x79c1008784832b 0x43f942898196 0xa2408e885b0efa) (w 0x2b4c04284730472 0x341dc807b02ce 0x19c0f1860b0042 0x13c3f9400181c2)) (q (w 0x13e3be87f1125e 0x13c1dc815d019d 0x182c01080010032 0x794345865d03c6) (w 0x2ef2000c0e100ce 0x1bb437d893d12ea 0x1a2c0bf802181c2 0x13e070862303ca))) (q (q (w 0x1cc3fc81950fe9 0x13c1d1407b823a 0x7b41ce834c819f 0x1bfc37d87030d82) (w 0x1a40c680ae82bb 0x1ec39587f90fea 0x1a6311811d00e6 0x286c13b805910c1)) (q (w 0xb6411c849702a2 0x1c9c3f887eb0fe6 0x36c03484730fda 0xa41ce801904e2) (w 0xee40b6804b03da 0x78c2fd81f502ba 0x73c35386970cf6 0x38431181ef135e))))) (q (q (q (q (w 0x115418d806a80b3 0x1bec38186fd0de6 0x47406b40698dfe 0x1e1c1ab877480d7) (w 0x1ae03583b880f7 0x101c1ce81e10c46 0x1a4067804f001e 0x353206dc0e100b2)) (q (w 0xad413b845d0326 0x1fac3f982c10106 0x1fb43f887d50f6e 0x10241ce831701b6) (w 0x26bc0e7800f080e 0x38402c862303de 0x9d2027c04f019e 0x7cc320828502aa))) (q (q (w 0x640ac827100d2 0x73c34b8059009e 0xcca034c0e10c46 0xf9c2438b3b0502) (w 0xb0c24b825902ae 0x1fac3f9813903f2 0x1fb43f087f10faa 0x9c40ac80f700d2)) (q (w 0x164067804f0032 0x1a5c0f986410c5e 0x26bc0f2865d039e 0x384006862303de) (w 0x1bec14183b8809f 0x2ebc0184059851a 0x1c458b8a5f014e 0x11c0758a2301da)))) (q (q (q (w 0x4740658d950516 0x78c305800d1a42 0x206436c81e50cba 0x34842b980e30772) (w 0x362018c05901c2 0x402034c7751b2a 0x101a038c0b100a2 0x33e1d886bb0596)) (q (w 0x1e0406780650031 0x1641dc811d0196 0xc403381e30c16 0x3c203406581c2) (w 0x19407140d98762 0x7fc058812880cb 0x19c02c80cf0032 0x15cc3ea877d0062))) (q (q (w 0xc607180650fe6 0x6241348b5719a5 0xa3437986ff04e6 0x38401887050dfa) (w 0x27041db81be80b3 0x1a603483b880cb 0x1ee2061c00d0185 0x3cc1dc407f80fe)) (q (w 0x188c02c806500d2 0x348a034c03101c2 0x9cc0468189150a 0x1df43f687eb0fe6) (w 0x33c034801900fe 0x78c30580650746 0x16407080310c46 0xac06586ca80d3)))))) (q (q (q (q (q (w 0x188c0f1860b0bf6 0x47436c402b81c2 0xc469083b90056 0x10b40d9402b80b2) (w 0x1dfc03d82c3056a 0x1e043c387790eea 0x3ac58b82dc80ff 0x18bc035807e81b7)) (q (w 0x188c0f789af03e6 0x1a402c80e10062 0xa6c1dc40598056 0x1edc3f587f300d7) (w 0x1643be87ed0faa 0x7bc4d780690056 0xae07080310c46 0x1fe202cc0c50ee9))) (q (q (w 0x164090806983d6 0x38404381e30c16 0x20432940598772 0xcc1fd805513f6) (w 0x102455a8597032e 0x2ff40ba835d158a 0x15cc194829910fe 0x20bc196865080ff)) (q (w 0x31656f816b13da 0x13240d480cb01c5 0x182c00c83b9023a 0x1fc07081e3018a) (w 0x402062c3b90992 0x372079c08d0162 0x3c56f40dd83aa 0x1bcc1d1820701ef)))) (q (q (q (w 0x794345802101ba 0x38437d870309a2 0x8040f34021801a 0x11c0bd80ed010a) (w 0x62408182c5131a 0x17ec06183b90386 0x37404381e30c16 0x406070800d0042)) (q (w 0x1dfc51e8aef05d5 0x330407741038ef2 0x14416240ef95be 0x1b440e183b90312) (w 0x21c0f185fb01de 0x4a6070800d01ba 0x4740d4807300d1 0x641dc81e30c16))) (q (q (w 0x37404380e10252 0x2b440d140698042 0x4a618a851d02ee 0x88465e413985c2) (w 0x193410a41558652 0x7fc0f981670162 0x97400c815511ce 0x38c1dc83e31516)) (q (w 0x4e418a851d02ee 0x1df20aac2e101c2 0x48436d41038206 0x6436881030db2) (w 0x28c12e864d0772 0x5dc1f18a8b010e 0x4e418a851d01ba 0x21e17080e102aa))))) (q (q (q (q (w 0xa4051c20d0031 0x1bdc11e802f11ca 0x159c38289750ae6 0x1bfc37686e50df2) (w 0xbe657847d0e06 0x804081c2090745 0x15a44e08705073a 0xee46c5817c8243)) (q (w 0xe8c02682688273 0x15a438282730312 0x1c0c37f81210de6 0x136124892b0dfa) (w 0xa6360802902e5 0x129c09d8b930395 0xc5c65182f504fe 0x1bcc37b86fd0406))) (q (q (w 0x129c12987028243 0x13401481210032 0x1bb4381892b0492 0x48403587048243) (w 0x13437b80290de6 0x1bf438186ff0dda 0x92449581ef135e 0x1ae4958138809b)) (q (w 0x832090c32b0f09 0x1e1c3c287790a1e 0x8e405982d08273 0x104c32a84730462) (w 0x32c0c380f10236 0x794305868b0272 0xee400c824903c6 0x96c10687d88167)))) (q (q (q (w 0xee405984bf0ffe 0x15cc05480190ace 0x2ce071847d0852 0x3c600c89650241) (w 0x10c07fc0ff06b5 0xb4c633809f080e 0x15cc2b3818b0022 0x76c587413981c6)) (q (w 0x104c32a82110412 0x143c05b80f5021a 0x1e043c387850ef2 0x114205bc1f30c82) (w 0x44c6ad8855151a 0x2dc0c380cb081e 0x1a2c09c801906c6 0x10a40f181e50c16))) (q (q (w 0x15cc059847d0492 0x6205bc56701c6 0x25d45fb40f58006 0x4e602988d2821b) (w 0x3c20aac3370371 0x78c2e7860b00c2 0x17402d4157898a 0x874058823480b7)) (q (w 0x176042808f01d2 0x4ca011c02310c1 0x1fe2047c40f030e 0x1941ce8d3f0412) (w 0x822099c7fb1382 0x1de43c28b0f03ba 0x14ec0f986410f0e 0x87419d838482b3))))))) (q (q (q (q (q (q (w 0x53c209865500ba 0x60c08d8159030e 0x35602380d5030a 0x50c12c8b1d0281) (w 0x50e3c28541192a 0x504098c27f0261 0x34fc13a820502b3 0x1141b5838e82bb)) (q (w 0x236c0f683f306aa 0x11cc025823904a2 0x108c50b83df0772 0x1bdc146810c808b) (w 0x79434585731a36 0x3d42a086ed0ace 0x464071404b88fa 0x12c2b9856700fe))) (q (q (w 0x4340438030821b 0x62406a410d8ace 0x2ff42048373073a 0x2cc19483b910fe) (w 0x17ec0f9864108fa 0x159c0f2868b03c6 0x10a407a85410ae6 0x356025810d01c6)) (q (w 0x46c209805d0ca9 0x1b2c0658ced1a46 0x2c3419b81fb08b2 0x5e413186d50772) (w 0x10a407180d51a42 0x78c305847d021a 0x15cc2b381e50d16 0x12e07a85410096)))) (q (q (q (w 0xa43608d210e05 0x18419587f88053 0xe74253812100bb 0x182c37388a50772) (w 0x150402581e30b9e 0x13a06ac02901ea 0x50a086c0dd0056 0x7cc32081cf0d2e)) (q (w 0x3d42a081e30c16 0x46602580d5021a 0xe8c1dc80610265 0x15040f185cf0c16) (w 0x12c06a802901ea 0x19040ae87f88237 0x15040f1860b03e6 0xc08c811b008a))) (q (q (w 0x35408680f50a82 0x672022c0290096 0x12c001804503aa 0x21840c886dc808b) (w 0xee436580470db6 0x3484032825501b6 0xa406a810d008a 0x12c0f185fb0006)) (q (w 0x1bd2014c0f50a82 0xcc40e482010036 0x1a2c65781a50686 0x1c140f181e50c16) (w 0x18dc37687030ace 0x101c1d8813c8037 0x1b046c3822d0346 0x190400685730dee))))) (q (q (q (q (w 0x159c657863703e6 0x4071401b8036 0x62b380290ae6 0x1edc02880f303fd) (w 0xee4062877d0fc2 0xc07a80010ace 0x600d81d30052 0xa4c229812b061d)) (q (w 0xea40ad8051032e 0xf8c1dc81c3074e 0x3bc0c583670402 0x3c43ba850f15be) (w 0x343bd87870f0a 0x1a5c266847d0052 0x7cc31781cf0d4e 0x407180b70ace))) (q (q (w 0x1162b9801b03a6 0x21469182010dc1 0xa4077818b060e 0x356c55c83508097) (w 0x640ff808f0162 0x11406581130096 0x794305868b0ae6 0x2dc071856703c6)) (q (w 0x6c01481d30002 0x21c03b80308003 0x101c58f849c8063 0x9c14383a1034e) (w 0x2340a3838502aa 0x1dd40678019066e 0xa4387877b0ef2 0x14ec0f9864d0c82)))) (q (q (q (w 0x14063823a804f 0x2b2002c3b1080e 0x1400c8b0d03f6 0x98c0f1860b004e) (w 0x38c2b982550a76 0x6c00080310ace 0x400f84a68003 0x1fac0ab84a6800b)) (q (w 0xe7406f80590772 0x92401480050292 0x1607a80030002 0x127c1d28d4d0105) (w 0x1cc2c18471022a 0x1edc3ea87f302a2 0xee43be87f10fd6 0x13c080802100d2))) (q (q (w 0x9240f789af0052 0x1600280f50002 0xee418d8051033d 0x1dfc12481f30c5e) (w 0x1de401487750002 0x22a00dc7810ad2 0x64412b827f08a6 0x1843dc87f50362)) (q (w 0x32c08983b90092 0x18bc0e7867b0052 0x78c2e7860b03e6 0x4002804d0492) (w 0x6e253801b003f 0xc4c181840f18a1 0xef4028815108e2 0x18bc2b483b90dee)))))) (q (q (q (q (q (w 0x26bc0f185fb03e6 0x1bb4002824903de 0xa437980010dfa 0x129c12480f08043) (w 0xe7402e801b06de 0x129c1b781490032 0x182c00d80210772 0x412481e30b9e)) (q (w 0xb5c5f882088037 0x1e046ca82728043 0x5bc01083a28063 0x9240e7867b0d4e) (w 0x1e143bf8781092e 0x116000801b0f0e 0x50c18d845b002d 0x1904317869700f6))) (q (q (w 0x10a40f1860b03e6 0x9240e780290eea 0x6c3c280010efe 0x44432a861b000a) (w 0x1143bc82c3056a 0x1dd424b816f0042 0x1e1c3bf87850f02 0x73c353867b0052)) (q (w 0x10a412481ef135e 0x5e00080050036 0x861d1801f803e 0x64102815904b1) (w 0x78c30581f30c82 0x8e405882e6808b 0xbc406b847300fa 0x1f8c1dc8017013e)))) (q (q (q (w 0x34fc022800f0812 0xa400f82490ff2 0x4002804d0042 0x101a024c0010db6) (w 0xfc007809f0086 0x8e41aa80b103fe 0x624093400f88e6 0x12400786d10386)) (q (w 0x5c00f80210772 0x78c2fd8029009a 0x6c00280010492 0x27fc56f80f0801f) (w 0x1400d8b630746 0x5e0008249001e 0x5c0fb814302d1 0x19040e786970052))) (q (q (w 0x9240f1860b03e6 0x14000801b001e 0x7e03083b8802f 0x860f185cf0c16) (w 0x804203839d0205 0x2d8c4ff87030e0a 0x1fec69f8208807f 0x101c010839d0ff2)) (q (w 0x9244ff803f0746 0x400d800f16c6 0x5ca01fc017000a 0x10e38181a315be) (w 0x34fc11e80f70089 0x1cac3fc87d70ff6 0xfc12480290fc6 0x6c0078005002e))))) (q (q (q (q (w 0x2a3415040458002 0x1384430844f008e 0xd5411c82690312 0x1cc0ff81130162) (w 0x8407b8dff0772 0x5c01f8043008a 0x17ec014800f16c6 0x14000824903c6)) (q (w 0x71437b40058036 0x362c45883c103ea 0x1bf4376806b15ba 0x1bcc37f831b0002) (w 0x9a007c3b90052 0x5e00284a70ad2 0x7c3eb808d02a9 0x182c2e78017034a))) (q (q (w 0x15a406781e30032 0xa400784a70a76 0x219200bc0050002 0x1a9c22981170332) (w 0x33c0e7826d0cf6 0x1dfc002813b0a76 0x1dd43c0831b0002 0xac1d1801b8052)) (q (w 0x7e00b8787000a 0x1e1c002801b0055 0xc41dc401b802e 0x6c06c80190a82) (w 0x1e1c3bf8775003e 0x1400b80010052 0x30c00086da8037 0x14ec010401f801e)))) (q (q (q (w 0x8e011819a8043 0x3c00f80210745 0x5c0fb401f8036 0x7fa00bc01f0002) (w 0xb6c04683b900e2 0x1f8c00b80d90032 0x3400080290f72 0x7c00d800f000a)) (q (w 0x6241098022802f 0xa5c11c826904ce 0xee40a881ff0162 0x642a081e30bf6) (w 0x7c00b802101b2 0x14014800f0036 0x6b405a82ee801f 0x82c28e401788c6))) (q (q (w 0x5e6dc8b63002e 0x4007808705c2 0xa340174001800a 0x24ac47284bb0df6) (w 0xee2002c0010dfe 0x1440c80b312da 0x16000894b0002 0x12fc4b68d210db9)) (q (w 0x1600080050772 0x449680330df5 0x28c37b400f800a 0xee200dc5730152) (w 0x400d86f30996 0x1c0c2b38975001e 0x41d986fc801f 0x6c0078cae8037)))))))) (q (q (q (q (q (q (q (w 0xee403f88e6801f 0x3c00280010ace 0x26dc14883228037 0x4ac6ff846506fa) (w 0x2a419489530182 0x5c4051401f801a 0xc042b987b30da2 0x7c1dc84cb0f7e)) (q (w 0x14000801b0ace 0x8a436d400f801e 0x3c1dc81d5098a 0xee200dc001000a) (w 0x3c00d801f9a92 0x6e071800f8002 0x7c19482990845 0x4007801b0746))) (q (q (w 0x86c203400f800a 0xee40bc82fb068e 0xb8400b846305c2 0x4002800f010e) (w 0x602000c00d0026 0x2bc2fd814b031a 0x1608e845503c6 0x1e32007c0010ddd)) (q (w 0x2141c0839d072a 0xd0c0f4826f0662 0x78c30581a50a1e 0x197419e827f0d16) (w 0x176400c401783ca 0x7e366801b81de 0x78c30581d903ce 0x474069800101c2)))) (q (q (q (w 0x860ec80010f26 0x1024562816b19c5 0x47400b40238652 0x1e4c3cb879d000a) (w 0x43b887130f22 0x3d423e881901c2 0x82002c3b90ace 0xee400087930992)) (q (w 0x43cd4005800a 0x10842794005800a 0x43b84017884e 0x101c11681ae8043) (w 0x1b32013c3b10d76 0x2aa014c0011a42 0x182c0008793023a 0x84070881903c6))) (q (q (w 0x1b32015c0e30772 0x14017c001062a 0x69412640058056 0x8400180010f36) (w 0xc600083530057 0x6c3ce82950f1d 0x159c2b980d30f36 0x407a81d90d9a)) (q (w 0x1e3a00dc0e30062 0xc6389879d044a 0x552019c0290035 0x6943c780310122) (w 0x15cc29d81e50d16 0x10a423e800111d2 0x159c019802101ea 0x1472018c0050036))))) (q (q (q (q (w 0xc423182fb049e 0x38c002801b0ace 0x1e3c2ec8154800b 0x12e407a802b0ad2) (w 0x1dc43cb8795034a 0x6e00281d90002 0xf1419883e10f1d 0x2c45a0834307c6)) (q (w 0x11dc3c5402b857a 0xac3cd80319a42 0x58424b86cd090e 0x1e543ce81a502a2) (w 0x19ec00087710f2e 0x79434581cf0d4e 0xee44a581ef135e 0x6e00d80050a76))) (q (q (w 0x4c412c402b894e 0xce0698141074a 0x275c2368c7d0149 0x1e6c01fc49702a2) (w 0x1a9c33d81f50e26 0x1e5c0f185fb039e 0x10e2a081ef135e 0xc4022c0010d99)) (q (w 0x19ec015879d0086 0x6c0008795039e 0x252c07a85410042 0x348a00dc0050772) (w 0x78c30581d9003e 0xee406984a7098a 0x140ec87710f2a 0x7e00d803d0002)))) (q (q (q (w 0x34bc117813f0495 0x89a015c4630892 0x17740a682bf02ca 0x71c03681350d26) (w 0x1e540a987930696 0x19740f185cf0e26 0x5e0f2868b002e 0x840d2808d036d)) (q (w 0x69400b80f50a82 0x150c2bd80010042 0x1407a8541003e 0xaa00bc4a704be) (w 0x5c00281d90276 0x5e253801b003e 0x4b402380f912f5 0x1dc43ca879302a2))) (q (q (w 0x1400b801b0002 0xbc00d401f8772 0xcc3cd401f803e 0x182c000801f03b2) (w 0xf40f9864103c6 0x2b32015c0f50036 0x4ec5cc849506d2 0x26bc1dc83ff081e)) (q (w 0x1dc43ca809703de 0x5c00d81d90002 0x5e015801f000a 0x41dc84c50f29) (w 0x1d64002c017000a 0x1e411f40178002 0x6e04e85fd1156 0x226c15e864f11dd)))))) (q (q (q (q (q (w 0x6409c85bd066e 0x42b9878f0036 0x8ac19a84f48037 0x98410f85130342) (w 0xc7418f814f0296 0x1a8c02f811f0306 0x11c47682fd13ae 0x1e6c3c784390036)) (q (w 0x1c4c3c887970f26 0x15cc17b80010ee2 0x73c33d81f30c9a 0x79434581e30bf6) (w 0xee440c801705aa 0xd1200dc0e3001e 0x11c21f401f8002 0x226c46d86cc8057))) (q (q (w 0xac07680990126 0x78c2fd87710f2a 0x1bbc40c800310ae 0x5c00083b90036) (w 0x33540928022802f 0x2ca400181391136 0x4c00b8001001e 0x7444a7401b800a)) (q (w 0x21fc09284090a2a 0x5c001801b0652 0x7c4eb8278802f 0x44c1dc894b0002) (w 0x5c09d81b5168a 0x1e5401f879c8037 0xee400087130f2e 0x335446d80fe803f)))) (q (q (q (w 0x4407140239652 0x4c00785670046 0x2572011c017000a 0x2ff41ae8c1f13e6) (w 0x1400980230652 0x8e0008017001e 0x8c07a85330035 0x8200dc0050026)) (q (w 0x26bc00d84a7003e 0x7d433d86a70bf6 0x14cc0e781e303de 0x1e6c011894b01ea) (w 0x7dc1bc401b8002 0x75c4ff8219082e 0x10245628053124a 0x21fc09282b316c6))) (q (q (w 0x2ca4011801b0652 0x1400b800f0026 0x25ec1e040178052 0x5c3c5877113ae) (w 0x9ec13e401b8002 0x2fc0e68a2b0812 0x10cc0d8401f87de 0x1e4c4bd82b705fa)) (q (w 0x19c00087970f16 0x25ec0e04023802e 0x1e5418d801a8053 0x5c000878b0f1e) (w 0x4014878a8037 0xa6458862d002e 0x1b34071801f0035 0x8a015c0170002))))) (q (q (q (q (w 0x14e40fa862d1162 0xee400b806701ea 0x6c1dc402381c6 0x3c00b801f0f2e) (w 0xa200dc0230002 0x275c19081f50cf6 0x3d429c83b912da 0x5c01080010f2e)) (q (w 0xac1dc401b8036 0x3c00087970036 0xc9a00dc0010d9a 0x101c20a82190076) (w 0x2e44be8409169e 0x6c00b83ef017e 0xe94091401f801e 0x43c5878f0f26))) (q (q (w 0x342c3c74023802e 0x1400f80128053 0x3a401b8218803f 0x8c042822301da) (w 0x104320801f0052 0x3d4000879b126a 0x5c05c800303fa 0x1400983b9001e)) (q (w 0xc5400d4005808a 0xe8c002c045000a 0x17ec02d819e801f 0x14cc02081e30c5e) (w 0x1e6c3c7879512f6 0x3d400b80010f16 0x5c1dc83470042 0xbc00280e3001e)))) (q (q (q (w 0x162bb80018036 0x2007c2410001 0x34400040178aea 0x7e06680008037) (w 0x2010c0bd0001 0x91400040238192 0xae2b580008053 0x2017c2370001)) (q (w 0x91c000403185da 0xde12180008067 0x201dc4570001 0x3404000403d8376) (w 0x1060ef8000807f 0x2021c3710001 0x3f40004045891e 0x12e46e80008093))) (q (q (w 0x1fc2000c0150001 0x4dc3c5401587d2 0x1dbc1868768809b 0x1572027c76d0ece) (w 0xa74017405184ca 0x14ec072400f801e 0x1e6c031879c805f 0x34840d5816280a7)) (q (w 0x362c18b815f002e 0x19ec3608d87000a 0x12fc0f981cf0c82 0x14e409486ff031e) (w 0xc015800d01ea 0x1bf202cc6ef0772 0x83426286f70ae6 0x1643818975005e))))))) (q (q (q (q (q (w 0x1bbc006802b0026 0xd2009c3b901ea 0x43cb4035853e 0x5c00283648003) (w 0x8c00d803480b3 0xdc00540358136 0x12607480450092 0x3408780370079)) (q (w 0x84c0a28050806f 0xe40248b570466 0xfa01ec0eb008a 0xfe014808101f6) (w 0x114c05d800501cd 0x1e343cd83a500a6 0x7f40e786970276 0x1f72024c0011a92))) (q (q (w 0x216a017c761005e 0x78c30581e70142 0xad43ff405185fe 0xd3c40387dd002a) (w 0x2f7402882011a7e 0x13c016839d1b76 0x7bc4d7813b010a 0x566a4800d05fe)) (q (w 0x540cb810b04d5 0x2c11c802915a2 0xe401b800f041e 0xac00e8057007a) (w 0x3ac0748095000a 0x9c10b8b0c8017 0x2fb414c81050212 0x254015800b0096)))) (q (q (q (w 0x3ac00e800d0772 0x5c09d801301d2 0xc242ac840a8017 0x98c5ee8b5f161a) (w 0x321c2e5400f801a 0x3c15289dd0672 0x372007c02b15a2 0x3e09d800f037a)) (q (w 0x3c21183290021 0x7fc03a803f000a 0x5c005802b014e 0x3a4075801d001a) (w 0x24000400b8026 0x3ac074801d00ae 0x132000c0130016 0x4ec0238001025e))) (q (q (w 0x4c0758017000a 0x122000c00b0006 0x2400180010056 0x3ac074801d00ae) (w 0x2c00b83b90026 0x2ba41b583de8003 0x7b450b84231026 0x1400186cd1a42)) (q (w 0x4c00580010096 0x843664001802e 0x3162001c0130002 0x35b429d8019006a) (w 0x22400c40058a72 0x2b4400680cf005a 0xec003400991ce 0x322c02140079a66))))) (q (q (q (w 0xb40048263161a 0x140108ad10772 0x400d802b001a 0x10400380130006) (w 0x4c0008003008a 0x101c1ce806e800b 0x6401781f107c6 0x352400280b1001a)) (q (w 0xac00180170772 0x62c00980010036 0x4c000801b0082 0x1b9c0928472800b) (w 0x1e00280030066 0x7c08381051a6d 0x4c00080230042 0x266401280588013))) (q (w 0x1400f800900aa 0xc0098001008a 0xa641948dfe8013 0x1c5688009000a) (w 0x4010801b0006 0x1c00480110026 0xc400980010042 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h8 h12 h16 h87 h95 h97 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u12 Z1404 12),(R u63 Z2399 63),Z3572⟩,⟨Z491,Z1751,Z2719,Z3829⟩,⟨(R u18 Z890 18),Z1983,Z2947,(R Z3978 u15 15)⟩,⟨Z1151,Z2185,Z3194,Z4061⟩⟩,⟨⟨(R u65 Z127 65),Z1452,(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨(R Z559 u76 76),(R Z1794 u97 97),Z2767,Z3864⟩,⟨Z937,(R u112 Z2039 112),Z2994,Z3997⟩,⟨Z1242,(R u12 Z2227 12),(R u63 Z3234 63),Z4081⟩⟩,⟨⟨Z281,Z1527,Z2624,Z3722⟩,⟨Z650,Z1860,(R u63 Z2817 63),(R (R Z3940 u14 14) u15 15)⟩,⟨(R u82 Z1000 82),Z2088,(R u63 Z3037 63),(R Z4020 u87 87)⟩,⟨(R u18 Z1293 18),Z2280,Z3325,Z4113⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1571 63),Z2673,Z3794⟩,⟨(R Z721 u80 80),(R u34 Z1911 34),Z2904,(R Z3959 u14 14)⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128),Z4040⟩,⟨Z1356,(R Z2324 u111 111),Z3495,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1424,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3578⟩,⟨(R u12 Z516 12),Z1765,(R Z2726 u61 61),Z3835⟩,⟨(R u82 Z903 82),Z1991,Z2958,(R Z3982 u87 87)⟩,⟨Z1182,Z2196,(R Z3199 u61 61),(R Z4065 u32 32)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1470 u61 61),Z2594,Z3682⟩,⟨(R Z563 u76 76),(R u34 Z1801 34),Z2781,Z3874⟩,⟨Z963,(R u112 Z2045 112),(R Z3015 u114 114),Z4006⟩,⟨Z1256,(R u12 Z2243 12),(R u63 Z3242 63),Z4095⟩⟩,⟨⟨(R u8 Z303 8),Z1532,(R (R Z2642 u119 119) u123 123),Z3737⟩,⟨Z656,Z1875,(R u63 Z2824 63),(R Z3944 u14 14)⟩,⟨Z1023,Z2096,Z3092,(R Z4026 u87 87)⟩,⟨(R u82 Z1316 82),Z2294,Z3333,Z4119⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2681,Z3801⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),(R (R Z3963 u15 15) u87 87)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),(R u127 (R u125 Z3153 125) 127),Z4046⟩,⟨Z1367,(R u112 Z2356 112),Z3506,Z4149⟩⟩⟩,⟨⟨⟨Z88,Z1433,Z2499,Z3593⟩,⟨Z532,Z1778,(R u125 Z2743 125),Z3841⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2008 u111 111) u119 119),Z2968,Z3986⟩,⟨(R u8 Z1192 8),Z2211,(R u125 Z3211 125),(R Z4071 u32 32)⟩⟩,⟨⟨(R u1 Z213 1),(R u125 Z1483 125),Z2602,Z3688⟩,⟨Z618,(R u98 Z1826 98),Z2794,Z3879⟩,⟨Z970,Z2064,(R u63 Z3023 63),Z4010⟩,⟨Z1273,(R u112 Z2255 112),(R u63 Z3246 63),Z4103⟩⟩,⟨⟨(R u8 Z310 8),Z1540,(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨Z660,Z1887,Z2871,(R Z3949 u14 14)⟩,⟨Z1038,Z2106,Z3097,(R Z4031 u87 87)⟩,⟨(R u82 Z1328 82),(R Z2302 u61 61),Z3341,Z4123⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),Z2692,Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R Z2933 u61 61),(R Z3967 u15 15)⟩,⟨(R u82 Z1115 82),Z2166,(R u127 (R u125 Z3163 125) 127),(R Z4050 u32 32)⟩,⟨Z1381,(R u112 Z2367 112),Z3536,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1446 u76 76),Z2525,Z3613⟩,⟨Z555,Z1789,Z2756,Z3859⟩,⟨Z926,Z2014,Z2977,Z3993⟩,⟨(R (R Z1229 u72 72) u87 87),(R (R Z2221 u111 111) u123 123),Z3222,(R Z4076 u32 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z2616,Z3716⟩,⟨Z645,(R u98 Z1837 98),(R u63 Z2808 63),Z3883⟩,⟨(R u18 Z983 18),Z2077,(R u63 Z3030 63),Z4016⟩,⟨Z1283,(R Z2273 u76 76),(R u63 Z3269 63),Z4109⟩⟩,⟨⟨(R u8 Z357 8),Z1550,Z2656,Z3784⟩,⟨Z707,(R Z1900 u97 97),Z2884,(R Z3955 u14 14)⟩,⟨Z1048,Z2117,Z3117,(R Z4035 u32 32)⟩,⟨Z1341,(R u125 Z2319 125),Z3488,Z4129⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),(R Z2697 u114 114),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),Z1969,(R u125 Z2943 125),(R Z3973 u15 15)⟩,⟨Z1140,Z2177,(R u125 Z3175 125),Z4055⟩,⟨(R (R Z1393 u95 95) u123 123),(R u112 Z2371 112),Z3542,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u12 Z1410 12),(R u112 Z2472 112),Z3574⟩,⟨(R (R Z509 u66 66) u76 76),Z1754,(R Z2721 u61 61),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z1984,(R u125 Z2955 125),(R Z3979 u15 15)⟩,⟨Z1153,Z2191,Z3195,Z4062⟩⟩,⟨⟨(R u65 Z128 65),Z1453,(R u34 (R u18 Z2557 18) 34),Z3649⟩,⟨(R Z560 u76 76),(R Z1795 u97 97),Z2768,Z3866⟩,⟨Z938,Z2040,Z2995,Z3998⟩,⟨Z1247,Z2231,(R u63 Z3235 63),Z4083⟩⟩,⟨⟨Z282,Z1528,Z2630,Z3724⟩,⟨Z651,Z1866,(R u63 Z2820 63),(R Z3941 u14 14)⟩,⟨(R u82 Z1007 82),Z2091,Z3071,(R Z4022 u87 87)⟩,⟨(R u18 Z1297 18),Z2283,Z3327,Z4114⟩⟩,⟨⟨(R u1 Z420 1),Z1643,Z2678,Z3795⟩,⟨(R Z723 u80 80),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),(R Z3960 u14 14)⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),(R Z3123 u128 128),Z4042⟩,⟨Z1363,Z2329,Z3496,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1425,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3579⟩,⟨(R u12 Z521 12),Z1769,(R u125 Z2731 125),Z3837⟩,⟨(R u82 Z906 82),Z1997,(R Z2962 u123 123),Z3983⟩,⟨(R u8 Z1185 8),Z2198,(R Z3200 u61 61),(R Z4067 u32 32)⟩⟩,⟨⟨Z194,(R Z1471 u61 61),Z2596,Z3683⟩,⟨(R u16 (R u12 Z571 12) 16),(R u34 Z1802 34),Z2782,Z3875⟩,⟨(R Z964 u87 87),(R u112 Z2051 112),(R Z3016 u114 114),Z4007⟩,⟨Z1259,(R u112 Z2250 112),(R u63 Z3243 63),Z4097⟩⟩,⟨⟨(R u8 Z304 8),Z1534,(R Z2643 u119 119),Z3738⟩,⟨Z657,Z1880,(R u63 Z2826 63),(R Z3945 u14 14)⟩,⟨Z1025,Z2097,Z3093,(R Z4028 u87 87)⟩,⟨(R u82 Z1319 82),(R Z2297 u61 61),Z3335,Z4120⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2682,Z3803⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1937 98),(R Z2911 u128 128),(R Z3964 u15 15)⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),(R u127 (R u125 Z3154 125) 127),Z4047⟩,⟨Z1369,(R u112 Z2357 112),Z3517,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1438,Z2511,Z3594⟩,⟨Z550,Z1779,(R Z2749 u119 119),Z3847⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z2969,(R Z3987 u32 32)⟩,⟨(R u8 Z1198 8),(R (R Z2217 u111 111) u123 123),(R u125 Z3212 125),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z221 65),Z1490,Z2604,Z3697⟩,⟨Z637,(R u98 Z1827 98),(R Z2802 u114 114),Z3880⟩,⟨(R u18 Z971 18),Z2065,(R u63 Z3024 63),Z4011⟩,⟨Z1274,Z2257,(R u63 (R Z3247 u61 61) 63),Z4104⟩⟩,⟨⟨Z341,Z1541,Z2647,Z3765⟩,⟨Z665,Z1892,Z2880,(R Z3950 u14 14)⟩,⟨Z1039,(R Z2112 u97 97),Z3111,(R Z4032 u87 87)⟩,⟨(R u82 Z1329 82),(R u125 Z2308 125),Z3415,Z4125⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z2693,Z3810⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R Z2934 u61 61),(R Z3969 u15 15)⟩,⟨(R u82 Z1119 82),Z2170,(R u127 (R u125 Z3164 125) 127),Z4051⟩,⟨(R (R Z1389 u95 95) u123 123),(R u112 Z2368 112),Z3538,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1447,(R (R Z2537 u97 97) u114 114),Z3620⟩,⟨Z556,Z1790,Z2757,Z3860⟩,⟨Z934,(R u8 Z2021 8),Z2978,Z3994⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z2222 u111 111) u123 123),Z3223,(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1507,Z2619,Z3718⟩,⟨Z646,(R u98 Z1839 98),(R u63 Z2811 63),Z3884⟩,⟨(R u18 Z985 18),Z2080,(R u63 Z3031 63),(R Z4017 u87 87)⟩,⟨Z1285,Z2276,Z3317,Z4110⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z1551,Z2664,Z3786⟩,⟨(R Z718 u80 80),(R Z1903 u97 97),Z2897,(R Z3956 u14 14)⟩,⟨(R Z1070 u87 87),(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128),Z4036⟩,⟨Z1344,Z2320,Z3489,Z4130⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),(R Z2699 u114 114),Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),Z1970,(R u125 Z2944 125),(R Z3975 u15 15)⟩,⟨Z1141,Z2179,Z3177,Z4057⟩,⟨Z1394,Z2380,Z3543,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u12 Z1414 12),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3575⟩,⟨Z512,Z1763,(R Z2722 u61 61),Z3832⟩,⟨(R u82 Z901 82),Z1985,(R u125 Z2956 125),(R Z3980 u15 15)⟩,⟨Z1154,Z2193,Z3196,Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1455,(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨(R Z561 u76 76),(R Z1796 u97 97),Z2776,Z3868⟩,⟨Z941,(R u112 Z2042 112),Z3003,Z4003⟩,⟨Z1248,(R u12 Z2233 12),(R u63 Z3236 63),Z4091⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1529,Z2636,Z3733⟩,⟨Z652,Z1867,(R u63 Z2821 63),(R Z3942 u14 14)⟩,⟨(R u82 Z1009 82),Z2093,Z3073,(R Z4023 u87 87)⟩,⟨(R u18 Z1299 18),Z2285,Z3328,Z4116⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1654 u95 95) u128 128),Z2679,Z3799⟩,⟨Z761,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),(R Z3961 u15 15)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),(R u127 (R u125 Z3151 125) 127),Z4044⟩,⟨Z1364,Z2335,Z3498,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1427,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3589⟩,⟨(R u12 Z522 12),Z1770,Z2732,Z3839⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z2965,Z3984⟩,⟨Z1186,Z2200,(R Z3201 u61 61),(R Z4068 u32 32)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1473 u61 61),Z2597,Z3684⟩,⟨(R u16 (R u12 Z584 12) 16),(R u34 Z1811 34),Z2783,Z3876⟩,⟨(R Z966 u87 87),(R u112 Z2054 112),(R Z3017 u114 114),Z4008⟩,⟨Z1262,Z2252,(R u63 Z3244 63),Z4099⟩⟩,⟨⟨(R u8 Z306 8),Z1538,(R Z2644 u123 123),Z3739⟩,⟨Z658,Z1881,Z2859,(R (R Z3946 u14 14) u32 32)⟩,⟨Z1032,Z2102,Z3094,(R Z4029 u87 87)⟩,⟨(R u82 Z1323 82),(R Z2299 u61 61),Z3337,Z4121⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R u1 Z1663 1) 34),Z2690,Z3806⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1942 98),Z2912,(R Z3965 u15 15)⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),(R u127 (R u125 Z3161 125) 127),Z4048⟩,⟨Z1370,(R u112 Z2358 112),Z3524,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1441 u76 76),Z2512,Z3596⟩,⟨Z551,Z1780,Z2753,Z3854⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),Z2971,(R Z3988 u32 32)⟩,⟨Z1223,(R Z2218 u111 111),(R u125 Z3213 125),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u125 Z1492 125),Z2614,Z3704⟩,⟨Z638,(R u98 Z1828 98),(R Z2804 u114 114),Z3881⟩,⟨(R u18 Z972 18),Z2070,(R u63 Z3025 63),Z4012⟩,⟨Z1277,(R u112 Z2261 112),(R u63 Z3265 63),Z4106⟩⟩,⟨⟨Z344,Z1542,Z2652,Z3773⟩,⟨Z669,Z1893,Z2881,(R Z3951 u14 14)⟩,⟨Z1043,(R Z2114 u97 97),Z3112,(R Z4033 u87 87)⟩,⟨(R u82 Z1331 82),Z2309,Z3439,Z4127⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R Z2695 u114 114),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R Z2935 u61 61),(R Z3970 u15 15)⟩,⟨(R u82 Z1120 82),Z2171,(R u127 (R u125 Z3165 125) 127),Z4053⟩,⟨(R (R Z1390 u95 95) u123 123),(R u112 Z2369 112),Z3539,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1448,(R (R Z2538 u97 97) u114 114),Z3632⟩,⟨Z557,Z1791,Z2761,Z3861⟩,⟨Z935,(R u8 Z2027 8),Z2991,Z3995⟩,⟨Z1235,Z2223,(R Z3229 u128 128),(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1509,Z2620,Z3719⟩,⟨Z647,Z1852,(R u63 Z2814 63),Z3885⟩,⟨(R u82 Z997 82),Z2083,(R u63 Z3035 63),(R Z4018 u87 87)⟩,⟨Z1286,Z2277,Z3318,Z4111⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R u63 Z1566 63),Z2665,Z3787⟩,⟨(R Z719 u80 80),Z1905,Z2898,(R Z3957 u14 14)⟩,⟨(R Z1072 u87 87),(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128),Z4038⟩,⟨Z1349,(R u125 Z2321 125),Z3491,Z4131⟩⟩,⟨⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3827⟩,⟨(R u82 (R u65 Z864 65) 82),Z1979,(R u125 Z2945 125),(R Z3976 u15 15)⟩,⟨Z1146,Z2181,Z3188,Z4059⟩,⟨Z1398,(R u63 Z2394 63),Z3553,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1421,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3577⟩,⟨(R u12 Z515 12),Z1764,(R Z2724 u61 61),Z3833⟩,⟨(R u82 Z902 82),Z1988,(R u125 Z2957 125),(R Z3981 u87 87)⟩,⟨Z1155,Z2195,(R Z3198 u61 61),Z4064⟩⟩,⟨⟨(R u65 Z130 65),(R Z1469 u61 61),(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨(R Z562 u76 76),Z1799,Z2779,Z3873⟩,⟨Z952,Z2043,Z3004,Z4005⟩,⟨Z1251,(R u12 Z2239 12),(R u63 Z3241 63),Z4093⟩⟩,⟨⟨Z300,Z1530,(R (R Z2641 u119 119) u123 123),Z3735⟩,⟨Z653,Z1872,(R u63 Z2823 63),(R (R Z3943 u14 14) u87 87)⟩,⟨(R u82 Z1011 82),Z2094,Z3086,(R Z4024 u87 87)⟩,⟨(R u18 Z1303 18),Z2289,Z3331,Z4118⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2680,Z3800⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),(R Z3962 u15 15)⟩,⟨Z1100,(R u98 Z2154 98),(R u127 (R u125 Z3152 125) 127),Z4045⟩,⟨Z1366,Z2337,Z3505,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1429,Z2488,Z3591⟩,⟨Z528,Z1777,(R u125 Z2734 125),Z3840⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),Z2966,Z3985⟩,⟨Z1189,Z2205,(R u125 Z3209 125),(R Z4069 u32 32)⟩⟩,⟨⟨(R u1 Z212 1),(R u125 Z1480 125),Z2598,Z3686⟩,⟨(R u12 Z589 12),(R u34 Z1813 34),Z2793,Z3877⟩,⟨(R Z969 u87 87),(R Z2060 u72 72),(R u63 Z3019 63),Z4009⟩,⟨Z1265,(R u112 Z2254 112),(R u63 Z3245 63),Z4101⟩⟩,⟨⟨(R u8 Z307 8),Z1539,(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨Z659,Z1882,Z2860,(R Z3947 u14 14)⟩,⟨Z1037,Z2103,Z3096,(R Z4030 u87 87)⟩,⟨(R u82 Z1325 82),(R Z2300 u61 61),Z3339,Z4122⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),Z2691,Z3808⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1943 98),Z2922,(R (R Z3966 u15 15) u32 32)⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),(R u127 (R u125 Z3162 125) 127),Z4049⟩,⟨Z1375,(R u112 Z2359 112),Z3531,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1444 u76 76),Z2513,Z3604⟩,⟨Z554,Z1781,Z2755,Z3858⟩,⟨Z924,Z2011,Z2972,Z3991⟩,⟨Z1226,(R (R Z2219 u111 111) u123 123),Z3220,(R Z4075 u32 32)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),Z2615,Z3706⟩,⟨(R (R Z639 u14 14) u15 15),(R u98 Z1836 98),(R Z2805 u114 114),Z3882⟩,⟨(R u18 Z974 18),Z2076,(R u63 Z3029 63),Z4014⟩,⟨Z1282,(R u112 Z2266 112),(R u63 Z3266 63),Z4108⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z1549,Z2655,Z3774⟩,⟨Z670,Z1894,Z2883,(R Z3953 u14 14)⟩,⟨Z1044,(R Z2115 u97 97),Z3113,Z4034⟩,⟨(R u82 Z1332 82),(R u125 Z2310 125),Z3445,Z4128⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),(R Z2696 u114 114),Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R Z2938 u61 61),(R Z3971 u15 15)⟩,⟨Z1126,Z2175,(R u127 (R u125 Z3166 125) 127),Z4054⟩,⟨(R (R Z1392 u95 95) u123 123),(R u112 Z2370 112),Z3540,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1449,(R (R Z2539 u97 97) u114 114),Z3639⟩,⟨Z558,Z1792,Z2762,Z3862⟩,⟨Z936,(R u8 Z2030 8),Z2992,Z3996⟩,⟨Z1236,Z2226,(R u63 Z3233 63),Z4079⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1521 u14 14) u32 32),Z2623,Z3721⟩,⟨Z648,Z1854,(R u63 Z2815 63),Z3886⟩,⟨(R u82 Z998 82),Z2086,(R u63 Z3036 63),(R (R Z4019 u32 32) u87 87)⟩,⟨Z1288,Z2278,Z3321,Z4112⟩⟩,⟨⟨Z406,(R u63 Z1568 63),Z2670,Z3789⟩,⟨(R Z720 u80 80),(R u34 Z1906 34),Z2901,(R Z3958 u14 14)⟩,⟨Z1076,(R u34 Z2131 34),(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨Z1355,(R u125 Z2322 125),Z3493,Z4132⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z1746,Z2707,Z3828⟩,⟨(R u82 (R u65 Z866 65) 82),Z1982,Z2946,(R Z3977 u15 15)⟩,⟨Z1150,Z2183,Z3190,Z4060⟩,⟨Z1403,(R u63 Z2396 63),Z3560,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
