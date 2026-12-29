import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10201284632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 1646665) (lf 15906463915)) (node (node (lf 3154370577) (lf 15435874339) (lf 3154370577) (lf 3154370577)) (lf 3288719399) (lf 16175079633) (lf 136905574121688)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 66526963769431) (lf 3408183)) (node (lf 103914386186381) (lf 1548349) (lf 1585320401323098192) (lf 3309929))) (node (node (node (lf 581639) (lf 10469531676) (lf 581639) (lf 581639)) (lf 3825541159) (lf 15638077641) (lf 925799)) (node (node (lf 1812111379) (lf 11677679662) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 63228026183699) (lf 3326211)) (node (node (lf 48929945346069) (lf 1015875) (lf 48929945346069) (lf 48929945346069)) (lf 101717107859607) (lf 136904298930391) (lf 3547567)) (node (lf 1302682) (lf 35738222010417) (lf 893029) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 105563719991326) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 5436448781) (lf 132506990739664)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 106114751766673) (lf 6241820693) (lf 3375385)) (node (node (lf 972878684850667668) (lf 933978) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953542169) (lf 9150593986187843141784) (lf 3244369)) (node (lf 35736342732817) (lf 680003) (lf 13208337187768711561254) (lf 3506557))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 1704138) (lf 68727329415253)) (node (node (lf 30238650343447) (lf 16107044922) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 1540279456911474710) (lf 3227941)) (node (node (lf 50031738707979) (lf 16643981413) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297241) (lf 51133398229021) (lf 3375457)) (node (lf 1859747) (lf 1876181) (lf 108807456308923179341512744) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 4899528713) (lf 1663147)) (node (node (lf 1187857) (lf 933923) (lf 1187857) (lf 1187857)) (lf 385067) (lf 123709085556881) (lf 1121530463204868280)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (lf 16443187381) (lf 66526426882073) (lf 3211577)) (node (lf 846763051944411276) (lf 68723839311931) (lf 123709890961617) (lf 3309933))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 15638012041) (lf 1974385)) (node (node (lf 3422740499) (lf 126455514972206) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 117661972979906) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 14362124374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352135830) (lf 136903762043033) (lf 3260741)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 1941733) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 10603937822) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994466657705893576714) (lf 14832738507) (lf 132506722107568)) (node (node (lf 10182981059645553156114) (lf 12214747190) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607913) (lf 16443416787) (lf 3244315)) (node (node (lf 1269787) (lf 15369764960) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 1558296054712647754) (lf 3408215)) (node (lf 53328528744465) (lf 1728707) (lf 127008828350631) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 12886237248) (lf 15944059559947) (lf 15944059559947)) (lf 12684992683) (lf 62128917192781) (lf 112434528969722038816768052)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 98968060313746) (lf 119311441649815) (lf 3309863)) (node (node (lf 86871888846994) (lf 131956831289446) (lf 86871888846994) (lf 86871888846994)) (lf 106115288604825) (lf 68725987057693) (lf 3490145)) (node (lf 1384611) (lf 47833655336967) (lf 136904835915977) (lf 9664692240)))) (node (node (node (node (lf 1335443) (lf 10201563160) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 7047159881) (lf 68727060930605)) (node (node (lf 114910844559497) (lf 1015843) (lf 114910844559497) (lf 114910844559497)) (lf 11812593834) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 66526963769417) (lf 3506491)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 15101296848) (lf 3285391))) (node (node (node (lf 13355901063) (lf 10469916700) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 1679563) (lf 7584161873)) (node (node (lf 10134659219) (lf 11677958190) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 1744981) (lf 3211529)) (node (node (lf 101715094462601) (lf 14362230870) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558581) (lf 136904298930377) (lf 3211591)) (node (lf 35736342749209) (lf 106115490054320) (lf 57731273482311) (lf 3506553))) (node (node (node (lf 2885787659) (lf 126454441230366) (lf 2885787659) (lf 2885787659)) (lf 783720904639398026) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 99516339658901) (lf 548922) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 14564368533) (lf 3359007)) (node (node (lf 32437539397643) (lf 136354475212896) (lf 32437539397643) (lf 32437539397643)) (lf 106115288719541) (lf 1558295504352788506) (lf 3359067)) (node (lf 1335331) (lf 1646787) (lf 127558852591782) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 62128917192721) (lf 136355885383860)) (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 118761685926038) (lf 3309867)) (node (node (lf 1286173) (lf 16107061360) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 123160135106764) (lf 3195235)) (node (lf 1876137) (lf 13490512007) (lf 9150666052579048063144) (lf 10939990040)))) (node (node (node (node (lf 73735) (lf 95667980976156) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 14564270279) (lf 16175177901)) (node (node (lf 114361021636744) (lf 105564793733166) (lf 114361021636744) (lf 114361021636744)) (lf 35737416622125) (lf 63228026200147) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 933955) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146674501828630) (lf 123709622509781) (lf 3408193)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 13060754226330580041762) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 10940039198) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 6241755211) (lf 132507057856721)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 6241853525) (lf 3227925)) (node (node (lf 119309428007061) (lf 827482) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3195211)) (node (lf 53330676293663) (lf 106115490054320) (lf 57731273252903) (lf 3375485))) (node (node (node (lf 2885902347) (lf 10604216350) (lf 2885902347) (lf 2885902347)) (lf 3020251149) (lf 14027415751) (lf 2007157)) (node (node (lf 1237015) (lf 15033172026) (lf 1237015) (lf 1237015)) (lf 63225878454323) (lf 9003002018649834406036) (lf 3522847)) (node (node (lf 32437673615371) (lf 16107044965) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719513) (lf 68725987057755) (lf 3490139)) (node (lf 811043) (lf 1745097) (lf 66527500755017) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 14027432081) (lf 1693419988130267224)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 7852236853) (lf 1777753) (lf 3277107)) (node (node (lf 85837127663781805736280084) (lf 1015922) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001642) (lf 1843297) (lf 3342691)) (node (lf 1026919682631073954) (lf 14430036103) (lf 1941731) (lf 105563317338136))))) (node (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 5436416071) (lf 1859787)) (node (node (lf 3154370571) (lf 15436374118) (lf 3154370571) (lf 3154370571)) (lf 3288719399) (lf 15101206673) (lf 136905574121656)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 53332287348761) (lf 3424567)) (node (lf 103914386137229) (lf 35738222026805) (lf 1585320401323098144) (lf 3342697))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 14027399305) (lf 925743)) (node (node (lf 3422724115) (lf 123156980039726) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 3350935)) (node (node (lf 48932092846103) (lf 1597564) (lf 48932092846103) (lf 48932092846103)) (lf 100617327796375) (lf 123709622509721) (lf 3178821)) (node (lf 1302678) (lf 35738221944865) (lf 958565) (lf 3309941))) (node (node (node (lf 110511187370119) (lf 10603749406) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 7315628109) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 15369420854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 7852433429) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 16643981402) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 9150593986187708924056) (lf 3162451)) (node (lf 53328528777233) (lf 811075) (lf 128108608643271) (lf 3539325))) (node (node (node (lf 11476885643) (lf 475171) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 1704134) (lf 68727329415221)) (node (node (lf 47830836387863) (lf 933946) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 1540279456911376406) (lf 3260709)) (node (node (lf 85231410240267290920763402) (lf 16644874360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 106115288703129) (lf 68725718605853) (lf 3408225)) (node (lf 368681) (lf 1026937276964864194) (lf 136905372803303) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 5973352521) (lf 129757540335786)) (node (node (lf 3288473613) (lf 1335410) (lf 3288473613) (lf 3288473613)) (lf 385063) (lf 132505178579089) (lf 68727329235005)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 66526963769429) (lf 3359035)) (node (lf 990878240020267148) (lf 68723570860085) (lf 123709823844560) (lf 3342701))) (node (node (node (lf 11208302727) (lf 15369207836) (lf 11208302727) (lf 11208302727)) (lf 89464347826477860678582280) (lf 8560262142083443769480) (lf 7584194665)) (node (node (lf 3422773267) (lf 131953073193006) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 963886882651390098) (lf 3514795)) (node (node (lf 84628054252200188107194376) (lf 15369683030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101167352037526) (lf 136904298930389) (lf 3293509)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 2007269) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218878664843) (lf 15906480331) (lf 64329148555315)) (node (node (lf 86321931657363) (lf 136351656640566) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 14295916693) (lf 3391773)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 12765561280206010400794) (lf 3424599)) (node (lf 53330676293657) (lf 1859779) (lf 127558852821190) (lf 86871082516496))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 11611234445) (lf 53331750395921) (lf 112434676543674628493180980)) (node (node (lf 47832446984211) (lf 13087801408) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 118211661586583) (lf 3375401)) (node (node (lf 86871888846986) (lf 15435972710) (lf 86871888846986) (lf 86871888846986)) (lf 136902151184553) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 1482915) (lf 12027736542807803314182) (lf 136904835915945) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 86871887822876) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 7047028745) (lf 68726792233005)) (node (node (lf 96766755176584) (lf 1335420) (lf 96766755176584) (lf 96766755176584)) (lf 11812593830) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 53332287234073) (lf 3522875)) (node (lf 990895282651824268) (lf 68723839311917) (lf 15101264080) (lf 3342703))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 1663115) (lf 7584161841)) (node (node (lf 10403094675) (lf 12214288438) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 5973385299) (lf 3244301)) (node (node (lf 119307280507017) (lf 136353804124246) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136309) (lf 123709622395033) (lf 3342663)) (node (lf 53328528793625) (lf 12953551032) (lf 57731273482279) (lf 3539321))) (node (node (node (lf 221195) (lf 131951999451166) (lf 221195) (lf 221195)) (lf 1417261) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 117108525703317) (lf 1597498) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827363070096) (lf 16443482325) (lf 3408159)) (node (node (lf 50031738724379) (lf 15033401440) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 1810525) (lf 3391835)) (node (lf 319523) (lf 1679555) (lf 127008761233574) (lf 9664151568))) (node (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 12396716465226405969936) (lf 134705476960436)) (node (node (lf 47832446984199) (lf 12885729344) (lf 47832446984199) (lf 47832446984199)) (lf 3825639445) (lf 972895731106496662) (lf 3326251)) (node (node (lf 33537319477275) (lf 136355548954736) (lf 33537319477275) (lf 33537319477275)) (lf 9150418326558640242840) (lf 123160135106716) (lf 3228003)) (node (lf 1482925) (lf 127008023060679) (lf 8855486620552901755048) (lf 95667712540696)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 15638012103) (lf 15906480301)) (node (node (lf 936845489248239752) (lf 11677491246) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622121) (lf 63228026216531) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 1597554) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501730326) (lf 136903762043093) (lf 3440961)) (node (lf 10671571094) (lf 105565801316524) (lf 1035953273856082082) (lf 3391859))) (node (node (node (lf 9740205152083120300038) (lf 95668115193886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 7315497035) (lf 132507057856689)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 7852466261) (lf 3277077)) (node (node (lf 119309428007049) (lf 1876058) (lf 119309428007049) (lf 119309428007049)) (lf 31339772715033) (lf 8265118743802991411352) (lf 3244363)) (node (lf 18143888220177) (lf 1597507) (lf 6913024071) (lf 3391869))) (node (node (node (lf 5033385995) (lf 11677319203) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 13960298694) (lf 68727597867123)) (node (node (lf 17044108140563) (lf 827450) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 1761367) (lf 3293473)) (node (node (lf 50029859659787) (lf 16108003440) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184567) (lf 53332555816989) (lf 3539291)) (node (lf 1368227) (lf 1876169) (lf 66527500754985) (lf 9664413712))) (node (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 15101206729) (lf 1693419988130267192)) (node (node (lf 118207768879251) (lf 12885835840) (lf 118207768879251) (lf 118207768879251)) (lf 7852171285) (lf 53332287348821) (lf 3309875)) (node (node (lf 85837127663781805736280076) (lf 16644014200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001626) (lf 53332555800657) (lf 3359079)) (node (lf 1368103) (lf 15503777927) (lf 15906660555) (lf 10201096216))))) (node (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 5973286983) (lf 1859755)) (node (node (lf 3154370567) (lf 16107044899) (lf 3154370567) (lf 3154370567)) (lf 401455) (lf 16174948497) (lf 136905573990584)) (node (node (lf 118207768879239) (lf 737347) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 66526426882121) (lf 3506487)) (node (lf 121506572181645) (lf 35738222026797) (lf 1585320401323032608) (lf 3178861))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 15638143177) (lf 843823)) (node (node (lf 5570207763) (lf 11677769774) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 3416479)) (node (node (lf 48932092846101) (lf 14362034262) (lf 48932092846101) (lf 48932092846101)) (lf 828762948696850582) (lf 136903762043081) (lf 3195205)) (node (lf 10671571094) (lf 1441187618913452080) (lf 1876195) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 13087522846) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 7315496973) (lf 1085497268139327664)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 14564368595) (lf 3490073)) (node (node (lf 972878684850667656) (lf 1015898) (lf 972878684850667656) (lf 972878684850667656)) (lf 35737953443865) (lf 51133398278171) (lf 3342675)) (node (lf 53330676293661) (lf 1630403) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 13624369291) (lf 1335354) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 1654982) (lf 68727597867093)) (node (node (lf 47832447000599) (lf 16643981370) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3309861)) (node (node (lf 87421711769747) (lf 1015909) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 68725987057749) (lf 3440993)) (node (lf 434217) (lf 1630279) (lf 132506789404873) (lf 9664610320)))) (node (node (node (node (lf 1335435) (lf 10201481240) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 7047094345) (lf 1941613)) (node (node (lf 97316510998665) (lf 16643981347) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 132506252353737) (lf 1711436585663037532)) (node (node (lf 118209782145171) (lf 1876035) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 53332287332377) (lf 3391803)) (node (lf 990895282651873428) (lf 68723570860077) (lf 123709823844560) (lf 3162479))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 1663051) (lf 7584194641)) (node (node (lf 5570256915) (lf 11677876270) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 116562394103954) (lf 3547567)) (node (node (lf 84122774184073) (lf 126458199326806) (lf 84122774184073) (lf 84122774184073)) (lf 100617260679318) (lf 123709622493337) (lf 3342661)) (node (lf 53328528793629) (lf 106115557171377) (lf 1892455) (lf 3424633))) (node (node (node (lf 1138699) (lf 10604027934) (lf 1138699) (lf 1138699)) (lf 11745468587) (lf 13758980237) (lf 64329148424243)) (node (node (lf 99516339626131) (lf 12214829110) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 14832836821) (lf 3490077)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 94298575369917379513745432) (lf 1558296054712647706) (lf 3490135)) (node (lf 53330676293649) (lf 630857) (lf 127558852821158) (lf 10939924496))) (node (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 62128917192777) (lf 112434676557187076642734132)) (node (node (lf 30238650327047) (lf 117660629778496) (lf 30238650327047) (lf 30238650327047)) (lf 3825639475) (lf 118761685926086) (lf 3408169)) (node (node (lf 85772310036618) (lf 136354877866086) (lf 85772310036618) (lf 85772310036618)) (lf 136902151184537) (lf 123709890928797) (lf 3539297)) (node (lf 1417385) (lf 14430052551) (lf 136905372803273) (lf 86871619387416)))) (node (node (node (node (lf 873787397950750854) (lf 10469269532) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875298439) (lf 99135754527527676485877768) (lf 13429734148748914294828)) (node (node (lf 114358941221000) (lf 100067235512366) (lf 114358941221000) (lf 114358941221000)) (lf 11745444006) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796951) (lf 66526963769369) (lf 3350935)) (node (lf 1302559) (lf 68723839311901) (lf 123709823844560) (lf 3457393))) (node (node (node (lf 891803995751907463) (lf 10469998620) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416589993) (lf 1679437) (lf 7583965233)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 6241820755) (lf 3244303)) (node (node (lf 119309428007063) (lf 14362312790) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 136904298930329) (lf 3457353)) (node (lf 35736342749201) (lf 12953551024) (lf 7047274567) (lf 3187075))) (node (node (node (lf 352267) (lf 10604134430) (lf 352267) (lf 352267)) (lf 3288703019) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 117110136316053) (lf 14362001466) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 14832803989) (lf 3440927)) (node (node (lf 32437673615379) (lf 15435874405) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297269) (lf 53332555817045) (lf 3440987)) (node (lf 352291) (lf 1745091) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 737315) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 15101206733) (lf 2039929)) (node (node (lf 84023517546404981246148614) (lf 15369502784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 118761685827734) (lf 3211569)) (node (node (lf 51129505521691) (lf 16107143280) (lf 51129505521691) (lf 51129505521691)) (lf 9150449853405299277976) (lf 123160135041180) (lf 3260771)) (node (lf 1876141) (lf 118210990497927) (lf 9150634525732254580904) (lf 100065759117336)))) (node (node (node (node (lf 188423) (lf 10469457948) (lf 188423) (lf 188423)) (lf 1384489) (lf 13490512009) (lf 132507057627309)) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 50033618214931) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 16643981379) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 119311441764505) (lf 3506497)) (node (lf 10671571094) (lf 103915929829532) (lf 827491) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 6241787981) (lf 132507057660081)) (node (node (lf 12013756563) (lf 12214550582) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 5973385237) (lf 3326229)) (node (node (lf 828746454143238280) (lf 15435874394) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136297) (lf 9150593986187843240088) (lf 3342667)) (node (lf 35736342732825) (lf 581699) (lf 6913024039) (lf 3416479))) (node (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 13960298694) (lf 66528306159701)) (node (node (lf 30238247673875) (lf 1876026) (lf 30238247673875) (lf 30238247673875)) (lf 63225878470707) (lf 48934106587159) (lf 3178789)) (node (node (lf 50031738740763) (lf 933989) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 68725718605909) (lf 3244381)) (node (lf 1400995) (lf 1745101) (lf 66528037642281) (lf 123154966773776))) (node (node (node (lf 2080514059) (lf 1876003) (lf 2080514059) (lf 2080514059)) (lf 26941189349415) (lf 16174948553) (lf 1693419988130136120)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 12416622771) (lf 66526426882133) (lf 3326259)) (node (lf 86322065875085) (lf 1414163272302936090) (lf 53332555800609) (lf 3178857)) (node (lf 30239724216359) (lf 127008023044231) (lf 1941707) (lf 13087473688))))) (node (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 7047028807) (lf 15235375275)) (node (node (lf 1215997189231296518) (lf 16107462768) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 3154468903) (lf 132506252353741) (lf 136904768684216)) (node (node (lf 118209782161559) (lf 1597530) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 48934106505241) (lf 3522871)) (node (lf 121508719730837) (lf 35738222026781) (lf 1585320401054597152) (lf 3244397))) (node (node (node (lf 4765048839) (lf 10469720092) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 14564270217) (lf 201218144911406)) (node (node (lf 1812127763) (lf 15369355310) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 118211795902611) (lf 3449251)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352135846) (lf 119311441666201) (lf 3227973)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 1908965) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488267) (lf 14027432139) (lf 132506990543024)) (node (node (lf 10182981059645284720658) (lf 131953610063926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751733905) (lf 14832804051) (lf 3522841)) (node (node (lf 972878684850651272) (lf 15033213024) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524816023593) (lf 51133398212635) (lf 3359063)) (node (lf 35736342700049) (lf 1663171) (lf 128108608413863) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 1712209) (lf 68727597867061)) (node (node (lf 30238650327059) (lf 1015866) (lf 30238650327059) (lf 30238650327059)) (lf 100617462112403) (lf 119311441748119) (lf 3326245)) (node (node (lf 87421711769739) (lf 1876092) (lf 87421711769739) (lf 87421711769739)) (lf 136901614280857) (lf 68725987057741) (lf 3473761)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 132506789404841) (lf 136349106503696)))) (node (node (node (node (lf 1597579) (lf 136349643374616) (lf 1597579) (lf 1597579)) (lf 100617059360903) (lf 5436416009) (lf 68727060930637)) (node (node (lf 114910844559501) (lf 16644333688) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688294) (lf 123709085524113) (lf 1711436585663037500)) (node (node (lf 100615985488007) (lf 1876163) (lf 100615985488007) (lf 100615985488007)) (lf 16443154581) (lf 66526426865689) (lf 3440955)) (node (lf 990895282651873420) (lf 68723570860061) (lf 15101296856) (lf 3211631))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 1486229663507824650) (lf 7584194609)) (node (node (lf 5570453523) (lf 136351119769646) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 117661905731730) (lf 3383707)) (node (node (lf 101715094462613) (lf 131955757547606) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 136903762026649) (lf 3162439)) (node (lf 18144022437905) (lf 106115490054320) (lf 7047274595) (lf 3449251))) (node (node (node (lf 106507) (lf 15369224222) (lf 106507) (lf 106507)) (lf 11745452171) (lf 14832771277) (lf 63228563054643)) (node (node (lf 117108525670547) (lf 12885426234) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 16443449557) (lf 3522845)) (node (node (lf 32437539397651) (lf 15033319520) (lf 32437539397651) (lf 32437539397651)) (lf 94300641405253634983526424) (lf 1558296054712582170) (lf 3539287)) (node (lf 87046201075363972919787536) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 95667175669776))) (node (node (node (lf 9887797121270329483274) (lf 1597603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686285) (lf 53331750363153) (lf 136905641074869)) (node (node (lf 47830836371463) (lf 12885639232) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 972895731106496662) (lf 3244331)) (node (node (lf 86871821664394) (lf 15436054630) (lf 86871821664394) (lf 86871821664394)) (lf 136901614182553) (lf 123709890863261) (lf 3162467)) (node (lf 1482921) (lf 15503794375) (lf 136905372803241) (lf 10200834072)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 14027399367) (lf 16175177933)) (node (node (lf 114361021636748) (lf 11677417518) (lf 114361021636748) (lf 114361021636748)) (lf 1450033) (lf 1728595) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 16107724912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501828646) (lf 66526426767385) (lf 3375425)) (node (lf 2080595991) (lf 106115557138589) (lf 1859683) (lf 3482023))) (node (node (node (lf 40133315338247) (lf 10603487262) (lf 40133315338247) (lf 40133315338247)) (lf 11879653513) (lf 5436448843) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 7852433491) (lf 3178773)) (node (node (lf 101715094446217) (lf 15033172058) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 136903761928345) (lf 3162443)) (node (lf 53328528793617) (lf 12953518256) (lf 7047274535) (lf 3219847))) (node (node (node (lf 614411) (lf 136350046027806) (lf 614411) (lf 614411)) (lf 4094009387) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 954862087519248530) (lf 737338) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284441139) (lf 16443416725) (lf 3490079)) (node (node (lf 50029859659795) (lf 15436914790) (lf 50029859659795) (lf 50029859659795)) (lf 106115288719529) (lf 53332555817037) (lf 3473755)) (node (lf 417827) (lf 1679561) (lf 66528037642343) (lf 13087408144))) (node (node (node (lf 112711552868493) (lf 1335386) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 16174948557) (lf 66528305946681)) (node (node (lf 87421443301523) (lf 126456722931776) (lf 87421443301523) (lf 87421443301523)) (lf 4094074901) (lf 118211594469526) (lf 3162419)) (node (node (lf 85835946946058649289785356) (lf 16643981426) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064487963) (lf 121510263619740) (lf 3309923)) (node (lf 1876149) (lf 15503909063) (lf 9150666052578913616040) (lf 10201022488)))) (node (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (lf 3288670247) (lf 14564335817) (lf 1080994217999302828)) (node (node (lf 1543675923) (lf 117659421818926) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 63227757748243) (lf 3293443)) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (lf 101717107957911) (lf 123709622509769) (lf 3522881)) (node (lf 10671571094) (lf 1581121) (lf 860261) (lf 3506547))) (node (node (node (lf 110510650499207) (lf 10603675678) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 7315529805) (lf 132506789224625)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 7852499029) (lf 3211543)) (node (node (lf 972861642219094152) (lf 16107044954) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3211601)) (node (lf 53328528777241) (lf 614467) (lf 6912794663) (lf 3441021))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 13960298694) (lf 66528306159669)) (node (node (lf 17044108140551) (lf 15435874362) (lf 17044108140551) (lf 17044108140551)) (lf 63225610002451) (lf 1540279456911474758) (lf 3195173)) (node (node (lf 50031738707987) (lf 1876082) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 68725718605901) (lf 3318163)) (node (lf 1466531) (lf 1876173) (lf 66527500509225) (lf 15369109520))) (node (node (node (lf 2080514055) (lf 1876131) (lf 2080514055) (lf 2080514055)) (lf 3288719403) (lf 14027399313) (lf 1693419987324829752)) (node (node (lf 100615985504407) (lf 12885917760) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 53332287348809) (lf 3359031)) (node (lf 103914386186389) (lf 1414162721943142426) (lf 53332287299617) (lf 3211625)) (node (lf 30239321546759) (lf 8486466154191170060422) (lf 1941675) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8615082ab1131 0xa843e7829f0fa9 0x25f620f83e28543 0x25fe232841708c1) (w 0x26064b486231151 0x260431086251155 0x260e04087e09303 0x1b423bdc7c50ef5)) (q (w 0x261638b86d18f8a 0x1c5a4c3c5151011 0x5740cc49898f8a 0x263623c84609317) (w 0xeac38fc6ad0e3d 0x25b44c3894a931f 0x26463d787ac930f 0x265633d89938e36))) (q (q (w 0x57446c49978756 0x266e20f85429333 0x1d924cec52707c5 0x26863d6899f8f5e) (w 0x161a4d1c67d0b0e 0x175c33c49a58372 0x24f40ae88de8baf 0x26a63688760934f)) (q (w 0x1c2a4d5c7c50f51 0x26b63b0870b8f8a 0x11c43e549af86fa 0x1d7c37249b190a6) (w 0xf3c4d9c1e70e56 0x26ae4d586fe936b 0xca24dbc3e508c9 0x8cc2fb49b9865e)))) (q (q (q (w 0x26f6223897c9377 0x111c23149bf88c6 0x11e423f83e29383 0x271635587b09387) (w 0x118a36cc6ad0db1 0x5940d049c788ce 0x272e4db84e29393 0x20ba4e6c0f11315)) (q (w 0xf9423149cf870e 0x6824e9c4df13a3 0x275e0d189d5816e 0x68a4ecc0d90651) (w 0x41427a49db81fa 0x26fe4df846493bb 0x277e0dc81b50fb9 0x27863ec83f70fc1))) (q (q (w 0x1bda4f1c48308c5 0xb8c36e86f78f6a 0x44c0d249e583ce 0x27a619c831693cf) (w 0x27ae20d85c70be9 0x190a4f6c3890749 0x13d24f7c64908a2 0xf8a4f8c417083e)) (q (w 0xa424f9c41708ee 0x1c5a4fac24d0566 0x27e61bc89f78e16 0x1ae24fdc4810c81) (w 0x1e9c39346b98f4e 0x27f62b583cf0eba 0x164a4ffc2110b99 0x1ef43b14a018a66))))) (q (q (q (q (w 0x28162c28a038f76 0x68a503c4810b25 0x21cc00a4a098202 0x1abc3dc4a0b9206) (w 0x283e1ae813c941b 0x1c74508c76b0ed1 0x1a2250ac5851427 0x16ac4b1836d0a6a)) (q (w 0xb241db46898b4e 0x28662468592942f 0x1612381c6a70e05 0x1ef438c4a1b9352) (w 0x287e1d48a1d8f76 0x1d84510c7c50ea1 0x289635587109447 0x1b4c513c7bd0e19))) (q (q (w 0x289651287589453 0x21de48388770029 0xea2515ca210f71 0x248c00a4a2d942a) (w 0x21a400a4a2f9126 0x242c00a486991d6 0x219400a487b90f6 0x5940b3886591a6)) (q (w 0x1aec3c886e29463 0xe72519c0c703ce 0x28d61d983b704da 0x164251bc3f708b5) (w 0x9c41da4a3988ea 0x267628e899c9477 0x5a251eca130751 0xf8a0b4c16b0016)))) (q (q (q (w 0x21fc00a416b88ea 0x1bfa51fc3e310ff 0x271433e4a418f8a 0x290e4c9867c938b) (w 0x1c5a522c71f0751 0x292618d8a479482 0xc6c525c6ab0e09 0x1ebc3a54a4d8dae)) (q (w 0x138c528c6d5149f 0x1d1e3e2874694a7 0x1c0c36a4a558f52 0x22e4430801494af) (w 0xd6407f813c90c3 0x27164e2874c94b3 0xed252dc24b0521 0xce44994a5d855e))) (q (q (w 0xcb252fc8ed1176 0x14044654a618422 0x1d82531c8bf1176 0x1ef43dd4a658e8e) (w 0x1b5e35586d694cf 0x22fc478833912a1 0x1c243db86de94d3 0x1da42c24a6b83ce)) (q (w 0xabc0fc46ab8d56 0x24ac43981f894db 0x29be39183ce90e7 0x224e4b3889303f1) (w 0x1782538c62312e9 0x1b9a539c6230c4a 0x26ca351c1e70d46 0x67a373c3cf05e6)))))) (q (q (q (q (q (w 0xad453649b381ee 0x76c0ef832c94db 0xf141e484f694eb 0x29e608981a294ef) (w 0x1c0253dc2bd0761 0x29fe1bd8a7d944e 0x8441494a81863a 0x2a163de87529507)) (q (w 0x2a262a68a878e92 0x2a2e4b785e312e9 0x1532546c3f708c5 0x12044ba4a8f8936) (w 0x24bc2f1892c9523 0x8242f385d09527 0x2a5e1978684952b 0x1a1c186823903f1))) (q (q (w 0x164254cc26d0d0a 0x2a6e23a84610892 0xc9a54ec2c30769 0x2a6454fc1db03be) (w 0xedc33a85350d12 0x35a344c3590766 0x2a6618584d5030e 0xf8a1ffc3c507fd)) (q (w 0x164422d83c70892 0x2a8e17f83269543 0x2a964898621122d 0x2a62553c4751541) (w 0x5142c78aa98162 0x2a8c5364aab828e 0x35a536ca9f0422 0x134418580b302fe)))) (q (q (q (w 0x3fc52c8aab033e 0x174252cc3590766 0x84414a4a9f8422 0xe241c388349547) (w 0x20c41c388e29557 0x2abe24d88fa955b 0xe544584ab191de 0xf2c2e94ab39032)) (q (w 0x29ac1a74ab5878a 0x227400a434f92c2 0x29d400a4a6b90ba 0xacc4f74a7594ee) (w 0x93430d860a93df 0x1874320461b8862 0x13c255bc3e313e6 0x2aee28e8ab9894e))) (q (q (w 0x17d210cc1db0431 0x2af632386430842 0xa4a55fc30305d1 0x20b2560c207056a) (w 0x2b0e46f88510296 0x2b162d385ab0d05 0x2b1e20f84250c91 0x119420f84470929)) (q (w 0x1aa43ca4ac988c6 0x227c28088ae8d53 0x254c2b189368f2b 0x114430f4acb9052) (w 0xf7424a4acd8b52 0xfec2314acf87b2 0x7b40f9837295a3 0x2b5614e83aa95a7))))) (q (q (q (q (w 0xa4a386c70d06f1 0x1ebc3ce4ad7852e 0x1e6256cc70f0f3b 0x2b6e38b87c58f8a) (w 0x67a56ec3f908c5 0x7cc1b84adf8202 0x8d4167437183da 0xf141e484ee95c3)) (q (w 0x2b9650e83a695c7 0x1ef43804ae78d22 0x1e62575c79b15d3 0x8f42154799941a) (w 0x2836182839c8857 0x1eb434886a70f7d 0x44408580148d4f 0x2bb653387aa8f5b))) (q (q (w 0x26da577c2bd0c85 0x27dc1bd4af1885a 0x1ed434a4af3874e 0x79c00086dd15eb) (w 0x2be632e867c95ef 0x215a57dc5150cf9 0x1ef43cd4afd8cb6 0x109e21380488f37)) (q (w 0x257ecafd10b1 0xffa34ac6970d2a 0x1bfc18c4697882e 0xc423146ff8d5e) (w 0x2c0632d865495ff 0x2c0e1bc8a7d0639 0x1182582c9ab0cfd 0xa4a34bc4650d2e)))) (q (q (q (w 0x77414a4b078056 0xce44074b0983b6 0x27dc1be4b0b866e 0x2c3e1ce83b0961b) (w 0x7b40f78b118592 0x2c5623e83e29627 0x1a42356c6ad0e25 0xcfc57d47138cb6)) (q (w 0x2c5e08481a495f7 0x166e0f085a50b35 0x1a3258cc70b0f71 0x10cc2324b1b8ad2) (w 0x2c7e19c83aa963b 0x2c860fd82430529 0x210253eca7d062d 0xce448f4b238672))) (q (q (w 0xb7432b4b2591d6 0x2ca603181a0964f 0x291e1d38a470631 0x212c595c0810fb9) (w 0x2cbe1388290965b 0x2cc6134826d0521 0x86a599c22d0521 0xa4414a822d005e)) (q (w 0x2cde16e837a966b 0x118a59cc2c70125 0xadc1494b3b88fa 0x2cfe2f28640967b) (w 0x1d0a5a0c60d0c81 0x1cda3a1c7230f6a 0x12042c547378f6a 0x2d162ea85ce9687))))))) (q (q (q (q (q (q (w 0x23f25a3c2d50651 0xfbc2314b49867e 0xfb428c83e29697 0x13d25a6c4f709e2) (w 0x13d25a7c51f07da 0x1314263858b08b2 0x2d465a78b4d07c6 0x207a5a9c3f708c9)) (q (w 0x2ca41484b55871e 0xbc01984f696af 0x2d6e26683e296b3 0x1c325aec3ed08b5) (w 0x1a9638082430d4a 0x17d2386c0630521 0x2d7e32086470472 0x2d8628c851f07c5))) (q (q (w 0xf8a5b1c3f909ed 0x2ba43a94b658a62 0x2d9e26383e295d3 0x1a0434383090ce5) (w 0x2dae3de874896d3 0x11825b6c5090cf9 0x19643404b6f80ca 0x1a1411e85f296e3)) (q (w 0x93c14a4b738d02 0x2dde20c846296eb 0x11ec0b54b798b26 0x2dee241845c82d7) (w 0x28ee56682751475 0x8625bec48108b5 0x2dfe1968329045e 0x1fc63fe87f10029)))) (q (q (q (w 0x2e061db83050769 0x1abe35787b90d25 0x25c163804b0129 0x457a87229707) (w 0xb6c57b4af5879e 0x7a400a42db85ae 0xecc11a837283d3 0x12341f14b85876a)) (q (w 0x164c227858e891b 0x2e2605b81a2970f 0x2e2e1db826d0765 0x2e362c8841f0b1d) (w 0x2e3e49281531049 0x15d251eca3d0b05 0x161a2b9c57307ba 0x26744ee457588e2))) (q (q (w 0x1a0411e868493bb 0x225404087d09723 0x2e5615d82909727 0x6625cbc9a90b05) (w 0x17242cd4b9981c6 0x2e7617383289737 0x16425cfc7bd0da5 0xd2c0944ba18912)) (q (w 0x2ba418c4ba38072 0x2e9624d82dd0a9a 0x105e21084170ba1 0x13c25d3ca2906f9) (w 0xe541d34ba98a42 0x290e52183a69757 0x1abe2a486af0ea1 0x2eb627584e909b1))))) (q (q (q (q (w 0x12a5d7c2c90c85 0x19225d8c02d083a 0x29942c34bb38bc6 0x2e7c3a94bb589c6) (w 0x5742a7898b0ea7 0x14cc29683e2973f 0xa5c2ea8648976f 0xd241d5867f1773)) (q (w 0x2d962958b649777 0x161a243c4870919 0x52c0cc448d9352 0x1f1c0d487ea9353) (w 0x2efe1fb84f6977b 0xa525e0c5590a9d 0x10b42304b339666 0x153451185829787))) (q (q (w 0x19443b5879e978b 0x8ec0244bc78eb2 0x1a8438a873c9793 0x1a4a5e5c001085e) (w 0x1d321d1c5850746 0x295c18c4a4b9496 0x160a5e6c19914af 0x6623a5c74b133e)) (q (w 0x294c0cc448d891a 0x20ec0b38818933f 0x1732529c1b3037e 0xeda5e7c20d0bce) (w 0x38c2464bd1858e 0x2f560d987f297a7 0xf3a06ac0d50285 0x2dac271472d8e5a)))) (q (q (q (w 0xf409e47bb8f76 0x2f5e098809296d7 0xe9c5ecca1d0d25 0x16125edc3890396) (w 0x12042304bdd88ce 0x2f86501868c97bf 0x2f8e44c8389112d 0x2eaa3a6c76b0e99)) (q (w 0x20ea5f2c76d0e3e 0x1c843834be78342 0x2fa624084628e0f 0x13c25f5c1a31075) (w 0x116a5f6c4ed0062 0xcbc33d4bef88ce 0x2fce1c7837a97e3 0x1a4a5fac03108c9))) (q (q (w 0x1da63b4876b0f82 0x2dca5fbc7070639 0xbc10c4bf98a42 0x16125fdc3270652) (w 0x3c40cc4bfd9446 0x1dbc3da872297ff 0x8d41954723879e 0x300e52784e09803)) (q (w 0x1a1a602c0bb0651 0x301e2f585cd045e 0x72c41d8a090fe5 0x8342e64c098372) (w 0x1c9e39383ce9817 0x174a606c3fb0ba5 0x1a024ddc5cb1376 0x10cc2304c0f8bc6)))))) (q (q (q (q (q (w 0x304e2338bc29823 0x3ec5eacbd51075 0x227442e80150f5a 0x217621884608f5b) (w 0x305e1f18c1582d6 0x1a1c60cc2330be5 0xd8408183289837 0x307e0ae854e983b)) (q (w 0x138c610ca650b01 0x13dc08385429847 0x1cac1e74c2589da 0x10c423b84608e57) (w 0xf3a614c3e3184f 0xb343e747438e86 0x30ae0dc81b71132 0x2f9a3acc76b0eb1))) (q (q (w 0x26243a84c2d8372 0x262607883188ea3 0x160a617c0790321 0x3fc0d14be597ca) (w 0x30ce4c983a69863 0xe041d84c358cfe 0x16442668592986f 0x30ee2ea86429873)) (q (w 0x13b261ec5d50cf1 0x2c643484c3f87ee 0x310e2f186409883 0x290a622c1a51075) (w 0xd6c3424c478692 0x166e1e5859a9893 0xba25cdc3c51735 0x76c10b42e983be)))) (q (q (q (w 0x12ae1e484aa842f 0x12b2339c5ab0ce5 0x77412844ad8792 0x12a61e484a884a3) (w 0x86a257c3c9095d 0x169c4f5421b83b6 0x19c62d5867093d7 0x17c24dec3c71379)) (q (w 0x169c2f945f18b4e 0x17de2d385f68be7 0x17d230fc5a90c3d 0x77c55f45f58b4e) (w 0x9260ea8248957f 0x19aa2f0c59f0bc1 0xefc217466b8b46 0x19b62d1866c885f))) (q (q (w 0xb92334c5a30cd1 0x75c17142e583ae 0xb860eb82e085c7 0x129230ac5a10c29) (w 0xf0425144a58782 0x8160e982048947 0x16621f5c3bd07d5 0x167c53941d983b2)) (q (w 0x29ce07d8aba8b33 0x2cd24f9c3c513e5 0x75c4f24abb9612 0x29b61d68a6c93cb) (w 0x2f2a1a7c88d069d 0x29dc5a64b09877e 0x2a9e1eb8aa6966b 0x2ada5a6ca7716a1))))) (q (q (q (q (w 0x6bc4c54ab783ea 0x1a7e34f800096a3 0x2350c6a10001 0x1a6c00046998d32) (w 0x634e80008d37 0x79a34ec6dd03cd 0x1b840f346dd8dbe 0x1b8637181e68dbf)) (q (w 0x8aa0f3c6e503cd 0x1bb411546e38dd6 0x1b9639283ce8457 0x10521e7c729079d) (w 0x1e3c31344158e6a 0x1bb63c986268dd7 0x1b2a313c78d0c4d 0x1ebc36146cb8f7a))) (q (q (w 0x10563cb84148d87 0x1b32362c76b0d89 0x1c8436346cd8ed6 0x1b3e39086ce8d8f) (w 0x1cba390c7b50edd 0x1ed431347258f6a 0x1ca63db87708c4f 0x1a62397c7b70e71)) (q (w 0x1edc36e46998f6e 0x1b963db86e48dbb 0x1a6a39ac7a70ee5 0x1e9c36f469b8f4e) (w 0x1c9e3d387268dbf 0x239cc7910ee9 0x1e4437040018f22 0xf3e3c883ce8dc3)))) (q (q (q (w 0x1a7a36dc75f0db5 0x1d7c395469f8ebe 0x1af638a86bc8e57 0x1bf2379c7150de5) (w 0x1c5435046fd8e2a 0x76e0ed80148d43 0x520f5c1eb0029 0x74400a41e183c2)) (q (w 0x7760ee801483a3 0x520efc1df0029 0x20e400a471590da 0x1dae44180148ebf) (w 0x523b7c88b0029 0x205c00a4771910e 0x1dd644780148ee7 0x7e200ac7cd0029))) (q (q (w 0x340fc4007800e 0x4600881f8801b 0x7620fcc86f03f1 0x21fa0ecc59d0786) (w 0x8cc4f5478d921e 0x7861e581e08f1f 0x1c520e8c86b03a1 0x243c0fc47158776)) (q (w 0x1d7e422875e83f3 0x1dba3b5c9130ed5 0x245c3b8476f9236 0x1dce41187728ee3) (w 0x523bac91f0ee9 0xf7c55340158fae 0x1e4e1e28ab68f23 0x22523cbc3e508b5)))))))) (q (q (q (q (q (q (q (w 0x2fca3d3c89906b6 0x1c0ef47af82a6 0x154c2c847b5801a 0x1ef61c383a68f6f) (w 0x1f362ec85db1369 0x205e00280bb16fd 0x138241cc69f0df5 0x682435c67d14aa)) (q (w 0x1c1c18c486d8292 0x21fe1c986a290df 0x54c3498a2b0a9d 0x682441c38f0ac6) (w 0xe641da488782ce 0xf942cb89ba9117 0x243e2248460911f 0xea24dac497177d))) (q (q (w 0x2ec25549eb97b2 0x2a9e10a832a8957 0x2e8255bc6a10ef1 0x4440d14bcb8ade) (w 0xeac4c9867e97e7 0x190414b85d51897 0x1c5354c4d8c8e 0x5b2627c00d0022)) (q (w 0xa5c5224c51800a 0x153c30686470eb6 0x315616a89b898a7 0x1924306829713d5) (w 0x300a4f5c5e30c82 0x30da601c6d50a12 0x8b41934c37865e 0x3166240859098af)))) (q (q (q (w 0x316e32887990d19 0x138262eca2b0a99 0x38c2a68c5f950e 0x1522630c49b0a12) (w 0x3944354c639786 0xd941b58c4e90d7 0x1d4c2a64c65914e 0x54c62e869098cf)) (q (w 0x30fc44f4c5d871e 0x126c62e889698d3 0x22b4457865b18d7 0x13342a9898118d2) (w 0x22842b68819098e 0x227445383e31162 0x31b62fe846098d3 0x229c2408c6f96be))) (q (q (w 0x31ac44f4c6998d2 0x22842b688190aa6 0x22c445688af0cb6 0x30fc44e88a707c6) (w 0xf8c26384cd18d2 0x1e9a634c89d114e 0x1ebc31782dd074a 0x1c7c35687b90d26)) (q (w 0x54c2a6875b1442 0x126c1978897071e 0x206445885531156 0x31ae1ff84628f4f) (w 0x15b444f8a070f4d 0x31a434288ad1142 0x229c1f184cd09a6 0x19342a647a7913a))))) (q (q (q (q (w 0xe9a638c6910f5e 0x30fc5b94c73930a 0x18643234c75914e 0x1e9c5038c7498ef) (w 0x13342698c69098e 0x1e9e44e88a707c6 0x31a623283e509c9 0x1a4263ac2dd1799)) (q (w 0x196c2b18395143e 0x300a63cc1c1143f 0x3942704c0381c6 0x31f606c81a298f7) (w 0xeaa4ecc2d513b1 0x120c3e782a1038e 0x196c33e87b30e3e 0x21aa150c8990692))) (q (q (w 0x1a9c33e486b867e 0x31fe32c86508d4f 0x1e223c0c72b0f01 0x98c640c6150e56) (w 0x1b743bf85e09907 0x2ade55b81d8990b 0x137c643c5bb0ca1 0x322e08781a29913)) (q (w 0x311a646c06514d5 0x6bc5cc4c8f8a12 0x44464684649923 0x32360d081a309d6) (w 0x163a649c43b1611 0x158c62e4c958f4e 0xecc13682d098bb 0xe041d94c97876e)))) (q (q (q (w 0x19f4315832f0d1e 0x32663d487b90cf2 0x1f1426f888f0ca1 0x22c432d8c990e8e) (w 0x22b445788a71302 0xa84458488f9156 0x126c24088ab111e 0x227c27c88ad115e)) (q (w 0x325429687f30a32 0x164444e88a707c6 0xeda150c8a10f4e 0x125c27847a78c7e) (w 0x326e32c8684911f 0x31c264ec691065e 0x3252638c56302a6 0x227445383e30a56))) (q (q (w 0x158c2a642a18542 0x30440b4c95829a 0x327e3ce8754902f 0xb42650cbc70a91) (w 0xecc1db826d046e 0x313a651ca5906b2 0x71451e4c4f914e 0x329e11485e0994b)) (q (w 0x1fca654c10109e1 0x72c1d34cab8396 0x1a32657c349195b 0x2ec2564cb194ce) (w 0x1852659c4f509da 0x32d6346869104c6 0x2d023c3c7870c29 0x32de33c868d0baa)))))) (q (q (q (q (q (w 0x13d265cc2cd0769 0xeac44c4cbb8202 0x32fe1668648997b 0x329e33c8ca70cf9) (w 0x194c32880af0945 0x128e1cb800c815f 0x252660c2cd076d 0x4145ea4cc3889a)) (q (w 0x329a3d6c7ad0222 0xee25eaccb5079a 0x115c04a43b9859a 0x33165018582994f) (w 0x284c2c14cc78d22 0x1e2465a4cc9874e 0x1d0c05747898e56 0x9060228240815f))) (q (q (w 0x17323a1c6e90409 0x3292665c5d30836 0x30b444c4ca5870e 0x33361fe84f4985b) (w 0xca250dca1b0331 0x121c2c84ccf817a 0x514554814699a3 0x14642c74aa98766)) (q (w 0xfcc6594cd399a2 0x264465b4cd587b2 0x19643414cb794ce 0x299c1d38691065e) (w 0x16143b687630e3e 0x9224f5c9eb08ce 0x333266bc6df0dde 0x178c4f54cd98222)))) (q (q (q (w 0x336e1ad83b093d7 0x161266ec273012d 0xcc10b47698ed2 0xba266fc5cd0b96) (w 0x3386196832b05fa 0x33960878ce3842a 0x1a1c44c836d0fe5 0x33a619783aa99cf)) (q (w 0x2fb4278810b14d5 0x26f626289bc99d7 0xf8a676c36d1131 0x146c1f14cef8bda) (w 0x17a42e54cf18a4a 0x333608a8ccc99e7 0x33d62b284fb0b01 0xf8a674c71f19d1))) (q (q (w 0xeda67bc5370a5e 0x1fcc44c8cf986da 0x33f62698b6899f7 0x25f267fc5e3181e) (w 0x2da24bec4cd089e 0x1902680c3d90bda 0x8d46274d038c2e 0x341e1b686869a0b)) (q (w 0xea2684c389074d 0x10845b44d0b8712 0xc343394d0d87b2 0x31fe0ec8c7e9a1f) (w 0x2262688c0450289 0xf741504cab9956 0x7bc3394d1387b2 0x10b42a84d158be6))))) (q (q (q (q (w 0x31160ae8c449a2f 0x153a68cc3891479 0x5240cd4d1b9446 0x340a68fc0d91a3b) (w 0x301c66f4d03890e 0x34861c489ea980f 0x662691ca130b0d 0x40c5534d2581c2)) (q (w 0x140c0e58586954f 0xd841ad87f31132 0x1a342338b409a4f 0x15643b087b90b02) (w 0x31941b38caa9683 0x2dc43464cab989e 0x34a6039809296e3 0x190432486191a09))) (q (q (w 0x1e5e21687969a0b 0x26fa638c38f18e1 0x217423b898107ee 0x229c44e8cf10a36) (w 0x5240ae8be69a57 0x1cc433086e49a5b 0x18b423483eb0d1a 0x274a697c4030c42)) (q (w 0x15344e9c755149e 0x34b644b849b1a5a 0x288426f87970a91 0xddc17047978e8e) (w 0x16ec3f9865701ca 0x1a4c1f5852f0cc6 0x1ccc37d83e30d1a 0x1a7c21a83cd0876)))) (q (q (q (w 0x29c02d8b090d42 0x13842a4854d004a 0x28843e28a6709be 0x16043b087630e8e) (w 0x34ce30b83e29a63 0x34c269ac4f91a59 0x126c69a8467083e 0x229c44e8d2b113e)) (q (w 0x22b427c885b1136 0xfdc2e54d2b9142 0x294c3d681a29a63 0x294e0d9883b17ce) (w 0x2f9e4588d2b1145 0x2c2439983cd07d5 0x16c399c0a70d42 0x137c2a4854d004a))) (q (q (w 0x1d1c5108d2b89c2 0x20ea69ac5810ec2 0x15240ae849719d6 0x19bc3424ceb9782) (w 0xb0c6328c4f1a6f 0x22646048d0a98cb 0x33ac3ad871f18ca 0x17bc32383e3052e)) (q (w 0x10cc54689811a02 0x225c230842d0bfa 0x217445888a7113a 0xab436e86f49813) (w 0x30fc6828980855b 0x1a1c5b4866f0992 0x1bd64538c090d02 0xf8a604c42d08c9))))))) (q (q (q (q (q (q (w 0x1eb45fe4c658992 0x119421684330a92 0x30fc1fb849709ea 0x15223d6c4671146) (w 0x2ff627684971812 0x20ec0858b2914d5 0x3112535c0d91316 0x13c424b854d0292)) (q (w 0x1164305889714d6 0x1b645108bfd07f2 0x119c2c2876d0ec2 0x294c0e68cfa88b3) (w 0x1f3c31f863908b2 0x18346584639890a 0x119c2c284590ec6 0x294c0e68ce688b3))) (q (q (w 0x18e4340865908b2 0x166c4c084850f9e 0x2f9c45186f50f5a 0x1cdc21746399162) (w 0x1cc3e746f594de 0x34c44c8189039a 0x2e4440c836d1956 0x19641c081730d0a)) (q (w 0x3434346869307c6 0x524453889d1162 0xaa40798af68e6f 0x226444a863704a6) (w 0xdb41b088ab189e 0x2e4460785d506ce 0x196433186810d0a 0x10dc272868d014e)))) (q (q (q (w 0x116c37a83e50876 0x140c216805b0fe6 0x15242a684ff09f6 0x28843cb86a914ce) (w 0x1d843b387630e8e 0x126c42d889b114a 0x29ae1b68c2c8f5b 0x349c44a82dd112d)) (q (w 0x194432b86590d0a 0xe8c676868497fb 0x183c34686370cb2 0xe8e2ea85e31156) (w 0xe8c375860f16e1 0x7643bb87290e56 0x1aa43ce87b917fa 0x22943ab87551442))) (q (q (w 0x13fc67a85ad1136 0xe8e2c085030fe6 0x18de3d6849b18c6 0x316a354c5031a59) (w 0x18b423687270cc2 0x1cbc39a86eb03b2 0x10dc02d842f0e76 0x226c45285490a9a)) (q (w 0xcbc1b68cbc8e5f 0x18d434686590d0a 0x1ca463f47358c5a 0x16b445586eb181e) (w 0x13840128d2e8eaf 0x1d5c39a857f09be 0x1c7c527879d0f72 0x1cbc3ad87551442))))) (q (q (q (q (w 0x229431b86a90fe6 0x22c42d6849b1136 0x138401287328c6f 0x622354c05b09be) (w 0x226455980d300e6 0x2e441b3836d189e 0x1a4c32c83810d0a 0x10ec1f184950d1a)) (q (w 0x140c37a87f3086a 0x18a435484ff09f6 0x15343ab814900b6 0x28843e28a670a92) (w 0x22743b087630e8e 0x216c44d88a5114e 0x22c42d6849b1146 0x50406c8c688d53))) (q (q (w 0x1d1c535868509ae 0x10ec1f187370f72 0x52402d86f5086a 0x15242a687f3085a) (w 0x16041d184ff0a06 0x34343548cf50b0a 0x2294453889d1162 0x22b424d88a31136)) (q (w 0x227c456863708ce 0xe8e4518be70c72 0x18de24d89d30a91 0xeac1c982a70d45) (w 0xcbc1b68899074e 0x198c39f868508e6 0x1e2439686e50cb2 0x1aa642d889b114a)))) (q (q (q (w 0x313c30c82c50c8d 0x19643428b9106ce 0x11ac21f87cf0d1a 0x2252354c5850d52) (w 0x1a141978d27062e 0x2faa397c6590c96 0x1a3430686471856 0x16ec27280d90e5e)) (q (w 0x1aa42bf8bfd0b7a 0x18dc27f85030fe6 0x293c3ce87630f72 0x2884258871f0e0e) (w 0xf8c3ad8755150a 0x118421684310a92 0x229c44e88b11a02 0x18844c088ad0936))) (q (q (w 0x225a2bfc89f1152 0x1bd421d869306ee 0x22942dd83e70cae 0x11dc1f184b11136) (w 0x16c44e88a708fa 0x1a141b68be286ef 0x10ec34686930cb2 0x13fc28186f50fe6)) (q (w 0x153402d837709be 0x28843e28a670a92 0x22943b087630e8e 0xf8c258849b1136) (w 0x2274453847d08ee 0x341c1b687a686ef 0x7240e687f31132 0x16141bb88b08c6f)))))) (q (q (q (q (q (w 0x119c24287cf0c6e 0xe8c45489810afe 0x2f9c31c889f115a 0x140c63d43779146) (w 0xdde1bb88a08747 0xffc018802d0285 0x137c01283ea805b 0x1d54527857f89c2)) (q (w 0x1cc4230842d0a92 0x18c433c865d0dca 0x1ea42c0846d08d2 0x1e5424d87970ec2) (w 0x226c4528a8d113e 0x22b41bb88af1146 0x18ac34646378b5a 0x34aa31cc65b0cf2))) (q (q (w 0x18e445846a98936 0x1d8c3b28a671322 0x22b445784f90b02 0x1192397c4671156) (w 0xfdc66a89bb0c06 0x126c69a4733914e 0x1cbc399889f0f2a 0x226c2d6863708ce)) (q (w 0x22841bb88a310b6 0x18de4c088ab115a 0x1e14458865b17a9 0x299c4c886270efa) (w 0x119c2c087630eca 0x16b431484f9151a 0x1a3421d8cb48e5f 0x1944650879d0f7e)))) (q (q (q (w 0x1bac3c2872903b2 0x1cce458865b0c4e 0x16b43978c3f092e 0x1cbe31488ad1142) (w 0x1d9239acc3d1681 0x160c39bc763196e 0x26743f98a530e7f 0x13e4453889d10ba)) (q (w 0x313a3abc8ad0cb6 0x2ebc16182d50622 0xcbc44c86430ca6 0xe041c485d50b5e) (w 0x1a4433c867d0c1a 0x1f1453389910d1a 0x1d8c3b284cf09a2 0x11dc2c083e30ec2))) (q (q (w 0x196c3ab8467083e 0x229c44e88971162 0x22a445784f9115a 0xf641f68cb28623) (w 0x1e164538c6e8eaf 0x20ec5398c8d1951 0x116452981b70fe6 0x121423b87cf07c6)) (q (w 0x2274458865b0f0a 0x166c45788ad114e 0x1cbc18887570622 0x1cd2188c8a1115e) (w 0x1f1464444598f52 0x126c32d84590e8e 0x18a439988b10e5f 0xc4444f87950936))))) (q (q (q (q (w 0x22bc45188a10c6e 0x18e2188c8ad06ee 0x1d8c3b28a671322 0x18cc1d543778b02) (w 0x2d1c32946378cfe 0x1cce57885488c73 0x1cc239ac9a10b05 0xaa435147858dca)) (q (w 0x2bb433c42a5854a 0xddc31686310d1a 0x126c3cb43778cb6 0x1e5617689e48f13) (w 0xeca3cbc4671519 0x1e8c33447a786b6 0x11245ad47ad8e56 0xbe425d87ac8f9f))) (q (q (w 0x263217cc6930d1a 0x112c32044bb8862 0x112e23b85e3146e 0x2c523d6c43108b5) (w 0x216e230883b88ee 0x192244bc47d16b9 0x1940d048a5846a 0x1912455c4651153)) (q (w 0x2eba4c6c6930c1a 0x121423149a18bce 0x294e2248b6693a7 0x1d843a38a210d51) (w 0x14042c34a6b8b06 0x2c562f18d309567 0x138c2c383e5138d 0x2d1e1fd84649683)))) (q (q (q (w 0x291e1c482dd148d 0x161a5aec2151819 0xfec2e84b67938e 0x1d845b34b71842a) (w 0x2e4626284ac96cf 0x30fa5eac3f71639 0x2f8e1fb84f50176 0x2efa3cbc7970b0d)) (q (w 0x26ea5f3c0bf016e 0x19e25f5c5cb084a 0x1d343cf4bfd8f52 0x30b606781909857) (w 0xdbe2f5836f0d0d 0xf8a622c3ef19e5 0xfc4231445188a2 0xc442ac88a0989f))) (q (q (w 0x1382188c8b11146 0x267465d48a38936 0x318e24d84de98b7 0xa82637c65b1485) (w 0x118423184190862 0x229c1888d1302d6 0x344c0b5858b113a 0x31ee44e88a70622)) (q (w 0x229c689816b16f1 0x31ec2b782a1113a 0x2a1c27242a18622 0xf945be4b798a92) (w 0x31fe0b5846298f7 0x5ac2c8890f0aed 0x227445383111a26 0x28941be42a18542))))))))) (q (q (q (q (q (q (q (q (w 0x22760b584608623 0x1902453c4d307c5 0x172a644c3e308aa 0x11d45b24c8d8bc6) (w 0x32ae1b586869953 0x1a141d984d31a1d 0x32d626786729963 0x70c6634cb78d06)) (q (w 0x8e42fb4cbb8ad2 0x54c2a64cbd884a 0xbc05d81da99cf 0x33b608881a499d7) (w 0x3462679c3f909e9 0x2945194cf58ab2 0x97c09284bd05e6 0x5ec0bc854d0446))) (q (q (w 0x1b3c51083a70752 0xe1c3b687610e3e 0x110425e86e6814b 0x5ec0bc822304be) (w 0x97e0b28860824b 0x232a179c56917c9 0x4043fa44bd8692 0x28ce03181dc8dcf)) (q (w 0x2f962ac8a151a15 0x232c53185150dcd 0xaec14946e78af2 0x34161c7869299f7) (w 0x344e1be82430521 0x342a12fc16704bd 0xd246644bd997b2 0x5643504d198a2a)))) (q (q (q (w 0xe441d34d2782aa 0xbd43484d2b8686 0x1a7217ac391074e 0x342a696c2990536) (w 0x1a7a697c389161a 0x152a69ac15702b6 0xf8a2a5c5851446 0x162c69cc56f0ada)) (q (w 0x32962ad8ca49a77 0x34f614c829b03cd 0x230c008800d10c1 0x157c2ae87849a7f) (w 0x28843a386a90afe 0x196c32847858936 0x230c45c89be9a83 0x1cfa6a1c41907b2))) (q (q (w 0x2f1239fc65b0ab2 0x1c69f4d458ab6 0x116439787849a7f 0x32fc45a472f8cb6) (w 0x1fd40e481cb0fa2 0x103439788bb133a 0x1efc4c886790baa 0x1cfc39b868d0b02)) (q (w 0x22dc46188b90ab2 0x196c27c88c110be 0x1cde3c487b88e5f 0x29aa39fc14906f9) (w 0xe2438947858ab2 0x351e15f8290997f 0x7344668be51165 0x119c14b82bd116a))))) (q (q (q (q (w 0x352e30482909a93 0x120445f84651a92 0x118c45e84850fa2 0x42c58e88609a93) (w 0x1aa445d84f70222 0x16043b087471442 0x189446488cd0ab2 0x217c45b8d49112a)) (q (w 0x120445f846709f2 0x11dc1f188bd098a 0x22e44618d4308c6 0x1fd40e58be48d53) (w 0xa5c15d852f116a 0x233445982911376 0x15e424a86090c06 0x231423184671a86))) (q (q (w 0x188c44a84650c42 0x231c4df88bd07ba 0x1aa645c88c30d52 0x52406c8c5f0aa1) (w 0x22ec0d081a30936 0x232435488bf16c2 0x11941ee842d117a 0x13e446188b9137e)) (q (w 0x1b645a888b28d53 0x232424d84e10e9e 0x14b445d87f501c6 0x120c0b587d10a32) (w 0x22e4461846309f2 0x160262fc6a9107a 0x22cc2ac815d1a36 0x119c27c842d119a)))) (q (q (q (w 0x1aa441e846308ca 0xa42354cc5f117e 0x2c242a84c5f8c7a 0x188c44a4d1b8936) (w 0x1aa635488bc9a93 0x353635485c90529 0x35343058b2f1599 0x231c31088c5049e)) (q (w 0x1d1c63188c8965f 0x22d40e685870ec2 0x119c1f28291057a 0x13e41fb88bb049e) (w 0x120445f88bd0d52 0xa526a6c4850fa2 0x93c6a7cb330436 0x11845978d4d1aa3))) (q (q (w 0x318a597c4330006 0x233446485591842 0x119c24088bf117a 0x231c1fb88bb1822) (w 0x22543128623118a 0x1aa41f284f9165e 0x30862ac8580965f 0x326433e83491169)) (q (w 0x231c46587f50cb6 0x22fc2408ca90a5a 0x230c45c84671842 0x32663d4876109f2) (w 0x20f26a6c4cd0b21 0x15340a4815d0342 0x32646a688bf0ab2 0x1d2454287470936)))))) (q (q (q (q (q (w 0x1aa41f284f918c6 0x5744d9883c9933 0x156429d854d0292 0x2a1424d8d430af2) (w 0x13e445d8c630e92 0x22fa6a6c6a907ca 0xf8c2188d4d113a 0xfec45d88611932)) (q (w 0x230c45c88c507ee 0x233459786a91a86 0x227645e88c91166 0x22ea597c48110b9) (w 0x2cbc1f18b611932 0x23346a188c31172 0x231c45e88c91166 0x1cba597c89d0c42))) (q (q (w 0x350c4618b5f0c1a 0x2bbc45a472f9196 0x1a4433c83890baa 0x1d942ff8a671322) (w 0x119c6108d4f0ec6 0xfe4465865b0e5e 0xf8c64c88bb19e2 0x350c27c88c31172)) (q (w 0x16b446488b30d52 0x189444a8621118e 0x2cbc45f8559113a 0x231c61388cd117a) (w 0x2a22354c89d0c42 0x2c22397cc630936 0x340c5b2489580ae 0xafc149489d8a56)))) (q (q (q (w 0x2cbe2ff864695df 0x1522255c4c50955 0x30862c18a239446 0x2a1e2a88a8709bd) (w 0x14f629e83d90a81 0x16422a0c8c31a7d 0xda41db4c998906 0xeca6a1c2c71a7f)) (q (w 0x354e1cb8d4d86c6 0x231a445c2c11115 0x355e15d8d559a92 0xeca6accbcb176d) (w 0x8dc5d84d5b872e 0x15025d8c095012e 0x64a6aec399072e 0x86a059c18f0166))) (q (q (w 0x824147418f8466 0x63413980789abf 0xda42a04d618316 0x7ec14a4d6386c6) (w 0x359e0e188129acb 0x1a0222ec3f908b9 0xb743294cfd99fa 0x2da468a8b729ad3)) (q (w 0x345623e845a96d3 0x35ae2768ceb09e9 0x35b60f682b31579 0x200a6b7cb0d0751) (w 0x29241d54d71866e 0x2e465c884f49493 0x77a6b9c11110f5 0x26f427a4d758172))))) (q (q (q (q (w 0x2d8c23289bd88c6 0x8441954d7787f2 0x35ee15e82909af3 0x35f60ee81db0529) (w 0x35fe1e283c708c9 0x29226c0c1111aed 0x8cc10b4a49866e 0x2bda6c1c5cb0ba6)) (q (w 0x59c0ce4d858bb6 0x362630c8a0c9b0f 0x2f9e0858be7033d 0xea26c5c10b0345) (w 0x13d26c6c3870382 0x363e1fc8b63098a 0x67a53eca7d06f5 0x42c3f84d918216))) (q (q (w 0xfdc2e94d938ffe 0xfce1f983e29b2b 0xca26cbc3f71b05 0x8640f7822f05d2) (w 0xb7432a4d9999c2 0x367656289629b37 0xc5a6cfc44f0929 0x34c44ab4da185ba)) (q (w 0x2efa6d1c5a50b4e 0x26f61fb8b53137a 0xb3a6d2c3f70ba1 0x1acc0374da7890a) (w 0x11c44b8406f8d36 0x36a614e8d0a8d67 0x36ae08781091415 0x36b6001800b0235)))) (q (q (q (w 0x35d26d7cdab0349 0x36c61958327021e 0x2cea576caed0d1d 0x178c2e64b3b87e2) (w 0x7b41168b0e9b67 0xc9c087821903de 0x11f41ff4b0f8652 0x196c28a86a69b6b)) (q (w 0x36e62b6816a9b6f 0x2b1c6994dbb8b26 0x243e4878b649a67 0x2dea6dec41b07fd) (w 0x1ac57b4dbf9762 0x17b43204dc180d2 0x371607884e09b87 0x23c442081b70fa9))) (q (q (w 0x214c0a5882e9b8f 0x188c47c4dc991c2 0x373634f86f09b97 0x373e3f282bb11f5) (w 0x257c00680070edd 0xad415780069ba3 0x3400388649ba7 0x76c1474dd591ba)) (q (w 0x7e4006800703ba 0x376624d8bc49baf 0x375a6eac0111ba9 0x343af4dd78022) (w 0x213c008884f000e 0x2bb6576867a9bb7 0x1c006801110d1 0x196c62e4ddd91ea))))))) (q (q (q (q (q (q (w 0x19f26f0c49b1bbf 0xfec01a4de38e6a 0x379e24d8c5c9bcb 0x37a611a822f051d) (w 0xa52021c043027d 0x8bc1494deb849a 0x15642ad88349bdb 0x37c62b188e69bdf)) (q (w 0x37ce41985150fd5 0x37d64a185151001 0x37de46c855b1039 0x64a6c8c1651b21) (w 0x37e62b7859108a6 0x2f126fdc20f0659 0x129c1f14dfd8ab2 0x209c2b489449bff))) (q (q (w 0x1f344b74def9bde 0x167c32d865f1122 0x163c5c385769c03 0x1d2e3a588a29c07) (w 0x1e2702c2130529 0x381e0c4818d08ae 0x38261eb83d90aed 0x2e32565cdef1595)) (q (w 0xdac1db4e0b9c12 0x383e10982929c1b 0x3846244848f07c5 0x182a709c02f0525) (w 0x109460c4e158b36 0x306a60cc6830d0a 0x306433984cf07b2 0x306e2f186428ce7)))) (q (q (q (w 0x1a1a70bc5ef1149 0x12441f14e1986be 0x387614b898e9c37 0x212270fc4250bed) (w 0x17ac2e64e218ab2 0x389631188529c47 0xf8a435c50910d5 0x1182713c6170bca)) (q (w 0xd6c1934e298906 0x239428487f69c57 0x38be0198d6a9c5b 0x3672718c35b0d0d) (w 0x200a719c9490a02 0x254271ac5010a12 0x38de71a880f0a06 0x38e649385150ffd))) (q (q (w 0x229a71dc357076d 0x164c5c3858f0842 0x17cc31f8290914f 0x38e449945f38842) (w 0xc0c1934e3d9c6e 0x390653a8a0a9c7f 0x253a721c7990d1d 0xba2722c80d0a06)) (q (w 0xcac1938e478172 0xa3c1088abc9c93 0x392e0f6826904ea 0xa42726c4230091) (w 0xe5c6ed4e4f849a 0x93c1484e518732 0xf5c5db8a189ca7 0xb241618dda9cab))))) (q (q (q (q (w 0xdac1b28dda9caf 0x1a0c2678d329cb3 0x30ac32b4d338d0e 0xa4a72dc49b1146) (w 0x118a72ec2390466 0x38f272fcdbd0be6 0x1a02730c4f90d0e 0x16ac1f085a70a76)) (q (w 0x1bcc39e4e6387b6 0x1f2c0e6884a8e7b 0xb0c2a049df93be 0xb1c2a04e658592) (w 0x2e4c41e4e678582 0x164428c816a9cd3 0x39b65b085929cd7 0x28b2737c0d1028d))) (q (q (w 0x39ba516c387038a 0x2182738ccf706ce 0x33aa739c0f701fa 0x139c2554ceb8792) (w 0x36ae0898daa8957 0x371a6b1c3591ac5 0x38d471c49df93be 0x1f3e1e387ce9b8f)) (q (w 0x39ca529c3c914a5 0x443da4e3581fe 0x11f623e8dc28f6b 0x34026e1c1151bf5) (w 0x279c6d74d0187b6 0x37ee2d48e269b5f 0x27723c8c3dd0f21 0x1467249dd8012)))) (q (q (q (w 0x1bd61df86f499cb 0x3062453c5a7114d 0x7dc7384c19958a 0x2e0e0018b829c4f) (w 0x38023e6c59f0f99 0x7e43da465d8cba 0x380629287568f6b 0x34626b6c1f51ad9)) (q (w 0x2ccc72f4d198396 0x2960a980a49c73 0x21e34d86b5010d 0x1ad64a981ad1069) (w 0x33826eac8dd1ba9 0x196c4e24e5f841e 0xbc0d149c598c6 0x3340b28e069ce3))) (q (q (w 0x3142703c00b072e 0x171c0c74c518006 0xd441d84e738066 0xd5c1a88dd69ceb) (w 0x39e65b28c489cef 0x119273dc1091739 0x8626dac4611b6a 0x39f672482e9000a)) (q (w 0x16a43214e7f85fe 0xbfc1944e818b4e 0x3a16598839c9d07 0x3062743c165162d) (w 0x7e40ed4e898422 0x10b45434e8b801a 0x207a746c46107ca 0x332c2fb4e8f837e)))))) (q (q (q (q (q (w 0x379c42445f78b9a 0x1b74384834c9997 0x1b763e78590869b 0x2c5a384ce7b0021) (w 0x3a460848ccf999e 0x25a749c0ff033d 0x1edc3c44e9580e6 0x36c410781da8f6f)) (q (w 0x4240878d7c9d2f 0x3a6e18686829d33 0x3a7634183030651 0x1c4a74fce510765) (w 0x446be4ea1871e 0x7e46e98ea3801a 0x1daa752c2af056a 0xabc6e9800d0022))) (q (q (w 0x23dc1a88ea7856a 0x443ba4ea992ae 0x258c755c007001a 0xc21986969d5b) (w 0x3a5c74c8cce9d5f 0x228c4934ccf9afe 0x3852758c94f126e 0x196c49a4eb38c1a)) (q (w 0x156447f4eb59262 0x1cd639a867e9d6f 0xa3a75cc0b7022d 0x28ac3484ebb849a) (w 0x10a40254a2b992a 0x3af60838328992b 0x2d8275fc49b0ca1 0x158c6304ec18ade)))) (q (q (q (w 0x39de2d28e769d87 0x258c4af865b12cd 0x28bc32d8dd09d8b 0x1c00680110eea) (w 0x440f04ec59d8a 0x3b1e2d28007001a 0x76a764c2110bed 0x7e40068ecb8022)) (q (w 0x25d432d89709d9b 0x20cc2b189429d9f 0x20c42b189409da3 0x3b5632d88ca9da7) (w 0x118a76bc4d316d1 0x22c0bd4ed98066 0x16c034817a8117 0x3b7623885849db7))) (q (q (w 0xa4a76fcb9b08c9 0x10645ad4ee1841e 0x2d6e27884f714ee 0x2d12771c5091145) (w 0x107c3434b4587ca 0x81c14944218842 0x3b9e08683289dcb 0x1c4a774c211064d)) (q (w 0x280c38947998f32 0x12043244a038b06 0x32de65b8e309dd7 0xad46af4eed8bde) (w 0x3bbe31088509abf 0x3bc63418cb50d0d 0x2aa2779c36b0bd6 0x3bd61db858f046e))))) (q (q (q (q (w 0xc6277bc36b0d05 0xd947634ef985ba 0x1c4a77bc6831dee 0x364a77dc3a9143a) (w 0x1fc26c9c4db0222 0x1fc277ec109021e 0x1c403800d0022 0x1c0ee4eff900e)) (q (w 0xb9c1934f018022 0x3c160a588269e07 0x1b52783c5e319bd 0x5747824f098f3a) (w 0x3c2e312876a9e0b 0xa4a786ce811bad 0x90c1474f0f8436 0x3843ff4f1183f6))) (q (q (w 0x18944964f1381e2 0x3c5e31288089e2b 0x25aa78cc6251279 0x1c43d4f1b8c4a) (w 0x5278ec00d0022 0x1f1a78fc7730386 0x1e2790c1c3037e 0x3c8e0c9818d00be)) (q (w 0x38ba692c15d1a49 0x204a717c0030012 0x2072792c15302ba 0x38c46a4f27829a) (w 0x22ea794c7f7107e 0x3cae78987f501c6 0x3cb60d781b30fb9 0x1602797c00d0029)))) (q (q (q (w 0x252478e45818a2a 0x3cc6003876a9e3b 0x3cce4ab800d0022 0x20fa79ac0111ba1) (w 0x192279bc7d30102 0x3c418d4f39890a 0x3cf614f83a89e77 0x191279fc0fd0349)) (q (w 0x6c41d34f41890a 0x1641244f43866e 0x32aa7a2c37906f6 0x1d42b84f478bd6) (w 0x252a7a4c18d0312 0x126c6cd4f4b8c4a 0x19542a286909b37 0x289c3cd8a6706f6))) (q (q (w 0x19a437e87a48a8b 0x1a1a334c2ef05c6 0x1bf629a8685114e 0x1a02453c0f70345) (w 0x2eda2d5c5ab0b4e 0x24ac412856f1206 0x6c44284f4d8a46 0xaec1da4f4f9012)) (q (w 0xe542b18a2a9ea3 0x3d4e16083b49457 0x153a627c16b189d 0x32409543118622) (w 0x22ec7958c749eab 0x3d6614882a09eaf 0x3d6e3ec8081108d 0x15943954f5d913e)))))))) (q (q (q (q (q (q (q (w 0x21fe1c8887e9ebf 0x276c7b0c1671415 0x3d867b081a09ec7 0x1cb27b2cdab0345) (w 0x3d7a2b2c5670aca 0x40c1954f5f8ace 0x30361098c0c9ecf 0x1a8a7b4c0230409)) (q (w 0x6227b5c33d0666 0x5944d94f6d80e2 0x3dc62ac89249edf 0x35a64988eb51ad1) (w 0x16127b9c5fb08c1 0x15a44124f758ab2 0x3de61168cde9eef 0x3dee3298ad906f1))) (q (q (w 0x15642b387c5015d 0x2b9c38b850b0a22 0x3202057c3a718de 0x12cc21b840b04c2) (w 0x15342c285830d26 0x1c2c3ac8a110f72 0x34bc1be83110e22 0x6e41c4855902ba)) (q (w 0x3dfe0ac86949efb 0x1a0a7c0c6211259 0x185c3234f838bc6 0x3e1e29a86849f0b) (w 0x388a7c4c621125d 0x1b7c3c34e238412 0x24940ae8bc08f0f 0xa5c1484f8b885a)))) (q (q (q (w 0x3e3e24986489f1b 0x8c0ec8d270ef1 0x27a477c837b1ad2 0x2404520870b0f8a) (w 0x24c416e838910e2 0x110c3178c809f23 0x1a3c13084b90822 0x27b433e867b0e26)) (q (w 0x3e4438b87a90f72 0x24044998a5f1d6a 0x24c447683891252 0x120c2c94f919176) (w 0x3e4c36e8e289f27 0x35666ac8f928dbb 0x164c2c7856d1c21 0x1f646ac88249f2b))) (q (q (w 0x13e42a98b429f2f 0x3ad46378f9995ce 0x3e5c4934f9b9262 0x24ac0dc81b50356) (w 0xe9c7958f979206 0x1c2c38187171df2 0x1ffa7cec8bb0e1e 0x24927cbc1b11f2e)) (q (w 0xe247ce837b02ba 0x211c45d893105ba 0xcc2324f9d91da 0x39cc3414f9f8d2e) (w 0x18bc34784650cb2 0x18247cf8c1b125e 0xa5c14982910bfe 0x1c2c38b87b90752))))) (q (q (q (q (w 0xe24492815d06f6 0x24c416e88471f2e 0x23547ce8a5f065e 0xdea7cec8bb11da) (w 0x29043858ef91a3e 0x18c5054f9f85ba 0x3e8e4ed87fe9f43 0x2dc1488e131f41)) (q (w 0x1ffc7b188249f43 0x68405b81c70382 0x3e7c38b4f638346 0x282a7cfc389074e) (w 0x3be403183371f46 0x1c3c0fd8703052a 0x52405b837b1502 0xb740d181a101b2))) (q (q (w 0x23b41c48f9d1262 0x21ca7cec8d51176 0xda44394fa38732 0x354c1da83b70732) (w 0x3e9e10482929f4b 0xe727d4c1fb051d 0x1ab46894fab861a 0x2e047068fa29a27)) (q (w 0x2cc45064fad876a 0x3cac1da8fa5076e 0xad415788729663 0x2c227d2cfa51aa6) (w 0x158c60f86930c1e 0x3b403e8d53104a 0x1ee44c580e71e56 0x1c4438586d70eb2)))) (q (q (q (w 0x21cc492815d06f6 0xaec157892f0fb2 0x22ec43882bd056a 0x1b5c598898a9f5f) (w 0xb740ae837b0e22 0x2c0a598c8d51176 0xa44149824303f6 0x3e8e1cb8fa29607)) (q (w 0x211c7d78b311249 0x235445d893105ba 0x3ebe19783b29663 0x24947d2815d1eae) (w 0x2cc41c0838f104a 0x2cc646a8931108e 0x283418b82691f51 0x3d5e1da83b7065e))) (q (q (w 0x2092598cb311f39 0x6bc0d487ff1aa6 0xaec15787d910e6 0x52c53f4fa9856a) (w 0xe0446a88251eae 0x1a9477c4a7f876a 0x3e947d18f2b1bd2 0x22ec49882dd14fe)) (q (w 0xcbc1da838111aa 0x2cc44238fa9076e 0x7ec5ba46a59f3a 0x3dc1c7816d1502) (w 0x21b40d1882501b2 0x29fe46a8d530342 0xa52598c4711ee9 0xc401785d30c0a)))))) (q (q (q (q (q (w 0x275c0d18f578236 0x1a94310892d14fe 0xabc43982bd125e 0x24c416e8f9d056a) (w 0x356a53fc8d51176 0x31f45814f7586ca 0x24c416e83b50702 0x1a947ce88d51176)) (q (w 0x3b434a46a594fe 0x2c0e788837894ff 0x3e8263ec475176d 0x6840d187d9057e) (w 0x102c57a4f119ec6 0x13c261809f003a 0x160c2c286910882 0x1ee40bd81790332))) (q (q (w 0x1c2c36686d71422 0x52c2b4837b0e22 0x156450d404f871e 0x28541d5444182ba) (w 0x108c3244f9d88e2 0x2edc2c744298852 0x4f401584269f53 0x3ec6182830b0282)) (q (w 0x339a7d9cd130ed9 0x12dc3364fb58ab6 0x3ede3bc81d88cdb 0x3ee67b789db1ec1) (w 0x3e860d18fa10341 0x38427ddc4d10325 0x3ef62c785910a5a 0x2cda581cb031b41)))) (q (q (q (w 0x11827dfc7170e16 0x191a6cfc97f1b3e 0x2c146d04bdd97ba 0x24d2582c1fb0baa) (w 0xd9443946a58d4a 0x3e463128f909f83 0x24bc4968f711a41 0x310a7e1c6230c4a)) (q (w 0x1a3c4d2860d08ce 0x3e0c343865909f2 0x2696496892f1526 0x24bc5498d331835) (w 0x3f1649689031256 0x249c0dc8fc31f21 0x211c49a88ed113e 0x3e467c888469f8f))) (q (q (w 0x227462185f9180d 0x24bc4968a930902 0x240c49586230c4a 0x3f1c7c88c07913e) (w 0x24d4352889f11aa 0x7642b387229f23 0x2bc57385110a16 0x3ee43ff472398de)) (q (w 0x3f1e0e281cb104a 0x24044988eb50e46 0x227c31289351252 0x235449a8389124e) (w 0x23b47c8893314be 0x3f1c7e147238d4a 0x175479c4fc3913e 0x249c7e187229f8f))))) (q (q (q (q (w 0x23b449a86a511aa 0x154c35347239f22 0x3ad42c9859109f2 0x120449a893314be) (w 0x227467f858a8d4f 0x12043538a93113b 0x188c312892f125a 0x1a9e44f89031256)) (q (w 0x191c563845507c5 0x3e4622b809694bf 0x23b41c486a70e45 0x1a9e46a89350d4a) (w 0x1662391c0810fb1 0x121404b4fc98a22 0x214073869e9f97 0x1ddc381831d0106))) (q (q (w 0x3dec1bc81d90e1e 0x24044988eb505ba 0x189446a88bb10e2 0xa2c49986a5113e) (w 0xa2442386a5113e 0x19ea7bdc6a5113e 0x1f143d4867d1f92 0x1de43c181d91ad2)) (q (w 0x189443889290d46 0x3ad449a838b071a 0x19ec1668fc69f93 0x290404087a90fb2) (w 0xb747e481fd062e 0x22ec46a89311d6a 0x24bc49388470d4e 0x24cc352889f0c46)))) (q (q (q (w 0xb343914fc79ef6 0x24bc7e3832f075e 0x211c7bd83810c46 0x3dee352889f0d4e) (w 0x1c8c7e3c2cd1e71 0x18944978f7b1526 0x1a9c352889f0c46 0x7f418b4a93908e)) (q (w 0x5547bf4f7b867a 0x190427c8c3c9eff 0x1a3c2a9860d1686 0x1c2c4c887b90e26) (w 0x30f624083790e1e 0x16447a68b4b0a7d 0x18944968c390b26 0x227c311892f0902))) (q (q (w 0xe3c1448c3c9e9b 0x24d44998eb51e9a 0xb7444f8623125e 0x3d3645d8c071262) (w 0x2d9253fc0e714fd 0xb6a7e6cf931796 0x914123820303fa 0xb6e1618c76848f)) (q (w 0x23543528f4d1525 0x31de1c78cba9527 0x1c4c1c68f6b1f91 0x35a40ec87791ee2) (w 0x1c0c3ce87b91ef6 0x21c4494870f0e16 0x189449882dd126a 0x290471e84589e9b))))))) (q (q (q (q (q (q (w 0x21cc6d0892506c6 0xecc16482c3065e 0xdfc1c08287076a 0x6840a48f4d166e) (w 0xb744938623125e 0x24d44998eb51262 0x2354352889f1176 0xeca22cc6a71526)) (q (w 0xb0c7d1887306ca 0x2f02549cfad0592 0xb0c7e04f4d9442 0x24bc49689a11f06) (w 0x188c312860d0cb2 0x1c2c3dc86930d22 0x3eb6311892e9343 0x2e3e5c78a939526))) (q (q (w 0x2684349860d1835 0x24bc49689250ab2 0x1c2c31186250f72 0x24c44938b8f166e) (w 0xe3c54988249343 0x22ec46a84591342 0x1a9c49a86a5113e 0x26865b2859288b3)) (q (w 0x2a4e2b6856f02d6 0x16442c9856f16c9 0x3f0639081d8971f 0x3dec6b48fc98d3a) (w 0x21cc38387c505d6 0xb2416187c30f72 0x9142a98a5f0e26 0x281c61e8c390b22)))) (q (q (q (w 0x24a4311892f0902 0xb7448188711256 0x189475a89351262 0x24ba61ec9331176) (w 0x1a8c2b685dd090e 0x13e43bc858f0b26 0x35a433e867b03b2 0x1c04520879b0f52)) (q (w 0x21c449589291b42 0x18941c5838d1206 0xe047d7838f104a 0x121e49a89311d6a) (w 0x19f433d84110b31 0x35a22eec7c50f52 0x1e0c75a85dd03b2 0x121c0fe86a30ef2))) (q (q (w 0xe341c58faf0c4a 0x24a44998c3d0702 0x301c45d893510e2 0x227c46a86a708b2) (w 0x27e41d244598d4a 0x194c3368656890f 0x1a8c39087a503b2 0x105c59f45dd8d3a)) (q (w 0x19b62498590882f 0x297a352cf2b108d 0x13e42c546a7899a 0x1e961b68f868b17) (w 0x34ba45dc2431545 0x1ffa4fcc2970486 0x16bc0ec4c079862 0x26447af867b0eee))))) (q (q (q (q (w 0x31bc057871b0a22 0x2be0dc83a715ce 0xe244938d19180d 0x31ba61ec45911aa) (w 0x249c3ff8e3d0396 0x3ee47bb4d699266 0x2bc4238927187a 0x235449383891262)) (q (w 0x3ad46b489011252 0x235449a83891262 0x27e414940af9266 0x27e60ae82111546) (w 0x3bec3e182971a25 0xe242ac815d0e26 0x24cc46a89250372 0x3bea61ec9271262))) (q (q (w 0xe242ac8f7d04fe 0x227c49286230372 0x249c4948901187a 0x30f6498893311aa) (w 0x30f44238c3108b1 0x24cc05783490ffe 0xd7c43940af926a 0x18746774c3d86aa)) (q (w 0x386a30ec6470c92 0x3a5a245c61d0916 0x18345ee461d9ca6 0x1c745338a110d26) (w 0x2ac3ca4bdd8e32 0x3a5a3cac37d06f2 0x2a45844cef82ce 0xdec21f805d00fe)))) (q (q (q (w 0x3df44c58c1f0d26 0x24942ac815d17ca 0x1b443858a2114ce 0xea43ec87170e32) (w 0x24a44808297057e 0x24d41c4892710e2 0x2f726b4c62911aa 0x2f761c489271ee2)) (q (w 0x1f0c7c58eb30d25 0x3df468982430eb6 0x2404492855902ba 0x16b41c489271252) (w 0x2f741d3832f1f8a 0x235449a83891ad2 0x2f76314889f015e 0x2dd410884331b69))) (q (q (w 0x30f43848e970006 0x240c49582b30572 0x1872689c459015e 0x30f414982070e12) (w 0x240c4958d131c9e 0x2f744238459015e 0x2cc4492461d913e 0x2f7649382b10fb2)) (q (w 0xa3c689c2111f01 0x93438e8a1117ba 0xe241978c3d074e 0x227c05788d5126a) (w 0x2f7630e892f08b2 0x24946b4c0d91315 0x2354310892d1af2 0x1c5c70dc6d108b2)))))) (q (q (q (q (q (w 0x235449a83890752 0x18bc7b886929d67 0x2f747598e1b0f72 0x235449a8389124e) (w 0x2f7630e892f113e 0x209423382b11d29 0x2cc463885850fb2 0x1c2c5108a671422)) (q (w 0xe9c38b87190e3a 0xe2422c832f187a 0x156449880af11aa 0x333a70dc935124e) (w 0x2f9423384610866 0x249c22c892511aa 0x344c1494eb3926a 0x249470d8eb3052e))) (q (q (w 0x227c22c8bdd108e 0x1c8a30ec61d125e 0x2bc22c8c3d058a 0x2f7647688470c3a) (w 0x28445ee86251349 0xea438c871d14ce 0x24d41c48927052e 0x23b430e80af11aa)) (q (w 0x3c524d2c92f108e 0x116461e86191836 0x18947e24bdd815e 0x2bc49789a517ba) (w 0x187431188ed0c3a 0x187413d8fc311da 0x2bc49a892711aa 0x33bc0cd461d91da)))) (q (q (q (w 0x19ca0cdc0ff1ede 0x3f0a4d2cc190606 0x20943ff83610336 0x6e40e281cb108e) (w 0x240c49a80af0c3a 0x249c476845911aa 0x57445d837c815f 0x262c4ec837a8337)) (q (w 0xea438b86d10e16 0x3e4505461d82ba 0x276611e8c0a9177 0x12462f284910c91) (w 0xd842f485370d0d 0x1ffc5db8a068a6f 0x120442e8f9b0692 0xe2405789031256))) (q (q (w 0xc9a5eec8ed11aa 0x24d2605c2ff060a 0x24cc4968f8917ba 0xcb45ba8daa97bb) (w 0x15140cd82d5108e 0x1c6422c821111aa 0x2a0a2a2c7170e16 0x249260ccd0b052e)) (q (w 0x24d44988eb50a8a 0xe245ee8c191266 0x116447688d5126a 0x154c62c4545913e) (w 0xe2438c8a670e26 0x30e46fd4bdd9262 0x1f6424986470c92 0x2f746858da9052e))))) (q (q (q (q (w 0x3c54311892f1206 0x23b446a8935015e 0x164a2a2c5451266 0x209252fcc3914be) (w 0x2d946388d011a76 0x299c240885d124a 0x1c5c38c870b1442 0x24d4481892b1a16)) (q (w 0x17f45ef4bdd9262 0x2f7414b84810c8e 0x235447680af0a8a 0x33945ba8a0a8a8b) (w 0x66c41288471d0e 0x2884533892518e2 0x306438b87190e16 0x24bc310892d0422))) (q (q (w 0x24d41c489310a8a 0x66e22c88ed11aa 0x3eb25eece871ec1 0x66e0cd889f0a8a) (w 0x39222a2c24d1545 0x2d942c74c19840e 0x1ffc6818bb6987b 0x27b433c83490baa)) (q (w 0x1f0c3df871f1322 0x240c4958eb50d22 0x24cc27c89350712 0x281c61c855311aa) (w 0x23b405784810b22 0x281c2408591121e 0x243e05789031256 0x1f6429681c70ffd)))) (q (q (q (w 0x24ac336858f19a2 0x3c444234cef9206 0x124c52f4d139f2e 0x344c44f829d0fb2) (w 0xa5c481892b19de 0x23b4057819b121e 0x59c0de8824921f 0x6847de8dab0ffe)) (q (w 0x24ac7b187d90346 0x66c7cb88471206 0x297e22c88ed015e 0x23b47cb8c31108d) (w 0x24c2677c4590336 0x1c645338d138e26 0x33bc3ff834913da 0x154c47688d50712))) (q (q (w 0x36ae1b086fc99df 0x20942b68e11171d 0x1ffc0e381bd0fb2 0x37ee481892b1b56) (w 0xa5c14f8fa1113d 0x297c6fd893319de 0x23b422c8f97108e 0x243c497819b015e)) (q (w 0x4cc04a40af926a 0x7bc7d883248267 0x34cc321419b85fe 0x144132806e913f) (w 0x1a4c06d80df088a 0x299c4d4817b06fa 0x1d8c36c86cf0d5a 0x1be0a5838f0eda)))))))))) (q (q (q (q (q (w 0xd5c7d18f5310e5 0x37e22c80af06a2 0xecc1db82c71f45 0x2fea06fc0af01be) (w 0x243e1ad85e3057a 0x206a52fc339074d 0x126c5804cef8672 0x20e641c82e49a67)) (q (w 0x37ee4bd85591285 0x1ea41d3868b0cf9 0x2c7e14e8b1e9c37 0x1952759c08110b1) (w 0x20415046558936 0x3bee2f38f389d6b 0x34f4395843f0d25 0x18844174d3d8662))) (q (q (w 0xf042724f11905a 0xa4c1504f15877a 0xa5c0fd82811ebf 0x75c05588388503) (w 0x3d8e2f786489073 0xeaa7b8c28f0541 0x3df619a8f77854e 0x50a7c4c6250541)) (q (w 0x295c5ff4f8b847e 0x3c437f4a5781e2 0x156434846ff8e2e 0x3e6e312896e9f2f) (w 0xa847d0c2b10521 0x9d41368c1a9f5f 0x3f0e04087e29f63 0xa827e2c0810fd1)))) (q (q (q (w 0x14042c14fcf94f6 0x3f4e31182a09fa3 0x1f94280814d1bb1 0x37663f387c90fb6) (w 0x1f9a2e8c5eb0ba1 0x140c3fc4fd58102 0x1334212853a9faf 0x1d2a7ecc6850d06)) (q (w 0xb2c3244fdb8ab2 0x202a7eec4850bde 0x12f43fa4fdf8c46 0x2d243fc44bd9616) (w 0x156439a4b499616 0x1db4142898e8e6b 0x3943f6498f8b06 0xa827f0c4db1e56))) (q (q (w 0xadc7724fe39546 0x30066008292856f 0x3c060fc800d1e01 0x1a127f2c0810fc9) (w 0x188c4174fe786ce 0x3d434c86be9fd3 0x3fb639883ea9fd7 0x3cd27f7c3e518c5)) (q (w 0xce43e84f3592be 0x76c1934ff18fce 0x1fa42ac87da9fe7 0x388671088589feb) (w 0x3fde417814d127d 0xdfa7fcc0810fb5 0x1f4a7fdc31d050e 0xce46644ffd8102))))) (q (q (q (q (w 0x38846904fff8a02 0x299c638500190b2 0x3922801c70b1442 0xa241be5005841a) (w 0xa141448d2ea00f 0x167c33c500982ba 0x178c343500b8b46 0x249407888bca01b)) (q (w 0x1a4421f8c82a01f 0xf142e54c838d1a 0x2fdc3a750118796 0x3a561628e9497ef) (w 0x3792809c0750129 0x379601e8103042a 0x3cbe00380111e5d 0x4056001800502dd))) (q (q (w 0x25d274ac4851d29 0xe0413c50178ab2 0x40660ae88b284f3 0x4f280dc0750315) (w 0x77c7f9501d81a2 0x34461ae8d109fe7 0xf2c00483c51b05 0x3d635f80f4a03f)) (q (w 0x25235fc2cb1df5 0x1b240b14efb80e2 0x189442841638d36 0x7140e687c88d93) (w 0x408e07c875ea043 0x409619c85010cfd 0x409e26684d5027d 0x20ca814c66f1fcd)))) (q (w 0xce47564cef99de 0x34c0a3502b8a82 0x40be311893ea05b 0x3400380110ee5) (w 0x40ce0698140a063 0x10358a5e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,569517707961641409315949715604),(33,7969898747490334834823),(39,20771215915279992755492794126762762269),(55,480499473145944359174848778923432426545168),(67,19948973277228446670471174),(69,703177749821777115434740563985),(82,58654213782778251633642296189116481565),(87,14362869846),(89,990895282651816076),(106,65289853400927223210492040),(111,117658281451606),(122,118477903405421912725274630),(146,212523165492200682788326650029407069528578917757329434),(153,8006823760835212615820),(177,1338782645162543749576811622776838),(180,10604478619),(181,1026944424327389378),(199,1049465169229701254),(205,57128534202868601499861136),(232,80273610948643),(236,23757373539),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873797843311214726),(252,107214464712872),(258,10847144907794660253702),(267,819750800968704134),(268,1035923583082487942),(269,1035927981128999046),(277,125732122414916735919767560),(288,70124486732194071539032209),(291,2028404386284037923464322595741730),(292,1342097980676988938),(296,95669055742090),(303,6715331001493094449206),(316,8707655931444491026493),(320,401447),(336,1425454),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(347,100617059377297),(365,132505111371949),(368,11289668611578937106450),(369,11289920813158069854226),(370,11289920815357093109778),(372,12081062034),(377,37782510927659966457446429),(378,114859759342597481028821024),(380,517249969341432039186687935647780430217282),(392,27808651491857247890653210),(422,2028399433919380983149711151349784),(423,614054529363309102598229131288),(439,1121523315305160857),(440,1116998273120780461),(443,37783396492999085485949016),(465,12618009843415447429145),(476,1085473625686343825),(487,14794739153262386675778),(501,1468229558448218118),(505,69823878766432928203858114),(511,1035945575462789254),(522,128452205653182433972502536),(523,1085497268072161446),(528,136903225057464),(531,977373487780929670),(532,132504641470601),(533,65289669010057027776749704),(535,181424519471114),(544,309514329630138465305336471574),(549,1121528813870309581),(552,8744783628215627874498),(556,14362787926),(558,118211460284551),(574,136905372827849),(579,19647258443769736931442730),(581,616566985757421325704538464401),(582,29319698112917294823981078),(584,1085494517279621265),(593,68915893012521213693763723),(594,12470512453668838203410),(596,14363033811),(597,14564352151),(598,14228807826),(599,14363025554),(605,1679505),(606,1116992773347090489),(667,1121523314298642585),(670,1117015867454570648),(672,819754099772031030),(674,127005875364013),(677,240188176272891670371462545434),(690,123315045737123898500644930),(697,15034196124),(698,12987016787981636993041),(703,103375185313602399407587400),(704,12987052816778924785689),(709,123709823778905),(716,1621353595046060072),(717,1884387),(725,16711983320),(744,1121523314097201318),(747,13872496542763753201752),(750,503638508511097501600358499547805483597858),(752,13282160193960348811304),(760,1117024664621465768),(761,8597218681173656813736),(762,1117020816129196200),(763,9150666051479267508390),(778,1639371844329504812),(781,124258572689581),(782,3732416480631746550397719739105311),(783,131957301805228),(787,213862528630830),(795,931027628072796158036596424736),(796,111832427540413526741770338),(810,13651113095329869389874),(814,569488992394374353920775962668),(820,36272091640008663909163026),(821,13724936101522781667380),(822,132506252443793),(824,16645005492),(825,75264487744119317680521383),(836,1121520015226888345),(842,14351864145614343323654),(843,126458200146054),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,7896026205551489368087),(851,72846193342493847952310448),(852,14564114486),(853,1932097572630560800),(854,3547451),(855,37782916774058281973399612),(857,1080926589241925649),(858,1008892086759727135),(860,3252501),(862,3350805),(863,132506654679185),(865,3449113),(866,3514649),(867,3547417),(868,126454440779806),(869,3416349),(870,3514653),(871,3547421),(872,3383583),(875,3514655),(876,3547423),(877,3318049),(878,1026944424058880145),(879,14647165183078376472610),(880,14794739135668052885538),(881,124523196595302106745061384),(882,14499591248083033849922),(883,74960116147105199498666038),(885,215511796072494),(886,224307889094702),(889,3350827),(890,3689727158897085054986),(891,3186995),(894,1121520015294005401),(895,11843201539279130345503),(897,3449143),(899,3547447),(900,68915560944106289157628051),(901,3383611),(902,96768768565387),(905,14020088512500852293692),(906,80273610948675),(911,3547457),(912,3187043),(913,963849490866233375),(914,3187015),(915,14647165200672710262850),(916,3219811),(917,14942313105852063088706),(918,15052993570294320398402),(919,34760011924706101771681818),(921,1558296054712647751),(922,309521583664748077786442694688),(923,115157858681792632854347863),(924,3285347),(926,2711851),(927,1414215499172503594),(929,14905428604010761609222),(931,3383639),(933,284755528881373903497283764246),(934,3514711),(936,2842945),(937,2842911),(939,14497276105),(940,3514715),(943,711649014735487006),(948,37782916796576829731733536),(949,1035908187906162790),(951,80273610948722),(952,1080944184179867760),(953,702641815480746012),(954,1116972981198831736),(957,3383655),(960,13318999627365622546498),(962,20771520163812818279267756103218511904),(963,277331515718200797126260490274),(964,124829265238709666251997271),(966,125903880405126),(967,136355079839911),(968,15101173958),(969,8892375595203209781421),(970,52174511276858908223245567086349860904),(971,12987548277609457188896),(972,13688047119174080364604),(973,3416435),(974,3449203),(978,1121530462734917785),(979,136902151209143),(982,13960323270),(983,11585118278274758623261),(986,1026919683100868776),(987,124829892846855582105927767),(989,1715919842378825750),(990,11806208973589243494429),(994,3383667),(998,2454431560583041301546289728946210),(999,1026942225639629000),(1016,684627416971264024),(1035,1035943925054292115),(1052,282270278373146871828672757766),(1053,1085492868750647490),(1069,1085492868750590146),(1070,1704141),(1072,819735405792378934),(1074,80273610948666),(1076,864771402066083904),(1077,4464634531228745654297),(1078,1302555),(1079,1950089428668399638),(1081,963869287847886934),(1083,80273610948698),(1085,1008886590141939808),(1087,123617277192009961460531234),(1089,4612172457219889520669),(1091,10671595659),(1093,106114483200145),(1095,118761685434451),(1097,98967590600828),(1098,342314805648048134),(1099,132505581207753),(1102,616566985905080865382121210050),(1103,75264524646614665025487024),(1105,12618090910408166268950),(1106,1085495067505270953),(1107,10671562899),(1108,13624402059),(1109,13288857739),(1117,64684283546847403920375894),(1159,616566985941803192001534238888),(1214,1026942225639678146),(1215,1654985),(1216,16108011694),(1217,1035907085977903135),(1218,2629919),(1219,9150621011629736509529),(1220,11437373169657520209951),(1221,10551947470165694996502),(1222,940907276197746886020248076348),(1223,29319845722916825139109920),(1224,3449209),(1225,3088705),(1226,1445722008624889912),(1227,36574286156377732283760672),(1228,1008859099196284955),(1229,9150593986187708997784),(1230,8412692696941886718105),(1231,26599578080260235488083990),(1232,9187505493131415617730),(1233,36574286124865180886564896),(1234,75264487744119317680513191),(1235,126450682552347),(1236,10551803340134145040406),(1237,3088695),(1238,2892091),(1239,1589803657770385434),(1240,8855148803293056737310),(1241,87421510426771),(1242,127008022642771),(1243,1654855),(1244,100617260548153),(1245,74962256293719262832951494),(1246,127008895590550),(1247,1026940026280788162),(1248,13758980294),(1249,1026937277300359313),(1250,309521584070549424160954171448),(1251,1622097),(1252,10671595667),(1253,1540342129141407766),(1254,86441553801713007995387935),(1255,8855139778499468304443),(1256,1704007),(1257,16174858385),(1258,10671546515),(1259,1302675),(1260,1040455771153162409),(1261,10671562887),(1262,8412683683694915035271),(1263,1008911880251637793),(1264,896295497529737232),(1265,15101116561),(1266,282280554095039643588122443794),(1267,118209782210714),(1268,11437526296992653131814),(1269,5050916748228279694518374927663136),(1270,11806479192865622130736),(1271,1085495067303862445),(1272,118211527385238),(1273,1085492868750647495),(1274,16174669997),(1275,2629947),(1276,4685689757393031021134186086137887),(1277,132506990739681),(1278,2028478672963555933725056765018140),(1279,1044962122311065775),(1280,123709018415257),(1281,309521584070576447957808676896),(1282,1715924790516776992),(1283,16175079640),(1284,14429708441),(1285,963850593868234838),(1286,103916265373852),(1287,6752269523437428572296),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1291,132504104665257),(1292,132506252411081),(1293,29319845686869884500394006),(1294,3121473),(1295,309521584070549411513952895005),(1296,3383643),(1297,1589821252104241226),(1298,2842939),(1299,3416379),(1300,2580767),(1301,37783211917454912755327005),(1302,29319845686888028321480733),(1303,80273610948732),(1304,716158662817660986),(1305,873792346357121158),(1306,106115221586076),(1307,127008023118026),(1308,15101296845),(1309,131957301846209),(1310,29319845722916825407553568),(1311,64080595611984007657504902),(1312,3383607),(1313,36574286084320138514333728),(1314,1950094376806252576),(1315,309519768837001462063827255318),(1316,19647073926779507122053142),(1317,2810167),(1318,1292563883072208918),(1319,3449175),(1320,2810143),(1321,1026942225236975816),(1322,3088727),(1323,26296202859679909463449626),(1324,8301904128513366237320),(1325,96768768712843),(1326,106115489980589),(1327,11806461178467179749408),(1328,1040432131183337622),(1329,9150593984536427307062),(1330,2892119),(1331,3416445),(1332,9150593972441799458873),(1333,19109721485375914416294164928141738016),(1334,69823878667341090608521391),(1335,14315123807345938333762),(1336,16107143215),(1337,118211795427475),(1338,7932924192900087103622),(1339,14430003350),(1340,14429905055),(1341,1085473625686343855),(1342,18136064262251954405949466),(1343,117570471175457090184601610),(1344,18136064257745605194104854),(1345,127005875372207),(1346,3416411),(1347,27506309415048039130251290),(1348,1544785255830536218),(1349,1121524408642306150),(1350,15503909072),(1351,12765664863547799822362),(1352,123709084893296),(1353,9187505493132287951005),(1354,1085494517078286505),(1355,136905573990457),(1356,121508719665298),(1357,1843405),(1358,132504104698029),(1359,1044962120432017583),(1360,8412728724089906725062),(1361,127005875364010),(1362,16108011715),(1363,1040432681274515591),(1364,8154433764214355206280),(1365,85766269542459),(1366,85769557909565),(1367,864741162073350208),(1368,105558955417664),(1369,12987052816778589241376),(1370,15503745190),(1371,30831261152755906758393862),(1372,972895731307430035),(1373,1035927981598785687),(1374,74962293209726508034556072),(1375,16443138194),(1376,106115154436265),(1377,1035914786183626779),(1378,16711983288),(1379,132505715417264),(1380,1080987070435475600),(1381,15033663581),(1382,131957301846188),(1383,1080987070167130256),(1384,15503851655),(1385,1116994424628682904),(1386,11806208971939372072977),(1387,11745411121),(1388,3039547),(1389,3039553),(1390,14430109831),(1391,118208171557017),(1392,7084382987553988771984),(1393,118761685803158),(1394,1715907196183052320),(1395,37783211921949166198521888),(1396,2842935),(1397,3039543),(1398,37783396497499936803749944),(1399,132502896558225),(1400,614471),(1401,19647258443769736931311642),(1402,2028448957264014187361744988487686),(1403,2028404384168011861222355525255174),(1404,13872496542212319518776),(1405,13872496542762679066649),(1406,1116979576859156510),(1407,13959880839),(1408,13651153631026661179442),(1409,52178486817342868605389232924977979442),(1410,576930535424586147048366473271),(1411,96768768417927),(1412,2804242887868810346502),(1413,1116976274834137143),(1414,1445688469694529562),(1415,569510755531297408036413628572),(1416,72844901903755158689751196),(1417,1085473625417785500),(1418,1121528813870399703),(1419,100615985512595),(1420,3121467),(1421,14020088509751603503133),(1422,1622155),(1423,96718529974000387191210001),(1424,11744403495),(1425,7084261359569871495198),(1426,1116999922856960055),(1427,13651108582383788974135),(1428,11476918411),(1429,1008885487811026975),(1430,1008893187614048303),(1431,132505111232683),(1432,106390084321065885076029457),(1433,11745444009),(1434,8412728725739308417174),(1435,11585073225236054728730),(1436,869287646546985096),(1437,16174882951),(1438,96218610188433),(1439,1085497268072218825),(1440,106398090135931332912742422),(1441,132506252443864),(1442,1040455769877454919),(1443,15503802503),(1444,1116998270905163831),(1445,15503851721),(1446,8412728725738905755798),(1447,123709488177302),(1448,86441553675596823252877329),(1449,15503909066),(1450,7084252354570109820987),(1451,96768768598155),(1452,118211594215559),(1453,8412710711340798935190),(1454,127008761110663),(1455,74962293209726508034818248),(1456,8412728726839155589314),(1457,118211594076295),(1458,9187505493132019597506),(1459,1855591904638074912),(1460,75264487744119319828267208),(1461,6789090952341408063623),(1462,13872496542762007986201),(1463,13959913611),(1464,127558852468871),(1465,75264635363109006095352008),(1466,11745411211),(1467,14564327625),(1468,27808651550416138681237526),(1469,123708615737489),(1470,132506252296390),(1471,8486326530506415587462),(1472,12953493680),(1473,62871522186868501603516555),(1474,9150454358654328406168),(1475,15101264077),(1476,10671579283),(1477,12953518253),(1478,15101296841),(1479,9187505493131415535773),(1480,968389931650171026),(1481,819750799357165599),(1482,106114617524369),(1483,1292586425544015904),(1484,10551929440923711389721),(1485,15235342503),(1486,828762948898046099),(1487,27808651491856696322809878),(1488,123709823754385),(1489,693282995252667918627511648273),(1490,2332704912893443004169322554933270),(1491,1292566082363932698),(1492,1121520016703504534),(1493,11806479192865420607517),(1494,73752592532275843088703636),(1495,1085497268139204777),(1496,936858134101762188),(1497,1121528813870252208),(1498,29319698144468883111936022),(1499,8412728726838417309849),(1500,132505110650929),(1501,7626978365443625745080110658355225),(1502,5756068777307792465944),(1503,127008023134358),(1504,12765709902292852490266),(1505,1704011),(1506,29319845736440270149648410),(1507,1562812850090295378),(1508,900821639964467334),(1509,123708816728209),(1510,16926990841650492131721238),(1511,1085494518957400233),(1512,106115221495953),(1513,240186967199489069562191888409),(1514,15503909003),(1515,6826088024929725456524),(1516,309517654212968340240143351840),(1517,309517654397557380915957006361),(1518,7896030709701208490070),(1519,16175079626),(1520,1589839395724034140),(1521,127008090284179),(1522,309514329630138468605683433504),(1523,127008022716563),(1524,16175079622),(1525,74962256293719262833090758),(1526,118761685926023),(1527,13557612625),(1528,1693455172837998696),(1529,14429708423),(1530,13557227655),(1531,1544764912113598486),(1532,616567892894588977933727752392),(1533,8486331036855090659496),(1534,1855549574715605080),(1535,10551929453568162258970),(1536,824254950418989206),(1537,10588976081698453446681),(1538,950360688727310483),(1539,963870936242241560),(1540,1622091),(1541,103916131229862),(1542,127008761045127),(1543,1121530463808970968),(1544,1704075),(1545,663627),(1546,1026944424327356610),(1547,1026944424327315650),(1548,828762948831142057),(1549,1121528814205984944),(1550,1121496924475826311),(1551,12765561280205473407007),(1552,29319845736440270149992480),(1553,29319845722928921377816598),(1554,614085967264501865862003212471),(1555,1974477),(1556,1085492868750573762),(1557,3039575),(1558,66498779238543056822231180),(1559,4462635249165255837419295248351370),(1560,12282224793),(1561,1697892797673570336),(1562,36573843362462369485094944),(1563,106114683740217),(1564,15101239504),(1565,132506990280809),(1566,9187505493132220924098),(1567,127008090284242),(1568,1418702609883824188),(1569,1121528814205984976),(1570,136904701657289),(1571,36574286084320138514137113),(1572,1121530462130938039),(1573,36573843362462369216593952),(1574,596758433233301074223644999712),(1575,8412728724089436913799),(1576,10470252679),(1577,40047212384116887434380128643958702106),(1578,100615380738099),(1579,828762948696940713),(1580,16175079644),(1581,68916704736828746720600217),(1582,4612208486017445355549),(1583,1085497816351367338),(1584,299616249518986732073845473305),(1585,12618090910408166268998),(1586,9039931532844889342146),(1587,1292583676697788442),(1588,1540342129074257942),(1589,1035945575999668358),(1590,1941712),(1591,309521584070535900715876286496),(1592,940939013525403965817992208413),(1593,1292568831210225696),(1594,284744042757759830836367278102),(1595,37783211944479808651763729),(1596,309521584070549411513952870417),(1597,132506252296263),(1598,8412728726838752854169),(1599,1026944424327299266),(1600,277331515718236839119298248748),(1601,63140865388219903148654454255768895554),(1602,2271889873848535090615370251567138),(1603,13651113095330674655303),(1604,596757225045801650684908077250),(1605,12282224775),(1606,1121528813870399686),(1607,36574286079816538886766617),(1608,10551929440373620023313),(1609,4021727996733640753158),(1610,1049431082355728518),(1611,8855306451275415355536),(1612,15101296785),(1613,136903694680181),(1614,114857140314784724117061689),(1615,3039579),(1616,35063091961364546388115530),(1617,594279228055603321694535753872),(1618,29319808829428677921341469),(1619,995409880616673416),(1620,9187505493132019638466),(1621,1121523865061171369),(1622,11806353092076122865689),(1623,11806461196059701379097),(1624,1121517817747218616),(1625,118761685942470),(1626,16443449524),(1627,9187523489936128270516),(1628,132504104698001),(1629,37783211944479808718872593),(1630,1117024664621359281),(1631,114852565094406981989965883),(1632,132504104665233),(1633,936861436059197576),(1634,1715924790516842528),(1635,37783211944482009621430304),(1636,29319845722916825407619104),(1637,391226835626205710920311881757),(1638,1040450275608289415),(1639,828762948495466634),(1640,8892357587952868163778),(1641,8892357587952868188354),(1642,127008090284233),(1643,247603725590029681966163705866),(1644,1040450275608092807),(1645,1121502422705299632),(1646,936852638154465425),(1647,8560329705972183711912),(1648,100616455241874),(1649,1040432129304051847),(1650,127005875232903),(1651,12765561280206010277917),(1652,1950160347839463456),(1653,116009685147786),(1654,118208171556999),(1655,9150404801458388541468),(1656,9187505488733838868674),(1657,118761685434503),(1658,309514329630174497402702397472),(1659,9187505488733100589209),(1660,136902151110809),(1661,106114617491601),(1662,1121523865866707160),(1663,9187564043226448634072),(1664,136905372664009),(1665,72846340947976033335353538),(1666,14020088505352482938909),(1667,1121523865061171353),(1668,11806479192865622130720),(1669,11806479192865622065184),(1670,1121521666038046921),(1671,16443408573),(1672,7969817691493336531089),(1673,114855848632869799334690876),(1674,132504708784326),(1675,1558357077607989274),(1676,4464548965583463874585),(1677,57491443520133415535762473393254907910),(1678,10671538203),(1679,10670530583),(1680,5050916748228279694518374927654944),(1681,1445708812606111776),(1682,86441553675610017862246425),(1683,123615100291544634567647238),(1684,792728652710289544),(1685,11806479223652350337056),(1686,117269494144196338226946082),(1687,37781330205425513064038426),(1688,127558852821207),(1689,111830250545370408986271794),(1690,122407096840658888262115334),(1691,1121515068766748853),(1692,8412728729037172129949),(1693,68917073725758914401157277),(1694,2329486767356351424437063343924869841002446768916767563810),(1695,106114684625049),(1696,13651153631026661310546),(1697,106114214731921),(1698,29319808829438021958082586),(1699,132502896590993),(1700,100067235995702),(1701,13624541359),(1702,106115490029721),(1703,1035927981598785670),(1704,1035927981598531718),(1705,106115020071065),(1706,131953610571830),(1707,8855306450176104865846),(1708,8412728714190879137937),(1709,106115221594269),(1710,7121294492848293650486),(1711,1040437628540108969),(1712,66498447057536491931697290),(1713,869296444452053046),(1714,11745443879),(1715,5829873742162616893457),(1716,10552217703737335218207),(1717,7969961822627082592394),(1718,9150670557827942441133),(1719,19647258443765338347929626),(1720,8264825944946160115767),(1721,67707778714526292569571424),(1722,873796744135131270),(1723,125358755201159),(1724,1040432681274695830),(1725,132504104591530),(1726,873794544776331398),(1727,195),(1728,125358755274887),(1729,8523413684433464967302),(1730,164714113796514690470278985388312387207174),(1731,87421711728779),(1732,1085497815009271964),(1733,14429708435),(1734,11806208973588706598929),(1735,118211795402887),(1736,118208171581587),(1737,7932816107608877383704),(1738,127008761372838),(1739,8523413693779313803398),(1740,8486326528305781686406),(1741,111829918476942290041921591),(1742,15369437304),(1743,1080987070703943824),(1744,11437499272096421175334),(1745,15369691238),(1746,127558852731046),(1747,72845492235592665281167528),(1748,96718677547955175890878481),(1749,1121520015293997209),(1750,963870386017198219),(1751,824246153319104598),(1752,7158165463547197513866),(1753,1121528813870399654),(1754,1085493968396435590),(1755,309521584070576447955929595929),(1756,8412728729037776109725),(1757,8412728729038245871773),(1758,1049465171377447046),(1759,8301971692952667431052),(1760,16616688715103144019930474951534026758),(1761,968374537145409671),(1762,12617969311018801094687),(1763,1008923974476701785),(1764,1080950782457413659),(1765,131954280759343),(1766,11031450212346624032774),(1767,797233348962942992),(1768,810742502202163314),(1769,8412584591307564245127),(1770,98967590600762),(1771,8412526042313250930856),(1772,5030423862522779892640633409757200),(1773,810742502202261534),(1774,864790096045736000),(1775,37783396492986989851140125),(1776,37783396492986990186684445),(1777,36574286124867380446691360),(1778,1040432129505370247),(1779,37783212025546253091168285),(1780,101716571013289),(1781,11745468582),(1782,101716638163113),(1783,10469777501),(1784,51133398073373),(1785,9150287705671201398812),(1786,1116976276981891161),(1787,1008892084679827514),(1788,1013422628717961364),(1789,136347495702621),(1790,37782510941183411468107802),(1791,68916704768357243050016915),(1792,16711868617),(1793,123709555376284),(1794,127005338452103),(1795,58337349292467098156687504),(1796,14832705692),(1797,15101141148),(1798,136902151110825),(1799,127005405601927),(1800,8412728724089973784721),(1801,96768768532615),(1802,129757808771242),(1803,1121528812326559913),(1804,1121523865061089449),(1805,8357145076113027251948350610014240),(1806,1950155949793017888),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,15101149329),(1813,1121502422369714342),(1814,1116976276444995642),(1815,118761685573767),(1816,1121523865061171383),(1817,1031447472318914647),(1818,716156463526002742),(1819,1117015863091470423),(1820,8597218683922435883142),(1821,106115154444457),(1822,1117015867252736089),(1823,1103483076057931942),(1824,6752183951195412414550),(1825,1670904189016703036),(1826,1008889887065841751),(1827,12081062039),(1828,101167352152230),(1829,614091105678746976315996758189),(1830,941344690761965702),(1831,11812593837),(1832,7121294485151041167390),(1833,11812593803),(1834,8892357587951592947865),(1835,8892199937224012447774),(1836,9187347845151808798750),(1837,34760233285634986286137366),(1838,15637799081),(1839,824254949143756935),(1840,8560298174177856389209),(1841,1121522216330772632),(1842,8892199938323725557814),(1843,7121262966551994310710),(1844,819750800297426998),(1845,8412728728488557338818),(1846,8412728725739174199490),(1847,7969822201690302128264),(1848,11208482951),(1849,128106460790951),(1850,869298094457921712),(1851,68613661539609205741576364),(1852,616567892451844588970341572791),(1853,828762948898119827),(1854,69520023853918002529812648),(1855,69520208325863988520140968),(1856,16175112368),(1857,851281496925184150),(1858,103915929854108),(1859,100615985537171),(1860,75264635363083714307678375),(1861,68915413320611904489668742),(1862,62871484833978003927744538),(1863,7084252339176946802713),(1864,101167351980179),(1865,100615985512601),(1866,132502762266769),(1867,58639691477383589835980938),(1868,7158160955549053804682),(1869,1121523863249158325),(1870,9187523484988258820246),(1871,7121271967152904314910),(1872,114852565094406981989916701),(1873,68915929865478614002499718),(1874,1026926829993599151),(1875,69521647212432485109850214),(1876,69520060747404500412448832),(1877,9150611980242568675448),(1878,1116991675178483832),(1879,15436791947),(1880,12618581870388051640342),(1881,86869740478481),(1882,11677196305),(1883,864744461010952256),(1884,6715326496793754263686),(1885,96768768712870),(1886,968375087236792473),(1887,13651113095330339184727),(1888,68917073748281861346967709),(1889,2535600816705940878192147867844633),(1890,1116991675178483829),(1891,124806650757288),(1892,74962256293718160435437736),(1893,564559297457987292910505246854),(1894,8412526040113757872262),(1895,131949516464240),(1896,1116978477884440669),(1897,85770296508509),(1898,9150404784419448447030),(1899,616568195126043881590753001672),(1900,13960011911),(1901,703177750375228977241928114187),(1902,12987016787981905428497),(1903,15235367079),(1904,100617126535303),(1905,103367622207080622914215958),(1906,100617126535337),(1907,968375087236792467),(1908,1040432681274720431),(1909,132506722246832),(1910,75264524470950089563996329),(1911,126454441320478),(1912,136904768422068),(1913,1121523313761747113),(1914,8302007716804031750297),(1915,9187577554575019221164),(1916,11437499272096421175318),(1917,936835043887767688),(1918,6752224486891466080280),(1919,810742502202212376),(1920,1026919682631098536),(1921,828762948898177171),(1922,85765866643483),(1923,75264524642109965081100456),(1924,3039519),(1925,1035908187906162735),(1926,8892141388229699272872),(1927,8486322025807343845510),(1928,131956831649820),(1929,963853886832238615),(1930,188022327369750),(1931,126454038126616),(1932,15435776047),(1933,15435972655),(1934,1008905284121591904),(1935,47153494062834282639663137),(1936,684626314707345437),(1937,66498447197157976588845200),(1938,711654509138894875),(1939,702611573541429275),(1940,963857191876902935),(1941,963870386016215063),(1942,1008885483583037465),(1943,8412526040113757683728),(1944,569521333484595538356677460070),(1945,1035926881885814886),(1946,98967590600818),(1947,86871082745903),(1948,132506721845393),(1949,11437373169657520111647),(1950,11806425149670160719904),(1951,87421510426759),(1952,1085497268139065489),(1953,11806208974138932191257),(1954,94911671369464737698267180),(1955,1121523315305357481),(1956,67707668164669538577842321),(1957,126458870366255),(1958,15237573608169932406810),(1959,8486213926217247629345),(1960,106115489980561),(1961,106115489964177),(1962,381162111102365694651421762979758390525960),(1963,69823362108959732178018450),(1964,11812552750),(1965,963857191340261423),(1966,963865988373282902),(1967,11812519982),(1968,7895922622209901772886),(1969,1121528812326486185),(1970,100615985381462),(1971,828762947891437703),(1972,10847144907794660253719),(1973,123617129618052973334986786),(1974,6936682921528617214091),(1975,87421711753363),(1976,96768433111086),(1977,15906660560),(1978,136902151151773),(1979,11806208971938969419793),(1980,70126220951324129169359015),(1981,11437526291494759424041),(1982,11806208971389213605905),(1983,117570471193471488694116358),(1984,126458199416918),(1985,1121530463808970936),(1986,132505111470256),(1987,1121530462734844057),(1988,1425511),(1989,70427898814747242390536340),(1990,11745443889),(1991,1085495068646047889),(1992,995409880616927377),(1993,15101264017),(1994,8412728726287990104209),(1995,14020088509750865256508),(1996,4888617825280942901733359482241056),(1997,15436054575),(1998,279803768724115271212572344337),(1999,393702715667657787947958591520),(2000,96218878656657),(2001,7896075762190894997590),(2002,7896075754493575372886),(2003,127005405601961),(2004,8412728728487684751513),(2005,134702859387036),(2006,131955757334575),(2007,95119165497390),(2008,1121528813870096557),(2009,13024194045784655093786),(2010,12765583798204147130397),(2011,27381252195),(2012,963857741969039446),(2013,8117544790661948219532),(2014,8412728728487013326993),(2015,11843327642267988451354),(2016,26106183779),(2017,1080943082922696735),(2018,79173159084063),(2019,132506721984657),(2020,30831298194872739230449698),(2021,132502963495052),(2022,9187505493130475708561),(2023,1085473625686343726),(2024,12987052816778924843040),(2025,1425521),(2026,1116971880478531615),(2027,7084234324780115484736),(2028,75264635291046463315312792),(2029,309519770017737215563647942678),(2030,136905372278929),(2031,131951596265496),(2032,6715326495140123959319),(2033,127005875322926),(2034,79172487995423),(2035,1121530462130839705),(2036,131951864700956),(2037,1744450650320982378149293051691014),(2038,1765467133854670854),(2039,12618469225971206258775),(2040,9150404794861318774800),(2041,7158165463545855164550),(2042,79171347521552),(2043,1080949679992332315),(2044,79170877382687),(2045,777520038599202472565867233302),(2046,79168729899039),(2047,299610809352780439751368302624),(2048,5050916748229497179612395948212254),(2049,126045754268443157000052765),(2050,1040432681274736809),(2051,1414163272302977050),(2052,37782289463144991374442527),(2053,206716307021912),(2054,1121528813870317752),(2055,963870381855465495),(2056,15571148995),(2057,936861432972189832),(2058,10604470407),(2059,1080925489730396251),(2060,819705163584626715),(2061,8117490716677812420753),(2062,6789217056979600720008),(2063,127006680727726),(2064,702640713217089569),(2065,55314186107630342338822174),(2066,113643491624268673533354039),(2067,995412625906122888),(2068,1121515068766724249),(2069,74960116241692341310070841),(2070,7969952807728763314312),(2071,16106864687),(2072,8412526040113757782044),(2073,7969952807728763314326),(2074,9187437916593593720982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310a81bc0d30325 0x443b850398c2e 0x195a81dc00d000e 0x62a81ec2dd0936) (w 0x191a81fc39b04e6 0x29143d05041890a 0x7ec06c831a948b 0x57c0b0869ea087)) (q (w 0x23dc312889882bf 0x411e31288f6a08b 0x207a824c1ad103d 0x13e47f7504b8ab6) (w 0x33dc41d90389fdf 0xd842f186870a5e 0x190e13a8642a073 0x2072826c2671e01))) (q (q (w 0x6dc3e4504f835a 0x1ad442c5051835a 0x41446b387ca8d6b 0x1dac31087709acf) (w 0x41560d48828a0a7 0x3fea759ceb30fd1 0x1b4c36a8a270e06 0x41663118770a0af)) (q (w 0x214a82dc6231299 0x188c4ad4fc39f86 0x6e40d987f8a0bb 0x6e40e587eca0bf) (w 0x418e04087c6a0c3 0x44006800710ed 0x6cc0d687eaa0cb 0x1fb40df8812a0cf)))) (q (q (q (w 0x256c81d5069a0ce 0x250c0ae88e4a077 0x419649d9064a0d7 0x2392798c00d1e61) (w 0x7243ec506d8a2a 0x1f7c797506f8ffe 0x1fac0e487c8a0e3 0xb6c4494f219e42)) (q (w 0x188c233855912ea 0x1b443b085870b06 0x204428a897a85b7 0x41b683687f6a0e7) (w 0x1f1a83ac5691065 0x3ff40ae80811732 0x41de28187ec9ffb 0x41e640885031269))) (q (q (w 0x41ee16082cd2075 0x262a83ad07512f5 0xb1c70642db85b6 0x6dc0e487eca0fb) (w 0x1f2c0d987c6a0ff 0xd5c50b5081a0fe 0x42162818808a107 0x72440085591021)) (q (w 0x6fc41750879fea 0x302c72450899016 0x24d46898932a117 0x15645cb898a9a27) (w 0xca410a8118a11b 0x14ea847cbfb064e 0x36743da50918cde 0x424e1cb8f349b3b))))) (q (q (q (q (w 0x42561cc839720c9 0x19bc41d8b4b0a75 0x3e0c2f18cb71c62 0x32e47fa509786b6) (w 0x2b2c84a902f0102 0x425a817c5790ab2 0x32dc181908f0026 0xd6c5628f830bc6)) (q (w 0x22148178a6aa12f 0x25d44b8893f122a 0x12147fe87daa133 0x138c04083e508c6) (w 0x1db43b086d90e8e 0x40bc6608fc49ffb 0x6cc08f8ffd0b06 0x426284dc50301c6))) (q (q (w 0x188c31285030366 0x239c16d8944a133 0x426c2c18351205e 0x6cc08f90991ffa) (w 0x262a16dc0e30a06 0x25aa7fec8a314a2 0x25bc44089110f0a 0x3f6c4b84785927a)) (q (w 0x40be3118975127e 0x42660f790050b35 0x2f3c84dc6250f09 0x140c0d99099205e) (w 0xb6e16d835701c6 0x13c1d883991049 0x240449488d50586 0x4266439893510e2)))) (q (q (q (w 0x41b483984411be9 0x239c0ae8944a13b 0xecc1cb8e8aa13f 0x222c4124e8b9716) (w 0x2042c187d900de 0x23544398e3d0ab2 0x249449a88711202 0x1be0d9811f0af2)) (q (w 0x2043ed815d0fa5 0x4540f048718332 0x171c22d50a1821a 0x1d8421685831cc2) (w 0x156423386d1173e 0x235449284411316 0x39d2730c579126a 0xf2c6784e75872e))) (q (q (w 0x178c58a844b1c62 0x11042338a36962b 0x76c5178877078e 0x3b9c851cbd510ca) (w 0xb6c0d9811f1cc2 0xd6c13d8bfb1c56 0x398606c8e2b005e 0xba4852c2ff0f4d)) (q (w 0x2492730ce610172 0x24d446a8e3d211a 0x428c5fd508d8af2 0x454086827b064e) (w 0xb6c06c8e61211a 0x2d4a851c11f0366 0x42a66ca90a78c06 0x1e4c449855920c9)))))) (q (q (q (q (q (w 0x118c1f68bad0bea 0x160c06284670aa6 0x1b0c3b081270b0e 0x1e4e06c86d50da2) (w 0x3aac233861916bd 0x145484e875712c6 0x2eb60d9811f09f2 0x3640d9879310e1)) (q (w 0x17d42fe88968f27 0xb347e38e81157a 0x3648548bad0f26 0x42a44c047938ce2) (w 0xcbc1a883210f26 0x47c13d908d2146 0x398406c82db0366 0x128e1cc84a28f27))) (q (q (w 0xba41918c0b0765 0xc7e3c9831f0172 0xca23c9c35b192d 0x367244bc35b214a) (w 0xca433a88971716 0x3a7465b489786b6 0xfdc5c84bad86b6 0xbfc1d94b91977e)) (q (w 0x3045df4e618652 0xb5473082e92132 0x39fc1d94e618652 0x6cc16d827b1cc2) (w 0x2af2730c31f0652 0x1ed41618619177e 0x13c420c854307c2 0x338419680c109ee)))) (q (q (q (w 0x39841a8806f0af2 0xb6c08f831f112e 0x13d4262883a8a87 0x2efc1fb8da308c6) (w 0x12b2755ca770b5a 0x8640028b591b1e 0x1bc2a1827b1d56 0xd4416d831f112e)) (q (w 0x9ec4c0406f9cc2 0x180c4cd8a368a87 0x368c27a8beb098a 0x16b47d68bbf07ee) (w 0xb6c18f88970af2 0x24ba16dc06f023e 0xb6c4c0431f9f02 0x26ea037c06f04f6))) (q (q (w 0xfdc6d18beb19aa 0x85472042db8b5a 0x3b646cc489799c2 0x7bc802499b99c2) (w 0x25ac32d868e96b3 0x1d8c533862512de 0x119c30685871faa 0x8cc65b8649175e)) (q (w 0x2d640f781b31c92 0xb241d8838117a2 0x2d644c0806f06ae 0x2ebe037835704f6) (w 0x39241198e311fa9 0x2f4427c835703de 0x1bc5d7851506ae 0x8ce5ea90a080df))))) (q (q (q (q (w 0x3bb25d7c35716b1 0x13d25f5c35703de 0x1c7654e6187ee 0x26fa765c00d03f2) (w 0xfdc5a98eed878e 0x40166fb88d69f03 0x330465c83571ca1 0x227c1649096a11b)) (q (w 0x1b241ad85e3162a 0x213c08f857904f6 0x1bc712806f108a 0x1e0c1e68598962b) (w 0xe2c1a586a30f0e 0x1a3433c867d071a 0x1d9453389910d22 0x20dc71085830ec6))) (q (q (w 0x2bf428a8859109a 0x2c5442b883f10aa 0x1f2a1a5c62900de 0xd2c834907f211a) (w 0x1bc712806f023e 0x354c1cc903a80df 0x440ed8e2a8697 0x340fc87b5000e)) (q (w 0x3cba1e6cd530732 0x6dc82887df1aa6 0x128e25183ae962b 0x32dc797c30d0f4d) (w 0x3f7a83fc5e31f06 0x3bb4232508d80de 0x1a0c29785c71ddb 0xe741868c0b1892)))) (q (q (q (w 0x1e9c1db83cd04da 0x2d6483f908d158a 0x20466087c6879b 0xe042ac8a028a5f) (w 0xe6484a88931e6a 0x376284bcd530766 0x3647558f5b0102 0x160c3b686d910e2)) (q (w 0x15e47ea90971596 0x1bc29783cd16b2 0x2c541cc83b29bb3 0x14bc6608dd920a2) (w 0x3ab26eccb5900de 0x344a828cd53212e 0x3af453380d9205e 0x160c17f87630652))) (q (q (w 0x9b48288acb073a 0x15e41d983b70702 0xd2a689c06f1fbe 0xecc7f4902f8c46) (w 0x37647ef8d13035a 0xf365ac806f079a 0x2e72114c2290699 0x178c718434d81f2)) (q (w 0x1c8c0838eaa973b 0x14bc6608fd50a02 0xf3427c8b9d00de 0xeca391d08d0a5f) (w 0x3eaa689cb59205e 0x1a1467c87a704da 0x14bc3918d1309f2 0x3541744dd9879a))))))) (q (q (q (q (q (q (w 0x335406084ad0092 0x41c75e8ccd09e2 0x13e47ea85011f5a 0x188c4b940d596b2) (w 0x14bc06a872299ab 0x1dd206acdd9079a 0x2447d685011822 0xc2c75e8215028e)) (q (w 0xe741a682ff1816 0x13e41d983b704da 0x1c8c6ec80d51a26 0x2ce206ac52f079a) (w 0x19cc72443cd808a 0x18944c1452f958a 0x862391c0d50ce7 0x39f45fd49838066))) (q (q (w 0x1c8c66089809a27 0x3a7c06ac0d504f6 0x41fc712472396b2 0xdf402e86f49bb3) (w 0x317424c851108d6 0x32ec2c28f251782 0x33043e58d671092 0x1ab45108a1110a6)) (q (w 0x1f0c3dc87c10c46 0x376442b8afd0e26 0x1c8c4098569071e 0x20fc42c884d10aa) (w 0x35606a86c901aa 0x3bfc3f6888b20c5 0x3541ac835706a2 0x2814389472380de)))) (q (q (q (w 0x1864323880d08ce 0x15a41c78fdf0586 0x203c39190670fd6 0x3bfc3f687f71022) (w 0xd441ac835b06ae 0x209a037c06f01aa 0x40c206ac9a91316 0x5b46d747239056)) (q (w 0x7b4588484d8006 0x1f7c0e4874a940b 0x3fcc7d1800d1c66 0x224c2ac80d90226) (w 0xca46e88eff03f2 0xecc1748399212a 0x2c462bc8e871ab6 0x106459f85f91919))) (q (q (w 0x133c089853b0842 0x2e742f18f83175a 0xf1c2198ff2973b 0x24d463889249977) (w 0x249646a8931104a 0x3640848cbb1395 0x74438a8a6a9397 0x216a6d7c8770ede)) (q (w 0xc0426c8daf001e 0x32ec1748abf03ee 0x2434535485b895e 0x1c248328f3510fa) (w 0x20ec32347099cf6 0x13640fa82c30c32 0x2d406086710e12 0xca442d80131cf6))))) (q (q (q (q (w 0x288453389251396 0x1d843b186ad0e8e 0x38f429e85830eda 0x2b2c5d78ce50b5a) (w 0x15e40378b9d0ae6 0x131406084ac816b 0xca41fb8bbf09ea 0x2c4479080b50226)) (q (w 0x2d60378ce5175e 0x249226cc1131335 0x28843b686ad2136 0x160c3b18a670ec2) (w 0x136429ec5791596 0x312434184f90c7e 0xbfc55f8f210762 0x344c5fd8e7b1ab6))) (q (q (w 0x2d4037827b17d6 0xedc1648d1289b3 0x38f429e46719ab6 0x39ec426453d8af2) (w 0xcac26d8d130432 0x3c84589853d0226 0x1bc13d84d90ce2 0x140c49740b5816a)) (q (w 0x140c46a42199016 0x140c41244d98fee 0x2ca4128453d8fd6 0x325c5ac89808ce3) (w 0x2d605a827b0e13 0x22144b88a6b127d 0x21367d68623122a 0x20bc7678c770fc5)))) (q (q (q (w 0x3354311897511c2 0x3fcc10a8db090b7 0x3a1c443905890fb 0x2d46458cc1121b) (w 0x22a4305492580de 0xf541ee8ff30c3e 0x44c2f485c50a76 0x3a0c58786850d06)) (q (w 0x19c417f8c0b061a 0xedc16082cd073a 0x14ee7488c8b0f4e 0x38f442686232111) (w 0x44c2d685791596 0xe7417f8e83161e 0xecc1db82c1059a 0x1bc05a89250a76))) (q (q (w 0x1bc618827b0af2 0xb0c32183b4816b 0x171608481a28a77 0x24c04b84230095) (w 0x213663889428c87 0x23944bd883312ee 0x272e27c8e60924b 0x68a54ec3991539)) (q (w 0x27141f285d30642 0xcbc71e887320ca 0x3b1c4498ead1e6a 0x44c6c38896961f) (w 0x3a1c54e8b0f09b6 0xd5c1ad835906a2 0x175429d8ec4912f 0x2644492867f0cfa)))))) (q (q (q (q (q (w 0x1d943568a2114ce 0x160c3b687610ec6 0xd442bc8e3d1596 0xd641ad8f2106ae) (w 0x225c492c0b5065e 0x1bc53c80b50af2 0x2c3c486885a961f 0x15e46728a791c7a)) (q (w 0x2d41ad835900de 0x18944ab8f3090b7 0xd440378e87153a 0x249405a885b06ae) (w 0x9ec42d8a791302 0x9cc321485b80de 0x225c587ca0d124b 0x2d41ab83590af2))) (q (q (w 0xb340378cb91916 0x221c7854b1190b6 0x2c445878c8b1d0e 0xd5c1ac8cb9059a) (w 0x1bc42d8c8b016a 0x2c462e2806e961f 0x17c321862320f5 0x322c58890590342)) (q (w 0xd441ab885b161e 0x1be05a835900de 0x325205acee320c9 0x4046c9423f847e) (w 0x2c3e07f8efc90b7 0x41ea588c3131fc1 0x255c7534b9d858e 0x31de1ef8d0297d7)))) (q (q (q (w 0x381a64ac3551d39 0xf4472a4d0383e6 0x36be0f78ef29b27 0x243a6e8c3691de9) (w 0x3a0455e490f8bde 0x34361ed8d0c957b 0x1e1a640c5a11901 0xc140cd47878b42)) (q (w 0x75e0eb82468337 0x122a027c1ad009d 0xd6c65b424783ea 0x313e1ec8c4e8917) (w 0x227a4d2cac51349 0xf4c63b489f9d02 0x32de1ed8d9298ef 0x1a9a20fc41f1a19))) (q (q (w 0xb1412346a79d02 0xbce0e282f2848f 0x3436087810903b9 0xef448c8c631201) (w 0x35160a98d449b27 0x37663e981c90fed 0xdea703c2c71c75 0xde2718c75b0d5a)) (q (w 0x188c7e14e3384b6 0x2bf4665883e9c77 0x2022665c8591026 0x24f44b7882d1d86) (w 0x180c2e94ac39586 0x39ee6f388009cab 0x253273ec0e31351 0x3a4443e4e838c42))))) (q (q (q (q (w 0x3a765ac8c9690fb 0x21ea753c06f20b5 0x1bc7a54ec3910e 0x24dc6f388289de7) (w 0x9b478e8d5b1bcf 0x254c32d83b3076e 0x3bd603788d92106 0x28845338c71126d)) (q (w 0x1ecc3d487ab0d5a 0xcbc44b8b6d1052 0x30c44018ef31dea 0x254c32d8ea711b2) (w 0x1bc4a88927129e 0x14fe61c853e912f 0x39ec3f54ef58b26 0x38b632d85091c5a))) (q (q (w 0x20bc73dcc71127d 0x1ab45108a6711c2 0x1ecc3d487ab0c46 0x335432d8e2d0cfa) (w 0x328c7d6890d14e2 0x9ec74e832f19ca 0x25c2486c8970a86 0x24364868ca38c46)) (q (w 0x20d2716c6231739 0x221c43e4e9d82a6 0x3cc61ce81f91dfb 0x3eae46b85631039) (w 0x356c70584831de9 0x30c470385431e62 0xecc1db826d121a 0x38b41da4f31912e)))) (q (q (q (w 0x188c492903a9f5b 0x3cc41a88fad075a 0x24346458e071862 0x1ea424087b6921b) (w 0x4194439850916da 0x3cd477f8ec51d5a 0xed419783510586 0x243461890830766)) (q (w 0x173c3b547b7912e 0x109420c800d03b6 0x120477a83db189e 0xe747438625140e) (w 0x30c48418ec703f2 0x3bd2492c3b704da 0x24946ad8e0b0902 0x225c48687b71862))) (q (q (w 0x1204563853e924b 0x243461883ad140e 0x14fe49287b7112e 0x1ede2b68fbb0b1d) (w 0x21243ed81af1001 0x24360d787c8912f 0x1b6464c8b510fc5 0x3b8c630874f0aa6)) (q (w 0x24fc47080e302ba 0x214c49789711016 0x1bc82d862312e6 0xe5c5ce49258a7e) (w 0x325c1d983b7105e 0x23845ac849b18ba 0x24bc4b8893f1d9e 0x188c4c0897312ea)))))))) (q (q (q (q (q (q (q (w 0x249613d892506b2 0x20ba563cbbd0fd9 0x3c725a8c853034e 0x2edc2c94b9d872e) (w 0x381e1cb83ae977b 0x243656381a71219 0x33462c7852d19a1 0x2db43d487470169)) (q (w 0x3b147568eff01c6 0xb0c72b8f3510e6 0xecc1da832f06a2 0x2d649290830a7e) (w 0x5743a786ad200d 0x236407189371d62 0x249c4258e3d1006 0x21547288cca9caf))) (q (q (w 0x2ddc77a4ccb908e 0x395c50384811e63 0x14fc03780b50702 0xe5c6f340b5924a) (w 0x254c78e865b11b2 0x420c4a88927129e 0xf943dd86909bcf 0x12042c88aa10aa6)) (q (w 0x7dc1c08eb30cb6 0x51c29684f901b2 0x32dc0cd81030092 0x9b46f3839d0616) (w 0xecc7ad806f076e 0x2d41ac8cc12106 0x302a3ddc53f124a 0xf8c3c88c770f1e)))) (q (q (q (w 0x51c29687bb1236 0xc2c0cd81030092 0x3304841839d03ee 0xedc1368de7196e) (w 0x2d403783590766 0x1cdc83247bb924a 0x13e42c885530d22 0x224c7628a070902)) (q (w 0xe046a98fa31e6a 0x1cdc3dd8fd48e6f 0xedc665826d1bce 0x2d41ac8cc10766) (w 0x1bc29f89252106 0x7bc11c848a816b 0x1c0088e8a8a7f 0x2e8239bc39d1c92))) (q (q (w 0x4c73c8e11194e 0x1a0c11f8ac5211e 0xd6c342852b0d12 0x3a4465d8b7a847f) (w 0x1a0c10a85c7047e 0xbfc1868c0b17f6 0x9ec7538c970e6e 0x14fc3d3826d158a)) (q (w 0x8fe05a835b076e 0xbfc186890f0d05 0x178c689473786b6 0x14fc11f87370916) (w 0x2d41ad87a7076e 0x3cc42c940b584f6 0x122e78a8900847f 0x14fe41681531279))))) (q (q (q (q (w 0x1cde4a686211295 0x23823c2c6210f09 0x25c44ba882f1d42 0x160c3b18a670f0a) (w 0x140446c47859596 0x1e1418f47bb91aa 0x1e14280831e8f0b 0x23646f08828863f)) (q (w 0x254c493894f126e 0x18844b6431f863e 0x1814551478592e6 0x1d1c45188d6921f) (w 0x142432d85d70f52 0x238c47088df1e52 0x23943fb88d511ce 0x2144561892c8baf))) (q (q (w 0x39ea46ac62112d6 0x1b4c5138a8514ce 0x3724429882f1922 0x25d449787e31016) (w 0x1e142eb88d512e2 0x235654182a08baf 0x180614886010d2d 0xa42214c4290091)) (q (w 0x188481d45ff8bfe 0xad41cf83511d52 0x3c8418f4925855e 0x2b0e15d87850e6e) (w 0x3b1c53683510765 0xabc15a8ec90b4a 0x1f7482a884a94db 0x1e1418f8b7b9ace)))) (q (q (q (w 0xecc1ce819b01fe 0xabc5368ac306b2 0x3a141da431f8576 0xc7e18f8ac39702) (w 0x40ec5f5c62117d5 0x24941d98c97872e 0x29b415782b5063e 0x354c5f5834a994f)) (q (w 0x18844ab8dd68697 0x39dc81d8ec917d7 0xed41db839906ae 0xa8418f8ca71702) (w 0x3abc6be431f816a 0x29b46458aa513ae 0xaec2eb80b50542 0x325c05a82a114da))) (q (q (w 0xabc15a89250766 0x175e05a82a114da 0x24963108eaf0ee1 0x325e2c98e4d028d) (w 0x24943b5800f182d 0x40c64b852d0a66 0x7dc185819b01f2 0xabc15d82b5073a)) (q (w 0xc7c1a583590766 0x2d41508a6d056a 0x66e2eb83590766 0xc7e1ab8beb2075) (w 0xa8418f83991d09 0xedc1da8b81016a 0x1814147431f8336 0xd5c18f8ec90422)))))) (q (q (q (q (q (w 0x2d4150819b076e 0xaf45c08f0c8337 0xa8218fd0830542 0x7d416183b51c96) (w 0x2d605a819b063e 0x66e4a985011269 0xad415783972075 0x297218fc3b70766)) (q (w 0x2d44405434b8732 0x175e0d388288a5b 0x24961e283d51849 0x24d6724822d1a25) (w 0x214a52ecdf31051 0x29b6150808114f2 0x2d46470862111bd 0x32ec70a8a3b08c1))) (q (q (w 0x3b9c5fd8dc3051a 0x9b4116839d05fe 0x2d41d983b72116 0x28ee310896e851b) (w 0x2cd44a54beb92ea 0xa3c24b8db70642 0x93430d8c5d0ac6 0x202449e865b071e)) (q (w 0x255c46f882d1e66 0x30962cd832f12d6 0x36dc1908b351299 0x31742b1828f092e) (w 0x393a653c24d0c36 0x3aa46124cbb855e 0xd5c1ac8351073e 0xe3c1578ca6984b)))) (q (q (q (w 0x20bc405903b127e 0x25c44ad8ecf11c2 0x2d44c08c250c42 0xd5c1ac8351065e) (w 0xa365f5859b051a 0xdda60cc1ef1831 0x329e49e8c258ab2 0x18844b5894b130e)) (q (w 0x37263108f329997 0xe641cb8935056a 0x379e14683b3076e 0x2604310834b1e65) (w 0xa346f3835106ae 0xc7c1cb89349bcf 0x29b218fc3b3076e 0x40ec44587e30696))) (q (q (w 0x379c18f835106ae 0xa363c2828d016a 0xdea18fd0a705b5 0x20c249ac38f0296) (w 0xa32536c80d034e 0xfca146c0b5063e 0xfce53b84f5170e 0x254a6f3c4f9111d)) (q (w 0x356a458c8b100de 0x31dc2bb4df386a2 0x382c28c85910bea 0xa348418a070902) (w 0x31de15080b51de6 0x344e1d983971a25 0xd44725c6251e65 0x420c63b8a9d1a26))))) (q (q (q (q (w 0x22ba1a8c28d0542 0x2a32457c96d0c4a 0x1b646b44a8d8902 0x1c4c24b87c3177e) (w 0xe3c49b8acb18ba 0x212c4a788290cb6 0xa8403788d91162 0x31de2b18ea09163)) (q (w 0x200c1acc359076d 0x22c45bd81a7059a 0x2832458c84b1052 0xedc04b864704ee) (w 0x9de65c82cd0926 0xd4453c8a8d1161 0x22c6037828d016a 0x2a746f98a8d1e39))) (q (q (w 0xd445d7806f1162 0x3f52458c0b5051a 0xa34037895104ee 0x2a746f98eac84ef) (w 0xa84458885704ee 0x2d41a88baf14f2 0xd5c50240b5851a 0x17fc55e427783de)) (q (w 0xa3405a82bd04ee 0x186473a8dd684ef 0x2b0455e8e8104ee 0x2a0c14680b5057a) (w 0x2d614680b5057a 0x1f2a13bcc5717f5 0x243456388130376 0xd466e4903a851b)))) (q (q (q (w 0x21cc75685011e39 0x24bc280894c8bff 0x1eec47248b192e6 0x243615a83b68f77) (w 0x28167928f051091 0xeba2bac1b70ae9 0xf244924abd858e 0x9ac321492587a2)) (q (w 0x4184420426b8522 0x7243ea4ac1a0be 0x23dc31088f8958f 0x233c0e587f6975f) (w 0x11841388acc98af 0x93c21982911c2a 0x37bc5558cc89a27 0x69453a832f02ca))) (q (q (w 0x25ba53ac113199e 0x3462664c6211996 0x202c49f83890ab2 0x2d445d78cc912ea) (w 0x1182664c0b50af2 0x41c7204ccb80ce 0x25bc653896a9be7 0x33147cb4ca78c42)) (q (w 0x3a1c4294cc58ab2 0x33140e281b9105e 0xe246898771127e 0x2ebc65389751d9e) (w 0x329e05a898116a2 0x395e19680c119c1 0x3af430d83530021 0x390453980c107c6))))))) (q (q (q (q (q (q (w 0x188468983ed12ae 0x13d42bc89250b36 0x13e42788e57040e 0x14040578cc9020e) (w 0x39064c080b5194e 0x2fc0ae81a510a5 0x344c51087710a9a 0x24fc2ac8f970f72)) (q (w 0x25d44708ecf0712 0x13c424b8e4111f2 0x13e428080af020e 0x332405a8981194e) (w 0x33262ad874a994f 0x22ea720cd7f1af9 0x3fc81148bb820e 0x2b1e56387f89ceb))) (q (q (w 0x1fe273bc0cb0279 0x68c40f80ff037e 0x41244204e7b82ce 0x140427880ae9d0b) (w 0x22ec3f84e8b89f2 0x3fc3f548bb816e 0x39d43f84ea182ce 0x12dc37a4e75816e)) (q (w 0x1fc225bc54f0a9a 0x28845b34df39be6 0x10b4543855107ca 0x264431b4b678d2e) (w 0x18de3b687650e3e 0x161c31a86311895 0x47c1ba46318c6e 0x37cc7f981e903d6)))) (q (q (q (w 0x23ba31bc4db124a 0x6e44094c4ba096 0x21426f9ce85038a 0x1faa742c8f70372) (w 0x39ec0b381c50396 0x109c09e4e7b9862 0x6e43af44278282 0xa5c7d94ea790d2)) (q (w 0x7402b8d849d53 0x26444c5854f0cfe 0xe141c186d91442 0x34643b687610eca) (w 0x36161a4815d0b06 0xdfc2a8864f0b81 0x118c121842d07ca 0xa04233829108c2))) (q (q (w 0x28441d58587052e 0x1c7c3568a210ef6 0x19fc3d987a90f62 0x197c3638f548503) (w 0x11cc2c389a30eda 0x1aec350807d0076 0xf3c39687410d62 0x176c2ec87270dca)) (q (w 0x5744c5801d0502 0x36142aa85570692 0x26743ab83e28077 0x1e12140ca730026) (w 0x18944504473994e 0x402442845c1927a 0xa846cc896f0226 0x193e31288f711be))))) (q (q (q (q (w 0x2c05a82a11d5e 0x1ac60ae8b668cbf 0x182a3a0c3471eed 0x93c219846118be) (w 0x11cc2cd865f0ef7 0x228631288de8cbf 0x426a4d1c2b91dc9 0xe246624c5f8a02)) (q (w 0x3b164b78ca78cb6 0x189447b88df12d6 0x205c7454ee58542 0x3b94312876b021a) (w 0xa8432f8c5f015e 0x329c5174817816a 0x317e43488650ede 0x264463185b50cf1))) (q (q (w 0x160c3b087650e8e 0x238c473865b0ab2 0x19422dac50111be 0x1d840ae87c515fa) (w 0x2fba653c583178a 0x1ac47104bef885a 0x126c2dd8ca70d63 0x1d843588582994f)) (q (w 0x2c5c6538c630e8e 0x197c2da850118be 0x1ac605a80af0936 0x14043588ec511ed) (w 0x1ac605a80af0b6a 0x307c349843b1129 0x2884533898b01de 0x1d843b188550db2)))) (q (q (q (w 0xe242c18b170eda 0x23ec44489790ab2 0x317c04e85b50d62 0x2d432f80af0a02) (w 0x16bc19786388d63 0x264431cc6790cfa 0x22563b087650f8a 0x329e2ac865b0b06)) (q (w 0x3b1646f88e311ce 0x262c00e80571fd5 0x22444908c1f1b0a 0x225432d8afd11fe) (w 0x27426d8313162e 0x28843b686d9021a 0x1d944c8900b0ec2 0x32fc4b748958b06))) (q (q (w 0x1d8c533889511ee 0x22560868ec50b06 0x29cc140883b10b9 0x274314803b1022) (w 0x2484448896712ca 0xe1432e867e8077 0x1934408837b0692 0x10b421885510502)) (q (w 0x119c230892112ce 0x26443b085870c72 0x1b445138a850f36 0x57401d86d30daa) (w 0x25bc47f8b171c42 0x22542ad85570ab2 0x2d47628579124a 0x20ec7c24639821a)))))) (q (q (q (q (q (w 0x34644068a730502 0x33d41c48559052e 0x18e447d895f12f2 0x15e449280b51d8a) (w 0x197c31b8473021a 0x1ac405a8579102e 0xacc30c86448c73 0x41b44f983531baa)) (q (w 0xe24573489591ba 0x3772492c5590cb6 0x1fe41a982810c36 0x27bc140461b91ea) (w 0x259c83983531126 0xcbc28a861b124a 0x263230dc59b016a 0x3cd438c82b314ce))) (q (q (w 0x15641c48353074e 0x257c4bc880d13e6 0x11cc05a861b11f6 0x43427c84f50a2a) (w 0x81c3c78895065e 0x129c0608e571dce 0x18e427c8e8b09ea 0x2d43588637021a)) (q (w 0x11cc40b865f0af2 0x166c3bd88768c37 0x11cc78c82a10c73 0x1ac630c8d6c8cbf) (w 0x1ed617389a30f69 0x30c25484c50281 0x331c56580cb0f6a 0xcbc1a4880101f2)))) (q (q (q (w 0x251432d838918de 0x235c49d88ef0af2 0x1ac405785011282 0x11cc78c82a10cbe) (w 0x11ca061c61b016a 0x1ed419444c58c72 0x43449d8c6f065e 0x235c4a283891282)) (q (w 0x185c5af463991de 0x1d5c539828113e6 0x18e427c8df509ea 0x1704262810d0d62) (w 0x24ec23980b50186 0xe2450140c38c36 0x186e0608c04898b 0x18e620c841d0285))) (q (q (w 0x37f232fcc5f10ed 0x193c15047578936 0x3abc05a800b0b82 0x17062cd84730ef6) (w 0x193e47d875711fd 0xdf41a3825513c9 0x1c7c35683a706f6 0x280c2d186670eda)) (q (w 0xe242ac8cc50b06 0x126c5b3466799ea 0x16d4327866712f2 0x16d6057809d0292) (w 0x196c1c489b91485 0x23bc4a0894511ae 0x2f418985b50c9f 0x2d42e0865f016e))))) (q (q (q (q (w 0x329c47f45b58186 0x3b123abc8f711f6 0x1972333c3130cce 0x19f433f8557070a) (w 0x264438b8d85195e 0xd4c36a86d11022 0x81c0b880110076 0xcb40b48859065e)) (q (w 0xa843588a750652 0x24844bc88e70c4a 0x25944b789671122 0x52423987570cce) (w 0x16d405e809d0026 0x2d42e0865f016e 0x2f405b864f0186 0x170406180b50cbe))) (q (q (w 0x3a2c05f86368077 0x140428a80af1176 0x15e405a85c10076 0xe3c501403b8186) (w 0x81e70e876c8187 0x1f1a2dac63907fd 0x3a122e0c1cd0396 0xa840d086378c4a)) (q (w 0x68a31cc03b016a 0x65443481cb1cea 0xec327cb891cf6 0xa8231cc639016a) (w 0xec05a86390c6e 0x18e62428c108c6f 0x3f2a32ec1c50ee5 0x277c15f8df300e2)))) (q (q (q (w 0x191232fc579016a 0x118c14086011b7a 0x23d4140c4850976 0x3a9c2bc89df057e) (w 0x18dc0d0865f1582 0x180605a84730076 0x18040dc884f0501 0x15e44ef82bf1582)) (q (w 0x11cc31b865f1d4e 0xa0605a803b0342 0x408440f81c30fa9 0x19163868ea68c03) (w 0x29cc4f9813b0131 0xafc77384f709e2 0x199e02383fe8cbf 0x2b0424284630132))) (q (q (w 0x1ac62bc89df057e 0xcb43c785a91e81 0x1ac415f84f70cbe 0x191405e80b7017e) (w 0x193c56089df057e 0xec2bc80b50502 0x23d201dc4730c6e 0x22ba140c84f0372)) (q (w 0x279c75744f78076 0x2c5c01d87750c6f 0x1a5c24d8d168c8b 0x1dec3ba464f9266) (w 0xec23984f70b36 0x5743ac864e88e7 0x88c281834e89ef 0x1a4c1d38bc504c2))))))))) (q (q (q (q (q (q (q (q (w 0xe242ac8d0b05ea 0x25ec42b815d0372 0x239427b871d0f82 0x215c18989330936) (w 0x25dc05a88fd0c8a 0xdea1a7c03b1286 0x1c7438883a718aa 0x15346f3858289ef)) (q (w 0x13dc3ac8a110b37 0x5744bd83890ab2 0x6e41a7810d11ca 0x2d447e864510ae) (w 0xd3e01d894308e6 0x2d8a239c10f0349 0x12b60028d8f095a 0x19167528a5b0019))) (q (q (w 0x2d3c0098dff1669 0xf141e3845a8c9f 0xf241e284ec88b7 0xcb407f83748cbf) (w 0x7a40ed81df1fe6 0x16a432046b183d6 0xf144dd47578b4e 0x7843c686b107a2)) (q (w 0x35ac0f08d948ef7 0x2d623c6c3f717c6 0x2b94347478f93b2 0x205e56d86508f6b) (w 0x27b244acad9166d 0xe3c59b48af8e3e 0xf1c2188b609177 0xf1430b8b60924b)))) (q (q (q (w 0x249451b8b7d16be 0x1a92499cb430a3e 0x10cc3c646a59622 0x26e656e8a37131b) (w 0x147c4b1891f07c5 0x26ac77c49d98a42 0x279676b8b729357 0x1f224f7c1c10f8d)) (q (w 0x1faa4f9c1bd038e 0x7a42fb49ef93de 0x78456885f783b6 0x196c5734a5b95a2) (w 0x19645734a75872a 0x1a063438681065e 0x131c2698c3f17f1 0x283256cc5210b56))) (q (q (w 0x28361db83b515a6 0x27ba55bc3c3156d 0x2e041b949ef93e6 0x2b965a488b493e7) (w 0x1f22588ce9d1289 0xa825a4c1b50356 0x5742a64b6399f6 0x2e264c5875316cf)) (q (w 0x42044018f2d1095 0x301658a8f1c97c7 0x23ba62acd470541 0x221c4344c5f8372) (w 0x32be3ac84f6994f 0x209a62fcc5f1091 0x210265fc8490356 0x331e40f87f9034e))))) (q (q (q (q (w 0xc4268bc1b10fd5 0x23aa188c153071e 0x286469c4d198362 0xf5c1ec85709433) (w 0x200c0e387dc87b3 0xb2470645c18b82 0x35b615f8a829ad7 0x376a62fcc5f126d)) (q (w 0x192432385ef0c32 0xb2c16290649b0b 0x357465c87d09b7b 0x37fe5c08f1c9bcf) (w 0x1156227845516bd 0x3c725afc2cd1701 0x38766b58a9d1eea 0x386272bc5ef20c9))) (q (q (w 0x100469c4e198bde 0x123e24785929ceb 0x1f8273dc2690ce1 0x16ac5b94e8b8556) (w 0x3a762278f9096e7 0x3e5a68bc1ab1a2d 0xda44864ec58f72 0x20a40d5884a921b)) (q (w 0x6626f9cdf311e2 0xafc2484a4d949a 0x32c07d813e8923 0x3b961a1869c9daf) (w 0x2b1e2e08ac711e1 0x2f8a779c1a90029 0x3c941bd4f0d9ea2 0x273e4e788f89e2b)))) (q (q (q (w 0x345c3f681bd1025 0x1c7514cc7998e 0x3c6629185929d47 0x174a2e8c2090ba1) (w 0x2dca1fec3fd0426 0x93c8504f2d89a6 0x204c0e087ca9e63 0x20bc0e2894c9eab)) (q (w 0x25440dc88569eb7 0x22fc0dc883c9eef 0x2d265a48f549f0b 0x1eba7aac5930926) (w 0x1c4a63bcc771632 0x77258cc37b1632 0x3e461968dc3021a 0xcb419782d515e5))) (q (q (w 0x662196c2111af2 0x1a9441e4af38db2 0xaf415046a59e56 0x3eb61c78a809e57) (w 0x1392188c5630621 0xe3c46f4a5194a2 0x39fc5fd4fb3905a 0x3eee5128ce69cff)) (q (w 0x3f0e1b583651bad 0x3c9e0cc898b1e4d 0x1cb21f9c4c707e5 0x1dba286c50d0a26) (w 0x221c0d181110216 0x3f562ac89409f97 0x2b6623d8ad902d5 0xea479e829711a9)))))) (q (q (q (q (q (w 0xd5471f868491ab 0x39e42448b829e7b 0xfcc27844899c16 0xfce08385230b1e) (w 0x25e25c1c10d1571 0x33ca73cc8e31a16 0x17b46324cf3822a 0x2a8a632c6870d0a)) (q (w 0x24c3f24fe1849e 0x3fae06d86a09fd3 0x3e0a803c2351831 0x46271fc3551c7e) (w 0x2bd2805c0030016 0x2bd2056c4b5015a 0x90225ac4c10142 0x83610685e706ba))) (q (q (w 0x90662182711765 0x306a57acd2315a9 0x2840cc4d238c32 0x1dba050c0db024e) (w 0x276c06dc19f02ca 0x20340e288311b0e 0x408e0dc88550396 0x3dc07e88870edd)) (q (w 0x215440688312046 0x408e0dc81cb038a 0x40be07e80f70edd 0x1d82818cfd512f1) (w 0x11942c0842d1e9a 0x18844b58ad108ce 0x3d4c7ba8f348b03 0x25e42c0897720fa)))) (q (q (q (w 0x25044068cb912e2 0x3cd22c0c1a10292 0xe641cb81811672 0x3d3631188ac9673) (w 0x2ce42c050498576 0x68401480312062 0x1f9481188fb0ede 0x221c817880d0392)) (q (w 0x2f5c660402993aa 0xa447a64581859a 0x17c2c089712092 0x1f9481781a100c6) (w 0x20c40df81c3101a 0xa681188fb0052 0x373c0498131076d 0x3cd22c0c7e511f6))) (q (q (w 0x3440498b8b058e 0x328a4eac12d025e 0x128a59cc8fb059a 0x2ce404980450262) (w 0x257c0388581115a 0x16063f2880d11f6 0x2ce61b483631e69 0x20c405b858102dd)) (q (w 0x1cc59c83b68b03 0x20c42bc8f4897af 0xe5c737818d099a 0xb1c0468f3501a2) (w 0x20c40398b3917ae 0xe5c1e68f3497af 0x2f5c4ea81890732 0x20343f285811062))))) (q (q (q (q (w 0x21540d981b7035a 0xa681188fb0052 0x2ce40688bd11e69 0x11484943cd9116) (w 0x2ce41e6813d0312 0x2af479a43cd9116 0x2ce406881830b03 0x2347038f3493ab)) (q (w 0xf344ea813d008a 0x1f94418888b1672 0x67c42a81b7035a 0xf36014902311f6) (w 0x4f40228d531e69 0x3442c049d59672 0x5fe59c89d502fe 0x160609f897d0135))) (q (q (w 0x1f94418888b02fd 0x408c47d81b7035a 0x21520bfc3cd0052 0xa40bf83cd8346) (w 0x20340d983cc82ff 0x64a014c02902fe 0x32644a7417f811e 0x10644f143cd8052)) (q (w 0x253c7ca83cd1a72 0xf364af891b0052 0x34e24eac6a70b21 0x246c4af859116ee) (w 0x3a9255ec029129e 0x46c7918e13072e 0x3f2c4eb81a309a2 0x32a423a816b016a)))) (q (q (q (w 0x253c31182a10696 0x1f940d788550052 0x2af44be880d079a 0x25c255ec95f1236) (w 0xa44a78abd18b2 0x2f5e16486a697a3 0x340c59d88ab0edd 0x34e420c8bd71e6a)) (q (w 0x25c454e8bd10b12 0x253c48d895f157a 0x1f940d788550052 0x163a1e6c80d079a) (w 0x257c1e685899b76 0xf36014894f1236 0x25ac7c08dad14b5 0x246c4af80b50c42))) (q (q (w 0x115c6df4a5b8c52 0x30e452d8b650892 0x3e4c64c89d70346 0x253c48d895f0906) (w 0x1f9453688550052 0x20341e688310376 0x2f5c66e8f348893 0x19b465c8b810b26)) (q (w 0x11244b882cd0926 0xf3441881bb0fca 0xa44a7891b101a 0x16443e78460879b) (w 0x253c65b895f0b26 0x325a224c3cd0052 0x112222bc14101fa 0x1126014894f0902))))))) (q (q (q (q (q (q (w 0x7cc31186450541 0x257c0d1902f03da 0x19162248971079a 0x73c19e86db03cd) (w 0x9140eb80890636 0x24644ae88ad05a2 0x1e420e7c2d71112 0x1ee43a384e307ca)) (q (w 0xcf466b825b0d26 0x7ec27c8bb70636 0x9ec15d8295192e 0xdf41bd82d7039e) (w 0x246c4af87070d5a 0x253c1cf888912ba 0x2ce40ca811f0052 0x3fc46480fd01b2))) (q (q (w 0x25e4224804d1262 0x73e1e68101205e 0xa843058edf0529 0x1f0c34986230c1a) (w 0x7bc1858563039e 0x18c4188a351282 0x6840a4806502ce 0xecc1c083b711c6)) (q (w 0x11244b886451672 0x25dc1e6902f12f2 0x2a640488456839f 0x163c2c98dd11552) (w 0xedc07b81cf0a6a 0xf343228b390766 0x73e0d18029129e 0x6a441881871471)))) (q (q (q (w 0x8dc3f28bb7027a 0x246c4af82c71ba2 0xedc0e78855079a 0x61e014894f0766) (w 0x20c40d48dcf1e99 0x61c79a839703af 0xe7c1db83b304da 0x73c42a844912e2)) (q (w 0x1f940d48830830f 0x2ce41d682c11bf2 0x253c48d895f176e 0xb461e681390052) (w 0x6a43f285811f79 0xed413983991062 0x257c09c813b05a2 0x2154014894f1236))) (q (q (w 0xf340c38b39039e 0xb467c987e48277 0x21541cc88310352 0x6a46dc883085af) (w 0xb5c1da82c10fca 0x2ce409d858f0b26 0x253c48d895f030e 0x73c42a83cd0052)) (q (w 0xb047f288ac8277 0x2ce40e78855055e 0x6a47f44187879a 0xed413983991062) (w 0xf3459c8131030e 0x4ee09d81cf10aa 0x11244b8839f03ad 0x4ec1db81cf10aa))))) (q (q (q (q (w 0x2edc2b78a38830f 0x61c6a98f351ba2 0x4ec1db83b304da 0xa44a7891b12be) (w 0x11ec500413b879a 0x257c0e088311a72 0x23ec014894f1236 0x3e4a0c3c7e50276)) (q (w 0x68c817805f0266 0xa44a784830342 0x35644184133830e 0x257c09988550356) (w 0x23ec014894f1236 0x3ef2099c1870276 0xa44a7891b12be 0x68442a41338266))) (q (q (w 0x4cc3f281b5030f 0x1dba0e7c13b11f6 0x73c0b2816713b6 0x6d442a81c11062) (w 0x4ec47d81330fca 0x2dc709876e8267 0x6c442a81a30342 0x23ec14b8133101a)) (q (w 0x1a9c50c41cf8276 0xa7c4b884930cda 0x257c14b81cf115a 0x1f94014894f1236) (w 0x20340de8831038e 0x73e09d88fb0266 0x34e47088b77091d 0x253c48d895f0ada)))) (q (q (q (w 0x20c40e387e50052 0x23ec099880d037a 0x19b465141d78276 0x1f94014894f03ae) (w 0x23ec099880d038e 0x2c344f6429f8276 0xa5412189790712 0x1dbc464802f066e)) (q (w 0x2dc74c88e30292 0xa7c15081a30342 0x6c442a891b039e 0x4ec47d8133101a) (w 0x1c40b3818a839f 0x384426881cf053f 0x20c47ca81d70b22 0x71c0de88550fca))) (q (q (w 0x23ec099880d0362 0x257c014894f0276 0xd4c79a40299236 0x4ee34480b48267) (w 0x23ba0e7c5590a91 0x6bc3fc41d79146 0xf3608a886885af 0x2db2224c03b11f9)) (q (w 0x115e771865b14aa 0x2db2268c2110ba5 0x42c43446458cb6 0xb7452b46898222) (w 0x1b6e52584e28d4f 0x26a50cc49b0aa1 0x366a139c26d04e6 0x1d4c2a84895912a)))))) (q (q (q (q (q (w 0x28e60f78cb48ea7 0xa8252dc9f51d45 0x11f46144a6d95de 0x2af616e88e09533) (w 0x4042586c2950541 0x39445a4b3b8bc6 0x96c1be4b778ff2 0x12f45724bd184c6)) (q (w 0x29f616e8a7c95cb 0x240a5ebc2dd0639 0x3c9c46b4c298cbe 0x43c67040d581aa) (w 0x6c45244c59800a 0x2c841bf4a4981c2 0x10bc39e82489643 0x95c02e84390e7b))) (q (q (w 0xdfc1bd8b670aa2 0x1e843cf86ad0eb2 0x3e8265ac15d0cae 0x6c45cc4dad849a) (w 0x381e01e80989b7f 0xd66057835908b1 0x69c493813b0ffd 0x3b7e4128459035a)) (q (w 0xa843ff82bb06b1 0x209422c806f037e 0x17c244435981be 0x28d4505830d0342) (w 0x322c3d3835b1d22 0xd6449380b50276 0x116406f8edf108e 0x25206fc92b1206)))) (q (q (q (w 0x37c057413b807a 0x211c7b78f6081bf 0x1f640e18825036e 0x276c06f892720de) (w 0x249c83781b7108e 0x11621acc0df0fb2 0x12261ac8535016a 0x6d44768fa51eb9)) (q (w 0x37c3ec89db108e 0x6a44ed88469207 0x37c3ec8903104a 0x211c7b284589207) (w 0xc48187ff035e 0x2092481c0df0fb2 0x29643ff81bb17ba 0x240c1ac80df0fb2))) (q (q (w 0xd5e1ab83b7046e 0x6bc3ff84891ba1 0x37c3ec8357108e 0x301c423435786b2) (w 0x3e8c41281a90376 0x37e06f87d906ae 0x116406f87a70169 0x32dc69c8cd081bf)) (q (w 0x37e06f80ae86af 0xd660208103141d 0x1922244c5590b05 0xafc82045e78bce) (w 0x35e26a80d68fb3 0x12223ffc3051d35 0x14cc247490397c2 0x282e2ad854e9257))))) (q (q (q (q (w 0xa42113c2271909 0x17544cb463b8c76 0x265e3238641052e 0x1be2507c33f1bc5) (w 0x19dc6cd47398e72 0x1c1c0788dc51df2 0x1d543ce8a4f0eb6 0x13fc3964a598936)) (q (w 0x1ea45dd4bdd89f6 0x8d48264bbb8e2e 0x228a5f0c3b50766 0x301e281858714ca) (w 0x321646386211189 0x163a505c1531415 0xbdc57b4cd18d52 0x49c112801904ba))) (q (q (w 0x28609483ab0142 0xe9c15182a71dc9 0x11bc53742258752 0x10643e7425d88d6) (w 0x1066230846305ef 0x195a447c88f0a99 0x1cc4170857f0b62 0x56c69a86990df6)) (q (w 0x3a40778dc502ba 0x318c203849b09c2 0x28605083a68aff 0x16c608681150ee1) (w 0x23ba37dc49b1805 0x10647c94731997e 0x138c807884895ef 0xce44674c0398c6)))) (q (q (q (w 0x10642c84cbf91ca 0x14cc3e78c989d23 0x238274dce291f26 0x23c276fc93f02ba) (w 0xec45344ee5a0be 0x28a449a4f27865e 0x3d265258ef8926b 0x18c2f94f5d89c6)) (q (w 0xd54667863716de 0x1824230463783de 0x3d863048464999f 0x333c31f82931ce6) (w 0x3d967398462999f 0x18dc66782950be6 0x301a2f9c1ef0bc6 0x23643fb88e301ca))) (q (q (w 0x12cc252463791ae 0x2a62252c4e309ca 0x2fbc50d44b38c2e 0x24c25f7c15d173e) (w 0x3e0606c8ccf937a 0x333a7d0c38303cd 0x333e4af80d901e2 0x330a748ce91140d)) (q (w 0xb2479a4447888e 0x3644e54cc38586 0xd741a990649397 0xfe01f80949f47) (w 0x4662908f870231 0x21444a581b31011 0x3f2e0d88ee49f4b 0x2b047f4c8031096)))))))) (q (q (q (q (q (q (q (w 0xea450e8f96a047 0x34e45e58c3c943b 0x23ec0eb88ec987b 0x40c610c894c83af) (w 0x212a08cc1190d09 0xa044a450499c42 0x412e27483fe8503 0x398e56283611cc5)) (q (w 0x2e22828c2bd1d01 0x3c5282ac49b0ab2 0x212c49b8e7d1452 0x236440189271052) (w 0x39f616083b6924f 0xeda5afcb5f17c5 0x2cec48b505f8576 0x419e07284e2a0c7))) (q (q (w 0x3f84757506f8a06 0x3f866bf81131d32 0x14ba5abc2bb16ad 0xd6c1088e891e5e) (w 0x422c3d3452f816a 0x2d41ad852f1d13 0x27064e084648a5f 0x8b4766826d0f4d)) (q (w 0xbc05a835b158a 0x1e9e05a835b076e 0x1e4e0f787930169 0x25342418af71931) (w 0x2b143d387930c46 0xa8403780b506b6 0x2d41ad8e888f27 0x24d649a89a88f4f)))) (q (q (q (w 0x14ac0048031137d 0x46655f8c490232 0x4623c9c7930f4d 0x2e405a835b158a) (w 0x2d41ad87088233 0x120c61c8aa08e13 0x2eb42f485c70e12 0xca41958ac5134a)) (q (w 0x416c05a835b0f26 0x14be29782a100de 0xf8a2e3c49b1711 0x412c23147099382) (w 0x464596479398b2 0x336c166863f0f26 0x1a0c2f68e471816 0x2e455f8f831892))) (q (q (w 0x1bc1ad8e2b0656 0x266a037c52f016a 0xc0c64a8f830c7e 0x4661ad832305ce) (w 0x19bc41d8c6d1885 0x46413b90631f06 0x4661ad8ac50c52 0xbfc1868f8317f5)) (q (w 0x4661ad811919b6 0x2fec0178fb11d99 0x3ec473f42778652 0x19d466d82771b3a) (w 0x3b2a13bc35b158a 0xd6c56282770586 0x1d5c74841198232 0x46405a42778902))))) (q (q (q (q (w 0x1be29782a100de 0x1ba08cc98308c5 0x3e5a037c52f2106 0xd6c05a42ff8c9a) (w 0x14bc03782bd076e 0x2d615c8fa680df 0xc92191c1151aed 0xd6e081820b06ba)) (q (w 0xeba297c20b0231 0x1f522f6c2c706d2 0x2d2440f88410352 0x1e4e28c89d88c7f) (w 0x3f2a3d3c47b1695 0xd4c1a64983823e 0x266e7508b0e869b 0x33f2106c2cb0419))) (q (q (w 0xf4462742cb8b56 0x26a659d9038934b 0x24ca4dcc65f1371 0xf5c22a49338902) (w 0x26fe0fc8ea288ab 0x13c20eac1d519ad 0xf2463240c18182 0x89e2cf822693b3)) (q (w 0x300a056c3c10159 0x16ac5b44af789b6 0x9ae0f6826a961f 0x12da4f2c5ab13c9) (w 0xe8469e44b78b46 0xee33a803a965b 0x11521edc3db1349 0x2e4060445587be)))) (q (q (q (w 0x9ae158826a8183 0x26961b48363000d 0xc6a44fc5e3113d 0x14046f14b699aca) (w 0x2c8e591883c975b 0x11821f5c5b907d5 0x20a2228c97f08a2 0x3bbc42945b982a6)) (q (w 0x300e768897a92ff 0x21543f28c911019 0x212469988569893 0x31960d48826989f) (w 0x1b8244fcb3b113d 0x200214dc29b05ea 0x161428190790ab2 0x2362370c4db0b0e))) (q (q (w 0x175c4014c5798ae 0x63466345d7a0d2 0x200407088bc98db 0x5a402f819299af) (w 0x40fc0c6416982de 0x1fdc1a488e499b7 0x21645f2884099fb 0x2b0269ec849107e)) (q (w 0x38347f44ac19c1a 0x3ddc47e4ac19582 0x35de59188569acb 0x25ca65fccbf1165) (w 0x367646388f90672 0x1f2a715c3391a11 0x391e42088530556 0x3ec73b4d3d9a7a)))))) (q (q (q (q (q (w 0x3a264ce8ed69cff 0x239a59ec2091679 0x3a86555881d072a 0x2dea0b4c1690319) (w 0x3b365f18ea39aa6 0x1dfa5ecc38917b1 0x1c943be477f8e52 0x2a402d8b088e4b)) (q (w 0x2dd46ba477d804a 0x3b466bc8ee90422 0x1b7670584830db9 0x1612665c4811995) (w 0x182414a49af935e 0x22ac434802f1e5f 0x3dde0d189d708ca 0x23ec16e8fad11fd))) (q (q (w 0x2dd4467881f03f6 0x3ddc018886902ce 0x5244eb8fe1116a 0x3dde0d180d90342) (w 0x3f2e18e8a4b09c9 0x22762f184811139 0xd5a7f4c2d514c1 0xc40d150398eae)) (q (w 0x353a81fc0bf20a6 0xc0318eaf14f2 0xb744bc503fa07e 0x412e1be837f0712) (w 0x341a769ced312f1 0x25f46444d0799ee 0x1bc22c4c89899a 0x7043ee40af815e)))) (q (q (q (w 0x1806300882911e2 0x277a796c4cd1e59 0xae47b15073921a 0x77e5ba81de9ec7) (w 0x1a4c17a82610d39 0x41ee1d483a70446 0xde402c825503a9 0xd2442b507f86f6)) (q (w 0x102c09250818fda 0x41ce8398be2824b 0x1f3a4fec44313f9 0x38a47c98fbd1256) (w 0x2f2c2418e6c9257 0x21745b28a069797 0x31fa841c845109e 0x31fe1fb8c3f098e))) (q (q (w 0x21044098cc71755 0x178c6448cfea117 0x23543c4871699ff 0x14d44be8847198e) (w 0x21242a984f90a42 0x204c0378841072a 0x214c42a88591a72 0x14d6427884519fe)) (q (w 0x422c38b90030e31 0x20fc724832f06c2 0x188c15082111e7a 0x214c42a806f1026) (w 0x34e44248cff0a6a 0x14d6427884510b2 0x21043f683492115 0xfce42783f2a007))))) (q (q (q (q (w 0x2ac0ec873905c1 0x313c6ef854d0ca2 0x2ae42b88490936 0xd0c05583f3108d) (w 0x1f1451083130b5a 0xe5442b87130f72 0x214a055c06f1082 0xa5c3198b491f1e)) (q (w 0x19ec1d283a70baa 0x1c7c4c890030156 0x2bf438987c30f7e 0x204c0378841072a) (w 0x14d442a885710b2 0x213c4228d390aa6 0xb867b282928157 0x294c0b58a370951))) (q (q (w 0x148461f43a5898e 0x12a65128b3687e7 0x20fc1c78f2519ce 0x204c1f988470936) (w 0x14d616e8c7687e7 0xfcc42b8633907e 0x204c4248553074a 0x2ac42a883d1a72)) (q (w 0x2ae427884510b2 0x20f21f9c49b10d5 0x204c42c88490c66 0x213c42288571a72) (w 0x268c2fa463390aa 0x3d5450f82971dd6 0x1c7c8018455176e 0x18843e182a110a6)))) (q (q (q (w 0x21041ca87130c4a 0x154c42b863300de 0x34e440988591092 0x214442a884f108a) (w 0xd847c344558156 0x2ae055897e8c67 0x2ac22a84812105 0x11563108e8a8157)) (q (w 0x4c4228ef30ee5 0xeba39cc009001e 0xc1c09f49a386c6 0x6ac1d54a1f828a) (w 0x534792881c94a7 0x339e78288d7189f 0x662745cd4303f1 0x3bce24d8c6798ce))) (q (q (w 0x3c163548b25176d 0x179a5ddc5091775 0x30dc59b45e78592 0x1c0c3698a271df2) (w 0xcdc4774c378daa 0x6d43e84f259002 0x6d43ed4f55916a 0x406445e4f6591de)) (q (w 0x214c0d5882e9f1f 0x215c28487eca007 0x420e27c8488a033 0x165c16e89ff1035) (w 0x2a7a845c6511602 0x188c41682a107ee 0x1bc40f4a9f8c42 0x1fac19f83491036))))))) (q (q (q (q (w 0x12ce1ee84b2a11b 0x1fac40181c50ff1 0x424e0de8828a11f 0x425e45f8a571095) (w 0xdf284cc40f0969 0x34e42c84c419882 0x276c07b8a32a137 0x28ce0d181a11a8e)) (q (w 0x351e0cf816510d1 0x23e43f181b510a5 0x3d9e1b08f66a13b 0xb5a7aacf551079) (w 0x23d447587d506ae 0x1f5c3ef835685af 0xb5c0d881b50f8e 0x126c52c8b6685af))) (q (q (w 0x42965ea878ca147 0xde2854c65b1b35 0x23ba855c76d0d5a 0x40c3fc9023180e) (w 0x1bc478819501b2 0x42b46718baea15b 0x118c23384850906 0x338e03788fb10d2)) (q (w 0x23dc5d7862514d9 0x21a467183fb0066 0x2102671c06f11da 0x1bc4348ce31916) (w 0x1bc645902299c7 0x42be0ae8550a15b 0x11cc42050b18936 0x11ce037814902ba)))) (q (q (q (w 0xd6c19283532099 0xdfc3fc82d50206 0x23d436c86ad1922 0x3cba192c24300de) (w 0xd6e0378869041e 0xcaa174c1ef05d1 0x40c174904d06a6 0x1c4436b8c910ff2)) (q (w 0x1f5447a82d506fe 0xa541218293119e 0xba60378869041e 0x23c475b8aaf16cd) (w 0x2abe03782d317be 0x8d415c8ee9175d 0xa4c46782e9155e 0x21a41078295049a))) (w 0x174c35b00de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(20,933921),(22,569517707961641409315949715604),(29,1035928528602734689),(31,936859233143586951),(33,7969898747490334834823),(39,2535548817783202240660741470543901),(55,1581239),(67,19948973277228446670471174),(69,703177749821777115434740563985),(80,239478555724302879372056982676053456799775627191435274),(82,58654213782778251633642296189116481565),(85,1013431425616298014),(86,2028471242300489109506482273075206),(87,1753174),(89,990895282651816076),(90,132506654728361),(96,118761685672083),(97,2535600816706162261670368614023197),(106,1288115257482666006),(107,995394484165582994),(109,5866771763053768786034),(111,14362001441),(122,118477903405421912725274630),(140,1035942275182821543),(146,25942769225122153660669548427196984680334556897306),(153,6826119560573618430066),(157,936832844864520327),(175,122407096840672632358789126),(177,1338782645162543749576811622776838),(180,8117414156034104262802),(181,1026944424327389378),(191,66498631664601462463430801),(195,10335698974),(199,1049465169229701254),(205,1008923972597653593),(231,12765709902292852555850),(232,80273610948643),(234,30225064158939170161885194),(235,12618536822296612962326),(236,23757373539),(237,873790146729820294),(238,873792345753075846),(239,7158142941151014043782),(240,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873797843311214726),(252,107214464712872),(258,10847144907794660253702),(259,1589867979603378208),(262,8892371075658583056529),(267,819750800968704134),(268,8855401009271242760281),(269,1035927981128999046),(274,7870367244415686452791706793541649),(275,277330306866150144393750085666),(276,2129900615736198756450881027457048),(277,125732122414916735919767560),(281,1040456322922242199),(287,1117016417009008792),(288,1121528813870252205),(291,9187564032778806075537),(292,1342097980676988938),(296,95669055742090),(302,117269494288329120636485649),(303,6715331001493094449206),(309,788225052747374726),(313,936852637952909448),(315,1974497),(316,8707655931444491026493),(320,1031447472856350753),(326,711654513233231905),(333,4471816694674765146555282767249191843557294112),(335,8117283551094550700171),(336,1425454),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(347,100617059377297),(357,136904768725208),(360,123709554573328),(363,72846082531392026856136735),(365,1117024664487215319),(368,1049453074601869487),(369,11289920813158069854226),(370,11289920815357093109778),(372,470981205458765616040838003869503904276506),(377,4612122915974116999197),(378,114859759342597481028821024),(379,1026942225639628999),(380,517249969341432039186687935647780430217282),(383,940872213031940002235445379123),(392,4612095886679368613917),(399,136355549864151),(401,125358755471495),(402,4828360451587104146918123819060213149490954257),(406,4685689757393953241241532473016346),(421,106114617548957),(422,100617461899411),(423,9150620989089882620001),(424,1080990366487117992),(427,8892357587951122882713),(428,824251650810216583),(439,1121523315305160857),(440,1116998273120780461),(443,37783396492999085485949016),(465,12618009843415447429145),(466,69823878811473872749658306),(476,1085473625686343825),(486,64986847178252377344000064),(487,14794739153262386675778),(492,15034196169),(493,15101141127),(501,12027750053606685204486),(505,36574286205931623916429337),(510,1040455773166362759),(511,1035945575462789254),(522,128452205653182433972502536),(523,1085497268072161446),(524,125359158403280),(527,16711819465),(528,136903225057464),(531,55616786497414924738887814),(532,8892123369431062618246),(533,65289669010057027776749704),(535,181424519471114),(544,309514329630138465305336471574),(547,112713566134408),(548,74961887183172657987985472),(549,1121528813870309581),(552,1067478470241108162),(554,1035907086716248113),(555,309521584070549423609117614102),(556,14362787926),(557,1704131),(558,118211460284551),(569,6752116366959465422875),(574,136905372827849),(579,19647258443769736931442730),(580,12987070831177367224352),(581,188030850195478),(582,29319698112917294823981078),(583,123709555286161),(584,1085494517279613073),(593,68915892990005414580166795),(594,846853145309220564801958363154),(596,12802558334100885135386),(597,14564352151),(598,14429634695),(599,14363025554),(601,1121528813668901058),(602,16617236399593237087901235419493253126),(603,856689871660317657048476237834),(605,1679505),(606,1116992773347090489),(610,2535600816706162261670369016897568),(616,1040455772025577647),(620,963853889651286074),(635,1059731987518848873676346228762),(646,123314123386405014953541657),(662,8855148809893817745441),(663,8486439123245879058567),(666,37783396492986988307603485),(667,1121523314298642585),(669,132506721984685),(670,7895909108658951888924),(671,1035913683047768091),(672,819754099772031030),(673,16108011567),(674,127005875364013),(677,240188176272891670371462545434),(690,123315045737123898500644930),(697,15034196124),(698,12987016787981636984849),(703,4126103387115895442750361603291121354371489819),(704,37887480772766443021092091777892057224),(708,1026944424595701917),(709,123709823778905),(716,1621353595046060072),(717,7140264899977870736787841149567002),(725,16711983320),(728,8855405529915917942896),(730,569517102945257196904988704902),(732,8264843959346414444571),(736,1008889889078911009),(738,12282224787),(739,284754017687187866718277197846),(744,1121523314097250473),(747,8264852999535111446559),(750,503638508511097501600358499547805483597858),(752,13282160193960348811304),(755,1085494517749522601),(758,869298093518168209),(760,1117024664621465768),(761,9187564044322805768351),(762,1117020816129196200),(763,614090803558139176332473483398),(767,74961665921321318558793817),(768,1008911880117420065),(778,1639371844329504812),(781,116010826260627),(782,3732416480631746550397719739105311),(783,131957301805228),(787,213862528630830),(792,36574175444400737622622240),(793,1121530462734835865),(795,67705454100474793426346016),(796,16174424203),(797,1085497817961980074),(799,864778000343892001),(801,6494010602255776055430),(802,113643639274792352479641625),(807,8412728725738905321619),(810,13651113095329869389874),(814,47153494035810483368894497),(815,14497276099),(819,69521130730605173451858054),(820,36272091640008663909163026),(821,13724936101522781667380),(822,132506252443793),(824,95669055742111),(825,126453501255711),(832,616564265231213465769741877280),(836,7932964730244871307328),(842,14351864145614343323654),(843,126458200146054),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,963870386419859479),(851,284752505349182113926925770778),(852,14564114486),(853,1932097572630560800),(854,3547451),(855,37782916774058281973399612),(856,614076899472173896322188918918),(857,1080926589241925649),(858,1008893188419584033),(860,3252501),(862,3350805),(863,132506654679185),(865,3449113),(866,3514649),(867,3547417),(868,126454440779806),(869,3416349),(870,3514653),(871,3547421),(872,3383583),(875,3514655),(876,3547423),(877,1400667868462891030),(878,125359426338961),(879,14647165183078376472610),(880,12987192428367037726752),(881,124523196595302106745061384),(882,14499591248083033849922),(883,74960116147105199498666038),(885,215511796072494),(886,224307889094702),(889,3350827),(890,3689727158897085054986),(891,3186995),(893,86744892187379471762055193),(894,1121520015294005401),(895,11843201539279130345503),(897,3449143),(899,3547447),(900,1026937276696412354),(901,3383611),(902,96768768565387),(905,14020088512500852293692),(906,80273610948675),(911,3547457),(912,3187043),(913,810742502202245148),(914,2957639),(915,14647165200672710262850),(916,3219811),(917,14942313105852063088706),(918,15052993570294320398402),(919,34760011924706101771681818),(920,864778000343449633),(921,1558296054712647751),(922,309521583664748077786442694688),(923,131956832206944),(924,878288799226003489),(926,2804242894467625213962),(927,1414215499172503594),(928,11806461178465904492561),(929,14905428604010761609222),(931,3383639),(933,284755528881373903497283764246),(934,3514711),(936,2842945),(937,1292583126337929242),(939,16175112400),(940,3514715),(943,711649014735487006),(948,37782916796576829731733536),(949,1035908187906162790),(951,80273610948722),(952,1080944184179867760),(953,702641815480746012),(954,1116972981198831736),(957,5030631862747021704386161987895430),(958,22972357904072624123895831),(959,2957667),(960,13318999627365622546498),(962,136355549855864),(963,33853944681719847509622818),(964,124829265238709666251997271),(966,8523368657783845109894),(967,127008761110697),(968,15101173958),(969,1013429227600052344),(970,52174511276858908223245567086349860904),(971,12987548277609457188896),(972,13688047119174080364604),(973,3416435),(974,3449203),(978,1121530462734917785),(979,15503990985),(982,13960323270),(983,11585118278274758623261),(986,37783211994006760236449824),(987,1013427026764472460),(989,1117015867252219962),(990,11806208973589243494429),(994,3383667),(998,2454431560583041301546289728946210),(999,1026942225639629000),(1004,132506990272657),(1016,684627416971264024),(1023,136904768463029),(1035,1445719259778662482),(1052,282270278373146871828672757766),(1053,1085492868750647490),(1062,7708172398804647232075067671666717),(1069,968361341193633816),(1070,1704141),(1072,819735405792378934),(1074,80273610948666),(1076,864771402066083904),(1077,4464634531228745654297),(1078,1302555),(1079,1950089428668399638),(1080,10552186154348875866134),(1081,963869287847886934),(1083,80273610948698),(1085,1008886590141939808),(1086,8523269561548874702986),(1087,123617277192009961460531234),(1089,4612172457219889520669),(1091,10671595659),(1093,106114483200145),(1095,104580053358461655569883162),(1097,98967590600828),(1098,287236849089221411937397956634),(1099,711652313672663073),(1102,9187564043226448666818),(1103,1121528813870055600),(1104,15435513903),(1105,12618090910408166268950),(1106,1085495067505270953),(1107,10671562899),(1108,13624402059),(1109,13288857739),(1111,15975443353523980795952),(1112,9150666047630171045977),(1117,94905289043713214034190362),(1130,96722588789153246367678496),(1153,309520072655047512639608127520),(1158,106114617516185),(1159,127008828219567),(1170,1026944424662982859),(1171,4543789637313114261250614839623712),(1173,1026944423118971025),(1177,9150670553429560754391),(1178,37781108803955435071840278),(1214,1026942225639678146),(1215,131956831666206),(1216,16108011694),(1217,1008911871862104089),(1218,2629919),(1219,9150621011629736509529),(1220,11437373169657520209951),(1221,10551947470165694996502),(1222,8523368657784449548422),(1223,29319845722916825139109920),(1224,3449209),(1225,3088705),(1226,1445722008624889912),(1227,596758433233301089616807788576),(1228,1008859099196284955),(1229,6752224488540732620824),(1230,8412692696941886718105),(1231,26599578080260235488083990),(1232,9187505493131415617730),(1233,869298094323663001),(1234,8412584594056007590023),(1235,126450682552347),(1236,9187564043226448322713),(1237,13909362977973501091862),(1238,2892091),(1239,240188175866964210011030683674),(1240,8855148803293056737310),(1241,87421510426771),(1242,127008022642771),(1243,1654855),(1244,127008090284240),(1245,74962256293719262832951494),(1246,127008895590550),(1247,1026919682832433320),(1248,1679558),(1249,1026937277300359313),(1250,309521584070549424160954171448),(1251,1622097),(1252,10671595667),(1253,127008022142999),(1254,86441553801713007995387935),(1255,8855301932278463569979),(1256,1704007),(1257,16174858385),(1258,8892344072755134087344),(1259,1302675),(1260,75264524628593670587252920),(1261,10671562887),(1262,8412683683694915035271),(1263,1008911880251637793),(1264,896295497529737232),(1265,15101116561),(1266,9187559539076595646664),(1267,118209782210714),(1268,11437526296992653131814),(1269,5050916748228279694518374927663136),(1270,11806479192865622130736),(1271,702645114417717281),(1272,118211527385238),(1273,74960522092585459152912536),(1274,16174669997),(1275,2629947),(1276,4685689757393031021134186086137887),(1277,132506990739681),(1278,2211030263823540322784191168659484),(1279,1044962122311065775),(1280,123709018415257),(1281,309521584070576447957808676896),(1282,86871888060443),(1283,16175079640),(1284,14429708441),(1285,12765583798203610259485),(1286,9150454355355390673048),(1287,299616551934913580619228512281),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1291,132504104665257),(1292,12765664862997775466522),(1293,29319845686869884500394006),(1294,309520072249192106574746091552),(1295,972877035583225992),(1296,3383643),(1297,1589821252104241226),(1298,2842939),(1299,3416379),(1300,2580767),(1301,37783211917454912755327005),(1302,29319845686888028321480733),(1303,80273610948732),(1304,716158662817660986),(1305,8892204438073652748433),(1306,106115221586076),(1307,127008023118026),(1308,16443449513),(1309,15436054641),(1310,29319845722916825407553568),(1311,64080595611984007657504902),(1312,3383607),(1313,36574286084320138514333728),(1314,1670871199909281824),(1315,309519768837001462063827255318),(1316,2398324453952576544793),(1317,2810167),(1318,16926990787607296603275286),(1319,3449175),(1320,1292580927314640918),(1321,11806208971939439173661),(1322,3088727),(1323,26296202859679909463449626),(1324,859166961513258265664530341919),(1325,8892357570907753275560),(1326,9150593952648576835612),(1327,11806461178467179749408),(1328,1040432131183337622),(1329,9150593984536427307062),(1330,2892119),(1331,3416445),(1332,9150593972441799458873),(1333,19109721485375914416294164928141738016),(1334,132502292406318),(1335,14315123807345938333762),(1336,16107143215),(1337,118211795427475),(1338,309521584070553915114117136413),(1339,14430003350),(1340,14429905055),(1341,1085473625686343855),(1342,34758831188952601950732314),(1343,117570471175457090184601610),(1344,18136064257745605194104854),(1345,127005875372207),(1346,3416411),(1347,27506309415048039130251290),(1348,1544785255830536218),(1349,1121524408642306150),(1350,132506655138007),(1351,12765664863547799822362),(1352,123709084893296),(1353,9187505493132287951005),(1354,1085494517078286505),(1355,136905573990457),(1356,9187564045975227629762),(1357,1843405),(1358,132504104575133),(1359,8560257624736900456476),(1360,8412728724089906725062),(1361,127005875364010),(1362,16108011715),(1363,1040432681274515591),(1364,8154433764214355206280),(1365,85766269542459),(1366,85769557909565),(1368,105558955417664),(1369,12987052816778589241376),(1370,15503745190),(1371,3763581666092763922438),(1372,972895731307430035),(1373,1035927981598785687),(1374,1080927140004159539),(1375,16443138194),(1376,75263897205082141758783521),(1377,106114684674204),(1378,16711983288),(1379,1008911879848984609),(1380,1080987070435475600),(1381,15033663581),(1382,131957301846188),(1383,1080987070167130256),(1384,15503851655),(1385,1116994424628682904),(1386,11806208971939372072977),(1387,11745411121),(1388,616566683526024983688425119938),(1389,3039553),(1390,14430109831),(1391,118208171557017),(1392,7084382987553988771984),(1393,118761685803158),(1394,1116998272919207993),(1395,37783211921949166198521888),(1396,2842935),(1397,3039543),(1398,37783396497499936803749944),(1399,132502896558225),(1400,614471),(1401,1950076232918056982),(1402,240186966941167111731060932625),(1403,103369872903525593663594566),(1404,13872496542212319518776),(1405,13872496542762679066649),(1406,1116979576859156510),(1407,13959880839),(1408,13651153631026661179442),(1409,52178486817342868605389232924977979442),(1410,576930535424586147048366473271),(1411,96768768417927),(1412,2804242887868810346502),(1413,1116976274834137143),(1414,11409866798),(1415,9187559539076260069576),(1416,85770228949019),(1417,1085473625417785500),(1418,477896845173195353846318374943),(1419,100615985512595),(1420,309521584070553912365539541018),(1421,14020088509751603503133),(1422,1622155),(1423,96718529974000387191210001),(1424,11585343440663337033754),(1425,7084369466306188484638),(1426,1116999922856960055),(1427,13651108582383788974135),(1428,11476918411),(1429,1008885487811026975),(1430,284361177655804617240852458975203837999482091549876258),(1431,132505111232683),(1432,106390084321065885076029457),(1433,11745444009),(1434,8412728725739308417174),(1435,11585073225236054728730),(1436,869296444452053106),(1437,136905372786883),(1438,127005338443921),(1439,1085497268072218825),(1440,106398090135931332912742422),(1441,132506252443864),(1442,1040455769877454919),(1443,15503802503),(1444,711654512695713825),(1445,15503851721),(1446,8412728725738905755798),(1447,123709488177302),(1448,16108011578),(1449,15503909066),(1450,7084252354570109820987),(1451,869290946021433483),(1452,127005942538409),(1453,8412710711340798935190),(1454,127008761110663),(1455,72846045642420674144436257),(1456,8412728726839155589314),(1457,106114013339694),(1458,9187505493132019597506),(1459,12765561280206010277919),(1460,11437769549096958746646),(1461,6789090952341408063623),(1462,13872496542762007986201),(1463,13959913611),(1464,127558852468871),(1465,9187577558973267247304),(1466,11745411211),(1467,7084369463005371957271),(1468,27808651550416138681237526),(1469,1008893188419747873),(1470,132506252296390),(1471,8486326530506415587462),(1472,12953493680),(1473,972895731307700371),(1474,9150454358654328406168),(1475,15101264077),(1476,27808651527885493341773846),(1477,12953518253),(1478,15101296841),(1479,9187505493131415535773),(1480,127008022642834),(1481,819750799357165599),(1482,106114617524369),(1483,1292586425544015904),(1484,10551929440923711389721),(1485,15235342503),(1486,67706967192906584519057504),(1487,27808651491856696322809878),(1488,123709823754385),(1489,693282995252667918627511648273),(1490,2332704912893443004169322554933270),(1491,1292566082363932698),(1492,1121520016703504534),(1493,11806479192865420607517),(1494,36574286124867380379582496),(1495,131956831944768),(1496,936858134101762188),(1497,1121528813870252208),(1498,29319698144468883111936022),(1499,8412728726838417309849),(1500,132505110650929),(1501,1020135437826175645975857856537),(1502,8412728721890614984857),(1503,127008023134358),(1504,12765709902292852490266),(1505,1704011),(1506,29319845736440270149648410),(1507,1562812850090295378),(1508,900821639964467334),(1509,8412728725738234290321),(1510,16926990841650492131721238),(1511,1085494518957400233),(1512,1414190210337841178),(1513,240186967199489069562191888409),(1514,15503909003),(1515,11437499272096353927190),(1516,37782916774043986778521632),(1517,309517654397557380915957006361),(1518,123314123386405015691821122),(1519,16175079626),(1520,1026926830530494635),(1521,1008893188151312417),(1522,309514329630138468605683433504),(1523,127008022716563),(1524,16175079622),(1525,16108011644),(1526,118761685926023),(1527,490253575402747013183928786966),(1528,1693455172837998696),(1529,14429708423),(1530,13557227655),(1531,1544764912113598486),(1532,616567892894588977933727752392),(1533,8486331036855090659496),(1534,1855549574715605080),(1535,10551929453568162258970),(1536,824254950418989206),(1537,136349911810141),(1538,4543737650481146651058823999266847),(1539,284755528844462396549617623062),(1540,1622091),(1541,103916131229862),(1542,127008761045127),(1543,1121530463808970968),(1544,1704075),(1545,663627),(1546,1026944424327356610),(1547,1026944424327315650),(1548,101167352111273),(1549,1121528814205984944),(1550,1121496924475826311),(1551,12765561280205473407007),(1552,29319845736440270149992480),(1553,29319845722928921377816598),(1554,37783396492999085485940824),(1555,1974477),(1556,14497112150),(1557,3039575),(1558,66498779238543056822231180),(1559,4462635249165255837419295248351370),(1560,12282224793),(1561,1697892797673570336),(1562,36573843362462369485094944),(1563,710635919714376543991970873366),(1564,15101239504),(1565,132506990280809),(1566,75264044999728158022541457),(1567,127008090284242),(1568,37783211921946417352228890),(1569,1121528814205984976),(1570,136904701657289),(1571,36574286084320138514137113),(1572,86444025958199594058440730),(1573,864776896872423488),(1574,596758433233301074223644999712),(1575,711654509138665499),(1576,10470252679),(1577,40047212384116887434380128643958702106),(1578,132502560841774),(1579,1008911879848280097),(1580,100616455315591),(1581,68916704736828746720600217),(1582,4612208486017445355549),(1583,1008911880251195425),(1584,299616249518986732073845473305),(1585,12618090910408166268998),(1586,702611022107893777),(1587,27808651527870649867649046),(1588,1540342129074257942),(1589,1035945575999668358),(1590,544751652661596248284513599521),(1591,309521584070535900715876286496),(1592,940939013525403965817992208413),(1593,1292568831210225696),(1594,284744042757759830836367278102),(1595,37783396492986988307562525),(1596,309521584070549411513952870417),(1597,132506252296263),(1598,8412728726838752854169),(1599,69823878811473873085325506),(1600,33853944717761840547381292),(1601,63140865388219903148654454255768895554),(1602,131956831862838),(1603,13651113095330674655303),(1604,72846340947973834647601346),(1605,12282224775),(1606,1121528813870399686),(1607,36574286079816538886766617),(1608,10551929440373620023313),(1609,4021727996733640753158),(1610,1121523862846480534),(1611,557138306461838821665126088838),(1612,15101296785),(1613,136903694680181),(1614,114857140314784724117061689),(1615,3039579),(1616,35063091961364546388115530),(1617,16107061295),(1618,29319808829428677921341469),(1619,7084265882966681501760),(1620,9187505493132019638466),(1621,1121523865061171369),(1622,11806353092076122865689),(1623,859185701154617269142688104474),(1624,1121517817747218616),(1625,118761685942470),(1626,284755831075894770665110487071),(1627,132506252288153),(1628,132504104698001),(1629,12953444525),(1630,1117024664621359281),(1631,1116998272918437945),(1632,132504104665233),(1633,1085473625149415538),(1634,37783211944481459865616416),(1635,864778000343957537),(1636,284755528844466903997535723542),(1637,132506252042379),(1638,1040450275608289415),(1639,1040394189776609303),(1640,123709823565878),(1641,8892357587952868188354),(1642,136355548954671),(1643,819738701105192983),(1644,1040450275608092807),(1645,8117432182527241699476),(1646,936852638154465425),(1647,8560329705972183711912),(1648,100616455241874),(1649,7896030702553577635904),(1650,127005875232903),(1651,86871887831067),(1652,1950160347839463456),(1653,116009685147786),(1654,118208171556999),(1655,9150404801458388541468),(1656,9187505488733838868674),(1657,118761685704839),(1658,309514329630174497402702397472),(1659,9187505488733100589209),(1660,136902151110809),(1661,106114617491601),(1662,1116976274834145337),(1663,75264524642111067210186946),(1664,136905372664009),(1665,7121258451406152687760),(1666,14020088505352482938909),(1667,75264192587193745604616345),(1668,11806479192865622130720),(1669,11806479192865622065184),(1670,7158160953350030549130),(1671,16443408573),(1672,7969817691493336531089),(1673,131956831805579),(1674,132504708784326),(1675,702645109115854879),(1676,878307482668359705),(1677,57491443520133415535762473393254907910),(1678,10671538203),(1679,10670530583),(1680,5050916748228279694518374927654944),(1681,1121528813869990061),(1682,86441553675610017862246425),(1683,123615100291544634567647238),(1684,792728652710289544),(1685,11806479223652350337056),(1686,117269494144196338226946082),(1687,37781330205425513064038426),(1688,127558852821207),(1689,111830250545370408986271794),(1690,122407096840658888262115334),(1691,1121515068766748853),(1692,8412728729037172129949),(1693,68917073725758914401157277),(1694,594269253126143733122208104478),(1695,106114684625049),(1696,13651153631026661310546),(1697,106114214731921),(1698,29319808829438023770046493),(1699,58034306113265254154682432),(1700,100067235995702),(1701,13624541359),(1702,106115490029721),(1703,1035927981598785670),(1704,1035927981598531718),(1705,106115020071065),(1706,131953610571830),(1707,8855306450176104865846),(1708,8412728714190879137937),(1709,106115221594269),(1710,7121294492848293650486),(1711,1040437628540108969),(1712,66498447057536491931697290),(1713,869296444452053046),(1714,9150593972440189042721),(1715,711654512695975969),(1716,10552217703737335218207),(1717,136905372475561),(1718,1085494516071653521),(1719,19647258443765338347929626),(1720,8264825944946160115767),(1721,67707778714526292569571424),(1722,873796744135131270),(1723,9150449851754554531870),(1724,1040432681274695830),(1725,132504104591530),(1726,873794544776331398),(1727,195),(1728,125358755274887),(1729,8523413684433464967302),(1730,75264524538501884481355806),(1731,87421711728779),(1732,1085497815009271964),(1733,14429708435),(1734,11806208973588706598929),(1735,118211795402887),(1736,118208171581587),(1737,1540348726412509251),(1738,127008761372838),(1739,8523413693779313803398),(1740,8486326528305781686406),(1741,111829918476942290041921591),(1742,9150666030035837517881),(1743,1080987070703943824),(1744,11437499272096421175334),(1745,15369691238),(1746,127558852731046),(1747,72845492235592665281167528),(1748,96718677547955175890878481),(1749,1121520015293997209),(1750,11745468561),(1751,136904701386921),(1752,7158165463547197513866),(1753,1121528813870399654),(1754,1085493968396435590),(1755,309521584070576447955929595929),(1756,8412728729037776109725),(1757,8412728729038245871773),(1758,1085466478122246234),(1759,10551929459065653248025),(1760,16616688715103144019930474951534026758),(1761,968374537145409671),(1762,12617969311018801094687),(1763,1008923974476701785),(1764,1035926881885814897),(1765,131954280759343),(1766,11031450212346624032774),(1767,797233348962942992),(1768,1013428676367556761),(1769,8412584591307564245127),(1770,98967590600762),(1771,8412526042313250930856),(1772,684626314707550241),(1773,810742502202261534),(1774,864790096045736000),(1775,37783396492986989851140125),(1776,37783396492986990186684445),(1777,36574286124867380446691360),(1778,1040432129505370247),(1779,72844901894741361357668368),(1780,101716571013289),(1781,11745468582),(1782,101716638163113),(1783,10469777501),(1784,51133398073373),(1785,1008911880251736097),(1786,1116976276981891161),(1787,1008892084679827514),(1788,1013422628717961364),(1789,136347495702621),(1790,37782510941183411468107802),(1791,8265010636518528974944),(1792,16711868617),(1793,123709555376284),(1794,127005338452103),(1795,936845489785151623),(1796,14832705692),(1797,15101141148),(1798,136902151110825),(1799,127005405601927),(1800,8412728724089973784721),(1801,96768768532615),(1802,129757808771242),(1803,1121528812326559913),(1804,1121528812863414441),(1805,8357145076113027251948350610014240),(1806,9187564039375808602208),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,15101149329),(1813,96718677800160054364004384),(1814,869293696008462383),(1815,118761685573767),(1816,1562782060006227994),(1817,11585046203638290464813),(1818,716156463526002742),(1819,1117015863091470423),(1820,8597218683922435883142),(1821,131951999713327),(1822,1117015867252736089),(1823,9187564043223428407462),(1824,96217066455174),(1825,1670904189016703036),(1826,1008889887065841751),(1827,8855301933380122583070),(1828,101167352152230),(1829,1035926881885814831),(1830,941344690761965702),(1831,11812593837),(1832,7121294485151041167390),(1833,11812593803),(1834,127007217729702),(1835,9187564044322738634842),(1836,9187347845151808798750),(1837,34760233285634986286137366),(1838,15637799081),(1839,824254949143756935),(1840,127008090284182),(1841,1121522216330772663),(1842,8892199938323725557814),(1843,7121262966551994310710),(1844,819750800297426998),(1845,8412728728488557338818),(1846,8412728725739174199490),(1847,7969822201690302128264),(1848,11208482951),(1849,128106460790951),(1850,8412728729036769173577),(1851,6789108968389319221384),(1852,1441214557283811360),(1853,103915527168159),(1854,106115221528721),(1855,7932928700348475007112),(1856,16175112368),(1857,131956428562528),(1858,8486367051903113371681),(1859,100615985537171),(1860,564565645204083058395279679624),(1861,7195099482442398113937),(1862,62871484833978003927744538),(1863,7084252339176946802713),(1864,132506453811408),(1865,100615985512601),(1866,132502762266769),(1867,58639691477383589835980938),(1868,7158160955549053804682),(1869,125359426314385),(1870,121509793628305),(1871,7121271967152904314910),(1872,10469515325),(1873,67706967156870089911959585),(1874,1026926829993599151),(1875,58034269170230913495998497),(1876,13024189478963041935386),(1877,132506655056022),(1878,1116991675178483832),(1879,15436791947),(1880,12618581870388051640342),(1881,86871083286575),(1882,11677196305),(1884,6715326496793754263686),(1885,96768768712870),(1886,968375087236792473),(1887,13651113095330339184727),(1888,68917073748281861346967709),(1889,8264857503684092805216),(1890,15200680130468276559932),(1891,124806650757288),(1892,74962256293718160435437736),(1893,1026919682631073959),(1894,8265010639266368323617),(1895,131949516464240),(1896,8523269561548874834054),(1897,10469916765),(1898,9150404784419448447030),(1899,7969961800084342595720),(1900,13960011911),(1901,703177750375228977241928114187),(1902,12987016787981905428497),(1903,131948911779867),(1904,100617126535303),(1905,103367622207080622914215958),(1906,8265006119717513207839),(1907,968375087236792467),(1908,1040432681274720431),(1909,132506722246832),(1910,125358889926854),(1911,126454441320478),(1912,136904768422068),(1913,284754017687187851874803073046),(1914,9150598488137800417432),(1915,9187577554575019221164),(1916,11437499272096421175318),(1917,936835043887767688),(1918,8523269561548874703005),(1919,810742502202212376),(1920,1026919682631098536),(1921,828762948898177171),(1922,5030602150373612557635042657116217),(1923,75264524642109965081100456),(1924,3039519),(1925,1035908187906162735),(1926,67706967188404633487999009),(1927,8486322025807343845510),(1928,131956831649820),(1929,963853886832238615),(1930,94906506713487256108621874),(1931,126454038126616),(1932,123709488234649),(1933,15435972655),(1934,1008905284121591904),(1935,47153494062834282639663137),(1936,702645114417979425),(1937,66498447197157976588845200),(1938,864774697379110967),(1939,74961665804228828026634297),(1940,963857191876902935),(1941,132504104607790),(1942,9187559539076595622088),(1944,8375790184001080483991),(1945,1035926881885814886),(1946,98967590600818),(1947,86871082745903),(1948,132506721845393),(1949,11437373169657520111647),(1950,1121515066753458342),(1951,87421510426759),(1952,1085497268139065489),(1953,11806208974138932191257),(1954,94911671369464737698267180),(1955,1121523315305357481),(1956,12654984380961251581974),(1957,126458870366255),(1958,11677876337),(1959,8486213926217247629345),(1960,106115489980561),(1961,106115489964177),(1962,7084369466307731963937),(1963,69823362108959732178018450),(1964,11812552750),(1965,8855446047466539458593),(1966,284752808613717738307371589654),(1967,11812519982),(1968,1622187),(1969,1121528812326477993),(1970,864770299332403231),(1971,1121496923670519943),(1972,10847144907794660253719),(1973,123617129618052973334986786),(1974,6936682921528617214091),(1975,87421711753363),(1976,96768433111086),(1977,15906660560),(1978,136902151151773),(1979,105564861620288),(1980,70126220951324129169359015),(1981,11437526291494759424041),(1982,11806208971389213605905),(1983,117570471193471488694116358),(1984,1040456865899266071),(1985,1121530463808970936),(1986,8264961087019841667105),(1987,1121530462734844057),(1988,1425511),(1989,70427898814747242390536340),(1990,11745443889),(1991,100059182260251),(1992,532372856547274895651708911754),(1993,15101264017),(1994,8412728726287990104209),(1995,14020088509750865256508),(1996,4888617825280942901733359482241056),(1997,15436054575),(1998,279803768724115271212572344337),(1999,393702715667657787947958591520),(2000,1000285777286429109445917474850),(2001,833266547921461338),(2002,8486511167094544711713),(2003,127005405601961),(2004,8412728728487684751513),(2005,85770296336442),(2006,309502843506551433487194472470),(2007,95119165497390),(2008,1121528813870096557),(2009,1035913684591624253),(2010,12765583798204147130397),(2011,27381252195),(2012,963857741969039446),(2013,11621863147636018077725),(2014,8412728728487013326993),(2015,11843327642267988451354),(2016,26106183779),(2017,75264044855604722401665196),(2018,79173159084063),(2019,132506721984657),(2020,30831298194872739230449698),(2021,26297162157928486757777430),(2022,9187505493130475708561),(2023,1085473625686343726),(2024,12987052816778924843040),(2025,1425521),(2026,68727127941213),(2027,7084234324780115484736),(2028,75264635291046463315312792),(2029,309519770017737215563647942678),(2030,136905372278929),(2031,131951596265496),(2032,100617059295383),(2033,127005875322926),(2034,79172487995423),(2035,1121530462130839705),(2036,1040432130981806131),(2037,1012654900665982928595003195398),(2038,1765467133854670854),(2039,12618550336945597931607),(2040,9150404794861318774800),(2041,7158165463545855164550),(2042,79171347521552),(2043,1080949679992332315),(2044,79170877382687),(2045,777520038599202472565867233302),(2046,284753715345052498618726211606),(2047,299610809352780439751368302624),(2048,5050916748229497179612395948212254),(2049,8855148809891133005857),(2050,123155772055610),(2051,100617193644201),(2052,37782289463144991374442527),(2053,963857191877664907),(2054,1121528813870317752),(2055,963870381855465495),(2056,15571148995),(2057,936861432972189832),(2058,10604470407),(2059,1080925489730396251),(2060,9150296712869919252510),(2061,8117490716677812420753),(2062,6789217056979600720008),(2063,127006680727726),(2064,702640713217089569),(2065,1008911880251703329),(2066,113643491624268673533354039),(2067,995412625906122888),(2068,1121515068766724249),(2069,74960116241692341310070841),(2070,7969952807728763314312),(2071,716156463526002802),(2072,8855446079355061403737),(2073,7969952807728763314326),(2074,9187437916593593720982),(2075,8117526762517462982796),(2076,8892344067806391935129),(2077,1080962878159519856),(2078,111829881506892948957519927),(2079,72544035629520591403606171),(2080,132506990280849),(2081,1396207703839670327),(2082,126456723521600),(2083,126456722620463),(2084,123155906273310),(2085,11584848044704661848090),(2086,1026919682966642856),(2087,702614872076328991),(2088,132506520658095),(2089,1080990364205138054),(2090,2535585955985303265378411156332566),(2091,86742604520875811462660118),(2092,1080944184179867695),(2093,131956428505135),(2094,16108003375),(2095,106115221545105),(2096,711652310518341665),(2097,136904701403248),(2098,98967590600794),(2099,12617969311017995788313),(2100,711654513232846881),(2101,136347495161883),(2102,1116976276981882938),(2103,12618009843414642122777),(2104,810742502202146832),(2105,8264929567876005888033),(2106,1116978477548707933),(2107,5829855727767865974814),(2108,963853891463290969),(2109,64475265903537215234865257122017591328),(2110,136902151053457),(2111,6368924221690545833409223779008552),(2112,9150296712868308394014),(2113,12987485177736650776608),(2114,8486186877131357364311),(2115,684626314707836961),(2116,8855139800492855271457),(2117,4125953682149676098323362418033412746221412380),(2118,702645112874147868),(2119,8265006121922442043416),(2120,616568194535689516738900566168),(2121,8264843959344669401113),(2122,869298643206905946),(2123,4543710409148386094868209466605594),(2124,136128400686889749762659555718424179056646),(2125,8412728721890346549405),(2126,8855301933380123099169),(2127,8321753115),(2128,1022435325195247754),(2129,299616249518986732075724759071),(2130,1040450275608379526),(2131,15504007383),(2132,916113412467674390415538610231),(2133,1589803657770450986),(2134,1008906932046585889),(2135,12765556771658043711519),(2136,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6e0378c8b10d1 0x2104192875b05d1 0x233c3ea88ef06b6 0x21a41078293052a) (w 0x11cc47742e980de 0x233c43482e900de 0x1bc82242e980de 0xfec72a8464864b)) (q (w 0x21a41748325042a 0x1bc4768ce300de 0x24b46df880885d3 0x36fc406432590a2) (w 0x281a1adc8551262 0x10962f885f5084a 0x24e44ae8ebf1251 0x137a239c5a30b3a))) (q (q (w 0x34cc3f445f18a02 0x277a494c7db0fce 0x2122557c06f1916 0x32a42c74ce39eca) (w 0x253a699cb8f1526 0x215a72ac855091a 0x1a75bc80f0362 0x3afe1078deb1cc6)) (q (w 0x2b2c7508a3d124d 0xa4c8038ebe9e5f 0x3f640c64ebf841e 0xc9c18083031816) (w 0xd5474b820f202a 0xc00280091d7e 0x136449a87ec831b 0x249c83c853d0a06)))) (q (q (q (w 0xba40c68ea11e5e 0x42b41498297015e 0x36400280091d2e 0xd5419382d50656) (w 0x3d9c001820f1d7e 0x135c1f1418d841e 0x33dc0a184210d0a 0x2408c89c11cc6)) (q (w 0x8540c683610206 0x3d9c01580330416 0x3b7c6df880a8603 0x178c5b8430390a6) (w 0x189447088df064f 0x2f4c40544218c46 0x12b226bc853129a 0x14f65ae80032142))) (q (q (w 0x214c8188edf09ad 0x249e71d82a089af 0xa541268f3d137d 0x2dc42d385eb042a) (w 0x246548483124e 0x85462c8b710b4e 0x135c0574927864e 0xc0481182a10c46)) (q (w 0x1bc2338927031a 0xc9c29e821518b2 0x2afc60e421595a2 0xc9e00283611f0e) (w 0x135e68489851315 0x6c407184f91ff9 0x213c2d5893b12be 0x305a29ec8dd100e))))) (q (q (q (q (w 0x296a295c5310a56 0x25c41078e191e7a 0x25ac31286210542 0x1392298c2150012) (w 0x14c424d8a1915e2 0x2a1405780090a56 0x14ae36a8a4f0da6 0x2864405842d17bd)) (q (w 0x38c404880d0c42 0x2bc3698a850a56 0x1472f452b842a 0x66406c8f890a63) (w 0xba40ae852b064a 0xc9610a8003000a 0x14c4295c60917e9 0x2e622d5c20f052a))) (q (q (w 0x249e4088859213e 0x85442883251279 0x1417480af0a7a 0xa8431283270006) (w 0xa8410a88a10b56 0x34cc66343258b56 0xba4057853d064a 0x1bc00480050006)) (q (w 0x14846794325864e 0xc9c6458324864f 0xd7c08c8ce0864b 0xc940c68005042a) (w 0x14bc195411995fe 0x63410a8aff0232 0x402449e4119864a 0x462193cf9b10a2)))) (q (q (q (w 0x81a08cc7570646 0x3a048568587065e 0x14a447a8949158a 0x2467984f919e2) (w 0x11dc233832500de 0x140c78b42078232 0x25ba191cf4b015e 0x108431287e11b52)) (q (w 0x161c3b6871f090a 0xa8485683231e96 0x141748301031a 0x85419282070006) (w 0x36a208cc11908ce 0xa5c13c42078e3e 0x118a13cc3ab074e 0xfe456480350122))) (q (q (w 0xa4c0c68cf3022a 0x260408c8325041e 0x117208cc2150232 0x244ee89c3088e) (w 0x322c140803d07f2 0x6360818d8f00de 0x5fa10ac3532039 0x270c069813f099a)) (q (w 0x34a4039826d012a 0x34c1f8853884db 0x82c1ac8d11006a 0xa0410a826d000e) (w 0xf40c68c8b1be6 0x4640378009155e 0x311a0c6d0ad0206 0x6ac415420b9b8e)))))) (q (q (q (q (q (w 0x18fa10ac8f5109e 0x8546638df31d36 0x3a6c5a4421580de 0xe7c6f98d171056) (w 0x844416426d9026 0xa0631186210542 0x86a180c1cb1335 0xc8e01582310076)) (q (w 0x1d3c3a3871f1c35 0x1884852882c864b 0x1f14580432b9046 0xd66523871709ba) (w 0x422a1f8c1030a61 0x196c2ea862b1c86 0x188441686231032 0x3984082832a8843))) (q (q (w 0x2094223c621105a 0x20cc27c8a5d0a02 0x20a456583771052 0x148c223445d9066) (w 0x942bf8162888f 0x1534845805b0152 0x15244518c6305da 0x209441386550936)) (q (w 0x1d1c51087c5088e 0x18ac40c868d0f72 0x19e484685d50c46 0x196c41088150cfa) (w 0x318c3be854c804b 0x195424d85491146 0x16e40a8825104e 0x249428c816b146d)))) (q (q (q (w 0x165c3288497187e 0x1a34307805b05b6 0x1d1c51087c514ce 0x3c4401287a90f56) (w 0x117431488231056 0x319a012c8330cb6 0x204c1468827189e 0x3646c084970906)) (q (w 0x39841958c3f1372 0x1884416882b088e 0x1a44750881e80b7 0x288440d87b900de) (w 0x196c40e8b6714b2 0x117427c805b104a 0x58e41380251066 0x325c40e832f1749))) (q (q (w 0x13540a4824f1666 0x68406c87731036 0x3f407b8fe10b1e 0x209c0b188130346) (w 0x208c415848302d6 0x14243f586231032 0x117427c805b104a 0x13e42c980251066)) (q (w 0x209a0b1c02508ba 0x16c41281630936 0x9601284f908ba 0x18141958cbd051d) (w 0x20641408a9f0b56 0x20b431482db0c46 0x272c33e405b8c42 0x1f1438387a91df2))))) (q (q (q (q (w 0x207416e86530f42 0x42342cb805b1036 0x18a4419844705b6 0x1faa02dc621105a) (w 0x209a0b1d08d0c8a 0x58a140c8252152 0x1ea42c7859118fa 0x208c41582810f8a)) (q (w 0x21b478a4163904a 0x19543d086ad06f6 0x9b44ca8d088503 0x29847748fe1065e) (w 0x126c210828105aa 0x20b431188190cb6 0x209c037881f0c42 0x206c037881f1d42))) (q (q (w 0x16c412881d02c6 0x196c22e80250aa6 0x31f42c740259066 0x18d43b4405b8b22) (w 0x42c3ba41638c5e 0x5943ba42818222 0x284c68442ed82ce 0x216c0e480148657)) (q (w 0x36ca210c10b0222 0x164a223cecb1d8e 0x2294343445d8a42 0x368c384452f8bde) (w 0xe64008453987ee 0x42144a5453d872e 0x5e409084e48aff 0x1d6c3aa86cf149e)))) (q (q (q (w 0x48624d872f0a9a 0x173a2d5c5150e69 0x120474845ef8bf6 0x164a384c95f0c0b) (w 0x5740c3472f8832 0x1c244b841878292 0x3cd2384c8ad0c46 0x410435f86191702)) (q (w 0x18944b8896b059a 0x3f9445687358c46 0x3bda3abc8ad10aa 0x2a641618cc30cde) (w 0x178c78385f91836 0x1bc48d895f1b5e 0xfac39285e08ed3 0xc6c2d58203080e))) (q (q (w 0x39419f8ba320de 0x1db438386c70a02 0x15647e887610e8e 0x177c1f4841487d7) (w 0x2c243c3846f006e 0x1a4035849d096e 0x282c7da817b00da 0x354c41881531a0a)) (q (w 0x1d9c280888905d6 0x1d84510876d0d9e 0x3f443b18a671f2e 0x330c1db40698ab2) (w 0x25c41d9838100d2 0x19fc2ea853a80d3 0x2034034832f1672 0x3f443b2899107d6))))))) (q (q (q (q (q (q (w 0x1f943b489770a02 0x189439a897112d6 0x22b44bc85590c46 0x2504471806f1192) (w 0x1a60148709129e 0x25ac5f990a71b2d 0x1d5c03489310c4a 0x25e2034c06f115a)) (q (w 0x1e34498406b8ab2 0x39144dc893087d3 0x263c1f5c57909f2 0x1ac242862512d6) (w 0x22b419b862312e2 0x1a447d880d0396 0x27c06444159282 0x104c33281290256))) (q (q (w 0x19f435d8bab044e 0xbd414d83490b56 0xa645d9897912ee 0x22b44ae8889052e) (w 0x1c7c2d686291282 0x1d8c533876d0d8e 0x72c2c187651322 0x25e2113c06911f6)) (q (w 0x3e0c30686590d1a 0xcbc1a489771886 0x1c7c53382270756 0x72c2c1876d0ec6) (w 0x2504035806911f6 0x328c45684851e36 0x30455f406b915a 0x3068068bfb0d0a)))) (q (q (q (w 0xd5479a82411e35 0x25c4242852f0182 0x145449889771e9a 0x22b403584f91c8a) (w 0x1054464880d0af2 0x403451c82ce80d7 0x2ecc12080c19f06 0x23ec197834912ee)) (q (w 0x22b4312896b00d2 0x90457080c0844f 0x1e042cc40c19766 0x25dc33e867f097e) (w 0x264450885830182 0x89c56a871b0e3a 0x119c235846f07d6 0x20340e5895d1232))) (q (q (w 0x1ac3f2806911f6 0x18944b58f4d12e2 0x145457a429b915a 0x161220ac1cb0692) (w 0x16ae4bc84bf9faa 0xcbc7c184cf2019 0x16ac3b6871f15aa 0x10544bb80c11076)) (q (w 0x257c312896b0536 0x20340e588ad1236 0x1ac3f2806911f6 0x19aa14dcf4d12e2) (w 0x1af43d180c905e6 0x27c33e872d0e56 0x4a409589770982 0x11bc1f580c10b06))))) (q (q (q (q (w 0x257448c846708d6 0x1b0c4c8803903ca 0x2b5438e8a110e36 0x72c3f2862512d6) (w 0x3d344b8829b068a 0x23ec456880d00d6 0x1c7450885ab00d2 0x1f9414d834515aa)) (q (w 0x23ec45681cb00d6 0x3c6a01cc80d00d2 0x1ae45680690182 0x24c431289b912d5) (w 0x203445684f90a12 0x27e01c894f0902 0x1e0c4188e750b31 0x154c349887f072a))) (q (q (w 0x246c4af895d1112 0x30603488fb115a 0x173c46483e520cd 0x24cc4988f73179e) (w 0x257c312896b0182 0x1c6453387170e8e 0x120462689790c1a 0x1754775822d043a)) (q (w 0x2b5438d89910cfe 0x1a447d880d038e 0x253c4bb809f115a 0x186477582cf0072) (w 0x27c33f8c4d0baa 0x1c6c4c8806b12ee 0x1f940e388ad15aa 0x120403488fb101a)))) (q (q (q (w 0x12041138039129e 0x328c01c894f101a 0xbdc503406b915a 0x124c71484630cda) (w 0xe44a7806b12be 0x1ae4ea8a068073 0xe645680391945 0x25044bc900911c5)) (q (w 0x1a447d8029115a 0x3064548e28813f 0x2502095c185028d 0x14040f2c0290912) (w 0x3982113c709129e 0x40bc06d429b820a 0xe406dc9db110e 0x238a01cc09f10aa))) (q (q (w 0x1a447d809f8712 0x1c7450884be85e7 0x1f9414e82f30752 0x22b43118971090a) (w 0x23ec3848029129e 0xbde4bc846700d2 0x2b444bb822707d1 0x13e44b58c0f1822)) (q (w 0x122431289710cb2 0x246c4a08623143a 0x1c7450882f7129e 0x1c2401482f30752) (w 0x1a6456806911f6 0x238c13f8bc30621 0xe4418894100d2 0xe64bc82f7115a)))))) (q (q (q (q (q (w 0x1404498829b2149 0xc6a034c91b09f2 0x14ac14a4227867e 0x1dba179c0390537) (w 0xbce01c82f316ea 0x46c1278bd51a9d 0xe4179802f0ede 0x1854379878a8237)) (q (w 0x1b439e42f38492 0xdf42a7825900a2 0x1b2c5138a8502f6 0x1b6284906680a3) (w 0x966471815d1281 0x2f4412480a91b99 0x25c217bc37d06f6 0x68a188c96b0c42))) (q (q (w 0xfa64eb811b8236 0x11d45b089311892 0x326402d858f0b22 0xfae037891b12be) (w 0x31c19d81ff0dc5 0x2c2401b86b90dbe 0x127417d84b70e76 0x5e44988edb085e)) (q (w 0x20c461f854f0a9a 0xe944a087e50962 0x120c0b5897d1a72 0x257c4ae888908f6) (w 0x18ac4b585531236 0x1884308862f0c1e 0x3104397848112e2 0x257c1f585530d26)))) (q (q (q (w 0x1b5c366806f1192 0x1c2c3dc87110eb2 0x11ec397403786fa 0xc1c6fc8f231a72) (w 0x20c415782b51e6a 0xe3c1da83b31ea2 0x246c4af80370702 0x3c1457240378072)) (q (w 0x3b4c46a8b8f0b1a 0x25ac24184bb0aa6 0x18bc31087e50d26 0xe9c48d895f0556) (w 0x18144b841ff91f6 0x1c5c3dc895f03fe 0x34bc1c4837d0e16 0x66201bc03711f6))) (q (q (w 0x36c08d41ff999e 0x1b640ff88551a06 0x23247ea85850eda 0x15a44d741ff80de) (w 0x25ac0ff8831071e 0x25c479a84710c42 0xaf415a82bb1b9e 0xdc4a78039055e)) (q (w 0x2b0c01c41ff873e 0xcee727803885f7 0xe5c79a822f076d 0xbec19d8293076a) (w 0x58a0ffc1ff0072 0x1e1a17dc9711faa 0x1a4c21b826184c2 0x2f042ac82f50b0a))))) (q (q (q (q (w 0x18a44a083a70446 0x284438b87b905f6 0xdf4388870b0eb2 0x7fc47d8d2f0712) (w 0x25e44448037129e 0x1454034880c83ff 0xbee1b0832880d3 0x1aca099c35d0265)) (q (w 0xe447d8dcf057a 0x23240998d788677 0x36407180f1101a 0xdc47143a58072) (w 0x151446440378486 0xe472a80f1074a 0xbf4530442f832a 0x12fe15e83b6893b))) (q (q (w 0x1432260c38912f1 0x3424471450d9fd6 0x163619c85458052 0x166610782110075) (w 0x2b32170c2e10c91 0x2e6c30582710c7a 0xea2138c46508c2 0x1d842c2833b155a)) (q (w 0x156c3ad8a210e3e 0x9c421689411416 0xa5c0148039052a 0x1d445e0433b82e2) (w 0x16ae01489791a16 0xaec7528d030235 0x25042d588fb00de 0x257c14a8271085a)))) (q (q (q (w 0x20c406d82970072 0xa40ff82430676 0x7fa06dc8e310da 0x238c12180290292) (w 0x36c0d080390522 0x25040ae81fe81b7 0xe4148824311c6 0x46e06d88550052)) (q (w 0xe415e8e7911f5 0xcee08d82970052 0x15a40bc80c50281 0x19a2062c0291062) (w 0xc5405484b90cee 0xbdc1bd86930d1e 0x2464444809f11c6 0x1fc15e88fb04f6))) (q (q (w 0x1c64533870b00fa 0xcec38b86d10332 0x46c01c82bf0fca 0x25e406d88550052) (w 0x2a4260837a813f 0x7fc12486ef0d36 0xe413d89191112 0xa436881990e16)) (q (w 0x50a0bcc0db10aa 0x25e401580c501a2 0xb8c2d683131a9e 0x435086f90dda) (w 0xe1414a837b0152 0x238c0ff81790486 0x18a413d89191112 0xacc15c8f3505d6)))))))) (q (q (q (q (q (q (q (w 0xafc3f2807d00fe 0x1c64365870b09f2 0x1c5c368819901b2 0xaf447d809f0756) (w 0xa408d82970072 0x13c2000c0db10aa 0x14344bb843513b2 0x4406835b0a2a)) (q (w 0x257c4ae89191112 0xafc3f2807d00fe 0x1b440cc80d909f2 0x23ec04f83ab0e2e) (w 0x46c14b8039057a 0x606d88550052 0x1454464835512ed 0x31606d885501c2))) (q (q (w 0x97435085650b09 0x29fc07385110a16 0x4cc1b388c912ee 0x44bc80c5101a) (w 0x1c743688a110332 0x222404f83ab0e2e 0xa5c014895d1232 0xae479a82bd11f6)) (q (w 0x1f9403e807f0566 0x215408d8039057e 0x1c7c19d400181b6 0x44bc81e50eda) (w 0x39542178f808003 0x21542bc802912be 0x25c4310896b01b6 0xe944cf409f8002)))) (q (q (q (w 0xfdc3f289310562 0x27c4e3847107ca 0x36c42a80290072 0x25c4310896b0236) (w 0xe94579409f8002 0x1f9449887c30562 0x11c42bd89b905f2 0x119c316846908da)) (q (w 0x2154014895d1232 0x25e427c811b01b6 0x25ac01c809f00d2 0x31600089710c42) (w 0x21540148fd51435 0x316062897901b6 0x232470283611da1 0x39141d280f1049a))) (q (q (w 0x31406c8e611262 0x27c27c806912ee 0x44b8862112d6 0x21542bc80391236) (w 0x96442a400181b6 0x3452000c00101b6 0x1d845a0406987de 0x27e36a86d1149e)) (q (w 0x3165b08c7f0b1d 0x257c06283f70f21 0x24c4000894f1236 0xf7448d8c14818b) (w 0x36e4af8001129e 0x151438c805105a1 0x20c43428153065e 0x107c1f18d3909a6))))) (q (q (q (q (w 0xe242c785930aa6 0x238c014803904f6 0x253c48d895f16ca 0x3cd208dc9790002) (w 0x163c65883651976 0x250408d88fb1e8e 0x253c48d895f16ca 0x46e06d80390002)) (q (w 0x39452683e910a9 0x2ce414a880d03f6 0xa40c38cbb006e 0x25e447180c50072) (w 0x44a7806f1192 0xcfc5b44133865e 0x325c380880d01ca 0x54c01b8e0500a2))) (q (q (w 0x3cd41cb830b1062 0x373c15782b50702 0x4cc1db83b320be 0xa413d858f0aa6) (w 0x25dc47180c50072 0x253c1cf89790236 0x4ce03788c90002 0x133402886d307d5)) (q (w 0x382c0a9817987c6 0x3cd41cb88311da6 0x373c15782b50702 0xe413d83b70766) (w 0x246c4af839f0052 0x5e20f2c001129e 0x20c47698e0b071e 0xe413d891b12be)))) (q (q (q (w 0x44a789790052 0x3c8c4be872e82f3 0x253c48d895f02f2 0xc1c6e782bb0002) (w 0x37a479a8b81060a 0x25e401c8029006e 0x238c0f28ad3073e 0x257c0998bb70236)) (q (w 0x44a7891b01b6 0x2504471818700de 0x4ce551803881b7 0x215414a90430345) (w 0x1c5c3688a41139a 0x4cc464858d0672 0x23ec4a08187006e 0x253c014897901b6))) (q (q (w 0x238c06280390002 0xbca014c11b12ee 0x153c12d805d0876 0x342c38b8a2117b2) (w 0xe615e82e0806f 0x253a014c0290621 0x1cba062c0010b22 0x314000894f12be)) (q (w 0x3142408028818b 0x262a000c001129e 0x318436c855318da 0x23bc0eb815d0e9e) (w 0x23b43fc85091082 0xd5460588fd0002 0x2c414982351e02 0x21a468680b701f2)))))) (q (q (q (q (q (w 0x2a8c126824f1f22 0x233c10888f511d6 0x3ba453080d900de 0x146e182e88053) (w 0xdd2014c0290006 0x2e472480b19802 0xa4108806f05ce 0x402c17440b9823e)) (q (w 0x8440ca80b919c2 0x2c205cc675023e 0x2dd46ba8db105fa 0x19d405c884119ca) (w 0x1bc014821111d6 0x37ac6ee40b1823e 0x8441738e4906be 0x1bc05888fd0052))) (q (q (w 0x2c45ba82e88163 0x126c65a40b18422 0xb9c8268aa28173 0x2264803802911ea) (w 0x84447581df00de 0x2c43fc83f10052 0x2264541806f1132 0xf3467040b180de)) (q (w 0x2a8c127904d05ce 0x84403788f5200e 0x22640588a830052 0x434434402980de) (w 0xe6a058c06f022a 0xa45d740c59f62 0x1c4a06dc6290c46 0x2d82086c17502e6)))) (q (q (q (w 0x5ac40387fd10ba 0x46e28c88070ffa 0x158c441815318a5 0x46c50341338712) (w 0x1884852880882e7 0x202c00181758ffa 0x6920bcc11b02e6 0x3f7a0c3c17910b6)) (q (w 0x336481f41d782e6 0x13d427880bf0fe2 0x5e442d81d70542 0x5e60b981870236) (w 0x165c40082dd1969 0x33341fe84970fea 0x5d440482a117da 0x202c08d86210c46))) (q (q (w 0x40bc87ed02e6 0x3274684411b8fee 0x188440541738712 0x1c1c3568b0282eb) (w 0xafc79c418785ba 0x2b444e487f083af 0x202c40484850c72 0x7963f986230c4a)) (q (w 0xa6a0ffcf610529 0x2dc3f88249805e 0x79444381a10346 0x59c0b281dc83cb) (w 0x15542ab8a6e84b3 0xe7c0f2908e84bb 0x7962e0880320c2 0x221c5f98d910fe1))))) (q (q (q (q (w 0x270403a8bb08537 0x9f41bc42d188f2 0x3bfa13ec2dd1b42 0x18e440542e3a0fa) (w 0x2e543f942f38c46 0x1fc40d0806305e6 0x1fe48348d8b17e6 0x2312179c80303ca)) (q (w 0x39475842f78c4a 0x38408d42f99006 0xc4624b8ba885fb 0x2df218ac48100d5) (w 0x66219dc3c5078e 0x3de42e6435b986e 0x275c0b681a086eb 0xe6e1dc8be2871f))) (q (q (w 0xeda17ec2fd1e25 0xf842bb43a59bda 0xee636e8c9907be 0x203c4a8892b0fcd) (w 0x258c0d381ad0352 0x3e4a1e6c833123e 0x2ac7de43df8a46 0xa821f0c845196e)) (q (w 0xd2c2eb43e99ec6 0x1fe21f5c1951dca 0x396474f43fd83ca 0x11b658a8dda885f) (w 0x23da260c2bb19f1 0x20fa266c7e1036a 0x134e420885913da 0x23e2286cdad0541)))) (q (q (q (w 0x114c79143038606 0xc1e18383050326 0x15163e581b10f8d 0x15140e381b50fd9) (w 0x1636012882e8a8b 0x16ae0ae838906f5 0x88c16e833120fd 0x177e1598eba8b9f)) (q (w 0xea2302cff10fa9 0x273c470460f84aa 0x185615e889e8c23 0x1eba31ec33914e9) (w 0x1a240d146659f76 0x19ae47a89bc8cd3 0x221c0a48fad103d 0xb7433580d90342))) (q (q (w 0x2dd40fd88cf11fe 0x3542334c0010cd2 0x28240bc466b8006 0x28f4754858282f3) (w 0x1c5c5208ef88cdb 0x24dc28089428d37 0x351405285848d43 0x254447e88330ab6)) (q (w 0x2964728961111a 0x20ca2adca6518c5 0x792359c9511f6a 0x2fcc76146b98396) (w 0x1b0e37d8b988d7b 0x196c38989fd0d1d 0x41f46ae83b48d97 0x24a36fc1cb116a))))))) (q (q (q (q (q (q (w 0x221c71a46e38306 0x2540388e348ddb 0x276c12f46ef833a 0x1be671a81a28de7) (w 0x355a37dc6a9170d 0x25a384c3b71982 0xd8c6b18e6700ee 0x1fd40e187d10e12)) (q (w 0x206c37d88bf037e 0x22fc0e187d108f2 0x1c2203bc81b0df6 0x3d6237dc2c11ac6) (w 0x121446347098c46 0xed46b182690e12 0x68a392c6fb076e 0xed46b182730262))) (q (q (w 0x9ce37d8725076e 0x1fd40df8cd1117d 0x22fa139c81b04e6 0x6ec0e187f51f52) (w 0x22e446182730fa2 0x1f4203bc0771036 0x6a43fa88bf1f7a 0x1dc41e81a7035a)) (q (w 0x1de40d88b91186 0x15ce1dc82738ae6 0x1bee73282af1aa9 0x281c0318709118d) (w 0x2aa41b18d630df6 0x230c4be8dd10092 0x38d470480fd1172 0x1f440dd87f50346)))) (q (q (q (w 0x1dc13981a10ae6 0x1aa42c940779036 0x1f4203bc27300ee 0x206c13981a91f26) (w 0x1de3548077107a 0x22fc0e086dd0fa1 0x206c03b88b5038a 0x4ac2ca40779186)) (q (w 0x354c733412b976e 0x4f471a8f85116a 0x3e1445a427380ee 0x3440be8e670dde) (w 0x1d4038812b04e6 0x22e446180950132 0x3cfc7c2412b80ee 0x32c1d78861116a))) (q (q (w 0x1dc038818302fa 0x3e141db88b48307 0x1c40c1813d1c6a 0x3842047c08f00ee) (w 0x114c0478bb7205a 0x23e03b88b91186 0x38d20c1c3971ccd 0x60c45a8f85053e)) (q (w 0x51c09e897d02fe 0x51e03b88b91186 0x3e140bfc6f30341 0x51c0688e67116a) (w 0x4ac04780931ab2 0x23e03b88b91186 0x399c6ae85810325 0x22e4461836306d2))))) (q (q (q (q (w 0x4ae09c813500ee 0x15020a3c1a31f09 0x26c0c98235060a 0x3f34708856f06e2) (w 0xf7403b88b91186 0x23c09c8135028e 0x2edc0a3409b916a 0x22e4461809b0273)) (q (w 0x26e45a808f026a 0x22d404d80750271 0x4d403b88b91186 0x1cc095409b811e) (w 0x23c03b809b1ac6 0x5f479f88608137 0x26c71a813f0196 0x3e12095c07700e2))) (q (q (w 0x358c45a812b1ab2 0x1dc45c88c300e6 0x8d4049412b811e 0xdc40c983050a82) (w 0x22e44618fcd0ada 0x1bb47c2413580ee 0x1dc1cf81350273 0x4d6047812f0256)) (q (w 0xd8c0bece670125 0x25470881388307 0x230c0c188b5026a 0x4ac04780771172) (w 0x2547088146811f 0x34c09588b91186 0x1dc04d808f027e 0x4d40be88b4826b)))) (q (q (q (w 0x26c095808f143e 0x1dc45c8d58811f 0x97c0d0409b9186 0x1dc6ae88b51f0a) (w 0x26c0478045007a 0x4b47b68e348257 0xf403b825f033a 0xeca096c12b011e)) (q (w 0x4b47c288b50262 0x4c6047812b0136 0x1aa40a0888b1ac5 0x26c0968f85116a) (w 0xeba098c0770262 0x1dc06881371cce 0x4b47c288b50262 0x23e047809b0256))) (q (q (w 0x221c11b8e350279 0x35744868e691a7e 0x26e04780770766 0xe640c9826f0769) (w 0x26e03b809b1ac6 0x22d40e6805b117d 0x1f4445c88c30136 0x1bb409f409b811e)) (q (w 0x34e42998a010846 0x22d47aa81cd117e 0x1f4403b88b91186 0x34fa095c09b011e) (w 0x354c54e85411cca 0xf6424a412d80ee 0x230c6dc812d089e 0x26c04780771172)))))) (q (q (q (q (q (w 0x15bc5de412b8256 0x6dc443883c825b 0x26c095812d117e 0x1f4446188b900ee) (w 0x6dc41e86f9011e 0x26c095812d117e 0x1f4403b88b91186 0x5ac2c8409b811e)) (q (w 0x26c06988c31172 0x230c0b5812d00ee 0x1dc04d80d31172 0x6dc0bf883c8137) (w 0x23c3e8809b117e 0x230c2c4408f80ee 0x26e35480771172 0x18844628b3d1a91))) (q (q (w 0x399c36f8b851aba 0x72c45a81c90fa2 0x23c3fa809b117e 0x3f1c463412b80ee) (w 0xedc6ae823d0256 0x1f4473386df170a 0x22fc0e581c9116a 0x23c3fa80770136)) (q (w 0x22d41cb83b48257 0x23c3fa80770396 0x3e543e8412d8256 0x1aa45c088b5038e) (w 0x22e4461812d117e 0x4ac04787f500ee 0x22fc3548f94825b 0x230c0e381cb0fa2)))) (q (q (q (w 0x23c3fa80771172 0x1f446f38d568263 0x22d404d88bf0392 0x1fd403b812d0262) (w 0x1de09581ef011e 0x39b2047ce6b0b1d 0x23c69c856f08f6 0x22e44618dba811f)) (q (w 0x1a3a04dccd10d52 0x71446c412b8c5e 0x3c1a096c8cf103a 0x4c60f68c1b0566) (w 0x24da09ac2b30541 0x54c4a141398b72 0xce4619867a828f 0x51e0a3883282fb))) (q (q (w 0x13540a08bc9204d 0xc647b4831682ff 0x6764e88f5c8307 0x242a0f6cecd13bd) (w 0x7be004800f1d4e 0x3212fc0131d11 0x1dca139c36306d2 0x5214fc87b035a)) (q (w 0x21ea1b8c87b036e 0x24346ed444f820a 0x12566ec88d888a7 0x35ca248c4910541) (w 0x72c84945338216 0x150474788f08a83 0xf1c714454187fa 0x15be834884a8adb))))) (q (q (q (q (w 0x15ce049823b076d 0x1c8a2c0c5330345 0x1f4a2dcd0710386 0x228a317c81d0386) (w 0x24da36ec49b1512 0x20b236fc827035a 0x1bb64a588f7038a 0x21aa377ce5d137d)) (q (w 0xd9c6ea46f38cb6 0x3684575903c8df3 0x1c263cc90a88df7 0x21a232ec65d10d1) (w 0x1c9600a887b039a 0x20ba355c6ab0f3d 0x4f239ac8e11a8a 0xf6402440418082))) (q (q (w 0x340688e6f0316 0x2fda0c5c0610496 0x13e435488a305ba 0x12a62548fb487b3) (w 0x40346078309088d 0xbe2184c2b90566 0xbe63a68a110b06 0x254239dc49b0745)) (q (w 0x1bcc401473d9bf6 0x93c03282708ea3 0x1c36386875796ea 0x1d9e4ed89d710ca) (w 0x1a141c08b370d51 0x20ca3b4c36d0766 0x1da4465897b1176 0x2b2c3d28c028ed3)))) (q (q (q (w 0x13e40e185828edf 0x1e9434287db126e 0x250c41383630982 0x28443b78a8f20ca) (w 0x24343b487110eb2 0xecc1868a348ed3 0xd8c1b68eac8edf 0x1da648687690ede)) (q (w 0x224c391853520c9 0x5b23b7c3631ac6 0x109c05b87578eae 0x417c1d98a350616) (w 0x5243b4876f076e 0x2de150890d13b6 0x2dc0b38f6f1c81 0x2bc150876713b6))) (q (q (w 0x59c0b28e40816f 0x3a845aa88fe8ecf 0x1dbe2b18a8e8ed3 0x1c7c3b9c7b902e5) (w 0x31743ad8a211daa 0x259a3bec5630ede 0x27ec4ad47818712 0x1e0e2d485a70c42)) (q (w 0x7d40fb81f11e66 0x3a0424982ce8f17 0x169c0fa81f10c82 0x27fc150905d0b52) (w 0xb3e2d385a50f16 0x57454082dd0001 0x3c449d88dd0f02 0x7c40fb81f510e6))))))))) (q (q (q (q (q (q (q (q (w 0x7dc0f88ddd1a62 0x7ec16788c303ea 0x1e2e2d285a70b9a 0x7dc1978ac52055) (w 0x255a3ccc1f503e2 0x255a3c5c7830f16 0x169c2d287830b9a 0x5243c08a7c8f07)) (q (w 0x1e6400081a111ba 0x230c0fa81f71bba 0x1e0c0fd878b109e 0x3682167c1f1059e) (w 0x2f9449d47819482 0xa5c15f87df039a 0x169c3208e8108ce 0xb3c4a48ddd0b52))) (q (q (w 0x7dc0fa81f11126 0x369c740478391ba 0x169c0fa81f10c82 0x18c22d4c7830b52) (w 0x14c23c1c3390a02 0x454256478b822a 0x16a46e4895a8f33 0x1e8e0fa81f703e2)) (q (w 0x16a62d48fd312b5 0x20ac42787670349 0x3f2c33280d901e2 0x15646d188730936) (w 0x27fc46182dd1276 0x7ec01983e50b52 0x169c2d285cd0b96 0x224c46e82cf1292)))) (q (q (q (w 0x16b40fb81f503e2 0x392a019c0010f46 0x16940fb82a119be 0x1bc2d381f503e2) (w 0x414401942cf8066 0x201c05b81a48b53 0x36407880e5109e 0x7ec1f2849b1f96)) (q (w 0x34c42e685cb10e6 0x256c310893b12ae 0x1694167827b0b52 0x7c40fb81f50b4e) (w 0x1bc461800105ba 0x21ea019c8dd0066 0x2ec25741f19d4e 0x138452a867e83eb))) (q (q (w 0xb3e511858483ef 0x139c67984330ebd 0x13ac23281f50176 0x5743a944af83ea) (w 0x1894219876a89c3 0xf244c686728b4b 0x12bc2738cf308ca 0x1386270898a895f)) (q (w 0x12bc15084331af9 0x139c67984650792 0x188c2d844af8176 0x118c6be84850542) (w 0x2ec2738cf30792 0x164c81145a7895e 0x2dcc1a7905a8b53 0x11fc5ea82a10992))))) (q (q (q (q (w 0xa5424189c3090a 0x139c67983c908c6 0x169c03284af0642 0x169c033803308ca) (w 0x2c747f9406788ca 0xf242738cf300ce 0x3c2c15040678176 0x19e03381f48643)) (q (w 0x11fe49b84e111b1 0x23e2257c78f1d91 0x13ac0fa45a78372 0x25ea033c0670b9b) (w 0x3a84467419b8336 0x188449e46738ed2 0x10b41674753927e 0xc457f846508ce))) (q (q (w 0x352a3b3c559059f 0x339c50d4769857a 0xcdc523478f88fe 0x20f442c87ed107e) (w 0x3584565878f1082 0x125c06c816f0ed2 0x10b408b800317c6 0x388416747698176)) (q (w 0x2caa167c84b1092 0xb3c7fc8fc50ece 0x119c56787690542 0x45c5f18add08ca) (w 0xf7405d8067092e 0x465984c70996 0x1da60fa84e709d6 0x28bc432855917dd)))) (q (q (q (w 0x21da3c7cb1d10f6 0x1d7a3c7c78f163a 0x1d7a3c7c78f163a 0x1e3c58e837186e2) (w 0x2ec06c8769020a 0x21923b4c1f509d6 0x21dc51785591712 0x364082875f10f6)) (q (w 0x1e3e0fa80bb092e 0x2d4431084e1127d 0x1d9c4a547a381b2 0x12143d1893d12de) (w 0x1194216876915ba 0x1e3c08b82cf09d6 0x125c0fa80bb00ce 0x13843b388e68f47))) (q (q (w 0x1d9e06c847f01b2 0x1d9c49f86231619 0xb3c3d18d950c0e 0x2b742428ceb092e) (w 0x45c232842d0ed2 0x13ac05d80670f1e 0xe0471842cf83ea 0x5a40ae82dd16ce)) (q (w 0xa7c517855910ca 0x4143af887b10ee 0xb3c03b84cb092e 0x139c2758cb3098e) (w 0x2ec03381f50002 0xa546ca8980853f 0x1fda167c6030c12 0x2002265c83f0366)))))) (q (q (q (q (q (w 0x1192273c8490366 0x45c56e8485059e 0x19c05d8769053e 0x2c740fa84eb19d6) (w 0x239a033c1f509d6 0x22ca14fc94509c2 0x3652167c8bd09c2 0x12040ff89810c06)) (q (w 0x13ac675846308ca 0x5aa033c06703ea 0xf2402d8593098e 0x13ac58e41ff8066) (w 0x24da033c1f500ce 0x3f8415044c78dc2 0x1d9e2d282a089d7 0x4443c68e410641))) (q (q (w 0xf2421984ab03ea 0x1192033c0670176 0x128a033c0670b9a 0xaec14980930462) (w 0xcc125827300c2 0x184486818a80c3 0x353c031824b04e6 0x19c001806f187e)) (q (w 0x186019800f011e 0xcc274851d1dd9 0x367a030c0610177 0x9bc16081930586) (w 0xecc1da812f04e6 0xb244c0418b8066 0xe64139800d076e 0x3c0478d530316)))) (q (q (q (w 0x19c61f811700c2 0xcc0378003023a 0x45c03087668317 0x4740338c3f0316) (w 0x47405d806f0006 0x1860378003022e 0x2f2a08ec237076d 0xda450b418b8066)) (q (w 0xcc1a58dd683eb 0x19fc32d819a8463 0xcc1f1424b8cf6 0xf8e019899c8793) (w 0x2cd2251c0331541 0xcc5a644ab8066 0x5ae019816a89d3 0x2d822e6c03313b9))) (q (q (w 0xcc4dd47678066 0x1e360198eec8ed3 0x2d923c7c03317f1 0xcc5db47a38066) (w 0x4601980108f8f 0x1a006c0330019 0xcc67840078066 0x1f960198cd28fbf)) (q (w 0x33da3f9c03312f9 0xcc69d48078066 0x20660198c5a901b 0x374a412c0331379) (w 0xcc41d482b8066 0x1f3e01987ce9063 0x3a9241dc0331bad 0xcc5ad484f8066))))) (q (q (q (q (w 0x21860198a9290b7 0x3c02435c0331ab1 0xcc4d448738066 0x193e019864e9107) (w 0x2492444c0331265 0xcc76048998066 0x22960198d38913f 0x26fa456c03314b5)) (q (w 0xcc7e148bb8066 0xd5e01983569187 0x39b220cc0330831 0xcc74d48d58066) (w 0x238e0198be091bb 0x270a476c0332099 0xcc61e48f58066 0x24660198eca91f7))) (q (q (w 0x2692228c03308a1 0xcc683491b8066 0x24c60198c88924b 0x3f3244ec0331139) (w 0xcc49549338066 0x12ce01984b29257 0x33fa397c0330e5d 0xcc223493b8066)) (q (w 0x14f6019853c888f 0x16a4a0c0332135 0xcc1f0405b8066 0x252601989a087c3) (w 0x2ef24a7c03315b1 0xcc04749578066 0x16260198588811f 0x97a4adc0331a65)))) (q (q (q (w 0xcc139425f8066 0x1bbe01986ee84e7 0x89a019c0330611 0x4264094422781ca) (w 0x2162184c43d024e 0x25763f6800108ae 0x210426983890255 0x4ae41f87bf0e36)) (q (w 0x1bc02d86a512b9 0x196c42284db0256 0x23c423412b90a6 0x158c82488130256) (w 0x4ae4248553108a 0x134e4208e470751 0x1fb442386a5180d 0xd2c6a98452908f))) (q (q (w 0x2404078848a88a7 0xf041e18d4092bb 0x30fc0338e6092bf 0x112c4b3c7df12c7) (w 0x24346a982308897 0xafc0354231857a 0x25c668488d092d7 0xaf430a8d231185)) (q (w 0xf041e18b268c2b 0xf041df90ae92ef 0x25f6144837e92f3 0x1f942c784f91b25) (w 0x15242a985591212 0x1d343ac8921120a 0xeec1df89770f3e 0x152646880010782))))))) (q (q (q (q (q (q (w 0x73e1e083bf039d 0x25e42a88d1d1085 0x24424c6c3c1077e 0x14844b1498f8c4a) (w 0xf041de85f0932b 0x2454311889a8be3 0x24424cec5491337 0x15262a489150c42)) (q (w 0x23443cf89770001 0xa44138829492ef 0x267e4ce824f0866 0x210c06c81110915) (w 0xf0c4828cb5131a 0x1c524c6c27b0782 0x234416e898d133e 0x25dc3ac874d133a))) (q (q (w 0x5242a88904931b 0x210c06c899d834a 0xf041df895d0916 0x25764bb87590e9a) (w 0x234442181b31a49 0x42c3fd89051212 0x2d4c41280bb1132 0x25744b189770dae)) (q (w 0x1e443b345498a92 0x15262a4898c8f23 0x25e42a8886d1085 0x244cc3c1077e) (w 0x29947e845498a92 0x1e6401d495d8be2 0x5ce841817292ef 0x3a1c4438c8b0e29)))) (q (q (q (w 0x20924bcc549116e 0x152445b898d8226 0x27ac4ae891c933f 0x188c48a89210ad2) (w 0x1bc47481c51136 0x3a624aec549116e 0x25745308aa31652 0x20841dd899f1202)) (q (w 0x24242a488b712f2 0x226c7f081a292bb 0x26862a488b70c4a 0x24444ae83951241) (w 0x23a44bc88211342 0xe562a488b700de 0xd846bc900d1335 0x13e4281891d0ff6))) (q (q (w 0x122c26f85f101b2 0x22dc1e083bd1202 0x26721dec99f0a92 0x2444312889b1fc2) (w 0x1e7c3a68759077a 0xefc1ca82d50cae 0x152445b83c10786 0x25c21cac9090002)) (q (w 0x196c38f891d152e 0x32843ad84f90cb2 0x24842ac81cf1842 0x41e083c3077e) (w 0x23a41ca88430372 0x152445b890900de 0xcbc6bc41cf920a 0x2c742ea90a10cfe))))) (q (q (q (q (w 0xfdc4b18da509f2 0xeaa1cac2111b2a 0x1e321dec71f15ae 0x14661fb89630a32) (w 0x20842a98b8d1281 0x248432d8ddf1942 0xf041e183bf120a 0x227448e84810002)) (q (w 0x24540e788d10776 0x226c4c7889b0c46 0x1e7c3ac8898877f 0x2484482800112be) (w 0x3fa22f8c91d11a2 0x1e74245865701b2 0xfdc44c8755149e 0x22dc1e083c309a2))) (q (q (w 0x243c1df80010a92 0x24141df8549116e 0x3b9c71c448b91a2 0x18241aa87150c82) (w 0x118445684330bfa 0xb5448a84811ec6 0x1d543ce86570c42 0xf0c1dd81191132)) (q (w 0x17c41df81cf0782 0x24444688549116e 0x73e48280010916 0xf141f784310791) (w 0x3a1c6458ca68777 0x17ac1af8ef0877f 0xf0e63981988783 0x28ba245c66f0791)))) (q (q (q (w 0x2b722a4c1110216 0x9a443945eb890a 0xec46d7909484d3 0x188449e8e4f1186) (w 0xd6c76f815d140a 0x1c565d381988be3 0x1fe43ea81af1081 0x34643fe47fb8a8a)) (q (w 0x4c0f74821908a 0x23ac0e687d683df 0x26c469e48439216 0x1c560ae87149133) (w 0x3e7244dc5591205 0x2e843b348b7839a 0x25cc71588e091a3 0x23a64ba88f9118e))) (q (q (w 0x24064788dfd11dd 0x191a481c0d91049 0x15fc49642b38566 0x2144027882c8aff) (w 0x252c4b789551102 0x140c2c34905839e 0x30e2b480c29213 0x502488cf031c91)) (q (w 0x32c2918ed70476 0x245613d8b7e8477 0xea41d382230f29 0x291a111c71f0d5a) (w 0x1e5619b80e10362 0x14f61d9890d0a79 0x40ea48ec2431a9d 0x14f629e836906c6)))))) (q (q (q (q (q (w 0x193a34dc69b0f79 0x2854684464f9536 0x237484e49218ab2 0x1cba4a0c80b125b) (w 0x255602d85890fe6 0x193a4aec38912e9 0x318a2d8c00b0b62 0xbec1f389730a0a)) (q (w 0x336c34a80bd14de 0x154c2ae855f00ae 0x286407780cb069a 0x1d644c58303151e) (w 0x27427b86d70e9a 0xcb44b48959110a 0x214c76f90090542 0xe24000893f13ae))) (q (q (w 0x73c03788f911c2 0x75217dc5b1125e 0xd141a087170c1e 0x138440586d100ba) (w 0x3e40cc87150786 0x24bc24d82fb01b2 0x402400089590b62 0x275c4298edf0712)) (q (w 0x24fc03788f911c2 0x4c43542fb92ea 0x6c4405909d0607 0x23e44eb885305f6) (w 0x1e6c6cd42fb80de 0x1fc03e8b088683 0x24fc4428edf1432 0x126c6e28749150a)))) (q (q (q (w 0x148c3e3892f086a 0x24fc04e801309f2 0xbec46389d710a6 0xc0e18187e30002) (w 0xc0e18180130b11 0x25ca1a2c013011d 0x4c4ba86f310c2 0xc0c40582fb118e)) (q (w 0x41a2892f0936 0x33c6b043e7927e 0x324423a816b0292 0x228c3a786d90b22) (w 0x24bc1f3858f09f2 0x2c00987e3068a 0xbf44058001127e 0x231c4eb88530606))) (q (q (w 0x106464c40cf85f6 0x33c7c980cf0906 0x238476f8c74819f 0x1b6436380a085f7) (w 0x228c3a7807d0e3e 0x31c447040a1839e 0x289c417893f12ea 0x6643698a67150a)) (q (w 0x275c42980cf1fee 0x148c36e892e8607 0x25d42b18f9309f2 0xc0c29681a90fc6) (w 0x33c7fb882f127e 0x25ca181c9d710a6 0xb7429a86650622 0x24fc4ba88e10ac6))))) (q (q (q (q (w 0x20bc078892f01b2 0x275c4298303019e 0xc0c2d888c68607 0x202c31989728623) (w 0x28ac07186591d9e 0xc44497849b18ce 0x20bc49f89750ac6 0x23e480188531fee)) (q (w 0x33c18188c700de 0x16fc11340cf93ae 0x6e4804406d80da 0xc460e7869e8607) (w 0xf3a1a2c1cf0e4d 0x73c39543cf839e 0x11d60e78a6e87cf 0x1b9227bc1cf0e59))) (q (q (w 0x73c34a45b1839e 0x183e0e786988b7f 0x29aa319c1cf1a69 0x73c693464f839e) (w 0x1a660e78dc08d2b 0x320234fc1cf0f99 0x73c2b246e5839e 0x13e0e7804e8acb)) (q (w 0x3dfa393c1cf14fd 0x73c596472b839e 0x1f360e78c828e5b 0x57a41cc1cf1071) (w 0x73c25a415f839e 0x24be0e78bdc896b 0x492043c1cf010d 0x73c12e4125839e)))) (q (q (q (w 0x1b2e0e786ca84bb 0x1e320e7c1cf0611 0xc264b183f70a36 0x175a06dc06f01b5) (w 0x654673451b832a 0x2e00580608baf 0x1ae2030c51b0add 0x65410a451b8af2)) (q (w 0xefe03783be842b 0x253a183c1f3060d 0x1bc358456f8902 0x1ae6037877a8d63) (w 0xbe23bdc06f1419 0x6bc05042f989b6 0x253e06d88f88143 0xb5e4ef82d70c7d))) (q (q (w 0x37cc31f892b198d 0x3c45288bfe9257 0x25c62b48ae692bf 0x231c45f8edd0fa1) (w 0xb7c2df847492f3 0x38fa16fc31915f2 0x534779498f8422 0x53641a89451596)) (q (w 0xd9447f81cb0755 0x385c3a788930e3e 0x25147c18c63065e 0x201c00084cf1022) (w 0x22744a9824109f2 0xf241f28bb3052e 0x224a4cdc92307de 0x266c607852f0cde)))))))) (q (q (q (q (q (q (w 0x90449183ef0792 0x172c2fd845e8a5f 0x25d45458c430a5e 0x1cbc2c8445f8b5a) (w 0x16ac400452f9522 0x1ecc32245cb9022 0x46467e88e5077a 0x2bc10787f711ce)) (q (w 0x20043228926877b 0x2bc06c898b1286 0x215c32288588bf7 0x46405785fb0fda) (w 0x1c5c38d86d11322 0xa4c14b83bd0756 0x14c408781150206 0xd2440045fb841e))) (q (q (w 0x90c1c487151286 0xd244bd471581b2 0x46484087151022 0x40c14a83bd0bf6) (w 0x83c298810f022a 0x454002800305d2 0x278c3fd41158a62 0xc4087806f022a)) (q (w 0x43e00085310206 0x4560b389db0ee1 0x374057880b15be 0x16fc429809d01d6) (w 0x18441c1869d0e4e 0xe7c442895911c2 0xde402c837a813b 0x2534435880a80b3)))) (q (q (q (w 0x400c84e81b90362 0x37647c8853122e 0x514065803d0ee1 0x3efc1d4420f8282) (w 0xcdc07082fa85d3 0x17ee41280ae877b 0xbec52b871581b2 0xbee76f88e105ba)) (q (w 0x2382435c05503a9 0x129c3b8495d92ba 0x12ec27883c9009a 0x14a470084ad010e) (w 0x7405780d901ce 0x1c4436b8bff0332 0x221448b895d166e 0xef44058edf11c2))) (q (q (w 0xc4c6ce808904f6 0xe9c15187e3073e 0xa14150870b0e2e 0x3b7c47082e9166e) (w 0xa8e03e87268113 0xcc4044869d055a 0x6641d38285066a 0x1c4438586d70e2e)) (q (w 0x22144ac8b3705d2 0x1f8a044cedf11c2 0x14a4026807d041e 0x66405780d90e4e) (w 0x21aa026c88517fe 0xdfc2ee89590c4a 0x1343698a270f36 0xcd46ce83390d3a))))) (q (q (q (q (w 0xc4c4428959065e 0xef44058edf05ba 0xe7c30883850706 0x13647080890712) (w 0x83e1c68bd10d25 0x103c00c85570969 0x4a409385830b0e 0x14c38286c51422)) (q (w 0x3840d98319179a 0x640ad81ce8633 0x4a40cc85830b0e 0x6cc36286d71422) (w 0x19345e2401981c2 0xf3c172815b0aae 0x1adc35d86f70b7e 0x6c05184c30192))) (q (q (w 0x6cc09481270826 0xb7c41c401b85de 0x56c00f8557081a 0x1db40cc85830b0e) (w 0x6c36086c70da2 0x2bec33f831b05de 0xc6400c87b10e0a 0x6628a81b301c2)) (q (w 0x6e3f081c91011 0x2d4051cb811075 0x192411e8372816b 0x1a72064c3b71702) (w 0xaf406441278b7e 0x4a65c083fc8193 0x221c0e7ce711c81 0x47c79082df93ae)))) (q (q (q (w 0x275c5ab81ce85cb 0xb7c0e581bf103e 0xaec7bb41bf85ca 0x14ac0d141cf8526) (w 0xa544eb88871c82 0x72c0df81cf1e42 0x9ac05141bf823e 0xaec08f82130412)) (q (w 0x2e046c280c88147 0x3e943108853090a 0x1bc15d8cfb0146 0x15e40df902317c6) (w 0x376a051c1b3023e 0x410435f861916be 0x2f8c4298fa5059a 0x1894311811f2046))) (q (q (w 0x1afc1b940c98542 0x111a0dfc06f023e 0x33045c081bf06d6 0x1b720dfc2cd153a) (w 0x116410c8001202e 0x3640888149127e 0x221c0d181a10ee2 0x188c08f81bf13ae)) (q (w 0x25a0dfc06f0542 0x32e40d084850302 0x6fe0df8981059a 0x12ec04b8cdd00f5) (w 0x12141668cb90c72 0x188c08f81bf2112 0x6cc05180c90542 0x2724434407b8af2)))))) (q (q (q (q (w 0x23dc242863915a2 0x47c03d854111f2 0xa8431286230396 0x15e40d980a30192) (w 0x140c84386dc80f7 0x364210814908b2 0x7240d181a10fb6 0x15e4563888700de)) (q (w 0x1ec000811f1e42 0x15e40d980a30192 0xe04384849480f7 0x203c84388111002) (w 0x41648e0d076a 0x340c54e84590022 0x15e43f8880b1b22 0x221c037807700f6))) (q (q (w 0x1c243ba40a38c46 0x3261da8cf90702 0x17fc8548c2b1145 0x32416484471d5a) (w 0x219443b8a2f0ab2 0x2a742bc819f01b2 0x188c3b880011aa6 0x1bc0f08d971f72)) (q (w 0x18944438f6f0ed6 0x42a4756411f8542 0x1d54164879d088e 0x126c2ac854d0192) (w 0x5245188877145e 0x354c0008fb9023e 0x1dc40f08a9d1b2e 0x1dc0518f6f0ed6)))) (q (q (w 0x1894311888700de 0x403471b40a38542 0x2e9436e832f09f2 0x40a49087092a) (w 0x68440080d908b2 0x68c088880b1012 0x188c31280a313b6 0x1dc03d85790542)) (w 0xa380de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(3,98967590600839),(5,869281600038428811),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,164713282907300581937537245383196120678425),(13,8486186900221437157409),(18,9150287690829002579996),(20,127005874454574),(22,569517707961641409315949715604),(25,9187564043225642967215),(27,170159794518617228824233075964402372706330),(28,1085481872359080111),(29,1035928528602734689),(31,936859233143586951),(32,6789163011584847675527),(33,7969898747490334834823),(38,594245979606659890366843715615),(39,309515236545769524621889232925),(40,69287875487295499042946359508211023889),(44,1414163272303001611),(45,123709823664281),(48,1008893188419813409),(51,1728663),(52,132506654949577),(53,1085491219214647472),(54,103374595103368679958962201),(55,1581239),(59,12214255649),(61,6509830169),(67,1697253587065287819270),(68,594245979606659892016111157279),(69,703177749821777115434740563985),(71,123709488119965),(77,123707273224246),(78,39879111664373728429390281215785910278),(79,10588867995857487921174),(80,1282428976984032725543442498211747406125645841),(81,58337090979502170682695713),(82,5030592236877409381637259459690528),(85,1013431425616298014),(86,2028471242300489109506482273075206),(87,1753174),(88,968374535333167168),(89,990895282651816076),(90,8892371081156611137708),(91,4340913555049092816095369543704622),(92,284755831075917288663247339551),(93,119311441272983),(96,123705729622155),(97,309521584070576445756839034909),(98,9187564043224032452788),(103,1080987615492989040),(106,1288115257482666006),(107,995394484165582994),(109,12281847872),(110,1080969474289303585),(111,14362001441),(122,118477903405421912725274630),(134,114852565094406978030247963),(135,123707340480647),(138,72541415948643554036957296),(140,16711606407),(141,123709487775768),(142,106115221495945),(144,19109518646423085496001461745950605337),(146,3166841946426044148029137236295895989476368410),(147,247603725516224686323537100806),(148,8264956593321657245720),(149,8519206292509740666384859980562462),(150,1008911880116715553),(152,75264524664630714949877933),(153,4888575735318684794046332956573725),(154,132503030833198),(156,1008892084880891931),(157,936832844864520327),(163,1116978477548396571),(166,554644290282125825760641146902),(175,14942272559708702466054),(177,37783101264017565484982304),(180,8117414156034104262802),(181,123709286916290),(185,517287690242628605853346771535619414253600),(186,131951596724248),(188,123709487833112),(190,36574286156377732552253472),(191,547234787217611050929297162374),(193,767611684168065468537604784168),(195,1072109273214080734491128037431),(197,1013428126678753425),(198,123157584338977),(199,1049465169229701254),(205,1117015867252506713),(206,515017816207050917526622363670),(232,80273610948643),(234,30225064158939170161885194),(235,132506721837201),(236,23757373539),(237,873790146729820294),(238,873792345753075846),(239,7158142941151014043782),(240,124804368777350),(242,1008889883777048600),(243,14905419600110310195234),(244,873791246241448070),(245,873797843311214726),(246,1008905832937685025),(247,1008913531800895521),(248,67706930159792552986853409),(250,132504104542361),(251,36573843362474465589395478),(252,107214464712872),(255,123709555368089),(258,10847144907794660253702),(259,130870831952068450076327953),(261,4543789635498434097596882393235481),(262,8892371075658583056529),(263,114859537981668596111482906),(266,100615783194655),(267,819750800968704134),(268,8855401009271242760281),(269,1035927981128999046),(273,71946777714161043026866710741162213408),(274,7870367244415686452791706793541649),(275,11437526309087280939033),(276,2129900615736198756450881027457048),(277,125732122414916735919767560),(280,1085473624813707417),(281,1040456322922242199),(285,68010010214469245141696659),(287,1117016417009008792),(288,1121528813870252205),(291,9187564032778806075537),(292,11745288327),(293,931005871208527255603281461304),(296,95669055742090),(300,7158106903557298151558),(302,14315123814493904920648),(303,7933018772341022417032),(304,33853944681719847845167138),(308,103915929821352),(310,711654507393851420),(312,111062554067111),(313,869296444452053131),(315,1974497),(316,792352958149339777467081490464),(318,6369444173129812637842476311650351),(320,9150553421901131235448),(326,711654513233231905),(333,968361341596401688),(335,4575161866133491146774),(336,1425454),(337,14351814606019314769937),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(345,1085497266528444589),(347,100617059377297),(357,136904768725208),(359,55009150391789777202700310),(360,112710479184017),(363,8892195421527541555231),(365,1117024664487215319),(368,1085481871620833455),(369,75262753524965619140796440),(372,284745856294081232413839851546),(374,9150301219222755262584),(377,67707778701016043375304728),(378,114859759342597481028821024),(379,126456051449903),(380,1062220259160979273055004450848),(381,594281038566320847687898103839),(382,1013393482733314071),(383,940872213031940002235445379123),(384,453134114898949621847144275996),(385,37782510941170765541007391),(387,8117508746471296704656),(388,16711999703),(392,1823976541990764550),(394,132506252230832),(399,136355549864151),(400,1035923581605855366),(401,1035919732711039073),(402,849264650346164774728439889952),(403,69519064258371369843417120),(405,13023964301730452537376),(406,4685689757393953241241532473016346),(413,16175079619),(416,126034796857414182844719159),(418,1787984033285242952),(421,106114617548957),(422,100617461899411),(423,9150620989089882620001),(424,1080990366487117992),(427,1085491218274820249),(428,3579439765654531617179110517549393493321203744),(429,3914940843157395123115444261830678),(439,1121523315305160857),(440,67705675727151245697269793),(442,8560329705972183736494),(443,37783396492999085485949016),(455,10671587466),(458,13872991993153287741561),(461,596754805902741702082668199969),(465,12618009843415447429145),(466,106114684674217),(476,15100772497),(477,127007821750471),(479,100615985537088),(480,1121523313090658473),(481,19647258430245742634549270),(484,116561924391106),(486,1116978477548183583),(492,537320987417808517285672173590),(493,15101141127),(495,123709487784081),(496,8892344040315849678878),(497,977399330331181209),(499,1824012830304206920),(500,1121528812326428718),(501,67706303038051334840655903),(504,100617059246215),(505,36574286205931623916429337),(510,1008911879848075288),(511,1035945575462789254),(522,36573585072016539659739153),(523,1085497268072161446),(524,14832836816),(527,16711819465),(530,1117020816129401000),(531,55616786497414924738887814),(532,8892123369431062618246),(533,65289669010057027776749704),(535,75262753488934623501328414),(544,309514329630138465305336471574),(547,9187564043223227007144),(548,74961887183172657987985472),(549,1121528813870309570),(551,67707778687504694805348448),(552,130306356625602),(553,7121231429258632699934),(554,1035907086716248113),(555,309521584070549423609117614102),(556,14362787926),(557,1704131),(558,136904298914000),(559,75264155603633600939819095),(566,3914950763908924189811467533164577),(569,24832032869),(570,1747451636638908488),(574,136905372827849),(575,67703388042617239539802134),(579,19647258443769736931442730),(580,12987070831177367224352),(581,9187582042779671871669),(582,29319698112917294823981078),(583,123709555286161),(584,1085494517279367214),(586,1008889889078853665),(590,8523229028602338467990),(593,1013426478351188166),(594,846853145309220564801958363154),(596,2332717292293651395036583345496090),(597,1013428127752880278),(598,14429634695),(599,9150666051479267631279),(601,136905372573890),(603,856689871660317657048476237834),(605,1679505),(606,1116992773347090489),(607,132504104665263),(608,1121502421832638609),(610,2535600816706162261670369016897568),(611,106393736952029016475959328),(613,711652310518284321),(614,8486367044206531452959),(616,1040455772025577647),(617,792354167776081625900378226718),(619,309512515282083774287235506198),(620,963853889651286074),(624,27506087995559712257204246),(627,711652310518546465),(628,1013428127350218902),(629,100615985487918),(635,1837523629186318408),(646,11611021358),(652,15503990999),(653,83569393803297),(662,8855148809893817745441),(663,15100510320),(664,100617059221639),(665,8265109706363072757856),(666,37783396492986988307603485),(667,1121523314298642585),(668,8523364152535353409638),(669,132506721984685),(670,594269555984914069065441632368),(671,1035913683047768091),(672,1008911880117485601),(673,16108011567),(674,711652313672458273),(676,968361341193633916),(677,240188176272891670371462545434),(685,13023919280029776404550),(690,15053106169082507141192),(694,15101091985),(695,9187491980133980053698),(697,869291496448336012),(698,12987016787981636984849),(703,8486511197880870289497),(704,1008924524702416992),(708,123709555228829),(709,123709823778905),(710,9150666010240803037212),(716,824254950284402785),(717,7140264899977870736787841149567002),(722,1035939524524425263),(723,8855301908088200896543),(724,7969930294128740073505),(725,94905288935630121780789279),(728,1769969634775760968),(730,569517102945257196904988704902),(732,54408008319310177917214753),(735,1751918947952836614),(736,1008889889078911009),(738,12282224787),(739,284754017687187866718277197846),(741,94906284942713212645924888),(742,968386083359498375),(743,52174531559270023069093006316749070382),(744,1121523314097250473),(747,10469236763),(750,503638508511097501600358499547805483597858),(751,132502896615590),(752,13282160193960348811304),(755,1085494517749522601),(757,132505580740743),(758,869298093518168209),(759,8744801653059095150758),(760,2776769480360502217774230455141569187490816022),(761,9187564044322805768351),(762,1117020816129196200),(763,614090803558139176332473483398),(765,15503376470),(767,74961665921321318558793817),(768,1008911880117420065),(770,9150449851753615007760),(775,1769933346462318598),(778,1121528813870129327),(781,116010826260627),(782,3732416480631746550397719739105311),(783,131957301805228),(787,213862528630830),(791,702640713217032225),(792,36574175444400737622622240),(793,14942272545964605792262),(795,67705454100474793426346016),(796,16174424203),(797,1085497817961980074),(798,309521584070553915114050027549),(799,864778000343892001),(801,6494010602255776055430),(802,113643639274792352479641625),(807,2332729673507802052770283804442656),(810,13651113095329869389874),(814,58034195383254618657792033),(815,14497276099),(818,37782326473739374294351901),(819,69521130730605173451858054),(820,69823399047483876339875895),(821,126456052441227),(822,3549661868815204458824508392079386),(824,95669055742111),(825,12886179901),(832,616564265231213465769741877280),(836,7932964730244871307328),(842,15089702383366206349318),(843,126458200146054),(844,2028369718219765427300904573444102),(845,284745856257174233466464870422),(846,14315123789751604543522),(847,299613227610234533879222730786),(848,1117015858930720855),(849,15089887040847405711394),(850,963870386419859479),(851,284752505349182113926925770778),(852,14564114486),(853,1670888794243072032),(854,3547451),(855,37782916774058281973399612),(856,74960558977053760920043654),(857,856729468851143229779579912251),(858,1008893188419584033),(860,614090803557945502307043065990),(862,8265109706363475476576),(863,132506654679185),(865,299616249482075199291347124249),(868,126454440779806),(869,517249969361716922252418954640481151582236),(870,3514653),(871,3547421),(872,3383583),(875,3514655),(876,3547423),(877,1400667868462891030),(878,34760011924706101771321366),(879,1008892084478025759),(880,12987192428367037726752),(881,6973661979718290907272),(882,4132561611054912176172),(883,74960116147105199498666038),(885,215511796072494),(886,8486511185786510819361),(887,128105185665196),(889,37783396492984790827851801),(890,3689727158897085054986),(892,9187311809207695777850),(893,284755831075917288663650066470),(894,1121520015294005401),(895,11843201539279130345503),(897,3449143),(899,3547447),(900,2535600816705977789725482202652727),(901,3383611),(902,11745321099),(905,14020088512500852293692),(906,15502852119),(911,3547457),(912,3187043),(913,810742502202245148),(914,67706930105748257946779681),(915,14351814606019314769930),(916,3219811),(917,14351832620417824284678),(918,34712057819312087065533747433459632737751801389090),(919,15101305040),(920,864778000343449633),(921,1558296054712647751),(922,594258371096455074197872984096),(923,131956832206944),(924,878288799226003489),(925,103367400765086945107173401),(926,136354475212893),(927,1414215499172503594),(928,11806461178465904492561),(929,14905428604010761609222),(931,3383639),(933,284755528881373903497283764246),(934,3514711),(936,4543636122773313423557492587774007),(937,16108011610),(939,797233351782260882),(940,3514715),(943,711649014735487006),(947,1013429227600052418),(948,9150666051479267770566),(949,1035908187906162790),(951,104576695600647841765367834),(952,1080944184179867760),(953,8357145113593232685493246939848736),(954,1116972981198831736),(957,1116998822272401560),(958,19732301641940548641278965173908237027207383588890),(959,2957667),(960,15237528551280588808230),(961,36574175444400187866800160),(962,136355549855864),(963,33853944681719847509622818),(964,124829265238709666251997271),(965,118209782341767),(966,14564360390),(967,75264635363109005894017224),(968,1013429227600003266),(969,1013429227600052344),(970,37783174906860529969782809),(971,12987548277609457188896),(972,14429905031),(973,3416435),(974,3449203),(977,1121520016837673154),(978,1121530462734917785),(979,15503990985),(982,13960323270),(983,11585118278274758623261),(986,37783211994006760236449824),(987,1013427026764472460),(989,1117015867252219962),(990,11806208973589243494429),(994,3383667),(995,1013429226861772953),(998,7707625169460437396075983185518664),(999,121510599155912),(1004,132506990272657),(1007,1121515618656944322),(1010,1085491220020125890),(1017,121510599205058),(1021,864778000075456545),(1023,136904768463029),(1027,1121515617918664857),(1030,8302007725051442905245),(1035,1445719259778662482),(1036,7933018794883762348185),(1040,878307491057958945),(1042,15503909014),(1045,869293696008708231),(1048,132505379938498),(1053,810744701695393960),(1057,1008913531800780833),(1059,35560540677029360042707556189195206686),(1062,7708172398804647232075067671666717),(1063,106114953126063),(1069,995413729243398294),(1070,1704141),(1072,1121520017106026653),(1074,80273610948666),(1076,864771402066083904),(1077,3689583027214254170152),(1078,1302555),(1079,1950089428668399638),(1080,10552186154348875866134),(1081,98967590625448),(1083,80273610948698),(1085,1008886590141939808),(1086,8523269561548874702986),(1087,123617277192009961460531234),(1089,1121528813870047385),(1091,10671595659),(1092,1117025213840326871),(1093,106114483200145),(1095,104580053358461655569883162),(1097,98967590600828),(1098,287236849089221411937397956634),(1099,711652313672663073),(1100,72542633438249967421751326),(1101,37783211994024354503131168),(1102,1121528813870391490),(1103,8302030247998388715677),(1104,15435513903),(1105,12618090910408166268950),(1106,1013431425616593053),(1107,10671562899),(1108,13624402059),(1109,13288857739),(1110,1085474174905213096),(1111,15975443353523980795952),(1112,9150666047630171045977),(1115,34155733486830477442940945),(1117,98967791960232),(1121,9187347845152077373612),(1128,8302025744398761345169),(1130,1013428127618662594),(1134,15100747921),(1137,106115490021547),(1140,96723216235200369814011936),(1142,98967926169768),(1146,116562259886225),(1149,9187491968587698249873),(1152,554655170651274245634062024730),(1153,15503908887),(1154,69521499480840709301821490),(1156,12986944724889504055321),(1158,106114617516185),(1159,127008828219567),(1160,101167352037523),(1162,8486326530504804843567),(1164,98967590600871),(1165,869296444452053127),(1166,1035927981598490667),(1168,309514329630138468605683499040),(1170,9187523495984113393817),(1171,10552249262474193985568),(1172,111834788547995332696752144),(1173,873803891430621217),(1174,72543851076488919922901025),(1175,15052993577442018517068),(1176,8892375600152152965314),(1177,1121520015293784209),(1178,37781108803955435071840278),(1181,9187564043225978699970),(1184,72543851076488917170790424),(1188,1121520016233693378),(1191,131954281734208),(1194,123708078530713),(1195,1013424279059447961),(1197,136904298741917),(1199,26297162157928485549760538),(1201,15503917271),(1203,1121523315238338754),(1205,8892344067806392082577),(1208,309520072249075010235386822685),(1211,1035946124077113441),(1212,871582331471045670604538036256),(1214,1414162721943183386),(1215,131956831666206),(1216,16108011694),(1217,1008911871862104089),(1218,2629919),(1219,9150621011629736509529),(1220,11437373169657520209951),(1221,10551947470165694996502),(1222,127008022913183),(1223,9187564043223428407471),(1224,3449209),(1225,3088705),(1226,136904701649111),(1227,596758433233301089616807788576),(1228,1008859099196284955),(1233,869298094323663001),(1235,126450682552347),(1237,13909362977973501091862),(1238,2892091),(1240,8855148803293056737310),(1241,87421510426771),(1242,127008022642771),(1243,1654855),(1248,1679558),(1250,309521584070549424160954171448),(1252,10671595667),(1254,86441553801713007995387935),(1257,16174858385),(1259,1302675),(1261,10671562887),(1263,1008911880251637793),(1264,896295497529737232),(1265,15101116561),(1266,9187559539076595646664),(1267,118209782210714),(1268,11437526296992653131814),(1270,11806479192865622130736),(1271,702645114417717281),(1272,118211527385238),(1273,74960522092585459152912536),(1274,16174669997),(1275,2629947),(1276,4685689757393031021134186086137887),(1281,309521584070576447957808676896),(1283,16175079640),(1284,14429708441),(1287,299616551934913580619228512281),(1288,3514721),(1292,12765664862997775466522),(1293,29319845686869884500394006),(1294,309520072249192106574746091552),(1295,972877035583225992),(1296,3383643),(1298,2842939),(1299,3416379),(1300,2580767),(1301,37783211917454912755327005),(1302,29319845686888028321480733),(1303,80273610948732),(1304,716158662817660986),(1305,8892204438073652748433),(1307,127008023118026),(1309,15436054641),(1310,29319845722916825407553568),(1311,64080595611984007657504902),(1312,3383607),(1313,36574286084320138514333728),(1314,1670871199909281824),(1315,309519768837001462063827255318),(1316,2398324453952576544793),(1317,2810167),(1321,11806208971939439173661),(1323,26296202859679909463449626),(1324,859166961513258265664530341919),(1327,11806461178467179749408),(1329,9150593984536427307062),(1331,3416445),(1332,9150593972441799458873),(1334,132502292406318),(1336,16107143215),(1337,118211795427475),(1339,14430003350),(1340,14429905055),(1341,1085473625686343855),(1344,18136064257745605194104854),(1346,3416411),(1347,27506309415048039130251290),(1350,132506655138007),(1351,12765664863547799822362),(1354,1085494517078286505),(1357,1843405),(1358,132504104575133),(1361,127005875364010),(1362,16108011715),(1363,1040432681274515591),(1365,85766269542459),(1368,105558955417664),(1369,12987052816778589241376),(1370,15503745190),(1371,3763581666092763922438),(1372,972895731307430035),(1373,1035927981598785687),(1374,1080927140004159539),(1376,75263897205082141758783521),(1379,1008911879848984609),(1381,15033663581),(1383,1080987070167130256),(1384,15503851655),(1385,1116994424628682904),(1389,3039553),(1390,14430109831),(1391,118208171557017),(1393,118761685803158),(1394,1116998272919207993),(1395,37783211921949166198521888),(1396,2842935),(1397,3039543),(1398,37783396497499936803749944),(1399,132502896558225),(1403,103369872903525593663594566),(1405,13872496542762679066649),(1406,1116979576859156510),(1407,13959880839),(1408,13651153631026661179442),(1410,576930535424586147048366473271),(1411,96768768417927),(1412,2804242887868810346502),(1413,1116976274834137143),(1414,11409866798),(1415,9187559539076260069576),(1416,85770228949019),(1417,1085473625417785500),(1419,100615985512595),(1420,309521584070553912365539541018),(1421,14020088509751603503133),(1422,1622155),(1423,96718529974000387191210001),(1424,11585343440663337033754),(1425,7084369466306188484638),(1426,1116999922856960055),(1431,132505111232683),(1432,106390084321065885076029457),(1435,11585073225236054728730),(1437,136905372786883),(1438,127005338443921),(1439,1085497268072218825),(1441,132506252443864),(1442,1040455769877454919),(1443,15503802503),(1445,15503851721),(1447,123709488177302),(1448,16108011578),(1449,15503909066),(1452,127005942538409),(1457,106114013339694),(1459,12765561280206010277919),(1461,6789090952341408063623),(1462,13872496542762007986201),(1463,13959913611),(1466,11745411211),(1467,7084369463005371957271),(1468,27808651550416138681237526),(1469,1008893188419747873),(1472,12953493680),(1473,972895731307700371),(1476,27808651527885493341773846),(1477,12953518253),(1480,127008022642834),(1481,819750799357165599),(1483,1292586425544015904),(1486,67706967192906584519057504),(1487,27808651491856696322809878),(1488,123709823754385),(1490,2332704912893443004169322554933270),(1492,1121520016703504534),(1494,36574286124867380379582496),(1495,131956831944768),(1497,1121528813870252208),(1498,29319698144468883111936022),(1500,132505110650929),(1501,1020135437826175645975857856537),(1503,127008023134358),(1504,12765709902292852490266),(1505,1704011),(1506,29319845736440270149648410),(1507,1562812850090295378),(1510,16926990841650492131721238),(1512,1414190210337841178),(1515,11437499272096353927190),(1516,37782916774043986778521632),(1517,309517654397557380915957006361),(1519,16175079626),(1521,1008893188151312417),(1522,309514329630138468605683433504),(1523,127008022716563),(1524,16175079622),(1525,16108011644),(1528,1693455172837998696),(1529,14429708423),(1534,1855549574715605080),(1535,10551929453568162258970),(1538,4543737650481146651058823999266847),(1539,284755528844462396549617623062),(1540,1622091),(1542,127008761045127),(1543,1121530463808970968),(1544,1704075),(1545,663627),(1548,101167352111273),(1549,1121528814205984944),(1551,12765561280205473407007),(1553,29319845722928921377816598),(1554,37783396492999085485940824),(1555,1974477),(1556,14497112150),(1558,66498779238543056822231180),(1559,4462635249165255837419295248351370),(1560,12282224793),(1562,36573843362462369485094944),(1564,15101239504),(1565,132506990280809),(1568,37783211921946417352228890),(1569,1121528814205984976),(1570,136904701657289),(1573,864776896872423488),(1574,596758433233301074223644999712),(1576,10470252679),(1578,132502560841774),(1579,1008911879848280097),(1582,4612208486017445355549),(1583,1008911880251195425),(1584,299616249518986732073845473305),(1585,12618090910408166268998),(1586,702611022107893777),(1587,27808651527870649867649046),(1588,1540342129074257942),(1589,1035945575999668358),(1591,309521584070535900715876286496),(1592,940939013525403965817992208413),(1594,284744042757759830836367278102),(1595,37783396492986988307562525),(1596,309521584070549411513952870417),(1597,132506252296263),(1602,131956831862838),(1603,13651113095330674655303),(1605,12282224775),(1606,1121528813870399686),(1607,36574286079816538886766617),(1609,4021727996733640753158),(1610,1121523862846480534),(1612,15101296785),(1613,136903694680181),(1615,3039579),(1618,29319808829428677921341469),(1619,7084265882966681501760),(1621,1121523865061171369),(1622,11806353092076122865689),(1623,859185701154617269142688104474),(1624,1121517817747218616),(1626,284755831075894770665110487071),(1627,132506252288153),(1628,132504104698001),(1629,12953444525),(1631,1116998272918437945),(1632,132504104665233),(1634,37783211944481459865616416),(1635,864778000343957537),(1636,284755528844466903997535723542),(1637,132506252042379),(1642,136355548954671),(1643,819738701105192983),(1647,8560329705972183711912),(1649,864777999538143265),(1650,127005875232903),(1652,1950160347839463456),(1654,118208171556999),(1655,9150404801458388541468),(1658,309514329630174497402702397472),(1662,1116976274834145337),(1664,136905372664009),(1666,14020088505352482938909),(1668,11806479192865622130720),(1669,11806479192865622065184),(1671,16443408573),(1673,131956831805579),(1677,57491443520133415535762473393254907910),(1679,10670530583),(1680,5050916748228279694518374927654944),(1681,1121528813869990061),(1682,86441553675610017862246425),(1684,792728652710289544),(1685,11806479223652350337056),(1686,117269494144196338226946082),(1688,127558852821207),(1691,1121515068766748853),(1697,106114214731921),(1698,29319808829438023770046493),(1699,58034306113265254154682432),(1701,13624541359),(1702,106115490029721),(1703,1035927981598785670),(1705,106115020071065),(1709,106115221594269),(1711,1040437628540108969),(1713,869296444452053046),(1714,9150593972440189042721),(1715,711654512695975969),(1716,10552217703737335218207),(1717,136905372475561),(1718,1085494516071653521),(1719,19647258443765338347929626),(1720,8264825944946160115767),(1723,9150449851754554531870),(1724,1040432681274695830),(1725,132504104591530),(1726,873794544776331398),(1727,195),(1729,8523413684433464967302),(1731,87421711728779),(1732,1085497815009271964),(1734,11806208973588706598929),(1736,118208171581587),(1738,127008761372838),(1739,8523413693779313803398),(1740,8486326528305781686406),(1741,111829918476942290041921591),(1742,9150666030035837517881),(1744,11437499272096421175334),(1746,127558852731046),(1748,96718677547955175890878481),(1749,1121520015293997209),(1750,11745468561),(1751,136904701386921),(1754,1085493968396435590),(1755,309521584070576447955929595929),(1758,1085466478122246234),(1759,10551929459065653248025),(1762,12617969311018801094687),(1763,1008923974476701785),(1765,131954280759343),(1770,98967590600762),(1773,810742502202261534),(1775,37783396492986989851140125),(1776,37783396492986990186684445),(1777,36574286124867380446691360),(1778,1040432129505370247),(1780,101716571013289),(1783,10469777501),(1784,51133398073373),(1785,1008911880251736097),(1786,1116976276981891161),(1787,1008892084679827514),(1789,136347495702621),(1791,8265010636518528974944),(1792,16711868617),(1793,123709555376284),(1794,127005338452103),(1795,936845489785151623),(1796,14832705692),(1797,15101141148),(1799,127005405601927),(1801,96768768532615),(1802,129757808771242),(1806,9187564039375808602208),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,15101149329),(1813,96718677800160054364004384),(1814,869293696008462383),(1815,118761685573767),(1817,11585046203638290464813),(1819,1117015863091470423),(1820,8597218683922435883142),(1822,1117015867252736089),(1824,96217066455174),(1827,8855301933380122583070),(1830,941344690761965702),(1832,7121294485151041167390),(1833,11812593803),(1835,9187564044322738634842),(1836,9187347845151808798750),(1837,34760233285634986286137366),(1838,15637799081),(1849,128106460790951),(1851,6789108968389319221384),(1853,103915527168159),(1854,106115221528721),(1855,7932928700348475007112),(1857,131956428562528),(1858,8486367051903113371681),(1859,100615985537171),(1861,7195099482442398113937),(1862,62871484833978003927744538),(1865,100615985512601),(1866,132502762266769),(1870,121509793628305),(1873,67706967156870089911959585),(1877,132506655056022),(1878,1116991675178483832),(1879,15436791947),(1881,86871083286575),(1882,11677196305),(1883,9150296712871999447073),(1884,6715326496793754263686),(1886,968375087236792473),(1890,15200680130468276559932),(1895,131949516464240),(1896,8523269561548874834054),(1899,7969961800084342595720),(1900,13960011911),(1903,131948911779867),(1904,100617126535303),(1905,103367622207080622914215958),(1907,968375087236792467),(1908,1040432681274720431),(1909,132506722246832),(1911,126454441320478),(1912,136904768422068),(1914,9150598488137800417432),(1915,9187577554575019221164),(1916,11437499272096421175318),(1917,936835043887767688),(1918,8523269561548874703005),(1919,810742502202212376),(1923,75264524642109965081100456),(1924,3039519),(1926,67706967188404633487999009),(1927,8486322025807343845510),(1932,123709488234649),(1934,1008905284121591904),(1935,47153494062834282639663137),(1936,702645114417979425),(1938,864774697379110967),(1939,74961665804228828026634297),(1940,963857191876902935),(1941,132504104607790),(1942,9187559539076595622088),(1944,8375790184001080483991),(1945,1035926881885814886),(1947,86871082745903),(1948,132506721845393),(1949,11437373169657520111647),(1951,87421510426759),(1952,1085497268139065489),(1953,11806208974138932191257),(1954,94911671369464737698267180),(1956,12654984380961251581974),(1957,126458870366255),(1959,8486213926217247629345),(1960,106115489980561),(1961,106115489964177),(1963,69823362108959732178018450),(1964,11812552750),(1965,8855446047466539458593),(1966,284752808613717738307371589654),(1967,11812519982),(1968,1622187),(1973,123617129618052973334986786),(1975,87421711753363),(1976,96768433111086),(1977,15906660560),(1978,136902151151773),(1979,105564861620288),(1981,11437526291494759424041),(1982,11806208971389213605905),(1985,1121530463808970936),(1987,1121530462734844057),(1988,1425511),(1989,70427898814747242390536340),(1990,11745443889),(1991,100059182260251),(1993,15101264017),(1995,14020088509750865256508),(1996,4888617825280942901733359482241056),(1997,15436054575),(1999,393702715667657787947958591520),(2000,1000285777286429109445917474850),(2001,833266547921461338),(2002,8486511167094544711713),(2003,127005405601961),(2005,85770296336442),(2007,95119165497390),(2008,1121528813870096557),(2009,1035913684591624253),(2011,27381252195),(2016,26106183779),(2018,79173159084063),(2019,132506721984657),(2020,30831298194872739230449698),(2021,26297162157928486757777430),(2023,1085473625686343726),(2024,12987052816778924843040),(2025,1425521),(2027,7084234324780115484736),(2029,309519770017737215563647942678),(2030,136905372278929),(2033,127005875322926),(2035,1121530462130839705),(2038,1765467133854670854),(2039,12618550336945597931607),(2041,7158165463545855164550),(2042,79171347521552),(2044,79170877382687),(2045,777520038599202472565867233302),(2046,284753715345052498618726211606),(2047,299610809352780439751368302624),(2048,5050916748229497179612395948212254),(2050,123155772055610),(2052,37782289463144991374442527),(2054,1121528813870317752),(2055,963870381855465495),(2056,15571148995),(2057,936861432972189832),(2058,10604470407),(2059,1080925489730396251),(2060,9150296712869919252510),(2061,8117490716677812420753),(2063,127006680727726),(2064,702640713217089569),(2065,1008911880251703329),(2066,113643491624268673533354039),(2068,1121515068766724249),(2069,74960116241692341310070841),(2072,8855446079355061403737),(2073,7969952807728763314326),(2074,9187437916593593720982),(2075,8117526762517462982796),(2076,8892344067806391935129),(2078,111829881506892948957519927),(2080,132506990280849),(2083,126456722620463),(2084,123155906273310),(2085,11584848044704661848090),(2087,702614872076328991),(2089,1080990364205138054),(2090,2535585955985303265378411156332566),(2091,86742604520875811462660118),(2092,1080944184179867695),(2093,131956428505135),(2095,106115221545105),(2097,136904701403248),(2098,98967590600794),(2100,711654513232846881),(2101,136347495161883),(2102,1116976276981882938),(2104,810742502202146832),(2105,8264929567876005888033),(2106,1116978477548707933),(2107,5829855727767865974814),(2108,963853891463290969),(2109,64475265903537215234865257122017591328),(2110,136902151053457),(2111,6368924221690545833409223779008552),(2112,9150296712868308394014),(2120,616568194535689516738900566168),(2122,869298643206905946),(2123,4543710409148386094868209466605594),(2127,8321753115),(2128,1022435325195247754),(2129,299616249518986732075724759071),(2132,916113412467674390415538610231),(2133,1589803657770450986),(2136,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360860 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c0d182491c81 0x3bfa051c8870146 0x7d423640c99702 0x15e45f18a9d1aa6) (w 0x1f8c0db88528223 0xd2c4869070823f 0x15e45f181b71aa6 0x44408f86230542)) (q (w 0x188c15084530146 0x28c5f18111023e 0x31dc3ed40a38af2 0x1fa4000811f85ba) (w 0xa820cfc7c90fce 0x61c6d08379050e 0x1ecc0dfc7070d5a 0x416e865b0cf6))) (q (q (w 0x67c0e18833106a 0xed42ea862f0702 0xdb42dc82c30a76 0x1bc03b832f06c6) (w 0x67e0518f2103ea 0x2b2c23383e51845 0x116460888ab0a02 0x36407b81011e3e)) (q (w 0x276c7c184271066 0x3c846b38579105a 0x408f87e68393 0x70c3f087e91f06) (w 0xc34185862f0392 0xa8416186250b72 0x67c25f83b70766 0x3c84037807703ea)))) (q (q (q (w 0x1c3478f411f8146 0xa844ed89d70342 0x359c79087e30c46 0x2da0cfc11f0146) (w 0x6840008a091976 0x70c41786230542 0x359c790811f033e 0xa82051c06f0146)) (q (w 0x23e4311811f9eee 0x276c4eb8e40833f 0x73e15081c9910e 0x221c4ed88a70029) (w 0x1ec1fe860113be 0x351a124c5790146 0x68c4ef426b93b6 0x3f407b8ca685bf))) (q (q (w 0x180412481cd05be 0x15e405183fd13be 0x2ba46d041cd80f6 0x4f40008a19065e) (w 0x7ec06f893f085a 0x2064232814901a6 0xf479f88f5006a 0x1dc456883fb01fa)) (q (w 0x188c47089d7110e 0x12ec6bf81c90542 0x394a01acc3100ee 0x2dd412788a904e2) (w 0x2cf44ed88bb03d6 0x188c15089d71b5a 0xff40cf80351eb6 0x7346bf857900f6))))) (q (q (q (q (w 0x18e4453865c806b 0x2b442bc807b07fa 0x3f60e68035090a 0x40ac51789c50001) (w 0x7a42238ead0bfe 0x3dbc43481eb10ee 0xfdc06f80fd1d2a 0x1214568846307ca)) (q (w 0x35fc61880350c72 0x15e403d83fd039a 0x3f62d38852806b 0x72646781b9107d) (w 0x92642c81b911fd 0x2a3a0eecd7f03b9 0x245a16fc37d144a 0xf1c5a942e58676))) (q (q (w 0xc3606c831c85df 0x231a18ccb8103f1 0x4c0ee437d957a 0xf3e6bc82a0877b) (w 0x194a1fdc9f50541 0x3845e643fd8b66 0x35e2207c33f081b 0x2c844f44413893a)) (q (w 0x11b616e840e8843 0x127659b89f714bd 0xa3c19781fb062d 0xdfc1c082430762) (w 0xb743828711166e 0x41b450787f6851f 0xd7c832431791ca 0x57446743b186aa)))) (q (q (q (w 0x183c07a44b591de 0xac415789de81eb 0x113e07d844e8563 0x12fe082803d143d) (w 0x20fa261c2dd1631 0x417c150452ba09e 0xd941cb839a8b4f 0x3221cdcd6b1dfe)) (q (w 0x3f4c5f182bb1582 0x2f8c445839b1016 0xb8c7ba90688193 0x222c2bc807b17c6) (w 0xb8e834857917c6 0xe6e0378ad31715 0x57416e85591631 0x16ce1c087f71022))) (q (q (w 0x1fb44078001076a 0xb1c03780771002 0x1ec171839b1dfe 0x4a21cdc57917c6) (w 0x2f8c31182a10576 0x4a603d85790736 0x2f8c0948cb91015 0x1bc03b87ed0b66)) (q (w 0x2004171880f0002 0x3c82094c07b0af2 0x4a414d857905e6 0x46c401412980f6) (w 0xb8e6c886bc8537 0xaec72942f38252 0x16e6166905a8737 0xa842dc85730c85)))))) (q (q (q (q (q (w 0x2fcc0d0805f0736 0xbcc41481bb0fba 0x4a42c081290536 0xe3c2b6818a80bf) (w 0x30602f80c100be 0xfdc179c7ad11a9 0x208c417882d0902 0x188c172808e871f)) (q (w 0x278424082f28737 0xe6c1c781bb0fc6 0x136c311862505ca 0xb2451b842485e7) (w 0x147c29089310f9e 0x120450387e500d6 0x4a4179829a8593 0xb22060c0c100be))) (q (q (w 0x1e4c61442f38676 0x39021c7c3d309b6 0x258c5f989d71a26 0x304150805f0592) (w 0x14d401240c19afe 0x30454d8766804b 0x3e4a02fc05f1afe 0x62c15d877b0a42)) (q (w 0x19d46f483728183 0x3c009838f03ba 0x3d4418280c10012 0x1f5a060c06f20be) (w 0x23c0eec845035e 0xa6c060828d0593 0x252a060c05f0252 0x17821b9c6211f4e)))) (q (q (q (w 0x16bc0ec84110efe 0x194c33d867d06e6 0x1c04520879b0f52 0x432d82dd1df2) (w 0x41f44a8833f12a6 0xaec46c829b043a 0x38744f98cc086e7 0x181c148438f80de)) (q (w 0xb444b38b5305b6 0x253448586211296 0xaec0708373071e 0x3045f180611096) (w 0x4a414d806f00ee 0x222c6ff40c180be 0x2e2c5ce42d18252 0x36944a54373875e))) (q (q (w 0x8f4117838f8c4a 0xa8409482d1076e 0x188c172423d8182 0x304150823d0316) (w 0xb463118916847b 0x8f4166905b0316 0x8f606082a10252 0x2e82060c0c11fa5)) (q (w 0x211428f87670156 0x163c24780aa8737 0x23442c7439b8736 0x124c74e88d4884b) (w 0x1094060852d059a 0x1841cd81a71046 0x17c094829b047a 0x4a4164829a8183))))) (q (q (q (q (w 0x17c0608be3051a 0x148c32f808e80bf 0x4a62c688348183 0x1f6c3f485350fa5) (w 0x15bc09481a90fce 0x1ce42c98e090156 0x17c06085230b1e 0x4179806f00ee)) (q (w 0x3a2a060c05f07be 0x7a20d3cd531116 0x4f20f4c1050016 0xda473f81e90dc6) (w 0x69c16385ed008a 0x1564473404580be 0x27c451f41e991ae 0x264139891b00ea))) (q (q (w 0x4dc0978d290126 0x24e1d7816901a6 0x4be1cb83991125 0x24e03980b30125) (w 0x4bc1d783631126 0x4de02f81a7008a 0xebc1b1809320c9 0xe640494169a12a)) (q (w 0x15641b983631e3a 0x3040d3813702d2 0x24e2a9804500be 0xdb475684c30001) (w 0x4bc6ea815d076e 0xe5c1cc8e51212a 0x1dc04983b50702 0x116022805f00de)))) (q (q (q (w 0x2ca049c10516d5 0x50404680910832 0x23606880fb1cfe 0x6240c987f316dd) (w 0x7ac00580710282 0xd8c0688093011a 0xa8402f81a71c5a 0x38b2038c0450576)) (q (w 0xaec1508071072e 0x6b478e4045808a 0x1432038c7231bb6 0x3d4c038408d8c46) (w 0x114060805f0bda 0x1c4c0df87c28123 0x14ac2b4800105ba 0xdb41d688570d6a))) (q (q (w 0x17c0378077065e 0x30442580910702 0x24e73e80451026 0x17c0498d431bb5) (w 0x1c46a1805e8127 0x4102038c0c1008a 0x24403882750582 0x20bc2608fd28123)) (q (w 0x11402f81ad0252 0x2532049c0910126 0x1c40488093011a 0x3302038c0010182) (w 0x23602f807106c6 0x24642981ad105d 0x2532038cb8100e1 0x23431180918122))))))) (q (q (q (q (q (q (w 0xaec15080c1008a 0x3f24329404580e2 0x2ec4b140719ef6 0x114751408d904a) (w 0x1a049c05f0182 0x106082891b0082 0x17c07d800b06e1 0x2ce060804516f6)) (q (w 0xe641b48c051ca1 0x7341c740bb96f6 0x4761b4811c825f 0x10e29381050085) (w 0x4de293841d09e9 0x17c09b811d0091 0xed2024c0b3008a 0x2cc024813d0176))) (q (q (w 0x17c06080450126 0xb0c0888f1c8177 0xac47e9411196f6 0x2ec0888f1d129a) (w 0x2cc024813d06d2 0x304022809300be 0x622024c0450146 0x1041cc826f202a)) (q (w 0x3040228b7b0126 0xe641da805f0092 0x2dec04980490082 0x106060804500be) (w 0x36003800d06e1 0x24c02080cb1716 0x17c060804516f6 0x8e4116812e8093)))) (q (q (q (w 0x11448682a1076e 0x126024805f0182 0x3ad2059c0450145 0x2cc3ee884b0696) (w 0x24c0658369001a 0x124060804516f6 0x2c02020c05f0082 0x238a022c54d193e)) (q (w 0x282402040499cf6 0x6ec40f404180be 0x10aa02fc9ef0faa 0x1cc1e4800707ea) (w 0x277a003c00900ea 0x2fcc020813b0b26 0x165401f88a480e7 0x10403990230ff6))) (q (q (w 0x16a201fcbf30012 0x10a039cbf30082 0x242ca88a5030a 0x4fc06980068087) (w 0x277c01e84bf028a 0xfc03981050086 0x37ca003cbf30082 0x2fcc02080070b26)) (q (w 0xfe742894a800f 0x404a021c1c911b1 0xf8c6f989df007a 0x2fcc00480410a46) (w 0x62c3fd4007800e 0x1c8118073998e 0x1e5f980090082 0x18fc29188a50b1d))))) (q (q (q (q (w 0x2402087fb13be 0x24e003842317e6 0x408c059c18b198d 0x240208093007a) (w 0x104039409397e6 0x23b2039cbf30012 0x2ee1498295046a 0x1c00480d302d5)) (q (w 0x1cc2918105027e 0x35c2c740c18126 0x148c50f813f0182 0x24c0028073020a) (w 0x4fc06988f4800b 0x37cc8118093020a 0x1045f9800513be 0x23d2039c0070012))) (q (q (w 0x408c4ef80730a3a 0x245f98007000a 0x9244a940058082 0x1ce47a8460800f) (w 0x24e0208a090a81 0x24a060c4f912c5 0x146c34440d785c6 0x35c0d180410202)) (q (w 0x12a049c093110e 0x12e04a8097046e 0x2824020805f0235 0x540e3817880bf) (w 0x3644002804110d2 0x17e049805f110e 0x147c3b3844d0095 0x38a42c983c7000a)))) (q (q (q (w 0x17c049848307be 0x20740d5883e80bf 0x3b5c11d8e4c8127 0x256291800501f6) (w 0x1d7c00a81b510d1 0x35e07e894c802b 0x3f2080cabb0541 0x1044b1803f0c42)) (q (w 0xf8c4b1803f1d06 0x277c0f78479090a 0x3f602f80412046 0x25400a800f12a9) (w 0x3f424187fb0c7e 0x25602f80050082 0x2d3c1f6806709d9 0x1fec78c89de80cf))) (q (q (w 0x2542c940fd8082 0xcbc75e8a688223 0x192472e85f4823b 0x189406e82a1057e) (w 0xfc04a80fd0c42 0x4be020805f0222 0x11c77d825f03e1 0x4446f9812f07ae)) (q (w 0x25407e80050082 0x12ec1e4412f80be 0x3f40f785270a3a 0x1040978523012a) (w 0x2084059412f80be 0x10407e812f2046 0x23f2059c09500be 0x1d402540fd9d6e)))))) (q (q (q (q (q (w 0x42025c51f0ece 0x29cc0a0824706ce 0x4be29480fb0196 0x4bc09bcc1103e1) (w 0x1470089e51fba 0x14a40f789df1be6 0x4be020845d2046 0x13c41e480bf2035)) (q (w 0x4dc07d80cb14e6 0x277c6f980051c02 0x4bc811852903de 0x254059804108ba) (w 0x170c30540b380be 0x4be4b180b2817f 0x14e209bc2bf0541 0x148c28e852703de))) (q (q (w 0x16b402f8041025e 0x12c08840b38166 0x408c4108cc70ff6 0x10402f80950166) (w 0x6d46bb4005800a 0x365c19040418c0a 0x221c5f981e11c82 0x4032025ca791b22)) (q (w 0x15ec0ce405f86da 0x84056409588ce 0x3d746e285870806 0x1d3452b805301e2) (w 0xb744c487051422 0x138c201858680a7 0x2ce2b38565125e 0x3c4520801f0639)))) (q (q (q (w 0x63c655821a8223 0x42a2097c06f1c5e 0xa8209dc9cd1e12 0x16ec65a413d8ba2) (w 0xf9c3bb413f92be 0x5e61c48c6e82d3 0x167c16788630031 0x1b0c0fb854702ba)) (q (w 0x6624d874b1992 0xbe4484843d00a5 0x235c77c87051422 0x6443a8939117a) (w 0x14e19584888033 0x1ecc45186451289 0x115c46b41858e9e 0x321c631418b924e))) (q (q (w 0x156424d865b0c9e 0x12243b087c50e8e 0x235c7ed88e6831f 0x69e4fa8b50833b) (w 0x6b67c190912019 0x2ea0ddc19d11b1 0x6fe1088d790826 0x71e10283110dd1)) (q (w 0x173a0e4c999126d 0x7de77c81eb8742 0xba438b81110d29 0xe2416e82a51a16) (w 0x258412e8c66840b 0x13fc078849b02ba 0x2bc53186a10a02 0x8d63c1893e845b))))) (q (q (q (q (w 0x1c1c35681f71a15 0x178c0eb41f78e3e 0x8de0788bd683af 0x63c662838910cd) (w 0x415211cc5010cb6 0x14040cd885701e2 0x18c4429423b94c6 0x8f642088571aee)) (q (w 0x3fb2123c0f11ff9 0x26c40d42498c1e 0x97e1c48ddf093a 0x319a139c65b1129) (w 0x1d844bc429b9bee 0x175c14d42a58982 0x36008800c8537 0x2b2160c32f1da1))) (q (q (w 0xc6c2c38403004e 0x290450884e31b8a 0x1c74192856702b2 0x38ac7ff83c30e2e) (w 0x2b628083390712 0x2cda163c3870939 0x23f4465897b0712 0xb3e49183568593)) (q (w 0x2002171c0d90659 0x65439881b106ae 0x352179c8ef120e 0x1272171c5d705c6) (w 0x3eac31e42f98712 0xc961ab881e8643 0x20046fa834918dd 0x24440ef432b9286)))) (q (q (q (w 0x241c7d183f11dd2 0x5c417141df8422 0x143c3688a670d96 0x290c38b87190a2e) (w 0x200419583491a12 0x251432d838903be 0x235c49c82110bbe 0xbcc62f41df9286)) (q (w 0x23743fb42f3832a 0x304057432d8fa6 0xb7419c909686c7 0x118a1b4ca630a02) (w 0xe147d043719d1a 0x16fc18882250e82 0x1f443b6807d0e3e 0xdc423384851566))) (q (q (w 0x230442f80e901de 0xda41238ffd117e 0xdce24d815d032a 0x1e1a1c7c501048d) (w 0x33f41a383e3086a 0x33141318de30722 0x13e446c889b0ab2 0x234c3148963151a)) (q (w 0x193a131c8e510c6 0x23643dd839b8ab2 0x115a1d0c0af10c6 0x25543fb8cfd1e52) (w 0x126c515881d0742 0x16b40ca8263015e 0x239c472865b11a6 0x27e41504263919e)))))))) (q (q (q (q (q (q (q (w 0x23f44bd83afa012 0xf7e2428fc487af 0xfb6150900908c6 0x177c85084131125) (w 0x134454a8b1d13f2 0xfdc1f683f70422 0x18e40588bbe87db 0x20448087d5092e)) (q (w 0x5741f6802911fe 0x2c6546896309f2 0xdc40df83df0541 0x140411c8ffd01b2) (w 0x8921f6c49b02ba 0xa8431382e3130a 0xd5c3f486731d66 0x2594491881111ba))) (q (q (w 0x6541d789531122 0xc92112c6290b5a 0x23c447f87f91bbe 0x1b0c1f6822511d6) (w 0x57405880af0936 0x1c52058c26307ae 0x1c4436b898b139a 0x8960ae88cb0592)) (q (w 0x14741f188310f59 0xc96491881105c7 0xbe447582e30ff1 0xfdc354846d064a) (w 0xce452b42e392c6 0xdcc12f88cd05ba 0x23fa1b9c49b02ba 0x2bc1b988b50276)))) (q (q (q (w 0x57411282e30277 0x3652058c0b104c6 0x38c3fc41db83b6 0x2c6058800081c7) (w 0x98e2eb86730785 0x2a3449b808d0655 0x342c4c9867885c7 0x191c32082970baa)) (q (w 0x2ee433c43738cb6 0x1efc38f89911a16 0xdcc306868f0f86 0x1a841b9c65b0712) (w 0xe244a182e3015e 0x81c3b643e391ae 0x119c2428ab30fb6 0xa844a1893707c6))) (q (q (w 0x235c1c482e3015e 0x200446e8ff8840f 0x81c24083730a12 0xe244a182e3015e) (w 0x25140ef82a111ae 0x77e05888ef0002 0x365469884f91609 0x304807420792c6)) (q (w 0x25141c48a4718de 0x77c45e833911ae 0x30605888ef1286 0x13e45f48797126d) (w 0x1292171c96307ee 0x1a545f4874507ca 0x2b40aa801f126e 0x2bc8078bff1e76))))) (q (q (q (q (w 0x29043a38a1105c6 0x38ac38b871d0da2 0x22f419c80c1128a 0x235c477894303be) (w 0x2b605888751272 0x2c602183570fed 0x1b94510855f151d 0x17541258aed0f52)) (q (w 0x94c30c82c51e82 0x50419783530022 0x18a427c850509fa 0x32c1b880f90cb6) (w 0x1214568863903e2 0x83400280df0936 0xe246b280072046 0xd5c11f40c1800e))) (q (q (w 0x6c4058815d0182 0x121422d82f3000a 0x2b410a819505ae 0x19e410782288163) (w 0x1ee416c86ad0cfa 0x1e24022875b0f52 0x23c42ac8501151e 0x1406f849b1306)) (q (w 0x30632d88f310ce 0x16443fc855318c1 0x23f447f80c106ae 0x37c05884b5119e) (w 0x121422d82f3000a 0x854189819505ae 0x2862058c001015a 0x9ca060ca591786)))) (q (q (q (w 0x359400381c90712 0x1406f81950086 0x154c85140078372 0x164407e87f70283) (w 0x37c0d8800711ba 0xb5c24282f3000a 0x2b40588077032a 0x233c06088fc800f)) (q (w 0x12141798007096a 0x2c403b819505ae 0x4056800501be 0x6fc7988aa2800f) (w 0x13e44b187ba815b 0x33f45538ed08163 0xa840588631065e 0x238446988d90c46))) (q (q (w 0x181c55140c191ca 0xb0207ece29095e 0x126c05741df91a6 0x1f144c88651072a) (w 0x77c1d587170e36 0x1f4c47382ab0cb6 0x43c25780fd0b2e 0x238406086230542)) (q (w 0x30600388d711ca 0x6fa0efc2331049 0xeac38b86d11ad2 0x22c404f898a841b) (w 0x6fc05680d9015e 0xb6a056c94d095e 0xd1c11541df83be 0x79c2048407150a)))))) (q (q (q (q (q (w 0xe141c18a19150e 0x2c2418885bf08ea 0x15542ab80e91ade 0xa241458083010a) (w 0x126c3278ffd050a 0xa840ef80af1162 0x25344428959015a 0x2ba041c15d0b5a)) (q (w 0x21627c850112c6 0x243c25740ad8c62 0x20c0efc6230542 0x20e060800707ae) (w 0x24fa114c4b10775 0x20e003808303be 0x8320efc3af12e9 0x43c3f482ab0582))) (q (q (w 0xa8410880fd156a 0x3040ef83af0c46 0x3ba20efc0070106 0x1a3c16a862b17e2) (w 0x1f1453389910ca6 0x342c38b87190e36 0x251415583890cb6 0x12bc07e85970fb6)) (q (w 0x250c49f86230542 0x1c060808303be 0x231c6ce82fa8107 0x2362060c083000e) (w 0x2c44728cbf0c62 0x1b64151898a83bf 0xb7434e85dd0f42 0x295c38a8bcc841b)))) (q (q (q (w 0xe141c1820d066a 0x5742d682ab05d2 0x3f04116420d85ba 0x2bc24d8247196a) (w 0x8ae46582dd12a2 0x20c060822503bd 0x155c5108d1a845b 0x1d8403f807d01d2)) (q (w 0x298c5598ffd0c9e 0x1aa42388963015e 0xce4534860510be 0x8ce0ef815d0b5a) (w 0x1e0c11fc3630c61 0x22fa129c7d10fba 0x2bc1b480f10aea 0x28444c580d9104a))) (q (q (w 0xeac38b871d0da2 0x65411982530556 0x206a119c1df02ba 0x351406c88f52066) (w 0x298c24d8ffd06e2 0x29a4354808d015e 0x5741978339097a 0x36463a42539afe)) (q (w 0x9ce4b188250d52 0xda41238631117d 0x8cc1298273015e 0x3040ef815d045a) (w 0x8fa116c083032a 0x24dc45e87830672 0x1c1168943127e 0xbf45e6422d8106))))) (q (q (q (q (w 0x89611288e48467 0x8fe4b183f70f21 0x139401385050491 0x3cec6e2815b02ae) (w 0x2bc24d8bff01e2 0x1b445208747047e 0x16b415583ab0e2e 0x3262013c86311a6)) (q (w 0x126c0788b790aa6 0x146421683e5015e 0x1f4c2418e2908c6 0x8944598cbf004e) (w 0x9e041822d0182 0x28642b080e91611 0x1b4451080511316 0x1fc03e87170e32))) (q (q (w 0x206c05783871b1a 0x217c04d82ab047e 0x89419c86051172 0x8ca129c62302ba) (w 0x258c354852305ba 0x28642b08b088467 0x1c640748a2100a2 0xf0c03f807d0e2e)) (q (w 0x206c155838714a6 0x57442f809b0fa2 0x94c11980af0d4e 0x2332028c15d0c46) (w 0xf9424d895f04be 0x14428c89e3015e 0x304112802702ba 0x2512013c22d0106)))) (q (q (q (w 0xce428c900f148e 0x9c46b8943117a 0x2ea013c083045a 0xa841088ed106a6) (w 0x7bc8118de50c46 0x6e44a6819513be 0x10b43a68c6880a3 0x296477c85510e0a)) (q (w 0x14403b8a6901e2 0x359462f81c90936 0x37c00381950086 0x14601380050372) (w 0x3f455a89550ff5 0x250431182a10422 0x6c40038195042a 0x24a2041c02700a2))) (q (q (w 0x37c0208ef915d6 0x10603b82dd000a 0x118c27c83ef1019 0x104241845b06e2) (w 0x3c4136832d02ba 0x65424d808300ee 0x6c40d581b501be 0x1060288027000a)) (q (w 0x10467188dd1001 0x65401381b100a2 0xe3c04680ae804f 0x36c45a846d0ff2) (w 0x233c25a88ef11e2 0x1b4c33b83408083 0x2bc12389cd14ae 0x36c45a82dd047e))))))) (q (q (q (q (q (q (w 0x12d447788eb0082 0x1c4a74041919e 0x3dac3bc4051804e 0x32d438381d91312) (w 0x42a444a87a1071a 0xb7431188ff0cb6 0x37c24d805100ee 0x23f447c8041000a)) (q (w 0x23cc47784b5119e 0x1c2d6802710ce 0x9e0df82a0800f 0x2382003c0070001) (w 0x3c42fd404183be 0x12bc150405181b2 0x1aa419c82068107 0x24447f940bb92c6))) (q (q (w 0x1d0c11b40c18422 0x56452081110622 0xb741d482e90e2e 0x6ae6b682a081b7) (w 0x6fe4aa8c990ff5 0x27a41bf820110d5 0x6420efca410e16 0x1741bf419181a6)) (q (w 0x8563c5803a840f 0x57439589390d39 0x29043858420844b 0x8ce15588b6845b) (w 0x192c129c2610d1d 0x3b9c057425fa0fe 0x18c0b780bd05be 0x3b84148834f0486)))) (q (q (q (w 0x3424685832f052e 0xbfc5b340638712 0x1c2c5108a670b56 0x5be1c487170e32) (w 0x15c2058437096d 0x307c24485851f2e 0x1c2c3ac8a110f72 0x5bc03182c90e22)) (q (w 0x6544a18dfb02ba 0x23944bd8389000e 0x1c4b686250542 0x2bc3dd818e80c7) (w 0x30ec33d426190c6 0x18342c287651322 0x142c314868d0f9a 0x9b62ac8de30a22))) (q (q (w 0x176c34f846b0559 0x28444c885850cf6 0xa5c13687c10f7e 0x378c28586250c52) (w 0x1f342c2426d8ab2 0x1c6438e8a671422 0x142c288826d0756 0x2b9c6f183910726)) (q (w 0x15641308215197e 0x196c43188db0c52 0x235c46f86250542 0x18c00388e704db) (w 0x11dc1c08c2e84e7 0x20d46b780d10aa6 0x22ec5e283711022 0x126c3618ca50486))))) (q (q (q (q (w 0x2bbc2ef82970572 0x3b84057819b052a 0x8542cc8003202a 0x427c4a281950076) (w 0x412c10f886a8007 0xb7438386ad13d2 0x34624e83850706 0x3443ad876d0b35)) (q (w 0xeac0ef8716843f 0x17ac78741df8672 0x79c10e82a70fd2 0x1a7c33f851107ce) (w 0x87c3d985570aaa 0x3640ef829701a2 0x12745e68383070a 0x4ec46682dd0672))) (q (q (w 0x224431282a10006 0x25144b7909f12ca 0xe1398063000e 0x189408185310541) (w 0x2bc11c893d0656 0x3461c4803b0f32 0x954695834703a9 0x5bc57388c100aa)) (q (w 0x156450e82f91882 0x4ee1c4865b02ba 0x5f438b85b70f01 0x24f445e83391c56) (w 0x4ea0bec3890cb6 0x3440be813ba012 0x9cc03180070006 0x90c7c680368007)))) (q (q (q (w 0xa841c4865b1882 0x1c2c3dc8252806f 0x47416a861d0b56 0xd0c197838910f2) (w 0x25441a48803068e 0x3461c4861c80c7 0x1e743dc825f0ca1 0x1d6c3aa8a210d5a)) (q (w 0x47460490b0823b 0x21ec07c80cb0b6a 0x126c06882971dc2 0x200c03180af1d5e) (w 0xcbc1a18349068e 0xe2432d894710f2 0x22fc01b8acb0abe 0x24dc0e482a105f2))) (q (q (w 0x254c003894b0c4a 0x18a400188d912a2 0x2f442ec86e480c7 0x299c4c8868f0cf6) (w 0x1c5c38c871b0e16 0x157c2ae80631a12 0x18a449b81c9006e 0x254c1c489510cb6)) (q (w 0xc4a5862511b2 0x33143a94003800e 0x476003897680c7 0x2bc08e813b0ea5) (w 0x196c1c480630a02 0x2d445f580070f0a 0xc39b8003000e 0xbf477c4003800e)))))) (q (q (q (q (q (w 0x2f7c21884e880c7 0x14ba08ec0af01b2 0x1c5f580030c52 0x34414b83148277) (w 0x232c48f832f1286 0x21320bec80f0f2a 0x299c38b8a210e16 0x36fc08e41df8e32)) (q (w 0x1b444a1815d09ae 0x203c0be8d090e2e 0x47600188e50276 0x1a4c3e186cf0115) (w 0x185c3e38b430aa6 0x363414b86470c1a 0x20cc3f3814b03be 0x120408e835711ba))) (q (q (w 0x4ec48f88e50712 0x2224057408b8006 0x26443468b6d0aa6 0x47638c871b14ce) (w 0x22240578f290315 0x1b64533868d0aa6 0x175433d87b30f56 0x4741d582971dd6)) (q (w 0x33f43fb89970c1a 0x12aa08ec4810cb6 0x191c0578617020e 0x28ac14b84970936) (w 0x196c65f88d718f2 0x1f4c1ab881d0902 0x1ed2083c8d311ba 0x41c4cb817d8c1a)))) (q (q (q (w 0x120408e83570ce6 0x196c001819511a6 0xda083c13b0116 0x20045a1815d0aa6) (w 0x1894240837309f2 0xde31483491012 0x2b9c27c85530b1d 0xe2432d803702f2)) (q (w 0x4762c58372806f 0x299c34885530902 0xe2432d8d0b0e32 0x13547c585f48317) (w 0x3542bb8e0901b2 0x185c34787c30db2 0x47432484f90c1a 0xe2432d83730c8e))) (q (q (w 0x62c2408297065e 0xc09d8107006e 0xd5a0c5c08b000e 0x3e640bc41df8676) (w 0xe2401b81df0316 0x1c045865b020e 0x2ba01bc13b0006 0x237422a408b8a46)) (q (w 0x18843a9880901a2 0x43c6899053019e 0xcbc19c8349190a 0x15aa067c9810f0a) (w 0x2f443ae815d0296 0x18ac20886e5068a 0x110c38589910cf6 0x12e438b871b0b42))))) (q (q (q (q (w 0x5e46848ae70f6a 0x196c5a88389019e 0x15e409d80370f0a 0x23fc001c0070006) (w 0x33e00184b4806f 0x1a3407680551925 0x1ee40cc837f1782 0x1f1436c86ad0eb2)) (q (w 0x1562ac87a10f3e 0x34602e833d03a9 0x26441bf8bc10cf6 0x1b4c36a8a27150a) (w 0xfe448e837e820f 0x13e43e184ef0d5a 0x4ee2ac889b0d1a 0x16142c1840b0f99))) (q (q (w 0xdfc0688bc08317 0x1c1c3568a211b42 0xe341c5876d0ec2 0x3462ac82dd1632) (w 0x10fc0efc40b0dc9 0x4ec06885850b06 0x16bc083819901b2 0x126402a86530b7a)) (q (w 0xe2c1c684970942 0x22d416e8b19008a 0x156411c80af042a 0x196c46788f310ce) (w 0x23dc31282a10c42 0x23f401b80cf11de 0x19a02ac0070006 0x2bc44488a5113e)))) (q (q (q (w 0x31c4328881f0936 0x289c542879b14ce 0x23f432d88cf11d6 0x2bc42d888880cf) (w 0x1542067c4970936 0x10b421880cf178e 0x1b4c0cc80d917be 0x23f401b865b00ce)) (q (w 0x2ebc02a88f1096a 0x1b92033c003000e 0x1a3460f820f0876 0x1fe42a984010a1e) (w 0x13e41ab8b43101a 0x26446388679103e 0x1b545138a8514ce 0x120432d88eb0da6))) (q (q (w 0x19ec091867881a3 0x1d541ab89910ff2 0x33c6ef8551103e 0x3645ef842d0862) (w 0x19c2d780d10332 0xdc32d88cf11d6 0x12d447b862111fa 0x1c5d7805511e2)) (q (w 0xe00188ef0006 0xde2d185a10d1d 0x4ca001c0030001 0x304c5cf40559786) (w 0x118a033c5590882 0x121404c8e070cce 0x189439b82a1057e 0x65401f902313be))))))))) (q (q (q (q (q (q (q (q (w 0xc0dc8005000e 0x133446e8f4e819f 0x120c4b540d1832a 0x41e17287fb1016) (w 0x24b40ca88dd05ad 0x188431282a1020e 0x1c0ca80cf01a2 0x2042067c0030362)) (q (w 0xc8c47840d1859e 0xafc577806b0132 0x189416b84850542 0x23ac47e88f7175e) (w 0x6540038003019e 0xcd415483aa8007 0x36b415b88ba819f 0x4ce68083c8820f))) (q (q (w 0x306209dc5251a01 0x5f460d41b186be 0xcc1c4832f0cb2 0x1aa4466900d181e) (w 0x197c29481168067 0x45e004801314ee 0x5f611081d3038d 0xc720dcc38d0449)) (q (w 0xb7477c815502fa 0x71e0f081da82fb 0x21c3828a110ae9 0x21e0aa815902fa) (w 0x7c01086db0639 0x22f40c788cc8043 0x217c4658a6302ab 0x25ca0edc57900de)))) (q (q (q (w 0x2ffa10ac93f071e 0x8443a809f010e 0x8616e80f1048e 0x8435085010455) (w 0x2bc0ed82150c46 0x202a010c57900de 0x3b7c4b9846d011a 0x3ec08281c6810f)) (q (w 0x251432d8942811b 0x1e6c4c5809f8ca6 0xc7438287010dae 0x357c70f8da503f6) (w 0x209406c8b530c0e 0xb7404386230542 0x258c16d86a90b2e 0x862d6806f0042))) (q (q (w 0x2384043cc2511cd 0x8447288d70162 0x2b2c5cb40218af2 0x207dc57901aa) (w 0x156446640218042 0x22f47c7849b178a 0x2bc2bc806f14c6 0x200419f8018820b)) (q (w 0x175c0ae85010462 0x1bc15e835b20d6 0x2bda00cc0f10af2 0x12143a6846307ca) (w 0x20418e87db0e0a 0x3c40ca82470516 0x8ec35041db85ba 0x1bc00c82a103b6))))) (q (q (q (q (w 0x840828579032a 0x2c40ce4019815e 0x2bc08280f10032 0x26ac57d40198af2) (w 0x2514082c65b067e 0xc920edc9431002 0x2f346fd8559067e 0x10b40ed815d173e)) (q (w 0x3ec0058b53011a 0x6546bf882501b2 0x1aa416e84f907ee 0x64010806f12c6) (w 0xc5c005808c8043 0x36432d855901f6 0x13e40ca882511ce 0x1bc00c89630d52))) (q (q (w 0x8446b88e511a6 0x8c42eb40198002 0x2bc0a0805a8043 0x245c236823f1016) (w 0x3b7c49f88e112e6 0x64037894d118e 0x22fa07dc2a10c46 0x1bc0a0c6a9140e)) (q (w 0x1f6c3978c98842b 0x87649b84810102 0x2cdc6cd868b12a5 0x154c513879b1686) (w 0x27345c484f90da6 0x8740ae849b048e 0x3ec10a82a101e2 0x2c227421d8032)))) (q (q (q (w 0x11b429a88031052 0x24dc0e4895112a6 0x8740578825047e 0x3ec10a81951afe) (w 0x237479b421d8032 0x126c47386f30fee 0x236411f80af11ae 0x35fc10a821d11ca)) (q (w 0xa8400c819501f6 0x377c46640fb8002 0x26c057881b0936 0x232c45f88bd12c6) (w 0x85603786a91166 0xcfc77c87070309 0x209c4aa88010a12 0x3c416e8945126a))) (q (q (w 0x250c49b8185920e 0x10e425c8168843b 0x2e24202859d03b2 0x91c4af8cb509c2) (w 0x87410fc15d0936 0x2efa112c2dd01e2 0x11b424b8803089e 0x24dc0e48951196a)) (q (w 0x2c741e58597047e 0x89405783f705b6 0x3ec13d85ad05ba 0x319a115c019042a) (w 0x16c4aa85530bae 0x94e37988e68477 0x3c424d823b0fee 0x235c46c823f015e)))))) (q (q (q (q (q (w 0x85411588d311ca 0x5740c2422b8032 0x3c41ad906b0392 0x95654689368477) (w 0x5741ad80d91d55 0x85411d80af04aa 0x3ec11582bd0032 0x234c18a88d8842b)) (q (w 0x6411582bd042a 0x1da200cc00101f6 0x3ee1e583d1078a 0x8564a985351051) (w 0x8ae078905512e9 0x23841158309015d 0x188c4a688c7127e 0xa94352422b8542))) (q (q (w 0x2bc54790551442 0x3e3c46689630ab2 0x65435488bf117a 0x8ee03780190456) (w 0x1c1c088815902f9 0x140c3b68761091a 0x209c6a988010dc2 0x1f6c832804f08e2)) (q (w 0x21d449c893f128a 0x532088c0f105ba 0x415483c88931aa6 0x4460788111048e) (w 0x536202816903b1 0x257c65a84390972 0x126c123847f1712 0x44449b81c9128e)))) (q (q (q (w 0x3c42f882bb055e 0xb7413d8195015e 0x36bc2d6823b0612 0x44600c806f0456) (w 0xa6c1a58d531ba9 0x3c40dd849b09b2 0x1bc45988d7015e 0x36bc088830911b2)) (q (w 0x44600c806f0456 0x20bc078893512e9 0xdf411f895b015e 0x188c83188c711c2) (w 0x44400c806f0542 0x19643d286a482b3 0x206c2b18c5d1712 0x22f404d88cd0936))) (q (q (w 0x209a0b4c19500de 0x241c4a2895b126a 0x5a416e80f1043e 0x2bc0ac827b0b5a) (w 0x56600c8111132a 0x175c40e8df118cd 0x22cc4ad849b01e2 0x2bc0ac88d311ae)) (q (w 0x640378111132a 0x22f482a88cc8223 0x6e41bc4159917e 0x7f44a2866306fe) (w 0x194c0e982870406 0x56416e8237207a 0x1b54513879b0e06 0x249435288710da6))))) (q (q (q (q (w 0x65403780af0966 0x2cec22541699f8e 0x1364352819c82fb 0x12cc0b4892511b2) (w 0x337c2cb817d015e 0x1bc30a889d0542 0x35ac59d85e3032a 0x6600080190222)) (q (w 0x202a088d0171299 0x326402d87e3035e 0x24fc85185530222 0x188c4708973122e) (w 0x1406f806f00ee 0x51202dc2a10032 0xbc01590350f1a 0x3f2a015c5d31b06))) (q (q (w 0x8da0a2c0f10516 0x1e8414581698e0e 0xf940158597207a 0x6cc064836d028a) (w 0x24fc4a680910936 0x65431188e106fa 0x6403b800501be 0xae02d82a100de)) (q (w 0x126c064c5630cc9 0x24fc4178975028b 0x188c470837d0367 0x16c80f802b12b6) (w 0x6400280df0542 0x7b4006402b80de 0xedc15a82bb055e 0x246484a89a280b7)))) (q (q (q (w 0xaec6d682930412 0x6e649b80a309ce 0x243400682bb1075 0x228a006c34b1aa6) (w 0xcbc71e89891496 0x6540dc805b001a 0xb7400280df01e2 0x1ad20dcc06f00ee)) (q (w 0x1b7c04883cd004a 0x1bc03b81950372 0x238404388d88123 0x24447288d70162) (w 0x20ea043c02b0032 0xd9478683eb075a 0x21c02d836d06d6 0xac00c8195073e))) (q (q (w 0x3264241872e810f 0x25540d481288123 0x65448388970fb6 0x354c48681f88373) (w 0x7520f6c34b12aa 0x15c11082f104ae 0x3be459b837f2162 0x167438386ad150a)) (q (w 0x228c72d874f0e92 0x37c07884f907b2 0x57403b82dd000a 0x16240ee87fc80af) (w 0x428c1e641d583da 0x15c2c781d50aa6 0x1dc00280df032a 0x20720eec27b00de))))))) (q (q (q (q (q (q (w 0x6bc0d487f712aa 0x6e20d4c8d30fa6 0xac04881a903ba 0x256a0d7c019010e) (w 0x7e62eb815d120e 0x241c3ed895b18c9 0xa341b68cb083fb 0x7f402b858f03aa)) (q (w 0x21c04881a9035e 0x1bc0ca802b04f6 0x15f4451402b8032 0xa3c197874d174a) (w 0x1dc00280df00b6 0x289c4be408780de 0xa2c11b41a98e02 0x268c27341a98352))) (q (q (w 0x5740e49065212a 0x6a406f41af832a 0x1bc03b82dd000a 0x7f40d785d683fb) (w 0x1afc16690410c32 0x6be00c802b0542 0x640e681c903f9 0x20ca0d7c1af0542)) (q (w 0x3ec41cc85d50496 0x90c6af883b0a76 0x289c59b83790296 0x3be40c387010f66) (w 0xed45c0832f0702 0xb740d782bd00b6 0x1bc03b80f1032a 0xac00c800501be)))) (q (q (q (w 0x13e402f87ba8297 0x1e2432d8bfc80bf 0x175446b88e511ce 0x12147e38bb303d2) (w 0x6dc3e982cd00be 0x6540a588d90996 0xac00c800501be 0x17e16e81a88033)) (q (w 0x400c82770055 0xd2c4868f328033 0x5743a9402b9aa6 0x384033414b8032) (w 0x25bc482802b1012 0x414a015c1950c42 0x384256880b0a7a 0x19c0378c8501b2))) (q (q (w 0x25644ba804f105e 0x32ec689802b110a 0x1bc64282dd0e6e 0x81c37a402b8ea6) (w 0x2e24513859d0872 0x13ec27f8cb509c2 0x2ffc123849b0da6 0xb7401580af01e2)) (q (w 0x1d4c0378c8504f6 0x400c814b0e6e 0x21a015c0191302 0x1d4c0ae80010576) (w 0x640ca80a31302 0x1dc00280df01e2 0x6439b806f0056 0x860108cd68057))))) (q (q (q (q (w 0x82027c48505c1 0x425453d402180de 0x76c15e8d6b1186 0x8465d85d70462) (w 0x86000802b02ba 0x37ec11885b319ad 0x4bc070806f1596 0x119c2c3858509f2)) (q (w 0x36841978a7b05c2 0x7ec1bf870f0e06 0x2bc14882930486 0xd6c14780f11422) (w 0xac15e806f05ba 0x8600080210032 0x21e010806f1f1d 0x13c453d84c91a1d))) (q (q (w 0x1aa415e88c30d0a 0x145407a40a380de 0x2f1400e807d0152 0x136c2788497008a) (w 0x217c466855901b2 0x36405188cb0d52 0x19341bf401d80de 0x289c533805d0f9a)) (q (w 0x11ac36984990dea 0x6645c48b9f08de 0x233400e85590882 0x18a445e804f0fa2) (w 0x230465d802b057a 0x7603780870042 0xc2c0a18b070851 0x8c415e8b13073a)))) (q (q (q (w 0x1a946b18cc114f6 0x5640ca806f01b2 0xac354801d015e 0x403780211976) (w 0xa8431289a6803b 0x7d454e8f328043 0x189440489051aa6 0xa8407082dd032a)) (q (w 0x11600c801d0056 0x8402290570331 0x6400e82a105ba 0x7415082f70002) (w 0x72400ec01900de 0xe0406381768043 0xcf479383330d32 0x4bc6d086b712a2))) (q (q (w 0x12c428e87030e4e 0x1f74418870f00fa 0x7ec02782e106fe 0xa4414988290486) (w 0x38405788030462 0x1b3407880e701da 0x6415e828f06b6 0xb7443c89471216)) (q (w 0xac00e806f117e 0x744a58f890042 0x41ca00ec0010032 0x32ec5c0883b009e) (w 0x860378195057a 0x26420d803d07fd 0xb342428fc708c6 0x18940028fa50fc2)))))) (q (q (q (q (q (w 0x6540db80210542 0x11600e802b0032 0x1144a580211f11 0x760158019003a) (w 0x74010c01916a1 0x239c32d8b1a8057 0x299c2a78b090876 0x16143b087631442)) (q (w 0x4bc47288d7200a 0xa4c23388310a3a 0x20740cb807d05c2 0x39c05787f70462) (w 0x234c07880ed01c2 0x446c88b310c6 0xa8415e804f0fa6 0xac00c88df0c4a))) (q (q (w 0x2392022c01d00de 0xe0432d8a7b1186 0x191c30686930d1a 0x239c2ac858508ce) (w 0x1b44533876111ae 0xaf400088d90da6 0x189415081a70056 0x21e00c801d11be)) (q (w 0xcfc47287df025d 0x16143b687070636 0x1fdc31b8559015e 0x235c06a823111ce) (w 0xa4c233847703f6 0xaf4022808705c2 0x237c46986250542 0x236403788b30032)))) (q (q (q (w 0x3e22015c02b003a 0xac29584cb001a 0x236400c88df032a 0xfe40bf400d803a) (w 0x2b8c23d816b09e6 0x148c2c9858f03fe 0x3c417e80af0122 0x1bc64280d9001a)) (q (w 0xe046a6401d8032 0x1b4c5138351166e 0x24340f680d50bae 0x1e12015c019001a) (w 0x241c0474045881e 0x21e006815d0bae 0x14841a8866f161d 0x11415a8e010f1e))) (q (q (w 0x3408d808706b6 0x32ec00e802b05ba 0x5d204cc0210032 0x89410e815d008a) (w 0xb7400c800d0af2 0x12e420286f4808b 0xdfc239843900ba 0x1e6c2708b8912be)) (q (w 0x1b4c123849b144e 0x1140fc81990ea6 0xb740158099015e 0x32ec13d8021001a) (w 0x1bc642801d0032 0x3e4c5c9401d8032 0x2602010c06f0d52 0x202a00ec019003a))))) (q (q (q (q (w 0x2015c62100da 0x2cbc148401d803a 0x3e24022c481057a 0x6400e800d11be) (w 0x1bc01c802080bb 0x12044ab82fd0902 0x86006801d0676 0x21c4a18185015d)) (q (w 0x1bc0ae8f8f03f2 0xa1c7e74039801a 0xdfc18e8381065e 0x18e16e8b3700c6) (w 0x23c40d8c711199 0x2a3a036c33b00de 0x1aa40578b430aa6 0x1c0c03188bd00da))) (q (q (w 0x1b545138a8514ce 0x255c01081990da6 0x1bc006833b0902 0x8600e805d0072) (w 0x38541618ccb04a1 0x185c21880450c8e 0x3424080190042 0x6e200ec001003a)) (q (w 0x2d440ae81f90122 0x8600c800d003a 0x163c0ee8e0b1e59 0x15c04881d51c06) (w 0x8402f89810ea6 0x3400c819516a2 0x7403b800501be 0x9dc006401980de)))) (q (q (q (w 0x22a006c0010032 0x40f200cc2fd01e2 0x22ea00ec0f3156e 0x36b42d38b81045e) (w 0x8613d82bb0526 0x276c4438f6f10f5 0x239c59888e08073 0x2162022c8d70fa6)) (q (w 0x21243e588531662 0x275c3358e4080af 0x215c6d7842e80bb 0x211c4b184f906ee) (w 0x31c440984530696 0x1d8c3568a2114ce 0x26c402b876d0ec2 0x188c42882a10042))) (q (q (w 0x1bc00088530c42 0x1fb202bc8591092 0xe0442b890d1b6e 0xed419788c31bb6) (w 0x32ec15e83b71702 0x17e42886250542 0x2c082808d0fd9 0x14d4409882501b2)) (q (w 0x14040c7400b9092 0x20dc00580af00c7 0x2e0068849107e 0x12cc327892520ed) (w 0x215c0be85e3015e 0x20dc02f85ad0016 0x20fc02b88591092 0x212c8248001001a)))))))) (q (q (q (q (q (w 0xc1c6ad400b801a 0x2b3c4e0884f0ae2 0x5b457f80311c26 0x84335805d0346) (w 0x1bc4c081a113ae 0xc7c05b8f5680af 0x275c0d0827b00de 0x1d5a02fc1a31976)) (q (w 0x36bc45d8b811eea 0x6844eb8cbb00be 0x2fcc455877080bf 0x221c3b8406d87ee) (w 0x199410c882f13b6 0x1b4057849b0c9e 0x221449f837d0ab2 0x275c4a6897511c2))) (q (q (w 0x1bc02f82a10c46 0x15e00080570b5a 0x17415e8e130345 0x36443b5406d80de) (w 0x9940ef4087910e 0x160c2c28d05088a 0x1b3450887b902f6 0x1994388870b0932)) (q (w 0x20b47d9853f0f5e 0x22e49e855911be 0x1daa043cbf3010d 0x15fc4ed808d9ede) (w 0x221c04380af0c9e 0x237c44082dd0116 0x449e894b0ab2 0x1b4150862512de)))) (q (q (q (w 0x2d2043c0570c52 0x71a045c2bd1976 0x2461fb88ab17ce 0x37bc44389c9145d) (w 0x2514448819b0c9e 0x224c33788308133 0x12cc29d8ef708be 0x2646d785e31e0e)) (q (w 0x2442d6862900de 0x21dc0e880628133 0x221c4e480a38eea 0x30c41340a9815e) (w 0x2d646b89430d42 0x1994419881500c5 0x2d424d83a105ba 0x18e05780a91596))) (q (q (w 0x17e420b848b088d 0x12cc10b853b1dee 0x1bc6d785e31e0e 0x16b403180988153) (w 0x18e0058091015e 0x1bcc41480391005 0x254c4a8849b0a6a 0x2a403188d9126e)) (q (w 0x22c0008091015e 0x18e0058057010e 0x24638386ad1ff5 0x1d6c3b68a19098d) (w 0x10b431b82dd0122 0x68423284670292 0xc457f80af01b2 0x18c5f989db0346))))) (w 0x21c000808b0542 0x5c00b00ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,16644571167),(2,1761313),(3,136354945564703),(5,1008912982111346720),(6,1581087),(8,98967590600851),(10,58034269170234212299620385),(12,1013429216861216791),(13,8486186900221437157409),(14,503637012764459445047401273813714778341386),(16,12953444497),(18,5030423856781267796783771928715319),(19,127005875159086),(20,127005874454574),(21,846844687477342010843352195127),(22,569517707961641409315949715604),(25,5050916748230382974608704941768736),(26,1040437077709955105),(27,208915598712892),(28,1008893738242744416),(29,1035928528602734689),(31,8486511185786645037089),(32,5030631862748202336551914992779296),(33,1008911880250933281),(34,12987588770973440491552),(36,869293695807348895),(37,14429708445),(38,594245979606659890366843715615),(39,1085467577567010961),(40,126997284249623),(41,309514329630174497402702463008),(42,596749967690269134950028804125),(43,1080987068824543264),(44,1414163272303001611),(45,8265010640916776730657),(46,1035927981598695558),(47,8855477593009124794483),(48,1008893188419813409),(51,37782510941167465194053654),(52,132506654949577),(53,1085491219214647472),(54,1085493966986928287),(55,1581239),(56,33800682143498843958449921802457903283449052364834),(57,116561790124177),(59,12214255649),(61,6509830169),(65,9150666051479267631150),(66,127001713975385),(68,594245979606659892016111157279),(69,132506654875823),(70,69519101399605880581832806),(71,123709488119965),(73,711654507394056225),(74,2332717292898298866860227270467606),(77,123707273224246),(78,39879111664373728429390281215785910278),(79,13651707570481152081970),(80,1282428976984032725543442498211747406125645841),(81,5030399101909970663308831400583200),(82,5030592236877409381637259459690528),(85,1013431425616298014),(86,69819930703770761120120864),(87,1753174),(88,1117019716214005818),(89,67797768039999964398932169738355474454),(92,284755831075917288663247339551),(93,571996610391573586907226447931),(95,8707912668511236317354),(96,69822624248208382640603270),(97,309521584070576445756839034909),(98,9187564043224032452788),(100,4612095891077415190557),(103,11806425149669825126432),(104,1085491215791521816),(107,8855446067260836151329),(109,86062534449152447851824828839845156601116689093091346),(110,1080969474289303585),(111,14362001441),(113,7084234319280879165463),(125,136355549864131),(126,74962256293717610679623825),(128,1035927981263085614),(131,100617394970769),(134,114852565094406978030247963),(135,123707340480647),(136,1080987063388184667),(138,72541415948643554036957296),(139,1121514517802959006),(140,16711606407),(142,40047557459937898337490874703765004320),(143,105563787100206),(144,19109518646423085496001461745950605337),(146,3166841946426044148029137236295895989476368410),(147,247603725516224686323537100806),(148,1117024659453141020),(149,8519206292509740666384859980562462),(150,1008911880116715553),(152,75264524664630714949877933),(153,9187564034979037544642),(154,132503030833198),(155,132503030603822),(156,1008892084880891931),(157,136905372655817),(158,1121523314097201198),(159,1282433060372415482014186588631965640765464602),(160,132503365746742),(162,37783175023969513712795677),(163,1116978477548396571),(166,30831298194893082880213063),(170,3691698164114307457820413336502304),(172,4543710396152101366515728780615702),(175,14942272559708702466054),(177,37783101264017565484982304),(180,130870463116266168224366623),(183,6510963002542203947807878729392159),(185,517287690242628605853346771535619414253600),(188,309521584070535900715809177632),(190,136905372786903),(193,767611684168065468537604784168),(195,1072109273214080734491128037431),(197,63145469517484062153555043572781842464),(198,123157584338977),(199,2535600816706162257166770865717280),(200,66498779238543056822280332),(205,1117015867252506713),(206,34760196378635488282804246),(207,131954281537600),(211,126455582662714),(213,1085494516071407662),(214,5050916748231932676825507436077208),(216,136901480013993),(217,72541305079004283500191794),(221,67704089045920786837405718),(223,68010194794519214710562849),(228,123151745015835),(230,9664471073),(231,87421711753262),(235,1121528813869981841),(236,23757373539),(239,33853944740284237334806572),(240,124804368777350),(242,1008889883777048600),(243,14905419600110310195234),(245,6368961371981203983421693099384878),(247,1008913531800895521),(248,67706930159792552986853409),(251,71947000857815462659191851700164231190),(258,37361029557394780168056576227783341733437218488351),(261,4543789635498434097596882393235481),(262,172866049626291125017397218024846268452603669332090897),(263,114859537981668596111482906),(266,554644290171445366270145814583),(267,819750800968704134),(269,1035927981128999046),(273,71946777714161043026866710741162213408),(275,11437526309087280939033),(276,127007217737813),(278,1022591367418737079345844994074),(281,4169401060404111015953),(282,594247792442099596583349182496),(284,3894532165485191297845280232661024),(286,5030631850959625915637973905571870),(287,127008694264002),(288,1121528813870252205),(291,284753715345052498620269723679),(292,30830265051093924579459078),(297,36574249186337737182470169),(300,7158106903557298151558),(302,14315123814493904920648),(304,41210611658959730244828730998793912352),(305,58034195018417962018398230),(308,103915929821352),(309,58034306113266904227463232),(310,2765620475039357668203515561168394067154255904),(312,111062554067111),(315,1974497),(316,792352958149339777467081490464),(318,6369444173129812637842476311650351),(320,9150553421901131235448),(333,554644289064492082165188911126),(335,4575161866133491146774),(336,1425454),(344,8264938578374802260001),(345,1085497266528444589),(355,299616248522718419313334919194),(356,777501305156404365060546715674),(357,136904768725208),(360,16107724847),(372,284745856294081232413839851546),(374,9150301219222755262584),(375,15503909059),(378,114859759342597481028821024),(379,126456051449903),(384,453134114898949621847144275996),(385,37782510941170765541007391),(388,16711999703),(390,1396198901304148006),(392,1823976541990764550),(394,132506252230832),(395,614064202946775497104503005216),(396,878308042021896360),(400,3164365419753731018449847020945437),(402,8892308042857931833368),(403,69519064258371369843417120),(413,16175079619),(421,106114617548957),(422,100617461899411),(427,1085491218274820249),(428,3579439765654531617179110517549393493321203744),(439,1121523315305160857),(441,4888575735319791783350985038454816),(442,8560329705972183736494),(446,1080963973845483571),(461,2535585957496681918855927258431520),(465,12618009843415447429145),(466,106114684674217),(471,571983611118188938019704406047),(472,1121498024323154010),(476,15100772497),(478,107213860454534),(479,100615985537088),(480,1121523313090658473),(484,116561924391106),(487,1040432681274490926),(493,15101141127),(495,1085482417483276319),(496,8892344040315849678878),(499,1824012830304206920),(500,1121528812326428718),(505,36574286205931623916429337),(509,16174653486),(510,111829918476949987696984103),(511,1035945575462789254),(518,16926990841650492131721241),(522,36573585072016539659739153),(527,16711819465),(531,55616786497414924738887814),(547,9187564043223227007144),(548,74961887183172657987985472),(552,130306356625602),(553,7121231429258632699934),(556,14362787926),(557,1704131),(559,75264155603633600939819095),(574,136905372827849),(579,19647258443769736931442730),(580,12987070831177367224352),(581,9187582042779671871669),(584,1085494517279367214),(586,1008889889078853665),(590,299616248522722925113529073690),(593,1013426478351188166),(596,2332717292293651395036583345496090),(601,136905372573890),(602,105557411487771),(605,1679505),(610,2535600816706162261670369016897568),(617,792354167776081625900378226718),(620,963853889651286074),(629,100615985487918),(635,1837523629186318408),(646,11611021358),(653,83569393803297),(665,8265109706363072757856),(666,37783396492986988307603485),(667,1121523314298642585),(669,132506721984685),(672,1008911880117485601),(673,16108011567),(674,711652313672458273),(676,968361341193633916),(677,240188176272891670371462545434),(685,13023919280029776404550),(708,123709555228829),(722,1035939524524425263),(725,94905288935630121780789279),(728,1769969634775760968),(730,569517102945257196904988704902),(735,1751918947952836614),(736,1008889889078911009),(738,12282224787),(739,284754017687187866718277197846),(741,94906284942713212645924888),(742,968386083359498375),(755,1085494517749522601),(759,8744801653059095150758),(761,9187564044322805768351),(763,614090803558139176332473483398),(768,1008911880117420065),(778,1121528813870129327),(781,116010826260627),(783,131957301805228),(791,702640713217032225),(792,36574175444400737622622240),(793,14942272545964605792262),(796,16174424203),(797,1085497817961980074),(799,864778000343892001),(807,2332729673507802052770283804442656),(810,13651113095329869389874),(818,37782326473739374294351901),(820,69823399047483876339875895),(821,126456052441227),(822,3549661868815204458824508392079386),(824,95669055742111),(825,12886179901),(832,616564265231213465769741877280),(843,126458200146054),(845,284745856257174233466464870422),(849,15089887040847405711394),(850,963870386419859479),(852,14564114486),(853,1670888794243072032),(854,3547451),(855,37782916774058281973399612),(856,74960558977053760920043654),(857,856729468851143229779579912251),(860,614090803557945502307043065990),(863,132506654679185),(868,126454440779806),(870,3514653),(872,3383583),(878,34760011924706101771321366),(882,4132561611054912176172),(883,74960116147105199498666038),(885,215511796072494),(886,8486511185786510819361),(887,128105185665196),(889,37783396492984790827851801),(892,9187311809207695777850),(893,284755831075917288663650066470),(894,1121520015294005401),(895,11843201539279130345503),(899,3547447),(900,2535600816705977789725482202652727),(901,3383611),(905,14020088512500852293692),(911,3547457),(912,3187043),(914,67706930105748257946779681),(916,3219811),(918,34712057819312087065533747433459632737751801389090),(921,1558296054712647751),(922,594258371096455074197872984096),(923,131956832206944),(925,103367400765086945107173401),(926,136354475212893),(927,1414215499172503594),(931,3383639),(933,284755528881373903497283764246),(936,4543636122773313423557492587774007),(937,16108011610),(949,1035908187906162790),(951,104576695600647841765367834),(952,1080944184179867760),(953,8357145113593232685493246939848736),(954,1116972981198831736),(958,19732301641940548641278965173908237027207383588890),(961,36574175444400187866800160),(962,136355549855864),(964,124829265238709666251997271),(967,75264635363109005894017224),(970,37783174906860529969782809),(974,3449203),(977,1121520016837673154),(979,15503990985),(982,13960323270),(986,37783211994006760236449824),(987,1013427026764472460),(990,11806208973589243494429),(994,3383667),(995,1013429226861772953),(999,121510599155912),(1004,132506990272657),(1007,1121515618656944322),(1023,136904768463029),(1027,1121515617918664857),(1035,1445719259778662482),(1042,15503909014),(1045,869293696008708231),(1048,132505379938498),(1053,810744701695393960),(1057,1008913531800780833),(1070,1704141),(1072,1121520017106026653),(1074,80273610948666),(1076,864771402066083904),(1078,1302555),(1079,1950089428668399638),(1081,98967590625448),(1083,80273610948698),(1085,1008886590141939808),(1086,8523269561548874702986),(1087,123617277192009961460531234),(1089,1121528813870047385),(1091,10671595659),(1095,104580053358461655569883162),(1100,72542633438249967421751326),(1102,1121528813870391490),(1104,15435513903),(1110,1085474174905213096),(1111,15975443353523980795952),(1112,9150666047630171045977),(1117,98967791960232),(1140,96723216235200369814011936),(1142,98967926169768),(1146,116562259886225),(1149,9187491968587698249873),(1153,15503908887),(1156,12986944724889504055321),(1162,8486326530504804843567),(1164,98967590600871),(1168,309514329630138468605683499040),(1170,9187523495984113393817),(1173,873803891430621217),(1176,8892375600152152965314),(1177,1121520015293784209),(1178,37781108803955435071840278),(1181,9187564043225978699970),(1188,1121520016233693378),(1191,131954281734208),(1194,123708078530713),(1197,136904298741917),(1199,26297162157928485549760538),(1201,15503917271),(1203,1121523315238338754),(1208,309520072249075010235386822685),(1211,1035946124077113441),(1215,131956831666206),(1216,16108011694),(1219,9150621011629736509529),(1222,127008022913183),(1223,9187564043223428407471),(1224,3449209),(1226,136904701649111),(1227,596758433233301089616807788576),(1235,126450682552347),(1238,2892091),(1241,87421510426771),(1242,127008022642771),(1243,1654855),(1254,86441553801713007995387935),(1257,16174858385),(1259,1302675),(1261,10671562887),(1263,1008911880251637793),(1267,118209782210714),(1268,11437526296992653131814),(1270,11806479192865622130736),(1271,702645114417717281),(1281,309521584070576447957808676896),(1283,16175079640),(1284,14429708441),(1288,3514721),(1293,29319845686869884500394006),(1294,309520072249192106574746091552),(1296,3383643),(1299,3416379),(1300,2580767),(1301,37783211917454912755327005),(1302,29319845686888028321480733),(1303,80273610948732),(1304,716158662817660986),(1305,8892204438073652748433),(1309,15436054641),(1310,29319845722916825407553568),(1312,3383607),(1314,1670871199909281824),(1315,309519768837001462063827255318),(1316,2398324453952576544793),(1327,11806461178467179749408),(1329,9150593984536427307062),(1331,3416445),(1334,132502292406318),(1336,16107143215),(1337,118211795427475),(1344,18136064257745605194104854),(1350,132506655138007),(1351,12765664863547799822362),(1354,1085494517078286505),(1357,1843405),(1362,16108011715),(1365,85766269542459),(1368,105558955417664),(1369,12987052816778589241376),(1370,15503745190),(1372,972895731307430035),(1379,1008911879848984609),(1381,15033663581),(1384,15503851655),(1389,3039553),(1390,14430109831),(1391,118208171557017),(1394,1116998272919207993),(1395,37783211921949166198521888),(1398,37783396497499936803749944),(1406,1116979576859156510),(1407,13959880839),(1408,13651153631026661179442),(1413,1116976274834137143),(1414,11409866798),(1415,9187559539076260069576),(1416,85770228949019),(1419,100615985512595),(1420,309521584070553912365539541018),(1422,1622155),(1423,96718529974000387191210001),(1425,7084369466306188484638),(1426,1116999922856960055),(1435,11585073225236054728730),(1437,136905372786883),(1438,127005338443921),(1439,1085497268072218825),(1441,132506252443864),(1442,1040455769877454919),(1443,15503802503),(1445,15503851721),(1448,16108011578),(1449,15503909066),(1452,127005942538409),(1457,106114013339694),(1459,12765561280206010277919),(1466,11745411211),(1467,7084369463005371957271),(1472,12953493680),(1473,972895731307700371),(1480,127008022642834),(1492,1121520016703504534),(1494,36574286124867380379582496),(1495,131956831944768),(1498,29319698144468883111936022),(1501,1020135437826175645975857856537),(1503,127008023134358),(1510,16926990841650492131721238),(1516,37782916774043986778521632),(1517,309517654397557380915957006361),(1519,16175079626),(1522,309514329630138468605683433504),(1525,16108011644),(1529,14429708423),(1539,284755528844462396549617623062),(1542,127008761045127),(1544,1704075),(1555,1974477),(1558,66498779238543056822231180),(1560,12282224793),(1562,36573843362462369485094944),(1564,15101239504),(1569,1121528814205984976),(1570,136904701657289),(1573,864776896872423488),(1574,596758433233301074223644999712),(1576,10470252679),(1578,132502560841774),(1579,1008911879848280097),(1585,12618090910408166268998),(1587,27808651527870649867649046),(1589,1035945575999668358),(1591,309521584070535900715876286496),(1592,940939013525403965817992208413),(1595,37783396492986988307562525),(1597,132506252296263),(1602,131956831862838),(1605,12282224775),(1606,1121528813870399686),(1607,36574286079816538886766617),(1610,1121523862846480534),(1613,136903694680181),(1622,11806353092076122865689),(1623,859185701154617269142688104474),(1626,284755831075894770665110487071),(1627,132506252288153),(1628,132504104698001),(1629,12953444525),(1631,1116998272918437945),(1634,37783211944481459865616416),(1642,136355548954671),(1650,127005875232903),(1652,1950160347839463456),(1654,118208171556999),(1655,9150404801458388541468),(1658,309514329630174497402702397472),(1662,1116976274834145337),(1664,136905372664009),(1668,11806479192865622130720),(1669,11806479192865622065184),(1673,131956831805579),(1679,10670530583),(1680,5050916748228279694518374927654944),(1681,1121528813869990061),(1682,86441553675610017862246425),(1686,117269494144196338226946082),(1691,1121515068766748853),(1698,29319808829438023770046493),(1701,13624541359),(1703,1035927981598785670),(1717,136905372475561),(1720,8264825944946160115767),(1723,9150449851754554531870),(1725,132504104591530),(1726,873794544776331398),(1727,195),(1729,8523413684433464967302),(1731,87421711728779),(1732,1085497815009271964),(1740,8486326528305781686406),(1741,111829918476942290041921591),(1744,11437499272096421175334),(1748,96718677547955175890878481),(1749,1121520015293997209),(1754,1085493968396435590),(1758,1085466478122246234),(1763,1008923974476701785),(1765,131954280759343),(1770,98967590600762),(1775,37783396492986989851140125),(1776,37783396492986990186684445),(1777,36574286124867380446691360),(1785,1008911880251736097),(1789,136347495702621),(1792,16711868617),(1794,127005338452103),(1796,14832705692),(1799,127005405601927),(1801,96768768532615),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,15101149329),(1813,96718677800160054364004384),(1817,11585046203638290464813),(1819,1117015863091470423),(1820,8597218683922435883142),(1822,1117015867252736089),(1824,96217066455174),(1827,8855301933380122583070),(1832,7121294485151041167390),(1835,9187564044322738634842),(1836,9187347845151808798750),(1849,128106460790951),(1851,6789108968389319221384),(1859,100615985537171),(1865,100615985512601),(1866,132502762266769),(1879,15436791947),(1884,6715326496793754263686),(1890,15200680130468276559932),(1895,131949516464240),(1896,8523269561548874834054),(1900,13960011911),(1905,103367622207080622914215958),(1911,126454441320478),(1912,136904768422068),(1914,9150598488137800417432),(1916,11437499272096421175318),(1918,8523269561548874703005),(1926,67706967188404633487999009),(1934,1008905284121591904),(1938,864774697379110967),(1940,963857191876902935),(1941,132504104607790),(1945,1035926881885814886),(1948,132506721845393),(1951,87421510426759),(1953,11806208974138932191257),(1954,94911671369464737698267180),(1956,12654984380961251581974),(1957,126458870366255),(1960,106115489980561),(1964,11812552750),(1967,11812519982),(1968,1622187),(1975,87421711753363),(1976,96768433111086),(1977,15906660560),(1982,11806208971389213605905),(1985,1121530463808970936),(1987,1121530462734844057),(1988,1425511),(1991,100059182260251),(1995,14020088509750865256508),(1997,15436054575),(1999,393702715667657787947958591520),(2005,85770296336442),(2007,95119165497390),(2008,1121528813870096557),(2011,27381252195),(2024,12987052816778924843040),(2027,7084234324780115484736),(2030,136905372278929),(2033,127005875322926),(2035,1121530462130839705),(2039,12618550336945597931607),(2042,79171347521552),(2048,5050916748229497179612395948212254),(2052,37782289463144991374442527),(2054,1121528813870317752),(2055,963870381855465495),(2056,15571148995),(2060,9150296712869919252510),(2063,127006680727726),(2064,702640713217089569),(2065,1008911880251703329),(2066,113643491624268673533354039),(2068,1121515068766724249),(2072,8855446079355061403737),(2074,9187437916593593720982),(2075,8117526762517462982796),(2076,8892344067806391935129),(2078,111829881506892948957519927),(2080,132506990280849),(2083,126456722620463),(2084,123155906273310),(2089,1080990364205138054),(2090,2535585955985303265378411156332566),(2092,1080944184179867695),(2093,131956428505135),(2098,98967590600794),(2106,1116978477548707933),(2108,963853891463290969),(2109,64475265903537215234865257122017591328),(2112,9150296712868308394014),(2127,8321753115),(2132,916113412467674390415538610231),(2133,1589803657770450986),(2136,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2360860 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f2031c0d91769 0x15e037800d00ae 0x20f4036c06d1f11 0x1bc4628057001a) (w 0x24943fa40878016 0x298c28185e30966 0x217c46685590c9e 0x16b402b88bd117e)) (q (w 0x2c3548963015e 0x2c464808700de 0x7cc338400b80de 0x276c3ba40498092) (w 0x21e28080c280af 0x27a048c149111d 0xeca04cc2dd207a 0x14ec22383650ffe))) (q (q (w 0xed204fcd6b0bc6 0xaf46bd8b8104d2 0x15e33580568153 0x2a615e83a50151) (w 0x261a05acd7f0015 0x368205bc4f912c6 0x25ec19f867f0b6e 0x1db4383881112de)) (q (w 0x1b92063c7651322 0x1cec4a240d584b6 0x35ec15040e79022 0x2de05b8e3c81db) (w 0x196c6d083fd0cf5 0x31440d040f585ba 0xe5c3db410580ba 0x384c41580790792)))) (q (q (q (w 0x2a6c08283db0346 0x8402e8cbb0cd6 0xa8208dc98100de 0x2a47c4412f8576) (w 0x50e25989488153 0x23c3f683f3015d 0x2bf4424802512aa 0x215c429883f10b2)) (q (w 0x4a2012c00d10aa 0xfcc63b880b12aa 0xdf4767893f12ea 0xa8431188e112e6) (w 0x1bc11f80af00be 0x7842fb408f8002 0x5ae13d82168297 0xa820bac24f0541))) (q (q (w 0x84c1504177849a 0x5fe10882a082f7 0xa820c2cb750541 0x353c1504195952a) (w 0x6a613d8d98832f 0x360a0d7cd7d0541 0x20ec15041b784f6 0x71e70982a08373)) (q (w 0xa820e8ce390541 0x344c15041d58696 0x7766a582a083b7 0xa820f0cf0d0541) (w 0x388c15041e99ea2 0x7ce70782a083db 0xa820fac8ad0541 0x381415041f99176))))) (q (q (q (q (w 0x7fe2f982a083fb 0xa82103ccbb0541 0x28cc15042099da2 0x84e31d82a08423) (w 0xa8210bc27b06e9 0x1bbc1504187830e 0x87633682a08433 0xa8210fcc0d0541)) (q (w 0x19a41504221967a 0x8ae33582a0844b 0xa82117ce410541 0x1854150423188a6) (w 0x8ee4c782a0846f 0xa820ebc1d70541 0xac4150424b8566 0x43e08782a0849b))) (q (q (w 0xa820d3c1a70541 0x9ec024408b8116 0x93e13d901e8093 0xa82027c04f0541) (w 0x6c41504107820e 0x15e02b82a08363 0xa82060c0c10541 0x3f4150405d80ba)) (q (w 0xce01982a081fb 0xa8202dc05b0541 0x17c15040218042 0x9463ec82a080bf) (w 0xa82116c22d0541 0x3c1de4105820a 0x1406f42558012 0x189401081cc81bf)))) (q (q (q (w 0x2bf46cd402190a2 0x212c01080b484af 0x3d845864021801a 0x1740d1802f0062) (w 0x150c010806f005f 0x9d40c0839c8063 0x32e45c080970c8e 0x25e0d08485059a)) (q (w 0x1b6010806d0061 0x70c4ed808d1059 0x1b44a587e10036 0x2d40028eaf012e) (w 0x2c6200dc0310042 0x21643e1810d0ad2 0xe0411881871026 0x1ec09781e90fda))) (q (q (w 0x782010c2dd039a 0xdb472c80610732 0x16c197802110ae 0x2d4006883f1096) (w 0x81c48c40218002 0x8840978b631702 0x3dbc44388648063 0x1254317805b93b6)) (q (w 0x73c401406191b2 0x24dc29a83f31052 0x7344a889530cb6 0xc4030800101be) (w 0xc605a80210036 0x84018823700bd 0x3622010c01b0002 0x1afc82083b71ca2)))))) (q (q (q (q (q (w 0x214c0e682cd1972 0x212c01080b50c46 0x1b72018c00d0036 0x68c0a480d90222) (w 0x1449f88b10342 0xc400080b501be 0x732030c0210c46 0x23646c806d812e)) (q (w 0x254c24d80390ea1 0x37c0368951126e 0x85449b4039816a 0xe404b81cd12a2) (w 0x405a8061011a 0x45441740398062 0x156433281a11016 0xdf44ba849b00f6))) (q (q (w 0x24fc470894d13ae 0x401c809f0c46 0x6c05a80df00de 0x200dc0310042) (w 0x2a010c597207a 0x6c03780771172 0x140c4b184588017 0x94005401b89f2)) (q (w 0x204c0648858804b 0x21244ad84590936 0xb744288025047e 0x20fc42980010c42) (w 0x96005800d00de 0x2384311805f0001 0x2a018c02516a2 0x7ec54040398236)))) (q (q (q (w 0xe4047800a80c3 0x514417406d804a 0x24fc4ca895b08b2 0x1bc02f862312ea) (w 0x1b400580390002 0x94018800105ba 0x9413b800a804b 0x128c30b80be804b)) (q (w 0x32dc3e389310f9e 0x120461c8591140e 0x2cfc1f785ee8063 0xc477a85e500d2) (w 0x2b442f3804902d6 0x1bc11f84810116 0x1894076400b8016 0xe612a8913154a))) (q (q (w 0x3cac0ca81d50631 0x14d441181b701f6 0x1bc0008923120e 0x247c1e280090796) (w 0x32340db805e8093 0x211401c80490002 0xf2c00483c511a6 0x96006806f004a)) (q (w 0x231201cc06f190a 0xe403780250152 0x231c311805e8073 0x20f401c80010093) (w 0x2c037800d004a 0xe4006883d1172 0x122005c02500de 0xe40058001013e))))) (q (q (q (q (w 0x94037800d107a 0x36001897e8017 0x57c0f340258016 0x2b9c38480de8073) (w 0x21641c488492092 0x210441f804995fa 0xc42b83131aee 0x2eba02fc0010016)) (q (w 0xac22c40698016 0x33b479f8a410e8e 0x12741d381490e2e 0x68a015c3390626) (w 0x1c5c1d58297038e 0x584100809c80db 0x290411689e91df2 0x5c015838500da))) (q (q (w 0xce431089d720a6 0x261a00bc54305ba 0x1e0c31884591412 0x1d4c115801712d2) (w 0xc4c5a885430e6e 0x146a00bc33900be 0x150c39b805d13b6 0x1744ed85c08057)) (q (w 0x3dbc0d7405d823e 0x79410889db2042 0x2c823406d8396 0x400b806880df) (w 0x5c0158068802f 0x5e3c2831300be 0x23dc02f8625023d 0x12c339408b8016)))) (q (q (q (w 0x15240d28149093a 0x1272046c8e70016 0x20d4555869b1a3e 0x2547e8408f8672) (w 0x204406380e51212 0x11640cd808f039e 0x239c19c8313011a 0x17c115808b0002)) (q (w 0x2c136408d8626 0x23404580170002 0x3d47cb893c812f 0x299c4c880010cb6) (w 0x1c6438d8a410f8a 0x27671583890e2e 0x22c19c808d012e 0x3e6c04e88a0811b))) (q (q (w 0x2360458339011a 0x65c0d282430e7d 0x41204bcbf30a66 0x16dc61a409d839e) (w 0x2744018dc7044e 0x1894115809708b2 0xe2438b8a410e16 0x23644a589531c56)) (q (w 0xc4c0458339011a 0x3154421408d80be 0x8ac036c06d04aa 0x3dbc4ed85a4812f) (w 0x1894376848508c2 0x25c0e581e5039a 0x17c00b808d0116 0x1802045c00b0626))))))) (q (q (q (q (q (q (w 0x276c108887b1ede 0x121476c409d9216 0x4dc0d08f5f04b2 0x2742e0854118aa) (w 0x242c47883130456 0x234045894b0c4a 0x22e00b805f0016 0x69400081490591)) (q (w 0xe241d387170e16 0x8ac14088fd12f6 0x28440928584811b 0xb2417487110d9a) (w 0x73c0a4883320ea 0x25844468001034a 0x8ac140897b0712 0x25c22c808d1616))) (q (q (w 0x17c4728951002e 0x2c04588fd0626 0x52483a821c813f 0x2c2c04f81a5039e) (w 0xe2422c8281011a 0x25c115897b11ca 0x5c04588fd12a2 0x236005831300be)) (q (w 0x73c3728147041d 0x102c27d8e37087e 0x1cf449084890d26 0x1c2c5338a111286) (w 0xe9c38b87190e3a 0x27e4bd838912a2 0x2c2c18989d700ad 0xc4c04b808d013e)))) (q (q (q (w 0x254400b862900be 0x2c04588fd11ca 0x5e045896d0c4a 0x1f144c880f50001) (w 0x38ac38b871b1482 0x2104428883f10b2 0xc4c00580031aee 0xd5c09b854480af)) (q (w 0x3bbc429892b062a 0x5c02b8841108a 0x2144312800b0006 0x21a202bc00b0006) (w 0x17e4ed826b01ee 0xbe2a18313005d 0x1e1400b805704ee 0x15c13b801680af))) (q (q (w 0xfc31080dc802f 0x1c2c2d5875280af 0xb744b78d090e2e 0x22e4bf800b175e) (w 0x18844ba83890111 0x2c5d78b510116 0x58c174408992fe 0x18843a989a70ab2)) (q (w 0x28ec0058baf0712 0x2ebc4bf8089009a 0x2265a8800b0e6e 0x2f64045c62d17c9) (w 0x25bc1c4855902c6 0x5b479f408d8c42 0x3e7c19b880b039e 0x2344ba89d720a6))))) (q (q (q (q (w 0x8ac39b8baf0ea6 0xc4c0058b510112 0x2c02b40898a86 0x16c09640578112) (w 0xaa02dc00b18ae 0x22402b80690626 0x18842d5896e8057 0x2f34369804d144e)) (q (w 0x1d4c0ae82dd0332 0x1e3c2648b0e809b 0x6422c8e011752 0x25fc02680d901e2) (w 0x1a400b802b0626 0x1f4a00cc02f16a2 0x20fc04981b51266 0x21840df402f91a6))) (q (q (w 0x2c552804d9256 0x6600c80170056 0x2a6c08287a30b11 0x5c18980191afe) (w 0xbc46740198056 0x150c00c402b8016 0x188c804893e8033 0x6600c8000805f)) (q (w 0x219402bc3f90b99 0x1fc093406994e6 0x3d0c7be82f50726 0x56c0ab871f14ce) (w 0x161450d876d0ec6 0x12143e980e10ab2 0x233c46d886308ce 0x1e40c440898016)))) (q (q (q (w 0x13c41828eb914da 0x33433784a70d0a 0x2b7410d8dd510ca 0x384131808907d2) (w 0xf2403487f7066e 0x236446983130fbe 0x20fc473800b119e 0x4ec0d3822b11ae)) (q (w 0x237c3128c270626 0x1392034c0170032 0x1d843a38a210e66 0x34c016846280f3) (w 0xb623388d30792 0xd9c6ea86190495 0x1614233802d07d2 0x136414d80791a02))) (q (q (w 0x6ec2ac849b09f2 0x1a422c80f111ae 0x239c41f8625184e 0x6418988d911be) (w 0x15c517402d802e 0xcdc206406994e6 0x2164034909f1022 0x1dca034c00b11fe)) (q (w 0x200438585590e2e 0x1e63ca88030b96 0x226372870b1c65 0x15e5398057035d) (w 0x1d841978c9b0315 0x1b4c3688bcd14ce 0x1fe42ac8d2501c2 0x23cc47888ef096a)))))) (q (q (q (q (q (w 0x1e616e80790016 0x1c5c289843f0111 0x32b4490805317b6 0x21243f68389066e) (w 0x1e4420884b1c42 0xf24258806900ae 0x2c08b813b0fbe 0x309c01682dd0c52)) (q (w 0xc4c11580170032 0x427c24d813e80a7 0xb7442c896f128a 0x23c482a88ee80d3) (w 0x273451485aa80f3 0x21040788078811b 0x1a1c3378e568127 0xf5440088070d0a))) (q (q (w 0x241c04bc8070266 0x291c197808d1002 0x27e16e80f10f2a 0x284438b87b902e5) (w 0x352054c7110e16 0x2f945ec846f08d6 0x3d6412882970f96 0x2d612186290426)) (q (w 0x13e440386a50e95 0x12c405a40bf88b2 0x2fc68086810792 0x412442480a906f2) (w 0xfec04f88451096 0x116403480930712 0xc4c0058c2700a6 0xb416e80170032)))) (q (q (q (w 0x189419388f680a7 0x2c016805300d3 0x10b4233854a805b 0x31441ff8db508c6) (w 0x3dc11740538292 0x73c02981a51e7e 0x136407281ba80a7 0x236418984590fee)) (q (w 0xcdc072886e816b 0x2fe07388110e9e 0x19cc41a8b110951 0x251424d80bf039e) (w 0xb7400588ff12a6 0x336281874a818f 0x207c0e787f916ee 0x3e7c0e78d7081ab))) (q (q (w 0x2ae206ec8f11052 0x1f7c11783c90216 0x3866bf8bf30276 0x14a063c0c711cd) (w 0x156424d88071a02 0x35fc46c88d7016a 0xc4c0708459018e 0xcdc04b8f2480a7)) (q (w 0x35fc4778f9f065e 0x90c08081a4812f 0xe2459b83790292 0xc4c2ac80d50152) (w 0x37416e849b0192 0xb7404b849b0192 0x38422c80c700a6 0x2c1158c2707f6))))) (q (q (q (q (w 0xb400b80190626 0x10fc33081de805b 0x2f9450e8a3d17b2 0x2a41bc827f048a) (w 0x24f416e83890ab2 0x237c47b894b12de 0x18a4005802d0c4a 0xb600080170032)) (q (w 0x13a029c05d13bd 0x14e029804f826e 0xfe0058625007d 0x3ccc3b5803d1c4d) (w 0x79442e8e951ede 0x3f7447b89130dda 0x734312807b090a 0x5c029803f1d5e))) (q (q (w 0x1400583130032 0xb40298f4b005a 0xb600583130032 0x210447780f10b8d) (w 0x120419d8142807b 0x5c00c802d007f 0x2bfc62881a4802f 0x2c03488a08033)) (q (w 0xcdc0728a46805b 0x17637f83a680a7 0x233a034c0f11269 0x8f2020c00b0082) (w 0x1ee42b884b0a02 0x6ba054c23d1095 0x2a45f988250216 0x258c1fb84f9163a)))) (q (q (q (w 0x2ddc04a8c068153 0x312c0e78ae50ff2 0x23c447785010c9e 0x256189886711fa) (w 0x37649b82351285 0x2941c3863505d1 0x2144588833028e 0x116406e849b0016)) (q (w 0x1e0c41940a58626 0x126c05287351a8a 0x296189845901ba 0x25444148139058d) (w 0x3e7c06340a5814a 0x25405281cf15ca 0x1042d6845900f6 0x2c1898017000e))) (q (q (w 0x10407d80a88083 0x2c00b80070626 0x17e443805e8083 0x10400b80fb047d) (w 0x95c56d8e2a8083 0xc4c22c884910b2 0x1c41f884110ae 0x1ee020800b002e)) (q (w 0x235c3fb849b04a5 0xc844734095839e 0x10422c8095103a 0xc4c46788e500f6) (w 0x182458640958016 0x275c1178b4702f6 0x2a67a48ee2814b 0x23a06ec8870149)))))))) (q (q (q (q (q (q (q (w 0x3747cf897b1f3e 0x33bc064897a811f 0xce44a1849b039e 0xb740cf808f1616) (w 0x2c00b807b012a 0x106189804108b2 0x3d7c1218297090d 0x12442b407b961a)) (q (w 0xc4c42b8b230093 0x1c243ce812a811f 0x215c42c82570712 0x215c59180df1092) (w 0x1c41f88410626 0x106020800b002e 0x5d40c282711eb1 0x1040d080a500ca))) (q (q (w 0x5e442c4041802e 0xc4c42b8b23010a 0x5c0038841107e 0x23c42040658016) (w 0x145c2218088811f 0x1ed457387170972 0x2bf4715838902f2 0x18a41ab87ed10b2)) (q (w 0x3d12044c2dd10ae 0x1ba4378818303c6 0x27a401180958622 0x5440a78a410e16) (w 0x1ef434d849d0e2e 0x16b40448813070e 0x22616e883710ae 0x151424984911de9)))) (q (q (q (w 0xf8431f40a5800a 0x23c04480a506ae 0x215c591883f1082 0x2c00b80070626) (w 0x276c51840898082 0x156446b408f95be 0x2364047831701bb 0x116406e8bac811f)) (q (w 0x32fc47288d9011e 0x2072047c00b0626 0x196c047867312e2 0x23944678cbf11ce) (w 0x23e005831311b2 0x196c5d6855911dd 0xc4c11288ff08b2 0x38402f8ae481c3))) (q (q (w 0x116202fc8fd0626 0x207c11288ff010e 0xc4c47e88f100be 0x224047800b002e) (w 0xfdc58e854880bf 0x21e19c8f9f104a 0x221c4ed8f6f145d 0xb742808179017e)) (q (w 0xd640bc40e18672 0x3844a98e2b01cf 0xb74189808708b2 0x29c04a40878672) (w 0x3be402c81d30046 0x1c5c520870b1b42 0x21c3398a5f093a 0x2c00b85ad0672))))) (q (q (q (q (w 0x17c044808f05ba 0x36840fd807a8047 0xb7468487171482 0x1dd203dc97b0712) (w 0x221c4ed82ed1366 0x7aa03dc07b1616 0x21e5168585135a 0x118423182290b61)) (q (w 0x119c235846f0dd6 0x2c2c10887e7010e 0x20cc4bd90751f3e 0x8c4b0895100f6) (w 0x5c2d6808f00be 0x8e04480410c52 0x96202fc03511e1 0x4dc62a81a103e6))) (q (q (w 0x17c036809d158e 0x8442a0406d910e 0x2c011806d0c02 0x8e0448041002e) (w 0x3444a280e50151 0x10413b802280db 0xe242ea8aec8047 0x248c30690110cb6)) (q (w 0x23ac469891f0c16 0xf2c1e38255164a 0x8e00580170046 0x8c020c62311c1) (w 0x2c6e5802280f7 0x20bc481869a810f 0x5c0038e250096 0x1ec31183390016)))) (q (q (q (w 0x2d12025c023010e 0x137c010902503f6 0x1d1c3e2899113d2 0x22638b871b1482) (w 0x1c840ec82830df5 0x297c1d583831a5a 0xb742d6849b0112 0x5e44ba40898672)) (q (w 0xce4311804b1162 0x3354043807b0046 0x39c474404b8046 0x188c11f845912ea) (w 0x5c01183130672 0x12c03d82dd0016 0x12e0118cd5010e 0x27b2047c03520b5))) (q (q (w 0x1c7c38386ad04fa 0x195449f40958712 0x25d476780950f42 0xce403d82dd0c46) (w 0x21c02580df0046 0x1c2025c02319aa 0x1db43b087070f8a 0x3314244838b071a)) (q (w 0x16b447f88ef0cb6 0x21416e88f310ce 0x23f4467802311e2 0x1fe2038c00b002e) (w 0x31dc1f9881f06ae 0x116447f865b11de 0x23f416e8071047e 0x2c00b8313119e)))))) (q (q (q (q (q (w 0x3746f140718096 0x236405888e70cb6 0x1ee00588e5197e 0x5c00380651095) (w 0x15244da40658016 0x119c3e28c110cae 0x21e58f84150e2e 0xc9404389d30fd1)) (q (w 0x13e42cb817912a6 0xc4c4b183f70176 0x2512043c33905ba 0x22444b2819b0112) (w 0x226189845912a6 0x25426e87a11601 0x11640448179148e 0x5c1898339010e))) (q (q (w 0x196011806505ba 0x33d4244827f2155 0xe244b184f91286 0x1c2c02c801c810f) (w 0x25438b80eb0f42 0xe2416e8d09148e 0x34b43098bd8803b 0x1de439083e70d46)) (q (w 0x1cb42c240598eee 0x28443dc8d0b0113 0x1e843cf87c50e3e 0xcc402c81d90132) (w 0x13ec27f801d066a 0x11644a1873d0c9e 0x25844a8897b010e 0x1ec16e8065111a)))) (q (q (q (w 0x12c00b85ad0626 0x281a02cc02300e2 0x265c3fb86170f8e 0x126c473865b0de6) (w 0x8fc240845911ae 0x12c02c80170626 0x1272032c0710672 0x2c03686731622)) (q (w 0x154c573406d8672 0x1b432d8389023a 0x19411f848108b2 0x12c00b83130672) (w 0x20ca032c05900e2 0x14c064880f06ae 0x11644a1897b0936 0x19447282dd047e))) (q (q (w 0x5c189807100b2 0xd446c40598096 0xc72032c00b0086 0x2102036c0f30406) (w 0x42a449b405f80be 0xd44a980950f42 0x17c06f83390092 0x1c02c802300ca)) (q (w 0x2542024c00b002e 0x1c0248857006a 0x9dc02c800b002e 0xc4c011824f0096) (w 0xea2003c001002e 0x1c5c3b087b90112 0xdec12280388047 0x2904385806d06f2))))) (q (q (q (q (w 0x4f47f7836e8073 0x233c01088ee8093 0x17a4245404b8016 0x17e4eb822e80b3) (w 0x18d427b887f0751 0x161427f84fb08d2 0x1962ac80cf0c9e 0x2512036c09311fd)) (q (w 0x36a038c8590172 0x195c059849f02c6 0x1d3c3b687a1040a 0x1740fb8331066a) (w 0x24e44248875201e 0xb741898459127e 0x58c522407b8712 0x2342ac802110a6))) (q (q (w 0xc4c22c85ad00f6 0x21e1c4859705ba 0x21c425808d126d 0xc4c22c806d00e2) (w 0x10a043c59705ba 0x164342404380b6 0x1246ea83670d0e 0x126c1d187f7100e)) (q (w 0x236446b896708b2 0x5c003831311a6 0x16617789668093 0x2c740c285c90c15) (w 0x182a02dc1750866 0x2261e583c704aa 0x1c7c3b0804300c9 0x235c024874f0e8e)))) (q (q (q (w 0x233c47088d911ce 0x16b4005886311b6 0x5c003805908b2 0x126c14f40498626) (w 0x19642c894501e2 0x4194049c8072051 0x58c04540959002 0x212c42990490d5e)) (q (w 0x14c04a849b011a 0x2c03680650712 0xb7430f8089000e 0x408c04980108117) (w 0xf2402f808b03e2 0x180c0f6821f188a 0x16422c8089085a 0x187c02d8313000e))) (q (q (w 0x46024800b002e 0x22e4a280530129 0x254a04ac8071fcd 0x2343f64099817e) (w 0x22c04a809900a6 0x182c1e488730cde 0x21c03681ed188a 0x16422c861f0112)) (q (w 0x1c02f82dd0626 0x124005861f00b6 0x12600b8011168e 0x201c1b7809303f1) (w 0x17c4ef902300e6 0x16c0088b470092 0x22400380170016 0x221c0d740118c3e))))))) (q (q (q (q (q (q (w 0x286c03f86328093 0x73c0f3883f00a2 0x1fdc1d486730726 0xcc419b83350e3e) (w 0x11c411982ab0eda 0x235c3e98559008a 0x233c47088d911ce 0x5c005886311b6)) (q (w 0x2c44c884a808b 0x1c184801680a3 0x1ec1028fb680b3 0x24e44a2893710ea) (w 0x1ce1898459127e 0x25944ba820d0fd1 0xbac039808d1122 0x1b40f682d30372))) (q (q (w 0x14402c8459010e 0x5c2d683130016 0x11416e80070cea 0x17a028c0110976) (w 0xf74028845100b6 0x442188b4707a6 0x73c3004051802e 0x14402dc9df158e)) (q (w 0x46008800b0976 0xcc419a80390045 0x193c27d801d09fe 0x762ac838905ba) (w 0x24fc00e830908b1 0x22144ac88f912ea 0x2c82d80410c46 0x1c00b85ad0626)))) (q (q (q (w 0x2c31180d68047 0x5c0058023011e 0x1be2008c0110047 0x2d4403900d06de) (w 0x4459d817d0966 0x348201cc017000e 0x1c404f884b2092 0x1b4375872903b2)) (q (w 0x12cc31485ad0016 0x1c0be84591676 0xb7418980170022 0xdc0f540518072) (w 0x47c7cf83891a16 0x1f1438f86ad0f72 0x1ca40ec903d0f42 0x14406380970dd6))) (q (q (w 0x18a42d6800b0072 0x5f422c8b3b0966 0xc4c00b8011000e 0x5c00581d700b6) (w 0x348201bc0070022 0xd9c22340518ab2 0x2cec403900d06de 0x17e04c88fe80b7)) (q (w 0x1fe45bb85590199 0x7203dc8f111de 0x200440188050fde 0x16c02f807b00a6) (w 0x12cc01c845905ba 0x16b4189800b02fa 0x5c00380111676 0x3dcc621401d806e))))) (q (q (q (q (w 0x2b1c79c8485042e 0x178c59d84b300b6 0x2c0088037003a 0x4600380170626) (w 0x1b424d80c901a9 0xb742ac805908b2 0x233c47888ff11de 0x11200ec3130016)) (q (w 0xde00881771f5e 0x1c8463384ff04b9 0x7640ae824701e2 0x251403888590936) (w 0x1ca01cc2dd12ca 0xb74046805d0662 0x1161c4831308b2 0xe4022850d1131))) (q (q (w 0xc4c22c80110b5a 0x5c02c8037003a 0x11442540398016 0x5c2d6803912a6) (w 0xe602c8037003a 0x524520830d0349 0x7ec68582e90e2e 0x3d645868389052e)) (q (w 0x16422c8039018e 0x5dc00e803705ba 0x7601180110626 0x1db4197871f04f1) (w 0x15644038585201a 0x236447388d7016a 0x12cc30c800b119e 0x9042338b3b02fa)))) (q (q (q (w 0x74691826704de 0xde0088017000e 0x23bc02585590d55 0xe600588f111fe) (w 0x201c3d08ce92019 0x2cec4a280990042 0x644565402185ba 0x11669080511002)) (q (w 0x1f14022903d126d 0x342c17487170292 0xe4010838900a6 0x116449d8597006e) (w 0x20c4098829704de 0x5f42598467083e 0x90430c8d231f62 0x1c189801d1676))) (q (q (w 0x5a200ec011002e 0x2d9c7b8875b03f6 0x156424d824d1082 0x23c447f88ef023e) (w 0x7406f800b119e 0x10a010c01102ee 0x9347ac40378016 0x3dc201ac03502ee)) (q (w 0x212c07881c900c2 0xdc0bb80df049a 0x7f44eb80488073 0x126c06488290072) (w 0x242c4a989370712 0x8401b82dd006a 0x4400b800b02ee 0x1802010c01d01be)))))) (q (q (q (q (q (w 0x9bc49d8ac7206e 0x3ec420f8831090a 0x93c01182411a46 0x1c189800b0042) (w 0x4600e8011002e 0x255432c8a2b1039 0xcbc19b87f71f0e 0x2c46788d3000e)) (q (w 0x13940ab8248803b 0x1c5c36887470332 0x141c1d5801f00fa 0x1fdc15580a11492) (w 0x98c47d89550fa6 0x1e9c2d680f1003a 0x233c46988db10c6 0x235c24d88e70016))) (q (q (w 0x1c008899508b2 0x1fda00ec313002e 0x234c19783370dfa 0x2a3a00fc00b119e) (w 0xe9c38b8a2110da 0x256c3398fab003e 0x239c46b801d107e 0x2c46988cf11c2)) (q (w 0x1c008899508b2 0x257a00ec313002e 0x32d42ae855f029a 0xf424d8247096a) (w 0x23cc47f88ef1082 0x265422c85ad0016 0xc4c00b80070022 0x38a43f4401f85ba)))) (q (q (q (w 0x194106842d0043 0x25944ba894510b2 0x265422c86751122 0xc4c00b80070022) (w 0x209a011c01d003e 0x1a4483880112aa 0x3244094035811a 0x21143f6849b12aa)) (q (w 0x8c02980351092 0x444ca8459003e 0xb741898017000e 0x32440f401f803a) (w 0x8e47f88ef1562 0xa5c15581dd0041 0x864ba8b1105d2 0x1bf440081450fd5))) (q (q (w 0x840298f9f065e 0x35fc4ad86730046 0x2c00e82dd003e 0x1c008899508b2) (w 0x6ca00fc313002e 0x7416e895b0c46 0x265422c801f049e 0xc4c00b80070022)) (q (w 0xf1c7148014803b 0x134004800f0026 0xb2a00ac00b0013 0x163c58e81851ce6) (w 0x6844ad87a302da 0x7e6bf8a9b13ae 0xee441781c10fc5 0x7c127895b0c46))))) (q (q (q (q (w 0x2c00e8015033e 0xc4c00b80070022 0x7659d889c802b 0x440038017002a) (w 0xc57e40078002 0xe2426940118016 0xac001401590b2 0x5e0058037107e)) (q (w 0x58c5ec862d1459 0x1aa00fc3890ad2 0x18fa010c493026e 0x3212011c0a506ae) (w 0x13ac0d1402b800e 0x25fc01bc02b006b 0x82201cc00b0006 0xcbc84083cf0206))) (q (q (w 0x210442580ad007b 0x20f44298857108a 0xe40058003000e 0x233411c88bc8087) (w 0x232c354896308b2 0x1c00588b3117e 0x9e2758026808b 0x401c8043008a)) (q (w 0x5dc17388728073 0xcbc06c8f590652 0x342c6848067052e 0x1d4c829855902de) (w 0x25fc5a88baf17d6 0x76c0d881190016 0xdc39b802b0072 0x5bc68540438002)))) (q (q (q (w 0x23341c4855902c6 0x231c45f883d117a 0x1c00588b51166 0x23b41aa80c08093) (w 0x6c47f18f5f02ea 0x464025c17f156a 0xe4021804900a7 0x6c0e787f48093)) (q (w 0x156400f864f1036 0x217c2d688bd119a 0x22d445988c7117e 0xc2405780070016) (w 0x14c02180390092 0x6e00080390086 0x408c0f8834d020d 0x3abc01a818d13be))) (q (q (w 0x1dc002800b003f 0x82201cc0070036 0x277c811810706a6 0xd40bf8ab5031a) (w 0x6c03b80390087 0x2c3a00dc0070016 0xe62908e011706 0x1d4c38b8a212161)) (q (w 0xcbc5d783ab12fe 0x1e8c14b81d10d0e 0x10b421881dd0c12 0x2d4401c80af0d2e) (w 0x43c0058d7f035e 0xac012801b03b6 0x32012c0370002 0x6c012800b0012))))))))) (q (q (q (q (q (q (q (w 0x1c0128077006a 0x126c0a9877c801b 0x435488bd119a 0x22d4006823f015e) (w 0x206c45c88b30016 0x96003801b0136 0x212400a849b102d 0x4441f80fd0b2e)) (q (w 0x2c00180010106 0x6c11f80af0052 0x34012817f156a 0x9400d810f0096) (w 0x940068027001a 0xcbc45787a0802b 0x391c2cb82090ca2 0x3f404180110936))) (q (q (w 0xc000884910b2 0x43c01a80170012 0xa406f801b0016 0x5403b817f156a) (w 0x3422006c00d000e 0x5bc10e87f50246 0xf24033855900ae 0xe2409d88bd1f1e)) (q (w 0x3441e8003119a 0x2c45a88b31172 0x41ea00ac007117e 0x5bc2df8a210f72) (w 0x3a4077807d16ce 0x22f40ac849b0ab2 0x230442f8015015e 0x23341c4804f0fa2)))) (q (q (q (w 0x22cc006883d184e 0x1c45f800b116a 0x22f200ac0010456 0x233445988b500aa) (w 0x3400584811036 0x5600380150136 0x1b9c51080910349 0x1c4c50184590f72)) (q (w 0xe2435488cb0472 0x1c00588b51166 0x7fc10c40178ab2 0x342ac80170d02) (w 0x22d445983890d52 0x65a00bc0070016 0x26c5ef80190c12 0xfec00b88bf0902))) (q (q (w 0x5400088cd117a 0x3200ac00d000e 0x22cc00588b50066 0x11200bc015000e) (w 0x5c00086a9140e 0x56003800d002a 0x140442c818f1091 0x215c00a8977015e)) (q (w 0x5e0058003106e 0x2b9c84083571c11 0xe2408e85530156 0x212c24088590022) (w 0x210441f8845002e 0x34005800310ae 0x1f7c69b83c8802f 0x133c1e440198276))))) (q (q (q (q (w 0x74423e86830d0e 0x6434b86090bfa 0x4646bf81f506aa 0x3400b81b1184e) (w 0x9844734017802a 0x6647288d911ae 0x400a8035002d 0x154c5a19048802f)) (q (w 0xe240bc8ae709f2 0x20fc008803d10b2 0x5fc55a802910ae 0x5c006800b0006) (w 0x5c00a8027002a 0x111c09a8d228037 0x6c11d81b1004b 0x400a8017001a))) (q (q (w 0x63401d884a802b 0x21743e38544802f 0x5c2408021140e 0xd442b8841108a) (w 0x1c00a8077001a 0x8a00bc00b0006 0xa40d58043006a 0x2c00b817f156a)) (q (w 0x1c00a8077001a 0x1401f801e802f 0x1dc00b800d0016 0x9200dc007002a) (w 0x5c0d8801b0476 0x1c00a8077001a 0x6a200ac543001b 0x44c4f38915017a)))) (q (q (q (w 0x6e364800c802f 0xbda00fc00b0006 0x32010c00d000e 0x13e4503402380de) (w 0x44b78373004b 0x25b401d894b0902 0x54006862511be 0x82011c0230042)) (q (w 0x8e00f80231916 0x7143ba8e871065 0x21ea013c4490076 0x9dc014cc8b0b8a) (w 0x7c7578c8b004e 0x1dc00280150016 0x131200fc0070046 0x21442a88591c42))) (q (q (w 0x215c41f88411096 0x8e0058003003e 0x377c80c90391025 0x212424d885906e6) (w 0x21142408a8d015e 0x210442a862310a6 0x3400f8857107e 0x8e011800b0006)) (q (w 0x3b12013c6230019 0x388400883890f12 0x1214042884910b2 0x20fc42b89df1096) (w 0x215401180df1082 0xc0138853003e 0x1ee438940118016 0x21242a983890f12)))))) (q (q (q (q (q (w 0x281c2c8885909f2 0x9c42980110902 0x210441f885710aa 0x8c06f800b0006) (w 0x1c01388c68007 0x8e020800c8023 0x2aca015c00b129d 0x24fc05783e50ab6)) (q (w 0x30445a9846508ce 0x188c4eb87710866 0xc00f800d010a 0x7c0068ce520b6) (w 0x3466a80110006 0x55405740338002 0x21442f86a912c6 0xd600388cb003e))) (q (q (w 0xa6413f82230ed9 0x23341c48cf50912 0x22d40068035117a 0x21446088b30016) (w 0x22fc00388cb003e 0x186c5c84035800e 0x378c0898bbf065e 0x23bc0c78559015e)) (q (w 0x2c43388ff0cb6 0xde00f80850006 0xe6001898d003d 0x3fc0698b59084d) (w 0x1c7c1d58811065e 0x3fd43b6829d082a 0x119c24288311566 0xc00f8ce5001a)))) (q (q (q (w 0x304474386b08077 0x25143278acb0076 0xc67285ad1122 0x7c0428039015e) (w 0xce0198035006e 0x8e41978efd104d 0x2c01980c302f2 0xc01c8019015e)) (q (w 0xd401b801f010a 0x4c05189228067 0x7c6728033001e 0xd401c80af0006) (w 0x30c41058802801f 0x23c44a983890cb6 0xe400c800b001e 0x3a4a007c0350006))) (q (q (w 0x51c657401385da 0x2dc07f80130d66 0x37ec24d83890c9e 0x23f4446895112f6) (w 0x2bc00c800f1286 0x16b40058ce50072 0x400f80350006 0x188c50388c6801f)) (q (w 0x1c007800d0d52 0x66618880a8027 0x3b3c00c8389191d 0x104015862312ea) (w 0x3407d823f015e 0x4c001801f001e 0xc41ae88ec8067 0xcec1a6887d062a))))) (q (q (q (q (w 0x31ba018c4811822 0x233c473802519fa 0x207a012c00f0016 0x23bc47f8ab11bbe) (w 0x20046f087ea806b 0x31ec63140379022 0xdcc3a385fd128a 0xd242848bbb189a)) (q (w 0x19cc0128035006e 0x2bc35880311d0e 0x120419d8a8d1822 0xc0058ce50066) (w 0x400f8013001e 0x51c657876e8027 0x1dd40848e871066 0x120467289431822))) (q (q (w 0x188c1c489730002 0x3411f897b015e 0x2c47e88e5001e 0x4c465801f123e) (w 0x1502007c003000e 0x961df80139862 0x322c74388870295 0x1ac4242845a8063)) (q (w 0x3a1c44387250d72 0xda019cc8b0026 0x10401581bd1862 0x409480df001a) (w 0x1dc00180fb0062 0x335400f8007001e 0x1dc0198277001a 0x7c001800f000e)))) (q (q (q (w 0xc0c45e40038016 0x2c45a800d119a 0x1c0a080071166 0x3e003883d0022) (w 0xc0c49f401f8056 0x34013894d12ea 0x347128023003e 0x38940178a70804f)) (q (w 0x7e006801f0046 0x16d447a87ad0791 0x39dc0659035008e 0x46475781f101f2) (w 0x277c0f78df3000a 0x9a002d02306c2 0xc005801f0012 0x7e016800c8013))) (q (q (w 0x236479484d90339 0x38c03c4027815e 0xf7c22f402b91fe 0x5f40578629001a) (w 0x2d2c0d6402d8006 0x3ce41208dbd0762 0xebc04087db090a 0x12cc013802b005a)) (q (w 0x5f405785e31106 0x240068d7f003e 0x40058003001e 0x212c800801b004f) (w 0x2c013883f1082 0x7a00dc0090006 0x6c0018d7f113a 0x1ffc0c9401b8012))))))) (q (q (q (q (q (w 0x16c223830f00ea 0x14dc8068f831262 0x3f7400285e30482 0x37cc4ef8361090a) (w 0x35fc007800b2046 0x13400d80030012 0xc0058d7f0036 0x193c6189030800b)) (q (w 0x221449f89750ab2 0x10cc5a980af0c46 0x416c08c85ad20b2 0xc0028011001a) (w 0x400289d7002a 0x233402888bc8013 0x22d4001800d05ee 0x22fc00388b30016))) (q (q (w 0x411a007c009000e 0x24006800b02fa 0x220c7eb401b8006 0x2bc31288f70c9e) (w 0x23fc47785590036 0x4006800b10ce 0x6e0018009001e 0x464006817d002d)) (q (w 0x2c5a00bc003000a 0x1dac0848915017a 0x4640068eaf0c4a 0x240078005002e) (w 0x13641cd401f8006 0x2bc43188e711ae 0xeac1978ef0804f 0x36414e871f192a)))) (q (q (q (w 0x161c60387e90eda 0x41e422f8467090a 0x178c31489451022 0x6941f280628057) (w 0x30440b3846508ce 0x140c74388770866 0x34840288acb1002 0x220c25980270056)) (q (w 0x6c00f85ad1676 0x5c0578119001a 0x2400780050002 0x361c414401b8006) (w 0x299c2728c7101b2 0x1c6438587471442 0x1f741f28da90e2e 0x21ec219863908ca))) (q (q (w 0x594616401f8936 0x28845338c711052 0x1c5c38c893b0e16 0x342420f883104de) (w 0x3c7419782411a46 0x325406283c11de2 0x3d2c2f1801f0212 0x242c4788953126e)) (q (w 0x5c057801b11b2 0x24006800b0002 0xc0078119000a 0x1e8c6808c6a8013) (w 0x46424080170966 0x5400180210676 0x26dc090400f8012 0x1dc40a985630866))))) (q (q (w 0x644ba893f105e 0x2c339862313ae 0x440118119001a 0x240078995015e) (w 0x256a008c003000a 0x24006801105a2 0x3c00e80010006 0x682000c0030012)) (q (w 0x221c01481a30602 0x26009802502e2 0x256c1dc8dab13dd 0x1dc004894f05a2) (w 0xc0028001000e 0x2401f800d0016 0xc002800100ee 0x70016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h80 h95 h103 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3930 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,Z1799,(R u117 Z2736 117)⟩,⟨⟨(R u7 Z308 7),Z4005,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1135 7),(R u103 Z2045 103),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,(R u82 Z1322 82),Z2229,Z3574⟩,⟨Z705,Z1500,(R (R Z2456 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z972 18),(R u98 Z1837 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4024 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2083,Z3327⟩,⟨⟨Z569,(R Z4101 u126 126),Z569,Z569⟩,Z1375,Z2255,Z3620⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z1617,(R u34 (R u18 Z2560 18) 34),Z3841⟩⟩,⟨⟨⟨Z175,Z3966,Z175,Z175⟩,Z1021,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1222,(R u34 Z2135 34),Z3432⟩,⟨⟨(R Z614 u80 80),(R (R Z4130 u109 109) u121 121),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1406,Z2274,Z3691⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R Z2618 u59 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z2971⟩,⟨⟨Z518,(R Z4061 u93 93),Z518,Z518⟩,Z1256,(R (R Z2193 u47 47) u59 59),Z3491⟩,⟨⟨Z638,Z4149,Z638,Z638⟩,Z1430,Z2338,Z3758⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2670,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z950,(R u34 Z1803 34),(R u125 (R u117 Z2746 117) 125)⟩,⟨⟨Z353,(R Z4011 u121 121),Z353,Z353⟩,(R u55 (R u7 Z1145 7) 55),Z2052,(R Z3123 u128 128)⟩,⟨⟨Z550,Z4085,Z550,Z550⟩,(R u82 Z1329 82),Z2233,Z3582⟩,⟨(R Z718 u80 80),Z1504,Z2472,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),(R u98 Z1841 98),Z2859⟩,⟨⟨(R u1 Z420 1),Z4028,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R (R Z2111 u109 109) u121 121),Z3335⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,(R (R Z1390 u95 95) u123 123),Z2259,Z3637⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3971 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1046 u53 53),(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z484 u2 2),(R Z4047 u121 121),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1226,(R u98 Z2151 98),Z3445⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1413,(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z795,(R u98 (R u65 Z1694 65) 98),Z2636,Z3896⟩⟩,⟨⟨⟨Z249,Z3988,Z249,Z249⟩,(R u82 Z1107 82),Z2025,Z2989⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R (R Z1286 u93 93) u121 121),Z2205,Z3505⟩,⟨⟨(R (R Z667 u93 93) u109 109),Z4154,(R (R Z667 u93 93) u109 109),(R (R Z667 u93 93) u109 109)⟩,Z1437,Z2345,Z3762⟩,⟨(R u82 Z901 82),Z1755,Z2681,(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3939 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u34 Z1813 34),Z2768⟩,⟨⟨Z398,(R Z4015 u126 126),Z398,Z398⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1337,Z2240,Z3595⟩,⟨Z722,Z1513,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),(R u117 (R u103 Z1881 103) 117),(R u55 Z2865 55)⟩,⟨⟨(R u65 Z434 65),(R Z4033 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,Z2117,Z3352⟩,⟨⟨Z599,(R Z4121 u121 121),Z599,Z599⟩,Z1395,Z2266,Z3644⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),Z2597,Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3975,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1070 u93 93),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z497,(R Z4051 u93 93),Z497,Z497⟩,Z1231,(R u98 Z2158 98),Z3460⟩,⟨⟨Z626,Z4139,Z626,Z626⟩,Z1421,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z830,(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,(R u82 Z1115 82),Z2031,(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z531,Z4070,Z531,Z531⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨⟨Z671,(R Z4162 u121 121),Z671,Z671⟩,Z1442,(R (R Z2376 u109 109) u126 126),Z3767⟩,⟨(R u82 Z909 82),(R u103 Z1779 103),Z2695,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3943,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,(R u98 Z1827 98),(R u117 Z2783 117)⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z4019,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,Z1184,Z2070,Z3319⟩,⟨⟨Z560,(R Z4097 u121 121),Z560,Z560⟩,(R (R Z1364 u31 31) u59 59),Z2250,Z3615⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R Z2511 u53 53),Z3833⟩⟩,⟨⟨⟨Z158,Z3962,Z158,Z158⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z2897⟩,⟨⟨(R u65 Z446 65),Z4037,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,(R u34 Z2128 34),Z3415⟩,⟨⟨Z607,(R Z4125 u109 109),Z607,Z607⟩,Z1401,Z2270,Z3663⟩,⟨Z787,(R (R Z1658 u80 80) u128 128),Z2604,Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3980 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1082 18),(R u103 Z1985 103),Z2965⟩,⟨⟨Z512,(R Z4056 u93 93),Z512,Z512⟩,Z1242,Z2166,Z3467⟩,⟨⟨Z632,Z4145,Z632,Z632⟩,Z1426,Z2332,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2655,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3999,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,(R u103 Z2041 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,(R u18 Z1306 18),Z2223,Z3559⟩,⟨⟨Z694,(R (R Z4166 u121 121) u126 126),Z694,Z694⟩,(R (R Z1469 u31 31) u61 61),Z2435,Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1790 103),(R u125 (R u117 Z2731 117) 125),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,(R u34 Z1800 34),(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨(R u7 Z314 7),Z4006,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u55 Z1136 55),(R u103 Z2046 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,(R u82 Z1323 82),Z2230,Z3575⟩,⟨Z714,Z1501,(R (R Z2458 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u98 Z1838 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z414 1),Z4025,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,Z2086,Z3328⟩,⟨⟨Z575,(R Z4102 u126 126),Z575,Z575⟩,Z1381,Z2256,Z3632⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1620,(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨Z176,Z3967,Z176,Z176⟩,Z1023,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,Z1223,(R u34 Z2137 34),Z3434⟩,⟨⟨Z615,(R Z4131 u109 109),Z615,Z615⟩,Z1407,Z2275,Z3697⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2623,Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3985 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z2972⟩,⟨⟨Z519,(R (R Z4062 u93 93) u121 121),Z519,Z519⟩,Z1259,(R (R Z2195 u47 47) u59 59),Z3493⟩,⟨⟨Z639,Z4150,Z639,Z639⟩,Z1432,Z2339,Z3759⟩,⟨(R u18 Z890 18),(R u98 (R Z1745 u66 66) 98),Z2678,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3936,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u34 Z1810 34),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨(R u7 Z356 7),(R Z4012 u121 121),(R u7 Z356 7),(R u7 Z356 7)⟩,(R u55 (R u7 Z1148 7) 55),Z2053,Z3196⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,(R u82 Z1331 82),Z2235,Z3589⟩,⟨(R Z719 u80 80),Z1507,(R (R Z2482 u111 111) u128 128),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,Z1850,(R u55 Z2860 55)⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,(R Z2112 u109 109),Z3337⟩,⟨⟨Z591,Z4117,Z591,Z591⟩,(R (R Z1392 u95 95) u123 123),Z2261,Z3639⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3972,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1052,(R u98 Z1937 98),Z2921⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1227,(R u98 Z2152 98),Z3452⟩,⟨⟨Z621,Z4135,Z621,Z621⟩,Z1414,(R Z2298 u47 47),Z3719⟩,⟨Z796,(R u98 (R u65 Z1695 65) 98),(R (R Z2641 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,(R u82 Z1108 82),Z2026,Z2990⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,Z1288,Z2211,Z3508⟩,⟨⟨(R (R Z668 u93 93) u109 109),(R Z4155 u121 121),(R (R Z668 u93 93) u109 109),(R (R Z668 u93 93) u109 109)⟩,Z1438,Z2351,Z3763⟩,⟨(R u82 Z903 82),(R Z1769 u39 39),Z2682,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,(R u34 Z1815 34),Z2773⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4016 u126 126),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2057,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,Z1341,Z2241,Z3596⟩,⟨(R Z723 u80 80),Z1515,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),(R u117 (R u103 Z1894 103) 117),(R u55 Z2866 55)⟩,⟨⟨(R u65 Z437 65),(R Z4034 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1212,(R u34 Z2119 34),Z3375⟩,⟨⟨Z600,Z4122,Z600,Z600⟩,Z1398,Z2267,Z3651⟩,⟨Z784,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2598,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3977,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1076,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z498,(R Z4052 u93 93),Z498,Z498⟩,Z1234,(R u98 Z2160 98),Z3462⟩,⟨⟨Z628,(R Z4140 u126 126),Z628,Z628⟩,Z1423,Z2329,Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R (R Z2646 u119 119) u123 123),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,(R u82 Z1119 82),(R Z2034 u39 39),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,(R u18 Z1302 18),(R Z2220 u123 123),Z3525⟩,⟨⟨Z674,Z4163,Z674,Z674⟩,Z1444,(R (R Z2378 u109 109) u126 126),Z3769⟩,⟨(R u82 Z910 82),Z1780,Z2696,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u98 Z1828 98),(R u117 Z2789 117)⟩,⟨⟨(R Z405 u80 80),Z4020,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1187,Z2076,Z3321⟩,⟨⟨Z562,(R Z4098 u121 121),Z562,Z562⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3616⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),(R (R Z1548 u93 93) u126 126),(R Z2538 u121 121),Z3835⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3963,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),(R u34 Z1911 34),Z2898⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R u34 Z2131 34),Z3417⟩,⟨⟨Z611,(R Z4126 u109 109),Z611,Z611⟩,Z1402,Z2271,Z3665⟩,⟨Z788,Z1659,(R u55 Z2606 55),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3981,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2966⟩,⟨⟨Z513,(R Z4057 u93 93),Z513,Z513⟩,Z1247,Z2170,Z3473⟩,⟨⟨Z633,Z4146,Z633,Z633⟩,Z1427,Z2333,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2656,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4000,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,(R u103 Z2042 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z542,(R Z4076 u121 121),Z542,Z542⟩,(R u18 Z1308 18),Z2224,Z3560⟩,⟨⟨Z695,(R Z4167 u126 126),Z695,Z695⟩,(R (R Z1470 u31 31) u61 61),Z2446,Z3784⟩,⟨Z917,(R u103 Z1791 103),(R u117 Z2732 117),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u34 Z1801 34),(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨(R u7 Z317 7),Z4009,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u55 (R u7 Z1139 7) 55),(R u103 Z2047 103),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z547,(R Z4083 u109 109),Z547,Z547⟩,(R u82 Z1325 82),Z2231,Z3578⟩,⟨Z715,Z1502,(R (R Z2459 u47 47) u64 64),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u98 Z1839 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z415 1),Z4026,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1197,Z2089,Z3331⟩,⟨⟨Z581,(R Z4114 u109 109),Z581,Z581⟩,(R Z1388 u95 95),Z2257,Z3633⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩,⟨⟨⟨Z184,Z3968,Z184,Z184⟩,Z1025,(R u34 Z1924 34),(R Z2908 u119 119)⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,Z1224,(R u98 Z2145 98),Z3437⟩,⟨⟨(R Z616 u80 80),(R (R Z4132 u109 109) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1411,Z2283,Z3706⟩,⟨Z793,(R u98 (R u65 Z1689 65) 98),Z2624,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3986 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z2977⟩,⟨⟨Z522,(R Z4063 u93 93),Z522,Z522⟩,Z1260,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨⟨Z645,(R Z4151 u126 126),Z645,Z645⟩,Z1433,Z2341,Z3760⟩,⟨(R u18 Z891 18),Z1746,Z2679,(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3937 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,(R u34 Z1811 34),Z2753⟩,⟨⟨Z391,Z4013,Z391,Z391⟩,Z1156,Z2054,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,(R u82 Z1332 82),Z2236,Z3591⟩,⟨(R Z720 u80 80),Z1509,(R (R Z2483 u80 80) u111 111),Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z1852,(R u55 Z2862 55)⟩,⟨⟨(R u1 Z424 1),(R Z4031 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R (R Z2115 u109 109) u121 121),Z3339⟩,⟨⟨Z593,Z4118,Z593,Z593⟩,(R (R Z1393 u95 95) u123 123),Z2262,Z3641⟩,⟨Z781,Z1643,Z2594,Z3860⟩⟩,⟨⟨⟨Z194,Z3973,Z194,Z194⟩,(R u117 Z1053 117),(R u98 Z1938 98),Z2922⟩,⟨⟨Z491,(R Z4049 u126 126),Z491,Z491⟩,Z1228,(R u98 Z2154 98),Z3456⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1415,(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z797,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3899⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,(R u82 Z1113 82),Z2028,Z2991⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3509⟩,⟨⟨(R (R Z669 u93 93) u109 109),Z4156,(R (R Z669 u93 93) u109 109),(R (R Z669 u93 93) u109 109)⟩,Z1439,Z2368,Z3764⟩,⟨(R u82 Z906 82),(R u103 Z1777 103),Z2690,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3941,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z963,Z1824,(R Z2776 u53 53)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z4017,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2063,Z3317⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,Z1344,Z2242,Z3613⟩,⟨Z724,Z1516,(R (R Z2487 u80 80) u128 128),Z3829⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3960 u126 126),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1007 82),Z1905,(R u55 Z2869 55)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R u34 Z2122 34),Z3385⟩,⟨⟨Z601,(R Z4123 u126 126),Z601,Z601⟩,Z1399,Z2268,Z3656⟩,⟨Z785,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u55 Z2600 55),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u121 121),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z501,(R Z4054 u93 93),Z501,Z501⟩,Z1235,(R u98 Z2161 98),Z3463⟩,⟨⟨Z630,Z4141,Z630,Z630⟩,Z1424,Z2330,Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z2647,Z3903⟩⟩,⟨⟨⟨Z288,(R Z3997 u109 109),Z288,Z288⟩,(R u82 Z1120 82),(R u103 Z2039 103),Z3071⟩,⟨⟨Z536,Z4072,Z536,Z536⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨⟨Z675,(R Z4164 u126 126),Z675,Z675⟩,Z1446,(R (R Z2379 u109 109) u126 126),Z3771⟩,⟨(R u82 Z912 82),Z1781,Z2697,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3945 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u98 Z1829 98),Z2795⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,Z1190,Z2077,Z3323⟩,⟨⟨Z564,Z4099,Z564,Z564⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3618⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R (R Z1551 u93 93) u126 126),(R u34 (R u18 Z2551 18) 34),Z3837⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u82 Z1011 82),(R u34 Z1916 34),Z2901⟩,⟨⟨(R u65 Z449 65),(R Z4040 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R u34 Z2132 34),Z3420⟩,⟨⟨(R Z612 u80 80),(R Z4127 u109 109),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1403,Z2272,Z3670⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u55 Z2607 55),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R (R u103 (R Z2006 u71 71) 103) u111 111),Z2968⟩,⟨⟨Z515,(R Z4058 u93 93),Z515,Z515⟩,Z1248,Z2174,Z3488⟩,⟨⟨Z634,(R Z4147 u121 121),Z634,Z634⟩,Z1428,Z2335,Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2665,Z3909⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4002,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1130,(R u103 Z2043 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R u82 Z1316 82),Z2226,Z3561⟩,⟨Z702,(R (R Z1471 u31 31) u61 61),Z2448,Z3793⟩,⟨Z922,Z1792,(R u125 (R u117 Z2734 117) 125),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u34 Z1802 34),(R u117 Z2745 117)⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z4010,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,(R u55 Z1142 55),Z2051,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z548,(R Z4084 u109 109),Z548,Z548⟩,(R u82 Z1328 82),Z2232,Z3579⟩,⟨Z716,Z1503,(R (R Z2460 u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3951 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u98 Z1840 98),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,Z2094,Z3333⟩,⟨⟨Z588,Z4115,Z588,Z588⟩,(R (R Z1389 u95 95) u123 123),Z2258,Z3635⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩,⟨⟨⟨Z185,Z3970,Z185,Z185⟩,Z1037,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4046,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1225,(R u98 Z2148 98),Z3439⟩,⟨⟨(R Z617 u80 80),Z4133,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1412,Z2285,Z3716⟩,⟨Z794,(R u98 (R u65 Z1692 65) 98),Z2630,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3987,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z2011,Z2978⟩,⟨⟨Z524,(R (R Z4064 u93 93) u126 126),Z524,Z524⟩,Z1264,Z2200,Z3496⟩,⟨⟨Z646,(R Z4152 u126 126),Z646,Z646⟩,Z1436,Z2343,Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,Z2680,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3938,(R u65 Z30 65),(R u65 Z30 65)⟩,Z960,(R u34 Z1812 34),Z2767⟩,⟨⟨Z395,Z4014,Z395,Z395⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,(R u82 Z1334 82),Z2239,Z3593⟩,⟨(R Z721 u80 80),Z1510,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R (R Z1875 u39 39) u53 53),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z426 1),Z4032,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,(R (R Z2116 u109 109) u121 121),Z3341⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,Z1394,Z2265,Z3642⟩,⟨Z782,(R (R Z1653 u80 80) u95 95),(R u55 Z2595 55),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3974,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u117 Z1065 117),(R u98 Z1942 98),Z2932⟩,⟨⟨Z492,(R Z4050 u93 93),Z492,Z492⟩,Z1229,(R u98 Z2157 98),Z3458⟩,⟨⟨Z624,(R Z4138 u121 121),Z624,Z624⟩,Z1418,(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z802,(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),Z3900⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3992,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1114 82),Z2029,Z3007⟩,⟨⟨Z530,(R Z4069 u109 109),Z530,Z530⟩,(R u18 Z1297 18),(R Z2218 u111 111),Z3521⟩,⟨⟨(R (R Z670 u93 93) u109 109),(R Z4157 u126 126),(R (R Z670 u93 93) u109 109),(R (R Z670 u93 93) u109 109)⟩,Z1440,Z2370,Z3765⟩,⟨(R u82 Z907 82),(R u103 Z1778 103),Z2691,Z3920⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,Z964,(R u98 Z1826 98),(R u117 Z2782 117)⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R Z4018 u93 93),(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,Z1182,Z2064,Z3318⟩,⟨⟨Z559,Z4096,Z559,Z559⟩,(R (R Z1363 u31 31) u59 59),Z2243,Z3614⟩,⟨(R u7 Z735 7),Z1538,Z2488,Z3830⟩⟩,⟨⟨⟨Z148,Z3961,Z148,Z148⟩,(R u82 Z1008 82),(R u34 Z1906 34),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R u34 Z2125 34),Z3412⟩,⟨⟨Z605,(R Z4124 u109 109),Z605,Z605⟩,Z1400,Z2269,Z3661⟩,⟨Z786,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u55 Z2601 55),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3979,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),(R (R Z4055 u93 93) u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1236,(R u98 Z2163 98),Z3465⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1425,Z2331,Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2652,Z3905⟩⟩,⟨⟨⟨Z289,(R Z3998 u109 109),Z289,Z289⟩,(R u82 Z1121 82),(R u103 Z2040 103),Z3087⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨⟨Z692,(R Z4165 u121 121),Z692,Z692⟩,Z1453,(R (R Z2380 u109 109) u126 126),Z3773⟩,⟨(R u82 Z914 82),(R u103 Z1789 103),Z2699,(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z971 18),(R u98 Z1836 98),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z408 1),Z4023,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2080,Z3325⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,Z1370,Z2254,Z3619⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1606,(R u34 (R u18 Z2557 18) 34),Z3840⟩⟩,⟨⟨⟨Z174,(R Z3965 u93 93),Z174,Z174⟩,(R u82 Z1012 82),(R u34 Z1917 34),Z2904⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R u34 Z2134 34),Z3424⟩,⟨⟨(R Z613 u80 80),(R Z4129 u109 109),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1404,Z2273,Z3690⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u55 Z2613 55),Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3983,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z2969⟩,⟨⟨Z517,(R Z4059 u93 93),Z517,Z517⟩,Z1251,(R (R Z2191 u47 47) u59 59),Z3489⟩,⟨⟨Z637,(R Z4148 u121 121),Z637,Z637⟩,Z1429,Z2337,Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2667,Z3911⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4004,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u55 Z1133 55),(R u103 Z2044 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z544,(R Z4078 u126 126),Z544,Z544⟩,(R u82 Z1319 82),Z2228,Z3572⟩,⟨Z703,(R (R Z1473 u31 31) u61 61),Z2453,Z3794⟩,⟨Z925,Z1796,(R u125 (R u117 Z2735 117) 125),Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
