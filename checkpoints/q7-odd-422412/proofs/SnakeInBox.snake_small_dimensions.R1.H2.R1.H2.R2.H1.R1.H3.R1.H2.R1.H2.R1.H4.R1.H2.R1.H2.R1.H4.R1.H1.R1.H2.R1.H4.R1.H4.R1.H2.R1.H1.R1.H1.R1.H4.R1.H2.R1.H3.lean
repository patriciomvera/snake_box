import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138554706460786) (lf 90119) (lf 90119)) (lf 62125695688721) (lf 1777753) (lf 3244363)) (node (lf 5570224147) (lf 35737953443865) (lf 123709890863261) (lf 85771570872336)) (node (lf 12550627467) (lf 1441187618913452080) (lf 1990771) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 139104597278908) (lf 12885737536))) (node (node (lf 10134560903) (lf 102816485367955) (lf 119311441764505) (lf 3244381)) (node (lf 47830433718291) (lf 136902151184537) (lf 123709555343520) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 1663171) (lf 2007157) (lf 12214255662)) (node (lf 88858040197222780681601030) (lf 53331750412305) (lf 3457297) (lf 1597552))) (node (node (lf 352267) (lf 93091568025198314593337364) (lf 9150593986187708924056) (lf 3457383)) (node (lf 12282159251) (lf 102816351084699) (lf 1908841) (lf 10201464856)) (node (lf 53330676293657) (lf 47834058006599) (lf 9298276040562678857908) (lf 105565330604086)) (node (lf 15637881001) (lf 16309199059) (lf 3359023) (lf 123159664394326))) (node (node (lf 5301985291) (lf 101167352135846) (lf 68725987057693) (lf 3309941)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 1663147) (lf 10469900316)) (node (lf 123705863938193) (lf 15638077641) (lf 207816020082746) (lf 12482887738)) (node (lf 15906218155) (lf 14295916693) (lf 3350935) (lf 917605)))) (node (node (node (lf 1597575) (lf 106114751766673) (lf 53332287348809) (lf 3440975)) (node (lf 12013707411) (lf 136901614297269) (lf 9298167940976408625308) (lf 100065222246416)) (node (lf 12550627467) (lf 106115557171377) (lf 64329148424243) (lf 1876003)) (node (lf 1417385) (lf 14832771277) (lf 3187075) (lf 138551351017536))) (node (node (lf 891803995751907463) (lf 133602945163411) (lf 136903762043081) (lf 3440993)) (node (lf 47832446984211) (lf 9150418326558640242840) (lf 827491) (lf 10200924184)) (node (lf 1310874) (lf 11953940565911115726914) (lf 68727597867061) (lf 1597486)) (node (lf 92370185240710) (lf 123709085556881) (lf 3277083) (lf 16644595832))) (node (node (lf 13624500363) (lf 12685090997) (lf 14161633435) (lf 3342697)) (node (lf 14429642887) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 10940022812)) (node (lf 12953329821) (lf 98530627489893313900199942) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 10994520700901422022666) (lf 133605092909203) (lf 3522863) (lf 14362214486))) (node (node (lf 82209907429036952849055752) (lf 100617260679318) (lf 15101305045) (lf 3424633)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 68727060930637) (lf 376867)) (node (lf 123708011454617) (lf 15638012041) (lf 8389566525) (lf 15369453626)) (node (lf 12684992653) (lf 16443482325) (lf 3473729) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 66526426882073) (lf 3277139)) (node (lf 14161207443) (lf 101717107875993) (lf 1585320401323098192) (lf 13087408144)) (node (lf 85837127663781805736280076) (lf 106115489988768) (lf 134706483716307) (lf 917539)) (node (lf 1876141) (lf 15906480269) (lf 3326211) (lf 14362894422))) (node (node (lf 110512261111943) (lf 8929061900174174208146) (lf 123709622493337) (lf 3539297)) (node (lf 100615582834835) (lf 4094124075) (lf 1876195) (lf 10201096216)) (node (lf 18143888220177) (lf 1679561) (lf 136905641320629) (lf 827438)) (node (lf 7046832169) (lf 63227757764691) (lf 3227941) (lf 15033172046))) (node (node (lf 112711552868493) (lf 1499191) (lf 14765605018) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 1941731) (lf 105563585773596)) (node (lf 15100813465) (lf 117661100425350) (lf 136905641107641) (lf 12214648886)) (node (lf 1417261) (lf 5973385299) (lf 3359031) (lf 15033213024))) (node (node (lf 936845490254913676) (lf 66524279136309) (lf 16980353237) (lf 3539321)) (node (lf 10537361547) (lf 139101174472861) (lf 16980484269) (lf 12482723875)) (node (lf 319523) (lf 1679563) (lf 68727329366077) (lf 136351925076026)) (node (lf 1360113478899417126) (lf 1540279456911474710) (lf 3178821) (lf 917606)))) (node (node (node (lf 319495) (lf 63225610002451) (lf 53332287234073) (lf 3424599)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 123709890896033) (lf 9664512016)) (node (lf 121508719730837) (lf 614467) (lf 134156727894194) (lf 16643981347)) (node (lf 56628540153895) (lf 53331750412365) (lf 3514795) (lf 1876163))) (node (node (lf 900812294652502150) (lf 7852171315) (lf 136904298930329) (lf 3309923)) (node (lf 14429659287) (lf 11584825526706189451290) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 53328528777233) (lf 1876173) (lf 139104933028021) (lf 16241279022)) (node (lf 12416589993) (lf 12470512450370236071954) (lf 3227943) (lf 917582))) (node (node (lf 5301739531) (lf 1396146124410372118) (lf 68725987057749) (lf 3482023)) (node (lf 119307817394325) (lf 68723839311901) (lf 15906660523) (lf 117658213859356)) (node (lf 88521223381137) (lf 14564270279) (lf 136904768684216) (lf 138550679928886)) (node (lf 7315365933) (lf 7852433429) (lf 3506487) (lf 133055940280416))) (node (node (lf 3422724115) (lf 66524279136297) (lf 16980353181) (lf 3391869)) (node (lf 10537361547) (lf 9298010295745849426076) (lf 1657386792527921200) (lf 1597475)) (node (lf 1368227) (lf 6241755211) (lf 139104664395965) (lf 12885540928)) (node (lf 35737416622121) (lf 972895731106496662) (lf 3342661) (lf 16241279088))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138555109113976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 53332287348821) (lf 3293515)) (node (lf 82814444134824463330082835) (lf 66524816023593) (lf 139103322218653) (lf 9663963152)) (node (lf 1269899) (lf 1441187618913452064) (lf 7852679267) (lf 14362632278)) (node (lf 1384611) (lf 14027432139) (lf 139104060407996) (lf 12885819456))) (node (node (lf 11208417415) (lf 133603213615283) (lf 123709622509769) (lf 3318163)) (node (lf 30238247673863) (lf 136901614182553) (lf 1859683) (lf 85772107743256)) (node (lf 10805797015) (lf 1728707) (lf 68727597867123) (lf 12482723886)) (node (lf 88859811084653856798556166) (lf 62127843434513) (lf 3391763) (lf 16241279043))) (node (node (lf 614411) (lf 12416622771) (lf 14832787659) (lf 3506535)) (node (lf 14429642899) (lf 103366643826858) (lf 66528037642343) (lf 133051108442136)) (node (lf 53330676293649) (lf 56630151028807) (lf 2039929) (lf 12214362166)) (node (lf 1400875) (lf 14295916691) (lf 3408175) (lf 14362124374))) (node (node (lf 5301985287) (lf 101167352135830) (lf 68725718556701) (lf 3342709)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 15235375275) (lf 133051376877596)) (node (lf 123708011454621) (lf 14027399305) (lf 2072701) (lf 117660227125306)) (node (lf 12685025453) (lf 14832836821) (lf 3375425) (lf 1876080)))) (node (node (node (lf 1204363) (lf 106114751733905) (lf 66526963769431) (lf 3457359)) (node (lf 14161191059) (lf 106115288719529) (lf 1843297) (lf 102264245534736)) (node (lf 1286173) (lf 106115557171361) (lf 7718330451) (lf 1876131)) (node (lf 1482921) (lf 15906513101) (lf 3227907) (lf 639043))) (node (node (lf 9740205152083120300038) (lf 133603213598867) (lf 119311441666201) (lf 3473761)) (node (lf 47832446984199) (lf 9150449853405299277976) (lf 860261) (lf 100065759117336)) (node (lf 1310870) (lf 1646787) (lf 112434676543674628493180980) (lf 639022)) (node (lf 1384489) (lf 123709085524113) (lf 3391773) (lf 16912449603))) (node (node (lf 15944059559947) (lf 16443187381) (lf 14765670602) (lf 3244397)) (node (lf 14429905047) (lf 102816283967642) (lf 108807751488355205353373736) (lf 10469359644)) (node (lf 15100813469) (lf 98531217821732469624815622) (lf 1693419988130136120) (lf 123157516910646)) (node (lf 12550774955) (lf 16309182611) (lf 3309875) (lf 133055269191766))) (node (node (lf 792721505079361672) (lf 1515577) (lf 15101305037) (lf 3449251)) (node (lf 1269787) (lf 139101174472885) (lf 68727060930605) (lf 1335342)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 8389501021) (lf 12483084346)) (node (lf 15906349229) (lf 14832803989) (lf 3506497) (lf 16644874360)))) (node (node (node (lf 1597587) (lf 30240126951443) (lf 66526963769429) (lf 3293523)) (node (lf 12013756563) (lf 136901614297257) (lf 1585320401323098144) (lf 9664315408)) (node (lf 85837127663781805736230924) (lf 106115221553312) (lf 134706483585203) (lf 1335408)) (node (lf 1876149) (lf 8707854109071898132620) (lf 3350935) (lf 15033172035))) (node (node (lf 92919001391241) (lf 1482805) (lf 136903762026649) (lf 3162467)) (node (lf 118207768879251) (lf 3959840811) (lf 1908965) (lf 13087473688)) (node (lf 35736342732825) (lf 1745097) (lf 139104664576213) (lf 1876014)) (node (lf 11879653543) (lf 47834460741651) (lf 3309861) (lf 827470))) (node (node (lf 918828891648401546) (lf 1396146674501828646) (lf 120960373571738) (lf 3408241)) (node (lf 84628054252200188107210760) (lf 35738221977629) (lf 1941707) (lf 10469531676)) (node (lf 12953329809) (lf 1646665) (lf 136905574121688) (lf 12214730806)) (node (lf 7315234859) (lf 6241820755) (lf 3408183) (lf 15369764960))) (node (node (lf 936845490254913672) (lf 35737953558553) (lf 14832803997) (lf 3187075)) (node (lf 12550643867) (lf 139100905971869) (lf 15906480301) (lf 12483584058)) (node (lf 352291) (lf 13758980235) (lf 14020088509751603462204) (lf 138550948364346)) (node (lf 1450033) (lf 1540279456911376406) (lf 3227973) (lf 16241279078)))) (node (node (node (lf 581639) (lf 92487031319405306755432466) (lf 66526963769369) (lf 3473751)) (node (lf 46732801187861) (lf 136901614280857) (lf 123709823844560) (lf 9664593936)) (node (lf 6936696433977169445004) (lf 680003) (lf 134156727763122) (lf 16644333688)) (node (lf 56628540203047) (lf 62127843434573) (lf 3547567) (lf 835651))) (node (node (lf 1138699) (lf 7852204085) (lf 136903761928345) (lf 3342691)) (node (lf 100615582834823) (lf 103916399648939) (lf 1612345848116297766) (lf 10201374744)) (node (lf 53330676293661) (lf 1876181) (lf 9298276040563618513076) (lf 16643981358)) (node (lf 11879653513) (lf 14430150867) (lf 3309863) (lf 16241279054))) (node (node (lf 3154255879) (lf 101717107957927) (lf 53332555767837) (lf 3506545)) (node (lf 119309428007061) (lf 106115557187765) (lf 15906463915) (lf 123155772080156)) (node (lf 106113677893785) (lf 15638012103) (lf 1024115) (lf 105565599039546)) (node (lf 11879686315) (lf 14564368595) (lf 3522871) (lf 136354475212896))) (node (node (lf 5570207763) (lf 66524279136281) (lf 139103322218709) (lf 3416479)) (node (lf 12550643867) (lf 9298023808193998979228) (lf 13577312604388730732592) (lf 1335363)) (node (lf 1400995) (lf 7315497035) (lf 139104127525053) (lf 117660629778496)) (node (lf 62125695688745) (lf 118761685926038) (lf 3162439) (lf 16643981424))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 66526426882133) (lf 3342667)) (node (lf 10134659219) (lf 66524816023577) (lf 139103053717661) (lf 10939924496)) (node (lf 1532059) (lf 1441187618913386528) (lf 7852679251) (lf 15033172003)) (node (lf 1417379) (lf 14832738507) (lf 1139544861982818492) (lf 133053792796736))) (node (node (lf 13355901063) (lf 102816619585683) (lf 136904298930391) (lf 3375457)) (node (lf 47830433718279) (lf 7084382990303170461848) (lf 13060808269526108487714) (lf 10200834072)) (node (lf 10738679958) (lf 1859779) (lf 66528306159669) (lf 12885426222)) (node (lf 100616656707719) (lf 62128917192777) (lf 3293463) (lf 16241942642))) (node (node (lf 11476885643) (lf 12685058227) (lf 14832787611) (lf 3539303)) (node (lf 118209782145171) (lf 103366643826842) (lf 62129454243913) (lf 136349643374616)) (node (lf 10805813401) (lf 56630687948871) (lf 66528306077753) (lf 13087719478)) (node (lf 32438747504683) (lf 16309215443) (lf 3440943) (lf 15369683030))) (node (node (lf 1215997189231296518) (lf 828762948696850582) (lf 68725718491165) (lf 3252619)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 129757540335786) (lf 136349911810076)) (node (lf 106113677861009) (lf 15638143177) (lf 8389566573) (lf 123157785346106)) (node (lf 11879686285) (lf 16443449557) (lf 3408193) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 97318323159184) (lf 53332287348761) (lf 3490127)) (node (lf 10403111059) (lf 106115288719513) (lf 53332555800657) (lf 105562780467216)) (node (lf 85835946946058649289785356) (lf 106115490054320) (lf 7718330419) (lf 835619)) (node (lf 1876137) (lf 14027432077) (lf 3260675) (lf 1597518))) (node (node (lf 92919001325703) (lf 6863008549520194945170) (lf 136903762043033) (lf 3490145)) (node (lf 10256777027746147745798) (lf 1531963) (lf 893029) (lf 102264782405656)) (node (lf 1261718) (lf 1679555) (lf 139104933028083) (lf 14362001454)) (node (lf 7046766631) (lf 114912656949392) (lf 3522845) (lf 16913031292))) (node (node (lf 24740957921293) (lf 12685058197) (lf 120960373571738) (lf 3342701)) (node (lf 118209782145159) (lf 1548349) (lf 136904835670185) (lf 100066027552796)) (node (lf 10805780625) (lf 118210990497927) (lf 1693419987324829752) (lf 12214640694)) (node (lf 12550758539) (lf 8929188018558074372242) (lf 3326259) (lf 136353804124246))) (node (node (lf 936836693155217544) (lf 35737953558581) (lf 16980386013) (lf 3473785)) (node (lf 1270046982567772170) (lf 106115557073053) (lf 13429788191944442740780) (lf 12214255651)) (node (lf 8265006124671490523280) (lf 1663051) (lf 8389500989) (lf 12483166266)) (node (lf 15906218125) (lf 1761367) (lf 3522881) (lf 16912449637)))) (node (node (node (lf 873787397950750854) (lf 32439284424723) (lf 53332287332377) (lf 3342675)) (node (lf 14161240211) (lf 136901614297241) (lf 1585320401323032608) (lf 117657408552976)) (node (lf 88521223397525) (lf 1597507) (lf 133605898215603) (lf 16241279011)) (node (lf 1026919682631073954) (lf 1504246261309063238) (lf 3449251) (lf 15033983072))) (node (node (lf 110511187435657) (lf 3825639475) (lf 136904298930377) (lf 3228003)) (node (lf 10268893319) (lf 3959840795) (lf 1941733) (lf 10201186328)) (node (lf 53328528777241) (lf 1876169) (lf 139104664576181) (lf 835630)) (node (lf 12416524455) (lf 63227757748243) (lf 3326245) (lf 1876046))) (node (node (lf 918828892453707914) (lf 1396146674501828630) (lf 14094516378) (lf 3441009)) (node (lf 101715094462613) (lf 68723839311925) (lf 1941675) (lf 13087506460)) (node (lf 15100813457) (lf 7047159881) (lf 136905574121656) (lf 133053121708086)) (node (lf 4094042157) (lf 7852433491) (lf 3424567) (lf 15033221216))) (node (node (lf 7674638256168252833928) (lf 66524816023607) (lf 16980353229) (lf 3309947)) (node (lf 1286299) (lf 139100905906333) (lf 1135037413527748780) (lf 12885426211)) (node (lf 417827) (lf 1663115) (lf 139104664527069) (lf 12885450816)) (node (lf 35737416622125) (lf 1540278906820018198) (lf 3260741) (lf 16643981414)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 123709622509781) (lf 3490135)) (node (lf 954862087519248530) (lf 106115288604825) (lf 123709823844512) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 811075) (lf 1099011914909499570) (lf 16912449571)) (node (lf 56628003266567) (lf 53331750412361) (lf 3326217) (lf 1597542))) (node (node (lf 106507) (lf 7852236853) (lf 8265118743802991411352) (lf 3359079)) (node (lf 118207768879239) (lf 103916399648923) (lf 1612345848116068390) (lf 15369175064)) (node (lf 35736342700049) (lf 1026937276964864194) (lf 9150688575524852891828) (lf 16912449582)) (node (lf 15637815465) (lf 133605092925651) (lf 3326247) (lf 16643981390))) (node (node (lf 5301739527) (lf 101717107957911) (lf 68725987057741) (lf 3539313)) (node (lf 119309428072601) (lf 106115557187757) (lf 1859787) (lf 15369207836)) (node (lf 123705863938201) (lf 13490512009) (lf 1024059) (lf 12482797626)) (node (lf 12684992683) (lf 14832804051) (lf 3391803) (lf 138553498501216))) (node (node (lf 1812127763) (lf 35737953542169) (lf 123709890928797) (lf 3383707)) (node (lf 12550627475) (lf 1581121) (lf 1657386792527724592) (lf 1597603)) (node (lf 1466531) (lf 6241787981) (lf 139104597410012) (lf 123158187999296)) (node (lf 35737416622097) (lf 118761685827734) (lf 3293511) (lf 16912449648))))) (node (node (node (node (lf 1335431) (lf 62126769446929) (lf 48934106603545) (lf 3359055)) (node (lf 10403094675) (lf 106115288719541) (lf 139103053652125) (lf 9664053264)) (node (lf 12550627475) (lf 1441187618644951072) (lf 7852679219) (lf 15033720928)) (node (lf 1482915) (lf 15906480331) (lf 3162371) (lf 136352327729216))) (node (node (lf 13356032135) (lf 133603213631667) (lf 123709622509721) (lf 3408225)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 1089996469384528034) (lf 10939990040)) (node (lf 10738679958) (lf 696397) (lf 68727597867093) (lf 548910)) (node (lf 100066833784994) (lf 62128917192721) (lf 3522841) (lf 16643981379))) (node (node (lf 13624369291) (lf 16443154611) (lf 14832722075) (lf 3309929)) (node (lf 12282159239) (lf 103366643761306) (lf 62129454243881) (lf 138548666662936)) (node (lf 10805813393) (lf 56630151012359) (lf 1693419988130267224) (lf 12214452278)) (node (lf 32438747488267) (lf 14430134419) (lf 3457327) (lf 14362132566))) (node (node (lf 3288604689) (lf 101167352037526) (lf 12839492372788570325020) (lf 3375481)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 1941613) (lf 138548935098396)) (node (lf 123705863905425) (lf 14564270217) (lf 8389566557) (lf 12483076154)) (node (lf 15906250925) (lf 14564368533) (lf 3440961) (lf 16242221170)))) (node (node (node (lf 1597579) (lf 1466419) (lf 66526426882121) (lf 3539279)) (node (lf 12013723795) (lf 136902151184567) (lf 53332555800609) (lf 9664225296)) (node (lf 85837127663781805736280084) (lf 106115490054304) (lf 63228563054643) (lf 1335398)) (node (lf 1482925) (lf 15906611405) (lf 3293443) (lf 14362001475))) (node (node (lf 110511187370119) (lf 8929043885775664726162) (lf 136904298930389) (lf 3514795)) (node (lf 10268893331) (lf 4094124083) (lf 958565) (lf 105563317338136)) (node (lf 1318945) (lf 1745091) (lf 136905641320661) (lf 15033172014)) (node (lf 3825606697) (lf 1728595) (lf 3178789) (lf 14362001486))) (node (node (lf 95118293082253) (lf 16443220149) (lf 14765670554) (lf 3285391)) (node (lf 48929945329673) (lf 35738222026781) (lf 128108407095464) (lf 102265050841116)) (node (lf 12953329817) (lf 109964519030918) (lf 136905641238713) (lf 15369420854)) (node (lf 837764100167843978) (lf 1744981) (lf 3424565) (lf 138552827412566))) (node (node (lf 936845489248239752) (lf 31339772813337) (lf 15101304989) (lf 3506553)) (node (lf 10537361555) (lf 139101174472877) (lf 16980484301) (lf 12215148598)) (node (lf 1335331) (lf 1486229663507824650) (lf 8389369917) (lf 133053390143546)) (node (lf 3288719399) (lf 1540279456911474758) (lf 3547567) (lf 16913309820)))) (node (node (node (lf 188423) (lf 63225878470707) (lf 66526963769417) (lf 3359063)) (node (lf 14161436819) (lf 106115288703129) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 103914386186389) (lf 581699) (lf 134156727894226) (lf 16241680498)) (node (lf 1368103) (lf 1712209) (lf 3482023) (lf 1876035))) (node (node (lf 110512261243017) (lf 3557187605) (lf 123709622395033) (lf 3260771)) (node (lf 12282175639) (lf 3959775259) (lf 2007269) (lf 117657945423896)) (node (lf 35736342732817) (lf 1745101) (lf 139104933028053) (lf 917550)) (node (lf 15637749927) (lf 12470512451469814947906) (lf 3162407) (lf 835662))) (node (node (lf 3154255883) (lf 1396146674501730326) (lf 1810525) (lf 3457393)) (node (lf 119309428007063) (lf 68723839311917) (lf 15906660555) (lf 10469621788)) (node (lf 15101075617) (lf 14027399367) (lf 136905573990584) (lf 136351656640566)) (node (lf 7315267629) (lf 6241853525) (lf 3473719) (lf 15033303136))) (node (node (lf 1204243) (lf 31339772715033) (lf 14832738461) (lf 3342715)) (node (lf 10537361555) (lf 7084401006900703232156) (lf 1657386792527921232) (lf 12886237248)) (node (lf 811043) (lf 1679437) (lf 139104664527037) (lf 13087801408)) (node (lf 62125695688749) (lf 118761685926086) (lf 3293509) (lf 16912449638)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 136903762043093) (lf 3539287)) (node (lf 1237015) (lf 136902151184553) (lf 123709823778976) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 1630403) (lf 133605831098546) (lf 16912769148)) (node (lf 56628540137479) (lf 62128917192783) (lf 3293455) (lf 917571))) (node (node (lf 1812045835) (lf 7852171285) (lf 9150562459341049888920) (lf 3424615)) (node (lf 118209782161559) (lf 103916399583387) (lf 1612345298024710182) (lf 10201382936)) (node (lf 53328528744465) (lf 1630279) (lf 9298262528114529304756) (lf 102266795671606)) (node (lf 12416524425) (lf 118211795902611) (lf 3162411) (lf 16912449614))) (node (node (lf 5301985297) (lf 828762948696850582) (lf 53332555702301) (lf 3277173)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 1859755) (lf 10469818396)) (node (lf 106113677893777) (lf 14564335817) (lf 942139) (lf 13087752250)) (node (lf 11611234445) (lf 16443416787) (lf 3522875) (lf 1876070))) (node (node (lf 3422740499) (lf 66524816023605) (lf 139103322218701) (lf 83572547584016)) (node (lf 1269907) (lf 35738222010417) (lf 1657386792259289136) (lf 1335374)) (node (lf 1859747) (lf 7315529805) (lf 139104597409980) (lf 15369502784)) (node (lf 62126769446959) (lf 118211594469526) (lf 3162443) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b2402c3c507ed 0x81c3924807895a 0x7fc34648098402 0xe52404c8090d0e) (w 0xc7425c480b873e 0x5dc25d480d862e 0xd7c19e480f82e2 0x204e40484fe9023)) (q (w 0x171240ac67d0c79 0x130c3ed48178cd6 0x106c35f48198faa 0x178a40ec4c31037) (w 0x106c360481f8cfa 0x17b2410c7fb0fae 0x206c3ea45ed8b36 0x19ac334481b8fea))) (q (q (w 0x1952412c5e71047 0x20a633488278cd6 0x10ac19e482b89fe 0x20be33e85c0905b) (w 0x19a6334866b0c51 0x20ce2a58831892e 0x199a41ac4c30a8d 0x19f431248378cfa)) (q (w 0x20ee40a86669073 0x20f63f883a70d31 0x170241fc5970c81 0x20dc2e845c1903e) (w 0x210e13582629083 0x19421c1c3831021 0x199432548118cfa 0x60427685b1108b)))) (q (q (q (w 0x13b442285f2908f 0x66c0f844ed8652 0x21260ff8306908b 0x4a2425c2cf0dc1) (w 0x4aa426c12b011a 0x2f41fe484f816a 0x204e261881290a3 0x214e0be822b0029)) (q (w 0x4b242ac1550255 0x9d412948578196 0x216e125854090b3 0x21761ab835f07f9) (w 0x204627b88110c79 0x15fa42fc2430459 0x4aa430c1dd03c2 0x11b43c4486382ae))) (q (q (w 0xf6c1c148658efa 0x1144227849d093e 0x21a6216855890cf 0x1dca435c52d0a35) (w 0x65216fc78905be 0x10dc250486d852e 0xbc4173875a90df 0x2e409542df85be)) (q (w 0x1cb405c812690e3 0x1e44381801490e7 0x21de317862c90eb 0x21ee24a88798bd6) (w 0x1832305c6590c15 0x16542ea460d8c5e 0x3dc07c801490fb 0x177633d85dc90ff))))) (q (q (q (q (w 0x3ec3af86f310fd 0x220643d830490ff 0x220e38f87ad0029 0x1bde3bb86f70029) (w 0x1c1e38387950029 0x1bce3af86f30029 0xc3c18981e305f1 0x11fc23d833c910b)) (q (w 0x160c0f38310910f 0xa74436488985de 0x1086210882c90db 0x522e3c5970b8d) (w 0xc8c225470b8e16 0x19f42e8482d8642 0x2236412854a9117 0x95c447c88b0bc5))) (q (q (w 0x16662cc85d89123 0x224e25a84b70af9 0x11b424f844b0706 0x225e3358618912b) (w 0x199c44cc67d0c2d 0x22762cd861e9137 0x1bbe3a286ef0029 0x227e14680b701bd)) (q (w 0x18222e4c59b0b91 0x9d43e648a1912e 0xcf2451c77b0e92 0x102c3ab48a588ea) (w 0x1892453c74b0e92 0x19ec33c48a99132 0x22ae0db81948cf3 0x1f6a40fc81f0c2d)))) (q (q (q (w 0x22b63a5877d04ea 0x21b2457c1010251 0xb7417087ef0e3e 0x1f1438181949163) (w 0x22ce2f883288e07 0x22d60bd817d0585 0x22de25a84b70afd 0x652436c8b510da)) (q (w 0x21b438fc7ef0e3e 0x16d245ac297053a 0x49a2c9c1810b26 0x22e607e85b5815e) (w 0x22aa45dc52d0aad 0x155c2ac84b70a62 0x12dc28c48ab82f2 0xb1245fc4b1117b))) (q (q (w 0x21e418248c185c2 0x2316082812c9187 0x9a2463c3c707f5 0xffa464c17902fa) (w 0x4aa465c31f0646 0x14b428c48cd8196 0x234607f8126919f 0x181a469c0ff0029)) (q (w 0x235e31288d58cfa 0x154a46cc63f0979 0x165446c48db8a5a 0x176c44e83f28b2b) (w 0x236641f861a913b 0x2722eac8170ba9 0x21412683eb0232 0x3a4073849d0233)))))) (q (q (q (q (q (w 0x205e335860887d7 0x93404381170139 0x227c1f5812707ce 0xa340b4830f016e) (w 0xb4416786e6810f 0x1dac16786de822f 0x1b8c167876e849b 0x1b2c16c873c85a3)) (q (w 0x227e26184bc87d7 0x237637587290029 0x232646588c90029 0x1bfe3c686ff0029) (w 0x237e25884b70a2d 0x15520d4c1790351 0x98a470c4b3096e 0x195a471c0b1044a))) (q (q (w 0x102c39d48e58b2e 0x20a42a648e78e5a 0x23ae07a812c91d3 0x23b60c4818f0551) (w 0x49a477c3af08a9 0x23ce05c88f1828a 0xfe20d3c1b5034d 0xcf247ac31f0646)) (q (w 0x30c00a48f78776 0x92416248f98192 0x41409448fb8486 0x23fe339858691fb) (w 0x24060c080030b5e 0x272481c41b0a95 0x161c00143e787ce 0x3fc38345878b12)))) (q (q (q (w 0x95c420854c8b13 0x9cc13a86c49083 0x241e13a8724920b 0x1152484c105089d) (w 0x166c2ef490b8092 0x177e13d854a8b37 0x4b2481c27b1205 0x27c096490d8186)) (q (w 0x2446060812c921f 0x129a489c19b097d 0x175a253c17f0962 0x130c2a649158b2e) (w 0x165e2cb85e8922f 0x195a48cc5210af9 0x13f418385978b2e 0x246e47c812a8caf))) (q (q (w 0x247629082cd0b01 0x4a248fc0910259 0x11c44524921808a 0x1152491c44b114b) (w 0x14f2492c107078e 0x223c12a492787ca 0xfe2495c3031253 0x24b600984210166)) (q (w 0xb1a48cc4e71231 0x41c227492f888a 0x160c127857c9263 0x245648a86409267) (w 0x228c13d814f0d6d 0xf7c1e6493584a2 0xb342738582926f 0x24ee08282ca9273))))) (q (q (q (q (w 0x160a49ec19b04a5 0xc8c22a493f87d2 0x14842a549418642 0x17fe33985fe9287) (w 0x234a4a2c157024d 0x126422848d38f52 0x251e17085808933 0x7fc39b81fd0d35)) (q (w 0x252644c865083fb 0x1a324a5c27b0f0d 0xf1422a494d80be 0x25460c482fa929f) (w 0xcf24a9c66b0c7d 0x9c1ff495588d6 0xf8c19e49578046 0x181e41b860692b3))) (q (q (w 0xcf241bc05f0ef1 0x108c19e495b87ca 0x10d419e495d883a 0x25860c482aa92bf) (w 0xb2a4b1c46912a9 0x222c3284965841e 0x12f448a825692cf 0x155c0e084ce922b)) (q (w 0x6f42ac49698aa6 0x25b61ba845492d7 0x98c4b7c1b50351 0x524b9c26912e3) (w 0xc42353c6b30d4e 0x8344bac3130492 0x17c24bbc18b031e 0x23fe194800311fe)))) (q (q (q (w 0x217c1168245061d 0x84410a890092f3 0x15e4127854092f7 0xfec1ee849c92fb) (w 0x60e0c1801492ff 0xc4418781b90551 0x260608181288553 0x9a24c1c4a30a31)) (q (w 0xe2424e4985844e 0xcc419b843f0942 0x261e26085548713 0x262624f83830939) (w 0xc3a4c5c2270595 0xb74163498d8516 0xc4c0f1830e931f 0x127c1af849c9323))) (q (q (w 0x26561f2857c9327 0x265e39082730d51 0x4a24ccc4cd0aa5 0x230c249499b82aa) (w 0x26761d384969187 0xfea4cfc62f0cb5 0xdc422849a1878a 0x108442849a388ea)) (q (w 0x26961f4851690a3 0x124a4d3c1511171 0x11b42c049a9881a 0x154c0e085569357) (w 0xffc1ac83fa935b 0x26c64478306935f 0x26ce2af83c50ff1 0x26d62be84d70a2d))))))) (q (q (q (q (q (q (w 0x26de22a8385089d 0x127a4dcc2270a3d 0x15f24ddc16b0752 0xb6418149bd83d6) (w 0x91c289853c937f 0x223644683029383 0xb2a4e1c1050589 0x2716082845509c6)) (q (w 0x125a4e3c8d70921 0x272e1f989c99152 0xcf20adc15b061d 0x257a4e6c4370862) (w 0x20c42a6495f885e 0x23da418c4c30836 0x202418348f78642 0x27460a6812a939f))) (q (q (w 0x14624cfc99f0c59 0xe9427b49d3844e 0x3cc09443a5898a 0x4a24ebc14713ab) (w 0x276e0a389d981ea 0x27762ad83c50e71 0x277e24b88d70729 0x9542ccc5990c39)) (q (w 0x278e1cf84f693c3 0x125a4f2c1cd1315 0x54c09249e7873a 0x27ae0d981a893d3) (w 0x99a4f6c2f1061d 0xca2148c1a50522 0xbc40ad45f98bf2 0x12e441d854c82b7)))) (q (q (q (w 0x27be39a87370986 0x12e22e8c8390ba1 0x134428b48119022 0x29c0a089ca93e3) (w 0x1876317861c93e7 0xeb24fac1cd10a5 0x27de24e849b02aa 0x130c41a882909ed)) (q (w 0x4a24fcc7350e6e 0x17bc2ed49fb825e 0xfdc01283fa8bb7 0x112c1f489f0804b) (w 0x1cdc1cf89f893e3 0x27c626989f093f3 0x27f627b899f0921 0xfda4ffc169061d))) (q (q (w 0x1a1a500c025069e 0x19c09781f300e2 0xa4c2ac406789fa 0x28161cf84fc9407) (w 0x98413180230351 0x28262608810940f 0xcf41c783870895 0xe1e399872913e2)) (q (w 0xfba4f8c3df12d1 0xe7c1a284f71292 0x194403384969293 0xfbc30b867d0c4a) (w 0x12945044067873e 0x188c15186390ab2 0xca429885f7032a 0x103420189690d52))))) (q (q (q (q (w 0xd1403384010812 0x1ba4393872b073e 0x140439987310dd6 0x1cd41c383af09ce) (w 0xddc1e2872d0e6e 0xcf41c884f30716 0x1ccc39483870782 0x252439540678e5e)) (q (w 0x19c39d88e70986 0x1cbc1e2872d0e6e 0x1cd41c383af09ce 0x1574082872280cf) (w 0x1cf430bc4510723 0x252626984ef071e 0x27c619e895f13e1 0x1ca41c380671292))) (q (q (w 0x277439e49498e66 0xe8c41384fa9413 0xfbc34388090c32 0x10fc1a2816902ce) (w 0x1cac2008a090e5a 0xebc273849f0936 0xcdc39d84c3070e 0x13ee1c5838f09de)) (q (w 0x17c230cc1670d51 0x17c619486330ce6 0x252439b84fb00cd 0xf0419e40678e6a) (w 0x1ca4399806709f7 0x5443544067870e 0x209e26184b8870f 0x2526314889707e1)))) (q (q (q (w 0x1462504c28b04c1 0xca2505c531043e 0x14b42be45f38be6 0x1ca437588f8941b) (w 0x283e4df872491f3 0x1ca419e8391136d 0x11ac22543918e66 0x22945064a1186e2)) (q (w 0x1ca41c8873d1427 0x133a1c8c0670e66 0x285e2ac8a15836e 0x2866298821f0a35) (w 0x124250dc4a30971 0x110250ec3f31152 0x287e1fb83ff017e 0xd0c2fbc5f70651))) (q (q (w 0x128c2d984b90c46 0x14a40d785170302 0x153427f85210a4e 0x19bc321865b106a) (w 0x1244275862d0c5e 0xd0e1cf84c313fa 0xd0c22b83710895 0x1cbc3958a010802)) (q (w 0x1cd439886e90e4e 0x1ccc394833d06ee 0x14a61c8873b0e6e 0x1502510c2850d51) (w 0x288e28b851f048e 0x1ca419e8a110a51 0x239c1a145298e66 0x115c235872f0e56)))))) (q (q (q (q (q (w 0x1c9c29483710896 0xddc39a87310dd2 0x1cdc3998729067a 0xc0a1a1c3910e76) (w 0x248a1c8c2850266 0xcf41a1873d06e2 0x13b21a1c7330e52 0x19a42a3452983ae)) (q (w 0x115c2908491144b 0x132a513c5830afe 0x6b625c84bf035a 0x106c1fd80b30d51) (w 0x3c448d40b38802 0x4bc09d88730d96 0x132e1f687290dd6 0x25a448dc3e30895))) (q (q (w 0x42422a4a2989ba 0x145c3998a289457 0x202a514c3430a5e 0xbbc39249c7938e) (w 0x202c3038834945b 0x239c1a287370c0f 0xdb43958a010e5a 0x28a439d87290896)) (q (w 0xfa41f285210e6a 0x27dc3974a2f8686 0xfa41f28337145e 0x13742254a2f8686) (w 0xd0c1f185171463 0xe7c2484a33945e 0x115c234872f11ce 0x18f433e86250896)))) (q (q (q (w 0x1cb426183450972 0x13743958a010e6e 0x1cec1a187350e52 0x28bc28b84a31452) (w 0x2dc09543439466 0x1cd441387369453 0x202c40b863e945f 0x15f231fc737145e)) (q (w 0x18f240bc53308f6 0xf8c25048399072 0xe7c4e34a33893e 0xdb422b872b068a) (w 0x20d24e3c455089e 0x18b4317866f0aca 0x15f2316c9fd0922 0xd14405462f910e))) (q (q (w 0x28de1b8833c946b 0x255451cc3c10685 0x204a51dc7330e52 0x1aa41cb83a902d2) (w 0x1004208849b093a 0x1964328861b07de 0x28bc31e86410cfa 0x28ec1e2872d068a)) (q (w 0x1cd41d78a39067a 0x1ca41a184a30e56 0x185a31ec7370e66 0x18f439d89f108d6) (w 0x144426e862f0e7a 0xd0c03387290e66 0x18f644d83ee8c2f 0x1cf2320c273060d))))) (q (q (q (q (w 0x73c2ae81dd0b06 0x11ac37581050e46 0x11ac2728451008a 0x1ccc1e0833d06e2) (w 0x185c1a180670e52 0x19f614785568c2f 0x8c2253c325094d 0x12dc29e423182fa)) (q (w 0x14fe25b853e8a7b 0x8ba1a8c31f06a1 0x5ec0e7422f82fa 0xf3619183cc839f) (w 0x14ea1a7c31f069d 0x5f4116453b896e 0x1bae25b885a845b 0xe0a2a0c4b70a81))) (q (q (w 0x12cc26743838642 0x13d625a84f4899f 0x69a42dc17d10bd 0xc8c49b41a782f2) (w 0x249e25b892690bf 0x25f249bc4b71381 0x12bc295497d87d2 0xd2e18b834a895f)) (q (w 0x7221b7c31906dd 0x12ac264417382e6 0x86e0ba821a8393 0xee20d0c1710341) (w 0xc6c1db43b98636 0x68e0b881a2876f 0x12921a4c3170691 0x2ec14844a582ee)))) (q (q (q (w 0x132645888b48523 0x234a295c9350f99 0x5f44bc48b18e36 0x234e1908988916b) (w 0xa49ac40d13e5 0x1644001458f8b1e 0x162e2c580028b23 0x20a001c58d0005)) (q (w 0x16bc0c040838b46 0x168e2d881808b1b 0x9020c0c5b30301 0x17d419442418b9e) (w 0x16be33a85608653 0x16aa2b0c6770ac1 0x19ec04145ab8cf6 0x90633582408107))) (q (q (w 0x169a2d0c6590b41 0x17bc2d645a78bde 0x16c633986328b5b 0x16da2d9c6730bf5) (w 0x19cc2df45b78ce6 0x173e33286348b7f 0x162a2dcc6650b71 0x19942d1458b8cca)) (q (w 0x17be33285f28b47 0xa2f9c64f0c6d 0x193c19440038c9e 0x167e311859e8653) (w 0x17f22d2c6230b49 0x188c30145f58c46 0x17f631186128bf7 0x17da2c7c6230b1d)))))))) (q (q (q (q (q (q (q (w 0x17842ce45f78c46 0x16f62f085bc8b3b 0x16422e6c5e10b99 0x5e400a45918bc2) (w 0x61e0c3801482f3 0x520bfc17f0029 0x5ec00a416f82de 0x5f60be801482f7)) (q (w 0x520c2c1850029 0x1c3c00a45e18df6 0x184e38b80148c07 0x52311c7130029) (w 0x1c6c00a46338d92 0x5634280148c6b 0x652003c0070329 0x440ca400d801a))) (q (q (w 0x65637e81948023 0x1296254831d0949 0x24da254c7990e15 0x12dc4be463787be) (w 0x5fe192817e8c9f 0x17820b7c6f902dd 0x1e640ca45e1862a 0x180e3ce8602832b)) (q (w 0x188a309c7a50c25 0x1b5431946238f42 0x18d63d486348c67 0x21b200ac6910029) (w 0x236425c465985c2 0x1ccc39484fa8ccb 0x10142fb44fb8686 0x18f441a466b881e)))) (q (q (q (w 0x97612e885a8c7b 0x19ce006800702f9 0xc1a33ac2cf0605 0x2444b94677850a) (w 0xf744d2467b800a 0x14641ef851e8d0b 0x1b2607982c48d23 0xc1216bc2d70b25)) (q (w 0x4a237cc80907d6 0xbb418846fb81e2 0x1c2e47284fc8dfb 0x127a387c5910c75) (w 0x1c4e24083a902c2 0x153238bc0c90255 0x1e66183871b904a 0x34008800711b9))) (q (q (w 0x21b61078982904b 0x24de11480c104c5 0x9824bcc2e10b05 0xcfc1ca497d8366) (w 0x1ccc234833c9307 0xa7c41249898e52 0xfda4d2c7330532 0x29c1f849839306)) (q (w 0x27c627384f69383 0x191a4f9c09f0255 0x24742a546478bee 0x22642f686670606) (w 0x31c095491d8c3e 0x9404688dc9473 0x113c0238a3b87f6 0x26244fb4a3d8896))))) (q (q (q (q (w 0x4142af872293ef 0xcf44fb83db089e 0x1ce44c487290e66 0x54443849898c2e) (w 0x24b405e88dc93ef 0xc4c0f984fe925b 0x8322a2c26b0a8a 0x28fe189830f03c6)) (q (w 0x194433385450a99 0xc3a2a2c6670a8e 0x27cc1f94a41859a 0x291629b857c9487) (w 0x291e183859709fd 0x19ea524c3450971 0x19dc354467b812e 0x58c0ae87251012))) (q (q (w 0x93c29e4677825e 0x19de0b086769497 0x292e2be8a4b0b05 0x230a412c7331049) (w 0x6c1a54a4d8276 0x294605c83fa949f 0x121624284870679 0xbac189829d1049)) (q (w 0x7cc392831105de 0x130c24a84ff0996 0xf8c4ca4487873e 0xc0a4caca4b0997) (w 0xbc41884a538282 0xa7414b882494ab 0x29662fe863894af 0x12ba527ca4f0729)))) (q (q (q (w 0x151e2a3854d0476 0xe5252dc5350a31 0x16421bec37d06f2 0x29761ca8043002e) (w 0xfbc1f980810771 0xee452e861494bf 0x18561f783f30102 0x18441a183530651)) (q (w 0x1cc41f78a5f075e 0x2092194c7390e4e 0xc3c18982eb0416 0x4e439286871112) (w 0xdba308c12f0276 0x1aa252fc3950086 0x4d4308872514ae 0xe0429446118276))) (q (q (w 0x14a626184f709fe 0x122251ec3c51479 0x124a530c94f01f2 0x2982531c30310f2) (w 0xd0c1ba83310666 0x7740e74a61878a 0xfe649683f894cb 0x2682308c6110d95)) (q (w 0x115c484492d817e 0x29a6084896c94cf 0x1142535c55f0e46 0x29be0848a6d86ea) (w 0x208c1f785051069 0x29c631286291132 0x186c281883f145d 0x299c1d783ef0c7a)))))) (q (q (q (q (q (w 0x1cdc1cf8a710922 0x1cb439d8735068a 0x1ce42af872311ce 0x29c652e860494cf) (w 0x247c1e64a7394be 0x29de28283f094eb 0x124a53cc2e1058d 0x14843034a7b9292)) (q (w 0x112c1b68737136a 0x130c2a246078e6a 0x1574303873c936b 0x242439a83450e46) (w 0x1cec39688e714ce 0xfbc1ea88348c0f 0x235444c88230c2a 0xe7c24886250c52))) (q (q (w 0x29fe39b8a7d868a 0x29fa526c2cf1499 0x1ba4393860708ae 0x299c28088e70e76) (w 0x297a303c72d0e6a 0x12941be86390bf6 0x1cdc517839f14fa 0x182c28086e90e4e)) (q (w 0xebc1f7861b107e 0x299c39d8735068a 0x181e39688e70c0e 0x21dc1738611092d) (w 0x13dc290865b0b02 0x292c27384f113f2 0x1cdc39a84c3073e 0x1c8c48483bb0e76)))) (q (q (q (w 0x1ce42ad873d0abe 0x91411746118c0e 0x27e616588e7858e 0xcf4533c34d07f9) (w 0x1cf4399872909de 0x29bc46e84010ab6 0x292c39c855f0e46 0xf1c1dd88dd017a)) (q (w 0x184420d86a91212 0x157c39e872314de 0x181c39d87390ab6 0x23406488dc8c23) (w 0x11c1a1835907fe 0xf1451e844f0896 0x151a308c6070c22 0x19343318807064e))) (q (q (w 0x75c0d7823b0b26 0x208c27f88350a9a 0x27f4315862911ca 0x1aa211dc4c30922) (w 0x100420d83fb0172 0x1cd439b839f0476 0x157c2ae8739078a 0x151e22b86e90e62)) (q (w 0x16dc17089070341 0x6bc1a3858d144e 0x28bc25d81d709ce 0x149427f84f70a9a) (w 0x1cd441a84c30a06 0x156c39e86e90e62 0x23944118737073e 0x18943158629102a))))) (q (q (q (q (w 0x1cdc1cf81af8922 0xd1e39983f883af 0x194424a812f090d 0x202c30588d50c56) (w 0x2374083845506da 0x1cd41a3833f069a 0x75c200841b0d52 0xe7c2ad873d14d6)) (q (w 0x115c0d741d78e6e 0x6be39b839f0e72 0x23721a3c12f10e5 0x139c27281cd10a2) (w 0x1cd425384c309ee 0x18ac47287330e52 0x115c1f68347092a 0x130c4f884e487f3))) (q (q (w 0x237439a84a7039a 0x18ac47283f9069a 0x106c3548347092a 0xf1c2218445035e) (w 0x11d439b839f03ae 0x1ce42ad873d114a 0x115c1f687330e52 0x181c30885470e46)) (q (w 0x214c16541af8e76 0x9ec12a41d7869a 0xd1e10782270e42 0xffa1fcc27b1061) (w 0xdb431f833f11f2 0x122425180fb129e 0x298419883331446 0x122c39d87330686)))) (q (q (q (w 0x20d439a4487878a 0x208c1a3851b0a42 0x1aa431886290bb6 0x1004215809f0922) (w 0xe7c22b83f707fe 0x1ba4398823a868f 0x8ee39b8735073e 0x424292c375129d)) (q (w 0xd3411d80b311ba 0x121c2b188a5068e 0x6bc28083c50e6e 0x184422b85470e46) (w 0x181c39d87330e52 0x114404a83cc8167 0x11ac1b88a11035f 0x24c131423b866e))) (q (q (w 0x121e1a283ee868f 0x1c922a3c3af07dd 0xfac1c845b78df2 0x4dc2db43918d96) (w 0x16de34386cb0e4a 0x1c942db83910c31 0x17b41c846078cee 0x10dc2a686a90ce2)) (q (w 0x165c40943918802 0x18461cb83ab0b6e 0x128421b8a210721 0x11bc39a84c30c22) (w 0x1cdc30b873b1326 0x22642a343918e4a 0x153425186671446 0x1cd4261873313de))))))) (q (q (q (q (q (q (w 0x1ce2308c73b0e6e 0x1cbc39e855b0722 0x46407443918166 0xb1a08cc30f01ce) (w 0x46230cc2dd0396 0x2264521463f94ae 0x18fc35484110a8a 0xe5c1b181050c32)) (q (w 0x1cbc4c9873b0942 0x25f441245458166 0x264439082db044e 0x9ac13d830f0626) (w 0x10dc354873b0c22 0xd1426185450802 0x1cb439d83910e6a 0x185c199855d0e46))) (q (q (w 0x1cbc39e855b0e72 0x13da1c8c7370166 0x20d22a2c39b09d2 0x151433583290a4e) (w 0x130c51784a50c72 0x208c4728735068a 0x179c2f48899102a 0x1c9c39886070bc6)) (q (w 0x1cf42ad872d0e76 0xe4439b80b30e5e 0x2cc397839102ae 0x1cf42ad87388723) (w 0xd5c4ee83f68a4f 0x1cf425086170846 0xe4429386170846 0x28ea308c0b30e5e)))) (q (q (q (w 0xcfc517463f8212 0xf1451183f70946 0x2054199873b0e66 0x184439b86070bc6) (w 0x1cec29386170846 0xe46059872f0722 0x1cbc1c881570c21 0xcdc52543918166)) (q (w 0x264c24f89890716 0x2cc397839108da 0x181e2778a4a8a4f 0x1cbc4c483370722) (w 0xa141c346118166 0x13f432e85ed060e 0x1cbc39d87251012 0x1a1c1d1812f0166))) (q (q (w 0xe4452584e702aa 0x2cc39786110666 0x1cbc39b81570a4e 0xe4423685270166) (w 0x264a1c3c0b30e5e 0x1cbc1c3861708da 0x982293c3910166 0x2940d04611844e)) (q (w 0x12f42de8205014e 0x205431d830707e6 0x199c25285ed1132 0xa142a689ef0ce2) (w 0x1cdc39a84c30266 0x3a4042809c840b 0x104410245bd81ce 0x55c36586a90e4a))))) (q (q (q (q (w 0x1cd41a2814b02a2 0xe1c29385010e76 0x1cb2102c0b30e5e 0x8161c38205147a) (w 0x23942a5891909f9 0xc1c2f385e91046 0x1c9440483a3050a 0x4bc0aa81570d0e)) (q (w 0xe4429387370802 0x81421b86a90e76 0x2cc39783870c2e 0xe44059872f08da) (w 0x11dc239833c8167 0xd3406483fc840b 0xdd447b88dd070f 0x11ce2ff88b28723))) (q (q (w 0xd141bc847794be 0xf5c1cf8a350812 0x268c1e383908a4f 0xe46399844f08a2) (w 0x722326c39f0e6d 0xa3c18641c98c8e 0x99c12182308c8f 0x10a4533466b84d2)) (q (w 0xf34117833d0196 0x91404b853711ba 0x134c16382cb0afa 0x1144399872909c2) (w 0x4144d18a6f089e 0x151c4e346778166 0x30c46e4547868a 0x1be6535802507f6)))) (q (q (q (w 0x1394428c57b058d 0x4b406488dd039a 0x1cf437c8443078e 0x157c39181050ab6) (w 0x4b405783cc8df3 0xdb420684550d52 0x23543968a350a8e 0x10a437c45479132)) (q (w 0x1cd408287370a8e 0x11c42af8723094e 0x1cf43948733114a 0x1252238c7390ab6) (w 0x1934238862513f6 0x1c8c082867708ae 0x2cc2ad855f0e7a 0xcf2238c72f0e72))) (q (q (w 0x73a20fc429083e 0x100c2484547808a 0x10cc19e467788b2 0x18141b744338876) (w 0xdb422189828df3 0x237629f855690e7 0x20920d7c1af0895 0xa842ac48f98492)) (q (w 0xd540d881c8920f 0x113a0d8c4f709fa 0xa242aa41c981ee 0x163c2dd49838a72) (w 0x13c417285828b77 0x14e4171858093bb 0x1aa449a872093df 0x269415182930e4a)))))) (q (q (q (q (q (w 0x160c15f84e4926b 0xafe1b889a309de 0xb0c1638093045d 0x130427b87369443) (w 0x24d649a8824944f 0x6ba517c4a7057d 0x26241ca833306da 0x290e396823b068a)) (q (w 0xe4252bc5910c09 0x1642dd43918246 0xe5400f81a30432 0x235412b82551486) (w 0xc1c05385e31116 0x1c9440487210d52 0x9ac4d282930546 0x127409786e90e4e))) (q (q (w 0x20940d583970e6e 0x157c39189ef13ba 0x126c1d586870e5a 0xccc0d7836d0166) (w 0x1cf4236823b1312 0x156423887390ab6 0x126c11d898906c2 0x1ce42ad873d08da)) (q (w 0x217200fc4710166 0x7c51789890722 0x1c8c236849d0936 0x1ce42ad855f0e7a) (w 0x109411d401f88e2 0x1ca4238801f12be 0x9a200fc0b30e66 0x93c29f4059844a)))) (q (q (q (w 0x13c417a85828347 0x8664e787248357 0xe4617982f51049 0xd0c238c35b07ed) (w 0x19c50945bb878a 0x125a033c7330e52 0x267c24a485d90f2 0xbbc09d87249313)) (q (w 0x9241c888250d96 0x273e11382c48723 0x28f41e284711149 0xd0a238c7330e52) (w 0x7c05983c50852 0x100408289c68e67 0x297c1d28472938f 0x124433b83790ad6))) (q (q (w 0x182c4728629146a 0xebc1f7861b112e 0xe7c2ae8723138e 0x100439787270e62) (w 0x1ccc3968735068a 0x14c4111851a88e7 0x11ce23987368e67 0x1cf24e3c6770c29)) (q (w 0x10a4033447388e6 0x290e00f84730166 0x1854302832714bd 0x28446a889914ba) (w 0x2862488a1d0c4a 0x160427882491269 0xd140508457141a 0x193435485550e6a))))) (q (q (q (q (w 0x1cb4033843b06ca 0x140437487271486 0x2cc29684010e5e 0xb1a033c01f08e6) (w 0xd1439a40a1820a 0x180420485ee88e7 0x1cc42398a5f0652 0xca2326c5010e4e)) (q (w 0x1404239864d091a 0xfbc1d98a70891b 0x235444c832914be 0x28744fe862509d2) (w 0xe7c37487270922 0x640a180648c9b 0x18e425e84950b3e 0x196c252881510ee))) (q (q (w 0x13a42a288110ca2 0x1cc451a804308ee 0x100c204839f0e4e 0x1292032c3450c9a) (w 0x194425c85450be2 0x167e30488d512a6 0x14840978a410ae5 0x21dc33c8557092a)) (q (w 0x1c9432d86530542 0x11dc03284e90a8a 0x100c20686a90b3e 0x1cd41a2864d0812) (w 0x14043938731073e 0x16ec39684c10e7a 0x21dc29389c680cb 0x194432d88d51132)))) (q (q (q (w 0x1cd42b5834509ee 0x1cb439b839f00ca 0x1c9c39884c10b76 0x19639e85010dd2) (w 0x253c28f84e303ad 0xd0c1fb8a3b10a6 0x28f41e28a61004a 0x295c1b741d78e52)) (q (w 0x10c00b83270766 0x2264405861507de 0x124450e862511aa 0x13c0354343873e) (w 0xfac01a815909c7 0xa8c3928809104a 0x15cc2ac81f30542 0x13f42a985210a62))) (q (q (w 0x18ac31388e50cf2 0x275436541598e7a 0x1252293c12f0276 0x13a429384fb02b2) (w 0xe7c398847706ee 0x241c39284030812 0x11cc1a1840d0d52 0x1cb439386e90a02)) (q (w 0x1cf42ae872303ae 0x7c033872f00ca 0x149c24a41598166 0x1c940ac860b0c56) (w 0xd0c20686a9120e 0x14043748727073e 0x1c8c0eb872d08e6 0x19c032873d0aba))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc00f80b30e5e 0x11dc1d2873482b3 0x1c9c398860b11ca 0x184439041d7873e) (w 0x65c2c9826b04da 0x131c25f82030606 0x13f40d884a50e4a 0x194431c890709ee)) (q (w 0x17e42fb86a912a6 0x1034247860911aa 0x186c194848d0812 0x1cc41cf81d70bd2) (w 0x14042a186e90e4e 0x15ac2b7855d0e46 0x1cb4239845d08b2 0x1cf40ac8457147a))) (q (q (w 0x2cc397806700ca 0x2092032c737003e 0xe441248303145a 0x139c2f6857f059a) (w 0x9ac24889fd0c62 0xe4443d830282b3 0x26220d8c26b059a 0x139c36584f70276)) (q (w 0x6c42c0857f08f2 0x103435482a10e4a 0xe7c238872d02b2 0x13042ab89ad0e5e) (w 0x7c033852d0aa6 0x56639b80b300ca 0x28342c081eb11f1 0x26b42ab815908ae)))) (q (q (q (w 0x7c03380650a5a 0x90c41240658166 0x128c27285190396 0x20541ca84b906da) (w 0x41430c406791aa 0x23944f84159934a 0x178c2f480670363 0x9ac0ac8725137e)) (q (w 0x7c30b84350aae 0x19e09780b300ca 0x12e41b684a309c9 0x75e46a8815072a) (w 0x281a101c2dd0619 0x59c4cb426d844e 0x80c39285b7137e 0x178c32884ff03e6))) (q (q (w 0xca6365812f0e7a 0x1bc32e85ed0b6d 0x79c0f68a270406 0x9b419481d709ce) (w 0x14c42a788250396 0xda4260873d00ce 0x1cb41a284a1099a 0x11bc36587350b76)) (q (w 0x185c21a83610936 0x19e03280b3003e 0xe8c0ebc1550d0d 0x157439184a100ce) (w 0x7c30b843506c2 0x19e39e80b300ca 0x2354439863f129d 0x4bc39289bf0bc6))))) (q (q (q (q (w 0xd5c36584a102b2 0xf1451e880508de 0x7b61358617086a 0x164404d82130481) (w 0x131c00c85a30342 0x16e425284b9097e 0x11dc30086050b9e 0x15cc27484eb14be)) (q (w 0x26fc2f285e70cf2 0x1b2c0ac872507d6 0x128424d812f08de 0x140437487270e62) (w 0x9ac2a9852106a6 0xe5402188150e6a 0x7b4396847311aa 0x10d42ac855d0e46))) (q (q (w 0x1cf405980650c2e 0x4a200cc01f00ce 0xdb400c81050932 0x1cb423988d5072a) (w 0x15642ae872303da 0x2cc0328617086a 0x6600f80670e7a 0x11bc3658159141d)) (q (w 0x9ac250849b025e 0x5660ac85b68137 0x68609781630431 0xeac0ac846f093a) (w 0x9ac00c85e30136 0x185c21a80670ab2 0x157439180b3003e 0x128200cc0650e7a)))) (q (q (q (w 0x641cb83a303ae 0x19400f8617086a 0x68200cc7370166 0x19e24d849d0756) (w 0x58c2f488090e15 0x126c24e80670756 0x119446a847680cf 0x56436585e308c6)) (q (w 0x15742b5872300ce 0xd4c393873108e6 0xe5c51e872d0e7a 0xd842ac826b0756) (w 0x6422b87370936 0x7c0328617086a 0x16c42c640198166 0x11b424d4067894a))) (q (q (w 0x10d4296855306c2 0x194059801f0c2e 0x6f426740198032 0x196278857e803f) (w 0xcf204dc40d1381 0x1142059c8a5148a 0x181c19e4159840a 0x75e33484928343)) (q (w 0x9520f6c2e10585 0xa3c18742138a12 0x9061e285168433 0x1322194c38512b1) (w 0xb8418783110412 0xe9608489e48723 0xfae1e480c507f5 0x8b2231c52f0a2d)))))) (q (q (q (q (q (w 0x93c1874465848a 0xb2a238c5410dd6 0x6439544738456 0x12364cf84968033) (w 0x102c24b448f89ee 0x7261e581c88933 0x1522264ca25092d 0x267c27f423d847a)) (q (w 0x13ee1d3899d09d3 0x682284c0c1024d 0x27c46241a1910e 0x151629c85568a4f) (w 0x128424f8435110d 0x167e29a85808ae7 0x14fa2d1c1f30619 0x5e22d8c55507ca))) (q (q (w 0x4b22dbc0230122 0x73416345b98192 0x17c60a386888b77 0x1cfa302c0ef0ddd) (w 0x1d5a303c55d020a 0x3c43024627850a 0x18fe0e682ca8c0b 0x298a326c55d0e7d)) (q (w 0x602329c41b050a 0x11520c0c1f503f2 0x9141654669820a 0x343774679858e) (w 0xb1a343c74f0022 0x1c34346cb81f6 0xf941ed85168d0f 0x3fc057812c8dd3)))) (q (q (q (w 0x1c8e1f189548e17 0x1c9622880950895 0x3cc394c14b0251 0x1cc611182c28e5f) (w 0xc4a343c74f0d0d 0x1cde1058735853a 0x1bf2412c297061d 0xba418746fd8412)) (q (w 0x7fc261879885d3 0x153441d84bc8f33 0x18b6261862c9077 0x1d1a439c1530625) (w 0x24c16148f980be 0x7a40294935858e 0x1a1a029c11d023e 0x12ba08ec297053a))) (q (q (w 0x172c330821b0aba 0xdec27b45cb8472 0x190c306839b072a 0x1f6227bc8150ca2) (w 0x15742ad8765044e 0x2556452844e8cc3 0xff24c4c247045d 0x113a2dbc3f70b6e)) (q (w 0xc1a4cbc33d07c6 0x23c0be48919122 0x145c123822c933b 0x30c46849a58a3e) (w 0xfec1ac834e91a3 0xf1428f434f87fe 0x145c123851e9383 0x8b428f49c7878a))))) (q (q (q (q (w 0x265a4e3c3c5138e 0x9cc4484997936e 0x162608185889123 0x49a4fec38f09e9) (w 0xb2c3b04a0f8186 0x1a9a10bc20f042e 0x98a512c6b70186 0x6a40c581b50462)) (q (w 0x70c4b24a278cd6 0x1faa4b2c1f104b2 0x7fc3204a2d91c2 0x17062e081f08c83) (w 0x28ee1b2835b07f9 0x28f62f1888b04a5 0x54c520c05f0d2d 0x246e26e891a9487))) (q (q (w 0x13920d1c5790345 0xe3e1b88451071e 0x247a27ac1eb09e9 0x11e4228457981fe) (w 0x30443a491f81ea 0xf742284a45818e 0x4b2515ca2b079a 0x31c4ce4a57948a)) (q (w 0xf3252ec26704c2 0x66c3ea4a6187ba 0xcf41e0895494d7 0x29c605b812c92ab) (w 0x12e025804d1201 0x91427282bb0459 0x13bc2be857f070a 0x110c15d84e4809b)))) (q (q (q (w 0x24ba1c2c57d0afe 0xaf422849018af6 0x134c26a89010b02 0xd942aa885b070a) (w 0x25c0268323067a 0x1ba429685190a2e 0x12d41c2822c809b 0x145c04b804d0326)) (q (w 0x15fa026c52d0a32 0x12cc33984f105ca 0x26b42a9885b0486 0xc8c04b804d0aae) (w 0x13629685190a2e 0xaf63dc805f0d35 0x10f21c2c3a309fd 0x32405a845108d6))) (q (q (w 0x12cc1918365067a 0xdc428b86e9025a 0x1ba419e82c113ea 0x62c11684b30646) (w 0x145c04b8365099e 0xe7c24749018a32 0x24be535874a891f 0x1ba41b2838f0679)) (q (w 0x27d625985170646 0x25c0c581050459 0x133c48089f50a32 0x1142480c3650a2e) (w 0x9624fac37108d6 0x66c1a280a7113a 0x1f7c3da86bd0f8a 0x4144fa489d8e9e))))))) (q (q (q (q (q (q (w 0x10e430b889d12be 0x1004191820f086a 0x25c480855510b6 0x185e28b83c50a32) (w 0x19cc27981cb09c9 0xce41b8843d0546 0xd0a44ec2430662 0x1ed4228834508ae)) (q (w 0x1c2425a84e50582 0x112409344b58f2e 0x1f7c3e287d3096a 0xcf406e80d70fc6) (w 0x216c44e8401087a 0x17c225ac323012e 0x6412a82fb00be 0x4a418582a50312))) (q (q (w 0x187c2ed8029013e 0x9ac200834507de 0x21dc4fd84968be3 0x66c1cf82530bb2) (w 0x1d2439687c90f82 0x17c613584010be2 0x1c2605389e10135 0x1f1c3ea87510d7e)) (q (w 0x94c2cc809a8f2f 0x1d1c3d786b50336 0x1e5c2f887b10e56 0x5f427081a7058e) (w 0xc8c107844906ea 0x25c42d826b075e 0x1c2435a45f18486 0x1c263a387af0f62)))) (q (q (q (w 0x11da44ec93d0031 0xe7c1a1867708ba 0x1d343a9874b0eb2 0x189444e86ed0e86) (w 0x186c44c85db0c16 0x10041a283ef0c3e 0x1d3608284508cef 0x176443b849108ae)) (q (w 0x1f243e0889d073e 0x1e5c38486770e92 0xd6421d83670be2 0xf1430b84b506a6) (w 0xebc107804d0a02 0x216c13586e90802 0x145c04b89010aaa 0xa7c33944b58a32))) (q (q (w 0x1f722f8c2430c32 0x124a30bc7650aba 0x2d4014467788c2 0xdd42f8817d054a) (w 0xc8c25982430892 0x69e0d3809710b6 0x69c27281eb0141 0x72c4b4835b06d2)) (q (w 0x216c12184b30ce6 0x12d42ab89ad0aa6 0x146428b80970646 0x12d627a82c6834f) (w 0xd1451a85950c11 0xfbc28584b889eb 0x142e1a28899102a 0x1f9c00680070c25))))) (q (q (q (q (w 0x3400386f28b2b 0x3fc2da45f18ed2 0x17c600885f08b6b 0x14f2384c101058d) (w 0x1bda3cbc57f07d2 0x1dfc003800d0022 0x146434886ea8eff 0x2bc07e812c913b)) (q (w 0x294406e812a9203 0x75e0eb854a81bb 0x24f607e81010ded 0x27863c083450ef5) (w 0x2772535c2490585 0x1e5e17284f10f2e 0x288253ec8150975 0x24fc29e4a7f85ca))) (q (q (w 0x24fe04982688a7b 0x14ea535c24314d5 0xe9c3dc453b8a7a 0x3f4383453d8742) (w 0x372540c7650202 0x4d436740dd816e 0x2a161d388309507 0x2a12543c05f0ec1)) (q (w 0x3bc5074a85827e 0x127c1c681209513 0x3f450741218902 0x283e06588c88903) (w 0x1a22545c05f0d11 0x26740964a8d91f2 0x2a4608285b8951f 0x1d42549c52d0afd)))) (q (q (q (w 0xe3402a4a95868a 0x37a1c6c06b00e6 0x2d401680e707ce 0x37e2068a1c805b) (w 0x14721f3c29f0625 0x28f41804a97888a 0xea41d5833c9533 0x155c1b28a149537)) (q (w 0xccc50b4a158aaa 0x14fe50a853f07ca 0x3e61ba80f908a1 0x13e250bc39f0929) (w 0x2a7e0ff8a9d8986 0x22861f788a10729 0xc32365c2e70d95 0x24e427e4aa185c2))) (q (q (w 0xb8c2bf4939860a 0xa7c5504aa38a72 0x2a9e4528580954b 0x160a554c0fb089d) (w 0xa3c1304aab88ae 0x1dc420886ac955b 0x1d5c20886aa955f 0x1a9c20886349563)) (q (w 0x2ad614785589567 0x2ade20584110d71 0x2adc362840d0fb5 0x1f0420d86b69573) (w 0x2af614583129577 0x24fe060893f0a11 0x91c28980970461 0x2ae455d87cc848f)))))) (q (q (q (q (q (w 0x1ad420687ae957f 0x2b0e46488749583 0xdce23583730899 0x11361fb835b1401) (w 0x2b16361840d0fb1 0x99c130808f0461 0x2b2607e8ac2958f 0x12fa565c4571419)) (q (w 0x10f42a94acd91b2 0xcd425b833b0966 0x2b4622b844e959f 0x1d4c569c39f0e8d) (w 0x824105868695ab 0x2b66237886695af 0x125a56dca9b0419 0x4ec4404add873e))) (q (q (w 0x108c3914881859e 0x2bc05a86ee8e47 0x2b860aa849e95bf 0x29120d1c3e90345) (w 0xa3408e4a458196 0x5960b28736823b 0xca239bcab71575 0x2dc56f43298642)) (q (w 0x19ce0088672956f 0x27422e5c5070b95 0x215c52b4abb816a 0x1e5e0c7879694af) (w 0x2852511c8df1445 0x62c0164a1591c2 0x265e4a08996805b 0xafa339c1950ce5)))) (q (q (q (w 0x1401642bf88ea 0x194e0a08652805b 0x17c2517c475145d 0x150428c45f18ed2) (w 0x23b418645418d22 0xa1c175830c95bf 0x1efc1d086a095c7 0x1a041d086d695cb)) (q (w 0xc36143830c95cf 0x12f233ec95f0cf9 0x140d44ae9868a 0xd143fb4aeb8462) (w 0x3bc2844aed8f7e 0x2bc609a86d095df 0x200a0d8c1b10cd9 0x1422579c7f70986))) (q (q (w 0x126a1a3c0c1068e 0xccc19b83dd075a 0x2bd605b812687bb 0x5244ec4af781ea) (w 0x27b60a489ec95f3 0xba257dc1b3158d 0x93c2aa42e98292 0x1a5c1d187b095fb)) (q (w 0x34008863495ff 0xb12580c7eb000e 0x89c44e4b03811a 0x2c162368582913b) (w 0x9b613681b30c21 0x1fac3f385230fdd 0x220c2918594960f 0x1c00680110c6a))))) (q (q (q (q (w 0x440bf4523960e 0x2c1e2588007001a 0x5e2584c21d0ce5 0xe8c3dd4b0b8022) (w 0x2ac43a44b0d8d3a 0x2c3e26185489563 0x16a2588c5a309f9 0x92001c0ed0006)) (q (w 0x129c27240ed878a 0x2c4e11382c28b53 0x89c308802304c5 0x6945848262962b) (w 0x14ec2bf40238046 0x232c1ac8958962f 0x1e5a4acc3fb07fe 0x1e5e16e81cb1626))) (q (q (w 0x2c661b0835f0ab1 0x12ea568c3af15a1 0x16c455a4b1b8986 0x18561a286148b63) (w 0xc4c24e81bb0231 0x5a4189411982d2 0x10440538840956b 0xa4c583484184f6)) (q (w 0xb8c1624b1d8512 0x114024894e963f 0xfb40648a249643 0x3400886a6944b) (w 0x2c8e35e80070d7a 0x5ea4dec9bd0b01 0x1502592c011000e 0x2c9e147828b160e)))) (q (q (q (w 0x4400680070dfd 0x66c3a34b298f6a 0x17c37f4b2b8f6e 0x2cbe2af85f0965b) (w 0x1a2a598c52d0aa9 0x17c3454a87950e 0x184c2af86f29667 0x2cde170857e966b)) (q (w 0x2ce634e805f0f75 0x2cee3b5855f0fe5 0x1c1a48ac19b1229 0x2cf60068011000e) (w 0x2cfe09c81350cfd 0x2cf25a0c41b0921 0x1c3014b3d8fa6 0x2d0e3ef800d0022))) (q (q (w 0x16525a2c2eb061d 0x256422745958022 0x20125a3c3c5136e 0x20125a4c35b06ca) (w 0xc425a5c35706be 0x140c25d4b4d82a6 0x148443645038a92 0x254c2a488590976)) (q (w 0x2c4a436c82310fa 0x29043d84b4f8396 0x2d460ff83049483 0x9625a9c0b50259) (w 0x1f603e8b55842a 0x198a5abc1531481 0x11e42c045cd8b9a 0x154a331c7cf0db2)))))))) (q (q (q (q (q (q (q (w 0x1e0a259c4b70966 0x288a404c1fd1012 0x2d661928323065e 0x2d6e14d82a31651) (w 0x151e27282bf0a8d 0x24a613989290c81 0xc425aec3e5087d 0x5444374b5f8412)) (q (w 0x25860c7896090df 0x4925b0c1570251 0xa145294b63816a 0xb5616a82d696cb) (w 0x213c16bc0f110e9 0xb5e16b812896cf 0x23f20b9c04102e5 0x5cc0f84b6982aa))) (q (q (w 0x117422c85f882e7 0x279e20b89e688b3 0x9c613c82710b25 0x15c62a4857109f1) (w 0x239427e856b0929 0x2dae2f588770bd2 0x2a6a276c38109d9 0x11f6250849d08fa)) (q (w 0xe12389c713139a 0x3bc0924b6d840e 0x2d9c36c40ef815e 0x23409e81370d6e) (w 0x496097812b0252 0x2d9e29882990aad 0x13f424a84e71555 0x17a42f588e510ee)))) (q (q (q (w 0x2dbe4e6849c9557 0x2dba5b8c4c30f8d 0x13bc3174b6f89de 0xf601e811096e7) (w 0x4463c887c516dd 0x130c2a4891909f1 0x2dd61c589cc96df 0x1d8c5bbc55f0f95)) (q (w 0x2dee0a289d896f3 0x2a6a5bec12f13b1 0x2dfe24e849f0862 0x27fa5c0c52d0b01) (w 0x92c2c049ff852e 0x1cd60a787349707 0x27c2418c39f1061 0x148424d857d072e))) (q (q (w 0xbbc38149f18802 0x2cc41b288a4970b 0x13c45494b879176 0x2e26381855f0f96) (w 0x1ada5c5c4a50975 0x95c43a827b016a 0x4a404f808d0206 0x15743e74b8d8256)) (q (w 0x7fc3e44b8f8ec6 0x178c41781f11723 0x2e441804b938336 0x222c1598858972b) (w 0x228c5ca85e31726 0x1d240cd877b0f9a 0x13041358b309147 0x254c2f184bb172a))))) (q (q (q (q (w 0x2e440f885c5105e 0x128c3a4819b0566 0x228c2af87cb009a 0x1d8c3968b8f0ef6) (w 0x10cc2778a129727 0x9cc45d86b70876 0x2e4c5c88a9904d6 0x66c451855f0f96)) (q (w 0x1d243b187910f8a 0x1f1c3bd8b8f0e5a 0x2a7c4b388589147 0x139c3e487c70336) (w 0x1f3415784790b06 0xb345c7872d0e92 0x1d8c45182cf0db2 0x14b43e549678ef6))) (q (q (w 0xb3c4b3855f0cc6 0x1d8c3bd88a3059a 0x1c0a331cb8f0ac6 0x1cd617582ef0e6a) (w 0x2e12075c0eb121d 0x13e43e448a385d6 0x2a660fb87c892cf 0x15c34a81531719)) (q (w 0x25ec0fd87c8970b 0x7c400b8a99170a 0x1f3438087c30f1e 0x130c3e44b858336) (w 0x129400e870e9727 0x12ba387c4bb097a 0x129420985f30cbe 0x17ce25d85490a9a)))) (q (q (q (w 0x95a32fc82312a6 0x17ca5c2c19b170a 0x175c445883f0cce 0x158c32f85c5170a) (w 0x197e108819b0f9a 0x1f34295c52b1719 0x2e4c159865f0336 0x2e3c3e086630abe)) (q (w 0x1d243e687630e5a 0x12ec54c8066970b 0x175c2e3883f03e2 0xacc32f8279170a) (w 0x1f0438087c30422 0x2e4c39687490336 0x198c3e687630abe 0x2d3434a4067971e))) (q (q (w 0x7cc1a4873500be 0x146213cc1f10036 0x1e3c3878077045a 0x12ec25187cb0e02) (w 0xd2639687490336 0xd2400d80830b1d 0xedc13c81c7056e 0x8fc31c85f50bfa)) (q (w 0x105c55f84130466 0x15342f984a50a42 0x199c25d84bd0a92 0x174c44585c7107e) (w 0x1c043c782530bae 0x1d240cd87c10ac6 0x1d8c2af8b930e5a 0x19c5c786630f9a)))))) (q (q (q (q (q (w 0x96407582b88037 0x12ec32285db0b36 0x2a64138863b094a 0x66c38087c303e2) (w 0x18e42d280ac8107 0x12f403e801d094a 0x254c15c82590976 0x170c2e285dd10fa)) (q (w 0x7613d819b0106 0x12ec32285db0a55 0x714138863b094a 0x2e4c033801b003a) (w 0x1d2438087c30336 0x1d8c2af87cd0e5a 0x228c5c4401b8f8e 0x1eba00ec299053e))) (q (q (w 0x2054273865113c6 0x13041b284bb1426 0x66c00e88bb1662 0x1f2c02684a30f8e) (w 0x1f1400d87c90abe 0x1cb43a487630f22 0x6e33187c1171e 0x19e0ea81c503e1)) (q (w 0x1f62808b931715 0x4aa041c0970459 0x259a056c09f029e 0x764033882f0ca2) (w 0x8f42f9406783aa 0x175c445883f0cce 0x2b412c40eb84a6 0x18ec03e86450bb6)))) (q (q (q (w 0x3ac13d82710d6e 0x1f0c0cd8b9300ce 0x1f2c2b187490e02 0x1f045c7872d0f8e) (w 0x157c00d82af0cc6 0x2e1c5c040678ec6 0x1f2c03387cd003a 0x198c00d82cd0abe)) (q (w 0x2e3c3b187910f8a 0x12745ba89948037 0x1272033c46d093e 0x1344506407d910e) (w 0x1f245b8854c815b 0xbbc288854681d7 0x160c4e68383112a 0x264c24f88170c5e))) (q (q (w 0x5a40888867093a 0x157c3e587910f8a 0x6c440b411188da 0x10fc1cb8b9301d6) (w 0x264c24f87c70802 0x1f3413d8157093a 0x1f2c3e4846d0e92 0x198c08886b70abe)) (q (w 0x3ae3b18b8f0036 0x283445d84ef12bd 0x11b433180eb003a 0x2e3c00d855f0f96) (w 0x6e3b187910f8a 0x7614482930e05 0x15fa075c21f140d 0x21d2088c24b0492))))) (q (q (q (q (w 0xd9400f41698162 0x121200fc8bb1662 0x22ec5988b8106ca 0x7161b285568363) (w 0x71e4c18539099e 0x28320eac21f14b5 0x230c27c845709ce 0x22ec59884010982)) (q (w 0x17a42af88e50f96 0x6c45bb423d860a 0x8fe269891e8363 0xb3c22b86d90b06) (w 0x21dc1828a17059a 0x13fc32e865b0bda 0x7fc3e387cd0986 0x1ebc3e4839f0e5a))) (q (q (w 0x1f2c5658a1684e3 0x742af887709e2 0x1d8c182823d0bd6 0x9ac0d8423d8036) (w 0xb3c55586d9060e 0xe7c138823d059a 0x1cb43e487af03fe 0x1f043b187910f8a)) (q (w 0x1ada0d8cb8f0ef6 0x6c409781411452 0x6c63bd801b0f82 0x8f6122824904c1) (w 0x264c38984ef0759 0x120c0ae8583093e 0xb3c14286d90d6e 0x1f141828307059a)))) (q (q (q (w 0x22ea0aecb910f22 0x76277801d12be 0x1ada138c3ab110d 0xe5c142849f02ce) (w 0xe1427f8b6f0d2a 0x17a4261882311ca 0x5743d787c70bce 0x1d8c3e4872d0f9a)) (q (w 0x1dec5c781b108da 0x59e0b38b7e82bb 0x1dec0ae8b910e59 0x28344de801c82bb) (w 0x1f142af87cb0a5a 0x11b400d87630f22 0x760d88b8f02ba 0x1adc07881330db1))) (q (q (w 0x4ac0948167148a 0x1e443e281250d2a 0x1dec0d8801d025e 0xeac43741258036) (w 0x4dc35b869502bb 0x120c44386d90266 0x1e443e28b8f024a 0x7600e81b10ef6)) (q (w 0xa2c38188a316bd 0x49600d801d050e 0xc3c189820b1145 0x2232092c01d024a) (w 0x77417d41b18ace 0xfd213cc2c50596 0x244a15bc3170636 0x7fc00c42b9868a))))))) (q (q (q (q (q (q (w 0xd262fb85ae85f7 0xede2898515034d 0xd04204839d1395 0x1a4c1cf869a8683) (w 0x76c4c744178a7a 0x156c30942038406 0x174412a452b9106 0x9cc053892a8a7b)) (q (w 0xf8c1b2843c8a93 0x1aaa2cdc5570aaa 0x1aba2d2c9050c4e 0x1b1a2d7c9051296) (w 0x156c36145c38ab6 0x174641b868c8b8f 0x2c922e9c55b0e3d 0x155a2eec195001a))) (q (q (w 0x3922f9c5390536 0x18922fac0330546 0x237c3f3462794fa 0x16563f385948c5f) (w 0x160c31b84db08a5 0xb9c07d8581058a 0x2aac42440fb88f2 0x2812229c1ff073e)) (q (w 0x5e4130463783fe 0x198e1d789488cbf 0x1c0631b899f142d 0x1c3e50b899f13c5) (w 0x13a61cf84e9142d 0x1c4e37082d90ff9 0x1cd650b88791091 0x1efa3c8c05f0dad)))) (q (q (q (w 0x9d453147c38aba 0x1e4434047c58816 0x6c62b781b08f23 0x20de18188490e25) (w 0x22563fe855d0ed9 0x1eea451c7c30ec1 0x4c59a49058abe 0x197a495c009001e)) (q (w 0xbd4549465f82fa 0x50c340494989e2 0x226430a494b8276 0x66c574496791aa) (w 0x9d4205854c931f 0x28161a284be933f 0x12f2509c2230589 0x2d8c3114a5b83de))) (q (q (w 0xc1443c8a169533 0x17c35048798276 0x9d45804aab8f7e 0x17c3404acb8d0e) (w 0x1c008863295d3 0xbcc2f84b25801a 0x4431142f385ea 0x1b5a5b7c00d000e)) (q (w 0xf4c1f74b718276 0x13fc328889912ce 0x102c1cf84c30686 0x14c42aa4343868a) (w 0xec61d888fe96eb 0x1d6a47fc55f0eb5 0x53c1874b7f8aba 0x2e1e0ed85dc970b))))) (q (q (q (q (w 0x2c1a5c4c05f0d31 0x200a5c5c2ef05d6 0x2e3e3b88b8d8aba 0x99a412c2eb1049) (w 0x63c1064b91816e 0x17c00c4b938316 0x17c42ae871e972b 0x157c2ae88008be3)) (q (w 0x1dcc2ad876e972f 0xdd40c1476f972e 0xb745af4b978642 0x1b040a087829733) (w 0x2dbe3f18b6e9737 0x1ef25cec3450fe1 0x1dc25cfc6b50836 0x8245a64ba18836))) (q (q (w 0x2e962ee81ec9747 0x2e9e35b813f0d29 0x2cfc351813f0d01 0x2c8c09a8b24967f) (w 0x2ea61778ba2964b 0x200a5d5c4c30f01 0x1ab25d6c6c70836 0x11843724ba19742)) (q (w 0x1b5c23087be975f 0x1b1c20687ce9763 0x2ebe5d788029767 0x16c25dac55b0b29) (w 0x62c0d981bd0c22 0xe7c4104bb78516 0x122c2498495173e 0x2ee620686be9043)))) (q (q (q (w 0x2eee35a81350dad 0x2ef636081350dc1 0x2c9459181350db9 0x2c9611e8ac69647) (w 0x19ca5bfcb7f0f11 0x57c4c84bbf945a 0x2f0e33988ce9783 0x22ec37484cd0879)) (q (w 0x137c4dc4bc59662 0x11ce33d808d08e6 0x2e0421e8b8b0dd1 0x2cc445d859b06ca) (w 0xb745a74bc78a5a 0xffc013834e9793 0x15743d64bcb84ce 0x2c9a5e7c75f179b))) (q (q (w 0x1bf25e8c2870ce6 0xa1c593415f82be 0x2c9e2ae88828dfb 0x2ed438f4bd38de6) (w 0x1eec1d0869c976b 0x1ff42ad87f897ab 0x125c1cf8bb097af 0x156c3df4bd98926)) (q (w 0x9c5134bdb8f76 0xfec1fe867b0cd6 0xd9446e466b8802 0x8742d884cf0666) (w 0x1f7a46ec28f140e 0x2c045848523106a 0x2ed2291c21d16de 0xe7c5eb4a27843a)))))) (q (q (q (q (q (w 0x1c4b94bb597b6 0xf145e54bdb8ce6 0x6540038b0a97bb 0xbbc0324b0b801a) (w 0x2f7e4d9876c80cb 0xfec1ff83590881 0x2f862968a148883 0xbbc278853b00c9)) (q (w 0x2f8e59785948a77 0x19ec1458b1502f5 0x7544dc85dd0646 0x11445b8bc909be) (w 0xb845898227058a 0x99c0d98b0883ab 0xb8445b8aa104c6 0x2f261458bda9373))) (q (q (w 0xe7c24b850b0c49 0x1ab42ae86c697b7 0x2f9e2ae868a97cb 0x191a5f4c1e70419) (w 0x13fa323cb93049e 0x2fae26183a70402 0x200c3df83430fed 0x157438e87ab0ffa)) (q (w 0x82c07582f897db 0x3ae18783131322 0xbe65038aeb158d 0x29a2575c20109f5) (w 0x16a25f7ca6f14c2 0x17c3db4bf1888e 0x2b942308ae697e7 0x1b0420687c895cb)))) (q (q (q (w 0x2a1c2ae8aaa95cf 0x73e49081ce97eb 0x16c62d886470aa9 0x2bcc3508aeb0ff9) (w 0x31c32f49218ffa 0x6525fbc9370256 0x2fdc18982e90416 0xba60a98bc10df6)) (q (w 0x2fd4174815301d5 0x237c5a34bf78ede 0x1ba246fc3c50206 0xf1407684411236) (w 0x140d4893e9237 0x2d640c28bd097f3 0x2f46254828b051e 0x2f445fdc0ff0a11))) (q (q (w 0x2f460a98a391302 0x1ac03883630071 0x2fdc5e88bf48073 0x17c3de4bd18ede) (w 0x2e45124bf78d3e 0xbce17382f2944b 0x14ea077c14501dd 0x51c37d453b831e)) (q (w 0x2c0e0478b0297fb 0x2fba08cc29d0231 0xf6c1ee4bef8016 0x13b625684ec87bb) (w 0x25ea0acc94102b1 0x111c163417582ea 0x14fe470853e888f 0x1dba4bdc14f10e1))))) (q (q (q (q (w 0x13bc2a34bff97de 0x125c57284928a8f 0xcac4f2865e95cb 0x22ac50a852f087a) (w 0xb1416e8611162a 0x137c2a0452f844e 0xb1416582db0a5e 0x53c13189370246)) (q (w 0xc2c5a7452f844e 0x14be113852f0dfa 0x25045cb8a2b0cbd 0x99c06380c10a83) (w 0x54c2d888dd036e 0x16c62458bd10a5e 0x73416585410a45 0x14bc06380c10a56))) (q (q (w 0x2b9431488230c32 0x524245814f157e 0x16c40a98bd1025e 0x3040bd4523825a) (w 0x4142914541818e 0x1864513452397a2 0xc2c1458105058a 0x122c5e8852f0a46)) (q (w 0x1a9a185cbd111fa 0x215a291c633026a 0xc2c5e8852f820a 0x87426a8b168617) (w 0xc2c1708a79058a 0x242c52e45b1820a 0x217c29b843d0656 0x6cc0de85550ab2)))) (q (q (q (w 0xb1410185dd044a 0x53c17088b714f2 0x16c45c981051542 0x54c185848b1542) (w 0x7860f085dc8b63 0xa1c1478b170142 0xb8445b85b10516 0x19cc5d245b18616)) (q (w 0xa2c14387970c33 0x22dc2d8830f0432 0x13ea2d8c30b05c2 0x1dc434582010986) (w 0x15f227dc76d0ed6 0x2fac3f9485f87be 0x239434e87f90ffe 0x105c24b862b0abe))) (q (w 0x4bc2d888ab89f6 0x122c0a78abf02a6 0x242e5148abe91bb 0x289e345813f0d59) (w 0x16c429d8afb17c5 0x237418782eb0626 0x8dd8616 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949415999091163636252678),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,46),(13,117660227911766),(14,117660630597718),(15,1139547611231355057),(17,68915671629080378624761991),(18,118761685926023),(22,6789163015433541066887),(28,53198934889711963091337350),(30,85837127663781805736280075),(37,16616688715103144019930474951534026758),(38,1139547611231699126),(41,544755278406032920444406988938),(44,842273746773524627),(50,139104597057709),(51,626472622208469602206330650777),(62,76472970819351583693226144),(65,950361788171845811),(67,1013416031312617608),(77,12618009843415447429145),(80,12617998506),(86,1139547611231707356),(89,76473745632148872733720770),(110,968389381022212249),(111,29319845718421472788291606),(117,5111768917316847455612533420032145),(118,133605160050823),(119,10537345171),(124,14765236363),(125,1139547057717338269),(136,139104060121269),(139,1134992872366907451),(140,1013428676367556761),(142,869296444452053046),(144,8301958174457740894356),(146,9335016373882610393174),(172,1026931779137937562),(173,1139516820946133145),(174,123708548259985),(175,106114483200145),(178,106114214731921),(179,8412728728487013326993),(180,64684283546847403920375894),(183,80273610948643),(185,91284893901607603404111910),(186,2028404386284037923462673126735878),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,122105197422654854925770786),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(208,626472622208469602207538938050),(209,134706416558269),(211,1121530463943147702),(212,11275657350),(213,139102986281117),(214,7302553858654636807934968194465862),(215,1089992070465749194),(216,37783396393906147640672288),(226,1121530463271854264),(227,9335173998771600531624),(228,133605428011155),(231,102266125508768),(234,1139544309341053111),(235,36574286124867380446691360),(240,1067478468093370536),(246,1139516821147631786),(254,79169199677487),(257,869297544769151130),(258,1026942224498704541),(265,93696068076206599713513494),(267,6272586602631016144947),(268,1121502422705299616),(269,11289920815357093109778),(278,837769598330101906),(279,1089971177462849682),(280,1089973376486105234),(285,133056008208589),(286,103916131229862),(287,16980484253),(288,134156727894231),(291,134704335896755),(294,837755299443515453),(302,837771247530205330),(310,1094477526137757873),(312,76472970819354333076275345),(316,76169411027718040785748122),(328,100616656593031),(340,74960522106096258303393944),(347,188022327369750),(348,108202661326189092844003375),(350,9664593967),(351,139103389196475),(360,8929061886975671803965),(362,123617277192009961460531234),(363,7895927125809529143382),(367,851266649557827642),(372,8965986915718276554897),(377,1139514620849135674),(380,8929061902373466046632),(381,7583834161),(389,1135013221251162159),(390,869298094457921712),(404,1026942225639629000),(416,3579060206902842753046),(417,20106885910747251165509637504210698274),(419,101167351988371),(420,307043587818360484003345612858),(421,12027736550504451858438),(423,118211594076294),(424,14362927238),(439,181424519471114),(441,1013425378637856907),(446,1504253408134668358),(449,1026940026280878283),(450,13577312602188029493265),(451,118761685852295),(452,9150598488137598763160),(454,53199082463666751790989448),(455,124258572648602),(456,76471679376098848704438396),(466,133603213631627),(472,156546505898354161178027518096747805097990),(475,1121529912039489715),(476,1522279351851835410),(486,1089988771796639890),(494,123709354041488),(499,1121502421899878560),(501,1094493471136735379),(508,299615645461932312131952443417),(523,9664471121),(527,9187505488733838868674),(528,8412692696941886718105),(537,9187505488733100589209),(544,74961665925842512922214550),(547,995407130697097386),(550,1049457474863251650),(553,5131915129334377348525698933186592),(556,123315045737123898500644930),(561,1121529913046376658),(562,851282596369686674),(568,9298276040561604960416),(569,1094477526070386835),(571,6774572421017909044438524787998786),(574,68917073725751215135105169),(576,118210050654355),(578,9335079443521531822237),(579,12618036865563303231567),(582,1661881594719895584),(583,34156139369260888915304480),(588,12987052816778589241376),(594,23757471843),(595,1982691),(596,125903880405126),(599,13724936101522781667380),(601,16711983320),(602,9298226478424037605530),(612,36574286156395326617550880),(613,139104060383445),(615,15638003880),(625,6494033124652764766344),(628,34155991763780352463994912),(630,37480722217142522764345388),(634,279805884750272098667825020966),(635,13245271208861257801798),(637,614074479849259887381199577120),(641,931039112868091513011654033446),(644,100616052621459),(645,124825834094778407486939215),(657,47153715432770366409023521),(658,133605092442251),(659,1531927),(660,500916249596007452038377671161135122415682),(661,1135040156803350662),(663,14429937847),(669,1139547061408506029),(670,1589801458478759958),(671,9298280542510085734567),(672,873798944500670602),(674,1139547609419415733),(675,9335070427526318096539),(676,26296534923593984359268377),(688,224308694499386),(696,7627097172625338603273428251639856),(697,76473745596118426715701408),(700,1728659),(707,14351864145614343323654),(708,123155705282656),(709,14647012050793696149510),(710,14315123789751604543522),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,1089970077414260850),(715,3023169),(716,2810167),(717,75264635291046463315312792),(718,3350793),(719,1139544311153000629),(720,3481873),(721,106115490054193),(722,1116992773347090489),(723,3547417),(724,133056746307754),(725,3416349),(726,3547421),(727,1116998270905163831),(728,73147908162446157459234863),(729,3187015),(730,10738671763),(731,7969961822627082592394),(732,14429667463),(733,103366643630219),(734,534854176828936409132123234440),(735,3186987),(736,1445681871819456550),(737,138548666589208),(739,133051108532248),(740,3547439),(741,1819518576525467666),(742,3055923),(743,3252579),(744,105562780467247),(745,1135006073687965811),(746,2548015),(749,3547447),(750,1026919682631098536),(751,13872496542762075086873),(752,80273610948675),(758,3547457),(759,14647165200672710262850),(760,1135009372759752872),(761,1139547609419391129),(762,75263602025642968384438417),(763,14942313105852063088706),(764,15052993570294320398402),(765,3318091),(766,3318099),(767,3187019),(769,80273610948710),(770,819741454247182390),(771,100065961025590),(773,3481935),(774,3514703),(776,1094477526137757862),(777,1089951383434608754),(778,465561775529117575319551556915063255744546),(779,138553499009120),(780,76472970675220451356410024),(782,3514711),(785,80273610948720),(787,1589827849979445286),(790,309521583996816496009782427728),(791,15369650290),(793,702641815480746012),(794,1116972981198831736),(795,111225344855148633803726895),(798,299616552525258930575983132742),(799,102816283836555),(800,96718234826095207838384153),(803,9187582036731216961680),(806,102266796220470),(807,136355885326525),(809,4464548965583463874585),(811,34156139261156903524630560),(812,9334921798841869369497),(815,7158165463545855164550),(816,1008906933858443360),(817,1589886672844808214),(818,1544791853705740358),(820,14094516411),(821,8929192507862171172953),(825,1026919683100868776),(826,11806208973589243494429),(827,12987070831177165439005),(828,102816485294234),(829,14161469587),(830,616567892451844588970341572791),(834,133605831188693),(835,819754099772031030),(840,133605831123122),(851,684627416971264024),(868,103366643826845),(869,139100771664029),(884,133605831155925),(885,1135043461982617785),(887,819735405792378934),(889,837749804301860922),(891,864771402066083904),(892,224305472954378),(893,10738704523),(894,76171292622637906039029932),(895,80273610948686),(896,279807093454708262015361998880),(897,963869287847886934),(899,1008886590141939808),(900,103366643761291),(901,1253523),(903,34156139369260889183739936),(905,1134992875521056829),(907,14429716615),(909,1445722007819452472),(911,1135006073687965820),(913,8412728729038313152706),(914,14765605011),(916,15100780698),(919,15101026461),(920,1094478076094881962),(921,1121529911972421813),(922,279803768724178326555694850080),(923,1008923974476701785),(934,14765605051),(951,16913416378),(959,864790096045736000),(968,85771571027996),(971,9335169500120043937965),(972,299615645461891771489036132384),(993,16912072763),(994,299610809352780439751368302624),(1026,133605160050886),(1027,1639378441399271468),(1028,105562780344367),(1029,12322934001327489499206),(1030,196819561537603),(1031,196819561537571),(1032,34156139369264188121284678),(1033,111228259602855062919766096),(1034,3383655),(1035,1139544312227045589),(1036,1117015860474355808),(1037,1117015863091576921),(1038,5608355196092069716057),(1039,2810177),(1040,12987624804168506245152),(1041,3449209),(1042,1139516820744831129),(1043,13208413754460270772294),(1044,3088753),(1045,1697919188905623600),(1046,1802435),(1047,3383599),(1048,299615645461932311582263738393),(1049,36574286124865180886564896),(1050,13872496542763753201752),(1051,96723363430780763346690080),(1052,2941281),(1053,36573843430029008950460454),(1054,79171683098705),(1055,3481959),(1056,4464580488031405129753),(1057,100617260548153),(1058,11142297321521979711530),(1059,307042076661049923723839471650),(1060,11806425149669892284448),(1061,702623118883528763),(1062,1310867),(1063,10738671751),(1064,9335119975917305544858),(1065,8965991420966902775942),(1066,15100723345),(1067,14429905050),(1068,11437526296992653131814),(1069,837771247731761298),(1070,1445708812606111776),(1071,1139540462862508243),(1072,139104596893867),(1073,15101075606),(1074,995401079087431744),(1075,8412728728487013384346),(1076,1121523864993988761),(1077,1139547611231568050),(1078,8539496118570289373311757392994342),(1079,123709018415257),(1080,14429716633),(1081,106115221553297),(1082,963850593868234838),(1083,3514721),(1084,279803768724178326555963293725),(1085,1445708812874547232),(1086,3449143),(1087,86322065752122),(1088,29319845686888028321480733),(1089,1134987379708313724),(1090,76169447916704787734986908),(1091,9335079445721964413122),(1092,1139531664957218976),(1093,3383607),(1094,36574286084320138514333728),(1095,2629943),(1096,19647073926779507122053142),(1097,16980418780),(1098,16912957552),(1099,3449175),(1100,3383639),(1101,3088727),(1102,76171477315281164759933111),(1103,13208413754460270542886),(1104,26599578134329822517215302),(1105,16912957518),(1106,1139536064882999490),(1107,9150593984536427307062),(1108,2892119),(1109,614091406360472668513549803552),(1110,9150593972441799458873),(1111,12550668427),(1112,1116977929001156728),(1113,14315123807345938333762),(1114,7121280982050149761170),(1115,16980418748),(1116,102815075868819),(1117,1139547611231617208),(1118,133606032556210),(1119,16309330098),(1120,1139516821147631770),(1121,29319845722916825407553568),(1122,1532054),(1123,118761685434515),(1124,7932924192900087103622),(1125,14430003350),(1126,14429905056),(1127,1139547611231699122),(1128,14429716627),(1129,8412728728488221696160),(1130,3383631),(1131,2892111),(1132,2941271),(1133,1139547611231748312),(1134,614091407393711060858157408303),(1135,133605092409483),(1136,16711983288),(1137,842274297670213779),(1138,3481969),(1139,73146911988722182323912850),(1140,1661894789933236280),(1141,1286294),(1142,1116994424628682904),(1143,13557252179),(1144,86321998798998),(1145,118208037339289),(1146,118761685803158),(1147,8412683687543608795336),(1148,100059182391313),(1149,102816753819802),(1150,1532064),(1151,105565599457344),(1152,12550611091),(1153,13872496542762679066649),(1154,16240984123),(1155,1121523865061171353),(1156,14765670587),(1157,9150593984536494997593),(1158,14429667475),(1159,1261591),(1160,12282183827),(1161,13208332681418425950255),(1162,31435871654542306642878486),(1163,13872496541113814548536),(1164,139102985822317),(1165,74962366942651355906621575),(1166,849303339624973870246088081440),(1167,16980197533),(1168,623996738513868558472355110944),(1169,9335079437474352136386),(1170,118211057508499),(1171,1117027414004408500),(1172,279794095952431733781381193750),(1173,16241942714),(1174,1094493471136735385),(1175,1008906378531954727),(1176,120960373448851),(1177,139104060407989),(1178,103366643761299),(1179,133603012305043),(1180,7464719092241632526356994136080416),(1181,12550815914),(1182,864793943195304000),(1183,100616455323795),(1184,1597594),(1185,1693488158186602552),(1186,123708011397270),(1187,1139544860908855483),(1188,1139547611231264925),(1189,702640713217089569),(1190,864770298594459695),(1191,133605092835482),(1192,9298023808193998954652),(1193,3449191),(1194,76473524235177996792119450),(1195,118211594215559),(1196,8412710711340798935190),(1197,9039931536143424225474),(1198,8412728726839155589314),(1199,9187505493132019597506),(1200,1116998273120706712),(1201,1026944424931295426),(1202,6288294749438710112992674367979542),(1203,68623707732133345900019043124610875426),(1204,1121530462936432840),(1205,1121515066820534441),(1206,14094123147),(1207,12416508038),(1208,824256599552082054),(1209,100617260548230),(1210,106115020226720),(1211,106115020095632),(1212,1139540462862344379),(1213,14429986969),(1214,828762948696940713),(1215,8302007728900605739158),(1216,1310859),(1217,1139547610493149365),(1218,1094477526070509718),(1219,136905573728361),(1220,1103514961828012178),(1221,1094477526070542490),(1222,869298094457823392),(1223,108202698242195238399959087),(1224,106115221528736),(1225,123709823721632),(1226,9335169527061367455961),(1227,1026940026146586778),(1228,1121530462131003561),(1229,15100756113),(1230,873796744135131270),(1231,113643491624268673533354039),(1232,133605160050838),(1233,16980222106),(1234,8966135548799832473746),(1235,123707608735891),(1236,12986944727638752886809),(1237,139104597319868),(1238,136905573990569),(1239,118211594494102),(1240,1400655221998616608),(1241,118211660873787),(1242,1020120928945452853645846184016),(1243,14094540954),(1244,76471679376112044857458838),(1245,1013430876196315281),(1246,139104597278893),(1247,11806479192865420607517),(1248,133605831139506),(1249,12617998514),(1250,124808664146098),(1251,8966135551548611543186),(1252,1544788004408262688),(1253,29319698144468883111936022),(1254,8412728726838417309849),(1255,1094478076094898330),(1256,10268885137),(1257,1099011914909311159),(1258,12550668445),(1259,12550643857),(1260,1310877),(1261,1286289),(1262,139102986395821),(1263,29319698112943136233275424),(1264,963875878675734592),(1265,13577312604388730871887),(1266,1094477526070411403),(1267,12987052816778052313120),(1268,106113208074385),(1269,11879637126),(1270,139101174431901),(1271,1139547609687875765),(1272,911200341774156197037389709401),(1273,1310743),(1274,15101173914),(1275,15101255833),(1276,8929066404872709161106),(1277,1261601),(1278,138554371711148),(1279,1013416031648391321),(1280,972895731106513090),(1281,1121523865061089449),(1282,13208332681419566997542),(1283,101167352135848),(1284,869295345343209638),(1285,1121529913046130869),(1286,1139547611231781084),(1287,968374534997622918),(1288,15101214925),(1289,1094478076094881946),(1290,136905573728423),(1291,12987016787981905813536),(1292,1121529911972389045),(1293,1612413468148555846),(1294,29319845722928921377816598),(1295,614085967264501865862003212471),(1296,8929070911221921120426),(1297,9298276039463033012434),(1298,118207634554904),(1299,6862873421734660751393),(1300,12282232985),(1301,73147908202978552159813771),(1302,15369437304),(1303,139104462938299),(1304,15235514578),(1305,123709354016928),(1306,100949475365906288218857546),(1307,1026937276897755330),(1308,12282232967),(1309,128107534688406),(1310,1445686270402904102),(1311,869295894427861136),(1312,123154966773807),(1313,8265010628267090763823),(1314,100615448510550),(1315,34155991687204313848217632),(1316,13208337187768711700559),(1317,9335169527061367455956),(1318,29319845722916825340444701),(1319,827042477460455760500823244872),(1320,118761685926041),(1321,11806353092076122865689),(1322,1139516820409286813),(1323,100615649837142),(1324,2908499),(1325,13208337187766832341039),(1326,873799495061913738),(1327,12323911273100780077126),(1328,1089992620221554834),(1329,29319845722916825407619104),(1330,103916332474506),(1331,972895730502123655),(1332,14094393483),(1333,102816753819818),(1334,14765211787),(1335,14765482123),(1336,12282183833),(1337,6774522901905032740218755923238930),(1338,1089988771796639898),(1339,12618099930801560543254),(1340,1139516821147566234),(1341,29319845722928921511723030),(1342,1860043827621675046),(1343,76473487157030168680571050),(1344,1008891537675518010),(1345,6862891410292029530137),(1346,36574175471427282584936465),(1347,102264245534767),(1348,118208238690451),(1349,819734302320672815),(1350,100065222246447),(1351,873796744336457862),(1352,14429937799),(1353,1139547611231781052),(1354,819702966239420470),(1355,9003105606939358675099),(1356,5903651742052110123120),(1357,8412728724089973784721),(1358,13577348635934797389872),(1359,111225640025577860217970735),(1360,1139516821147680944),(1361,1139547610761617589),(1362,9335174003719671251113),(1363,9335151504963860447420),(1364,120960373448861),(1365,138548129792047),(1366,1121502422369714342),(1367,9150422813659485626426),(1368,9150548930945954291766),(1369,74959009283906837427200087),(1370,1013416031379914905),(1371,84122774093878),(1372,1117015863091470423),(1373,10268844167),(1374,869295345208991904),(1375,1117015867252736089),(1376,963853889651286094),(1377,6752183951195412414550),(1378,8929233021562488823895),(1379,8929061902373466046630),(1380,56524034273455306490036310),(1381,74960116241692341310070841),(1382,1544791303614152742),(1383,1121522216330772632),(1384,10335526995),(1385,819717261098623030),(1386,100062068351030),(1387,7121262966551994310710),(1388,8412728714191080497306),(1389,564568667813847574484555759784),(1390,12987016787981637378080),(1391,74960522106096258035064984),(1392,123709823778961),(1393,1139516820879220912),(1395,963853890657984601),(1396,702640712008982556),(1397,34155991763778151293124625),(1398,138546787311687),(1399,100616052646035),(1400,7084252339176946802713),(1401,1135043453861634153),(1402,100616052621465),(1403,100616052646041),(1404,1581213),(1406,1121523863249158325),(1407,1008885488952279121),(1408,1116991675178483832),(1409,103366643605651),(1410,139104060448956),(1411,124806650757288),(1412,8412557571359201657000),(1413,1026919682631073959),(1414,1089950282312196177),(1415,13872496542763753201720),(1416,111228296694536228559487056),(1417,1094478076094898346),(1419,9335169527061367193780),(1420,136903225057464),(1421,13208413754460270772262),(1422,1121521114201645228),(1423,1139513522210095258),(1424,133605092581515),(1425,54408008319310178454085665),(1426,8929075414271926919334),(1427,1134987379708313659),(1428,98967590600782),(1429,100060793004071),(1430,657601420891381777),(1431,837768498281513075),(1432,1139547611231748280),(1433,837748700830187567),(1434,1089973374204067974),(1435,1139544861982597307),(1436,133050571571247),(1437,16241868902),(1438,1008905284121591904),(1439,702645114417979425),(1440,12987052816778924785689),(1441,98967590600806),(1442,1139516820946329760),(1443,1094500068206264470),(1444,133606300901577),(1445,133605092892873),(1446,106115489988753),(1448,11806425149670160719904),(1449,10336018567),(1450,11437247068317056942099),(1451,1008912430208385071),(1452,138555110088899),(1453,1121498023584800846),(1454,9150688561780017922200),(1455,869298093786661009),(1456,15101075610),(1457,87971266240647),(1458,11806461196059701379097),(1459,1121529912375124149),(1460,15101026449),(1461,97020909219052508233990176),(1462,13577312602188029632529),(1463,98967590600816),(1464,702614873418768417),(1465,76473561128677689418907842),(1466,1121529913448792245),(1467,133055268962363),(1468,133055269781590),(1469,1286297),(1470,1286177),(1471,138551351525440),(1472,1139547611231649980),(1473,1139531664621772981),(1474,106115490054297),(1475,1026919682966642856),(1476,79171682951215),(1477,1139535513248047272),(1478,138555109081147),(1479,138555109621880),(1480,101167352037529),(1481,12148154512),(1482,647185),(1483,111611772813446),(1484,869297544030847121),(1485,864774698855833633),(1486,61578490273863),(1487,1116976276981882958),(1488,9150422813660022513722),(1489,106115489964177),(1491,7895891089862395871265),(1492,139101174341777),(1493,864757656492777536),(1494,9298275989428407902297),(1495,9298275991627162722397),(1496,1134992874514653262),(1497,9298122867041077305433),(1498,138554706239569),(1499,76171513983567890065268905),(1500,684603224963620951),(1501,702645111263707169),(1502,702645112270495777),(1503,6789212565475876470904),(1504,869295894763380881),(1505,626472924476817994559859818664),(1506,5132066197314019215469570044534936),(1507,5132066197313945383445734060523672),(1508,68915892994512863303663766),(1509,968389380955103382),(1510,16913031227),(1511,16913031354),(1513,1135009370477772934),(1514,1089950282312065105),(1515,16913416304),(1516,106394769987724187775205408),(1517,2332756910304692370853152015638560),(1518,1094492919300546710),(1519,118211661480048),(1520,1139547611231355047),(1521,1089973376486047912),(1522,138550948593688),(1523,102264246083600),(1524,130304007536784),(1525,111225640025575111036100625),(1526,76171476734245887617228848),(1527,133055269789835),(1528,1090000867028189339),(1529,6845489169),(1530,138550948528175),(1531,136349106503727),(1532,100616589541523),(1533,12282232979),(1534,10537279627),(1535,138554707198091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2374145828717c5 0x23762d8830b0a76 0xc361758b930619 0x54c543855f1671) (w 0x6cc17c4ae58b62 0x86418982eb158e 0x16c446e8ae5051e 0x296c1a145b18616)) (q (w 0x1a6434984c3068a 0x1a5434d868f0d06 0x23945f58bf28d07 0x1ee246ec4970c56) (w 0x2fdc34188dd00be 0x105c24b8625102a 0x14042458abf0d07 0x16c40a78153025e))) (q (q (w 0x166c0568bc491bb 0x2374147852d178e 0xc2c2d8848b029e 0x23761058abc815b) (w 0x2e4252dc2871689 0xc4c51f8b3f0366 0x152c5fb4abd93da 0x148424886291046)) (q (w 0x8340d5806508ae 0xa3459f82f10622 0x1a0c55e826b0516 0x16c44858501082e) (w 0x6ae245830b015a 0x197c301826b122d 0x125c31488231302 0x7cc52a4683832a)))) (q (q (q (w 0x178414683431646 0x260432f860302de 0x2fe4594839f0d06 0x2374580819516de) (w 0x6ac51c81251752 0x140424581d51216 0xc2c0568a5b0b62 0xa3c00f8312824b)) (q (w 0xc2c2d880ad024a 0x1e5c5e489b8815b 0x22aa092c2e1116e 0x54c1868125025e) (w 0x19ac18580ad0196 0x32c0a9830d024a 0xd3a092c30b015a 0x4940b7c3c51236))) (q (q (w 0x53c05680cb0916 0x26e40828202824b 0x24c42b41ab8196 0xa3c13181ab0462) (w 0x2f840a9830d0196 0xc2c092828f04ce 0x2b446680ad0196 0x4962af8764815b)) (q (w 0x6ae056815716ad 0x7563b583450ec1 0x1a74101c55f0d15 0xc2e2af86ac8463) (w 0xd143de430d8d86 0x19ae19185168b63 0x23f2341cbfd0e0d 0xe5c41547978356))))) (q (q (q (q (w 0x28cc21f482b8a9a 0xe261c483ad0942 0x1dba3cbc7970edd 0xe0c0d748ab91fa) (w 0x5e4556490b893e 0x2efc003800d0022 0x150c16d8bb7032a 0x360f1828f11c2)) (q (w 0x2b4008c1250fb1 0x11b44c983889237 0xb8446e891b0713 0x21c3cb81ab061e) (w 0xb8448d83130376 0x2f8c0d58797061e 0x296c18782e105de 0x7b2043c1ab0f2e))) (q (q (w 0x2c5c27881e11612 0x249c2c041bb916e 0x6ec008846d093a 0x296c05680870516) (w 0x2f8a0ddc1ab0f2e 0xa2c0dd82e105de 0x6ac3cb8a5b010e 0x2b1c0d98b0a810f)) (q (w 0x86418982e105de 0x296c043828f11c2 0x2632043c1ab0f2e 0x76c37e41bb8356) (w 0x17c20f0c2271626 0x23a41c241ed850e 0x1dac3b084c30f2f 0x1dc43b68aaf0d16)))) (q (q (q (w 0x10443cb48e98ec6 0x1b1c3508af30f7e 0x1e5e2ae87cf1006 0x7b410488e9057a) (w 0x9ac14681e103e6 0x6ec0d58311061e 0xadc3c741bb810e 0x6ac46e8bf483c3)) (q (w 0x21c0dd830904da 0x28fc17480ea856f 0x6ac184826d056e 0x1bf2075c1bb010e) (w 0x1282136c22705ba 0x128c1cb8a230dd2 0xfbc41384ff075e 0x19b444c881511ca))) (q (q (w 0x130c1a2854d0cce 0x1dc4557876b0ec2 0x20aa15bc7630eca 0x1b1c57980710822) (w 0x1e5c5c6855d0f9e 0x2b40f681e9056e 0x9b4146828b04d6 0x6ec0d580eb0626)) (q (w 0x7bc41d41ed810e 0x1dac3b084c3068a 0x7be3b18771155e 0x2a6c33383cf12cd) (w 0x1044038854d072e 0x2bcc3fb87bf03d2 0x1f3c38f86a10d8e 0x1eac3f787dd0e3a)))))) (q (q (q (q (q (w 0x9ac4ba85010aba 0x2d64189828d0516 0x7a451c803880e3 0x7bc0388b010d3e) (w 0x25d405681ed0402 0x9b4146828b04d6 0x6ec0d580eb0626 0xc4c1368895010e)) (q (w 0x6ec04381ab01d6 0x2cf41048a408073 0x3ae236888880e3 0x248c1d685150a8d) (w 0x2e5c228849f105a 0x464148843708da 0x28241148a410712 0xa2c46e83130366))) (q (q (w 0x6ac0568189031a 0x83208cc039010e 0x11b424f40eb81d6 0x12dc2998adb0377) (w 0x3ac10481951356 0x296c056831100e2 0x46401c80870356 0x3ae236889280e3)) (q (w 0x15dc32788d309c9 0x177433986910a32 0xbbc5c58b3d01d6 0x21c056811900e2) (w 0xe60d5803914b6 0x1c654e88291069 0x1d92043c22502f9 0x1daa08cc7630816)))) (q (q (q (w 0x1ff20cac7f70aba 0x80434c41ed8ab6 0xcbc50f41ef8fe2 0x2d2c250420d863e) (w 0x2574500426d8846 0x112a145c3c51422 0x25744bf428d878a 0xa461d488cb1536)) (q (w 0x6215bc97d140d 0x6401c88cd0356 0x2c042058b3c8073 0x157c3b541ab8e06) (w 0xba62bd845085bb 0x1fe4184c55f0ed9 0x1f2420587d68713 0x157c3b844378ff6))) (q (q (w 0x462336c7ff0a33 0x44336840b16ee 0x1bf61cf89ca8d23 0x8323b1c2ef16bd) (w 0x1102106c32b0646 0x8a4062851b07ca 0x231a1e4c3c907d6 0xa143cc4441818a)) (q (w 0x1bdc31186a70f2f 0x645ff88298c06 0x20ae01c848b157e 0x23f2463c13f0d19) (w 0x20ae41588cb825e 0x1eec3f983430f95 0x2f5c2ad87150f46 0xd0e00c89211012))))) (q (q (q (q (w 0x6a4162818b12a1 0x3f4284825f028e 0xe41a182250182 0x97e2458abf1056) (w 0x4bc1a1c0fd0a11 0x153212fc82b04be 0x17b441188491756 0x20ae24b86310c52)) (q (w 0x645eb8bb51196 0xe43b7825f04d6 0x1a9a12fc48b157e 0x4a4080893d0282) (w 0xd0e0978343025e 0x232e3ad81410d59 0x234e11389711309 0x11cc474c3a51051))) (q (q (w 0x2afc01c801911a6 0x13ea48dc25f0916 0x13ee00c89210aba 0x27c5ec866308a9) (w 0x13ec5fe812d06ea 0x246c01c8895003a 0x13ee081848b157e 0x113c1f486eb126d)) (q (w 0x3fc11483cb0a36 0xe400c84fb1052 0x97e2458abf04be 0x2c9c1a3896f127d) (w 0xd0c465812f1302 0x12d212fc03904be 0xdd40e685a9071e 0x25ca1c7c4a70212)))) (q (q (q (w 0x20a21f4c225018a 0x2eb225ac019071e 0xfa425a841b0b8e 0x233225ac25f0072) (w 0x12d612f84b5025e 0x23a420d83a50d4d 0x12d41a183c90032 0xd0e12f80390916)) (q (w 0x1dbc24580cb02dd 0x1620b7c34304be 0x14aa02cc8e312de 0x2c402c425f871e) (w 0x97e0b7825f00b3 0x2bd21a1c14d1171 0xe3e09d86e101e6 0xf262b485671185))) (q (q (w 0x2d640bf889d0cbd 0x5bc12f8059074a 0x230a25ac76f04bf 0x1dac038856d0ad6) (w 0x721e4c55d0792 0x1dcc01c80bf17da 0x2fb45ee801c89f7 0x9ac27d85010072)) (q (w 0xf243fb87730f32 0x645bf81ff0a02 0x97c0b784b50072 0x1b3c43f8af48793) (w 0x157457b86e689f7 0xf24097813b09f6 0xe40b7825f16fe 0x13ee5fe86228793))))))) (q (q (q (q (q (q (w 0xf2612f83c91129 0x1004205892d0039 0x5bc12f84b50792 0xdd4515416f8072) (w 0x32c37b89e504bf 0x16a2060c93d0182 0x734537837510a2 0x42406086f711a6)) (q (w 0x2f6c3bc43c98dee 0x1e141e483e90ef6 0x1e0426180c111a6 0x4a2060c6af0836) (w 0x306060812f127a 0xe4060893d14e1 0xa1433f40c182de 0xf26261879915d6))) (q (q (w 0x1afc41e82851055 0x139c2c243c98792 0x14ae22b8a6e896b 0x16ea331c1ff1186) (w 0x30400c8663059a 0x115c04889308cc7 0xb1416688c3025a 0xe43318829044a)) (q (w 0x1bae00c80c103fe 0x1bac08481071051 0x2afa375c0190072 0x4b2415c48b0196) (w 0xfa4353882b0212 0x122c375841b157e 0x5044ea86a28dd7 0x304375812f0276)))) (q (q (q (w 0x2794005825e8dd7 0x20d448c8a9e84bf 0xb14112817a9057 0xe7c3db483d858e) (w 0x239443b882b092e 0x17a42f584571046 0xb3418288c30bce 0x5bc3318941107a)) (q (w 0x41400c80c103fe 0x20ae53886ea8cc7 0x2b240b4c0bf02d1 0x198c205882b0212) (w 0x3cc31946638dd6 0x20ac08080fd81fa 0x30606086630276 0xb1c166852b0ca5))) (q (q (w 0xe43c186c1039a 0x15f2295ca710182 0x1484331c45109b6 0xa14329888d08ae) (w 0x17062e083048dd7 0xb3437580590d81 0xfa441e82cb086e 0x14ac3118013044a)) (q (w 0xe43c1816f0916 0x41c31140598182 0x16606080590212 0x164097838f1735) (w 0x16601c80c10f06 0x1de41cf89e11395 0x306065801d013e 0xe3e526845714d9))))) (q (q (q (q (w 0x1e6414286ad0d46 0xe3c36f452b83fe 0xf245fe852b0ed6 0x32c55f80c103fe) (w 0x16400c848b0072 0xebc22b8a7a8183 0xdd41c7c45508a2 0x30405f801d0816)) (q (w 0x2fe02c8039013e 0x1d82060c48d09fd 0x93446143c9920a 0x4b2246c45708f2) (w 0x231c35740bf817e 0x2fe4fd80be8a57 0x2fc01c89110ded 0x2c605886fe8dd7))) (q (q (w 0x20ae0be817904c9 0x27ac1b580d900e5 0x26401a81a9036e 0xf2c4aa826506a2) (w 0x1eec4d18b470452 0x1d843da86930abe 0x250435a80b11056 0x9ac1428397073e)) (q (w 0x7fc3cc8aeb0182 0x2f8a04cc0190986 0x6140c38169168e 0x110435384a90306) (w 0x102c20d801d041a 0x122c01c80990802 0x102c1f5801c8133 0xf2c227848d0802)))) (q (q (q (w 0x1dac301855f0fe6 0x1640b780390132 0x6437581ff017e 0x142457a86a68133) (w 0x1bac04c812f0282 0xfec00e4099817e 0x1de2058c4010816 0x148426480bf873e)) (q (w 0x2c42af87850a36 0x1bdc049808d012a 0x1e04261875b0206 0x2dc09a86ae81b3) (w 0x4bc078812b0da2 0x3fc37b40d981b2 0x26206cc0d902df 0x3fc37f41a98206))) (q (q (w 0x7fc26180c1073e 0x6dc07f8602836f 0x291446441b78032 0x5a4353420d81fe) (w 0xf1459a4169811a 0x740b480b1012a 0x6a40db840b0836 0xe402c809901b2)) (q (w 0x3c405b86a282d3 0x3fc31940f18256 0x4ec0a080f101ea 0x26406c8169025e) (w 0x1ee204cc0590072 0x189444c83ef068a 0x10dc1d784570926 0x253c22a8451003a)))))) (q (q (q (q (q (w 0x122c2af87f906ea 0x1fc402c876d0072 0x115206cc1030132 0x8a41e5851f09ba) (w 0x188c3b6855f0ff2 0xb3c421888c81e3 0x3dc28d86e10a42 0x254058855f0ff2)) (q (w 0x188c0788093011a 0x1db401c878301b2 0x13ea02cc09900b2 0x50c370869b15de) (w 0x1e0c02c812f0276 0x146a02cc0390132 0x157c3b04099877a 0x36623c844e8163))) (q (q (w 0x2204078c1ff0e75 0x11e437287bd073e 0xdd4401845108ae 0x1e1c12f87710aba) (w 0x16441be86f882d3 0x1841a28a17146a 0x17ac46a88770f7a 0x1704182819d0bc6)) (q (w 0x1e9c38c873b03fe 0x18d403b87cd0fea 0x89416682cb0386 0x5a431a87a9107a) (w 0x1643fd80390f0e 0x285c46b8a34833b 0x115422b836d0f7a 0x67433683cb089e)))) (q (q (q (w 0x1fec3e681690c6a 0x5a601c80590fea 0x18c42f680f10609 0xb345378457142e) (w 0x19b2078c7bd0b76 0x19b2078c0f10a4a 0x18d406283e9168e 0x1fec3f5816901e2)) (q (w 0x31601c80590f0e 0x16406281031161 0x2bbc5fe8634818b 0x4ec0a186e50d3e) (w 0x1643c380c5025e 0x2c51540598072 0x2504050883d0092 0x31608582f68093))) (q (q (w 0x752078c9e10ef1 0x8320b4caed0aba 0x147a0cec3ed0206 0x23320d4c093012a) (w 0x50433f41b7828e 0x4ec07e41d58286 0x18ca07ec93d0202 0x157c3c2420d8276)) (q (w 0x4e4346425f8eb6 0xec2132c94b0da2 0xbdc2c04351876a 0x14b4236836b937a) (w 0xed61988b728763 0x2621dec4cd1405 0x15c418040998a66 0x20542f686510cce))))) (q (q (q (q (w 0xc7c1fb43e98c8a 0x674096431f8646 0x2dc155419d8196 0x5e40be865f04d2) (w 0x24c20bcc1870306 0xdd422542ab878e 0x25741c5899487d7 0x81c523438b884a)) (q (w 0x12a65968014891b 0x284227dc1370cfd 0x684284c95d078a 0x2742292c41d1126) (w 0x104435a45338172 0x4cc09e86808ae3 0x13ee27d86a28b77 0xf32336c10314d9))) (q (q (w 0x79402a46eb8af2 0x2382036c06d00e6 0x1ce0c9818d054a 0x26920f2c2070d15) (w 0x1be619283230026 0x25b237fc1011335 0x7742d4473b8206 0x77427247cd8a8e)) (q (w 0x13ee2dd84fa9057 0x20f635681330d9d 0x1e222d7c5af0e81 0x3244ce48438aba) (w 0x7960a381e490ff 0x75435c813d0d2d 0x976047825c83ab 0xf9a44ec4b312d1)))) (q (q (q (w 0x299a458c29f12d6 0x7fc18040cd819a 0x754295877c9173 0x4ac05c82a88a57) (w 0x108c44348c38196 0x23265b88778918f 0xc1a425c84b0f05 0xe7c5cd48d78b4a)) (q (w 0x23a610583e691c7 0x19fa482ca870031 0x4cc09b86a70dfe 0x4044cd85ba9223) (w 0x1c5c48886a30c66 0xe8c52345bb8902 0x1a640cd86889223 0x1ae0df806a9237))) (q (q (w 0x285a079c0f311e5 0x9d443648f390ee 0x1fc40cd875290db 0xeac0aa84a09243) (w 0x24461038910925b 0x1f5a464c8c90f61 0x192a49ec6e10276 0x173e25288070b9e)) (q (w 0xaa2313c4a30c4d 0x6e400f464b92ee 0x24fe5838bc2900f 0x19aa4a5cb390e71) (w 0x19941f7466b864a 0x25460aa86a08ccb 0x17e24aac1570625 0xa922fcc4150832)))))))) (q (q (q (q (q (q (q (w 0x30c30949698496 0x133a4b5c12b0192 0x2bc309496d9476 0x1b0c4c0896f816a) (w 0x4bc5be86e3026a 0xa7414b859492e3 0x25d6097812a852f 0x218c3ec497192e2)) (q (w 0x2aa43b7497792e2 0x158c09788aa92fb 0xc4c02a806a9157 0xb845f1820b1302) (w 0x12741f2858105d6 0x1f9c54d83a908f6 0x25c43ec812f0f4a 0x1b8c098869d1752))) (q (q (w 0x20040dd8af90d86 0x25c43ec812f1156 0x1f9c0338bfe80ab 0x25c43ec812f0f4a) (w 0x25dc05c896f00aa 0x4bc4c880550542 0xea6080863e80d7 0x1544b780b917fd)) (q (w 0x1654105894a8c7f 0xc3c189863f05d6 0x4bc02a806b052e 0x1564b887d910c6) (w 0x2602035c46f0dc5 0x25bc095463f825e 0x1aa31fc12f0c7e 0x1e1431f86c30266)))) (q (q (q (w 0x1ae4b887d900aa 0xf6c4be80f501b1 0x1ac24f8a9b1157 0x4cc34e86e308fa) (w 0x1e1431f86c3027a 0x4bc4b887d900aa 0x252a02ac7a50fce 0x160a035c9d5028e)) (q (w 0xe7c42e447d89a6 0x1f643ff8b650c7f 0x10844ae841f0d86 0x29d420087a50fce) (w 0x11f416682f10f0a 0xdc406c87bb0ff2 0x1ac3b7891f01ea 0x107a035c8ab00aa))) (q (q (w 0x28944e8447d86e2 0x13bc3e685828d3b 0x112c22883bb067a 0xeee3f387a5114a) (w 0xc1431b82cd0969 0x18c431585ed11ca 0x25c41cf81ff092e 0xe5c5708b0c896b)) (q (w 0xc042f488e509fa 0x12bc2e6821a8dc7 0xf8c25a87ba8437 0x1b8a257c40107ca) (w 0x1b0c27382cd050a 0x10c44ca85810ffe 0x7fc25787d9085e 0x12be3fc83e507c6))))) (q (q (q (q (w 0x294a25ac2d916a1 0xa4c13145cd903e 0x32406186f68dc7 0x207e12485808f9b) (w 0x1d60f181e900e9 0x1d02455c2e5058d 0x16ba4b7c6af014e 0x2a6c24f45a58b4a)) (q (w 0x58424e45af82aa 0x24b403e41618906 0x9244d5407d82aa 0x66c00c49718a72) (w 0x120c0a5849c92ef 0x3c009801492fb 0x1d9433a86da801f 0x7543be497f8efa))) (q (q (w 0x153c50341d5967e 0x26f422184e4931b 0x70459484f110c2 0x14b428b804d0512) (w 0x1ec24c8c8bb11b6 0x5043d789d50b76 0x95c18380a7025e 0x1714417887d0bc6)) (q (w 0x1cac59581ff03e2 0x1d1c2af87610386 0x41410b45c58d6a 0xc042f1888b04a6) (w 0x288459581ff059a 0x9ac5ad85c50e56 0x1eec2af87611546 0x133450185590e8e)))) (q (q (q (w 0x2a8c3dc87791652 0xafc3da878d0166 0x26443dd855f0ec2 0xb9422384e4842f) (w 0x1d8410b81cb13ba 0x85e4c887bb0abe 0x26642ab8a6b1651 0x1ed43c68575114a)) (q (w 0xef419e444789e2 0x27bc29b89891652 0xb0c49a84470b02 0x13c415f87b50f1a) (w 0x26443dd855f0ec2 0xb8c4d68b28857f 0x157c3b082bf0aee 0x85c27889910f76))) (q (q (w 0x29f210bc21709aa 0x13e458e86511656 0x128c3db84e709e2 0x2cac14a8ac0857f) (w 0x2d243d884bb0926 0xec4464881510ee 0xb944a485e30bd6 0xb3422b8b070602)) (q (w 0xafc5498a0d0222 0x128c3db877903fe 0x704260826b094e 0x236c296889d0e56) (w 0x1ee410b84a71176 0x85e0ff8a468383 0x21d215fc72f0db1 0xc0655d8bfd0686)))))) (q (q (q (q (q (w 0x269c55d86ff10e9 0x260443a43438f82 0xe451c828f068e 0x4bc47e812f0036) (w 0x4ec1a186b6868f 0xd1c3bd801d0266 0xd1c397801c8687 0x1ada1d8c3430db2)) (q (w 0xec43e081410602 0x743bd83430db2 0x3bc16b4301868e 0x1a5409c86d9025e) (w 0x213c18087c1174e 0xc0409787c1174e 0xb5e097884e81df 0xafa1a1c8af10e9))) (q (q (w 0xd1c00e877b026e 0x3be180869501de 0x2dd215fc24915f9 0x25a42ac43018532) (w 0x149c44843478aa6 0xec60ff80ef0d6e 0x24040a68abb0685 0x1a5402f87ae8687)) (q (w 0x1d240cd83b10686 0x25921a1c01b0e5a 0x1f3a1d8c5c90bb6 0x115c23084e712f2) (w 0x18c432e849509fa 0x1a5410083a70762 0x4a436c809f02a6 0x3bc0828af9025a)))) (q (q (q (w 0x66c00d83430ef6 0x2d82100c72d0e92 0x224435b4343820a 0x4b4094809f02a2) (w 0x1dec0ff810501de 0x6c10087c10686 0x1f1c39687490336 0x80604b822e8037)) (q (w 0xec60b3815d110d 0x2cda1dec9f304ad 0x111428d444789ce 0x6c3e444bb928e) (w 0x1d5c48b87508037 0xf1c1e2822e8aef 0x1a562af87548b8b 0xc4418781b9170d))) (q (q (w 0x1b662af873e8373 0x49a37fc90f07e1 0xecc53946058c0a 0x22644b383ef064e) (w 0xd1424b862511aa 0xece2118524864f 0x14963b882750eb5 0x1cae1d481cd11cd)) (q (w 0xc4a0f8c1ff03e1 0x361478219001a 0xfcc1fa83d10771 0x1cb6236876e87a3) (w 0x1f622cbc5970c6d 0x17ac3968877142e 0x21123a4c45716a2 0x17b42e483050562))))) (q (q (q (q (w 0x1ebe0a98b388563 0x1f9c3d289a30679 0x1dbc4eb8bd48f83 0x189444c86fe90eb) (w 0x14c0a28ac5092e 0x154245887513ae 0xf841d78bff0f96 0x2aa40ac8371067a)) (q (w 0x1f9c3d282050ede 0x52c4eb80528dff 0xcf41f086ff0fb2 0x8140ac8aa906e2) (w 0x1e943f3876f17fe 0x121422740538f82 0x2d420acc7a50fce 0x134c2be45978b2e))) (q (q (w 0x56402983df123e 0x14e3d287e7090a 0x920acc02f01c9 0xf7e23c806b0892) (w 0xf7c06c838711ed 0xdc423c806b0fce 0xf1c06c406b923e 0x1ae035861301ee)) (q (w 0x36402983330dd5 0x362029c0f500d6 0x11e411f80f510be 0xcf407a89a280d7) (w 0x1da423c882d00d6 0x392035c0530abe 0x21a41e680910116 0xcc401b84330546)))) (q (q (q (w 0x292c045c4cd0666 0xa2072c3330ed2 0xd3420f85b70192 0x1da437983cd0062) (w 0x26a018c3330662 0x4439f826b0b9a 0x26e4be8a030ab2 0x232c1cf885d16a1)) (q (w 0x100421a80110eda 0x133418680190136 0x292c01883c716f2 0xb7c17882cd0666) (w 0x3943b083af0ac6 0x1ac17980f501b2 0x11e441680530abe 0xc611f84790b06))) (q (q (w 0x14e13a89b110b1 0x1c22035c2e70d91 0x130c48a409b839a 0x3de139825681cb) (w 0x8fe32286710a05 0xb7e19083230cd1 0x1b1a1c3c22502fa 0x31c1c343df8b8e)) (q (w 0x121657387d6870f 0xe1c11380cb17dd 0x1e0c3898304870f 0x1efc25a87788a07) (w 0x1e222dbc7b90dae 0x1f5a2e3c7fd03fe 0x2b1a2e6c41715fe 0x1772364c1b3100e))))))) (q (q (q (q (q (q (w 0x15622eec1b511f6 0xfca375c2950872 0x1c2620686ff814e 0x3610c82e10019) (w 0x28fa389c95f0ab1 0x1ec23e0c3130366 0x6405687cb82ae 0x6f459887c290bb)) (q (w 0x86451f87c1164a 0xe43b0828f10ba 0x217614789548f83 0x2b43d880390f82) (w 0x11ac4dd47c18032 0x78c594824f0cfa 0x5ac10c831311ba 0x2b43c687b10f82))) (q (q (w 0xe414788e10032 0xa1c11e830e8cfb 0x87414382b6847b 0x2b43d8421d95c6) (w 0xe1c13342878032 0x3424587ca856f 0xa1e33e8039050e 0x7742ee8b071179)) (q (w 0x9240da82271316 0x89c1318269139e 0x1423988d2836b 0xa54219815884d3) (w 0xe1e266898c82b3 0x20d2239c18f14fd 0x28f442445dd8816 0xccc29b8aa68cfb)))) (q (q (q (w 0x1f2e20584928f83 0x29da15bc2b704c1 0xa4c15b485f9132 0xe2c4854869834a) (w 0xe2e24e81bb07ca 0x21d60a8846d0939 0x49a44ec9a912fd 0x14b428b48bd81aa)) (q (w 0xcee19d87c091a7 0x113219cc3390769 0xdc42a3431f863e 0x1260828048876b) (w 0x22a226c12f0b75 0xc6c1a8408b831a 0x151e005872a86a3 0xcea0acc32b02b1))) (q (q (w 0x150c02c433b865e 0xcb619683388b77 0x71a045c32b0115 0x10941d941c78512) (w 0x56605d81588673 0x146a1d9c42d01d9 0x27c1c7472b8c9e 0xf6403c821a8f83)) (q (w 0x177c06882550472 0x169c20880a704f6 0x2264333861f0bb6 0x86e07a88f080f3) (w 0xb1211cc4c31081 0x75a1ecc2e10976 0xb8c58344bb8816 0x45404e42e385ca))))) (q (q (q (q (w 0x4560b1849c813b 0x58e00c80ad0c2d 0x1862172c2eb0b3d 0x1b222cfc2e1116e) (w 0x18660c58039051e 0x982364c15715fd 0x150c5168bbf1616 0x2852130c039051e)) (q (w 0x78c130823d049e 0xe410c828f0626 0x28443d6895e8433 0x91c2a18a2d0aba) (w 0x6cc55681bd0aaa 0x864458828f0626 0x645998039001a 0xa1c006821911ba))) (q (q (w 0xe20dec1570072 0x71c17c421990ba 0xe4147801f0c32 0x9840f38b04803f) (w 0xb8450a81b30a72 0xa3c10c801f056e 0x290a0dec039037a 0x6f41898019015a)) (q (w 0x71e1438039051e 0x2fc44bc401f803e 0x98453c8b1303ce 0xb840d9821d170e) (w 0x28b40e3801f056e 0x7e01c828f0a86 0x69429f89370e0d 0xe4147801f0316)))) (q (q (q (w 0x198450341b3837a 0x1f7401c828f0366 0x6f400f8019015a 0x1e5401c828f14ba) (w 0x2b60de8019015a 0x6ce00f81bd02c5 0x40432389e50a7d 0xa3c0d982b7142a)) (q (w 0x2b6056801f0072 0x2b401c81530019 0x3600f81bd02c6 0x7e02f81530d41) (w 0x5a425c40398626 0x10344ef40ad902a 0x6ce465876482c7 0x6f635682850ee1))) (q (q (w 0x1cfa0e3c0771349 0x9d43fd42198a4a 0x283210ec7530f06 0x1e5a11ecb8103d6) (w 0x1ee435a87bd173e 0x9ec41842478f6e 0x1b3c16c8772849f 0x51c51c4117822e)) (q (w 0x1144530845484c3 0x5be081816e850f 0xa3e12c859907e9 0xbda292cb9d0f71) (w 0x14fe1248be3053e 0x2f8a30cc6950e7d 0x191e0c9818d0322 0xe7c05380551395)))))) (q (q (q (q (q (w 0x257c2198011061a 0x19863d284010c8e 0xcdc1b88475035d 0xfb43b786610d2b) (w 0x19841a287f28cc3 0x129c1b883ba8cc3 0xeee3d2841f0852 0x2cec1a283271395)) (q (w 0x44186839f0282 0x1e1434a895f0866 0x1fe43308755001a 0x1e8c38a83bb16f2) (w 0x1004323876f0f4a 0xdec26283508777 0x142c31b806300c2 0x2cec00c8a35090e))) (q (q (w 0x157c3b386f10802 0x189444c88d50776 0x343ad862b11ca 0xbda1a8c3bb0abe) (w 0x24cc02281dd0062 0x11d44d185a90b06 0xdee3b7837109de 0x122c1a881b315b9)) (q (w 0x10cc20f8b790802 0x157c3af800d06f6 0x443b686470776 0x191c006837b12be) (w 0xd461dd855f0ebe 0xe7c4e583450ed5 0x3e4018437b8eda 0x107a018c76f08f2)))) (q (q (q (w 0x1140d785a909de 0xdd4225845107b6 0x160c53285a881f3 0xdea253c37109de) (w 0x2de418680a7026a 0x1004323841f0866 0x1b3c1a886190ebe 0xd461dd855f0062)) (q (w 0x3e623a80f9094d 0x3e44af83510021 0x157c3af86470ede 0x129a07cc3c90776) (w 0x16a423a89a3008a 0x1161b8876f09de 0x1c3c02a855f1195 0x4422b83c90712))) (q (q (w 0x25c4260858109ce 0x154c12481110532 0x14e407c85f30a8a 0x14fc2ab43518ede) (w 0x2cc29b833b09e2 0x126c1b0837b867a 0x3e4323876f0e5a 0xeee018892b008a)) (q (w 0x3e4323837b0edd 0xdee018892b008a 0x124414a840d0619 0x23540cd86250c32) (w 0xfdc5bc8a3509ea 0x16a422b836d0886 0x3e443089bd0aae 0x129e1cf876f09e2))))) (q (q (q (q (w 0x25b41e380c90309 0x66c27a801b063e 0xdb41ba82f90c32 0x13041c4892b0b52) (w 0x13c41e48b3b0022 0xbe63b78be30032 0xc7e02f806f0461 0x153c17c8b8703be)) (q (w 0x2f8c1e48019094e 0xd6c1b484cd1676 0xeec008837b06c2 0xd4407c86470982) (w 0x4ec39a41df8712 0x37e05380de85f3 0xbe636782f90eb5 0x1543c282d10e91))) (q (q (w 0xb442af82f885a3 0x11b400884570062 0x17c11842d18ede 0x156413582d1169a) (w 0xf240ef838901f2 0x160c00c8647170e 0xd445f184f103ba 0x7a418f41dd8ede)) (q (w 0xe24168858303c6 0xd741ab80190792 0xd445f184f10166 0x191c49580450ede) (w 0x441cf80de85f3 0x160c186845708da 0x2de417c82ef120e 0xf240ef838901f2)))) (q (q (q (w 0x1dbc1a88be309e2 0xfea17cc33f0c32 0x61418fc3c70186 0x2cc07c82f9069a) (w 0xdd4323892b008a 0x1dbc27881dd0b52 0xd1a17cc35117c6 0x160c0c282ef017a)) (q (w 0xff41fb8443078e 0xe5c396849a817b 0xdb451a83950022 0x1e121a3c3c9068a) (w 0xc3402a82a11092 0x94c15c80a70a1a 0x17b42ed895304ae 0x2de41a3860f0c12))) (q (q (w 0x640cd82f9017a 0x24ac07c86191676 0xf241ba81df0712 0x2f8c27881dd0b52) (w 0x2f6135876f06a2 0xb442c182cd1171 0x61217cc25f0ede 0xd1c5bc8441019a)) (q (w 0xbe42f188d51676 0x3e405e800d0032 0x24ac02280b30712 0x16a41e483750c8e) (w 0xd445f184f103ba 0x3e42ac826b0ede 0xb4400c40bd83be 0x3363b785830792))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc00c84530791 0x8c4103865683bb 0x4424d83ab072e 0x157c41e401183ba) (w 0x420eec03100aa 0x3e41c4858309ce 0x14fc19d833d04d6 0x1143b780310312)) (q (w 0x97c0ee86471256 0x4605e82a3053e 0x3e42a985750199 0xa7c13581df0712) (w 0xc405e81890a7e 0x16f2008c0110ede 0x442ac4037806e 0x1d62008c0f903be))) (q (q (w 0x5a433240bd8c9a 0x3400d40cd832a 0x12c4120401d803a 0xa8417b40f9914a) (w 0x64456788b7145a 0x11e445280f90326 0x14b4335854308da 0x62c26782be81f3)) (q (w 0x3e607c801083bb 0x234c4358243160d 0x97e46c83f483bf 0x12144b782fb09f1) (w 0x187432883ef07ea 0xd1425c8643102a 0x1b7c09d870e85a3 0xb443f887810faa)))) (q (q (q (w 0xa6c0e0804d0946 0xebc49f8b670512 0x13045a481df003a 0x14b446d88bb135a) (w 0xe3a168c3350022 0x1ec43a386b5014e 0x238c24842f99192 0x4cc4bf430d8926)) (q (w 0xc3436d877d0d72 0x187c44c85ed0c4a 0x1d4405386be8677 0xcec1a3c48707e2) (w 0xebc221844505f2 0x62c180898303be 0x9ac23684570022 0xa4c268804c83bf))) (q (q (w 0x742cd81df127e 0x100421d842906ca 0x14b422b84f105a2 0x139c07c83350022) (w 0x77e0088a9308da 0x77a168c2b90031 0x11e417b41df88f2 0x444008893f053e)) (q (w 0xa42c442f98af6 0x21ac26e825b08aa 0xfcc1d7809f11a6 0x1f543d88345090e) (w 0x17ac44c88770926 0xd6420080110bc6 0x10a400e8367086a 0xe7c19383f28677))))) (q (q (q (q (w 0x1e043bc80f106a3 0x1dd437a86251132 0xc0c4bf889d0f06 0x9ac00885010676) (w 0x10a400e84350802 0x4bc03a81d48677 0x1abc53186b883ab 0xbbc15281d50676)) (q (w 0xd9c17c818905ea 0x100421d835f086a 0xb3407c833508ae 0x77c2bd811104d6) (w 0xbe639a80188313 0x1b0435786b90382 0x13e41cd85ce8677 0xd140ff82170972))) (q (q (w 0x1f5c3ea81c10032 0x205447288771352 0xc0c2f185e90bd6 0x236c26085630a02) (w 0x22641a842178022 0x103431281c101e2 0x219437a87811352 0xcec10b87830eea)) (q (w 0x158c22b850103aa 0xda41b0826b059a 0x24fc17782f503a2 0x15ec088852d135a) (w 0x7423681df066a 0x62446d80f91692 0x20e425c41d58022 0x128c0e080f1142e)))) (q (q (q (w 0x1e0c4328781009a 0x236c260856308ae 0x1bc2e642178022 0x29243ea406f892a) (w 0x17ac40a887700de 0x115c10b83030bc6 0x7423688db0982 0x704008804d0946)) (q (w 0x1df409b869680df 0x1d40e0c2650db6 0x75414a806f025e 0x9ac166846d1692) (w 0xbd446d836906c2 0x24fc17781e903c6 0x4442968189135a 0x4407c83350af6))) (q (q (w 0xd9445d406f83be 0x3e40378b3100eb 0xc343bc406f8022 0x12440a085cd1782) (w 0x3e6206848b1352 0xdb43a9880b0e8d 0x3d401d845514ba 0xebc0cb86390b1e)) (q (w 0x12f42528081014a 0xfcc1f7880d101e 0x226440a80ad0e12 0x122407c862511aa) (w 0x115c280848b081a 0x130419983310656 0x2d2400e8169032a 0x440e285310be2)))))) (q (q (q (q (q (w 0xee0378be5099a 0xfd41e883af038d 0x286a052c0110a02 0x17f42fb80a509ee) (w 0xe8c496868a814b 0x190c27b860d08ee 0x29431c84a50972 0x14043b3876d0ec2)) (q (w 0x2542056c3530022 0x13dc30684770746 0x18e425284b90c86 0x1fb43fe87bf014a) (w 0xfcc20380ad0aba 0xd4c008850103c2 0x29600e80bd014e 0x186c41f89770979))) (q (q (w 0x29603780bd014a 0xe1c1ba851308a9 0x12f40cb8a5d0206 0x1304195861b107e) (w 0x2d2400e8169032a 0x1cec52e40ad8022 0xebc19584bd032e 0x2f9c35040f987ea)) (q (w 0x71e28183850313 0x19442db81551012 0x3e432288150bda 0x5a40ca84c1015a) (w 0x12840978b49003a 0x64006836106ca 0x71c2db40ad8022 0x191440a85ed0ca2)))) (q (q (q (w 0x20241338197097a 0x64056809f02aa 0x128409780a5001a 0x2f9401d861708de) (w 0x5a40ca83650982 0x7145a4801d06c2 0x128201dc06f0022 0xec1b0836502a2)) (q (w 0x2b60a28af6814b 0xccc19880a50912 0xfd2052c03b00de 0x61430e837511de) (w 0x21404f80b50c86 0x66c07480e7097a 0x122400c814501ea 0xccc198832b10de))) (q (q (w 0x1fb42ae8766810b 0x29404280bc81d3 0x71429885f10076 0x2d240ca801d02d2) (w 0xd941b08369099a 0xee03780110982 0x21625184b90329 0x2f940d981411085)) (q (w 0x2fe05f8782814b 0x5a400e84291009 0x156207cc011067e 0xe7c44a41458076) (w 0x185c00e80df038b 0x10ec21a842917ca 0x228c07c8457028a 0x27c47540df80de))))) (q (q (q (q (w 0x74312889907e6 0x100421d8429061a 0x185c2448559001a 0x3e4199833108ae) (w 0x37c05e88a30076 0xcd401d871300de 0x220201dc32b0662 0x221206fc7890b8e)) (q (w 0x13fc00f84c10602 0x7e008862b11ca 0x4bc2008b671109 0x7cc00f8a170922) (w 0x4400c80df0072 0x15743738895073e 0x15743d687ef040a 0x228c30b803b08ae))) (q (q (w 0x7cc0b9401f80de 0x163434585bf10e6 0x172437880e900be 0x53c5f240398c62) (w 0x2f4119826f110a 0x7ec27440df801a 0x7dc27e4145898e 0x51401c817389d6)) (q (w 0x2f40ca819b01be 0x6425a875b001a 0x17b43678773073e 0x285c31588e50c62) (w 0x17400140df912a 0x44c0a9803f0d16 0x8cc11b8885021e 0x94c03f81730072)))) (q (q (q (w 0x6540cd814504ae 0x1d6c00680bd0032 0x1bc41cf80df137e 0x17b436787730eba) (w 0x239431885db0b5a 0xe44a8a170c56 0x45c2b68b110eb5 0x1dcc1cf8003059a)) (q (w 0x225450b862b11ca 0x61a001c8a30c2e 0x22142da8abb1302 0x4e43ad8be50d16) (w 0xc097813b026a 0x1d7c3b482050d9e 0x1bc22b8617003e 0xf40ba40038076))) (q (q (w 0x94c05182b5055e 0x66c0a281d104ae 0x2f400c8be50e3e 0x3414c82a1053e) (w 0x16b42ed86750f12 0x3a450b86310bda 0x7e135855d0f56 0x1e2401cc2a117c9)) (q (w 0x228c00f813b026a 0x1b9c30b8003032a 0x225422b820512c6 0x1bc2ae87ef179e) (w 0xbb45d186a0803f 0xa7c5f2871f027e 0x22f201ec2990542 0x78c271403f81ea))))))) (q (q (q (q (q (q (w 0xd4027803f0236 0x1a8438f80f5006b 0x2940a182a30536 0x185c097803d0f12) (w 0x81c4ed86a0807b 0x17b4135855d060e 0x49a01fca170c62 0x95c04f80f50292)) (q (w 0x3405e80190336 0x18c42ed803f0f12 0x157444a803d142e 0x12240ca861704d6) (w 0xec199833108ae 0xee03788a3003e 0x24b401ecb950d41 0x5a4402801c807f))) (q (q (w 0x10d401f404f867e 0x157403788a30076 0x7944ec401f803e 0x285c31885ed060e) (w 0x115c3b08af90eb6 0x1bc30b801f112a 0xef201dc00304d6 0x1a2c0ca81530336)) (q (w 0x3405e8b950032 0x17b42ed89bf0eb6 0x1b3c4518a170c62 0x1dcc44a84570076) (w 0x9ac0378617003e 0xe43ad403b8006 0x17c201cc13b026a 0xa8414f8a2702be)))) (q (q (q (w 0xfe01c86cf0532 0xa6c34580350be1 0x1d6c05281430546 0x1b3c10280f5007e) (w 0x2f3c01d812f0072 0x1bc30b801f0ed2 0x2e5445140038006 0x257c496868b006b)) (q (w 0x2f3c001896308d6 0xe00f876900de 0x64c0c681910be1 0xe4c02885cc803f) (w 0xe62798371072e 0x226431282d7092d 0x61401c816907de 0x1c9422883af0206))) (q (q (w 0x7420080030896 0xdc421c8617085a 0xe600f8bcf0866 0x125c09780f50059) (w 0x121c1cf88990c4a 0xee00e81951146 0x225401d81030305 0x114439282a3179e)) (q (w 0xc1b8844b075e 0xfe4c380cc8077 0x100401c803b0be1 0x10cc21c8617085a) (w 0x155201cc01f179e 0x44298818b099e 0xe601c829b0876 0xee2988a0b034d))))) (q (q (q (q (w 0x2c7441f82d10179 0x130424385550c36 0xec25180cd032a 0xcdc21e8a11075e) (w 0x228c29884010662 0x4401c83ed031e 0x6b42ce864880a3 0x34c1a083a10056)) (q (w 0x9ac0528add092e 0x6640cf85550602 0x189404284bf0982 0x186c44c85a7107e) (w 0x150c05387090c3e 0x14c45f2840101d2 0xe40b481951146 0x7c028895f0c2e))) (q (q (w 0x4401d84a3179e 0x2c741d7803e8057 0x128c01580bd1432 0x63c29884010076) (w 0x45c5a8402b8022 0x3d42e886810266 0x2f3c0018b950b5e 0x3401dc8a3003e)) (q (w 0x17b44fa842f17ca 0x121c00c88950c3e 0x228c2008a11075e 0x7c01c895f032a) (w 0x8d42c9403f979e 0x96412b84c70c76 0x66c4c78177094a 0xfc05e80a70572)))) (q (q (q (w 0x14040e888950032 0x187c2ed8be501d2 0x654243861b107e 0x10044af8a11075e) (w 0x2f3c00f80391146 0x54c364403f8022 0x297c1cb849f0076 0x129431c88950bf6)) (q (w 0xc00885010572 0xddc4fa848b1146 0x17b42178be50032 0x186c41f860b0c3e) (w 0x257c50883af090e 0x7c01c88a30802 0x69432f403b979e 0x2f4149810314ba))) (q (q (w 0x5a401f85f10076 0x27d404a802b032a 0x2f3c00f895f1422 0xf0451884628057) (w 0xe41f6802b087a 0x277a015c0110006 0x100400680a5038a 0x3e421a86171146)) (q (w 0x2b3201dc02b0072 0x2694384819b0946 0xdb407f803b017a 0x65407c844b089e) (w 0xc01584350c2e 0xe601c8be50022 0x186c3058a351129 0x1b201dc8a3090e)))))) (q (q (q (q (q (w 0x62444a8add025e 0xdb422880f50206 0x2264312805f0076 0x100401c83af090e) (w 0xd7c1b383311146 0x65400184350c2e 0xa32015c0190056 0x44015801d08fa)) (q (w 0xae00f8bcf0006 0x2674046817f0a3d 0x941ba83fb089e 0x622012c28d078a) (w 0x2740734039972a 0x2940b1402f805e 0x71430b403b97ca 0xc1ca83970936))) (q (q (w 0xfe451836d0056 0x185c451836d0075 0x2ec14a802e8077 0x71401d402f82b2) (w 0xac012801d0c2e 0x228c0088003179e 0x97412d80288077 0x126c1b183571632)) (q (w 0x34001802b0076 0x940b4801c8053 0x440018bcf0056 0x5f401780290077) (w 0x147c4d2833d0a62 0x7c26e84630a2e 0xdc40088bcf0056 0x3fc001844f06ea)))) (q (q (q (w 0xfd2014c003089e 0xfc3048897121e 0xc0158025003a 0xa401d8449075e) (w 0x1b9a014cbcf0022 0x2722017c6cf0aba 0xebc01783ef026a 0x1034228844b01ea)) (q (w 0xbc0e288a2805f 0xac012801d0c2e 0xa40088003179e 0xd40c4402f97ca) (w 0x112c1e08a9b006b 0xac00f802f0936 0xa40088003179e 0xae008802b009e))) (q (q (w 0x11da017c1870be1 0xee1ca83790632 0x228c0158abb0071 0x60c0c2802e8057) (w 0xa43928bcf0056 0xc22881030006 0x135c48f40298052 0xa7c14982f7009a)) (q (w 0x28340c58b81047a 0xae01480030022 0x257c01584d11789 0x224c4d68433083e) (w 0x2834277852d0cd6 0xae00180110052 0x92415f807503b9 0x2e04449802b127e))))) (q (q (q (q (w 0x440018029047a 0x1edc54e87bc8007 0x121a008c4fd073e 0x1162014cadd1152) (w 0xae2498497073a 0x100420580ed0039 0xe617589fe805f 0xa744e68037110d)) (q (w 0x11ec241818b031a 0x14b44d6403788fe 0x1b5c1678778807f 0x3417882a8809f) (w 0x1760ff84fc80a3 0xc1a037c24b103d 0xec43ed407596d6 0x4dc09d86c50d3e))) (q (q (w 0x2163f587a90266 0xb1416382230371 0x2760548b54812b 0x2264445821307e1) (w 0x2964e688748147 0xfc2598249127d 0x1aba05dcb811176 0x33635186b90276)) (q (w 0x258a069c1330db5 0x8f405d40df82ba 0x39e16d8a128177 0x2a92074c2db0e61) (w 0xf640748673100e 0xf6c07040e98a5a 0x1fd424c87d481c3 0x1e5c35c40f98f8e)))) (q (q (q (w 0x3861f080e0821f 0x2122089c1ff0181 0x45e14284110e36 0x46e25982910941) (w 0x21220a2c9810c65 0x193c16341498c7e 0xf1422789a50482 0x576232872a82b3)) (q (w 0x1f6a0afcbb90fa9 0x58e3a586b91082 0x5a62e585fd0771 0x19da0b9c08f0259) (w 0x26ec4af417d8816 0x1ebc0944185893a 0x184a0d2c739020a 0x1ebc39c41ad8b6a))) (q (q (w 0x16a408182e88373 0x2f8c0168b970c26 0x16d414b830f05d6 0x1dbc001853b0062) (w 0x15412787f2838b 0x73c0e286c30ff2 0xc3ff853b0372 0x69400687550ede)) (q (w 0xc4c0df838c80ab 0xbac1f58be30416 0x12744d583ad07b6 0xe2c0dd89930342) (w 0x1cb401880451112 0x1f9c3d2876f0006 0x6960d280550fb2 0x1f640d2816b1671)))))))) (q (q (q (q (q (q (w 0x1563dd873900aa 0x17ac43b8add0f75 0xa140a087391092 0x1fe420d80550f0a) (w 0x164c2b041a58d86 0x1c042b681d90373 0x2d44140827d0f76 0x1ce43f287151092)) (q (w 0x1fe402a87850282 0x6fe00182ad0bda 0x18c43fc8a170f75 0x1e143618141037e) (w 0x6fe0d287ff00aa 0x2774011819d0091 0x1f9c166856f1002 0x12600182b708ae))) (q (q (w 0x165c2b581d30371 0xadc0cb80490b82 0x1c54135828104fa 0xc15681410fca) (w 0x1ce402a878503fe 0x100450140498f76 0x27bc4ee8add0b2a 0x17ac40084c110ee)) (q (w 0x7fc4248075148e 0xe7c39c80550f0a 0x1543c281410092 0x1fe43dd800308ae) (w 0x105420c83488093 0x18dc56e80750702 0x5043f287a3073e 0x1ce402a878503fe)))) (q (q (q (w 0x17ac47288770f76 0x9cc3fc86410bd2 0xc15680490eaa 0x1ce40d287ff037e) (w 0x1543c286c30282 0x1d64c0896a8093 0x1dbc54d84af00f9 0x4a4010810500da)) (q (w 0x213430989d90256 0x5544c080750476 0x1ce44a587a50fce 0x1243ec80550f0a) (w 0xd1420583f28093 0x2aec4c081ac80ab 0x1ce459c8049029a 0x1b61bf88468093))) (q (q (w 0x95a03ac4db0b05 0x104437f419d84f6 0x6b614a8262834b 0xd2c527800106dd) (w 0x22cc23b85b30bfe 0x279c209845f0a52 0x239443b8497092a 0x178c2f485eb11aa)) (q (w 0x1acc2844001873e 0x6841ef41b98d7a 0x108c0dc86b30d7a 0x1ad20dcc425083a) (w 0x289446241bf80be 0x6fe0df867e838b 0x1aa40e281011336 0x1b1c03e81be8203))))) (q (q (q (q (w 0x6e435986bd0aba 0x40635481010d5a 0x1220dccb4b12c5 0x2df406641c5809a) (w 0x1220e3c2fd019b 0x234435341cf9382 0x75609789810e2e 0x11ca0eeca410031)) (q (w 0x2b7a0efc00d0396 0x3443081db0a5a 0x41404a41e585c2 0x77c17088b7029e) (w 0x2540f280a0812b 0x3a204ac2e103be 0x34549804d09b2 0x13604a82e1116e))) (q (q (w 0x19a2074c2e11385 0x34510820109b6 0x2fa20efc2e1166e 0x90c550830f02a6) (w 0x2cdc07481df0316 0xb040b940e985c2 0x14e451089c31312 0x134170800d01d2)) (q (w 0x3a6006864a809b 0x3a20c5c521088d 0x3a602682e102ae 0xaa408884d514d5) (w 0x3a40b58111861e 0x3a602682e1001a 0x134170800d0221 0x1ad459582388223)))) (q (q (q (w 0x1ee43a387b70f7a 0x1f5c261816283bf 0x58e3ed892f0faa 0x79636080a70ea5) (w 0x1b1433f8beb0d7d 0x1d445f5868883d3 0x7940f480a70eae 0x177c0c5801083ef)) (q (w 0x7a43a887f503de 0x7dc4e58525068a 0x18ac31488e51046 0x54c0ef85cd092e) (w 0x3400d801902c6 0x134088812f157e 0x28c312404d81d2 0x2e12074c833092e))) (q (q (w 0x13417080950cb2 0x216c0498944809b 0x113a04ac00d04ba 0x147c024411188da) (w 0x77e236882c8317 0xebc251850f0315 0x15cc138818483d3 0x97c4c7416b82d6)) (q (w 0x21ac0244185868a 0x1d1c56b8a8a83df 0x54c34541f7801a 0x2caa0fdc76100be) (w 0x622102c91b00be 0x78c2b182178142 0x8ce104805f03b6 0x2d0400d897b0cfd)))))) (q (q (q (q (w 0x1a5c43b88230bba 0x13fc236865b0caa 0x2fdc29084570986 0x1a8454980650b06) (w 0x78c0f9800d0466 0x17c0f38699057a 0x2a4c10b42338412 0xc3c25080d711da)) (q (w 0x105c2e686c910c6 0xaf40f18233072e 0x79c10481db00be 0x288411840d7801a) (w 0x76c006805f01ae 0x35e104818f03c6 0x5d413b8b850d69 0x83c13582c30ec2))) (q (q (w 0x34102825904ae 0x16c3d9878b03a2 0x1ec202bc69300ae 0x160c2368bf717d6) (w 0x16e34988a30006 0x2860f181db0141 0x2394050805b0f6d 0xaf40f181e70bae)) (q (w 0x228a02dc0d70412 0x13741a6828d114a 0xf241e289c707fe 0x1e3408180ff0952) (w 0x1ad4053801b0142 0x27c487812b029e 0x644006805b00ae 0x63c0fb81e303b6)))) (w 0x2bc20901ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436943164614871020000458168260601449807901),(1,2039994),(3,1026919682631073927),(6,1581239),(7,107212048482320),(8,13577920593087473393712),(10,657604719695413264),(12,46),(13,14362787926),(14,14362820694),(15,16913309882),(17,68915671629080378624761991),(18,1094495670227361986),(20,279805582297415733729571758112),(21,8276094665860160089353458796740640),(22,6789163015433541066887),(23,8965955363578688839769),(24,16241868957),(26,16912957584),(27,626465670110090427011580559513),(28,1139534413736353945),(29,826974172819597133426425659462),(30,138548129792079),(31,1139547611231617193),(34,16242024634),(36,1982578),(37,16616688715103144019930474951534026758),(38,139102583791803),(39,864776895597092923),(40,76473708544979550105477272),(41,36572404367797585294180384),(42,103367622153040725921095702),(43,106114751766575),(44,136351723864161),(46,13577312604387119996975),(50,139104597057709),(51,626472622208469602206330650777),(53,139100771729565),(54,307042076661072441721976324130),(55,139102986379445),(56,36574286196933771584536624),(57,1121522214183026840),(58,1139531665628430507),(60,6957173539756478022558477596229657),(62,9335079445721628819601),(65,950361788171845811),(66,9335169459979681013789),(67,7158178974346951868550),(69,9187568535829147361433),(74,1013416031514206387),(76,1139544310817661106),(77,12617998475),(78,11437373171306787553299),(81,1022573837773095336522956595222),(82,9335079445720823513241),(86,12282208409),(88,12483190862),(89,76473745632148872733720770),(93,1139547611231650008),(94,138550948839478),(95,105559626489920),(96,34155991763778153507848224),(98,7084401006900703232029),(102,1008911879848075288),(105,8264843959344669401113),(108,139102315061402),(110,968389381022212249),(111,8412728729036769140881),(112,7859263322892843270280),(114,299615645461810701747874029590),(115,1094480824873951386),(116,20106906153538239719257918478580187158),(117,16980418785),(118,133605160050823),(119,14362001441),(120,117660629655616),(121,118210050629785),(123,11437274089914821189654),(124,106394622720071898432667680),(125,1139547057717338269),(126,7084391982655930638369),(128,123709487775768),(135,37221467107853044957138850601087918112),(136,139103322128538),(137,279805884528870633537433624608),(138,1013430876934512797),(139,299615645498780756036223762457),(140,8265105217604838694970),(141,75263934278739563174346897),(142,869296444452053046),(144,8301958174457740894356),(146,123157785501792),(162,720661712085237788),(164,279803768576604373966018437152),(172,614091710067986900375898898578),(173,1139516820946133145),(174,614091709883496945490031198354),(175,1008889886260535383),(176,1139534415279661201),(177,74961665777190732219211823),(178,106114214731921),(179,8412728728487013326993),(180,4317051569790614134802),(181,76473745596118425776169105),(183,105563519238208),(185,12013748371),(188,74960559017599351705911430),(189,873792345753075846),(190,106390084357094681826557981),(191,124804368777350),(192,122105197422654854925770786),(193,873791246241448070),(194,257522661221316981309573554198),(195,873797843311214726),(196,138550948528144),(197,124258908258418),(202,16912957542),(206,11437526291493953937430),(208,626472622208469602207538938050),(209,134706416558269),(210,12618117929805699014681),(211,1121530463943147702),(212,133605830647955),(213,74961665921321318558793817),(214,1121496924475826326),(215,1089992070465749194),(216,37783396393906147640672288),(217,8265006138415116664865),(218,1094477526070411414),(219,118209782194321),(220,73450656270317760542286018),(221,139103322112160),(222,9150422813657874776121),(223,83572547772440),(224,1008911880117420065),(226,1139547610090487922),(227,1008889883777048600),(228,133605428011155),(231,124259243802738),(234,118207700803608),(235,36574286124867380446691360),(238,15033565280),(239,16980385987),(240,188030850195478),(242,819738702582046743),(244,97863179329587),(246,16912375920),(247,1139547609016713330),(248,11142342363015744405542),(251,869293696007716911),(253,869296993468891183),(254,79169199677487),(256,1089987120515678387),(257,102264246001680),(262,47153494035810483368894497),(265,93696068076206599713513494),(268,9150449853955188408377),(269,10537345174),(270,1116998272918880313),(278,837769598330101906),(279,1089971177462849682),(284,36574175471421784959795225),(285,133056008208589),(287,130568453148416927244681254),(288,134156727894231),(291,74959009063197465706356768),(294,837755299443515453),(295,299615645461932311582196629529),(304,100615851221127),(308,133603213631635),(310,1094498418939207840),(316,76169411027718040785748122),(323,1089988771125084306),(325,8966144564247370727618),(326,133605428486346),(327,26297162157928486757777430),(341,120960708993171),(344,1072087206259336866963938205728),(347,102816686727334),(348,108202661326189092844003375),(350,9664593967),(362,123617277192009961460531234),(366,12483190886),(367,1597627),(369,1139535512979595432),(370,1139544311153041589),(377,1139514620849135674),(380,34155733486838174628380704),(381,7583834161),(388,12483190896),(389,102264782872600),(399,14497276051),(403,155185875094005305429377127046687840534551),(404,1026942225639629000),(406,139104597319885),(412,9335065932174034919618),(416,3579060206902842753046),(417,15101075643),(419,103369872876489152425246799),(423,118211594076294),(437,76473561092630749182853276),(441,1013425378637856907),(446,1504253408134668358),(449,1026940026280878283),(453,626471715514104891236194730144),(454,53199082463666751790989448),(455,61056435924611024069853206),(456,76471679376098848704438396),(466,133603213631627),(468,12550815883),(472,9335079445720152088721),(473,1121529912307687559),(474,1139534964297400475),(475,1121529912039489715),(476,1522279351851835410),(486,1089988771796639890),(494,123709354041488),(499,1121502421899878560),(500,888878731603387024313852297264),(508,299615645461932312131952443417),(527,9187505488733838868674),(528,8412692696941886718105),(537,9187505488733100589209),(539,1117015867252408409),(544,118761685704851),(550,68010010295533488610746401),(561,1121529913046376658),(568,9298276040561604960416),(569,9335142475223409205418),(576,118210050654355),(578,1008923974476628057),(579,12618036865563303231567),(582,34155991687204313848086545),(583,34156139369260888915304480),(588,12987052816778589241376),(594,23757471843),(596,657604719695413295),(601,16711983320),(602,96718677764131256539545629),(605,36574286124867380379582496),(612,36574286156395326617550880),(613,139104060383445),(628,34155991763780352463994912),(630,37480722217142522764345388),(634,279805884750272098667825020966),(635,13245271208861257801798),(637,702645114417717281),(652,136351925076083),(657,47153715432770366409023521),(658,7516905543),(659,1531927),(661,1008911879848984609),(663,14429937847),(665,14429659281),(669,1139547061408506029),(670,1589801458478759958),(672,873798944500670602),(675,1089973926375932043),(676,26296534923593984359268377),(696,684613669787197518),(697,76473745596118426715701408),(699,113648177448552962854420534),(700,1728659),(707,14351864145614343323654),(708,123155705282656),(709,14647012050793696149510),(712,15089733908562725388294),(713,15089887040847405711394),(715,279807093454649707523289243680),(716,2810167),(719,9334921798841533825192),(720,3481873),(721,106115490054193),(722,1116998272919207993),(723,3547417),(724,133056746307754),(725,3416349),(727,8412728728488221622417),(728,1116958685198475335),(730,10738671763),(732,14429667463),(733,100614307520609),(736,19647258394225192691089440),(737,138548666589208),(738,968389930576674995),(742,15033565265),(744,105562780467247),(745,1135006073687965811),(746,2548015),(749,3547447),(750,113643491678320666228826199),(751,13872496542762075086873),(752,80273610948675),(758,3547457),(759,14647165200672710262850),(762,75263602025642968384438417),(763,14942313105852063088706),(764,123314123386405014953541657),(769,80273610948710),(770,6715335505092386275382),(771,100065961025590),(773,3481935),(774,3514703),(776,1094477526137757862),(778,465561775529117575319551556915063255744546),(779,138553499009120),(782,3514711),(785,80273610948720),(787,1589895470011703334),(790,309521583996816496009782427728),(791,15369650290),(793,702641815480746012),(794,1116972981198831736),(798,299616552525258930575983132742),(800,96718234826095207838384153),(803,16242221242),(809,4464548965583463874585),(817,1139544860908675226),(820,14094516411),(822,1802379),(826,11806208973589243494429),(828,102816485294234),(829,14161469587),(830,279794095989347741577211330592),(833,8264848490437457002592),(834,133605831188693),(835,819754099772031030),(840,9150675054829426393177),(846,968358042256097304),(869,139100771664029),(876,102266796138550),(881,1121496924475957398),(884,133605831155925),(885,1121523865665069209),(887,819735405792378934),(889,837749804301860922),(891,864771402066083904),(892,133603750527158),(893,10738704523),(894,279803768576640410460558196758),(896,279807093454708262015361998880),(897,963869287847886934),(899,1008886590141939808),(900,12618009843414642122777),(901,1253523),(907,14429716615),(911,1135006073687965820),(913,8412728729038313152706),(916,15100780698),(918,133056008265914),(919,15101026461),(921,1121529911972421813),(923,1008923974476701785),(925,1720459),(934,14765605051),(945,1139516820207960209),(951,16913416378),(959,864790096045736000),(968,85771571027996),(972,299615645461891771489036132384),(992,61056436167810351817744416),(993,16912072763),(994,299610809352780439751368302624),(997,12987052816778924843040),(998,968379483135492160),(1026,133605160050886),(1027,1139547611231297705),(1028,105562780344367),(1029,12322934001327489499206),(1032,34156139369264188121284678),(1033,111228259602855062919766096),(1034,3383655),(1035,1139544312227045589),(1036,1117015860474355808),(1037,1117015863091576921),(1038,5608355196092069716057),(1040,12987624804168506245152),(1041,3449209),(1042,1139516820744831129),(1043,13208413754460270772294),(1044,3894599021803947797848626720792608),(1045,1062973770430914733),(1046,1802435),(1047,3383599),(1049,36574286124865180886564896),(1050,13872496542763753201752),(1051,96723363430780763346690080),(1053,36573843430029008950460454),(1054,6862891440529069260833),(1055,3481959),(1056,4464580488031405129753),(1058,11142297321521979711530),(1060,11806425149669892284448),(1061,864776897878794299),(1063,10738671751),(1064,9335119975917305544858),(1065,8965991420966902775942),(1066,15100723345),(1067,14429905050),(1068,11437526296992653131814),(1071,15237537589268316872726),(1075,8412728728487013384346),(1076,1121499123834757255),(1078,1042418959786412277015595376678),(1080,14429716633),(1081,106115221553297),(1083,3514721),(1084,279803768724178326555963293725),(1085,1445708812874547232),(1086,3449143),(1087,968380584526274698),(1089,1134987379708313724),(1092,1139531664957218976),(1093,3383607),(1094,36574286084320138514333728),(1095,2629943),(1096,19647073926779507122053142),(1097,16980418780),(1098,16912957552),(1099,3449175),(1100,3383639),(1101,3088727),(1103,13208413754460270542886),(1104,26599578134329822517215302),(1105,16912957518),(1106,1139536064882999490),(1107,9150593984536427307062),(1109,1139513521673158810),(1110,9150593972441799458873),(1111,12550668427),(1113,14315123807345938333762),(1114,7121280982050149761170),(1115,16980418748),(1116,11806425149670160793647),(1117,1139547611231617208),(1119,16309330098),(1120,1139516821147631770),(1121,74961333785356798195400855),(1122,1532054),(1123,76472970819354333613318338),(1126,14429905056),(1127,1139547611231699122),(1128,14429716627),(1129,1139547611231699154),(1130,3383631),(1131,96723215973969593341706272),(1135,133605092409483),(1136,16711983288),(1138,3481969),(1140,1121502421430042769),(1145,15827815375333176762400),(1146,118761685803158),(1148,100059182391313),(1150,1532064),(1151,105565599457344),(1153,13872496542762679066649),(1154,12483428410),(1156,14765670587),(1158,14429667475),(1160,34155991682700714220716049),(1161,13208332681418425950255),(1162,31435871654542306642878486),(1163,13872496541113814548536),(1164,139102985822317),(1165,819734300173066256),(1166,849303339624973870246088081440),(1167,16980197533),(1168,100063074705447),(1169,9335079437474352136386),(1170,118211057508499),(1171,1117027414004408500),(1172,279794095952431733781381193750),(1173,16241942714),(1174,123709555286161),(1175,1008906378531954727),(1176,120960373448851),(1180,7464719092241632526356994136080416),(1181,12550815914),(1182,1008892085954682913),(1184,1597594),(1185,1693488158186602552),(1186,123708011397270),(1187,1139544860908855483),(1190,864770298594459695),(1191,133605092835482),(1193,3449191),(1195,118211594215559),(1196,8412710711340798935190),(1197,9039931536143424225474),(1198,8412728726839155589314),(1199,9187505493132019597506),(1200,1116998273120706712),(1201,1026944424931295426),(1203,68623707732133345900019043124610875426),(1207,7084369463005371957271),(1209,100617260548230),(1210,1228833),(1212,1139540462862344379),(1214,139103322177693),(1216,1310859),(1218,1094477526070509718),(1223,108202698242195238399959087),(1225,123709823721632),(1226,9335169527061367455961),(1227,1026940026146586778),(1229,15100756113),(1230,873796744135131270),(1231,113643491624268673533354039),(1232,133605160050838),(1233,16980222106),(1236,12986944727638752886809),(1239,118211594494102),(1241,118211660873787),(1242,1020120928945452853645846184016),(1243,14094540954),(1245,1013430876196315281),(1249,12617998514),(1250,124808664146098),(1251,8966135551548611543186),(1253,29319698144468883111936022),(1254,8412728726838417309849),(1256,10268885137),(1257,1099011914909311159),(1260,1310877),(1261,1286289),(1263,29319698112943136233275424),(1265,13577312604388730871887),(1267,12987052816778052313120),(1268,106113208074385),(1270,139101174431901),(1272,911200341774156197037389709401),(1273,1310743),(1274,15101173914),(1275,15101255833),(1276,8929066404872709161106),(1277,1261601),(1278,138554371711148),(1282,13208332681419566997542),(1286,1139547611231781084),(1287,968374534997622918),(1288,15101214925),(1291,12987016787981905813536),(1294,29319845722928921377816598),(1296,8929070911221921120426),(1297,9298276039463033012434),(1300,12282232985),(1303,139104462938299),(1306,100949475365906288218857546),(1307,1026937276897755330),(1308,12282232967),(1311,869295894427861136),(1312,123154966773807),(1315,34155991687204313848217632),(1320,118761685926041),(1323,100615649837142),(1324,2908499),(1327,12323911273100780077126),(1332,14094393483),(1335,14765482123),(1344,1008891537675518010),(1345,6862891410292029530137),(1346,36574175471427282584936465),(1348,118208238690451),(1350,100065222246447),(1351,873796744336457862),(1352,14429937799),(1353,1139547611231781052),(1354,819702966239420470),(1355,9003105606939358675099),(1356,5903651742052110123120),(1357,8412728724089973784721),(1358,13577348635934797389872),(1360,1139516821147680944),(1361,1139547610761617589),(1365,138548129792047),(1368,9150548930945954291766),(1369,74959009283906837427200087),(1370,1013416031379914905),(1371,84122774093878),(1372,1117015863091470423),(1373,10268844167),(1375,1117015867252736089),(1376,963853889651286094),(1377,6752183951195412414550),(1381,74960116241692341310070841),(1384,10335526995),(1385,819717261098623030),(1386,100062068351030),(1387,7121262966551994310710),(1388,8412728714191080497306),(1390,12987016787981637378080),(1395,963853890657984601),(1396,702640712008982556),(1397,34155991763778151293124625),(1398,138546787311687),(1400,7084252339176946802713),(1402,100616052621465),(1404,1581213),(1409,103366643605651),(1415,13872496542763753201720),(1421,13208413754460270772262),(1423,1139513522210095258),(1424,133605092581515),(1427,1134987379708313659),(1428,98967590600782),(1429,100060793004071),(1431,837768498281513075),(1435,1139544861982597307),(1438,1008905284121591904),(1439,702645114417979425),(1441,98967590600806),(1443,1094500068206264470),(1446,106115489988753),(1448,11806425149670160719904),(1449,10336018567),(1454,9150688561780017922200),(1456,15101075610),(1457,87971266240647),(1458,11806461196059701379097),(1460,15101026449),(1462,13577312602188029632529),(1463,98967590600816),(1469,1286297),(1471,138551351525440),(1472,1139547611231649980),(1473,1139531664621772981),(1476,79171682951215),(1477,1139535513248047272),(1479,138555109621880),(1483,111611772813446),(1484,869297544030847121),(1485,864774698855833633),(1488,9150422813660022513722),(1492,139101174341777),(1495,9298275991627162722397),(1496,1134992874514653262),(1497,9298122867041077305433),(1501,702645111263707169),(1502,702645112270495777),(1509,968389380955103382),(1510,16913031227),(1511,16913031354),(1513,1135009370477772934),(1519,118211661480048),(1522,138550948593688),(1527,133055269789835),(1531,136349106503727),(1533,12282232979),(1534,10537279627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12202dc3c50091 0x88c02440a1843e 0x5d629a804881af 0x1220e8c51b0091) (w 0x214c02441db8a3a 0x79e28a804883c7 0x8ba102c5110091 0x14b402442098a02)) (q (w 0x87e1e08048842f 0x122111c5010799 0x144c024422f8796 0x89e11380488463) (w 0x122115c22b0091 0x253c02442298452 0x8d628089268467 0x12211bca230091))) (q (q (w 0x2614024423d941a 0x92640b80488487 0x122129c6850091 0x14040d7425b900a) (w 0x9762808a2e835f 0x68211dc5010475 0x14044ca41a18a02 0x98e374804884bf)) (q (w 0x1220e4c1c90091 0x69c0244265938e 0x68e28081a2834f 0x122137ca970091) (w 0x3b40244271919e 0x906120804881db 0x12213bc9d30091 0x2a4c02442818c22)))) (q (q (q (w 0xa4e39980488523 0x12214bcb210091 0x14042d44299968e 0x19e28080668537) (w 0x12214fcb810091 0x140451042a19176 0xaa6280853a8547 0x12215fc5010edd)) (q (w 0x9b4024428b8516 0xb0646f804884db 0x1a4204cc0990091 0x6a402442c38a02) (w 0xa3614680488353 0x122168c86d0091 0xedc02442d78df2 0xba6403804885b7))) (q (q (w 0x122176c50117dd 0x140439642f591a6 0xbf6280854685ef 0x122045c5010115) (w 0x14044fc41b5836a 0xc36280838a8603 0x12219ac3b30091 0x22fc024426984d2)) (q (w 0xcee2808472866f 0xa1a1a4c4630091 0x140402242878a02 0x960128048808b) (w 0x122172c2e50091 0x1404018403f807e 0xbe01780488063 0x24aa1a5c5010c8d))))) (q (q (q (q (w 0x39c02443518a02 0x5760ae804881cf 0x12205dc0bb0091 0x26840244357874a) (w 0x806280820086b7 0x1220acc1590091 0x37c0b340498372 0x59e0e9884481bf)) (q (w 0x402038c0710ea5 0x1c5c34141b993ee 0xd761cf89de83a7 0x2ff455d8ab70c09) (w 0xd862ad875886bf 0x1d3c3a2841f08ea 0x1d042d282f886c7 0x9ac2d184e885f3))) (q (q (w 0xb843a885770986 0x10ac3a9874705f2 0x124c3148823114a 0x1d2c3ab840108ae) (w 0xb863a2874f118e 0x1aac3a083910d11 0x4bc09a813b0272 0x158c463874b05c2)) (q (w 0xd8c1b087450e9e 0x97420f42e18d9a 0x9761b0874f0e8a 0x108c20e81a106c1) (w 0x68612e87450e9e 0x92c55081f300e1 0x25e4290823509ce 0x10042ad8759128e)))) (q (q (q (w 0x2b4c06040718eae 0x4ec3a981ff0986 0x6843a580710e82 0x6412e87570ea2) (w 0x1b64366840105c2 0x1c402686d880e3 0x1d4c56e87468183 0xbec49c41a18802)) (q (w 0x1d043a38753073e 0x157c472873f009a 0x684318862b0bda 0x1bba0d0c45700e2) (w 0x1a2455d85b51302 0x7ce09a81390d56 0x68636681a1025e 0xbb40828ab70259))) (q (q (w 0x19a211ac0710db2 0xd1c51a83af06da 0x235436c82350ea2 0x1d4c24986251132) (w 0x3043a0813b0e8e 0x1c400d81a10d9a 0xec434440c18802 0x112c1ed81ae8343)) (q (w 0x25c26d893a835f 0x242412f83db0446 0x1d3c36c823b12be 0x1d2c23681af0e8a) (w 0x1692038c0710182 0x1ca2060c15702a2 0x11e4366423581ea 0x1d2a12ec1350477)))))) (q (q (q (q (q (w 0x976355825d08da 0x21cc18782eb15ad 0x1c8212fcba9023a 0x1a1c177831100ae) (w 0x4e43a580370072 0x4bc3a2825f0d12 0x6843a5403784ba 0x1d143a7813b026e)) (q (w 0x15c01b874080af 0x4aa01bc23b04ba 0x4bc1af41a1956e 0x15c12f87408477) (w 0x15e097823b0d9a 0x204404a84a303b5 0x2b5c1a284c30626 0x13427382e50ea2))) (q (q (w 0xf941ed82490036 0x1d5c1cb807112ba 0x26ec2d787470ea6 0x1d2c0b5849f00fa) (w 0x1b3409981350e82 0xdc09787450e9e 0x2b5a038c0570d56 0xbc44f68b4d1706)) (q (w 0x50411a874a812b 0x1aac01b80950e82 0x14202bc07100ae 0x4842a8824b01b6) (w 0x1c617881150b02 0x25635588890239 0x25409f80710e95 0x15c3448037025e)))) (q (q (q (w 0x256c2c0407193da 0x36e1788993022a 0x36c3a5813f0129 0x1d143a789ed00e2) (w 0x15c3448037025e 0x10c41c1891e80e3 0x1d2c355849f12fa 0x1c43a08143027a)) (q (w 0x1a2401b812f0e9e 0x7dc390407180ae 0xe4444811d156a 0x4dc355874b0e82) (w 0x1c436681310272 0x4bc01b80570d12 0xe61a180bc806f 0x1b3409781f30e95))) (q (q (w 0x15c01b803880af 0x1aac3a280de806f 0x1d2c09b86890266 0x1b3401b87410276) (w 0x4bc0d040378e9e 0xe601b812f0df6 0x1d0202bc235006d 0xdc3a5814115f2)) (q (w 0x2b6201bc0390d56 0x15c01b403981ea 0xe60a58038806f 0x15e3c380850dc9) (w 0x1d6c367813b0ec9 0x1b5409986b280e3 0x1c5c37b40858eee 0x34a04aca8917fa))))) (q (q (q (q (w 0x2bc43be40d38282 0x11b4069c0cd01a6 0x157c36740db88f2 0x18ca08ac135009a) (w 0x260408a871711a2 0x4d406d8479025e 0x36c0268124822b 0x1c1a08ec46d022a)) (q (w 0x48638b898111a2 0x11b40978115023a 0x754026830a822b 0x1b6a06dc0db022a) (w 0x2cfc34b86b90262 0x1e0409d86de822b 0x1484120411d8faa 0x1d4441388350946))) (q (q (w 0x57209fc25b067e 0x74459b857f011e 0x20d4247852109ce 0x15dc3a385a50986) (w 0x1d4c09f84210ea2 0x1d3c23a805b12b2 0x208c31288150e8a 0xdc22b84930c52)) (q (w 0xf54243413f8eae 0x50e44c839f12ce 0x73c0d4808f0531 0xe7c3a9414b84ca) (w 0x52c02d890882d7 0x29a437741a18e9e 0x1d144db841f01da 0x52c0e7822b00b6)))) (q (q (q (w 0x4140a541a98e9e 0x100409f41f38e9e 0x8dc236874b01da 0x7de02d82530352) (w 0x7dc377829702b1 0x52c0e7822b0352 0x277a0acc1f30e9e 0x6820b5c74b02d6)) (q (w 0xa2c0b5415982b2 0xffc19f834d0e8e 0x16c3a78745006e 0x3b4200828d06da) (w 0xf9451b416b8192 0xffc1ad81d106b2 0x5ac377808d0126 0x1d14146844f008e))) (q (q (w 0x2f2023c05b0e9e 0x22941948233020a 0x24e3a2874f008e 0xf8c085813f0911) (w 0x10043a287230e96 0x11c04983310852 0x18b43a8410b8e9e 0x42c36684790eb2)) (q (w 0x1c8c3a5839f08ae 0x11c20087470e8a 0x24c21487570e9e 0x40c37740478ea6) (w 0x11c1ad80ed011a 0xdd4061817e811b 0x3b40ac808d0466 0x121a023c04706b6))))))) (q (q (q (q (q (q (w 0x83437b408d87a6 0x42e56087b08127 0x4fe07f81030de5 0x2b2a0acc1ff0fc5) (w 0x6340c9826b11c2 0x10e4259416b8322 0x1cbc226407380e6 0x130c1f4898e8343)) (q (w 0x5643f187b51686 0x5ac03987eb0032 0x90413b87030e9e 0x3ac38f85d3003e) (w 0x6343bf84b70962 0xa3a039c1910326 0x2d0c0cd83450a4e 0x83c1d7874f0032))) (q (q (w 0x18bc13b87b50e06 0x174c00f8241066e 0x64c0c684b70962 0x21e436e41598322) (w 0x224c16682f308ae 0x64c0c6877f116e 0x1ed403987d30322 0x1dfc156801903fe)) (q (w 0x1f8c0c88193031a 0x247c36e416b82b2 0xa4450813b06da 0x1ed41cf8b43068a) (w 0x18bc38181ab075e 0x5ac001834b0482 0x1dfc25b84b102b2 0x1f4c0c88193031a)))) (q (q (q (w 0x18ba039c7e300e6 0x20e0c983370106 0x20a0acc457142d 0x1cc006859f165e) (w 0x20e0c681930322 0xe7c31e85670c59 0x6ac3da8b43068a 0xb6c2e287eb0e06)) (q (w 0x174c19b862f075e 0x1c7c2458073001a 0x64c0c8818d0106 0x27c0c240838fc6) (w 0xebc38189450986 0x18bc12081050fd6 0x3ac2e9801f034e 0x12dc0c684b10326))) (q (q (w 0x1f4c00c87b50322 0x1cc006874f0106 0x153200fc7df0fc6 0x7c19e40739136) (w 0x3ae00f84208107 0x22920b5c01f10cd 0x7c4ae4185803e 0x64600f895e831b)) (q (w 0x1a0c9c01f1399 0x7c0594007803e 0x6a600f841e8167 0x10ca0e7c01f0ae5) (w 0x7c4cb41f3803e 0x83600f892283ef 0x8a115c01f1535 0x7c4ac4023803e))))) (q (q (q (q (w 0x8ee00f8298846f 0xa2a033c01f00cd 0x7c4b14241803e 0x1f600f807c8497) (w 0xec2129c01f0b5d 0x7c186425b803e 0x29600f80a484bb 0x12206fc01f01bd)) (q (w 0x7c01c4049803e 0x52e00f814a8073 0x67200fc01f0e45 0x8c15b419d814e) (w 0x1e9a011c18f0512 0x27cc0f0418f8006 0x244a12fc533029a 0x190213bc31d062e))) (q (q (w 0x1cbc35886d30266 0x17c3c9868f04be 0x17b4306861d1016 0x1e2c13b86450c86) (w 0x1dd418c83170f36 0x6ea12fc79f0e4e 0xe5c347879302aa 0x1a3c0aa81ce8513)) (q (w 0xe5402f8793072e 0xc5418c83171016 0x254c13b879a839f 0xd0c3c9428b8c12) (w 0xc5c145878b1016 0x97c393879f0632 0x1eac02f828884bf 0x18342ae880b072a)))) (q (q (q (w 0xc5c3cd82770c86 0x1d743cf87270632 0x178212fc78b04be 0x55451c898117f6) (w 0x1e2c1d182778d1e 0x130c40a865109fe 0x1e6c18e8317104e 0x1d0c006877503fe)) (q (w 0x9e2144c72704be 0x17840118039020a 0x89c1ab81cf04d2 0x190c30680030f16) (w 0x1e9c393800d062a 0x9a612f87430512 0x2124001826b0501 0x1d0c00687750bd2))) (q (q (w 0x2da43ae427984be 0x1eac1d1855d0d1e 0x9e430581cf072a 0xc5c01c86d30266) (w 0x343ba83150632 0x1d0c14487a70e4e 0x12fc0cb878b04be 0x12e426086eb0d62)) (q (w 0xc743cd831704d2 0x97c3a182890f4e 0x27c0d641cf8f3e 0x102c0f086b10f4e) (w 0x18244508897081a 0xc6418b880b073e 0x1e3c12f87430636 0x97c3a182270f16)))))) (q (q (q (q (q (w 0x63a0d6c1cf0f26 0xc5c1cf88a10816 0x6b43c5831b0632 0x1e7c3c781cf0f26) (w 0x16c065834e831f 0xd720d6c25f0e86 0xcd420086b10282 0x1dd418c831701da)) (q (w 0x1e4c12f8743001a 0x7863cf818f039e 0x63e0f081ad031d 0x63c3d388270f35) (w 0xc5c405860912a6 0x73c3c9831d0632 0x215a0c7c78b0f3e 0x6b612f874301ea))) (q (q (w 0x22841d089db0d1d 0x1e3c18d8319062e 0x1ac20e7c78b035a 0x1d0c0e7840d015a) (w 0x1e4c0d6878f04be 0x1e2c1ae879e815b 0x1dd409d8319062e 0x6b612f8743001a)) (q (w 0x18244a984bf0f35 0xc6418b879f1016 0x99c0cb878b063a 0x1e9c35880b7052a) (w 0x1d0c0d6840b081a 0x14bc3ae419784be 0x97c3a1818f0abe 0x2b436981970f1e)))) (q (q (q (w 0x17c13b40ad8f26 0x1e2c12f8743015a 0x141426440ad8e4e 0xa61cf84c30052) (w 0xafa0c7c869000d 0x6b642b8197820a 0x23c10082370555 0xafc16586790602)) (q (w 0xafc0828371035a 0x6b40cb8300839f 0x65e15f81cf124a 0x75c24985070a79) (w 0x3240618882835b 0x65c0e68105025a 0x21220cbc55b057e 0x156c09280710002))) (q (q (w 0x1b3c3b380030a32 0x6f405688ff0abe 0x23fc3458abb02aa 0x2c40fd830900be) (w 0xc400183ed0032 0x157c462812d027e 0x5ec18040018256 0x1bca0e7c1051282)) (q (w 0xb2a0ebc55f0186 0x249404781e189c2 0x283c0e7408f820e 0x32400081d7011e) (w 0x2e840d6408f8002 0x36c36c827b024a 0x27c185845705ee 0x405c866d10ae))))) (q (q (q (q (w 0x157c00185190206 0xa6a000c08f032e 0x7340848a6f10a2 0x65c04783750002) (w 0x23e57c87888003 0x2bb439e80e50ff9 0xc401827b0fee 0x1f3c09788fd014e)) (q (w 0x242426e826481b7 0x2344136824b051a 0x39602d812f0f5a 0x4d40a0808f0dcd) (w 0x36c0cb80e50fba 0x28440c6408f84a2 0x161a06dc05b004a 0x396056806300c2))) (q (q (w 0x1c32011c023031d 0x41e0b88177140a 0xfb40f28485071d 0x16c4ab41718fae) (w 0x32c113824312e6 0x25840628466831f 0x17bc13386530c42 0x16141ce8399059a)) (q (w 0x2e6c26b80a113be 0x98c1f280990d82 0xdc404180eb079e 0xcfc01387d706da) (w 0x10040c28241041a 0xd6c4d783ff069e 0x22545ef87fb0aba 0x1f840c780030eda)))) (q (q (q (w 0x1ee400687830f42 0x9e00080ad0196 0x3fc04cc0c30475 0x30e08888948143) (w 0x1494384870b0d81 0x189444c80a10f92 0x3fc22784570f96 0x1f5c3fd87c9045e)) (q (w 0x28600187530142 0x3642368bbd0fad 0x3fc22785b5112a 0x282062c12f045e) (w 0x3fc12880c50186 0x1f5a050c753045e 0x22540f7846d00b2 0x8a407f844f000a))) (q (q (w 0x62a050c22f0142 0x4c00281e3138a 0x286005822f0142 0x405040c38612) (w 0x3ae07f8172818b 0x1b043fd81f30be9 0xb345b785490f8a 0x7b43a982a30676)) (q (w 0xaec26d857e82e7 0x11544db820f02e6 0x4443eb813b08ae 0x7b406c86e10f06) (w 0x13400c805f0d36 0x1ee406287c903da 0x30c49882250442 0x14044899d012e)))))))) (q (q (q (q (q (q (q (w 0x28407f800b0026 0x3fc0f084548113 0x16ec3a940c38112 0x1b8c0b840c58f8a) (w 0x110c06287fb0116 0x14331848b059a 0x1f2404880890142 0x4c1e18083078e)) (q (w 0x198a045c0ff1346 0x3943dc40c588da 0x22c22d845f1166 0x1b845b780c50fae) (w 0xb140358b1f0396 0x1f8438880770596 0x1343c180890032 0xf0c0418353078e))) (q (q (w 0x4c07f89a30186 0x1de05680a103da 0x1ac062893d0f05 0x3fc03b82cb1182) (w 0x1de05081ed0112 0x22607f80eb0589 0x28403b81a31211 0x28418485790112)) (q (w 0x2260cd819c80ef 0x1642045c0ad0b15 0x2b42fb40a1815a 0x31605688b28187) (w 0x12a06cc0ad0b0d 0x2b430a404b815a 0x4ee05684ec81d7 0xc9a0b8c0ad0bf1)))) (q (q (q (w 0x2b40154173815a 0x2b605681428057 0x2920a1c00d1169 0x77c03340a583be) (w 0x61600f833880cf 0x4a20bcc00d02f1 0x16c227418f827e 0x36606c80c4833b)) (q (w 0x68e13a82130a95 0x124a0d6c3dd0445 0x226443b83f115a2 0x1ad20e7c5e30bd6) (w 0x27420ebc7bd04f6 0xb7c0bd40af815e 0x1640ef879483c3 0xb5c2ae87ad05ea))) (q (q (w 0xd44379832302fe 0x2f3a0f0c17b03c2 0x14940d241e383be 0x11b417241ef8d82) (w 0x2be438b814483e7 0x51609a812f11a2 0x1464f6806f00a1 0x74a037c14503a9)) (q (w 0x2a0409441459512 0x4820e9c717055a 0x52a037c06f025e 0x234409f817f0abe) (w 0x4bc38b800d025e 0x21fa090c12f0252 0x24ec4a2817f9282 0x1c5c24081e1020a))))) (q (q (q (q (w 0x2604037812f0242 0x4c4373406f825e 0x4bc45741218d42 0x4862ad812083ab) (w 0x1ba0fdc5d504ad 0x25d2037c12f10e2 0x4c436842018192 0x482098c4fb0d1a)) (q (w 0x128423480490456 0x214080812f093a 0x13ec37b404980de 0x63400f825306e6) (w 0x23441008049083a 0x2e411a80850222 0x7e037812f024e 0x4cc00a869d0201))) (q (q (w 0x3d40b78633026e 0x804037801f0206 0x4fa00fc12f11a2 0x7c02d82010abe) (w 0x162200fc12f0252 0x6e2024c0f50126 0x5637b8015027a 0xcc4668187054d)) (q (w 0xf8407083bf01c6 0x804037822b14a2 0x109c47a812f0236 0x4bc21384a10172) (w 0xdc23c808e8067 0x6dc018855d033a 0x14ac06981b301ea 0x23e037801f019a)))) (q (q (q (w 0x234411d82c10091 0x2e4100806f025e 0x157c0384049811e 0x7c03780490062) (w 0x52024c1d5003f 0x1bc097801f0902 0xcc0d040158402 0x1bc09784810dee)) (q (w 0x12400a801f0402 0x74c07e8126802b 0x1bc09780d30172 0xce00a801f0402) (w 0x14ac0a281410129 0x5401980f3019a 0x56097806f003e 0x250a00fc17f1275))) (q (q (w 0x83c0f4403384d6 0x1260cd82b904b2 0x26a425d885f0c49 0x23e0b989ca80df) (w 0x6c432985690975 0x68c1f84093850a 0x256411887d112e 0x1ef205cc21f0691)) (q (w 0x18ea070ca170f96 0x1aba050c4a50142 0x117424a40e3834a 0x5c401540f38732) (w 0x3cc13e85930057 0x1f2c07087fa8237 0x12ac25689e281c3 0x13fc0ec806c8243)))))) (q (q (q (q (q (w 0x9fc14182ff153a 0x1aec35286bf0986 0x1532036c2850d82 0x208c4728b0f13e2) (w 0x130c18185e70bd2 0x4de1d3848c8267 0x9209fc46d01b5 0x2b7450b840108ae)) (q (w 0x5162f68674804b 0x5c602d89af0481 0x284419682050769 0x5fe2b887bc82e7) (w 0x692050c1770141 0x76a039c27b00e6 0x5fc48b417789ae 0x1ee43db87bd03ae))) (q (q (w 0xbd404b814282ff 0x48401d409784e2 0x100c1cf8a17068a 0x594482403b8812) (w 0x93c1858825165e 0xb7418485190552 0x49400180b10abe 0x17c48d4121857e)) (q (w 0x40c1ba8286830f 0x189c0a5419d8016 0x5d446141a1804a 0x74423a823702ba) (w 0x234426e8143051a 0x576006814b00b6 0x2ea40b288251651 0x2bac42086930d6a)))) (q (q (q (w 0x7420580191656 0x1ef445184c302ba 0x5d600687b70f72 0x68e20580ad0bb9) (w 0x34412a807b02d1 0x177c13d807b87aa 0x34635f8347014e 0x2e5c09581030f81)) (q (w 0xa744f6802d0306 0xcc51f402d8b6a 0xb45a1876300ca 0x68c068840b104a) (w 0x226440a8823020e 0x189431485a70bb6 0x102c0068add0c62 0x187c2ed8088805b))) (q (q (w 0x2aec0f786c10067 0x23c2e689810c46 0x1dc38887f10a4a 0x742058019005a) (w 0xb6090817502ba 0x1a7c5d481650355 0x2afc412801900be 0x57400e8345011e)) (q (w 0x1fd438c87fb073e 0xb60908175005a 0x18942b2871d0159 0x102c24c848f0992) (w 0x93c5f28871003a 0x22540ca839f0986 0x4840ba802d171e 0x2ea40b28b3c805b))))) (q (q (q (q (w 0x1ca032c82503ba 0xd1403286b90e6e 0x1f6c40c815d003a 0x1f5c30b87d50f62) (w 0xf9a016c121005a 0x13441488b8b05d2 0xc0164073812e 0x2aec4c08622805b)) (q (w 0x1b6204bc5cd073e 0x229a056c02d001a 0x741a2808f00e6 0x1d443a586ed008e) (w 0x2b5405680bd001a 0x3401687470e96 0x50c1a8818a805b 0xb40098323064a))) (q (q (w 0x9ec54282dc80e7 0x1ab434580030a32 0x54c0a7855f0eda 0x28c48140ad80e6) (w 0x34635a81d7014e 0x26ba056c0ad0249 0x137422a820d0246 0x4860a5805b05ae)) (q (w 0x240a047c345011d 0x1fd413d80a700f6 0x41c04783470d7e 0x226440a882302fe) (w 0x189431485a70bb6 0x7455f84970c62 0x17340a7800d0242 0xc056807302a6)))) (q (q (q (w 0x2e3c1fc8be480f7 0xe9c0c440ad832a 0x53c0a98895015a 0x1ee001807b00e6) (w 0x1cc03d815303b9 0x11b40c2849c80e7 0x6ba03dc15703be 0x127412e857d09a6)) (q (w 0x55c03d81df08da 0xf6c0bb844a815b 0x64c0418b5d0996 0x222407f8173045a) (w 0x7cc24e899302d6 0x55c00681df08da 0x2b403dc07b020f 0x902090c00300e6))) (q (q (w 0x130c4c7412384da 0x62406f8be482bb 0x640cd805f1082 0x2e3c44a88a30986) (w 0x48c00e8169832a 0x1cc09082bf02ae 0x11c40a1826e8247 0xcbc0098941105a)) (q (w 0x55c15f8123064a 0x1b02009c0730242 0x4a090c0890986 0x5407740138006) (w 0x14623c805081df 0x188a08ac12f022a 0x594594863502ba 0x26042da88251576))))))) (q (q (q (q (q (q (w 0x25c4da41239752 0x18d431181ab102a 0x59403281231652 0x26042da88251576) (w 0x115c50e40659752 0x3fc093844f013e 0xb940034097845e 0x28741c684570416)) (q (w 0x148c095809f0042 0x2ef41a2839f012e 0x260407780511776 0xc2a003cba9025e) (w 0x1c2af80311506 0x340328abf02c6 0x1cc0778015025e 0x16d442784a8800f))) (q (q (w 0x4540978981025e 0x1e00c8073000e 0x26042da8abb0c05 0x4d402886de8043) (w 0x47a028c12f0d7e 0x86c23c82f101aa 0x4e436f80f502b6 0x1f5402880210d32)) (q (w 0x1e039812f000e 0x26042da8abb17a5 0x8e45f24021825e 0x66c0108b8f112a) (w 0x1c03980ef0032 0x1c0ca8007006a 0x23e400c40078006 0x1d1401681530d12)))) (q (q (q (w 0x1e003800d006e 0x4c00a80ad020d 0x3bc0038169000e 0x1a009c0030026) (w 0x4c3af8bcd03be 0x157c03d80068027 0x2f4009800d0e7e 0x1e001800d0026)) (q (w 0x1244077808d01d5 0x235444c887715ba 0x130c2a686670cde 0x8600388fe8027) (w 0x80c55d814d031d 0x1c412781370616 0x1db43b084c30062 0x9d400387650ed6))) (q (q (w 0x8628c855f0042 0x1d6c42482d10bcd 0x130c00382510432 0x6a016c19b0ee2) (w 0x71a01ac0250076 0xee02b814116f6 0x1dec028c40b011d 0x1de4261819b0342)) (q (w 0x1e043be8783017e 0x94400386f50eee 0x2114159867c80af 0x20bc0ff819b005a) (w 0x3e2016c8490bc6 0x1e743db839f004a 0x21242f58877005a 0x1912012c0190042))))) (q (q (q (q (w 0x3d448986e1028a 0x26bc25181f7067e 0x52c07680c907fe 0x188c3b682511366) (w 0x16640f7406580ee 0x173455d87f10242 0x6c1a2808f1076 0x9d4311802f00ca)) (q (w 0x24843f880770e22 0x6a032c7b904a2 0x11e4119884b0f8a 0x40c336837508ae) (w 0x1c012876d00ca 0x64010805704ea 0xb43eb402584a2 0x15c13a80250faa))) (q (q (w 0x1802012c0190042 0x183452f809d0116 0x191432184f70bb6 0x13d444f804300c6) (w 0x1de407884c30336 0x1e043be8783017e 0x10e003875b0dea 0x1d8445c82af10b1)) (q (w 0x19c41a285ed0bb6 0x130c0cd899f1076 0x180a02bc40b04ea 0x3d433681c916c6) (w 0x4bc003811d08f2 0x3d43368a9880c7 0x15c03b893d08f2 0x4bc0a081c700c6)))) (q (q (q (w 0x9400a80ef0086 0x362031c0210032 0x18427b8405081e 0x263c41d80a90156) (w 0x1ec440c8345122a 0x1f443ea87d7125e 0x10c13a80630e0a 0x944012801501de)) (q (w 0xd456e40258032 0xac430786310cba 0x1ef43d4877104a2 0x1e1c3fd81ff0fea) (w 0x1e1c3ed803b000e 0x840038019004a 0x3941e980c48043 0xd60038b7e804b))) (q (q (w 0xb400c403b8042 0x9d415f8895032a 0x62016c0210076 0x185c44a819500ae) (w 0x8401680ef006a 0xee2010c021171e 0x129405483d514b2 0xae41f983ef0a96)) (q (w 0x222c41f861d0cce 0x1742016c5d70bb2 0x3c4071403b84b6 0x1a2c26189108087) (w 0x15e3b5876d0ec2 0x6c420803b0d5d 0x23fc0cd84c3027e 0x1c3bb87810f06)))))) (q (q (q (q (q (w 0x28458d403b84a2 0x5c020807f0eda 0x211402982570566 0x2054445882f0336) (w 0x5e13a83070bc6 0x130c42485ed047d 0x7bc00d40418612 0x11b409f8401123a)) (q (w 0x7f43d0807d04b6 0x66c020801703fe 0x10601d827504a2 0xe5c446891900b9) (w 0x11b424e81bb0802 0x14e42485e911ca 0x93402981551711 0x1e743f887b70072))) (q (q (w 0x6401d82750082 0x7fc00b40418042 0x6401a82bf112a 0x20f200bc041032a) (w 0x1142af8031014a 0x160c102882a8063 0x13bc508837102e6 0x5da01ac46d065a)) (q (w 0x16041b5844b048a 0x20c5ae83db0492 0x12744c98035014a 0x1c236803902d6) (w 0xc400a812f006b 0x8400b80190076 0x622018c02103be 0x2f94451805f01be)))) (q (q (q (w 0x22540cd84c31082 0x3bc0108bcf032a 0x5e00c8031002e 0xe8c1f980cf00d1) (w 0x12c3de810d068a 0x16ac2d0819f0332 0x84415a88911132 0x178c2f285e9042a)) (q (w 0x19d40538549040e 0x1b94362869f059e 0x4bc0a881550182 0x4fc01a80390036) (w 0x9443fd8519171e 0x1c3c387710042 0x1fd43d487e90e32 0x1ad200bc003002e))) (q (q (w 0x29c04a402182a2 0xee5b6867e8063 0x139c43b81590479 0x1065a885970bd6) (w 0xa4422b84e70e01 0x10602082cd053e 0x20a2022c14d0251 0x2afc087404b9566)) (q (w 0x2f2029c7d70faa 0xa416e405d802e 0x2c400e85190586 0x1b02014c0030002) (w 0x98455d884b16ca 0xa418440618f06 0x5c0234029824a 0x4c1358bca80c7))))) (q (q (q (q (w 0x1de437a802f00b6 0x2fc3c380070f02 0x4e02c80cb000e 0x9ac017c149048d) (w 0xd6c5e580dd0802 0x18c00980cb00b6 0x4e00180190052 0x23c02e8041114d)) (q (w 0x1bb43a38ad50ea2 0xa400b80070e82 0x106009801d0032 0x2fc3c080510f0d) (w 0x14600386f50ef2 0x130c55d85cd0225 0x1ef412387b70816 0x1dac261811280c7))) (q (q (w 0x2fda032c7710232 0x1a62058abf1576 0x23c08984c30e31 0x1b2034c39f00d2) (w 0x2d44126821b0aba 0x18ac0a485ed11ca 0x1fd407c840b0c62 0x18c1cf806500d2)) (q (w 0xa402c80c700a2 0x104009801d0032 0x18415e40138006 0x1d4c3b680070bda) (w 0x2040124041802e 0x15407083ef06fa 0x9c00e84370a4a 0x183c30f863113ce)))) (q (q (q (w 0x1c443f880590082 0x5c3a987b90fc2 0xc00987fb0032 0x100413587988027) (w 0x9602d835b1796 0x2aec0a6858915e9 0x1df401280531482 0x5c3a587d7000e)) (q (w 0x1f6c00c87d50052 0x2dc02940258026 0x1d2c3ed80250196 0x1c009877d002e) (w 0x19a009c0030032 0x15c3b981bd02a2 0x157c00987710ab6 0x266c063816e804b))) (q (q (w 0x28e40bc402790aa 0x1d5c06081328053 0x174001846d006a 0x1d442af8745008e) (w 0x1cfc11a86cd059e 0x5c3a980070e82 0x9c2e840418026 0x96c0254027800e)) (q (w 0x18d400e86f3164e 0x2fec4c088cd1472 0x64020800702aa 0x10401380250026) (w 0xa2012c0130032 0xa60aa8bfb1302 0x4cc01a82850041 0x11b401c804f01b6))))))))) (q (q (q (q (q (q (q (w 0x1c3de87b70f86 0x9c0128029120a 0x8600980190082 0xea01ac0cb02e1) (w 0x1a8201dc4c3022e 0x2db41cb81510376 0x2fdc26188130076 0xee00385e911ca)) (q (w 0xec5a882cf15d1 0x2e2400c855d0026 0x7401389050042 0x940148235006a) (w 0xaf400980190082 0x10400c80130052 0x4e00981e30006 0x554496824b0939))) (q (q (w 0x10d41258252803b 0x4a200ec01d085e 0x4bc51c80590b12 0x8600b8013006e) (w 0x5c00980370052 0x5c0138036804b 0x4bc51440278026 0x13ea014c017006e)) (q (w 0x940098029046a 0xc0108019004e 0x13ec09886ae8043 0x50451480cc804b) (w 0x9e3bb812f0f2a 0x2f3a014c0290025 0x54014843f02c2 0x84013832f0656)))) (q (q (q (w 0x1c0098017006e 0x545148084802b 0x5c01b8021025e 0x1aca00ac0070026) (w 0x4bc007813d1452 0xc00a40098012 0x1ddc00b80370012 0xe0108013000e)) (q (w 0x4b2003c0f30055 0x30c0c04009818e 0x115433d8286801f 0x5615680028027) (w 0xa00bc0fb0005 0x72c001402181ae 0xa60e68002804f 0xa015c1090005))) (q (q (w 0xb1c0014035820a 0x10616480028077 0xa023c2c50005 0xb2c001404b85ce) (w 0x1461138002809f 0xa029caa30005 0x2c0c00140578d96 0x176149800280b3)) (q (w 0xa030cb990005 0x242400140638752 0x19e3a6800280cb 0xa034c8fd0005) (w 0x26c001406d85fa 0x1ce155800280e3 0xa03dc6690005 0x6d4001407d85c6))))) (q (q (q (q (w 0x206180800280ff 0xa035c06b0005 0x5403c40839386 0x1e60738002802b) (w 0xa026c04d0005 0x3f400140859276 0x21e04380028117 0xa011c0230005)) (q (w 0x2314001408d9522 0x25e4558002811f 0x1d2001c01f0005 0x7e025891f08f2) (w 0x156c01ec03d0f7d 0x5600a81a48097 0x15a03ac08b0b11 0x1504096401f803e))) (q (q (w 0x1d6416c83048117 0x26e3a082350d9a 0x1a2021c0430f0d 0x156c555409d82a2) (w 0x12602483f48143 0x2961ba80290535 0x27f200bc01700ad 0xa4052803b03d6)) (q (w 0xea02bc66d0056 0x19b401580a50af6 0x9c04b402b8052 0x9fc1698302804f) (w 0x46c16a83028077 0x189400381f503f2 0x5ec04040078bc6 0x2340d4831f012f)))) (q (q (q (w 0xd452b80350036 0x23601a89a30056 0x25bc05f840d1395 0xfb43be80f10d5e) (w 0x24bc4798b2a814b 0x170422b80a98bd6 0xb3403281c3060a 0x267402c8091010a)) (q (w 0x294096801903fe 0x23404b8077015e 0x2a42e0405980da 0xc0a048c1ff16a2) (w 0x1d4c5738273039e 0x115c04887d70d82 0x11c11182cd00ca 0x14c05982090666))) (q (q (w 0x27c05281c309b6 0x4b455d8081050e 0x644d18059000a 0x11e01a808d07da) (w 0x25c035870b02d9 0x5b2029c129151e 0x4a4029801f16a6 0x7e01a804700da)) (q (w 0x4c04384e1009d 0x9c011402b8056 0xfb400f80350056 0x243404b401f811a) (w 0x29c37e402380da 0x1f7457687591766 0x6c2ad85c30f7e 0x1dc057890d004f)))))) (q (q (q (q (q (w 0x9e01381ec8057 0xac04b8abb0b72 0x12a015c01f00da 0xae01a802b003e) (w 0x277c5d9814d15e9 0xf41cf834506da 0x1f743fb87cf0026 0x156c0f681970f7e)) (q (w 0x4e01a801f0056 0x1b1c36084b50d45 0x4a00fc83704e6 0x25a009c03513f6) (w 0x28c419402b80da 0x14c057896f0b4a 0x102c2ad86250f12 0x1d0405f87870932))) (q (q (w 0x2e00580130efa 0x1ef43a3882301a1 0x235c0a485e30bce 0x11e0ff8ab90b4a) (w 0x1f6c3a580310d71 0x2ae446b80470bce 0x1dc009800b03fe 0x6a005c0190e16)) (q (w 0x2e015800b121a 0x6c55f85a501d1 0x4b404f80c9016a 0x1df43a080bf0f0e) (w 0xc45a980468063 0x27c55c8094808f 0x17c34b812d1576 0x22b43a588490bce)))) (q (q (q (w 0x6c02387b10fb6 0x4c01880190002 0x16e400540478016 0x235c01d800e8097) (w 0x1bc0e7845f08b6 0x1f840f286c10682 0xaf2007c7fb0e22 0x5c370800f1576)) (q (w 0x12c00d843703da 0x11c3dc87d7043a 0x4c00580310032 0x22c042400b806a) (w 0x40ce800f810e 0xd400580090016 0x2609780688003 0x3dc35a40018002))) (q (q (w 0xd14024400b9656 0x5e00680228027 0x9a018c1530251 0x5c000800d009a) (w 0x4006802b0e16 0x13405040178b72 0x400c8031002e 0x601a89fb006a)) (q (w 0x1cc3368a0f0055 0x110402b8ac2802f 0x5c23680230196 0x44fa83ed031a) (w 0x2844cd8000802f 0x6401585790222 0x5c0ce800f0002 0x202400f809a801f))))) (q (q (q (q (w 0x8e2dc800e802f 0x1401181ad0221 0x284000800f1336 0xd4000899b0032) (w 0x136422280408003 0xa942bf802100ba 0xa8401f80bb00fa 0x1a002c1c5042e)) (q (w 0x1e44882571116 0x6413980130d7d 0x3e4a9889710fa 0x9cc00781010d6d) (w 0x1e0401980428027 0x1cec3e640218d5e 0x401a805b0476 0x8c052801a8047))) (q (q (w 0x4bc4ec80d28047 0x742e840238046 0x4a2013c0230032 0x25340aa871702de) (w 0x8400d402b8032 0x1d043bc80190056 0x8601387870046 0xd4042854100fd)) (q (w 0x144031800100a2 0x8600080210047 0x1cec06481e10005 0xd402d80990476) (w 0x212013c0010007 0x137c01a845505b6 0x2eca015c1c509ba 0x2d442cb81cf0ad6)))) (q (q (q (w 0xce00d80190122 0xcc01dc1410199 0x2140e180350042 0x7c2019c083059a) (w 0x1d2c497827303f6 0x2140e180330d72 0x272a019c0210032 0xe7c2068929152a)) (q (w 0x3c2f3801e807f 0x66c33f867d028e 0xfc35586bf00be 0x1d2a007c01b0032) (w 0x4a400786b91252 0x84019820f13f6 0x3e04f80350032 0x1ff44fd8273000d))) (q (q (w 0x1b043f087111242 0x27c00787530fae 0x23c01a80210032 0x5040e78640800f) (w 0x1d1c08587b9014e 0xd400387b10d6a 0xac00d80210032 0x1d5a003c001004e)) (q (w 0xd5440e813b02ce 0x44523881b07ae 0x7fc410839f0292 0x17a447285e3105e) (w 0x3e42485eb10ee 0x1b0429280150ff5 0x4123800f0ea6 0x1fea007c01902c6))))))) (q (q (q (q (q (w 0x3c01786c10126 0x6c55f81630076 0x8400385a5004e 0xd1401640078032) (w 0x1ec43ed87d50112 0x3e00080190d72 0x64005818704ad 0x5605381be8023)) (q (w 0x5400580130021 0x222c546801d0032 0x1400b85e30bce 0xc01281910036) (w 0xd400e89f50072 0x400380210032 0x235c4478010800b 0x16940108809002a))) (q (q (w 0x554034400b8032 0x4001801b0016 0x1e0048007000a 0xc55887990ea5) (w 0x1d443ab80370032 0x142d280070002 0xe00080230042 0x1224042823100c9)) (q (w 0xdc427080b9034e 0xd140af400589ba 0x541c783f50216 0x290424a86251132) (w 0x115c1d780310b9a 0xd4002806700f6 0x1340008af90032 0x9c001800d0036)))) (q (q (q (w 0x4a40a98698800b 0x222003c7b700be 0x2ebc1a2827b005a 0x2e00080191762) (w 0x226404485b107e5 0x26a431886250bb6 0x6405380070016 0x3400d804d15f2)) (q (w 0x140138abf0006 0x27c4f44007806a 0x17c1f9867f0017 0xd140be86251132) (w 0x1b1c36286bf0d46 0x2be400c80070d6a 0xc006801b009a 0xd40028027157e))) (q (q (w 0x1f6c13d800e800f 0x3400d80070d72 0x140138abf0006 0x1e01a8b60800b) (w 0x1c002400f8006 0x23a434340058006 0x2a34006815300c2 0x1a22003c00d0032)) (q (w 0x3402f80550016 0x1e400387570e8e 0x189444c87510c0e 0x1d6420684610926) (w 0x1d2c013804d0036 0x1436686ab0032 0xc006800115f2 0x12d2001c009001e))))) (q (q (q (w 0x702002c46110f6 0x114001400793b2 0x12a2005c0350013 0x3600c80030e16) (w 0xa40f3857b09c9 0x1c439d83750cda 0x2d4047400f80c6 0xc000800f001a)) (q (w 0x2dec3c840018016 0xaf400c80050006 0x17342e8803d1482 0x600c800b0002) (w 0x455d80750011 0x409780070006 0x404e80028003 0x40a780688003))) (q (w 0xe19180018006 0xc03d83210001 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h59 h61 h79 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4166,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1192,Z2223,Z3665⟩,⟨(R u1 Z421 1),Z1411,Z2370,Z3896⟩,⟨(R u79 Z658 79),(R (R Z1628 u31 31) u64 64),Z2912,Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R Z3226 u125 125) u128 128),(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z116 65),Z1267,Z2253,Z3745⟩,⟨Z516,Z1439,(R (R Z2486 u111 111) u128 128),Z3917⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),Z2965,(R Z4017 u87 87)⟩,⟨Z938,Z2020,Z3395,(R Z4096 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1311,Z2275,Z3789⟩,⟨(R u79 Z550 79),Z1490,Z2647,(R Z3936 u120 120)⟩,⟨Z796,Z1751,Z3017,Z4035⟩,⟨(R u82 Z1011 82),(R u109 Z2096 109),Z3536,Z4115⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1389 u95 95) u123 123),Z2345,Z3848⟩,⟨Z613,Z1530,(R u119 (R u117 Z2742 117) 119),(R Z3957 u120 120)⟩,⟨Z818,(R u98 Z1837 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4053 u103 103)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3613,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1222,Z2228,Z3683⟩,⟨(R u65 Z440 65),Z1424,Z2381,Z3901⟩,⟨(R u109 Z664 109),Z1643,Z2922,Z4002⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3318,Z4078⟩⟩,⟨⟨(R Z139 u71 71),Z1277,Z2257,Z3760⟩,⟨Z528,Z1444,(R u34 (R u18 Z2551 18) 34),(R Z3922 u87 87)⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2978,(R Z4021 u87 87)⟩,⟨(R (R Z966 u87 87) u115 115),Z2052,Z3446,Z4100⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u109 Z2320 109),Z3800⟩,⟨(R u79 Z556 79),(R Z1498 u125 125),Z2671,Z3942⟩,⟨(R u79 Z806 79),Z1768,(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨(R Z1048 u53 53),Z2106,Z3543,(R Z4120 u120 120)⟩⟩,⟨⟨Z379,(R (R Z1393 u95 95) u123 123),(R u109 Z2356 109),Z3860⟩,⟨Z617,Z1538,Z2767,(R Z3981 u87 87)⟩,⟨Z822,(R u98 Z1841 98),(R u61 Z3184 61),Z4058⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3617,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,Z2233,Z3703⟩,⟨(R u65 Z447 65),Z1428,(R (R Z2456 u47 47) u64 64),Z3905⟩,⟨Z695,(R (R Z1656 u95 95) u128 128),Z2946,(R Z4009 u120 120)⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3327,Z4082⟩⟩,⟨⟨Z177,Z1286,Z2262,Z3764⟩,⟨Z541,(R u61 Z1456 61),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z788,(R u98 Z1735 98),Z2995,(R Z4026 u87 87)⟩,⟨(R u18 Z983 18),Z2067,Z3491,(R Z4105 u103 103)⟩⟩,⟨⟨Z289,Z1341,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3826⟩,⟨Z588,Z1504,(R u119 (R u117 Z2727 117) 119),Z3946⟩,⟨(R u79 Z810 79),(R (R Z1798 u103 103) u115 115),Z3113,(R Z4044 u115 115)⟩,⟨Z1076,(R u34 Z2119 34),Z3572,Z4133⟩⟩,⟨⟨(R Z403 u71 71),Z1398,(R u109 Z2361 109),Z3864⟩,⟨(R u79 Z646 79),Z1542,(R u117 Z2788 117),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 (R u109 Z1886 109) 117),Z3195,Z4063⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3632,(R (R Z4154 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1251,Z2241,Z3719⟩,⟨Z455,Z1433,Z2476,(R Z3912 u115 115)⟩,⟨Z716,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z926,Z2013,Z3337,Z4090⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1297 18),Z2268,Z3773⟩,⟨(R u79 Z545 79),(R Z1468 u31 31),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨Z792,(R u98 Z1740 98),Z3004,(R Z4031 u87 87)⟩,⟨(R u82 Z1007 82),(R Z2089 u45 45),Z3501,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1367 u31 31) u59 59),Z2341,Z3830⟩,⟨Z604,Z1516,(R u117 Z2733 117),Z3950⟩,⟨Z814,(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4049⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3578,Z4138⟩⟩,⟨⟨(R u1 Z414 1),Z1403,(R u109 Z2365 109),Z3874⟩,⟨(R u109 Z653 109),Z1551,(R (R Z2881 u55 55) u64 64),Z3990⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z3222,(R Z4067 u103 103)⟩,⟨Z1187,(R Z2218 u111 111),Z3641,(R Z4162 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4167,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2224,Z3668⟩,⟨Z429,Z1412,Z2371,Z3898⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z1629 u31 31) u64 64),(R u61 Z2917 61),Z3996⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,Z2254,Z3756⟩,⟨Z520,Z1440,Z2488,Z3918⟩,⟨(R u79 Z751 79),(R u98 (R u65 Z1694 65) 98),Z2966,(R Z4018 u87 87)⟩,⟨Z940,Z2021,Z3403,Z4097⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1316 82),(R u109 Z2307 109),Z3791⟩,⟨(R u79 Z551 79),(R (R Z1495 u95 95) u125 125),Z2652,Z3937⟩,⟨Z797,Z1752,Z3071,Z4036⟩,⟨Z1023,(R u109 Z2097 109),Z3538,Z4116⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1390 u95 95) u123 123),Z2348,Z3849⟩,⟨Z614,Z1533,(R u117 Z2745 117),Z3958⟩,⟨Z819,(R u98 Z1838 98),Z3177,Z4054⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3614,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1225,Z2229,Z3684⟩,⟨(R u65 Z441 65),Z1425,Z2435,Z3902⟩,⟨Z671,Z1644,(R u61 Z2929 61),Z4004⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3321,(R Z4079 u103 103)⟩⟩,⟨⟨(R Z164 u2 2),Z1280,Z2258,Z3761⟩,⟨Z532,Z1446,(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u98 Z1730 98),Z2990,(R (R Z4022 u87 87) u103 103)⟩,⟨Z970,Z2055,Z3452,Z4101⟩⟩,⟨⟨Z249,(R u82 Z1329 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3813⟩,⟨(R u79 Z557 79),(R (R Z1499 u95 95) u125 125),Z2673,(R Z3943 u87 87)⟩,⟨(R u79 Z807 79),Z1770,(R (R Z3094 u59 59) u64 64),Z4041⟩,⟨(R u117 Z1058 117),(R u109 Z2109 109),Z3560,Z4121⟩⟩,⟨⟨(R Z400 u71 71),Z1394,(R u109 Z2357 109),Z3861⟩,⟨Z618,Z1539,Z2768,(R Z3982 u87 87)⟩,⟨Z823,Z1850,(R u61 Z3185 61),(R Z4059 u115 115)⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3618,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1238,Z2235,Z3704⟩,⟨(R u65 Z449 65),Z1429,(R (R Z2458 u47 47) u64 64),(R Z3906 u103 103)⟩,⟨Z697,(R (R Z1657 u95 95) u128 128),Z2948,(R Z4010 u120 120)⟩,⟨(R u82 Z914 82),Z1955,Z3328,Z4085⟩⟩,⟨⟨Z184,Z1288,Z2265,Z3765⟩,⟨Z542,(R u61 Z1465 61),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z789,(R u98 Z1736 98),Z2997,(R Z4027 u87 87)⟩,⟨(R u82 Z997 82),Z2068,Z3495,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1363 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3827⟩,⟨Z590,Z1512,(R u119 (R u117 Z2729 117) 119),Z3947⟩,⟨(R u79 Z811 79),Z1799,(R (R Z3118 u123 123) u128 128),(R Z4046 u120 120)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3574,Z4134⟩⟩,⟨⟨(R Z404 u71 71),Z1400,(R u109 Z2362 109),Z3866⟩,⟨(R u79 Z647 79),Z1545,(R u117 Z2789 117),Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1887 109),(R Z3203 u64 64),Z4064⟩,⟨Z1182,(R (R Z2195 u47 47) u59 59),Z3635,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1260,Z2242,Z3721⟩,⟨Z478,Z1436,(R (R Z2482 u111 111) u128 128),(R Z3914 u120 120)⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4014⟩,⟨Z935,Z2014,Z3339,(R Z4091 u115 115)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2269,Z3774⟩,⟨Z546,Z1478,(R (R Z2616 u55 55) u59 59),Z3932⟩,⟨Z793,(R u98 Z1742 98),Z3013,(R Z4032 u87 87)⟩,⟨(R u82 Z1008 82),(R u109 Z2091 109),Z3505,(R Z4111 u103 103)⟩⟩,⟨⟨(R u7 Z306 7),Z1369,Z2342,Z3831⟩,⟨Z607,Z1527,(R u117 Z2736 117),Z3952⟩,⟨Z815,(R u98 Z1828 98),(R u63 (R u61 Z3125 61) 63),Z4050⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3579,Z4139⟩⟩,⟨⟨(R u1 Z415 1),Z1404,Z2367,Z3875⟩,⟨(R u109 Z654 109),Z1552,(R Z2882 u55 55),Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z3223,Z4068⟩,⟨Z1189,(R (R Z2219 u111 111) u123 123),Z3642,(R Z4163 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,Z2226,Z3670⟩,⟨(R u65 Z434 65),Z1413,Z2374,Z3899⟩,⟨(R u109 (R u79 Z660 79) 109),(R (R Z1630 u31 31) u64 64),(R u61 Z2918 61),Z3999⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R Z3228 u125 125),Z4076⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2255,Z3758⟩,⟨Z521,Z1441,(R Z2513 u53 53),Z3920⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 (R u65 Z1695 65) 98),Z2969,(R Z4019 u87 87)⟩,⟨Z951,Z2028,Z3428,Z4098⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R u109 Z2309 109),Z3792⟩,⟨Z554,(R (R Z1496 u95 95) u125 125),Z2653,Z3938⟩,⟨(R u79 Z804 79),Z1763,Z3086,Z4037⟩,⟨Z1025,(R u109 Z2102 109),Z3539,Z4117⟩⟩,⟨⟨(R (R u7 Z321 7) u15 15),(R Z1391 u123 123),Z2349,Z3854⟩,⟨Z615,Z1535,(R (R u117 Z2751 117) u125 125),Z3959⟩,⟨Z820,(R u98 Z1839 98),(R u61 Z3182 61),Z4056⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3615,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1231 u87 87) u120 120),Z2230,Z3686⟩,⟨(R u65 Z443 65),Z1426,Z2446,Z3903⟩,⟨Z692,(R (R Z1654 u95 95) u128 128),(R u61 Z2930 61),(R Z4005 u115 115)⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3323,(R Z4080 u103 103)⟩⟩,⟨⟨Z175,Z1282,Z2259,Z3762⟩,⟨(R Z534 u15 15),Z1447,(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z1731 98),Z2992,(R Z4023 u87 87)⟩,⟨(R u18 Z974 18),(R (R Z2060 u103 103) u120 120),Z3458,Z4102⟩⟩,⟨⟨Z261,(R u82 Z1331 82),(R (R u109 Z2324 109) u111 111),Z3817⟩,⟨Z558,Z1500,Z2693,Z3944⟩,⟨(R u79 Z808 79),Z1781,(R (R Z3096 u59 59) u64 64),Z4042⟩,⟨(R u117 Z1069 117),Z2114,Z3561,Z4122⟩⟩,⟨⟨(R Z401 u71 71),Z1395,(R u109 Z2358 109),Z3862⟩,⟨(R (R Z644 u15 15) u45 45),Z1540,(R Z2778 u53 53),Z3983⟩,⟨Z829,Z1852,(R u61 Z3186 61),(R Z4061 u120 120)⟩,⟨(R u82 Z1121 82),Z2170,Z3619,Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1247,Z2236,Z3706⟩,⟨(R u65 Z450 65),Z1430,(R (R Z2459 u47 47) u64 64),Z3907⟩,⟨Z698,Z1659,Z2958,Z4011⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),Z3333,Z4086⟩⟩,⟨⟨Z185,(R u18 Z1290 18),Z2266,Z3769⟩,⟨(R u79 Z543 79),(R u61 Z1466 61),(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103)⟩,⟨Z790,(R u98 Z1737 98),Z2998,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u82 Z998 82),Z2080,Z3496,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3828⟩,⟨Z594,Z1513,(R u119 (R u117 Z2730 117) 119),Z3948⟩,⟨(R u79 Z812 79),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4047⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3575,(R Z4135 u115 115)⟩⟩,⟨⟨Z405,Z1401,(R u109 Z2363 109),Z3871⟩,⟨(R u109 (R u79 Z648 79) 109),Z1546,(R Z2805 u120 120),Z3987⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 (R u109 Z1898 109) 117),Z3220,Z4065⟩,⟨Z1184,(R (R Z2196 u47 47) u59 59),Z3637,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,Z2250,Z3722⟩,⟨(R Z510 u66 66),Z1437,(R (R Z2484 u111 111) u128 128),Z3915⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R Z2963 u125 125),Z4015⟩,⟨Z936,Z2016,Z3359,(R Z4092 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u18 Z1306 18),Z2271,Z3784⟩,⟨Z547,Z1479,(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨Z794,(R u98 (R Z1745 u66 66) 98),Z3015,(R Z4033 u87 87)⟩,⟨(R u82 Z1009 82),Z2093,Z3506,(R Z4112 u103 103)⟩⟩,⟨⟨(R u7 Z307 7),Z1370,Z2343,Z3832⟩,⟨Z610,Z1528,(R u119 (R u117 Z2738 117) 119),Z3954⟩,⟨Z816,(R u98 Z1829 98),(R u63 (R u61 Z3128 61) 63),Z4051⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3591,Z4140⟩⟩,⟨⟨(R u1 Z417 1),Z1406,Z2368,Z3881⟩,⟨(R u79 Z656 79),Z1606,(R (R Z2883 u55 55) u64 64),Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z4070⟩,⟨Z1190,(R (R Z2221 u111 111) u123 123),Z3649,(R Z4164 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1202,Z2227,Z3680⟩,⟨(R u65 Z437 65),Z1421,Z2375,(R Z3900 u87 87)⟩,⟨(R u109 Z663 109),(R (R Z1631 u31 31) u64 64),(R u61 Z2919 61),Z4000⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3317,Z4077⟩⟩,⟨⟨(R u65 Z130 65),Z1274,Z2256,Z3759⟩,⟨Z522,Z1442,(R Z2538 u115 115),Z3921⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1723 34),Z2977,(R Z4020 u87 87)⟩,⟨(R (R Z965 u87 87) u115 115),Z2031,Z3439,Z4099⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u109 Z2311 109),Z3799⟩,⟨(R u79 Z555 79),(R (R Z1497 u95 95) u125 125),Z2654,Z3939⟩,⟨(R u79 Z805 79),Z1765,(R (R Z3092 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨Z1037,(R u109 Z2103 109),Z3540,(R Z4118 u115 115)⟩⟩,⟨⟨(R u7 Z361 7),(R (R Z1392 u95 95) u123 123),(R Z2354 u45 45),Z3858⟩,⟨Z616,Z1536,Z2753,Z3960⟩,⟨Z821,(R u98 Z1840 98),(R u61 Z3183 61),Z4057⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3616,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,Z2231,Z3688⟩,⟨(R u65 Z446 65),Z1427,Z2448,Z3904⟩,⟨Z694,(R (R Z1655 u95 95) u128 128),Z2932,(R Z4006 u115 115)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3325,Z4081⟩⟩,⟨⟨Z176,Z1285,Z2261,Z3763⟩,⟨(R u79 Z539 79),(R u61 Z1454 61),(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z777,(R u98 Z1732 98),Z2994,(R Z4025 u87 87)⟩,⟨(R u18 Z981 18),Z2064,Z3488,(R Z4103 u103 103)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3823⟩,⟨Z580,Z1503,(R (R Z2696 u115 115) u120 120),Z3945⟩,⟨(R u79 Z809 79),(R (R Z1795 u103 103) u115 115),Z3112,Z4043⟩,⟨(R Z1070 u87 87),Z2117,Z3566,Z4123⟩⟩,⟨⟨(R Z402 u71 71),Z1397,(R u109 Z2359 109),Z3863⟩,⟨(R u79 Z645 79),Z1541,(R u117 Z2787 117),Z3984⟩,⟨Z830,(R (R Z1877 u45 45) u53 53),(R u61 Z3187 61),Z4062⟩,⟨(R u7 Z1135 7),(R (R Z2191 u47 47) u59 59),Z3620,Z4152⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1248,Z2240,Z3716⟩,⟨(R u65 Z452 65),Z1432,(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4012⟩,⟨Z917,Z2011,Z3335,Z4088⟩⟩,⟨⟨Z187,(R u18 Z1296 18),Z2267,Z3771⟩,⟨(R u79 Z544 79),(R u61 Z1467 61),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z791,(R u98 Z1739 98),Z3003,(R (R Z4030 u87 87) u120 120)⟩,⟨(R u82 Z1000 82),(R Z2085 u45 45),Z3498,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1366 u31 31) u59 59),Z2329,Z3829⟩,⟨Z601,Z1515,(R u117 Z2732 117),(R Z3949 u103 103)⟩,⟨(R u79 Z813 79),(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),Z4048⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3577,(R Z4137 u120 120)⟩⟩,⟨⟨Z406,Z1402,(R u109 Z2364 109),Z3872⟩,⟨(R u109 Z651 109),Z1547,(R (R Z2880 u55 55) u64 64),Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3221,Z4066⟩,⟨Z1186,(R (R Z2217 u111 111) u123 123),Z3639,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,Z2252,Z3724⟩,⟨Z512,Z1438,(R (R Z2485 u111 111) u128 128),Z3916⟩,⟨Z720,(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z937,Z2019,Z3388,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1308 18),Z2273,Z3787⟩,⟨Z548,Z1481,(R (R Z2620 u55 55) u59 59),(R Z3934 u115 115)⟩,⟨Z795,Z1746,Z3016,Z4034⟩,⟨(R u82 Z1010 82),Z2094,Z3517,(R Z4113 u103 103)⟩⟩,⟨⟨(R u7 Z310 7),(R Z1388 u95 95),Z2344,Z3847⟩,⟨Z612,Z1529,(R u119 (R u117 Z2739 117) 119),(R Z3955 u115 115)⟩,⟨Z817,(R u98 Z1836 98),(R u63 (R u61 Z3137 61) 63),Z4052⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3596,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z420 1),Z1407,Z2369,Z3895⟩,⟨(R u109 (R u79 Z657 79) 109),Z1617,(R (R Z2884 u55 55) u64 64),(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z4072⟩,⟨Z1191,(R (R Z2222 u111 111) u123 123),Z3661,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
