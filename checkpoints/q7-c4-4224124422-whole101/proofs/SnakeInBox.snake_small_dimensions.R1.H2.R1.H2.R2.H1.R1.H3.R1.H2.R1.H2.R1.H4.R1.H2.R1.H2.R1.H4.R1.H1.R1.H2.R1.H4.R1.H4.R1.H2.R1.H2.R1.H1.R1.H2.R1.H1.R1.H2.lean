import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 639011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 1062970472097464460) (lf 136905641320629)) (node (node (lf 97317584773261) (lf 117660629778496) (lf 97317584773261) (lf 97317584773261)) (lf 106114751733905) (lf 15101255833) (lf 3359007)) (node (node (lf 10268876937) (lf 16242221170) (lf 10268876937) (lf 10268876937)) (lf 136902151184567) (lf 1843297) (lf 3318163)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 129207784521898) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 63227757764691) (lf 206716307144760)) (node (node (lf 12013707411) (lf 15435874371) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 1558296054712647754) (lf 3326251)) (node (node (lf 120407194837147) (lf 136355683172466) (lf 120407194837147) (lf 120407194837147)) (lf 12685107379) (lf 893029) (lf 3178861)) (node (lf 123708011454617) (lf 1745101) (lf 925799) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 138550143057966) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 119861129461846) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 53332555816989) (lf 3277117)) (node (lf 121506572230797) (lf 68723839311901) (lf 127558852591782) (lf 3424633)) (node (lf 1417385) (lf 7047094345) (lf 7583965233) (lf 128653330300956))) (node (node (node (lf 918828892453707914) (lf 105565599039546) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416605713) (lf 16443416725) (lf 3514795)) (node (node (lf 118209782145171) (lf 133055537627226) (lf 118209782145171) (lf 118209782145171)) (lf 12282388647) (lf 139103053766861) (lf 3375433)) (node (lf 18144022470673) (lf 1581231) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 6715398561535624495238) (lf 129207314768011) (lf 134706483585203) (lf 10604027934)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 5302214727) (lf 139104933028053)) (node (node (lf 96767761850508) (lf 15369502784) (lf 96767761850508) (lf 96767761850508)) (lf 7084346957107568115856) (lf 16711950549) (lf 3522847)) (node (node (lf 32437673631771) (lf 128658296356966) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 1585320401323032608) (lf 3490145)) (node (lf 123705863954589) (lf 869298094524989600) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 121510733439179) (lf 3277107)) (node (lf 120407194820755) (lf 12550824091) (lf 1941733) (lf 3285391)) (node (lf 417827) (lf 47834058006599) (lf 876623) (lf 10940022812))) (node (node (node (lf 11476770955) (lf 12214452278) (lf 11476770955) (lf 11476770955)) (lf 401455) (lf 6241820755) (lf 139104060407996)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 68725987057749) (lf 3440961)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 62129454243913) (lf 3187075)) (node (lf 1876141) (lf 1646791) (lf 132506990739632) (lf 138548935098396))) (node (node (node (lf 5301854225) (lf 119859250413626) (lf 5301854225) (lf 5301854225)) (lf 62126769446929) (lf 188022327394326) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 15369764960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 123709890928797) (lf 3342675)) (node (lf 35736342749209) (lf 1532063) (lf 7315742763) (lf 105562780467216)) (node (lf 7046766631) (lf 1679437) (lf 133605831098546) (lf 131951999451166)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 53331750412361) (lf 9298276040563618513108)) (node (node (lf 3422724115) (lf 133053792796736) (lf 3422724115) (lf 3422724115)) (lf 32439284424723) (lf 15101141145) (lf 3260709)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 1859683) (lf 3260771)) (node (lf 88521223381137) (lf 811075) (lf 139104127639725) (lf 10201186328))) (node (node (node (lf 84122371432583) (lf 123156980039726) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 133605092925651) (lf 68727329235005)) (node (node (lf 29139004497941) (lf 827470) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 120960977617050) (lf 3424567)) (node (lf 8043618172539877081226) (lf 35738222026797) (lf 6913024071) (lf 3424627)) (node (lf 1466531) (lf 127007083520135) (lf 647215) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 1745107) (lf 3187075)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 68725987057693) (lf 3178821)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 132506789404873) (lf 3416479)) (node (lf 30239724216359) (lf 1646729) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 3154370567) (lf 126456320278586) (lf 3154370567) (lf 3154370567)) (lf 97318524493969) (lf 14430036119) (lf 3375385)) (node (node (lf 10330428900450345598996) (lf 133055940280416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558553) (lf 139103053717661) (lf 3490135)) (node (lf 53330676293663) (lf 864793395251757214) (lf 130307900334283) (lf 119856431841296)) (node (lf 7046897705) (lf 6241787981) (lf 66528306159669) (lf 11677319203)))) (node (node (node (node (lf 319495) (lf 16107462768) (lf 319495) (lf 319495)) (lf 129205167022219) (lf 62127843434513) (lf 9298276040562678857908)) (node (node (lf 3422773267) (lf 14362001475) (lf 3422773267) (lf 3422773267)) (lf 92487031301390908245950482) (lf 1008923978503880856) (lf 3309863)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001642) (lf 1089997568963535010) (lf 3211625)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 132507057627309) (lf 15369175064))) (node (node (node (lf 106507) (lf 128654538260526) (lf 106507) (lf 106507)) (lf 15906250925) (lf 133605361377491) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 16107044942) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 1810525) (lf 3391803)) (node (lf 88521223397517) (lf 68723570860077) (lf 128108608643239) (lf 3342709)) (node (lf 10773348927599370633250) (lf 1646665) (lf 7584194641) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 1810645) (lf 3293443)) (node (node (lf 118208171548823) (lf 15369715802) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501828646) (lf 139103322218715) (lf 3293509)) (node (lf 1288047087694594070) (lf 7084401006900703232156) (lf 136905372803273) (lf 3383707)) (node (lf 127004935774343) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 10603839518))) (node (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16711868629) (lf 3244315)) (node (node (lf 101715094462613) (lf 15704342629) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 9298167940976811344028) (lf 3440987)) (node (lf 35736342732817) (lf 11806208974138999439392) (lf 129758144512202) (lf 128652524994576)) (node (lf 11342766217) (lf 13758980237) (lf 112434676543674628493180980) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 1335374) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 5436465227) (lf 139104664576213)) (node (node (lf 792721505079361672) (lf 119859653066816) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607913) (lf 16711868617) (lf 3408159)) (node (node (lf 12416393353) (lf 16643981413) (lf 12416393353) (lf 12416393353)) (lf 101717107875993) (lf 53332555735073) (lf 3375457)) (node (lf 53330676293657) (lf 12953559201) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (lf 3020251149) (lf 63228026200147) (lf 206716307046456)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 1558296054712647706) (lf 3211569)) (node (node (lf 120407060603027) (lf 138554706460786) (lf 120407060603027) (lf 120407060603027)) (lf 12685107371) (lf 958565) (lf 3244397)) (node (lf 123708011454609) (lf 1876173) (lf 925775) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 1089988771796639890) (lf 139104597410012)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 68725718605909) (lf 3350935)) (node (lf 103914654638221) (lf 95509714816837451367415836) (lf 127008761233574) (lf 3449251)) (node (lf 1482921) (lf 5436416009) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 2080514059) (lf 12482797626) (lf 2080514059) (lf 2080514059)) (lf 62126769446957) (lf 1761367) (lf 3547567)) (node (node (lf 118208171532423) (lf 136354072559706) (lf 118208171532423) (lf 118208171532423)) (lf 100617327796375) (lf 121510733389981) (lf 3342667)) (node (lf 35736342749213) (lf 1581215) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 1384489) (lf 119860459298954) (lf 134156727894226) (lf 15369224222)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 647243) (lf 139104933028021)) (node (node (lf 96767761850504) (lf 126456722931776) (lf 96767761850504) (lf 96767761850504)) (lf 1466419) (lf 15101239449) (lf 3178789)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 193520556703776) (lf 3514795)) (node (lf 123705863954585) (lf 581699) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 13355901063) (lf 11677581358) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 102157552558725185994768402) (lf 16712114361)) (node (node (lf 14161240211) (lf 14362001486) (lf 14161240211) (lf 14161240211)) (lf 8929061901273753084066) (lf 121510733439131) (lf 3309875)) (node (lf 120407194820747) (lf 846779546229620890) (lf 2007269) (lf 3309935)) (node (lf 811043) (lf 56630151028807) (lf 876591) (lf 95667980976156))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 3154468903) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 53332555767837) (lf 3506497)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 108807751488355205487820872) (lf 3219847)) (node (lf 1876149) (lf 15638012103) (lf 16175169712) (lf 10603487262))) (node (node (node (lf 5301985297) (lf 123157785346106) (lf 5301985297) (lf 5301985297)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 3178773)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558581) (lf 139103322218701) (lf 3359063)) (node (lf 53328528793625) (lf 1499311) (lf 59930564976683) (lf 9664225296)) (node (lf 3825606697) (lf 5436448843) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 73735) (lf 15704342563) (lf 73735) (lf 73735)) (lf 129204227498123) (lf 62127843434569) (lf 9298276040563618513076)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 16711950489) (lf 3309861)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 106113677893785) (lf 630857) (lf 130307900154029) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 11677769774) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 46731190542357) (lf 1876046) (lf 46731190542357) (lf 46731190542357)) (lf 3825639475) (lf 120960977551514) (lf 3506487)) (node (lf 1286173) (lf 35738222026781) (lf 6913024039) (lf 3506547)) (node (lf 1859747) (lf 127008023044231) (lf 13503521123394619293742) (lf 10469531676))) (node (node (node (lf 1155085) (lf 15369420854) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 14832804051) (lf 3195139)) (node (node (lf 87421443301523) (lf 138552827412566) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 1302559) (lf 139101174472861) (lf 132506789404841) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 64329148424243) (lf 102265185058846))) (node (node (node (lf 5301854215) (lf 128655343566906) (lf 5301854215) (lf 5301854215)) (lf 132503030849705) (lf 118211661586583) (lf 3424537)) (node (node (lf 10330428896601853558792) (lf 136354475212896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023607) (lf 139103053652125) (lf 3539287)) (node (lf 18143888220177) (lf 1581121) (lf 130307900334251) (lf 123154966773776)) (node (lf 89464347826477860678582280) (lf 7315529805) (lf 68727597867093) (lf 11678277678)))) (node (node (node (node (lf 581639) (lf 16241680498) (lf 581639) (lf 581639)) (lf 6862972516324592599178) (lf 53331750363153) (lf 2039929)) (node (node (lf 5570256915) (lf 14630469699) (lf 5570256915) (lf 5570256915)) (lf 92487031319405306755432466) (lf 1117010369560772760) (lf 3424553)) (node (node (lf 85232590957988797898440714) (lf 133057014022256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001626) (lf 1089999767986790562) (lf 3228009)) (node (lf 123708011454621) (lf 1679561) (lf 9298226494919463764140) (lf 126454038577176))) (node (node (node (lf 221195) (lf 131953073193006) (lf 221195) (lf 221195)) (lf 12684992653) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 117108257235091) (lf 16241279054) (lf 117108257235091) (lf 117108257235091)) (lf 4094074901) (lf 53332555817045) (lf 3440955)) (node (lf 121506840682651) (lf 68723570860061) (lf 128108608413863) (lf 3252619)) (node (lf 1384611) (lf 5436416071) (lf 7584194609) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 2007253) (lf 3326211)) (node (node (lf 118207768879239) (lf 126458467762266) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501828630) (lf 123709890977949) (lf 3342661)) (node (lf 87971601793174) (lf 9298023808194401697964) (lf 136905372803241) (lf 83572547584016)) (node (lf 127005875364007) (lf 129207314784459) (lf 1666395090623021106) (lf 117658348077086))) (node (node (node (lf 1140957193) (lf 138550948364346) (lf 1140957193) (lf 1140957193)) (lf 106114751766673) (lf 14430150809) (lf 3375389)) (node (node (lf 101715094462601) (lf 15705350250) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023577) (lf 9298167940976811278492) (lf 3490139)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 129758144512170) (lf 131951059927056)) (node (lf 15637749927) (lf 15906611405) (lf 112434676557187076642734132) (lf 12483584058))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 5436465223) (lf 139104664576181)) (node (node (lf 87970662154376) (lf 123158187999296) (lf 87970662154376) (lf 87970662154376)) (lf 132503030800529) (lf 14430052505) (lf 3440927)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 193520556802128) (lf 3408225)) (node (lf 53330676293649) (lf 12953460897) (lf 68726792233005) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 102266258800686) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 133602945163411) (lf 1558296054712582170) (lf 3244337)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648939) (lf 1876195) (lf 3309933)) (node (lf 319523) (lf 125358554317000) (lf 925743) (lf 138548666662936))) (node (node (node (lf 5033517067) (lf 105565330604086) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 1089990970819895442) (lf 139104597409980)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 68725718605901) (lf 3375425)) (node (lf 103914386137229) (lf 139100906021045) (lf 1908841) (lf 3506553)) (node (lf 1876137) (lf 7047028745) (lf 16175169768) (lf 133051376877596))) (node (node (node (lf 2080514055) (lf 12482887738) (lf 2080514055) (lf 2080514055)) (lf 35737416572945) (lf 188022327492678) (lf 3383707)) (node (node (lf 118209782145159) (lf 138553095848026) (lf 118209782145159) (lf 118209782145159)) (lf 12282290327) (lf 139103053766813) (lf 3162451)) (node (lf 53328528793629) (lf 1532087) (lf 1925227) (lf 100065222246416)) (node (lf 3288670247) (lf 128656552321162) (lf 134156727894194) (lf 126454441230366)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 647239) (lf 136905641074869)) (node (node (lf 792721505079361672) (lf 128655746220096) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284441139) (lf 16711852185) (lf 3195173)) (node (node (lf 32437539397651) (lf 133056342933606) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 15101304993) (lf 3539297)) (node (lf 123705863954577) (lf 614467) (lf 132507057873069) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 117659421818926) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 14161436819) (lf 14630469710) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 120960977617098) (lf 3359031)) (node (lf 120409073868947) (lf 1548349) (lf 1892455) (lf 3359091)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 843855) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 385067) (lf 6241820693) (lf 1139544861982818492)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 68725987057741) (lf 3522881)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 1026919682631073954) (lf 13490512009) (lf 16175136944) (lf 10940039198))) (node (node (node (lf 3154370571) (lf 12483076154) (lf 3154370571) (lf 3154370571)) (lf 97318524526737) (lf 14430134471) (lf 3227925)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 123709890863261) (lf 3408215)) (node (lf 35736342749201) (lf 1499295) (lf 7181459531) (lf 9664315408)) (node (lf 3288670217) (lf 6241755211) (lf 68727597867123) (lf 136350046027806)))) (node (node (node (node (lf 2617319431) (lf 15704809578) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 62128917192783) (lf 9150688575524852891828)) (node (node (lf 3422740499) (lf 138551351017536) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 16711753881) (lf 3326245)) (node (node (lf 32437673615371) (lf 133056611369066) (lf 32437673615371) (lf 32437673615371)) (lf 7084382990303170461848) (lf 133606435250403) (lf 3342691)) (node (lf 123705863938201) (lf 696393) (lf 139104396091597) (lf 119856968712216))) (node (node (node (lf 110511187435657) (lf 15369355310) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 120410819158163) (lf 1711436585663037500)) (node (node (lf 10182981059645284720658) (lf 15435874382) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074931) (lf 990912328639266970) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 6912794663) (lf 3539315)) (node (lf 368681) (lf 117661167575174) (lf 1974385) (lf 10469621788))) (node (node (node (lf 86321394720907) (lf 126456051843126) (lf 86321394720907) (lf 86321394720907)) (lf 11879702695) (lf 16443416787) (lf 3227907)) (node (node (lf 118207768879251) (lf 123159932829786) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 123709890978005) (lf 3227973)) (node (lf 2214846487) (lf 139100905971869) (lf 136904835915977) (lf 3506557)) (node (lf 127005338443943) (lf 1663051) (lf 1666395641519816786) (lf 105563719991326))) (node (node (node (lf 5301985311) (lf 131953878499386) (lf 5301985311) (lf 5301985311)) (lf 106114751783057) (lf 118211594469526) (lf 3490073)) (node (node (lf 10330428900450345598984) (lf 138553498501216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136297) (lf 9298167940976811344076) (lf 3359067)) (node (lf 35736342732825) (lf 35738222010417) (lf 130307900137643) (lf 15369109520)) (node (lf 11879653543) (lf 14832738507) (lf 68727597867061) (lf 12214255651)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 62128917192721) (lf 206716307144808)) (node (node (lf 5570453523) (lf 15033172035) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 1117015867118911640) (lf 3244331)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272302936090) (lf 827491) (lf 3309929)) (node (lf 106113677861009) (lf 1745097) (lf 9298240007367613317292) (lf 128653061865496))) (node (node (node (lf 352267) (lf 133052584837166) (lf 352267) (lf 352267)) (lf 15906349229) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 99516339658901) (lf 16643981390) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 53332555817037) (lf 3506491)) (node (lf 103914386186389) (lf 68723839311925) (lf 127558852821190) (lf 3375481)) (node (lf 1417379) (lf 7047028807) (lf 7584161873) (lf 15369207836))) (node (node (node (lf 774704907479523466) (lf 136351656640566) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446959) (lf 1745045) (lf 3350935)) (node (node (lf 118209782161559) (lf 128657491050586) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501730326) (lf 139103053766869) (lf 3211591)) (node (lf 1318945) (lf 1581243) (lf 132506789159081) (lf 85771570872336)) (node (lf 127005338427527) (lf 120410282221707) (lf 134706483716307) (lf 119857371365406))) (node (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 132504104607917) (lf 15101255881) (lf 3391773)) (node (node (lf 10268893321) (lf 16107044965) (lf 10268893321) (lf 10268893321)) (lf 66524279021593) (lf 9298154428528259072156) (lf 3539291)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 129758144315562) (lf 133050571571216)) (node (lf 12416589993) (lf 14832738445) (lf 139104933028083) (lf 12885426211))))) (node (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 663631) (lf 134706483601589)) (node (node (lf 96766755176584) (lf 12885729344) (lf 96766755176584) (lf 96766755176584)) (lf 132504104607889) (lf 16711868569) (lf 3490079)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 193520556802080) (lf 3440993)) (node (lf 88521357631633) (lf 106115557171377) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (lf 3288702989) (lf 63227757748243) (lf 16712114409)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 1558295504352788506) (lf 3162419)) (node (lf 120409073885339) (lf 12550824107) (lf 1908965) (lf 3342701)) (node (lf 352291) (lf 1630279) (lf 876647) (lf 86871887822876))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 3288719399) (lf 1744981) (lf 139104597278908)) (node (node (lf 30238650343447) (lf 15369683030) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 68725718605853) (lf 3408193)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 66528037642343) (lf 3539321)) (node (lf 1482925) (lf 12101532530700077023240) (lf 132506990739632) (lf 136349911810076))) (node (node (node (lf 3154370577) (lf 117660227125306) (lf 3154370577) (lf 3154370577)) (lf 62126769446953) (lf 188022327492630) (lf 3211535)) (node (node (lf 6715326495144419672198) (lf 15033213024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828762948696850582) (lf 139103322218709) (lf 3293523)) (node (lf 18144022437905) (lf 1532079) (lf 7315742795) (lf 102264245534736)) (node (lf 3825541159) (lf 128657491845258) (lf 134156727763122) (lf 128653464518686)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 129204361732267) (lf 53331750412365) (lf 139104664330421)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 16711950537) (lf 3227941)) (node (node (lf 32437539397643) (lf 136354877866086) (lf 32437539397643) (lf 32437539397643)) (lf 106115288604825) (lf 15101296800) (lf 3162467)) (node (lf 123708011454623) (lf 680003) (lf 139104127639757) (lf 10201096216))) (node (node (node (lf 40134926082057) (lf 119858445107246) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 120410953392339) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 15033172046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929061901273685835922) (lf 990912328639266970) (lf 3408183)) (node (lf 6862900449933387776138) (lf 35738222026805) (lf 7047274535) (lf 3391859)) (node (lf 1400995) (lf 127008023060679) (lf 843823) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 385063) (lf 7852433429) (lf 3162371)) (node (node (lf 30238650327047) (lf 133055269191766) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 53332555702301) (lf 3547567)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 136905372803303) (lf 3391869)) (node (lf 1368103) (lf 1908937) (lf 132506990739632) (lf 95668115193886))) (node (node (node (lf 5301854219) (lf 15369453626) (lf 5301854219) (lf 5301854219)) (lf 132503030849709) (lf 14430134423) (lf 3277077)) (node (node (lf 31337759285257) (lf 131956428636256) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558569) (lf 139103322218653) (lf 3424599)) (node (lf 53328528793617) (lf 1433759) (lf 7181262891) (lf 117657408552976)) (node (lf 7046832169) (lf 7315497035) (lf 66528306159701) (lf 138549069316126)))) (node (node (node (node (lf 188423) (lf 16107044899) (lf 188423) (lf 188423)) (lf 129204361715851) (lf 53331750412305) (lf 9298262528114529304756)) (node (node (lf 5570224147) (lf 639043) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 1117015867253227720) (lf 3162407)) (node (node (lf 50029859659787) (lf 136355146301546) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 1053968771944571042) (lf 3178857)) (node (lf 106113677893777) (lf 696397) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 126455514972206) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 133604958691475) (lf 1711436585662906428)) (node (node (lf 10182981059645553156114) (lf 15704342606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 120410617757850) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 33539064438813) (lf 128108608643271) (lf 3309941)) (node (lf 434221) (lf 126457260597382) (lf 7584194665) (lf 117658213859356))) (node (node (node (lf 112710479093899) (lf 128655075131446) (lf 112710479093899) (lf 112710479093899)) (lf 11745452199) (lf 14295916693) (lf 3260675)) (node (node (lf 87421443301511) (lf 14630559834) (lf 87421443301511) (lf 87421443301511)) (lf 11437233557518980268054) (lf 123709890977997) (lf 3260741)) (node (lf 2080595991) (lf 139100905906333) (lf 136904835915945) (lf 3539325)) (node (lf 127005875314855) (lf 58829979639883) (lf 1666395641519816754) (lf 10603749406))) (node (node (node (lf 9961593105863934033926) (lf 133053390143546) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 132504104607919) (lf 15101255893) (lf 3522841)) (node (node (lf 84122774184073) (lf 15436914790) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 8265136760400524181660) (lf 3391835)) (node (lf 53328528777241) (lf 35738222010401) (lf 129207851638955) (lf 126453501706256)) (node (lf 12416524455) (lf 15906480331) (lf 112434528969722038816768052) (lf 12215148598)))) (node (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 1728595) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 827459) (lf 10403094675) (lf 10403094675)) (lf 133603213615283) (lf 1794139) (lf 3309867)) (node (node (lf 87421711769739) (lf 138554572243056) (lf 87421711769739) (lf 87421711769739)) (lf 1414162721943142426) (lf 860261) (lf 3342697)) (node (lf 123705863905425) (lf 1876169) (lf 925803) (lf 131951596797976))) (node (node (node (lf 614411) (lf 136351119769646) (lf 614411) (lf 614411)) (lf 15906218125) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 117108525703317) (lf 16912449614) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 68725987057755) (lf 3522875)) (node (lf 103914386186381) (lf 68723839311917) (lf 127558852821158) (lf 3408249)) (node (lf 1482915) (lf 4899528713) (lf 7584161841) (lf 126454307012636))) (node (node (node (lf 918828891648401546) (lf 138550679928886) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688721) (lf 16443482325) (lf 3449251)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 121510733455517) (lf 3342663)) (node (lf 18144022470681) (lf 1581239) (lf 8855486620552901755048) (lf 86871082516496)) (node (lf 127005875298439) (lf 129206375243915) (lf 134706483716275) (lf 123155906297886))) (node (node (node (lf 97316510998665) (lf 12885540928) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833297) (lf 16711950551) (lf 3490077)) (node (node (lf 101715094446217) (lf 16108003440) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297269) (lf 9298167940976408625308) (lf 3244381)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 11879653513) (lf 15906480269) (lf 136905641320661) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97e12f8269104d 0x97c3b1825d0ed1 0x24742d188bc84bf 0x16842d188b4924f) (w 0x242c2d288369253 0x16842d7883a9257 0x1d64340492b9256 0x564496c6c50d03)) (q (w 0x24c63ac86c4925f 0x1b32499c11902b1 0x24d61c086cd8cc6 0x1b2449bc7430e81) (w 0x24ee1c0861f1273 0x14f249ec11910d5 0x12141d2493f8a2a 0x1d043a187069283))) (q (q (w 0x250e310850b0e83 0x1c0a4a2c1710a15 0x1d6439e49478d02 0x252e3ac86b69293) (w 0x6e436c87010d25 0x24e41c0494d8732 0x25264a486ac929f 0x1a224a8c1fb0ac5)) (q (w 0x34449946898cc6 0x1f0a4aac17112a7 0x8543e949578666 0x5b43b949598f9e) (w 0xa9c007495b82e2 0x1d24353495d8362 0x257e17982d88d4f 0x18624b0c33506f5)))) (q (q (q (w 0xaf41544963858e 0x25964a586c4857b 0x5c419a837d0632 0x221426c889492cf) (w 0x16242e249699106 0x19b639d866c92d7 0x179a4b6c1db0a7d 0x1d44382496f8bfa)) (q (w 0xd843e749718e9e 0x6543ef497386c6 0x25de332874c92eb 0x1b2c384c70b0e11) (w 0x1ac24bdc50912f3 0x1d44363465f8cbe 0x25f61bf86b18e9e 0x1c0c4bfc7590de9))) (q (q (w 0x260e33086bc9303 0x1a0c35cc7510d71 0x260e4c186fa930b 0x1d32405c80b001d) (w 0x1ffc007498792fe 0x203e407800e8fff 0x143a3fdc7fb001d 0x122c1d2898989d6)) (q (w 0x139c1d2498b8922 0x11ec4a0498d89d6 0x25e64bc837e9283 0x14a429583590c89) (w 0x1ab24c7c1c90396 0x252416e49918eb2 0x265649c86209327 0xb744cbc9910d89))))) (q (q (q (q (w 0x266e145831a9333 0x190a4cec6610d65 0x1bba4cfc5290a56 0x268634286ef8e86) (w 0x1d6437549a388d2 0x1a124d3c73d134b 0x1fdc00749a98cbe 0x212c17988d08fef)) (q (w 0x13841d249ab9102 0x26be4d28702935b 0x1a1a3a7c7510e9d 0x24c437546618cc2) (w 0x221417988f28d0f 0x201c0e646eb909e 0x1b441cc4807918e 0x14a429586449363))) (q (q (w 0x1fa42d187d89367 0x16942d7854c936b 0x26e62d1887e936f 0x197434a49bb911e) (w 0x8542be465d8372 0x1a562fe85e4842b 0x1bda4dec5150af5 0x270637689bf8ea2)) (q (w 0x270e466854f1191 0x15024e2c5950b95 0x20ea4e3c1d50aa6 0x1f624e4c8370a9e) (w 0x1f9a4e5c7e50b5a 0x1f224e6c7d90b52 0x24624e7c3350666 0x21fa4e8c7c10682)))) (q (q (q (w 0x275641389d38b62 0x23224ebc7f3001d 0x3a4ecc8ab0b5a 0x14ac2f148039006) (w 0x7ec2e649db8a4a 0x4243df49dd83ea 0x18b24efc8710fca 0x17324f0c5270a56)) (q (w 0x16ac41d49e3879e 0x167c41c49e59226 0x146a4f2c9e50b4a 0x23b24f3c04f0afa) (w 0x15f24f4c8310b56 0xc724f5c231047a 0x1cc24f6c33b0416 0x27be35d87318e86))) (q (q (w 0xdf24f8c7590e59 0x1aba4f9c6370d62 0x1cb24fac72f0ea2 0x14a42cd497792ee) (w 0x27e64c8874c93ef 0x193a4fdc9650635 0x434589fd8e92 0x151430f49ff8372)) (q (w 0x17be2f786209403 0x1cba501c5ed0fd9 0x96c2e5472f8ea2 0x199439685d6940b) (w 0x245c179888c8e5b 0x280e50187ee940f 0x193e328864f0001 0x194633286ad05b5)))))) (q (q (q (q (q (w 0x203a332c5ed0bb1 0xbcc3d146ad8252 0x259418e4a0985e2 0x20fa506c37d1417) (w 0x209a507c8790416 0x210a508c82305e6 0x198c35f4a1385e2 0x1afe17b86208cc7)) (q (w 0x14660d985250a31 0x160250ac94b0e99 0xe0250bc04d009e 0x16242bd4a1985e6) (w 0x19142f585d69437 0x287e2c48642943b 0x176a510c2f30fa9 0x13744d64a238526))) (q (q (w 0x289622d8614935b 0x1dca513c99705b5 0x190a514c7df00ce 0xc6a515c6490596) (w 0xa040414a2d8526 0x28c62a885c4945f 0x1922519c5830b89 0x1d243724a3588be)) (q (w 0x22fa51bc6d10dcb 0xbdc4494a398bda 0x28f622883a49477 0x12ca51fc439096d) (w 0x135c1d24a4189ae 0x291626b84ac9487 0x187a523c33b0f61 0xb423a49939326)))) (q (q (q (w 0x11641d24a498052 0x172c10085609497 0x11f41d24a4d8b8a 0x6242874a4f88ee) (w 0xe9422c84b094a3 0x295624783a494a7 0x290a52bc3c90749 0x27f43684a4389aa)) (q (w 0x1862368c3990002 0x3a4fec63f0596 0x116c32141bb8376 0x296e22884ac94b3) (w 0x297641182f10f0d 0xed228bc5250a2d 0x25e42834a5f8792 0x13e41d084fa92f3))) (q (q (w 0x13ee20e850a89f3 0x12c4530c45f0bc5 0x136c2584a638866 0x299e26c864694cb) (w 0x119a534c3c908e9 0x251c28349a19342 0x12dc1fa84b094d7 0x29be064815894db)) (q (w 0x143a538c7510d05 0x14542f14a738346 0x12b402783e494eb 0xd041be4a778962) (w 0x29ee4ca837c94f3 0x18722cdc3fb0b35 0x171a53ec5450bd6 0xf3401b4a7f8506))))) (q (q (q (q (w 0x153c2e64a81804e 0x11a44d7850a9507 0x1bde53886f6950b 0x29c6248848b0749) (w 0x96c543c5450b99 0xe04545c6231513 0x122452a4a8d85f6 0x171411c859a94ab)) (q (w 0x251c285459b8b9a 0x2a3e0848158928f 0x2a461d2842f07c5 0x2a4e3ad81610f05) (w 0x141a54ac4bf0949 0x1b8a54bc4a31302 0x41ec865b0d86 0x2a6e2c785789533))) (q (q (w 0x267616d899d0de1 0x5644d4c9a905b5 0x251e4a38158953b 0x268e06889a302b1) (w 0x75c54fc5530a7d 0x2a8e208850a9543 0xe62552c7050a0d 0xc408246db8db6)) (q (w 0x16740ec8a9e954f 0x1ac431c4a9f839a 0x2aae4b988269553 0x2ab641383351049) (w 0x1bc2557c5ad106d 0x8644ae46f18e16 0x20dc2d6882a92bb 0xaa4004821a9563)))) (q (q (q (w 0x1d8c03487ce9567 0x2ade0cf818b156b 0x29e255cc3690f9d 0x1ad255dc70d0d9a) (w 0xda455646b58d9e 0x209a556c7cf12e6 0xcec18d4abd866a 0x2b060ae850e957f)) (q (w 0x1454561c45b0bc5 0x162c4954ac59562 0x2b1e41a8ac5074a 0xb40eb895d1565) (w 0x18642ab853d0a7e 0x17a42c082c3039a 0x164c56385150bc6 0x2b141d283f70b1e))) (q (q (w 0x562559c8350fe6 0x1c0439b4ac781a2 0x17e61cc85f90db2 0x2b2638386ef08cd) (w 0x14fa565c21b0b01 0x1792566c55703ae 0x20aa567c601053a 0xe62568c83b0b46)) (q (w 0xb41da46d58daa 0x2b5629e8ad38a7e 0x254629e89510a85 0x150a565c3e31595) (w 0x2b2c00183b503c2 0x154c0e6829d053e 0x11542f2851515aa 0x162c1d284330862))))))) (q (q (q (q (q (q (w 0x20d43f98ad10b1a 0x2ace55885151566 0x284417b81a10f0d 0x4645564acb9046) (w 0x2b6618c831f15af 0x209256dc5fd0c85 0xf6c5224add86d2 0x2b7e2f58636948b)) (q (w 0x1292570c1891569 0x1b641cc4ae38232 0x17a416186188db3 0x1d0430e4ae58bc6) (w 0x12e42f5850515cf 0x2aaa574c6490c8a 0xe62575c16b0306 0xd944114a37946e))) (q (q (w 0x209c143876295db 0x2092577c17102de 0xa2c104832715b2 0x2bc638586fa95b3) (w 0x1bd255ccab91049 0x34416d46f59262 0x42c0888ab89263 0x2bce26e86429573)) (q (w 0xf8a55dcabb0a0d 0x2bd62bd857900a2 0x188c57bc93906f9 0x180c273864295f3) (w 0x2bf6068882295f7 0x2be257fc4590a1d 0x2be64138a1102fa 0x96c580c5450b8d)))) (q (q (q (w 0x2c164c686429607 0x86a55bcab70935 0x2b52583c3250462 0x2b94584c47f0c4e) (w 0x2b0c1d283f50c92 0x14458385e3106a 0x26f428a85e90af2 0x2b0e3f98ab31562)) (q (w 0x2b54585c5450c39 0x2b5c54a4b0d907e 0x1c2c3a686fb0c6e 0x209435b86bd0eb2) (w 0x210425f832715b2 0xf6c1fa882f0c92 0x2b0c4188ac5074a 0xf542f185eb106a))) (q (q (w 0x17a42bc8051160e 0x2acc55889bd0a2a 0x153c2e246b78fe6 0x145e0d985168df7) (w 0x782156c1b10559 0x14ac30841e1835a 0x185629586148c23 0x146a30bc52b0c2d)) (q (w 0x6bc10d451b8366 0xabe0d882ae8437 0xaaa309c52b0c25 0x6c415442ab8362) (w 0x1d6629589628553 0x157a30cc52b0c31 0x149c2b1455f8a4e 0x1676294859c8ac7))))) (q (q (q (q (w 0xaf22b0c5270ac1 0x14ac51242bd8362 0x258e22f89fc8fe7 0x8324fec1b1160d) (w 0x147c2a5420d834e 0x153628f854c8a97 0x17ea1ecc38d07b1 0x148c2fb45fb8a46)) (q (w 0xa6e0d4829a8bef 0xa5a14cc1a90531 0x14842c342978352 0x10b61c7842c8a43) (w 0x74a215c38f0855 0xe2c1d641d3834a 0x144e0d58512875b 0x2a622c3c51f136d))) (q (q (w 0x6cc4f3438d871a 0x279e0038a9e936f 0x232cc6590001 0x194c000465b8cb6) (w 0x195632a80008ca7 0x6e2000c6570001 0x1a340dc46578d16 0x1a3634781b88d17)) (q (w 0x6e2347c6910371 0x1a6c0f941b98d26 0x1a46369839883e7 0xf1a1ccc6d70731) (w 0x1cac2d943c78dc2 0x19f63a8867c8b67 0x7ca339c7430ce5 0x1c2c33a41f38e86)))) (q (q (q (w 0x19fe385867e8ceb 0x1c3a33bc6cf0ced 0x1d2434b46938e92 0x194e3a586528d2f) (w 0x1a42345c74b0d15 0x1cec38d46918e96 0x195639d86548d37 0x1b52346c73b0d19)) (q (w 0x1ca438846cf8e76 0x639480008da7 0xe62347c7290d1d 0x1c0437343998e52) (w 0x196638086588dab 0x1a8236bc7010db1 0x1b0c32d46a18d86 0x6b60d6800e8cb7))) (q (q (w 0x3a0dfc1bf001d 0x6bc00741b38366 0x6c60d8800e835f 0x3a0dec1bd001d) (w 0x204400746c38f9a 0x1b8640d800e8db3 0x3a373c819001d 0x207c00747018f52)) (q (w 0x1c3e40a800e8e17 0x732007c761001d 0x2c0e64007800e 0x3600681cc8017) (w 0x73628e83910a25 0x258a289c5250a35 0x1344db451b8a56 0x1c6e29489e68e23)))))) (q (q (q (q (q (w 0xaa2394c27d0435 0x150c0e3872b83be 0xc9c22083b30436 0x20aa39dc0ad0362) (w 0x253c4134743956e 0x2b2c12d83850c3e 0x25442a281df0b96 0x11b40d7853d0a86)) (q (w 0x2c2441f8743087a 0x57439d85e50bd6 0xfd41d080510a1e 0x1adc4de8a3d07b6) (w 0x2acc28a8579106a 0xecc22047439562 0xc6a3a4c0ad0362 0x15842e6474b8d72))) (q (q (w 0x15864fb82390382 0x6c23a8c111157d 0xdf23b0c00b000e 0xbec53c47a98666) (w 0x110405685e48f9b 0x20561fd85ca9023 0xe0240cc5951609 0x1654526481b85f6)) (q (w 0x253e1b687ce903f 0x1f3c4b1c36d1045 0x26de23380c90196 0x1aaa4f3c1a31569) (w 0xcd418d4a258cb2 0x18844d38466947b 0x2a7e084831a9533 0x1d2c3414ab18666)))) (q (q (q (w 0x2ad60858ac68e97 0x17a2530c45314c1 0x129255bc5e508aa 0xd7c4114abf9572) (w 0x2b162d488389587 0x8e44fb47438e86 0x20aa565c5c50b9a 0x261c25247438e86)) (q (w 0xcec26381110c72 0x2aa6554837e95af 0x143a56cc0a70881 0x188a583c4ed0332) (w 0x1514584c3811272 0x2c3e2e585c504b6 0x2c006800713ad 0x2c4e20f85e69623))) (q (q (w 0x16544f24b158516 0x1eac0858a6e962f 0x5740d0819b0f0e 0x29f653e85c49633) (w 0x2aa22cdc54f0b35 0x17142e6858304b6 0xd7c57e4aa98a9e 0x49c4124afd92e6)) (q (w 0x29e41be87ab066a 0x1eac09087ce9637 0xbec58d817502d2 0x2c7e2f585e2963b) (w 0x11d2590c3651049 0x261c2514b238766 0x14442c18af4930f 0x1cc43a685d50c66))))) (q (q (q (q (w 0x2c9625186f912fe 0x292a54cc0cb1531 0xc445884b27906a 0x128a594c8350616) (w 0x261c31b4b2b8dee 0x128a4c3c33b0222 0x2cb631b87510ba6 0xe02597c92d06f9)) (q (w 0xbec06484670d0e 0x97c41387870f9e 0x6640cd81950312 0xe9c235468782ba) (w 0x2cce1498a9c9663 0x131c1a0897d0c6d 0xd24323497d8bda 0x2cde119859c966b))) (q (q (w 0x1f343c34b398b02 0x97c3ab819f0d9a 0x131c1a0897d0c6e 0x97e0ae85ed104e) (w 0x109458c80c91341 0x6843c3818f0f9e 0x25f6149899c8f9b 0x267636289a5136d)) (q (w 0x2a624dbcb270a1d 0x26741be4a9985ee 0x210417d8647065a 0x5743e6825f104e) (w 0x20ec21286870f56 0x116c4168787136e 0x20d41d284770916 0x1d0c41e883f164e)))) (q (q (q (w 0x208c19a8b2084bf 0xbec2f68a9914f6 0x26762c48ac48d0f 0x2c6634388410c86) (w 0x2bd20c7c18f13cd 0x1c642a649e78b12 0x175259dc68b1643 0x20aa298c4650a62)) (q (w 0x10943e688271632 0x122c22d882d0f0e 0x97c4db815d08ee 0x20fc5938835074a) (w 0x188212fc743107a 0x143a3e6c2db0ba6 0x265458e49b7831e 0x17b44db882705f6))) (q (q (w 0x20ac53b8a1f1082 0x1b145464b198962 0x2c763428681126e 0x116c3c38b1915a1) (w 0x97c41784510916 0x20fc5938835074a 0x2b8212fc743107a 0xfbc1c6448b8332)) (q (w 0x261e263898695c3 0x20ea59ec74f0c69 0x12241d24b3f8b46 0x12c25a0c25f106a) (w 0x18243214b43820e 0x131c0888b2c968b 0x42c26384a2965b 0x2d261658648968f)))))))) (q (q (q (q (q (q (q (w 0x17125a5c2cb0c29 0x2d3e30e8b4d8a8a 0x12925a8c6f9126e 0x2ae45a88b538816) (w 0x13b43d585a31076 0x143c2f684b907f6 0x1d0c41e8b411056 0x1c4c26186d69573)) (q (w 0x10241d481cd0942 0x26944f884650baa 0x1514296861d0e7a 0x162c5a885c5149a) (w 0x10942f683e90aca 0x2ae655c883e96ab 0x2d2e3218b4b0c91 0x2ae442089891681))) (q (q (w 0xfd42bc4989905e 0x2d5e28a8aae9573 0x1712588c8351621 0xd5c5888b598aa6) (w 0x2d760be897896b7 0x287c2a986051621 0xfd41088a4d0b8a 0x20d457a85790af6)) (q (w 0x2d6441b4b5f9566 0x14125accb110b5a 0x1bbc3828465080a 0x11925b0c6f9137e) (w 0x100c2048505135e 0x2d6a4d7cb610942 0x287c5a586490c1e 0x16a441b88390b12)))) (q (q (q (w 0x7c42a64b5b8b5a 0x2d8e21289ae96c3 0x2d9627884f30749 0xf542504b678c92) (w 0x1adc28a841f0af2 0x172c11a864896d3 0xf7c1fa821b16d7 0x2bd45af857b0af2)) (q (w 0x20ec41c85151566 0x16b42d185a9106e 0x21025afc83d1056 0x116452c4b6d933a) (w 0x2be406e82e694b3 0xcb416282bf069a 0x100c5a88abe81bb 0x15143228ae90bd6))) (q (q (w 0x37424b4abf8b8a 0x15142a98b11157e 0x172c2e28539045e 0xfd43d585790afa) (w 0xe945a5849d09e6 0x16a441b883914b2 0x20d42e88b6d0b5a 0x376420883f1062)) (q (w 0x2d7a29cc27f1621 0x2b44420882b01ba 0x29645a540dd905e 0x2d7c2e8899d157f) (w 0x20ac56880dd0972 0x60c1be40dd9082 0x2ba657e882695a3 0x18cc31b822b0a41))))) (q (q (q (q (w 0x2d7e2a8853c95f3 0x15145194b6d875e 0x172a5b7c61d0c66 0x18dc2c18aad15de) (w 0x107c2514b718c66 0x187c581838096e7 0xcd441283651422 0x154406e4b03904e)) (q (w 0x21042c485010b8a 0x20dc2d1883b093e 0x3762d488390b5a 0x108c0f886911641) (w 0x24dc250861d0c42 0x2c863a6875312fe 0x2d4436784230941 0x18cc57c85830e46))) (q (q (w 0x100c208840f1642 0x100e2f685a90b5a 0x1c9c2a6839315f1 0x7c415c865d0e3e) (w 0x18dc30e86210456 0x1c1c3a789370c66 0x100c393c5050e0a 0x20a441980dd0bda)) (q (w 0x168c41d883f0fe2 0x1eaa06ec5a90b5a 0x12fc260884116b6 0x168c41d80dd0972) (w 0x14545b640dd8ba2 0x2acc590caaf0807 0x2d462d48839107a 0x209a5adc3cb0b89)))) (q (q (q (w 0xa1c2e64b758702 0x1d8c012808496ef 0xecc20b815d0a86 0x1c144eb85050a0e) (w 0x15e44df83df07f2 0x16b441b851516d2 0x1adc218843d074a 0x37441e8b51106a)) (q (w 0x20f459085a31076 0x2b1406e85a31076 0x2d4628a8ae49643 0x1624559839d155e) (w 0x20ec06e883d106a 0x20b44d7841f0b46 0x2bd25b4cac51642 0x127c35b839b16ae))) (q (q (w 0x2b144d7841f107a 0x374590882d16d2 0x26be06c815a81bb 0x21042d1899d1075) (w 0x14542bc499d897e 0xd5c1aa8b589643 0x26742d1883b0c92 0x210426087ab0972)) (q (w 0x178a06ec0dd097e 0x15024cec6030862 0x18142f24b57875e 0x29f43214b59853a) (w 0x25c2164a7d907e 0x56a216c46508d2 0x5560aa87cf0242 0x2da65598551127d)))))) (q (q (q (q (q (w 0x209c1c48aef1559 0x5740aa437786ee 0x48425941558186 0x5560aa846896f3) (w 0xe942a98b5b127d 0xb2c30183db1622 0x190c4de8b210462 0x2dee41a85890c92)) (q (w 0x4945bec3e10965 0x2b9421f89d716ff 0x2acc5b4839d0762 0x20e45bd8515106a) (w 0x28dc2164b818b52 0x1ada216c4050822 0x28de41a83a50866 0x24fc21f83b113ad))) (q (q (w 0x28dc1ce855115ca 0x26f4590805107b6 0x210426887ab1702 0x12e441a851516f6) (w 0x2afa5c1c5a91072 0x12e44208abf8b12 0x18745b08620970b 0xe04169829696c3)) (q (w 0x96c1438827066a 0x2af414b4b87856a 0x2af615a82d315fa 0x2af45748b1b0961) (w 0x1194234841f084e 0x2af625c84050a06 0xa4c561cac3104d 0x49c3e7882502e2)))) (q (q (q (w 0x142c20f84b10242 0x175c31a8abd0baa 0x26944f8874f0e12 0x1cf439f87450d9a) (w 0x1aac0e68b610e8e 0x1a4436b87190e26 0x16d425c88291066 0x13443d585ed099a)) (q (w 0x12d255ec5a90b06 0x209458681270ae2 0x18d457e8827066a 0x1c14383874f126e) (w 0x2ba225ac583105a 0x12c409087cf02e2 0x107c41684b50a16 0x12d6416846508d2))) (q (q (w 0xcb40ae82e906ed 0x1cf431a850b0c42 0x1bbc4d2874f0e0e 0x10441d484b50dda) (w 0x12e42c18abd0772 0x20fc41e85ed105a 0x2e0c5c284d10f56 0x20dc2d48839105e)) (q (w 0x175a1bbc0dd0b5a 0x1b344f8837f170e 0x73441387470e7a 0x1c4c35582870c3a) (w 0x1d8c2a2825b084e 0x172c23284690dae 0x104420b85030b8a 0x16a44148833080a))))) (q (q (q (q (w 0x552213c5ed099a 0x1d14384850b081a 0x20cc348871916c2 0x1eac2f685b51052) (w 0x20b457e8b02896b 0x2ba2281c83f0bda 0x171c12d850306fe 0x1b3449b861d0a8a)) (q (w 0x20b4285870d0e0e 0x11a40aa883f0bda 0x20b421384b50752 0x1eac41f883d099a) (w 0x20bc5c18b8509a2 0x16b441b85a91072 0x2d820aac37701ba 0x275a1d4c6910e32))) (q (q (w 0x1cf45a74427814e 0x17b41bb8155134a 0x20fc5c1883d170a 0x16a441c85ad106e) (w 0x2d2a0aac0dd105e 0x1324420858916f6 0x16a441c8155088e 0x37441785ad106e)) (q (w 0x1bfc26941558972 0x55459f43778d9e 0x175404e842a82ab 0x1cf44f8809d8bae) (w 0x26c437285ed0752 0x10e420186b6896b 0x12d438981cc89a7 0xf6c4a044b58dae)))) (q (q (q (w 0x15e2281c835095a 0x1444355c58b07b6 0x107c21785d5074a 0x142c57587870a06) (w 0x1cf43a289f10e12 0x29242a04503906a 0xf8409189d70766 0x1722372c4ad0962)) (q (w 0x134093821b045e 0x162c1ed857d0966 0x1514372842f074a 0xee420885030c3a) (w 0x13342f687ab096a 0x20a4419883509a2 0x134c41e84630972 0x168c41d85a91072))) (q (q (w 0x132441785ad106e 0x20e42698abf1082 0x168c2d488371076 0x374417883f0b5a) (w 0x2a0aac1550972 0xfe404244b58696 0x20ec55f88388a07 0x2be237fc5a30b52)) (q (w 0xea4391873f0e9e 0x1c8a367c5ed0d9e 0x1a6e57c8b610d36 0x1bb44d2874f0e7a) (w 0x103c367842108ca 0x16a42d684050822 0x16b42f687270bda 0x154c29c44218b52))))))) (q (q (q (q (q (q (w 0x105c4b585cb0ec6 0x183c3a287090a0a 0x162450f8a7d1696 0x20dc41c84211082) (w 0x20a441985ad0b52 0x174441d883f0fe2 0x14e60aa85a3105a 0x1b3e4d6855112d5)) (q (w 0x108441b88391082 0x20cc41a85ad0b52 0x20bc41f87f11052 0x168c41d882d01ba) (w 0x10b2210c53902aa 0x10442d683a9134e 0x197438f43a9881e 0x2d8411582b903e2))) (q (q (w 0x18cc31b861d0c42 0x1bb44d2874f0e7a 0x111c5a8841f08ca 0x104420285ad0752) (w 0xc9c13f821a8753 0x26f459085cb00a2 0x1eac0b28aac888f 0x111c2c18b810c72)) (q (w 0x20e45bd884102aa 0x20bc2d688370b52 0x1d3c383850701ba 0x179421686ed0dde) (w 0x1d8c1d485eb0be6 0x20cc41a840f082e 0x20b441f87f11052 0x20e45bd88410a2a)))) (q (q (q (w 0x5542d1883b0b52 0x16b441b8421107a 0x2cea1d4c0dd105e 0x8ac15c81f10772) (w 0x18dc30e8621161a 0x20fc3f888330c66 0xf6c51b442d906e 0x24fc5b485511642)) (q (w 0x10b420f8b1e888f 0x26943a7893708ca 0x141438187050e0e 0x20b45bd83a91082) (w 0x20e422383a70a2a 0x20f42d688370b52 0x5542d1883b0842 0x1d8a1d4c0dd105e))) (q (q (w 0x105c0ae8049010a 0xec4282850713ae 0x1bbc5598707079a 0x12a42328b210b02) (w 0xe9c28a841f087e 0x1adc2c48b5a885b 0xea4530842d16a2 0x20dc41c8515088e)) (q (w 0x20b441a85ad0b52 0x20f40aa85a31076 0xea606e882f0842 0x2ddc577894f1421) (w 0x1a6a210c5450b9a 0x1c14383874f126e 0x1084310442d8bda 0x1d3c5b844218c3a))))) (q (q (q (q (w 0x10b428384210e7e 0x104420784170ec6 0x272207c5ed1076 0x1c8c0e68af9072e) (w 0x195c34686d50d26 0x8ac0f882b90372 0x18dc319861d0c42 0x1c1c4f8874f126e)) (q (w 0x103c28287030e0a 0x118c3f888330bda 0x16a441c84d3107a 0x20bc41d85ad106e) (w 0x210436786fe83e3 0x20dc41c84d303e2 0x20fc41a85ad0b52 0x17120f8c83b105e))) (q (q (w 0x168c0f842b98c76 0x37606e83a902aa 0x55631b89710a0d 0x7c636b872515f1) (w 0x1602103c033040d 0xe5e1f084b3009a 0xea62a183cb0a7d 0x2d72207cac90a0d)) (q (w 0xb2c30c44218666 0x2c841fa8af4885b 0xf3c4b544478a2a 0x12cc055844289a7) (w 0x135c1ed8a450a73 0x2c643c3469b8742 0x20fc59f86cf8922 0x1b5606e883104be)))) (q (q (q (w 0x209c3e7816306fd 0x2d8237fc35f06da 0x175c0e686930e2e 0x96c37f88230526) (w 0x20dc41d85510b9a 0x27c449b85ad0b46 0x1d5c3a687530d9a 0x136c3d5833b0c6e)) (q (w 0x20c441f85ed0972 0x209a37fc3b901ba 0x12443c38687031e 0x20b441f850f02ba) (w 0x63e20f80dd1062 0xe7430886ff0daa 0x374418869b04be 0x97e2b28841107a))) (q (q (w 0x20a4419883516a9 0x20c45a0882f107e 0x122c287468781ba 0x261c3d580dd1062) (w 0x20bc21288410bda 0x258a245c83f105a 0x4643c387cf1532 0x10942f68b250922)) (q (w 0x12e42768b27105e 0x10944c387ab0916 0x374418825f105e 0x210441e85ed105a) (w 0x97e4128ac5107e 0x12c42f381071335 0x17145b48aae8917 0x1b563a183c9079e)))))) (q (q (q (q (q (w 0x20c237fc3c9127d 0x2b1412f80dd0daa 0xf8c004844084bf 0x97e12f8b3e8e33) (w 0x20f4416869b0d0d 0x2b1406e88311682 0x20fc0c786ce8d0f 0xe6c41e80dd1062)) (q (w 0xbdc17d8ac2831f 0x24dc24886210f0e 0x17142c186330ea6 0x63c25c8aaf0aa2) (w 0x20f42f680dd1062 0x1a1c1ce8611107e 0x2a64576418f9082 0x20bc21284910f0e))) (q (q (w 0x20f42f6882d031e 0x1a1c06e8831107e 0x7820c7c84104be 0x1b540c7425f93ba) (w 0x2cfc56280dd1062 0x204117805c831f 0x172c2bc87110272 0x162c25984010afa)) (q (w 0x20d42878a4f07b6 0x374418818f167e 0x135c527405d958a 0x63c41a805d0103) (w 0x2c3a02ec0dd1062 0x16a417d88390b16 0x57452784810f0e 0x20c40c788350a1e)))) (q (q (q (w 0x209c59f883f01ba 0x143423e89888273 0x374418818f0a1b 0x1d0a02ec05d0272) (w 0x20c40c7805d08fa 0x1544565405d81ba 0x107c2ec41398736 0x1d3c49b8b6e8d0f)) (q (w 0x20c44db805c8d9f 0x135c286405d81ba 0x20c40c78b4100ba 0x20c40c7847d01ba) (w 0x163c58b405d81ba 0x63e1d0805d1696 0x2d02286c5951695 0x63e06e8831031e))) (q (q (w 0x2405583e50965 0x2b121f2ca770886 0x2cfc36ac05d09a6 0x154428c418f831e) (w 0x1c462c4896b15ea 0x13642d48839167e 0x20d40c7898d09d6 0x17606e883100ba)) (q (w 0x20c402e86d50e85 0x1eaa02ecb3f01ba 0x1714268857116f2 0x2ab42a78aa915aa) (w 0x20dc3e78973104e 0x37602e84630b5a 0x1b1414980cb0ca1 0xdfc4118a5d0f0e))))) (q (q (q (q (w 0x209c556836d092a 0x20f442087cf12e6 0x1742ac85cd04b6 0x1f3c56e884101ba) (w 0x109a06ecb3f1062 0x12cc1f0815b01ae 0x1eac3c381210962 0x2aac0ae817d0306)) (q (w 0x1f3c41880dd031f 0x209c5568aa881bb 0x2cfc02e8aaf12e6 0x137c24a83a4884f) (w 0x5f43c387ab09c6 0x20d44b9882715d6 0x138c26f83a48ca3 0x1946328805c8dab))) (q (q (w 0x1c7e42084b9084e 0x15e42c083fb166d 0x20c438f80dc8e4f 0x1c7e24183a481bb) (w 0x48421784b307b6 0x1b962a788350dca 0x1b943d584d11551 0x1a7410646e59082)) (q (w 0x1b9455747638d1a 0x1f3c4b98827155a 0x63c59f805d1082 0x109c420418f8f9e) (w 0x374416818f0972 0x20b40c786511062 0x1bea06ec83101ba 0x17459f818f8b12)))) (q (q (q (w 0x20bc06e8427955e 0x14244b8863881bb 0x1b9601681e08ca3 0x14f23d5c5950c85) (w 0x2b12372c53f0dca 0x10ec52f40dd81ba 0x14f429f802d13ae 0x20962b885c48fe3)) (q (w 0x12c425983e10fe2 0xf6c1d247f18a9e 0xf242368479095a 0x14f429f802d14be) (w 0x20fe2c585c49067 0x2ac228871f0885 0x20cc41f8825095a 0x20dc41d854f0fe2))) (q (q (w 0x17441a85ad0b46 0x1fc62ac83a48e3f 0x11e624184790749 0x86a38fc71f105d) (w 0x15e42c08593009a 0x14f41e48ad48b27 0x125424683a4904b 0x107c5a18ac6891b)) (q (w 0xba45948b749067 0x17ac4f1862d04b6 0xfec2c68633074a 0x116425c88350b06) (w 0x1d3c2e285cd15de 0x141438687050d9a 0x12e4420854f080e 0x20c459f8aaf00ba))))))))) (q (q (q (q (q (q (q (q (w 0x12b206ec0dd0e3e 0x27ac32445398a72 0x163c1d2471f8b22 0x3724a7c649106f) (w 0xcd41be40dd884e 0x25c609184b092c7 0x18b24c4c33506fd 0x2b124d3c60b05fe)) (q (w 0xf6c54d40dd81ba 0x275e1a28646936f 0x3245424a118c16 0x1a6c5624a3782d6) (w 0x20bc06e8a5508fe 0x173206ec05d106a 0xb2c30b482f83fa 0x29761ab86489493))) (q (q (w 0x15144b54a7d8b22 0x2aae11782889537 0x27262d685a31391 0x20fc41c4aad80ba) (w 0x168c41d854f0b52 0x2d8c416883508f2 0x17441e80dd097e 0x20e619a897881bb)) (q (w 0x2b1406e84271081 0x2cfa06ecaaf1062 0x37441a8a55107e 0x3765628aad00ba) (w 0xf24412846d0d6d 0x17a2213c93f0a2a 0x26b456d46b7887e 0x20d619a8aa89063)))) (q (q (q (w 0x56241dc23d0c8d 0xfdc2564841818e 0x138456d4aad87f6 0x10e455684789567) (w 0x2afe25c8638957b 0x2b144e48427155d 0x2aca02ec0dd00ba 0x18ca06ec479157a)) (q (w 0x109e25f874d1466 0x19124e4c0590105 0x165456d4a338b2e 0x20442f14aaf874a) (w 0x2ace19d8b2c9023 0xeb255ec58b0749 0x196c1c686df0726 0x128c00f80430126))) (q (q (w 0x10e23384650942 0x1a8a049c2330435 0x19121c9c26b0d16 0x2d141d246df8b22) (w 0x1b542594ac3935a 0x119400f83ac958b 0x163c5a54ac988ce 0x10940214add874a)) (q (w 0x109e58584268087 0x1b3e38286cf0e0d 0x1cf42134ae98a0e 0x26944f88530884f) (w 0x14c621285ed084e 0x2bae31185bf0701 0x141a576c5ed0c6d 0x1a4436e47418e82))))) (q (q (q (q (w 0x2bf61ce84f695df 0x98e13182670cb9 0x99e36b87370bed 0x12c22fbc3f51495) (w 0xfdc2e247378152 0x134c52c83a49607 0x24d43864b0d8b12 0x2c5e417862c926b)) (q (w 0x165c2e582350c89 0xe6c1d084969633 0x15861fb85609637 0x2932581cb031595) (w 0x154c53f45618ac2 0x25c621f897094ff 0x150258fc4510889 0x2b9c2854b2583ea))) (q (q (w 0x2c9e378873295cf 0x14fa286c3a10a19 0x10942334b2993ba 0x47608e815a965b) (w 0x29ea232c42508c9 0x260c18e4b378bda 0x2b764c68adc967f 0x263202ec05d1055)) (q (w 0x20ae287848f891e 0x19125a0c6270c85 0x1ad416e4b458c0a 0xe941fd85c4969f) (w 0x16545a085c496ab 0x18b422d86169683 0xf3c10085628c2f 0x2da61fc805e96bb)))) (q (q (q (w 0x25425b7c1110945 0x16a442449518a2a 0xcd44214b7190ae 0x20e625f883896eb) (w 0x217255dc4d11575 0x14542c04b7985f6 0x2e0619d863896f7 0x9aa5c1c0751091)) (q (w 0x1a8e34586a300d2 0x2e1608981150cb5 0x2e1e17c833d06f9 0x2e2619a8a0b1311) (w 0x13a627684e90749 0x1fda210c4c10841 0x1fde429800d0016 0x2b2426284c315dd))) (q (q (w 0x10944bf89a50086 0x150412a89e28087 0x208c2d688550792 0xf3c2d188590b62) (w 0x9542a044c39092 0x17b425f8ae8898b 0x1fde00387f69593 0x189c28c8ab9143d)) (q (w 0x25ac2c48b0d0a9e 0x2bbe129882295d3 0x215428c85af0af6 0x2e2e2e285cb0a9e) (w 0x212c25f8b631091 0x162c52a8479109e 0x214c574885f1716 0x10a574c85b16e2)))))) (q (q (q (q (q (w 0x109c25f853116c6 0x2ddc42240438bda 0x1e240c081830eca 0xf04021884b1282) (w 0x1d4c49b861d0a8a 0x2b2436786330a0a 0x1fd44238853097e 0x2122021c5ed10a2)) (q (w 0x25fc23284a10812 0x1094319874d134a 0x109e03488488813 0x6640c487650fa2) (w 0x212c20484c70f5a 0x10c4278a4f0a1e 0xe9442f84590bda 0x214c2c1858b0b12))) (q (q (w 0x216c5b885650986 0x1eb452887d08087 0x12fc2638117109e 0x196425084a70972) (w 0x2542bc871307aa 0x176400f8511039a 0x109423284670baa 0x7e2b287f5108e)) (q (w 0x5743c4881b1089 0x1eb428784810336 0x12e425f84c7109e 0xbc05b80f28813) (w 0x1a340618ab305fa 0xad423a81f1052e 0x175c20f84290846 0x1a9c33681cd0baa)))) (q (q (q (w 0x2be439087230d26 0x293c24083e90f12 0x21443fa884710a6 0x17b431b86330456) (w 0x1d941438844805f 0x7c414b841b066a 0x175c2148423056a 0x1a4c35381cd0baa)) (q (w 0x14141f98af90e42 0x18cc31b802f109e 0x1c2400f884b0812 0x26944bf89f10e9e) (w 0x1d1436686770cc6 0x18743a3873d0e7e 0x159442888470bda 0x151442d85b516e2))) (q (q (w 0x14b42e5825b0b8a 0x2ba442e8043149a 0x2bba00fc4c310a6 0xfd42be88490b62) (w 0x7c42f8b0d0a1a 0x2ba442e80430b96 0x262200fcb7110a6 0xd9c3e8884302da)) (q (w 0x21143b2802f86de 0x172c12d827704f2 0x2112021c5b11046 0x18d41b0836716ea) (w 0x1b343a780430b06 0x17b430e87470e7e 0x10e2a285b11046 0x3ce58689ad0a19))))) (q (q (q (q (w 0x153c0f8c4c50b99 0x217c02181f08457 0x208c115885d01e6 0x21242d685b110aa) (w 0x214c42d801f109a 0x178a00fcb710986 0x2122079c45b08a2 0x208a0f8c8550b5a)) (q (w 0x26f442482510b62 0x3cc1d2858b0b96 0x7c0f885150a86 0x7e5b884c310a6) (w 0x8ae42c85a31091 0xcd4576401f803e 0xbf62f68b0a856b 0x24ca1f9c51501e5))) (q (q (w 0x1102204c4251342 0x94c2e5442388a2 0x1712298c57d0853 0x15a431a466d8a6e) (w 0x1c8616281048d9f 0x1c8e25980ab0959 0x295240dc3550c8d 0x162c37d49a1907e)) (q (w 0x21642d6885514a3 0x21242d488570b46 0x1f4420b8a369567 0x173413c836f0eca) (w 0x123423c87891096 0x153c4d0884f1566 0x215c00f83a710a6 0x21642d688550b52)))) (q (q (q (w 0x21242d888230b46 0x1c34366802e946f 0x1d9420b81850a16 0x96c13b8279108a) (w 0x25ac42f85cd005f 0x168c42c85a910ae 0x2ace42485b11046 0x216a564c1d50a7d)) (q (w 0x16b442a8a750086 0x2acc2288a3710ba 0x116422d8a1f10be 0x216442984c3074a) (w 0x21242d488570b46 0x2ace19a8b368087 0x2164574c58b0b95 0x2bbe2d488570b46))) (q (q (w 0x25ac29b82530af5 0x2154577802f10be 0x162c2d888230b5a 0x16a442b85a310b2) (w 0xbe4248043003e 0x7c129866d0af5 0x16b442a85a910ae 0x16c441185a310b2)) (q (w 0x168c42c85cb1092 0xbec559401f9092 0x1f44422884302d2 0x216c1b7836106ce) (w 0x29c442f83f30f12 0x7c2c58589074a 0x28dc42e802f109e 0x215c42a88591046))))))) (q (q (q (q (q (q (w 0x16a42d685a30b62 0x7e42984c31092 0x1282017c45115b1 0x1fda021c5071302) (w 0x2c1c53844c390a6 0x53404f81508cdb 0x2c8428a8b38813f 0x208e1e783a48fef)) (q (w 0x214e28a83f3104a 0x260614f86010bc9 0x27b251bc2350b95 0x5ec3d349ed8222) (w 0x73c12d825895b3 0x2be614985d695df 0xdfa585c26f0b95 0x26641c04b399416))) (q (q (w 0x2d8e05281b09333 0x17a42f182c30551 0x11d41e483b696eb 0x2e2e21c85e8876f) (w 0x10e42f182c30bd1 0x2e3415485e8971b 0x29b45294b8d8872 0x2666178899894a7)) (q (w 0x14f42a181fb03c1 0x2e4608f815a971f 0x22a356c12b0d59 0x24c2bc4b93850a) (w 0xf3c2a040938b02 0x2e5e5348a52972b 0x191c32283fb09ed 0x2e6e4f785d89733)))) (q (q (q (w 0x24125cec2930bb1 0xa4c16c4b9f93c2 0xe4428e89fe9743 0x91612283188a3b) (w 0x294a31fc63f1491 0x3a2524c475075e 0x110a074c0030012 0x153c29f444388a6)) (q (w 0x2e8e276850e94a7 0x20425d2c5590b89 0x191c29484a908f2 0xc9c190857b0b02) (w 0xc862fe85e30bca 0xaf40e588230c59 0x2b419088238552 0xc862fe85e50bc6))) (q (q (w 0xafc2bf83250551 0x163c321864507ea 0xc940798320864b 0x17f42f285e3015a) (w 0x7f42e6859c8643 0xf3c31683150382 0x15ec294848d074a 0x208c193898106ba)) (q (w 0x17942f180ad0642 0xfdc2c0431581e6 0x1a43f443258af6 0x2e222bfc8b90ef6) (w 0x168c3b688bf04d2 0x1d9c03487d29047 0x208c4dc4ba790ca 0x15fe0ae857f174e))))) (q (q (q (q (w 0x12cc043850f020e 0xecc3a48a810932 0x86c0ee836f0a86 0x71c0e18209035e) (w 0x208e05683270552 0x85c5c7846d0769 0x15fc0824a818006 0xb0415e82091046)) (q (w 0x94c01380870056 0x150c3a484b3020e 0x86c1b781af03ba 0x2b419382a9038e) (w 0x157c540821b06c2 0xfec1fb83ff0b16 0xaa40e381c30736 0x9e0568325064e))) (q (q (w 0x95c2e585430abd 0x204410d846d04a6 0x9c2bc83db07be 0xaf40e181c70c5a) (w 0xe6c19283270552 0x178c0568321062a 0x1d7a013c0f30bca 0x1db215ec06b00ea)) (q (w 0x19e15e87d900ce 0x34423342c1810e 0x157e02d808c862b 0x22143ea816f0ed1) (w 0x208e1ed8a408aff 0x21943ec81090f69 0x1fa408487c29483 0x13442834a8190ea)))) (q (q (q (w 0x2ea62c6857a974f 0x1f525d5c06700b9 0x1b825d6c87f00ea 0x2ebe480800b000e) (w 0x21bc00580070ff5 0x114c22247fb801a 0x2c36144ab8956 0x1f8c00687e3000e)) (q (w 0x2c00687fe9763 0x1d625d9c889000e 0x18823acc5e5156e 0xea41da47418e82) (w 0x2ede28a8542976b 0x11025dcc5150a7d 0x28d430a4bbb88a6 0x20ee41d8642946b))) (q (q (w 0x15ea5dec5971615 0x2f061078bbf8b22 0x22e2309ca350c25 0x1eba20ec417083a) (w 0x171a51ac86b0982 0x1ac4564bc38b12 0x28e445d4bc58ee2 0x2f1e2fe86449473)) (q (w 0x13f2589c5eb1625 0x2ec25e4c39b073a 0x83c5d44bcb8466 0x2f3e09284b2979b) (w 0xdac5e8c5a50f9d 0x2ca62ae8b2897a7 0x17342cb81f51761 0x2d2450f4bd58b8a)))))) (q (q (q (q (q (w 0x153c2e34b498b12 0x2f662cb8a3697af 0x2f6e30583450c89 0x13da5eec5a70fcd) (w 0x140424f8bdf88b2 0x26343ef41338266 0x2d943ee87a70266 0x1f8c2e68559135a)) (q (w 0x4ce5ed8a1107f6 0x1f540c189350a0d 0x1234174830b0f0a 0x12e430587e30c5a) (w 0x24d424787de926b 0xfec099825b0b86 0x4ce3f18a1117b6 0x18b2247c55b105d))) (q (q (w 0xae62ad848f0572 0x1f92247c55b162d 0x11a429a81cf0a7e 0x20be4c889a505ba) (w 0x113415d83f11299 0x3c42858507044a 0x19c4381837d0702 0x32c0c1882f0d8a)) (q (w 0x1f6c3c283b905e2 0x144c23c848d074a 0x1f2c3f185890b2a 0x17143e887e10fae) (w 0x17f42ad81e306ca 0x1f521dcc48f0c12 0x29521dcc3b906ba 0x1f8c1dc87df1682)))) (q (q (q (w 0x4ce0998bb10572 0xee629f85a70fc9 0x2952247c5890c89 0x2f723f0c7e31032) (w 0x153c3f28627143e 0x1f5450284209033 0xe942ca8645069a 0x2d9422c87dd0f4e)) (q (w 0x1f843ef8819135a 0x156c2ac86271762 0x4ce09987d30fc6 0x1f7c2e6825b1269) (w 0x17143f1859514aa 0x1f8415c8bb08fc3 0x2f541dc42b98266 0x1f9c58b85fd0a26))) (q (q (w 0xee60998bb112d6 0x18b23f0c60b0c85 0xee43058647058a 0x1292099c1330572) (w 0x11e421142b987ae 0x15c41fb85e5015a 0x108e5e987e88773 0x1bfa40cc4bf0fb9)) (q (w 0x2404946ff879e 0x20be0eb81d50552 0x17a4300895d1762 0x14fa49ac5150bc6) (w 0x16943f4494d8aae 0x154c417853e9423 0x1fdc119895d1762 0x20be28a8b210b02))))) (q (q (q (q (w 0x8fc11e814f0f4d 0x1fbc2c1859d15ae 0x83c2b186e495af 0x154c4da4b178382) (w 0x2ec410d81d50a7e 0x2b925a0c0510a2a 0x111c1f186490742 0x1b941e583b51492)) (q (w 0x2d040e08231041e 0xa8415280a9014a 0x14543f18005015a 0x2ec25a0c0510aea) (w 0x154c32485cb046a 0x7041b5821a97a7 0xaa45e9856317ab 0x1d2457288110c0a))) (q (q (w 0x1f8c22383e30742 0xec41d98ad50aea 0x14540288b410d86 0x2f4e2d887ce8e93) (w 0xaa45ea8bb1041e 0xe9421985e30c0e 0x1b0c1d8874907b6 0x1f6428a87e31682)) (q (w 0x11023a4c32700a2 0x1b0a5a0c3b5000a 0x2d025eac3b3087a 0x1b0a5edc3a507b6) (w 0xe6c1d88af5087e 0x17a455b8bd517b6 0x1f8c2ba80510e92 0xf8436147498a2a)))) (q (q (q (w 0x1c6638c8bdd887e 0x12c15ec0870579 0xf8c39b86c297c3 0x7d40ea87cf17c2) (w 0xb0c2c8863b1762 0x1c642f185e915ca 0xebc1d883cd0752 0x15ec3ec87e3073a)) (q (w 0xf3628a8749064a 0x2a40528a490769 0x2ea42b14737800a 0xecc38d8ad50382) (w 0x181c30187370d86 0x15ec1f084330bc6 0xc941e683a5156e 0x1cde28a87e30e92))) (q (q (w 0x1f4c1b382a30dc9 0x2ec45d4856315ae 0xe9455b8a610af6 0x2f8628a87e3064a) (w 0x154c29f81d517a5 0x11845f081c10b3a 0x10c44ce85e30c0e 0xf8c001804f076a)) (q (w 0xf341d287370fba 0xf543a4857b064a 0xf363ec85150fc6 0x26742f18607105d) (w 0x14541d08ab70862 0x163c2368ae48863 0xc1da8431074a 0x14541e68b210fc6)))))))) (q (q (q (q (q (q (q (w 0x10c441b8ae488c3 0x14543f183b317aa 0x2b92218c3cd1642 0x14541d28b410b1e) (w 0x1d262c489b48e6f 0x118421883f30e6d 0x11861e68b210fc6 0x178c30386030e35)) (q (w 0x26d238dc3a10866 0xed438d83a50d56 0x160459082330fc6 0x1c6e2308515079a) (w 0x1c6c51f804d0861 0x14541e6858108c2 0x155c5e543cd8792 0x2f6c56a83251642))) (q (q (w 0x1f8c5ea83c9074a 0xf3430085ff0a2a 0x14fc01689348863 0x2c841198bb10aae) (w 0x26d2016c3cd0a2a 0xc9401683f70df6 0x18042ff87e3074a 0x10c41e48515079a)) (q (w 0x179414e8026805b 0x2f6a230c5150863 0xaa41b5809307e6 0x14542f185e5015a) (w 0x1c6c15180268e37 0x2b436183b108c2 0xb42f185e517aa 0xb61e685150fc6)))) (q (q (q (w 0xf843f183b90bc5 0xb4109857b0b02 0x295a1d8c515079a 0x84c19283b10bfe) (w 0x1f8c14e8acd1762 0xec628a83cd005a 0xaa44ae832514ad 0x14543f185ff0c02)) (q (w 0xf3401680090006 0x14541d880270762 0x7e415e43b1879a 0x1245d887cf03ea) (w 0x7e63ec8233042e 0xc941d283af0e31 0xb400187e30b02 0x14541d88ab70bd2))) (q (q (w 0x1440fc8b20857b 0x84c5d885570a7e 0x1794300802d057a 0xb628a83cd0762) (w 0x7e62c585510749 0x7e42b1839b0fed 0x2adc30082bd8c0a 0x2e3c5d8829d0bca)) (q (w 0x14410b82131642 0x150c0fd87e30006 0xec6016893f0a2a 0x86c05681dd0d85) (w 0x18044c085e30bca 0x1b0c0ee821a8773 0x178c2f280ad053e 0xf3430382bc879b))))) (q (q (q (q (w 0x8cc2ba8bb10772 0x14542a181fb0fc6 0xaf61d8802d127e 0x11860ed83650435) (w 0x1f3c38cc5b10fb1 0x1e9c4ba814a8e37 0x128408884b9097e 0x24dc30e4737894e)) (q (w 0x2a643c287370df2 0x10f405587dd0fb6 0x7744ac86c317ba 0x11843e8871b0486) (w 0x181457287ef083e 0x17ac30382cb059a 0x71c1dc83cd0fda 0x151428a85430fc6))) (q (q (w 0xf541d8802d127e 0x1b0a1d8c2bd1642 0xa945c743b98e56 0xee62a183b9000a) (w 0x83c3e785cb1421 0xaf41d88bb1045e 0x24fc28a854303f6 0x1d242bd42bd805a)) (q (w 0xaa21d8c515057a 0xf360e381db06ce 0xe7430c85e517a2 0x24fc2a181fb0ac6) (w 0x16740e387e9005a 0xaf42bd83b1064a 0x17fc013472b8a2a 0xb449f8555074a)))) (q (q (q (w 0x1f8c28a82bd064a 0xee40278ad68e6f 0x1f7439b82a30fa6 0x178c1e6843308ae) (w 0xe942ff8a61156e 0x16740e3872b0aaa 0xb42a1893f0fc6 0x16041ea83250af6)) (q (w 0xa8e1d88515057a 0x1f8c15183f303f1 0xaf42bd802d127e 0xa8455b42a38a2a) (w 0x1f8c5d481f91762 0xb449f854303f6 0xa8c28a82bd0af6 0xe742ff89508763))) (q (q (w 0x2b942aa83a48773 0x178c5d885910772 0x7ec3f180ad0542 0x15ec016893f0a86) (w 0xa8c28a82bd064a 0x164430c42a38762 0x18142ce43b99762 0xe942aa83b9038e)) (q (w 0xec415185e5156e 0x7ec15e857b064a 0x1454016893f0a86 0x2b4156402d8fc6) (w 0x12ba151c2c30bc2 0x2dba156c4d707ba 0x2ec215ec41f15e2 0x17a1d8c34f0696)))))) (q (q (q (q (q (w 0xb43f543b987fe 0xffe2ad85cc879b 0x1b8a22bc15f1081 0x6143ef45e18d42) (w 0x29c22ffc95b0ebe 0x163c32446a19746 0x1cae26d850e8dc7 0xe92213c4270ec9)) (q (w 0x634287460f8c1e 0xe6c1d08498831b 0xbe237802e8e6f 0x12aa237c45f0c7d) (w 0x12c5b444ab8156 0x15fe2ff857e8c7f 0x1d822ffc60315e5 0x6ac28e4749801a))) (q (q (w 0x7e629481f88357 0x99a28ec9db15c9 0x72c24642678a46 0x118623082e68ec3) (w 0x1da388c39b0e21 0x1f22334c6550cd2 0x1fea3e7c8f502ca 0x18642f247fb90de)) (q (w 0x14097482f956e 0x12e425848378006 0x24fc28a8ad29083 0x1d7420b87b4926b) (w 0x256e2948af492b3 0x171a4aec5250746 0x1ec24bac5270a52 0xea42b1498182ee)))) (q (q (q (w 0x1640444a118a7e 0x15e4028821a95a7 0x8bc10d4ad78af6 0x2b964de8b2100a2) (w 0x22ba165c2cb0c59 0x2bb220cc7730832 0xc942ce4af38676 0x343854b698af6)) (q (w 0x1c2e48280070016 0x234a482cbb50a85 0x28ca5dac8cf0bda 0x293a309c5970c26) (w 0x340d94bcb89da 0x2f4629280070016 0x246a5e9c00d0359 0x238a5eac91f0bda))) (q (q (w 0x1b025edc7c7098e 0x17b442e468f8d1e 0x2f7609384b28d83 0x2f8623a83c91495) (w 0x172a5f1c3b30a81 0x1cbc2eb4be58b32 0x210620f884097cf 0x18da4bbc97715d9)) (q (w 0x1f9a589c4a31626 0x2fae3f58be9805a 0x2f425f6c29305b5 0x28fa5f7c2ff060a) (w 0xc7a5f8c04d00a2 0x12b4083841f1736 0x1c3874b9b8966 0x2fce47d800d0016))))) (q (q (q (q (w 0x2fd60068007035d 0x3400580071005 0x18f42e34bf79166 0xa0c1ff4bf98c5a) (w 0x18244e283a497f7 0x191c2ca8a4a97fb 0x17342ac8bfd0c8a 0x18b22acc61b173e)) (q (w 0x24225fec6450b86 0x1ee25ffc5af0b56 0x2ff42ac4c018212 0x300e2a786e497fb) (w 0x2fcc13e85ab1621 0x2c00381af1436 0x14ac3058bd1001a 0x9f45fd836117fa))) (q (q (w 0xd8458845598ab2 0x286c5f985ab1623 0x2c0038bd1035e 0xd4430d8b9f001a) (w 0x18b25cfc559069a 0xf5c46a4bfb8bfa 0x4646004bfd915e 0xa0c2ad8bf89803)) (q (w 0x2c422acc559173e 0x1564188830b0b2e 0x16242cb8bf30b56 0x2e7e2ac83110616) (w 0x23da36cc5af0db1 0x1b6400388f78b5e 0x1b662ac83110616 0xc4436c88f70015)))) (q (q (q (w 0x171a36cc5590616 0x1b640068527070e 0x15641858311173e 0x1b64006852b0c8a) (w 0x1564188830b173e 0x2f4418082431806 0x2c442ac830b0622 0xc062ac83110616)) (q (w 0x15642e386291465 0x2e7c180835104fa 0x1df403588ba8603 0x34406387928617) (w 0x34003880e870f 0x4643d345598016 0x32442546298222 0x1dca36cc3870f12))) (q (q (w 0x156247bc16702d6 0x345d7455991d2 0x2c4621c8b969467 0x12c451f83cf0bed) (w 0x34416e45f78872 0x2ebe0848456973f 0xdf25dfc211177d 0x8325fcc2f102d2)) (q (w 0x301618c831b0082 0x1842603c6f7168d 0x10945ce461188b6 0x16c42d588b6973b) (w 0x302e00482a89813 0xc4e186831317ed 0x2cca606cb3f0949 0x2332607c84b0db2))))))) (q (q (q (q (q (q (w 0x165c608c8cb0b3e 0x1c942904c1394fa 0x1c963668ad08a43 0x1b6a60ac4c90dad) (w 0x305260bc4cd0992 0x7940e94c15899a 0x30140da81d29833 0x2fb41498ba1003a)) (q (w 0x74a60dc94b1322 0xbb432e4c1d803a 0x2ed457c4c1f85ea 0x14544644af9919e) (w 0x195c34b81d29843 0x26f2612c01d1847 0xf4c0454c27841e 0x30a60e3882e87a7))) (q (q (w 0x1454615c5a11191 0x30be2a7862c985b 0x23242e585a11199 0x170457488cc9863) (w 0x26ac12d848d128a 0x231c0b8896706fe 0x2fe43c986bd0e12 0xcd418c894b0d8a)) (q (w 0x1882574c84b1102 0x18bc46889ab176a 0x2ba44618c338926 0x2fe43c986bb126e) (w 0xa4c18c894b0d8a 0x212c4408335119e 0x94c6184c359196 0x179428a89d89863)))) (q (q (q (w 0x26ac53d4c379196 0x5c419a8c3991a2 0x7544a64c3b9102 0x276461ec515129b) (w 0x17ac61d8601100e 0x30de465820f186e 0x30dc467829315d1 0x2ba646582091096)) (q (w 0x30de3b780691155 0x17942b985151861 0x7e42e545739196 0x95c129853f1422) (w 0x181c46589d90a2a 0x20ba618c1c30c02 0x201c4ec8515187a 0x15cc107862f1862))) (q (q (w 0x24dc61945739196 0x1b145fc87930d76 0x233c14983191296 0x15cc4258881066a) (w 0x8243ed8ae91186 0x2ba62d488aa8ae7 0x25822b9c8670ae6 0x1d5c36685cd04b6)) (q (w 0x2adc2f581f90c6a 0x26f428a85830bca 0x2da2618c9d9066a 0x30c44668c2d1852) (w 0x30a6440862f1356 0x22ac616c5a31199 0x1804403858d1863 0x26f428a8c3d004e))))) (q (q (q (q (w 0x30a64658c2913b2 0x740e68b850e29 0x257c5f6831b15f2 0x22644c8894b13e2) (w 0xa4c19a862f100a 0x1cf43104af9919e 0x23444d58bb515f2 0x2be642588810c5e)) (q (w 0x1ba4215c42b0bb5 0x33429f8b850a22 0x2fb418d81cf003a 0x26444a589f105b2) (w 0xdf426484bf0d8a 0xa4c19a81711552 0x26844614bb58a9e 0x231c44c854f176a))) (q (q (w 0x2ed646788cb100a 0x196434c869f1835 0xc6c00e80cd0082 0x252c16c8bed1837) (w 0x259c1be86c51322 0x30ce149833502e2 0xb645f68c1b0631 0x306e14989911296)) (q (w 0x5742dd8abf0a1d 0x1b143a6837d12c2 0x233461988c31836 0xcd44028899176a) (w 0x2afe4ec852d119e 0x2ed62c583db0af9 0x2aa425f848d1182 0xcd40b88c31118e)))) (q (q (q (w 0x306e24988c29553 0x2afc17887931552 0x22044ec852d15f2 0x1f6c554c84b1196) (w 0x1eda55fc2431852 0x2afa57cc76f0cda 0x6416f4abf95d2 0x219c2b98abe9853)) (q (w 0x58c57c88c28ae7 0x1e4c463817102da 0x2adc2204abf82d2 0x15ac2524af98bd2) (w 0xdbc2b9456b8c72 0x1d3c4df8b128ae7 0xfac2b3838c9627 0x334067840b007e))) (q (q (w 0x24cc54a85090c72 0x198457887090e9a 0x46418d86bd1296 0xd842b9438d897e) (w 0x15ce0c88c3687d7 0xdf44d58ba71835 0x1af44a587090d8a 0x15cc3db81090636)) (q (w 0x219c44083350516 0xbc45138bf88ae7 0x306e42587930db2 0x214a618cabf1101) (w 0x2334619c5150d56 0x27642d485a31196 0xe3446088c71156 0x1f6c6188881066a)))))) (q (q (w 0x219c42583eb0516 0x1c245d3438d900a 0x30ee084831b0d7a 0xbbc175826113fd) (w 0x5641be837f019a 0x19403186610d8a 0xcd418d86bd1296 0x46439588c080cb)) (w 0x2264336876f00ca 0x19640288c7118a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,1490998),(19,9187577560622870315190),(22,1094503917570736158),(23,14631461015),(33,3579082731498653696032),(46,1425454),(50,20554753172508869096251538235323773427864014422047),(51,10604380207),(64,1026944424931451095),(73,8670987639222433071242),(78,916177787583101432530488442964),(79,8117414157133615882380),(110,9335174031210213761239),(116,963870386017198219),(121,16309305557),(142,720663362091008147),(153,9335174030106943537182),(156,1135039612953878729),(170,4612208489316651335712),(198,123709823377553),(199,1139547611097555175),(213,29922832695026112912244742),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,194620672491619),(233,10847144907794660253702),(240,819750800968704134),(248,15436529718),(249,127243279689435022388150280),(252,8892398125847945208020),(259,70124486732194071539032209),(262,10994736874783114616842),(266,1062978718233223343),(269,837765199746654346),(277,16107618358),(290,94902890714777104454901799),(303,1085467577432727686),(305,123616834470152191827386402),(307,297140974714950986839901093940),(331,11289668611578937106450),(332,11289920813158069854226),(333,11289920815357093109778),(337,134704335896755),(340,837769598330101906),(341,1089973376620331187),(342,8302021236950171861131),(343,1089973376620322962),(346,114852565094406981989965883),(348,12765628834750780792858),(350,15828256725347812728861),(352,792720405232156719),(357,1121523863249158325),(382,1693481561385541747),(384,139104932995265),(389,133050571571247),(393,1121498023584800846),(394,1540278906819895327),(400,9335174031210683580598),(402,129207784546474),(443,2515266406971510306941989988876316),(451,963853886832238615),(454,40379641283047197948525029620552835158),(457,2271877479334687806636249575604240),(459,1058470172011749515),(460,14794739153262386675778),(468,127008761258150),(470,12027736546106405347334),(472,7121294485151041167390),(475,1035946125889290374),(476,1067447679351627914),(483,15200585535083281694728),(486,1058472916629209118),(489,1049449225908387985),(492,12175328513094859710474),(498,73148646153823890047664332),(501,64684394357931081261359190),(505,133606435250389),(511,136905372336297),(513,8966203116541158547657),(516,34759975013187609233186838),(519,3579082729299630096406),(524,1008885488952279121),(526,131947905556497),(528,3579078213603831447581),(529,131953677549598),(531,100065222246431),(532,132506990272683),(533,7505328435577908255056601729613842),(534,1135043461982617789),(536,9187577560622870315189),(545,1089992620221554834),(547,8966180598543021744346),(555,10551785325185745502233),(560,571983915489858026226276548746),(562,1540294300586926150),(567,134706416558269),(572,136904500240588),(581,777500098112323837167787278395),(582,136904500150425),(583,1139544862318485692),(597,133055739748507),(602,68915893012521213693763723),(609,819754099772031030),(610,1044962120431968431),(617,139104396075209),(628,1026944424931295389),(636,1135030266232520860),(637,1585329197751205905),(641,923349534779777160),(646,9335169527061703000269),(649,16242262243),(651,15705358563),(652,16242229475),(653,136355885326525),(654,9298276039463033012434),(656,14905473674646081077292),(664,1085497268340605103),(668,8929215044004330766538),(677,13282196226605860044872),(678,13282160193960348811304),(684,1008905284121591904),(687,7563957791726800871560),(688,623996742093032377857938645192),(689,1117024664621220008),(693,7708172341677700124820318760296474),(697,291313611329201013264479901071150617460767),(703,1008911880251637793),(707,1621353595046060072),(713,71032730754029767500349595),(717,76171514199766513923948765),(718,1135039063399170220),(729,14905473672996545216558),(752,2711851),(759,1693419988063002680),(763,8966167083895043580058),(764,2515308503280075497729613917339700),(765,13724936103172250435636),(767,1139544312226996437),(775,9335156008563756302517),(776,138555110105330),(777,76473708765689468830515373),(778,1117027414004367540),(779,9298280542513306992820),(780,1135043461982617780),(788,711654509138894875),(799,111611974123661),(807,14351864145614343323654),(808,37782916796576829731733536),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,3449143),(816,3514655),(817,3547451),(818,13651153631026661179442),(820,193138595101796551330933850118),(822,1026944420635943057),(825,3449113),(826,3514649),(827,3547417),(830,3416349),(831,3514653),(832,3383583),(835,1666447868389384242),(836,3547423),(837,14499591230488700059682),(838,14647165183078376472610),(839,11695686131284848214050),(840,14499591248083033849922),(841,3187043),(842,1139547611231699122),(843,3186983),(845,8929282601297611768013),(848,1026944420837302425),(849,18611220377559431438428876180721778719),(851,3186995),(853,1085496717980950733),(854,8265127720761850642528),(856,3121473),(858,3547447),(859,1094498968963268755),(860,3416379),(863,1693419988129865753),(864,9150404784419448447030),(865,711649014735487006),(870,3547457),(871,14020088509751536091179),(872,2028448957264014187361744988487686),(873,3285347),(874,1026942225773822109),(875,14942313105852063088706),(876,963870386016215063),(877,15052993570294320398402),(879,1139544861915447469),(880,1089951383434608754),(881,1139539913106628796),(882,8560329705972183711912),(883,1080944184179867760),(885,9150593972441799458873),(887,3449175),(888,3514711),(890,2842945),(891,2842911),(893,136905372827879),(895,133606435250377),(896,702641815480746012),(900,3514721),(901,1116991675178483832),(903,1053922586415644778),(904,9335142504913780293833),(908,10603585566),(909,11678236702),(911,1139539913106604205),(912,57128423418805974448898184),(913,120960977551507),(914,15975317252734481530905),(915,9298240006267967611082),(916,72844901912760708811284618),(917,123709756276893),(918,1860050425496748082),(919,3416435),(920,3449203),(923,123159665287320),(925,4685796233235572398658551666794634),(928,4464634536726974890016),(929,1094498417932353582),(932,1026919683100868776),(933,1292566082363998234),(935,3416445),(936,11585118278274758623261),(940,9298276039463032791218),(944,136902889349273),(945,2150183021712667094620374800023562),(980,11806208973589243494429),(981,1139544862318362829),(998,931024605758256125913531342870),(999,9298167905236373741599),(1008,1139547610761887925),(1016,9187564044325960188108),(1017,136355885498548),(1019,76171292834334579537576138),(1021,837768498281513018),(1023,864771402066083904),(1025,80273610948686),(1027,963869287847886934),(1029,981864992377716826),(1031,1008886590141939808),(1032,9003105606939157643476),(1034,132505983885488),(1036,8043492053604476100638),(1037,1139544860908757149),(1039,76473708761179824573751496),(1041,1058469622188712090),(1042,127558852821206),(1045,1139547610225057952),(1047,9298276039463032750258),(1048,76473745663678469782593736),(1049,708168201471382084932696539167),(1050,616566985867709920896671506464),(1051,837756402579759239),(1052,37782510941170765541015584),(1053,139104597278893),(1055,132506923630797),(1056,120406858768467),(1065,8966176092744169734348),(1147,1008885483583037465),(1154,1040455773099180166),(1171,16644964472),(1172,1884273),(1173,16108011694),(1174,2629919),(1175,1445673074652561430),(1176,11437373169657520209951),(1177,10551947470165694996502),(1178,8966176093294126874824),(1179,3449209),(1180,3088705),(1181,36574286156377732283760672),(1182,8264979067335235330075),(1183,1094503917638443206),(1184,125358755643545),(1185,4464634536726169583648),(1186,1585320400517603359),(1187,3579028655864109285398),(1188,3088695),(1189,3383611),(1190,1121523315976298665),(1191,76473229087281614337671356),(1192,614091710584585833374241325254),(1193,86441553801713007995387935),(1194,708131022280062442320593084447),(1195,8855139778499468304443),(1196,702640713217220636),(1197,1058471821681836236),(1198,15772459226),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,11806479192865622130720),(1202,2629947),(1203,309514328670813196232205615135),(1204,8154325639884241059904),(1205,139104396075240),(1206,1044962122311065775),(1207,1139547611231568050),(1208,1094495670428213395),(1209,12952387614),(1210,16175112368),(1211,13688047119174080364604),(1212,3579082717203525926944),(1213,1445708812874547232),(1214,12654984380961251581974),(1215,3383643),(1216,7084252339176946802713),(1217,2842939),(1218,2580767),(1219,4612208486017445355549),(1220,11806479192865622065184),(1221,1139536065151107225),(1222,1139536065151606984),(1223,1139536612692541596),(1224,3383607),(1225,36574286156372784414244886),(1226,176479737380920),(1227,2629943),(1228,19647073926779507122053142),(1229,1414228693312036890),(1230,1139544311555875029),(1231,16980418780),(1232,9187564045425740382433),(1233,3210048751038095417370),(1234,3383639),(1235,1139547610493149365),(1236,1292563883072307222),(1237,9150548936445525671993),(1238,1139536064883155144),(1239,968361891486449817),(1240,14315123807345938333762),(1241,16980418748),(1242,16107421726),(1243,1139539913509396685),(1244,12885827648),(1245,16107700288),(1246,1094504467595583658),(1247,3416411),(1248,2842967),(1249,9187528005075795230806),(1250,139104395829424),(1251,1085494517078286505),(1252,6494033124652764766344),(1253,15436333086),(1254,15704768542),(1255,1134992872366907451),(1256,9298212941231439749181),(1257,12885426223),(1258,12886327360),(1259,1139544860908806325),(1260,15436791894),(1261,16309330130),(1262,16174620839),(1263,8486340030308973068315),(1264,16711983288),(1265,16174882992),(1266,16108044462),(1267,9335137998015014060236),(1268,128657894260832),(1269,129206173802669),(1270,94905289007702009469853725),(1271,3039547),(1272,3383667),(1273,37783211921949166198521888),(1274,3039543),(1275,1135037413930401964),(1276,3121463),(1277,1445688469694595098),(1278,851278747542053002),(1279,2028404384168011861222355525255174),(1280,1693481561117065272),(1281,9298275992726473170974),(1282,16175169585),(1283,9150639008432972570679),(1284,1116976274834137143),(1285,1445688469694529562),(1286,19647258443769736394440730),(1287,9150422825756194070571),(1288,9150666051479267508390),(1289,6863008486290155315225),(1290,3121467),(1291,129207784136843),(1292,11806461178466844147744),(1293,1139543212648317098),(1294,111834973429807369564209202),(1295,1139544862318485724),(1296,7084261359569871495198),(1297,13651108582383788974135),(1298,11326598117525976858630),(1299,1445686270402904086),(1300,1008893187614048303),(1301,139104060407989),(1302,11585073225236054728730),(1303,7121204408759574691976),(1304,132506990731465),(1305,8929251051358054056050),(1306,8264979100320718872634),(1307,132506990387373),(1308,1135040155125456974),(1309,9150449786876590481433),(1310,11585118263981107462170),(1311,1094495120404332698),(1312,837756402579128347),(1313,1026944424931451080),(1314,1058469622188753101),(1315,7084252354570109820987),(1316,69823878784448976383066262),(1317,125359158296776),(1318,9150670557827942875336),(1319,125359426822348),(1320,1121528814138876109),(1321,1121528813870399654),(1322,136904500322508),(1323,125358554316999),(1324,16980476117),(1325,120960977641674),(1326,1139540462862180509),(1327,14362927238),(1328,133605831188693),(1329,1094498968963555482),(1330,1013430326775750810),(1331,1139544861244612796),(1332,118211594494102),(1333,157786428899360),(1334,120410617782426),(1335,10551929440923711389721),(1336,125359426732185),(1337,123709823656081),(1338,1099011915513651410),(1339,1053963273782313164),(1340,11806479192865420607517),(1341,4464634519132641361952),(1342,1139539913106366621),(1343,1085497268072095913),(1344,8855274911783164182555),(1345,136905372786864),(1346,3579060207452397240342),(1347,16174678121),(1348,16174096433),(1349,1693485959163084849),(1350,113650834045416351547523097),(1351,10551803340134145040406),(1352,68916704768357243251392650),(1353,5756068777307792465944),(1354,12765709902292852490266),(1355,3579082731498653351962),(1356,4464634531228745654297),(1357,139104396075113),(1358,16926990841650492131721238),(1359,11584825526706189361181),(1360,1085494518957400233),(1361,1585320400450560032),(1362,228704928890912),(1363,55616491349509745386070151),(1364,329428891923028984591526893719760430022687),(1365,7084346957107501006992),(1366,130306826453197),(1367,626472924476876542457211945160),(1368,11584848044704326213661),(1369,37783396492972694656450592),(1370,86441553801710807428620317),(1371,133605831123122),(1372,1062978719844114637),(1373,4612122903329129103389),(1374,8892398125847609508040),(1375,963817603619627039),(1376,15101296673),(1377,76473745632148873740386504),(1378,8412701696994047139994),(1379,10551929453568162258970),(1380,1044962122311000233),(1381,1135039612953886924),(1382,1121523315976364201),(1383,1121529913046130869),(1384,11806353092076122865689),(1385,792728652911714449),(1386,1044962122311319752),(1387,8707921672960638042284),(1388,5829873742162616893457),(1389,1139547611231781084),(1390,626472622208501129055070486728),(1391,1711502556964552764),(1392,269902967976462551764787347462),(1393,12765561280205473407007),(1394,73450951463264431780536494),(1395,4464634540575601328160),(1396,14362173526),(1397,113650833504979998216749088),(1398,14020088512500852293692),(1399,96218676338727),(1400,3514715),(1401,114852565094406981989916701),(1402,1062978719844090060),(1403,1697892797673570336),(1404,8966135553199758000274),(1405,1139544312227045589),(1406,8265136760399987286172),(1407,15101239456),(1408,132506990280809),(1409,1135039612953886923),(1410,9335151509363786260680),(1411,123708816728209),(1412,4464580475936844415008),(1413,132506990272685),(1414,1139543212648333516),(1415,8892393559564879331360),(1416,8966144560948835467414),(1417,1032515441575152628765896966170),(1418,134156726722611),(1419,5030631863957386563715866889134251),(1420,139104597450925),(1421,136354475983053),(1422,10589516532344294735897),(1423,133055538421906),(1424,1094504467595583690),(1425,1040449725516660871),(1426,1044962120431968425),(1427,3039575),(1428,1085494518957547689),(1429,1292583676697788442),(1430,1540294300586926102),(1431,1292568831210225696),(1432,1540340479806816278),(1433,284744042757759830836367278102),(1434,1139544860908806301),(1435,37783396492972694723559456),(1436,19647258443765338347929626),(1437,2271889873848535090615370251567138),(1438,1878069771875745852),(1439,1562782060006162458),(1440,8043744303020015943879),(1441,120960977616923),(1442,1139544312226742453),(1443,12765709898993713274909),(1444,1139543212648267957),(1445,9335169527061367455956),(1446,16175169641),(1447,1950089428668301334),(1448,623996742166823858302160109778),(1449,1558296054712623130),(1450,8892375604000712196296),(1451,1044962121573015718),(1452,1139544311555612853),(1453,132506990485703),(1454,136355549880497),(1455,1085494518957547718),(1456,113652309244507547402813512),(1457,98416425255046),(1458,1139536064882999453),(1459,9335115476166841434269),(1460,9298240006267967209642),(1461,1139543212715376813),(1462,1085494518957662409),(1463,12765561280206010277917),(1464,15704965174),(1465,1558361475721682970),(1466,8966135548799832473746),(1467,132506721984657),(1468,9150404751430072582169),(1469,1094503917571096746),(1470,1058466873409224843),(1471,1058466873409249419),(1472,14020088505352482938909),(1473,100059182391327),(1474,123615100291544634567647238),(1475,11806479223652350337056),(1476,37781330205425513064038426),(1477,1094498968963571890),(1478,73450582456316567458594962),(1479,8523413684433464967302),(1480,720663362091008139),(1481,1085460429667442824),(1482,127007083511974),(1483,8412701704141543784598),(1484,76473561110659443088392348),(1485,544759813427198308464242081834),(1486,111829918476942290041921591),(1487,11437373169657520111647),(1488,11437499272096421175334),(1489,123708816752797),(1490,136905372827849),(1491,1585335794820972573),(1492,1085496717980573866),(1493,11678236816),(1494,105563719991343),(1495,10551803352778528759833),(1496,810742502202261534),(1497,864790096045736000),(1498,1085496717511073962),(1499,1094503917571063974),(1500,1094503917638443174),(1501,995415378779332754),(1502,139104395583661),(1503,1139539913509134509),(1504,1139539913509036205),(1505,1139543212648366256),(1506,119856431841327),(1507,1139547611231781052),(1508,1135028616763613340),(1509,1026944424931418269),(1510,1085496717980590253),(1511,990912328102027403),(1512,124806650757288),(1513,68915413320611904489603206),(1514,9298249016208954138736),(1515,1121528814205984944),(1516,139104395698349),(1517,9150566931049000927325),(1518,990912328102273181),(1519,1008927827197264028),(1520,8412710711340798935190),(1521,1044962121572728967),(1522,132504909906093),(1523,1878064824006230066),(1524,1094501713648107550),(1525,1040418382992457758),(1526,11437499272096421175318),(1527,1121521114201645228),(1528,1094495120404078731),(1529,1053941280395296874),(1530,8412526040113959207050),(1531,98967590600782),(1532,11806208974138932191257),(1533,1139547611231748280),(1534,1008926170479853643),(1535,15705358383),(1536,981870484633411611),(1537,75264524642109965081100456),(1538,777516413555760094553181634604),(1539,10588994098295986184221),(1540,1916975),(1541,837769598330101899),(1542,27808651491857247890653210),(1543,35560540662162895937369245264870891546),(1544,131957100560470),(1545,76473302838225811004432470),(1546,122408351372412926619615298),(1547,123315045737123898500644930),(1548,10847144909444330348550),(1549,529893348547132766998086696991),(1550,10847144907794660253719),(1551,123617129618052973334986786),(1552,8966176090544206037078),(1553,2069053383298060412922936460328966),(1554,2069053383298060412922936460328983),(1555,8966180598543021367469),(1556,1396146124410241031),(1557,126458199416918),(1558,131955757334607),(1559,1121530463808970936),(1560,963875879145185311),(1561,73451135930705171694969046),(1562,40213487783572872435352826744817401887),(1563,117657408552991),(1564,5030567478077582886706445944324128),(1565,309514328486345752195367165981),(1566,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b141be84931355 0x1edc084831b1296 0x15cc1c688c300ca 0x1f6c60d884b1862) (w 0xfac1458881066a 0x82461a406590ce 0x90c0328ae91552 0x193a032c7db10ce)) (q (w 0x82412c4261819e 0xb5c18c81cf071b 0x2fe436289911296 0x212c3c986d905e2) (w 0x1961b7806485af 0x1af41f5c7090a0d 0xcec61d45738636 0x1961b080649553))) (q (q (w 0x16844658bb91191 0x8040fa88cd0b3e 0xd5c4034c3184e6 0x156c4664c3586aa) (w 0x30fe2a98bc29877 0x309a620c5970b95 0x168446588c90b22 0x309e62088cd0b3e)) (q (w 0x23444d585eb1401 0x280656d86430b8e 0x1b144bf8b730bcd 0xba446083810232) (w 0x191c16784b909ca 0x9bc4038605017a 0x2dce6188c3504b6 0x23240ea85150751)))) (q (q (q (w 0x9e461680769887 0x172a03bc24300f2 0x153c28b8c2d8b12 0xba44d58bfb0d2a) (w 0x234c6188c34988b 0x17f435f88d0988f 0x139462386470bd6 0x1a0449b89331182)) (q (w 0x234c1c086c50d92 0x2842623c25b05e2 0x232c46485150d2a 0x2dcc466859f0b42) (w 0x234c43382551862 0x2dce3ed888100ca 0x17942b88ae91195 0x2b244644ae98c86))) (q (q (w 0x187c46685450a8e 0x18f42ee88d11402 0x12c457485eb0bfa 0x41c08c88c10966) (w 0x2f0c2d388ca8a8f 0x7ec46485a1119a 0xe3418e4a0183aa 0x13944604ae99296)) (q (w 0x24dc57481190a8e 0x22041be86c50d92 0x30aa2a3cc351402 0x31145fd88cd0aae) (w 0x30d42a382e91356 0x177429f89d88a8f 0x41c08c88c10962 0x187c500854515d2))))) (q (q (q (q (w 0x17f430288d1100e 0x141a2eec6470bd6 0x24dc38485dd0972 0xdf436286c90d96) (w 0x12545b245dd984e 0x17744d585fd0c8e 0x151e44088c70a8e 0x16541d2855d0b99)) (q (w 0x310c4a745dd918e 0x23342cf85a11196 0x180c30288070bba 0x253e46386470c92) (w 0x1dbc0c880350115 0x168462188ca9787 0x201c2e588cd0b3e 0x2a5a615c6050c76))) (q (q (w 0x46461585e7083e 0x12e42728b651182 0x151c1968c27129e 0x6542874547918e) (w 0x151c4618c2b89de 0x234c3ed886716e6 0x311c3ed454780ca 0x14b44ec4b739096)) (q (w 0x6432c869903a6 0x264457482dd022a 0x78c50086c50522 0xcb461a8bf91836) (w 0x90c43388051132 0xbc436c806511a6 0x253a148c84b0f26 0x234c148894f984e)))) (q (q (q (w 0x1f6c36c8b7300ca 0xa4643380650f26 0x23044618a6b1265 0x276625c84e509de) (w 0x219c2a386d90522 0x19446987db1102 0x199c03b8c368523 0x334067803d0ca6)) (q (w 0x1a044a58a8f063a 0x201444c837f0d8a 0x1edc08488810666 0xa44425825b0fb6) (w 0x13045b7454790ce 0x309e2a885cc9837 0x287c2ca8517074a 0x30844654c31918e))) (q (q (w 0x306a610c59f0b42 0x10cc36288c112fe 0x23346228c3106fa 0x1794321841f1842) (w 0x306e44083330bce 0x30c62f585fd1871 0x306e44083331836 0x3084466859514e1)) (q (w 0x30c446385e50c86 0x22041998c1b1186 0x219c03288d30f6e 0x7ca2a3c2910a8e) (w 0x1dbc53d807b0a96 0xe54227859f0b4e 0x199c05a820d00ee 0x19ac38b86570d3e)))))) (q (q (q (q (q (w 0x88c32786590ca6 0xb5401e828d05a6 0x4dc09a80cd019e 0x19f4547831b063a) (w 0x1b1c36486811296 0x231444c837f0d8a 0x4241998243100a 0x1f6c440884b04b6)) (q (w 0x141c46140778972 0x1c245b788c109b2 0xdf436286cb12fe 0x107c61088cd188a) (w 0x220419985e70bca 0x14c120407b8972 0x95c5008137100e 0x1b143638ae90cfa))) (q (q (w 0x146c31d89ab06fa 0xccc03d85fd0c0a 0x1dc25c81091102 0x19446980ed0a8e) (w 0x219c14887b70fb6 0x424340845680a7 0x1dc3628bf880ef 0x1f6c3db87930666)) (q (w 0x219c14880531102 0x112c2fd40539096 0xcb432388d280ef 0x2d634b865680f7) (w 0x2fb429781e91849 0x23444d5861f12be 0x233c1498805118a 0x220419783311096)))) (q (q (q (w 0x167c53e88ca83e7 0x14fc10089c3100e 0x14440e785331192 0x45401e831e8447) (w 0xa3606680cf0356 0x88c5d082df05de 0x17ac2eb81f30c16 0x252c4f8893700f6)) (q (w 0x234c36286c91322 0xcc442588cf0526 0xb7a03dc881065e 0x27c42eb8223051a) (w 0x233c14989911296 0x233427d876e8447 0xa36461827304e2 0xa461378a7d1821))) (q (q (w 0x1c0c148828d100d 0x191c2f5860b0446 0x1ec1c089ab05de 0x96c46982431096) (w 0x22041978331065a 0x9cc5a4880680f7 0x168c2d488cd1196 0x6544c542238522)) (q (w 0x234c11188aa851b 0x18f42ad85c68447 0x17044a24291986a 0x252c1c6831885ab) (w 0x30ea1cac8cf0526 0xba44d5862d05aa 0x1b14381837d06fe 0x191c61a8a01072a))))) (q (q (q (q (w 0x23021cac8811096 0x41c08c841f0962 0x252c4f8831b0bb2 0x31042ee88068a37) (w 0xb5446682910c92 0xdfc4d5860b0c12 0x146c362870306fa 0x19446983950bd6)) (q (w 0x212c46782931102 0xa34461429190ce 0x19446988c70522 0x1cf40e6872c851b) (w 0x16fc131861f0e2a 0x231446889ab0702 0x16842cf8881100a 0x167c2d081cc8523))) (q (q (w 0x195c2ee8693119a 0x182c304880703c6 0x27c449b85d703e6 0x231436286c91322) (w 0x233c1498243100a 0x220419783311096 0x79461141f38bd6 0xa4c4af8bed003a)) (q (w 0x187a16ac32f0662 0xb544c8873d150e 0x23342c488cb0b4e 0x23444d582910702) (w 0x233c1498805118a 0x1924440832f1096 0xa4619686470bd6 0x167c46586e30919)))) (q (q (q (w 0x182440385dd119a 0x304c0f982910c16 0xa3419686470c92 0x234c1218867118e) (w 0x165424641f380ca 0x19411181f28523 0x23320f9c0530fb6 0x12344a285950b82)) (q (w 0x231c32184931186 0x232c2cf826a85ab 0x6ac2bd86a500c6 0xd6410e82310d1a) (w 0x144440288c50c92 0x9ae46382908357 0x168413187150399 0x6ac13588cd0b3e))) (q (q (w 0xb542f5860b0bae 0xbbc17580cd019e 0xdf41bf8a8f1356 0x234c1218805118a) (w 0x1aec398870900ca 0x1af4330894b0d8a 0x212c46782930636 0x22043db83330212)) (q (w 0x1f6c0f981ab90ce 0x88c3db41f380a6 0x1b144a5831b0212 0x1f6c440825b06fe) (w 0x25c41aa82a88447 0xc6c08c88c1129e 0x26ac1be86c51296 0x220403288d310ce))))))) (q (q (q (q (q (q (w 0x30842f142918516 0xaa413580ad119a 0x17f456d864706aa 0x194469828d0522) (w 0x26ac2fe82d4815b 0x1c24362837d06fe 0x42418d86bd1296 0x88c05687b70356)) (q (w 0x220403288d310ce 0x2b60f9828b0fb6 0x6ae15f82c30c8d 0x53c32681910771) (w 0x2840e382c30296 0xabc15580090152 0x64411f83b88447 0x2a4050814b029e))) (q (q (w 0x177c1518b750012 0x1edc11186470c92 0x7cc056832d0666 0x220403288d310ce) (w 0xa4c02988ce815b 0x14e42588670516 0x1b6412d8a2706f1 0x212c3c982f10fb6)) (q (w 0x2eba0f9c7db05ae 0x1a1a111c1090e96 0x230453384b10bd6 0x1abc08381190e5e) (w 0x233c03d8bed181e 0x1f6c36c88d316e6 0xcb4425879305e2 0x22040f983330f6e)))) (q (q (q (w 0xcb44a788d280f7 0x2b403d888103e6 0x1ee433806500a6 0x176420f8b43181d) (w 0x24cc46086470bd6 0x1acc35786610e5e 0xcb403d88cf17da 0x1e4c36c82f103e6)) (q (w 0x234c4258867015a 0x14c3ed888100ca 0x230c08c857280f7 0x1f6c27284ef1182) (w 0x4244fd40ad8972 0x33c01c864e83e7 0x89c32b8a8f019a 0x1af433f8661026e))) (q (q (w 0xdf417782eb0636 0x2014462889906fe 0x42425c88811096 0x1f6c05687b703e6) (w 0x2b61f586ca8073 0xfc18f898315c5 0x334067864f007a 0x26aa0f9c11902b2)) (q (w 0x9945e14227892a 0x231444c81f30cae 0xe04535825b100a 0x230446180ad044e) (w 0x1edc2728b6509de 0xe41988333065e 0x1f6c440884b118e 0xccc11140398972))))) (q (q (q (q (w 0x1e4c36c89d90f6e 0x219c029807b0072 0x220403288d31096 0x22043ed8abf0fb6) (w 0x14e22e81508073 0xe2032c5fd0c8d 0x252c516403986de 0xd8401c407b8d8a)) (q (w 0x20b42d888aa8073 0xe9201cc03903e7 0x88e2e589e307f6 0x1b92113c3fd0111) (w 0x74416c423f8b86 0x33413041d185ea 0x143c2768a5484c3 0x195c34981cc84cb))) (q (q (w 0xa362ca83a484d7 0x7342eb80770bb5 0x197434980778e72 0x145419042918cae) (w 0x7342f885d68547 0x191a155c7130372 0x180c32342d5935a 0x1de38a807685af)) (q (w 0x88a17ac6d90fb5 0x464589422388b2 0xdac01c4379897e 0xee61eb8c0c872b) (w 0x7ca1fec5151209 0x266c1bc4395872a 0x8e42be43798232 0x16643f8445d845e)))) (q (q (q (w 0x191228dc5cb0b9a 0x2d62299c2c7058a 0xf242a045478a2a 0x15ce5188b668a97) (w 0x1ada2cccabd0b95 0x67c28745c3854a 0x24542d488ba8bb3 0x17ee17987ac8bbb)) (q (w 0x238a31dca250535 0x21fa31ec925097e 0x18c4310464d80d2 0x1732329c73d06fa) (w 0x19e408d465d8aa6 0x1d43da411b8caa 0x19e603488ae8ccf 0xe2e1c5838f08d5))) (q (q (w 0x18ee0d480990c75 0x19fe06889a9158d 0x22fa1a1c68f0685 0x1240a7468780d2) (w 0x1a3625f8636829f 0x22da347c3410f69 0xb44e5469380ea 0x8d45eb4697939a)) (q (w 0x2eb402e46a5847a 0x1c5e2d888ae8d6f 0x167e2d4859f1171 0x1dea343c6870f01) (w 0x107620e876d082a 0x22d2396c0690ef9 0x150239cc5b10b5e 0x1d445e474b8aae)))))) (q (q (q (q (q (w 0x11641e784988edf 0x2e0c3e844998c5a 0x28245bc87888f27 0x282451d878c8f13) (w 0x1b6406587848fe3 0x16a43ce480588c6 0x2ea2416c791100f 0x1d43f542118422)) (q (w 0x219e0058bf49097 0x22ae55a84c114d5 0x28ca461c3a708c9 0x169445c48c59202) (w 0xbcc3b248c78b62 0x1d43f447658efe 0x23461f0857c9193 0x22d4469c285187d))) (q (q (w 0x30242d788c717ee 0x20643f749158b62 0xdde46b83769033 0x251626784cb0db5) (w 0x253e16f824b063d 0x1f4a4c5c15300cd 0x26a6432899b80ea 0x1f924cdc99b00b9)) (q (w 0x4443da49ab97d6 0x9345c449c3915a 0x18724ecc1190492 0x223a291c5230a3e) (w 0x34442649fb9536 0x16c04248c19182 0x282616187489403 0x2896495851513c9)))) (q (q (q (w 0x522513c0350109 0x200a05fc4df017e 0x245a519c1250246 0xa1432e4a0f941e) (w 0x2a1e01981049477 0x2a6e0be81850eb9 0x1f1a55ac2f30c45 0xbcc45e45fb8bf6)) (q (w 0xbcc3854abd9092 0x3438044c38986 0x1b9a571c00b000e 0x2ba60058007001a) (w 0x176a5b3c17d0f69 0x9025b9c293084a 0x12fc46e424180b2 0x8ec0a44b799232))) (q (q (w 0x5943d8435b86b6 0x2ea62ca86fa9707 0x8045e1c22f10cd 0x1f640b287b497af) (w 0x22b403a87dc97eb 0xd441a68bd0981f 0x5940b7875c869b 0x232646488b89823)) (q (w 0x2be2609c1e11421 0x114424b4c1b8e92 0x266e4cd8864892f 0x1d7a3e7c7cf0fdd) (w 0x2a3a56ccc1115b2 0x1a43f74c1182ca 0x5843dd4c218f02 0x1ae432f894e9847))))) (q (q (q (q (w 0x22aa4a7c6830d0a 0x60c44748ab82ca 0x5ac3c64c258f3e 0x60c3c24c3182e2) (w 0x2f4460d4c3582e2 0x1c4054c1b801a 0x1e0a405c00d0016 0x1e9a61bc16b02ca)) (q (w 0x5de61b878502ee 0x2ba253fc58914fd 0x23644054ae991fe 0x1ed426888be9017) (w 0x9ec1438ae8986f 0x5bc0c087849873 0x1d7c0b5875a9877 0x1d443f4c3b9876))) (q (q (w 0x65c13d83889887 0x311e1a588c4988b 0x31261a7834b1015 0x2b5a625c7490d29) (w 0x24cc6074c4d8b12 0xd3c6224c0f9352 0x313e1d0849c988b 0x12ca25ac34f0969)) (q (w 0x8642c04c5187ee 0x2c0038bd298a7 0xd461a886de97a7 0x297a36fca3510d1) (w 0xe22238c02b08e2 0x28ba52fc193096a 0x1a43bf4c558066 0x80429f4c57917a)))) (q (q (q (w 0x1ef45714c5983ae 0xf6c393853895c7 0x1ac45e4c5b8742 0x149c2fb406b8efe) (w 0x1dfe16888048bef 0x184a402c2811871 0x226c1bb4613838e 0x2aa60b28aa886ef)) (q (w 0x88a28dc1c90a35 0x9fc28d422392ea 0x2aee0be8aba8a37 0x219a61cc6ab18b5) (w 0x14343074c5b8466 0x31760e589ad0c8e 0x1eba24dcaff0935 0x1d7262fc869098e))) (q (q (w 0x2a4c3c24c6182ce 0x1fbc0af87c89527 0x1fa40af87c298c7 0x319e1a5838898cb) (w 0x3186549815f18c1 0x2c00681ad1209 0x44446d41ad800e 0x13642874c698f7e)) (q (w 0x242c2d688b898d7 0x169c488490b9252 0x16b445749299232 0x16b445f4c6d91d6) (w 0x1a42d6877698df 0x1dcc61187de98e3 0x169c4384ad995b2 0x169c46e4c2390e6)))))))) (q (q (q (q (q (q (q (w 0xdac02e4c7391b6 0x3196632879e98eb 0x1dda63bc15f0f75 0x12fc46d477780d2) (w 0x31ee034877a98f3 0x25fc18d8b1516dd 0x1a43f54c7d9296 0x2a7e19d8a9e98ff)) (q (w 0x22d2579c4c715e5 0x31bc4884c818b52 0x14a43a485e49223 0xd461a8864517a2) (w 0x2a4c3d381730ebd 0x16844384a9398c2 0x19e43b94c6190ea 0x31be03487668cf3))) (q (q (w 0x5bc27d4c8390ca 0x3216140838889f7 0x321e48e85a1121d 0x1f52644c1af16d1) (w 0x1da2645cc31186a 0x50c04341818302 0x12e420741438116 0x103e25b84b3083e)) (q (w 0x4120c0c1810f19 0x1f52646c0b90322 0x24dc5754b839706 0x2bae38687070d9a) (w 0x142c2e085bd1611 0x5c43d34aeb95d6 0x1f62584cb8302fa 0x12c25c1c87f02e2)))) (q (q (q (w 0x5c43f24c8f89ca 0x5c436147e59116 0x2ffc02e46c38ffe 0x207e40f83a49923) (w 0xdac649c73900b9 0x286c1188612992b 0x286c4174c97989a 0x6cc0d781bf0362)) (q (w 0x286c1188c4c9933 0x5562f681549937 0x2192320c6410b95 0x242264ec8710b5a) (w 0xcec0aa49099902 0x169c2d688b69903 0xdbc02e49099212 0x2a405585e8993f))) (q (q (w 0x6140c1875a8157 0x328e0b88bb29943 0x13d2652c17d0e01 0x5ec3b44ca794c2) (w 0x22220bdca9b0f62 0xde254dc7e302e2 0x245a654c6b9066a 0x243a655c90f0b4e)) (q (w 0x5a43c84cad8b5e 0xe6c2c78b04995f 0xa9421e85e8960b 0x32c61ee84ac854b) (w 0x32ce23b847d103d 0x15862b085271605 0x1712581c47f1965 0x29da659c5270a52))))) (q (q (q (q (w 0xd8402e4cb19962 0x28b265bc067196b 0x30c59149ef93de 0xbd63bf82f49647) (w 0x2c3a3bfc94917d9 0x5e43ad49498b2a 0x293c21c8a449973 0x291623b899f15ba)) (q (w 0x32ee1d0843314ed 0x32f60ba817f0eb9 0x322265cccb90f05 0x17b44f941bd837a) (w 0x6f265fc3411913 0x4ac5be41bd8366 0x22c11b806096fb 0x153c4124237810a))) (q (q (w 0x14fc0fa83fe9983 0x32ea661cc030a9e 0x32f465c4cc59486 0x21942d488729973) (w 0x1fc63f88844997b 0x331e44685a910fd 0x33262cf85a31225 0x1a4e5c4820b0d25)) (q (w 0x1d760b681630eb9 0x1f7a5c4c1190945 0x23de61d879711ee 0x22325c1cb83115d) (w 0x220a61dc8ed02e2 0x6143b64ccb82e2 0x1f72666c8af10fe 0x30ec3f34ccb9996)))) (q (q (q (w 0x334603a805c999f 0x1b1c4bf874f0ad5 0x270c50689630d8a 0x22f43c884e905f6) (w 0x11fc240847d066a 0x22fc45988ad10fe 0x283625c88af116e 0x1a402e82790ed1)) (q (w 0x26243d887d513da 0xccc1bf49ed84b6 0x198c4f687c9112a 0x18a415c86fd0d9a) (w 0x9e43b842b984b6 0x3004349806900ba 0x96c3ee88e51106 0x17413c87788ee3))) (q (q (w 0x2464446869300d2 0x1dc431482b90fce 0x32cc11184e904b6 0x1ed215cc4b908fa) (w 0x11f4274879102ea 0x22bc459887f0902 0xf5c3148c0c8d27 0x1f740b187b88ee3)) (q (w 0x1dc64e7877113db 0x1ec43c6815f0fa9 0x1dc6105877099a7 0x1dc43f381630f81) (w 0x2a4c13c805d19a6 0x11f4659822309d2 0x1723b8c4b90902 0x88c60682790416)))))) (q (q (q (q (q (w 0x1f7c2bf83350232 0x2354476888517fa 0x1a4c25c877111ea 0x1dc60b487828417) (w 0x22b443f8b831071 0x1725fec501117e 0x335e1b78cd59812 0x14541fd8a6109f9)) (q (w 0x276463a4a61888e 0x336e1b08cd499b3 0x24ba66ec36119a1 0x256a497cbf9018e) (w 0x16b446d495b8a4a 0x337e2d8805c91b7 0x33861cd839d09e9 0x32843cb817f0ee5))) (q (q (w 0x338e1b789d49943 0x22b2672c36f19bd 0x258a673c8dd0b52 0x2af46548ce98d8e) (w 0x332c46a4ceb915e 0x32a41798ce89997 0x16a44768857122e 0x302402e836b19d6)) (q (w 0x14541fd8ca699d3 0x16b44454ca7888e 0x236c4564ceb90fe 0x46459f8b8891b7) (w 0x33be2d48c3a99db 0x1a5c6638ce91706 0x33c61fd8a4c99d3 0x33763ef8cdd115d)))) (q (q (q (w 0x11761fa845d1029 0x32d240ac35f0551 0x33d66538cf38e72 0x33de45f85a91231) (w 0x31d267cc36d1091 0x332445b4cfb80ea 0x1494417459f8b3e 0x168c4564cc98396)) (q (w 0x1ae41bc4cfd91be 0x247c2d188be86f3 0x34062d1891e99ff 0x3394349c6931419) (w 0xae2506c50114c2 0x167c28086930416 0x14f2105ca61141a 0x149429389db08da))) (q (q (w 0x2932105c20b1796 0x1dc215cc47d08fe 0xae4485469382c6 0x116427e83a307f6) (w 0x256c47d420b8416 0x2f2c27688b30b52 0x2984604420b8416 0xae6105836100ba)) (q (w 0x332427ec43d1029 0x242a3b8c1cb13b6 0xae41fd8815949a 0x82c3b88bcb149e) (w 0x82e18b847f08fa 0x88c12d8cd717f9 0x82c65388af0b3e 0x16c464f8ce88573))))) (q (q (q (q (w 0x339c15c820b194e 0x167a15cc20b194e 0xe8c65382b90b36 0xae6105845909ea) (w 0x1dc61fd83a31029 0x1f645c18ca91549 0x28362d1891c902b 0x116427a8ce10ee1)) (q (w 0x21fa552c2b90416 0x205645788ad102a 0x33e25fec2b91211 0x1c343668ad105e2) (w 0x1e4419a81830a0e 0x172568c8af10fe 0x15f41118ca984a6 0x2b44664c90b0b62))) (q (q (w 0x2a945fe84b9090e 0x13d41fd83f50572 0x2052552c4590416 0xae45fe8aa51992) (w 0x13d41fa83fb0972 0x337215cc4590416 0x336c15c481586c6 0x2b461b08cde954b)) (q (w 0x82c15c8cf51549 0x33dc65389108573 0x1db2105c2b90416 0xae643f87d902da) (w 0x22143dd81630fbd 0x16a44764aa59612 0x9e46134bfd915e 0x33761b78c929993)))) (q (q (q (w 0x14541fd899d09ed 0x168c4774ce9888e 0x2bf61cd8afc99eb 0x242a3b8c77109ed) (w 0x2a3a681cb6509a6 0x2212682c333165e 0x17920c0cca10302 0x72c29289db09fa)) (q (w 0x14ac1d244fd931a 0x13f627384eb09fa 0x72c0e2852b06a1 0x3286463805c86a3) (w 0x2632683c6290635 0x10843da4d0988fa 0x25fc2528cc70816 0x2a945fe85070e06))) (q (q (w 0xbcc5874d0b8c52 0x342c4718883109a 0x96c552881f088e 0x12e41b7836b0446) (w 0xfec57e8317131e 0x21fa40fc45909ee 0x33a46784b6796ce 0x1746048d0b95fa)) (q (w 0x263c68484f7103e 0x207e1058459062e 0x343645985a911f5 0x88c2a0825500b9) (w 0xf3c1e489091812 0x207c1058d0d16ca 0x343e4ad8b0c9a1b 0x82c40f84f31a1a))))))) (q (q (q (q (q (q (w 0x263e4c78d08903f 0x167a4abc957111d 0x33a44854d0d903e 0x82c4c7881f1a1a) (w 0x168c457498f862e 0x1bfc4854d1191de 0x23fa24ec49d1a27 0x250447fc8b30b46)) (q (w 0x207c22c8d0d093a 0x82c4c784f309de 0x207e3c48380893b 0x13f24c7ccdb0939) (w 0x13cc68544fd88fa 0x22bc4748cf5161a 0x82c24e898f09fa 0x168c3e144fd862e))) (q (q (w 0x33a457e87709a1b 0x13f428084590416 0x344c5b244fd931e 0x13cc1a98d0f06a2) (w 0x1274105898f09fa 0xd6411a822286a3 0x1bec28b8695057e 0x82c2fe8b99062e)) (q (w 0x11fc22c84f707f6 0x1054612449d86a2 0x13f6283850516ce 0x18a46838b150945) (w 0x1c0c4bf870d0cc6 0x127624e859e8a2f 0x167a34ac11118f9 0xd44105849d0602)))) (q (q (q (w 0x222439286fc893b 0xf5c19683530942 0x1e644d9841f05d2 0x22cc4ed89e111f6) (w 0x12745b288e911b2 0x121c23f820b0972 0x1af21ebc3510906 0xafc18e85e7057a)) (q (w 0x15f44f585590412 0xcb42fe896b0ab6 0x15241e342bd8222 0x3bc36d84130756) (w 0x23bc1bf837d04c6 0x4d405880b3057a 0x5d463e86c50cf6 0x1eec47588850222))) (q (q (w 0x227440688af0f2e 0x121c2fe847f11ce 0x2cfc5b740b1865a 0x5744bc87b10222) (w 0x94c10d804d02b6 0x107c0178ced0266 0x2f4410482bf0bce 0x15e42be89eb04b6)) (q (w 0xc5c4b58c2d0ab6 0x1ed2017c32d0bfa 0x25e2059c9c318fa 0x1ec43e1825d0306) (w 0xdbc02e86950f06 0xbc27e87030a2e 0xcb424385fd0162 0x2cc34a8d0c805f))))) (q (q (q (q (w 0xd8c0bb85068163 0xc0440a80b10e06 0x121c2fe847f005e 0xfec1fa88db065a) (w 0x33a427b8b9907d2 0x17f423f84590972 0xbe1eb83510416 0xbc279895b16c9)) (q (w 0x82c1a8848307ae 0xd9c6048742805f 0xbc5e484f9197a 0x1e140ba87a68163) (w 0x22fa059ccd30d26 0x33c452740ef8d1e 0x2c4530890b12ba 0x13e423f8bc909f2))) (q (q (w 0x4d60178cbc8163 0xa143fd420b86ce 0x82c66a42bd84fe 0xd460ea874a8417) (w 0xeae1d981dd0a85 0xd8402e83631351 0xf5e4378bca878f 0x2c41eb8ca71939)) (q (w 0x21d21ebc02f0416 0xfd410a44138b46 0x256c5e5421587f6 0x2c605884ed0416) (w 0x12761b6836b1335 0x13d41eb82151925 0x82c0588ca708b2 0xbc4378d090163)))) (q (q (q (w 0x21bc68584128417 0x2f7c01780b110ca 0x104a105c1350416 0x21bc5b288650806) (w 0x340a10ac0b1005e 0x82c10a80b110de 0x3272105c02f026a 0xbc09a820b0546)) (q (w 0xd9c66a41358162 0x1bfc1d2420b826a 0x26742758529042b 0x2c428a8ce9088e) (w 0x1e9c0bc875e87af 0x13b62d188588827 0xf5c09a83671925 0x2d9c45743d78416))) (q (q (w 0x17437f873889eb 0x26cc5b2820b06ce 0x2c41eb81350692 0x23cc0b887ec8163) (w 0xda41b386b6826b 0xd265e88c4a8417 0xbe017849d0161 0xbe01783650161)) (q (w 0x22f2058c75d0825 0x16a448b43d79472 0x28543a84413917a 0x285457644f995e6) (w 0x101c28444fd8636 0x12944bf87030a2f 0x2bbc16e45498816 0x19ee36686b50702)))))) (q (q (q (q (q (w 0x70c2ad83110c2d 0x267c55743118602 0x1b6417a87d08d1f 0x1a4e13b805c85eb) (w 0x1364408852514a9 0x11fc2fe84e709d6 0x1a565a786f289cf 0xe235bc98316dd)) (q (w 0x1540a446d986be 0x1c961b3805c8db7 0x22423a5c3611121 0xdb442d475d86c6) (w 0x112404d86d08ee3 0x113404786d08137 0x154c1818206889b 0x8e4541420783ae))) (q (q (w 0x23c0ac42398df6 0x212047c0c501e2 0x16c445d40c58282 0xc0e2d2891a8283) (w 0x2d92368c0f70109 0x50441e4783944e 0x1fac406c36f0283 0x2312459c17110df)) (q (w 0xd3c1a5813f145e 0x1d76459875c827f 0x20c62282811189 0x3de07b80f9017a) (w 0x3e644882870605 0x20c01980fb14bd 0x1543a5883d01f2 0x1df43d088911202)))) (q (q (q (w 0x3ee18488c481f3 0x2432181c5a31175 0x1d845ae85410b42 0xa1c140891b118a) (w 0x1d2e3e2805b00b2 0xe2407dc30f01f5 0x4fc04280590e96 0x1b8401480230056)) (q (w 0x1e8444880a301f2 0x22a011c7c50efa 0xd2c462802b8066 0x3e602c80fb0712) (w 0x4fe14383031235 0x231207cc7c501f2 0xd3c1a586e198aa 0x1f1407c80f7028e))) (q (q (w 0x5943d0877d0046 0x1d743f5816b02de 0x8e459889102ba 0x31140a380ff0119) (w 0x3de13d8059069e 0x3e607b80bd0dc1 0x4140a38033188d 0x3e607b80fb01f2)) (q (w 0x2f40a28c851189 0x319c46240ff81f6 0x3fc082803300fe 0x1f1407b80fb01f2) (w 0x1fac0b781650efa 0x22cc448815d06c6 0x9ec56940f78046 0x4f454388c481f3))))) (q (q (q (q (w 0xe2207fc0fb0696 0x3e407d80ff027e 0x5bc0b2877d0f8a 0x8c459889102ba) (w 0xd8c3f5402381ee 0x22cc448802301ef 0x1e840b580f68047 0x8e45988910046)) (q (w 0x20f207bc2230a1d 0x246c1b080f98b4a 0x9dc185883c81f7 0x5742878223050e) (w 0x3ee07d802311e2 0x240407fc4911319 0x13a209ec02311e2 0x24040bc87c50922))) (q (q (w 0x3ec448802311e2 0xdbc07c413f8efa 0x19b43e281630fd6 0x224401188f11202) (w 0x1dc207cc13f01f6 0x1fac249892105e6 0x23c433687c502c6 0x3ec44889010046)) (q (w 0x2d34311430b827e 0x96c1bd86c9126e 0x24841fd830b0b96 0x1f142498a710682) (w 0x4fc07c891b0cda 0x23c4480813d1246 0x3e607d88910046 0x3e4011850f11e1)))) (q (q (q (w 0x5a4437402382ba 0x3ec44880230f42 0x15408f81488047 0x3ee419831481f3) (w 0x1e3209ec1c30ac5 0x37c3ff413f82ce 0x42433f430b81c6 0x1bc423246e18526)) (q (w 0x1d76593846a8e97 0x1fb23b0c9ef1739 0x1bdc25341338266 0x1dc61fa83e28def) (w 0x2112437c29310e9 0x1fc2459c78d0196 0x12e425047898f12 0x2316275850c8fe3))) (q (q (w 0xb7a46ccbe70dd9 0x1c444c648e78526 0x165c5d248fb89b2 0x25762cb8a5c92b7) (w 0x286c22e82310c91 0x5a44cc49838b2e 0x5a4497498f818e 0x266655e887e925f)) (q (w 0x8324cdc0c908cd 0x1141f683d90bc2 0xc6c5c484a70442 0x1ccc3318af1063e) (w 0x11608c85db0e6a 0x1ed2110c4c71625 0x42c22b43d982c6 0x115e018808a87db))))))))) (q (q (q (q (q (q (q (q (w 0x2afc1ca83690fb5 0x22041ae86d88bc3 0x12fc28345e18bc2 0x220612387248db3) (w 0xb7201cc3670071 0xe40f9499d849e 0x7ce16282ca8073 0x2cea07fc0ff0bb1)) (q (w 0x65435042cb83de 0x96c2a2893a8d43 0xa3249dc5cb0b8a 0x7f422885c713c6) (w 0x17f42ad8bfb0bce 0xa3636986a883fb 0x156e31c85670949 0x109437c86ef0629))) (q (q (w 0x1b1439e8a8c8acf 0x1b4e2f689868b8f 0x4c11282bb13fd 0xe0404780f103da) (w 0x11f452241ed81ea 0x261e0b187a88577 0x1b9a0f6c1ed06f9 0x3032070c0e101ca)) (q (w 0x27b444140e5866a 0x11a446087dc9353 0xbcc430446588ca 0x46443a49c390f2) (w 0x30c444249db91be 0x1d3c367831893c3 0x301c1f646cf8d72 0x27ae4c28a9e87db)))) (q (q (q (w 0x11a24f6c293175e 0x27be065897d92fa 0x27fe5f6899712c5 0xd8450ac5a500b9) (w 0x212e672884a945f 0x1f1447083db1589 0x2aec08381190bba 0x23c43d082f1125e)) (q (w 0x11fc243848308f2 0x216c67287eb1202 0xd84448833506d6 0x11a251cc84b107a) (w 0x344522c9a5081a 0x246a52ec7eb10b6 0x23c428584151506 0x2fe412d87a10926))) (q (q (w 0x297436287031312 0x28e446785ad121a 0xdac448885b066a 0x1fac425883d06c2) (w 0x15ea41ec02319ca 0x24822bdc6490462 0x216c41ec2f3107a 0x2962478c92306d6)) (q (w 0x1bec5a549218b12 0x240449083a507ea 0x286c28c85890afa 0x30b42a884c49243) (w 0x1464490858916b6 0x94c61644c59436 0x34423544c5898a 0x2a442a188cf074e))))) (q (q (q (q (w 0x12c42bb83db083e 0x23843e286d5158a 0x41c08c8109121a 0x252c4d2831d0b5a) (w 0x22ec40687eb1202 0x20f44b145778412 0x15da011c0230d8a 0xdac42d821704ae)) (q (w 0x1f164068c7e8aef 0x233c06389410f41 0xe840e78b9f05ba 0x1df413c859904b2) (w 0x24042bb88f10f8a 0xdac42d880d0fd6 0x26442628923066a 0x332439642599176))) (q (q (w 0x8c2d6890d04b2 0xdac42d84c51246 0x22ec48d880d0fd6 0x22ec40687eb19a2) (w 0x8e43b83030bba 0x22ec1b0884b00b9 0x25aa011c0231122 0x250212ccc2d0402)) (q (w 0xf4452543038736 0x4ec06244c5820a 0x18b43048a56818b 0x2360ce808c8277) (w 0x1f7c2bbc16913c1 0x1a322cccc8b0f2e 0xb022eec37f0d62 0x20643ef42c1840a)))) (q (q (q (w 0x22b412e85dc8c13 0x22e445f88af10fe 0x1a3654d88e88bbb 0x106620e841911dd) (w 0x30ba20ec64d0ed1 0x11a2326c2ff0c02 0x2a40d746b18196 0x1df64f58a8e8e5b)) (q (w 0xe923d0ccaf0fb1 0x14a462d47c593c6 0x180c21985e68a53 0x20666478aa4901b) (w 0x20f6140830f0711 0x1ec43ea81610ed1 0x3b42bb40b18162 0x6760ce883c8aef))) (q (q (w 0x81a286c4e10a19 0x61c07c4207850a 0xe8e1d18b0481f3 0x303a41eccb31499) (w 0x26dc61c484b82a6 0x69e0d3876290b7 0x27ba165c51f0595 0x1654324451f85ee)) (q (w 0x26e1c7809a8ec7 0x1b42231c46308c9 0x6443c144658322 0xc0e1cf83028da3) (w 0x7f215dc47f0575 0xc2400341c5838a 0xec08d41fd861e 0xd1c1a28bd08237)))))) (q (q (q (q (q (w 0x21de51087d08f07 0x1f743f684250cc9 0x224603a8b828ccb 0x22ee0bb8c770f2d) (w 0x1d22467c10b0a91 0xd8461d41ab8356 0x4641b3887291c3 0x1742d48ce70a92)) (q (w 0x31045bc48f18b62 0x17413788e111e2 0x2ff42d4859f0b62 0x23c62ce8af491c3) (w 0x162c2e58bd70b89 0xd6c0a54901864a 0x177603a85dc86b7 0x1f64456811910c9))) (q (q (w 0x246e605821a921b 0xa9e21e82a70bd1 0x2a92159c2b30c75 0x224a490c15d029a) (w 0x270c4214135826a 0x223c179891c9387 0x24044f349e190b2 0x116e22d861893d7)) (q (w 0x196032823d15b5 0x323211ec2f312c5 0x12fc45f461981aa 0x2be06a80ae9443) (w 0x273c3d7834110f5 0x28e6302881a939f 0x243a510ca211159 0x12da487c8bd0b5a)))) (q (q (q (w 0x1602221c4b30886 0x20f225bc5790a52 0x4a43ff458188fa 0xa4c4914a4b8256) (w 0x248e18e831f066a 0x1dca526c45916a9 0x5ec3dd888502f2 0x223c20a887e82f3)) (q (w 0xffe13983fe82f7 0x12dc20ac6010861 0x142c2088c168863 0x87c0d344118a0e) (w 0x10618d83190082 0x1d8e5b287630749 0x1dce13682711761 0x293a52bc3610b31))) (q (q (w 0x2cc53c4a59960e 0x293252ec7d50f4e 0x169463a4a5f8a9e 0x1f8c52f842294c3) (w 0x1e1417d8a5c8847 0xa3414b42fb8faa 0x175404c856d039a 0x199436984a30942)) (q (w 0x2663f687dd084a 0xbe404c84810fb5 0x27c44bf82d10a5a 0xd043f68aed0e9a) (w 0x1fa204cc35f0faa 0x151412d85bf0b9a 0xbec04c861f06f6 0x1d5c3a986cd126e))))) (q (q (q (q (w 0x1f541a08a0315da 0x1fb43f787a706be 0xa362d5805c8133 0x2643f58be906d6) (w 0x290c4c684e90846 0x273204cc4b90fc6 0xa4c27c402d805a 0x1f4c1b3871a852f)) (q (w 0x1e9c04c87d1052e 0x1fac52187dd09d2 0x26d40168a5f0fda 0xb63f1898d0fde) (w 0x272a04cc4251531 0xd9c611402d805a 0xbee2d6879085f3 0x13642758d0f1211))) (q (q (w 0x108e37a84a486f7 0xe221bdc37b1215 0x286448b44a18612 0x24ea251c88d10ae) (w 0x16a43e044f985e6 0x42c31487ae8adb 0x562085cc0110d2 0x165c51845bf9656)) (q (w 0x15b62b687b48ccb 0x1b4e3da833310fd 0x1bd63ca82f11105 0x30fa3edc5a917e5) (w 0x58c3e147eb84e6 0x20fc5274a198fd2 0x1e863d0887e94bb 0x109459689c116dd)))) (q (q (q (w 0x28fe51f802e9383 0x2aa2bdc5910af5 0x282c4c34a798a2a 0x13c416b4a0b8666) (w 0x2a1e0ba87ba85af 0x2182546c50d1619 0x1a244998a9f86ce 0x142c2de8622955f)) (q (w 0x1e24557870d0e8e 0x2af62d2805d1126 0x188c55e89fb1129 0x2abc38687470db2) (w 0x14042bb87891126 0x27ee3c68845018e 0xb745f680190235 0x19dc35a8159011e))) (q (q (w 0x2e9c31087470d12 0x21f44b588950bda 0x31c28085770ffa 0x1ad45f68a9e811f) (w 0x23c0bd411b818e 0x1d1c28586230a8a 0x224c4fd811b0e1a 0x14042bb8789108a)) (q (w 0x16f4447408f8f1a 0x17b42a2889512d6 0x46e3a386bf0c46 0x1b40bdc3c30899) (w 0x3d407882dd0032 0x1a2433b86b502b2 0x142c28383f10236 0x15dc3fe887d110e))))))) (q (q (q (q (q (q (w 0x267208dc0c70a02 0x17408d870d0d6a 0x224c3c680c7011e 0x290a047c789108a) (w 0x2ae44f3411b8922 0x5b43f445778b12 0x4fa2dec88f0ef6 0x4fe44487690d42)) (q (w 0x5b43ad87750d41 0x2c42bf813f02d2 0x10942b38b88827f 0x1ff62f68b9c8eeb) (w 0x56a10ac3f30429 0xb240a6488781ae 0x30600480550182 0x5363ce85a70f35))) (q (q (w 0x24ca0d5c99f0355 0x1ef2164c963125a 0x120405945a782c6 0x169c3f1492d954a) (w 0x1b3432945a79112 0x1ed2329c6f3134a 0x1704328499d8b46 0x283c1dc45bb8b76)) (q (w 0x2dd21dcc879122e 0x294a2e0cb8f08e6 0x2e42328cbd317a2 0xd3c006499f830e) (w 0x29423a49e78696 0x189c2f185e70a6e 0x12e45a4863c8a6f 0x8e1b3802293f7)))) (q (q (q (w 0x283e2488a430a1d 0x135e28784d714a9 0x294e1a385970c91 0xb72011c0230281) (w 0x10144d1414185ee 0x2abe1008b24953f 0x2ae61cd85951079 0x209e1af836b104d)) (q (w 0x1e7a55ec1110f61 0x2b4e3c88abf8b46 0x1e2a577c83f1059 0x9dc3c6833506ce) (w 0x172c3c885b100ba 0x1cfc3a786330b06 0x293c57785450c3a 0x1e6a13bcad30f32))) (q (q (w 0x162c2c04aef8b42 0x293c23f8aef0f3e 0x16c43a145818f32 0x1d0e2c589bd04a6) (w 0xd941c2881f0f19 0x1e3240fc15d04b6 0x1e2c4c485b10d26 0x18743a386cd103e)) (q (w 0x8c56e87a50bda 0x11f4287815d0e86 0x15143c8847f0f46 0x162c2e5825b107e) (w 0x16043cc8477149e 0x1d3c13b8aec8b03 0x8c2f6861d0e7e 0x263452187a5005e))))) (q (q (q (q (w 0x20fc2a285810972 0x1e8c3cc8a4f08fa 0x9de3c88abf08fe 0x8c2f584390915) (w 0x1e4413b88068917 0xbee17d879a84ef 0xdbc3c385b10f21 0x1a4e5db80228b03)) (q (w 0x12fc072473f874e 0x12ec25e89b081cb 0x30606080f88e87 0x30d207cc3210045) (w 0x2e82190c7970b02 0x8a122c293048a 0xde401145819716 0x1e1e1b187e686f3))) (q (q (w 0x9da295c52b1411 0x13642584807818e 0x17a62f48022903f 0x8a504ccc50045) (w 0x145456b4447888e 0x25bc0114abf86ba 0x2b760178ada92df 0xe1a2a5c5550a95)) (q (w 0x9e407b4807900e 0x26e444789d515df 0x2bce55280b102ba 0x17621ecc3d910fd) (w 0xb624880b1005a 0x2862248c0b3154a 0x12444dd8163133a 0x9e4333805c95fb)))) (q (q (q (w 0x176453883fb0b96 0x2cc2d3849102c6 0x2bcc0588aa515fa 0x344522870287f7) (w 0x26fc3a7855a8923 0x22b44ec88648ab7 0x1722d3c075117e 0xc843c643ff87fe)) (q (w 0x1ffc0c2800e8ccf 0x9c46518772937f 0x27b43da426d84da 0x22fc3c8884910ca) (w 0x5a43ad42718fb2 0x5b43c2475b8ebe 0x28f20b6c75b02fe 0x181c53a417f8232))) (q (q (w 0xbac020460796a2 0x2a12020c1eb0526 0x3243adc40d080e 0x1dce4de80228ebf) (w 0x1fa220ac5150829 0x28843a049bd86c6 0x8a4f6c3d713b3 0xa7401144398872)) (q (w 0xa7e14f8022853b 0x8a150c2a10045 0x181401146018c02 0x17962f280228c0b) (w 0x8a2f1c5e30045 0x145401145e78bce 0x18562e886148a2b 0x8a289c5d10a25)))))) (q (q (q (q (q (w 0x174422245df8bbe 0x17f62fe8022888b 0x8a301c6030045 0x10dc01144338866) (w 0x10fe21f8022886f 0xaba21ec43d0045 0x174428c42af8ba2 0x1fce2e887f28a33)) (q (w 0x8a51eca630045 0x2b6c011451d8a3a 0x298e57d8022948b 0x2d2a542cb510045) (w 0x100c0114adb8ba2 0x24fe49f80228807 0x8a55bcab70045 0x2c8401145ff8bfe))) (q (q (w 0xf962e883e495f7 0x14e206ec0dd0045 0x204401145398ba2 0x1c462e887109023) (w 0x8a34dc5d10d35 0x3cc011495192a2 0xfce1f9802281e7 0x8a4b8c9710045)) (q (w 0x9c0114afd971a 0x1fde3fb8022804f 0x8a237c5d108dd 0x1744255485390a6) (w 0x1bfe37f80228957 0x8a3acc7590045 0x24d4011482f905e 0x184e2e88612926b)))) (q (q (q (w 0x8a582c5d117a9 0x2fec0114b13978e 0x2c865ba8022962b 0x8a592cbf10045) (w 0x17dc01148319062 0x2c4658880228bef 0x8a572cae50045 0x2d6401145478a8e)) (q (w 0x2b3e5678022964f 0x8a57ccaf90045 0x2dec01142a38546 0x2cee61e80229657) (w 0x8a34bc6970045 0x29d40114a25944a 0x2cfe2e88c5c94eb 0x8a42dc5d110b5))) (q (q (w 0x170c01142a5854a 0x2d2e2e88c968b87 0x8a286c5d10a19 0x2ac0114b4d9932) (w 0xbe01780228157 0xf5a5a7ccbb0045 0x174418843d78ba2 0x23162e888c48623)) (q (w 0x8a5a8cc1b0045 0x1a3c01144e789ce 0x23ee2e888fa8d1f 0x8a0e2c1c50045) (w 0x19340114b559772 0x18462e886108c9b 0x8a30bc5d10c2d 0x174458f42218442))))) (q (q (q (q (w 0x20364068022963f 0x8a221c5d10885 0xd24011406580ca 0x28fe51f80228693) (w 0x248a51cca390045 0xa9c01149238ba2 0x10c62188022854f 0x8a16bc2d70045)) (q (w 0x8540114a7994f2 0x17062e08022842b 0x8a546c5d11519 0xff401145378a6e) (w 0x2d66619802287fb 0x8a5a2cb450045 0x2b740114abf957e 0x181e303802295bb))) (q (q (w 0x27b2011c4150045 0x1d943b444158ba2 0x46e08d85d88ba3 0x32fa2ecc95710e9) (w 0x15ac18e476585e6 0x15ae08884c70676 0x2fb235bc6b70ea1 0x32f43a8c6c51322)) (q (w 0x53e026814e93db 0x192432385950c1d 0x60c19041cb8396 0x183e2d188648643) (w 0x5943f34b5d90ea 0xe6c6274b678f82 0x296e52d853896df 0x2dd61d083db0a71)))) (q (q (q (w 0xe841ed84e10a71 0x20e0a280828a73 0x143a0a2c05b14e1 0x21625bdcbcb0336) (w 0x15b22d0c8550b42 0x19022b6cce70982 0x1960328b13046a 0x2b9c4cc84170ba1)) (q (w 0x1bac49d44178e82 0x17142a28417110a 0x19142f5806b082f 0x9bc11a817900ba) (w 0xb442e5827f04fa 0x136427284b90b2e 0x5e6146888c80d7 0x1942cb806b16d5))) (q (q (w 0x2e944d6406b8b2e 0x24222e8c5970392 0x1a9411885191436 0x174403585970c92) (w 0x17465ec86128463 0x13d2118c06b0462 0xd5c30944f58b62 0x33341378cde8c27)) (q (w 0x172a320cc4104fa 0x2e262cb8ae784fa 0x1906320827f1881 0x24225c5c4eb0749) (w 0x19045c584d30cca 0x72432486450c06 0x165c51b85d10b2e 0x19040ae882a946f)))))))) (q (q (q (q (q (q (q (w 0x2d92320c1c9146e 0x20ae4ae81c912b6 0x184a4adcb5b16bd 0x2ef464846139056) (w 0x2d6c518876296b7 0xd5c30982d70392 0x13e44454b5b8b2e 0x1dcc65687730b5e)) (q (w 0x30b41378bc300ba 0x7240e081c716b6 0x19142f5882b0c82 0x2b9c2cb83570c26) (w 0x22ac3e944f98b2e 0xe43d7886910d6 0xccc03d461385a2 0x223443981110f52))) (q (q (w 0x188a415c8dd0f82 0x9bc14648ab8a8a 0x2efc5ff872491bb 0x2f3417c487190e2) (w 0x146443885af00ba 0x16bc585805c85f3 0x28141bf48718b2e 0x28b44a58a058d8a)) (q (w 0x31a43df888b0666 0x13e4320859710e2 0xbe617c82311712 0x1bea438cabd1105) (w 0x444471488b8b2e 0x2af657b861e8223 0x2b9e4cc88bd10fe 0xbe617c888b0ba1)))) (q (q (q (w 0x1f1a2e8c2f31579 0xee2088c5d10222 0xc5c5738bc5082e 0x19042e2854500ba) (w 0x12e45c4826f04fe 0x13dc17c8b1308ba 0x1924118864508be 0x13e42cb8c41046a)) (q (w 0x44443843b985a2 0x19042e285450772 0x8c417c8b131712 0x165c620823509f2) (w 0x8d458085d08223 0x165c529864910f2 0x237458042358c82 0xee643c88730ba2))) (q (q (w 0x151414685d1122d 0x165c1dc83670b8a 0x123a1dcc1110c82 0x117427b860317b2) (w 0x13e411882350772 0x5e211ac11105f2 0x191422f84f708ba 0x21841a3864906ce)) (q (w 0x13e41188597046a 0x165c03281111712 0x17ac58c406585f2 0x4461bd806580ca) (w 0x4440e486651319 0x1962cb8b6b00ca 0x19244c68a3106f5 0x165c032832d0392))))) (q (q (q (q (w 0x2e241468a068223 0x13dc2e5826f08ba 0x8c4088864508be 0xcb458984f90c92) (w 0x5e617c859700ca 0x27a41468741122d 0x172c13781790972 0x117c08884f708ba)) (q (w 0x19243228b130bd6 0x13e417c8065065a 0x1962cb82310c82 0x1a2c19c85850c71) (w 0x841d686dd0d22 0xb62088c1e9077a 0x24220bcc2db183a 0x7261aa8b450e22))) (q (q (w 0x2e0c11accef1399 0x72417cc58904df 0x7263468b6509ca 0xd540e482f90ae5) (w 0x9fc4e441c98d1a 0xbe45c9800c85f3 0x16645b280350392 0x7260ae857f0d1a)) (q (w 0x25d43b183d316ed 0x3217cc353050e 0x362628309061e 0x2e40a380a31366) (w 0x28dc17c88f700be 0x13cc0e4830106a6 0x28e004815d09e2 0x23a43f181650f79)))) (q (q (q (w 0xe9401a808c8393 0x1dd42f3408d850e 0x1edc1ae87af05f3 0x145b180d5014e) (w 0x2ec00643478012 0x117c26e87b9068e 0x2425c8061011a 0xdee14389c4868f)) (q (w 0x17841ae82f90c25 0x23540068b6301aa 0x2ec229845f09ba 0x22ec1a3808d02ca) (w 0x1840e480050972 0x240ae8ad906f6 0xd7c00f8301146e 0x179a17cc0a3154a))) (q (q (w 0x17841ae86131382 0x1f740618b6301aa 0x114c22f84dd001a 0x1e9c0bb808d0176) (w 0xdec03082f90fbe 0xc0400f8a370392 0x28c5528ad906be 0x12e40ae80050012)) (q (w 0xc24187800a801b 0x2b64143822280c3 0x16ac387408d954a 0x30b41c4805d03fa) (w 0x3a051c28706c2 0xe22007c80f02de 0x3c0fe80070506 0x28c02f8147017a)))))) (q (q (q (q (q (w 0x1394006815d0262 0x2341ae835309e6 0x3aa007c301146e 0x2c05e84c51282) (w 0xc03082230506 0x13cc006815d001e 0xd7c1808a37011a 0xe946138bfe801b)) (q (w 0xd8402e84f309e2 0x23447b8287185a 0x574045400d801a 0x3e2bf8599006a) (w 0x3c13c889100b9 0x13c427983a50afe 0x2732006c00d011a 0x13c400683a509a6))) (q (q (w 0x26ca006c08d09e6 0x344748a9b06a6 0xf245ca400d811a 0x166451788ee801f) (w 0x17e0a984ef001a 0x1863dc87750f5d 0x57c3c589c10f29 0xd7c00f880700c2)) (q (w 0x2cc1ae85e11176 0x22ec26c84b902a6 0x57c3de406182a6 0x293c030408d8f32) (w 0x54c45d84eb011a 0x1840b5805e80c3 0x17c2d2879e80bf 0x16641b0805d001a)))) (q (q (q (w 0x17e0a9806109de 0x18627783630019 0x1844de85a512e5 0xdb400f406180be) (w 0x13bc6718598811b 0x2ee67288ae8147 0x166433380a30306 0x2a1a030c4ef00c2)) (q (w 0x260444240a38306 0x2182051c6670146 0xdb445989c10416 0x1ec44b48a4f0bc2) (w 0x2cc25c862f1112 0x18405184eb0a02 0x3a4023815a8263 0x11e1688237010a))) (q (q (w 0x3a63cc81750f79 0x2cc0ae83d1008d 0x293c059808d1972 0x13ac09880e9131a) (w 0x2702023c0610146 0xd8c023408d8196 0xd7404687d281d3 0x1f743d38a4f0bc2)) (q (w 0x13ac07487e30f0a 0x18402f84b909b2 0x236023835f003e 0xd8c074c1770fbd) (w 0x11c02f8061011a 0x17e1b78ca0808f 0x2c42030c81f1031 0x2bf42c080ab014a))))) (q (q (q (q (w 0x2ae2d68854811b 0x16242ff895b0749 0x20c2098c5150d56 0x2d820afc58909a6) (w 0x214460a86c10e3a 0x2a0a0bbc85d108e 0x18ac3f941c984f2 0xe7c2938ad483fb)) (q (w 0x8de2f68a988417 0x1e94492851f10f5 0x25dc3fe428390be 0xd1e65287fe85f3) (w 0x23ca105c5250415 0x2fbc0d643538c7a 0x6b6105830505fe 0x167c13987db17ed))) (q (q (w 0xbfe179837c8417 0xc164e78a471129 0x23fa056c0ad05fd 0xbcc575437b9966) (w 0x3fe1bd80fe873f 0x1bda1d6c6c3101d 0x5221dcc9330232 0x1b6a025c04b009e)) (q (w 0x5c4447404f8322 0xc144e78860877b 0x23e04787d4860b 0xf4e3ee816b0f29) (w 0x2a9220bc36710c5 0x2eea025c15d0096 0x15c04244538952 0xdec4a08193196e)))) (q (q (q (w 0xc07380eb01fa 0xdec25a405786be 0x3f6222802e81d7 0x2502222c37b14b1) (w 0xdec480445d86f6 0x9f613e8be48953 0x26321d2c37b0749 0xdec4d644b586f6)) (q (w 0x13c61bd8a4e89bb 0x295227bc37b1521 0xdec53844f986f6 0x14961bd8a848a3f) (w 0x2a293c37b0b35 0xdec003400b86f6 0x16161bd8ac2800f 0x2c3223cc37b08f1))) (q (q (w 0xdec06e459b86f6 0x17fe1bd86d481bb 0x2682246c37b0919 0xdec4a8460386f6) (w 0x18ae1bd8b968c27 0x1d2231ec37b16c9 0xdec524464186f6 0x1a2e1bd88528ccb)) (q (w 0x2c42346c37b17c1 0xdec2b9469186f6 0x9961bd82648ae7 0x219a336c37b0cd9) (w 0xdec56246c186f6 0x1b6e1bd8b028dab 0x2f2a36ec37b1485 0xdec27446f786f6))))))) (q (q (q (q (q (q (w 0xb561bd82d489d3 0x1b42387c37b16a1 0xdec47d46d186f6 0x1a861bd86a08e23) (w 0x13123a4c37b1785 0xdec5e944c586f6 0x4ee1bd813a8eeb 0x1d8a1a4c37b0691)) (q (w 0xdec526476386f6 0x1ede1bd8a5c8f33 0x297a3dec37b13d5 0xdec10a47db86f6) (w 0x19461bd8650842b 0x283a3f1c37b13cd 0xdec26b47fd86f6 0x20661bd8a8c89af))) (q (q (w 0x282208dc37b0235 0xdec3e2483186f6 0x181e1bd86068f8b 0x512429c37b16b1) (w 0xdec5bd414586f6 0x2361bd808c90cf 0x4c2040c37b0101 0xdec0af413186f6)) (q (w 0x506065814082bf 0xdee0b180d11a09 0xfc4078817b01e9 0xa342d789aa82f7) (w 0x16a444b487180ba 0x222e034876a9113 0x22462ff81230295 0x1bcc3448a8f082d)))) (q (q (q (w 0x2bba20bc0d10716 0x12c2445c88b0332 0x226408386dd085e 0xfb420b892f1136) (w 0x22a443e878f0682 0x5740d1819f03f2 0x3dc2e585cd185a 0x1a43b582791992)) (q (w 0x228c1c7888b0f66 0x824676419f9112 0x226c19a8325097e 0x3cc046887d074a) (w 0xe3c28a840306c2 0x21f20d1c36710c6 0x1044c4434186c2 0xd8443e833512c6))) (q (q (w 0x176c39a86cd0cc6 0x227c1c881a30526 0x218c12182d1071e 0x228c0cf889d06ce) (w 0x96c61641a39112 0x1dca1f6c2f30702 0x27c461682531446 0x63c45383ed0d8a)) (q (w 0x22a42c4836110fa 0xe441b388630346 0x68e44488a3071e 0x288a129c1710681) (w 0xd06431838f0722 0x21f411e8a83114d 0xd0409883611152 0xd9c43189531136))))) (q (q (q (q (w 0x1a24397876b04f2 0x1bcc37680690d9a 0x68c44c80d10716 0x228c0cf889d04a6) (w 0x225a0cfc8971112 0x93418f41a380ea 0x1454355821484a7 0x67c0d188288683)) (q (w 0x68e2d88896833f 0x67c3eb836f1052 0x22842d68896833f 0x168c44b419f833e) (w 0x2320cfc19f114a 0x211a1c5c51506ce 0x30b20cfc19f06d6 0x2a842a38a1b0e92))) (q (q (w 0x1d64230438f8a2a 0x14121c8c1c7053a 0x1eac23c44038972 0x13dc25844178bfa) (w 0x67c414446187b6 0xc941f1419f8346 0xb0c19384b70347 0x7ec2f185e91642)) (q (w 0x14540028003127e 0x2b9a161c69303be 0x17ac2d889d501de 0xe1414485e50332) (w 0x172c39d822f02ba 0x184c192850f03f2 0x110401786ff074a 0x7ec2a282c307e6)))) (q (q (q (w 0xc0028515127e 0x1a4c0ef81dd00ba 0x9e31380268007 0x77c49f85150006) (w 0x2d243ba40038d26 0xbc37f857b0c26 0xa8c16183f30882 0x145400281df0006)) (q (w 0xe349893f03f6 0x95c077c3250429 0xc28a8b8f0d26 0x3be28a80ee8007) (w 0x7e42b1839b0fed 0xa745678b27156e 0x3bc0288afb096e 0x1a4c49f81fb0a2a))) (q (q (w 0xf8c04942c38006 0x14542b1839b06ca 0xc0ed893f03f6 0x17920edc2c30d26) (w 0x7ee28a82e10c4e 0xb841c78391105d 0x14540fd81db05ca 0xb0c001893f0d26)) (q (w 0xc0d18b2a8007 0x24d2001c5150586 0x68e2ce81c10ac6 0x2d020edc58f0429) (w 0x2bd41cd81fb88da 0x145400181db14c6 0x315c53d841c8587 0x30ac0cc8789079a)))))) (q (q (q (q (q (w 0x5741ac836b06de 0xcb4191838313fa 0x28ac28785e90bd6 0xe8c3248a450af6) (w 0x14457a84470586 0x3bc28a81db15f6 0x11fc313893483b7 0x14540fd85e30a4a)) (q (w 0xe6c0fdc1db0006 0x1454079851515ea 0x70c14e86e48587 0x75c15442e18a2a) (w 0x14545aa82e1096e 0x7ee1f981fa83af 0x2be41b280090435 0x7d4128852b0dca))) (q (q (w 0xebc3fb85cd1022 0x14541cd83a90796 0x8cc2ba81db0006 0x7ec1f980ef0586) (w 0x3be01784168007 0xb2a0edcb2f02b1 0x7ee31186210be2 0xe9210dc43b0c55)) (q (w 0x1c8c0974233885e 0xc0c1d2412f8966 0x2e7c01d82b284a3 0x1a2435a8ac705be) (w 0x59c3ea42b3833e 0xb0e0b6878d0ed2 0x20e41c08a130f15 0xb2e36c870d0d9a)))) (q (q (q (w 0x67c25e84bb0bf1 0xb9628a882e85c3 0x59c47a84450f01 0x59e3f78c6302d6) (w 0x852181c5b1117d 0x22b2193c515136e 0x1c5c2d88a210086 0x162c13e8abe8087)) (q (w 0x140c55585ca84fb 0xf5413e804302ba 0xc94309858b15f6 0x10e02e80030a2a) (w 0x162432483231935 0x3f401386130086 0x940ec841f0872 0x1a4c23a832503be))) (q (q (w 0x1bfc1f98215127e 0x145400283b30756 0x2b5c0ea86c0804b 0x9e29d896b162e) (w 0xc6449389c30c49 0x1c343838663126e 0x10c2858d108087 0x21c3718419065a)) (q (w 0x2c5a021c3250412 0x10a043c39b1306 0x804101810502ba 0x1b041b08553040a) (w 0x2d542a2808715ae 0xa8405085eb004e 0x17a423a8a750516 0x2dbc21e82a7054a))))) (q (q (w 0xf7c1fa8add035e 0xc942c78afb07f2 0xc9c10a80030736 0x1492013c0250a2a) (w 0x10e28a843d01e6 0x216448e823d10e9 0x75a043c91f111e 0x304a050c2a9027a)) (q (w 0x85c050882f0386 0x8541cd832507ee 0x9402181bd0a2a 0x162c0de83f718a6) (w 0x9402182150a2a 0x143 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1058472921126355058),(3,98967590600839),(5,98967590600843),(6,9335137991967364071457),(7,15503794342),(15,1490998),(17,1121525515335147634),(18,8671010164364979265650),(19,9335110974217487827058),(21,792726453888426129),(22,68009161614701708844474398),(23,121510666362994),(28,14362787926),(32,427413762655321143917864083924467887513646),(33,76171477279255118398775410),(34,19109802617489906538005272892369387551),(35,1139532211961094177),(37,554663636010172039685301428257),(39,66496713050082214595928203),(41,8117526762517664342156),(43,7121154867514808877195),(46,1425454),(47,1966239),(48,76472638710391065552306209),(50,139104395567159),(51,10604380207),(53,9335137989215363416119),(59,8276139231400080858977336694308914),(61,11843327642267988451354),(64,123709890978007),(65,57128238951367436309504136),(67,6490995069910590485377454237941792),(70,8338914727845095194738),(71,5030619471559233061865463296565312),(73,8670987639222433071242),(76,36574286205931623916429337),(77,2028471242300489109506482273075206),(78,916177787583101432530488442964),(79,8117414157133615882380),(80,5111781310017232317782203017904242),(81,1008911880117485601),(85,126456051654710),(86,36573585126059736060846112),(87,64987511238522682488291475),(88,864778000343892001),(89,864778000343957537),(90,10884029392041627942946),(93,15033688160),(95,66196547657538609962229900),(96,4462655047742924050855373231497355),(98,995381839714721928),(110,1139547609620996210),(112,8855405529915917942896),(114,309514329630111447007919161370),(116,8264852999535111446558),(117,869298643206905995),(119,9335174030110031011954),(123,132506252083360),(124,9335174026812032729202),(125,846837433184856282600036368415),(127,139103321661585),(133,8043618172539943247899),(136,284361177711570094190534982157241524557111771856691234),(141,123709756219537),(142,720663362091008147),(151,66499000662538279307149450),(152,9335137998015349612658),(153,9335137963375833579550),(154,9150593972440189042721),(156,1135039612953878729),(157,9335174025161289031864),(159,864777999537676319),(160,11437526309087280939033),(161,851277097133547656),(162,1013396238089986189),(166,128658296733720),(167,8117414163180929843339),(170,37783396492990289057120288),(175,9335174030111171895410),(179,9298127373939239034905),(182,711652313672458273),(187,511825889608668849076150633836966855639094),(188,767611684168065468537604784168),(189,25577393817149227866545685442497480800465225596934),(191,94905288935630121780789279),(192,1008911879848984609),(198,123709823377553),(199,1139547611097555175),(206,869298093518168209),(207,67),(209,41875712499089411993539923866178617458),(211,262473513392659557448776220682),(213,1139531664017686696),(214,9187518997881440100524),(215,94018043199622),(216,98416089710726),(217,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,9298240006262598221958),(223,99515601338502),(226,9335174030107346280562),(228,1121528813869981841),(229,9335137989766931775669),(230,194620672491619),(232,11437526291494759424041),(233,10847144907794660253702),(235,4766940730859290371193719403724914),(237,19647258430245742634549270),(240,819750800968704134),(246,29233222134314315883381309761762851770956257607690),(248,15436529718),(249,136904768463029),(252,8892398125847945208020),(253,62476170258213150600646983293805625378),(254,134702591017075),(259,8892371075658583056529),(261,1053941280730898604),(262,10994736874783114616842),(264,1085496717980688557),(266,129208120082546),(269,986406526230118547),(272,1032495794575179479080858001434),(273,16175046832),(275,995408229403197585),(277,16107618358),(280,1139543211574140983),(281,986406530055766216),(282,8634085138376321261601),(283,37783396492984790827851801),(284,136905372786861),(286,96718677800160054364004384),(287,596758736313779134917015617704),(288,71333560125763489681875089),(290,6369444173129812637842476311650351),(296,118211728736409),(297,1414162721943183386),(300,139104396075177),(303,1085467577432727686),(304,117570471175457090184601610),(305,123616834470152191827386402),(306,136904298463389),(307,297140974714950986839901093940),(309,262474119626695491017844785186),(310,475423383278404302773246763041),(311,1053965470993203233),(312,623978001565770236149292228686),(315,123709487775768),(321,5111781294601472406989464989786182),(326,1425515),(328,4125806661722910743014263376384913609589063714),(331,37783396492986988307603485),(332,11289920813158069854226),(333,11289920815357093109778),(334,100617462112370),(335,102816485367922),(336,99517816004722),(337,9335174026812368273522),(338,1017931725567844466),(339,1017931725836279922),(340,837769598330101906),(341,549957784193497929607120731413282958934050),(342,8302021236950171861131),(343,837769598262722675),(345,71946777681972486200700469567958466566),(346,114852565094406981989965883),(348,864777999538044961),(349,9335110970919289053399),(350,8892168412026620747834),(352,8596975464802405154863),(353,864778000075456545),(356,309512515282083774287235506198),(357,3772978842397303845547784043626528),(362,1139544860841803964),(363,1139527816330846322),(368,2515308503280075556285756197109812),(370,76171477279255116050219122),(378,963870386419859479),(380,2535600816705977789725482202652727),(381,15436283928),(382,1693481561385541747),(383,11806461178467179749408),(384,139104932995265),(385,16912449583),(386,1135012671697158205),(389,7932964730244871307328),(392,1121528811319795827),(393,1121498023584800846),(394,1540278906819895327),(400,1008889885924794401),(402,129207784546474),(403,1139539913844940914),(416,1085496718316494962),(417,2515266397298923014271456770277404),(419,58034195383254618657792033),(420,9335173996571838972018),(422,1139535513248047272),(424,1121523314097250473),(425,9298276029017134923869),(429,5111711971772808855189187672096916),(443,539779337260333621221463228444),(444,1032479775902164654429017956383),(445,26296534919090934823247901),(451,963853886832238615),(453,71032915284528045936205938),(454,96768768655403),(457,2271877479334687806636249575604240),(458,14362820694),(459,1058470172011749515),(460,14794739153262386675778),(463,4464621025926280831008),(466,14228750536),(468,127008761258150),(469,1040455773166362759),(470,67706930159792552986853409),(472,7121294485151041167390),(475,1035946125889290374),(476,27506087995559712257204246),(478,8855301908088200896543),(483,12953534522),(486,1058472916629209118),(489,8043492068447883051041),(491,1135043453391888462),(492,864776895596863519),(498,70730278001254219290083443),(501,235851754471456),(502,792358098593123057195991621664),(509,105563720744993),(510,8671010163816297185394),(511,136905372278830),(513,193528878342224),(516,34759975013187609233186838),(519,66196141802114400741752854),(520,1010265462141132823406800551968),(521,16644915320),(522,5111781304270628294481473719173152),(528,3579078213603831447581),(529,1445706064028319770),(531,100065222246431),(532,132506990272683),(533,7505328435577908255056601729613842),(534,1135043461982617789),(536,9187537018878160076914),(537,120410819158130),(539,117112149532786),(540,120410953375858),(542,118211661160562),(543,120410684416114),(545,8080637785666051260531),(546,123709487816849),(550,16617236399593237087901235419493253126),(553,995413179554685074),(555,792721505616273543),(557,138555110105268),(558,14430077081),(560,581898317464849823625718743178),(561,103371201177208933120139334),(562,5792966772910915199116),(567,134705007009907),(568,1630359),(572,16711868620),(581,777492843671939859775008243771),(582,16711778457),(583,1139544862318485692),(584,1589818502519644191),(587,1117015867253219528),(588,75264635291046463315312792),(589,9150598488137263218840),(590,12483747898),(592,7121289988699447361689),(593,792356587177400500631468638240),(596,1085496717980836020),(597,121510196109427),(602,139103322218696),(609,74960116241692341310070841),(610,66800678634040638034854036),(617,139104396075209),(619,136904298946720),(622,139103053766856),(627,1139547610023698546),(628,123709890822301),(630,131953609793590),(632,15101255884),(634,1008911880116625441),(636,16711950540),(637,1585329197751197713),(638,309521584070553912365539541018),(646,9335169526510470668403),(649,15705333875),(650,129208120270962),(651,1585320401323024416),(652,15436898419),(653,1121528812594897041),(654,9298276030116244635762),(655,15101165721),(656,14905473674646081077292),(657,25233924197),(658,76171477279255118197964914),(659,9298280541963685781725),(660,130304208887976),(664,1085497268340605103),(665,139104060121269),(667,75264229494198740293148786),(668,9335110967620351402099),(676,3579082731498452025370),(677,136904701452454),(678,13282160193960348811304),(684,1008905284121591904),(685,126035128862779262621941786),(687,7563957791726800871560),(688,76171477306278366437531848),(691,12802558351145194414111),(693,940939013525403961419945697309),(694,1053962170041901149),(697,9335137998565105172637),(699,9335137998015014084826),(701,1139539913509404845),(703,1008911880251637793),(704,1017933926738837618),(706,9335174027361318961352),(707,1621353595046060072),(713,71032730754029767500349595),(716,1008911880251703329),(717,139104396075212),(718,1135039063399170220),(719,1966314),(720,131956831862838),(723,76170370253843043344187423),(729,14905473672996545216558),(733,37783101264017565484982304),(734,8855301933380123099169),(735,27808651527870649867649046),(736,38386042735230309766337391595998986354),(737,1017933924591100018),(739,15201202550771682639897),(744,36574286156377732552253472),(748,8855301948774091194429),(750,41875550200192757538463205033714647071),(751,134705409581170),(752,14362001441),(754,134155586650226),(755,134154512908402),(756,124258908258418),(759,1693419988063002680),(763,1049459124130234482),(765,9150404801458388541468),(766,139104933027954),(767,121510733349021),(768,136905640812658),(769,1121528814138884321),(770,139104664068210),(771,76171477279255118063509618),(772,9298167939323516395550),(775,12483174458),(776,138555110105203),(778,1117027411990839411),(779,9298280537012527595635),(780,64986551913254707258335368),(788,711654509138894875),(789,986406529988247702),(797,282270278373146871828672757766),(798,139103053611165),(799,111611974123661),(800,98968060395688),(806,9187564043223428407410),(807,14351864145614343323654),(808,9187564043223227007144),(809,103670001262959565684015136),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,132506654736553),(815,3449143),(816,3514655),(817,3547451),(818,8523382168583801094294),(819,1008911879848075288),(820,193138595101796551330933850118),(822,123705595469969),(825,3449113),(826,3514649),(827,3547417),(828,123154966773791),(829,1072108970797933207916078432278),(830,3416349),(831,26296202859679909463449626),(832,3383583),(835,138548129792031),(836,3547423),(837,1058472920388042866),(838,995413729243398294),(839,76473745654662473360932978),(840,986406526230118514),(841,1058472919313989746),(842,1544765462204956694),(843,10604134430),(845,8670983144970533838963),(848,15100780697),(849,18611220377559431438428876180721778719),(850,1121528813870096557),(851,3186995),(853,1085496717980950733),(854,8265127720761850642528),(856,1540278906014588953),(858,3547447),(859,37782326473739374294351901),(860,3416379),(863,1693419988129865753),(864,98967590625448),(865,58034269170230913495998497),(870,3547457),(871,126035128903319903525101618),(872,9335047883136613621900),(873,864776895597092923),(874,986399382491603098),(875,14942313105852063088706),(876,1585335794821455904),(877,1139543212312764631),(878,123709890977992),(879,8265123232005697019962),(880,284752505349182113926925770781),(881,1139539913106628796),(882,8560329705972183711912),(883,1080944184179867760),(885,9150593972441799458873),(887,3449175),(888,3514711),(890,8043645190834743615543),(891,123709890945181),(893,136905372827879),(895,129208120057970),(896,702641815480746012),(900,3514721),(901,1116991675178483832),(903,8043744285425212391538),(904,9335137998014946975859),(907,15033172015),(908,10603585566),(909,11678236702),(911,1139539913106604205),(912,57128423418805974448898184),(913,120960977551507),(914,1531950),(915,9298240006267967611082),(916,72844901912760708811284618),(917,123709756276893),(918,806238351946498182),(919,3416435),(920,3449203),(923,123159665287320),(924,1884207),(927,1058472917166080071),(928,4464634536726974890016),(929,117269494288334069109948482),(932,98967926169768),(933,1932107468168159302),(935,3416445),(936,11843327641718031310870),(941,436896997912608790),(942,1670883296013762582),(943,3579060206900091281433),(944,287236849089221411937397956634),(945,9335137985368885264541),(946,309521584070553915114050027549),(951,136347495292959),(952,121510666264714),(955,1035907085978165279),(958,37781108803955435071840278),(959,13909362977973501091862),(961,1139535512979595432),(963,128655813328926),(964,1116998272919207993),(969,100066161770543),(972,132506722214088),(976,864778000074915873),(980,11806208973589243494429),(981,1139544862318362829),(987,1085496718383653079),(990,9335137998015014060212),(994,132505379897520),(998,931024605758256125913531342870),(999,9298167906338033598497),(1005,1121528813870358728),(1008,1139547610761887925),(1009,869298643206906003),(1010,8486367051903113371681),(1013,9335137998015349252265),(1016,1558366973212639306),(1017,136355884990579),(1021,837768498281513018),(1022,123709756276889),(1023,864771402066083904),(1025,80273610948686),(1026,869293696008462448),(1027,1013393482733314071),(1029,981883686357368922),(1030,1139531116543623282),(1031,1008886590141939808),(1032,9003029041347177382002),(1034,15033966688),(1036,9335169526511544524915),(1037,1139544860908757149),(1039,1139534415481421978),(1041,1058469622188712090),(1042,127558852821206),(1043,12281446446),(1045,38884340917427581238689006064270499872),(1046,15704719384),(1047,9298276030114096889970),(1048,8634089656823047585906),(1049,708168201471382084932696539167),(1050,616566985867709920896671506464),(1051,837756402579759239),(1053,139104597278893),(1054,1117025214578606280),(1055,132506923630797),(1056,120406858768467),(1061,86446239720557494717898774),(1065,8892389116448727548018),(1069,8670987648570161209459),(1075,123709488111773),(1079,8855274888140710928435),(1080,95668115750942),(1083,7084369466306188484638),(1088,12549759015),(1091,720663361889706119),(1096,66196068168295132548989075),(1109,206723823378488),(1117,8264852999535111446559),(1120,8043744286519219970071),(1121,1540340481685938263),(1122,9335169526510873321587),(1123,1966127),(1124,131951999451183),(1127,29319845736435318991872029),(1128,1062978719373934731),(1129,9335137998015349203089),(1132,1544798451580813362),(1133,15436824666),(1136,8634085152670979055647),(1139,11437499272096353927190),(1144,76171182131347190468673708),(1147,1008893188151312417),(1154,1040455773099180166),(1156,1917158),(1157,1966310),(1158,981886983951990811),(1159,16644882552),(1160,16913318012),(1162,1139509673315147823),(1165,56221766037669437796352171),(1168,554663635604325655665584472097),(1169,777502511240898437642916806682),(1171,16644964472),(1172,138554170458236),(1173,16108011694),(1174,968379483605401633),(1175,2398346975798534291481),(1176,11437373169657520209951),(1177,10551947470165694996502),(1178,8671014676764995158130),(1179,3449209),(1180,3088705),(1181,72846488039983529633185824),(1182,8264979067335235330075),(1185,4464634536726169583648),(1186,123314123386407213708361757),(1187,3579028655864109285398),(1188,76473450344573271731011616),(1189,3383611),(1190,1121523315976298665),(1191,86742604520875811462660118),(1193,86441553801713007995387935),(1194,708131022280062442320593084447),(1195,8855301932278463569979),(1196,702640713217220636),(1198,1139543211641249949),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,11806479192865622130720),(1202,2629947),(1203,309514328670813196232205615135),(1205,139104396075240),(1206,1044962122311065775),(1207,1139547609016713330),(1208,990912325082046578),(1212,3579082717203525926944),(1213,1445708812874547232),(1214,34759827362673827502284822),(1215,3383643),(1218,2580767),(1219,11806208973589243486237),(1220,11806479192865622065184),(1221,9664061471),(1223,2398324453952576544793),(1224,3383607),(1225,36574286156372784414244886),(1226,176479737380920),(1227,2629943),(1228,1116998272918601785),(1229,1540278906819698713),(1230,10469908508),(1231,716158662482206859),(1233,3210048751038095417370),(1234,3383639),(1235,1139547610493149365),(1236,8043645194137707954209),(1239,968361891486449817),(1240,14315123807345938333762),(1242,16107421726),(1243,1139539913509396685),(1244,12885827648),(1245,16107700288),(1247,58033826439365945212018721),(1249,9150449853955188408377),(1251,1085494517078286505),(1252,6494033124652764766344),(1253,15436333086),(1254,15704768542),(1256,9298212941231439749181),(1257,12885426223),(1258,12886327360),(1259,1139544860908806325),(1260,623987670721635192565215461408),(1261,8855419042361449373723),(1262,16174620839),(1263,8486340030308973068315),(1264,9150666030035837517881),(1265,16174882992),(1266,16108044462),(1268,128657894260832),(1270,97024930938033243708383254),(1271,34759827362673827502284825),(1272,3383667),(1273,37783211921949166198521888),(1274,3039543),(1275,1135037413930401964),(1276,3121463),(1277,614091105937131996633853861981),(1279,309519768837001462063827255318),(1280,923325895078453384),(1281,9298275992726473170974),(1282,15201202613993601466400),(1283,9150639008432972570679),(1285,19647221536763092773609498),(1286,136355548954703),(1288,9150666051479267508390),(1290,1425521),(1291,129207784136843),(1292,8855148809891133005857),(1293,1139543212648317098),(1294,111834973429807369564209202),(1295,1139544862318485724),(1296,1135026959375114318),(1298,131956630470770),(1299,905311496300535948),(1300,1008893187614048303),(1301,139104060407989),(1302,11585073225236054728730),(1303,1581169),(1304,132506990731465),(1305,986374640459890766),(1306,8264979100320718872634),(1308,1139531664151781490),(1309,132506654679185),(1310,1017933926604423282),(1311,995413728706117746),(1312,837756402579128347),(1314,1139547610761887858),(1317,8080538682834816122944),(1320,1121528814138876109),(1323,1008902534402867233),(1325,990912328907702387),(1328,1499249),(1330,1013430326775750810),(1331,1139544861244612796),(1332,118211594494102),(1333,157786428899360),(1334,120410617782426),(1335,10551929440923711389721),(1337,123709823656081),(1338,1099007517198532722),(1339,1053963273782313164),(1340,1058472916428152946),(1341,4464634519132641361952),(1342,1139539913106366621),(1343,9335137998015349399721),(1344,8855274911783164182555),(1345,136905372786864),(1348,16174096433),(1349,1693485959163084849),(1351,10551803340134145040406),(1353,711654513233231905),(1354,12765709902292852490266),(1355,3579082731498653351962),(1358,16926990841650492131721238),(1359,26297125304972734776991770),(1361,1585320400450560032),(1362,1008911880251736097),(1363,55616491349509745386070151),(1364,4612122900030191558685),(1366,130306826453197),(1367,127006882013353),(1368,11584848044704326213661),(1369,37783396492972694656450592),(1370,1693419987324641335),(1371,124259109585010),(1372,1139547061341700301),(1373,563003284097794077),(1376,15101296673),(1379,10551929453568162258970),(1380,1044962122311000233),(1381,1135039612953886924),(1382,1121523315976364201),(1383,1121520564311597170),(1384,1581135),(1385,16107372568),(1387,8707921672960638042284),(1389,9335169523761758765171),(1391,1711502556964552764),(1392,269902967976462551764787347462),(1393,810742502202245148),(1394,71335294367411545180586098),(1395,614076294640027436117242904608),(1396,1080962878159519856),(1397,4464621025926280839200),(1398,14020088512500852293692),(1399,1085491216999776401),(1400,3514715),(1401,864778000343236641),(1404,8338910223695174844530),(1405,1062978720179503218),(1407,15101239456),(1410,9298239943588489093232),(1411,123708816728209),(1412,864778000343506977),(1415,8892393559564879331360),(1417,1139547610761625714),(1418,1139547610493157490),(1421,136354475983053),(1422,10589516532344294735897),(1423,119860928594035),(1424,8338874179505261527154),(1425,1040449725516537879),(1426,986406527370879090),(1428,1085494518957547689),(1430,1540294300586926102),(1432,1540340479806816278),(1433,284744042757759830836367278102),(1434,1139544860908806301),(1435,37783396492972694723559456),(1436,19647258443765338347929626),(1437,9187537021625127215218),(1438,1878069771875745852),(1439,626472622171535567917967384691),(1441,120960977616923),(1443,12765709898993713274909),(1444,1139543212648267957),(1445,626472622171607639805522198643),(1446,74962293205176722878677106),(1447,1053963273782337650),(1449,1558296054712623130),(1450,1058473471284396146),(1451,1044962121573015718),(1454,16107651130),(1457,98416425255046),(1459,8633787881006215995425),(1460,9298240006267967209642),(1462,1085494518957662409),(1464,15704965174),(1465,111829881506892948957519927),(1466,8670960626972396986483),(1468,9298212975316300472413),(1470,1058466873409265803),(1471,1058466873409249419),(1472,14020088505352482938909),(1473,1008911880251097121),(1474,123615100291544634567647238),(1475,11806479223652350337056),(1479,8523413684433464967302),(1480,720663362091008139),(1485,544759813427198308464242081834),(1487,11437373169657520111647),(1488,11437499272096421175334),(1489,123708816752797),(1492,1139547611097522381),(1493,11678236816),(1494,105563719991343),(1496,810742502202261534),(1497,864790096045736000),(1498,1085496717511073962),(1504,1139539913509036205),(1510,1085496717980590253),(1511,990912328102027403),(1512,124806650757288),(1516,139104395698349),(1517,9150566931049000927325),(1518,990912328102273181),(1521,1044962121572728967),(1525,1040418382992457758),(1526,11437499272096421175318),(1529,1053941280395296874),(1530,711654509541703713),(1531,98967590600782),(1532,11806208974138932191257),(1534,15705309280),(1535,15705358383),(1537,75264524642109965081100456),(1538,777516413555760094553181634604),(1540,1916975),(1544,10551974491763392094230),(1546,122408351372412926619615298),(1547,123315045737123898500644930),(1548,10847144909444330348550),(1551,123617129618052973334986786),(1552,1134993977180651599),(1553,128658297012282),(1555,132506654941360),(1556,1396146124410241031),(1557,139103321694361),(1558,139104396075184),(1559,1121530463808970936),(1563,1134992874514653262),(1567,9335137998015349260457),(1569,105557411618847),(1572,8043649714780571410522),(1574,76473450479738993033724076),(1576,1067474072664383642),(1579,136349106503711),(1580,1040455771018895529),(1583,8043618171438351753274),(1584,131956831895610),(1586,8855148809893817745441),(1589,139103322202272),(1590,15436873824),(1591,837748700830187551),(1592,126453501517855),(1593,128658297274458),(1594,1499182),(1596,8486484127351483146333),(1597,1080943082922958879),(1600,309521584070576447955862290461),(1601,102264245534751),(1603,136355549855864),(1604,309521584070553915114385768480),(1605,864778000075071521),(1607,1139531116342124698),(1609,1884334),(1610,1884343),(1614,15436562490),(1615,1302574),(1616,1966254),(1620,11879669806),(1621,136355147202680),(1624,1053963273782313099),(1626,1581102),(1628,702645114417717281),(1630,15704997946),(1632,1121528813870399702),(1633,9187564043226314096814),(1635,15705047104),(1636,1085494517279613073),(1637,8265123235304366096417),(1639,8634085138376321482785),(1642,1917102),(1643,1917087),(1644,55312968343251016309014559),(1645,1917121),(1646,1884319),(1647,1425487),(1648,1135030266232520905),(1649,12886204480),(1650,1302607),(1651,15705260122),(1653,15436611648),(1657,1884353),(1658,131956428505167),(1659,16913350780),(1660,10670948406),(1661,12281569311),(1662,16107913306),(1663,16913399932),(1664,138554572243023),(1672,16107962464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0eb8c590581 0x3ce02e8515105e 0x24840a783050bb9 0x17942f5842d059a) (w 0xdb41e680f3053a 0x1742c580a106be 0x86457d8049147e 0x13402882170426)) (q (w 0xe840128043035e 0xc28a8215064a 0x2b34567800a8093 0x11b4590400b8a2a) (w 0x84c10c800b171e 0xc940128009042e 0x9c0248515042a 0x7840e0891a8017))) (q (q (w 0x17a45aa82a104ae 0x10f415382a50a6e 0x94024800b035e 0x9c28a8215064a) (w 0x1a4439685808017 0x854192800b164a 0x24aa005c515004a 0x61c08e40278486)) (q (w 0x1362bb8b488093 0x286303860514e9 0x3ce14585eb0bc9 0x320207ec3570481) (w 0x12444da413d89a2 0x1343de414f8a16 0x61e1e78b56809b 0x75602e83691191)))) (q (q (q (w 0x9401483b30d25 0x8b432c8520804b 0x25c00b83ef007e 0x2d1c25281370c72) (w 0x25fc33e874f02b2 0x131c36286c70d02 0x31d442c4029833e 0x1764497403f9192)) (q (w 0x25e3f48361111e 0x261c466848713c1 0x252c33086c5158e 0x223c50c8ab10d7a) (w 0x41c04b879f06c2 0x48c3e181290fd2 0x216409688750526 0x23bc08d877a825b))) (q (q (w 0x1fa4632816502c2 0xd8444741378f86 0x242c53c859e82c3 0x32841b5812c83af) (w 0x5ac3a0412d83ae 0x20448e88ef05ee 0x23ba0ebc4b90906 0x1fa409b816b09b6)) (q (w 0x117c0eb83a483b3 0x1fa43cf85e70bd6 0x1a4406f80d5014a 0x10fc09684b114da) (w 0x80e24888b88403 0x141c101805f0fd1 0x10fc09684b10972 0x80e42c8201119a))))) (q (q (q (q (w 0x8163bd80691171 0x179a101c20311dd 0x1a0c145874f15be 0xcec0688a8f0efa) (w 0x29b427c82028427 0x1e7a101c43f025a 0x80c02f81d9091a 0x10fc09684b114da)) (q (w 0x20144e48ae88407 0x8660cb8309061e 0x2892116c45b0bcd 0xd2c1c4851d04ea) (w 0x86426280a5045a 0x2960cb80b9006a 0x11a431185350221 0x26943a789370282))) (q (q (w 0x12442f985f50d6a 0x1c3438187050e0e 0x76417b85070e82 0x34425c88fd102e) (w 0x812088c19f0fd2 0x247c088879f014a 0x29b464784df0bfe 0x21d421f812d0962)) (q (w 0x23bc46687e9123a 0x29ac54740a58402 0x23bc05287c3026e 0x10fc09684b10972) (w 0x23343f480d110ea 0x84c48f40a58402 0x136c40f87c3026e 0x4463f488750972)))) (q (q (q (w 0x176419a8c8f123d 0x2944478171015a 0x12e43f4811111de 0x21d421f812d0962) (w 0x17c48e8201119a 0x2892052c8590406 0x29605285c306d6 0x294088c36703a9)) (q (w 0x23343af879e814b 0x1df20a0c8ef02e2 0x65e3f487c3026e 0x24720eac5b10e49) (w 0x5a44ff41d9960a 0x25a100c2f1018e 0x35434642039502 0x84e67d88b8840b))) (q (q (w 0x1fa210cc8c718e9 0x18fc25942138426 0x52c0a4823b028a 0x51605c819509b6) (w 0x143c55881a1111d 0x247c34184d90d72 0x1f0c09b8197151e 0x21d409681450fd2)) (q (w 0x66463d41378222 0x1720a2c8b90e56 0x5145408075012e 0xa4c06881370f3e) (w 0x21d445c821310b2 0x23343f480a50222 0x4de203814e812f 0x5ac447835f10b2)))))) (q (q (q (q (q (w 0x1fa445c879f0282 0xe920a0c8ef119a 0x17fc2588b75086a 0x30444c28ab0828b) (w 0x5840b88136829f 0x23bc46687e91172 0x25e463805d012e 0x107c20284030961)) (q (w 0xfa09bc46708d2 0x7640eb403f812e 0x80c64785ff0906 0x814070879f10b2) (w 0x1742588a6d0cca 0xfc21d890b118e 0x444052812d0012 0x1d443d4403f8fd2))) (q (q (w 0xfe02f803e812f 0x167a052c0df0015 0x3282070c90b0006 0x276c599411186c2) (w 0x1204403412d90ea 0x278406881da82c3 0xb820cac88f10b2 0x141c36c82b70782)) (q (w 0x24dc38186210c46 0x251c54e86850d02 0x67c32a41d782b2 0x60cf800083b3) (w 0x196a101c19f0cb1 0x67c1cc4205833e 0x8b60cf86d68427 0x193a11dc19f1361)))) (q (q (q (w 0x67c1334241833e 0x9f60cf8b8484cf 0x305a14ec19f1829 0x67c13042a1833e) (w 0xa960cf894484c3 0x1132160c19f0c75 0x67c0f642e1833e 0xc8e0cf866883db)) (q (w 0x1d0a19dc19f0821 0x67c0bd4357833e 0x67e16381fc82f7 0x42a0fec1531175) (w 0x2402b410b82a6 0x3a60fe80e880af 0xaea0fec5010641 0x59446742bb8102))) (q (q (w 0x21cc11e8916858f 0xc8648c8857111a 0x1ad41be82db1089 0xe0e23586f30d9a) (w 0x142a1c2c06f0409 0x10e4258438f880e 0xa54120823a8723 0x1e9211dc2db0bde)) (q (w 0x22214ac1670902 0x1e0402d839982ba 0x1f3c3f788f502de 0x9d450a891e8747) (w 0x5c41d18895050e 0xa5447a816f0f02 0x11743d242958fde 0x1f320b3c29502ce))))) (q (q (q (q (w 0x62c3fe429585e6 0xe8e5d688268317 0xebe4ef85ad1481 0xf2e6758c9d1672) (w 0x5a4477866d0f3d 0x1fa450c85bd02e2 0x1ec1bf43cf911e 0x17645408a1900f7)) (q (w 0x4b21efc875111e 0x69a1f7c2f1018e 0x11fc68841a7807a 0x102c102807701ca) (w 0x5c14985ad00de 0x87c45c8159019a 0x1aec39888df102e 0x2784563839505fe))) (q (q (w 0xdf4175837305a2 0x1af4330894b0d8a 0x276c43a807b145a 0xe4c031826080ef) (w 0xbbc17580770cae 0x1b140ac837d0492 0x1ec35e894b0cc2 0x21d440b88fd145a)) (q (w 0x121c1ca406393b6 0x16bc0d34077958e 0xc7c14888fd0aca 0x1dc34186b90e5e) (w 0x23f417789e105e6 0x276c14982d1102e 0xcc419783ef0f3e 0x1594031833506e6)))) (q (q (q (w 0x2104283407790ea 0x1b2c4d2870908ce 0x12f417040e58d8a 0x141c28583c30026) (w 0x19d438480f501e2 0xb6c54e803b0d66 0x5ea01dc0c702d6 0x141c2858013022e)) (q (w 0x198438480f502b2 0x4e063816b0cea 0x45c25e85d3152d 0x1a9c12082130536) (w 0x113c05b866b0cde 0x3c41e280150122 0x5615b816b01ea 0x12f41e0823b0581))) (q (q (w 0x141c28581170032 0x19dc340870d02b2 0xb7415b80150ce2 0x1d1435986bf0c46) (w 0x5ac063803b0026 0x22f417b87908027 0x14041b78a56802b 0xd8c38d401981da)) (q (w 0x27540b580190077 0xea00cc0190306 0x8fc572403b86c2 0x5bc3b640918a2a) (w 0xd8402e85b10076 0x3c61b7857e816f 0x14545b984250eb9 0x16c43b6417b8a22))))))) (q (q (q (q (q (q (w 0x140405b80f100ba 0x614671857e81e3 0x3c628080b701e2 0x1742d880490f69) (w 0x200a069c0d306de 0x27e4576418399ca 0x6164cc88bd17da 0x61461786a50625)) (q (w 0x61625c832d08de 0x22fc0c2825f07f9 0x30c06c86d110ca 0x11940a3814906d2) (w 0x1ed408f8055133e 0xdb402e801f0b62 0x34c0c1815d06de 0xcd427e40d38cce))) (q (q (w 0x123c45e88bf1442 0x4140cf82c50626 0x2440038293017a 0x2194018828504fe) (w 0x16c43da81210116 0x7c02e8369020e 0xc41b6836f110e 0x338c0be80d301ae)) (q (w 0x3c428080190cce 0x1454590408b82ba 0x22e045805e8123 0x5ea069c3bd0fd1) (w 0x22206bc0d1081a 0x2c240ae86c300aa 0x3c42d180d304f2 0x14045c185b100ba)))) (q (q (q (w 0x34c13c84570116 0x2e0c2d885a300ba 0x6433380f102ba 0x1f4a0bec08b0a02) (w 0x22520c2c86102e2 0x15fa0cfc7ef02e2 0x57464585010056 0x85c468402b84e6)) (q (w 0x84e3bf8620834f 0x21fa10bc86f10b1 0x8ee19a81190a92 0x31e211fc0c71539) (w 0x90651089110b5a 0x33f425f8d011441 0xa4c17b823e84bf 0x28b44b282fe84ff))) (q (q (w 0x2a8c1308356850b 0x2084483870900de 0x13041f54261897e 0xade38485168537) (w 0x12e425f8b4910f5 0xd5431e81ca8583 0x220c08c8860858b 0x64568879085c3)) (q (w 0xc4e13b879685ef 0x20521abc71700b9 0x1a4a17bc44505ee 0x1454372436d88e6) (w 0xa1c11384f0877b 0x3a45398a2f18ca 0x3a61b1815d05ee 0x3a447b88671525))))) (q (q (q (q (w 0x89e24080e986c6 0x6ea17bc5a51191 0x41202bc0db00ae 0xc3c30c80570106) (w 0x3a4140819d0066 0x40c2af405782ba 0x574074838908ba 0x17403a88028107)) (q (w 0x3ac3f1800706c2 0x20c1a5834f0762 0x36c553405780ae 0xb3c308802e8107) (w 0x27c0a384f30152 0x1fc243845d1122 0x1fe05e8619006a 0xbc1578611059d))) (q (q (w 0x121c24281250c7a 0x6fc02a814702a2 0xc2405e808300fe 0x1694402407f86be) (w 0x3a41ae807f0107 0x15c13a805d02ba 0x27e20f85e880ff 0x17403f834b0105)) (q (w 0xd5a02bc05704ea 0xd8402e85b117ea 0x175a02bc22700ae 0x28a203fc1d104d6) (w 0x15c1b0805d016e 0x2ab422e4057844e 0xd8c02b40838872 0x2a658f847480af)))) (q (q (q (w 0xdbc02e800b1811 0x3a60718cdd01b7 0x3a4054812109e9 0x56c2408cdd0766) (w 0x15c0ae836f00ba 0x28a074c0e3000a 0x56c25581210a1e 0x11d4074805702ba)) (q (w 0x1407183b30152 0x2a666e80e301b6 0x21aa06dc7e511d5 0xc450040e3830a) (w 0x120422e8aa50afe 0xc6054805702ba 0x2cc074c4450585 0xc4081c59901d7))) (q (q (w 0x12ba018c0a900ae 0xeb2054c43b0246 0x2a9401880a9179e 0x138c22e410580ae) (w 0x2a940828599028f 0x1840b3410580ae 0x15c552843b0246 0x56e0cf88f480c3)) (q (w 0x1841d683dd08b9 0x41402b85990062 0x2fc51383a480c3 0x16640ae805507ba) (w 0x2fe02b857f154a 0x51c0a582bf06b5 0xeb405c843b015e 0x1664018815d017e)))))) (q (q (q (q (q (w 0x2be3178057154a 0x2bc09281230759 0x15c552810500c2 0x3a424080618062) (w 0x2c2057c06100ae 0x15c058c0b30236 0x86a030c061015e 0x1ffa057c0df0252)) (q (w 0x2040c682ad1972 0x2994057803109e2 0x2fe02b862b01b2 0x5d406fc48104ed) (w 0x4ac0908a4b0e02 0x2bc0188057017e 0x574255850e817f 0x63205fc0bf0872))) (q (q (w 0x26bc65c80818102 0x2043b440e982ba 0x1ec44d7827702e6 0x1cac0ae805701d2) (w 0x26ba040c15d017e 0x6438b40bf82ba 0xdbc02e80e98cce 0x1840408057017e)) (q (w 0x4841a386ac817f 0x2bc04080bf0256 0x186018805700c2 0xdbc02e805709e9) (w 0x2be024880e8103 0x15c06c81fd0615 0x7f402487fe817f 0xc402b80bf08f6)))) (q (q (q (w 0x199a082c0bb0102 0x4144cf80d90032 0x6605d808100ae 0x21404481ff006d) (w 0x22608f80c0806f 0xbc0238ce1006d 0x36405f80550112 0x60a044c03102ba)) (q (w 0x2244cf80310092 0x6604080610032 0x64018899f015d 0x36407440198102) (w 0x15c1b7805d0032 0xc408e880e8033 0x15c0c080d91722 0x4744df404982ba))) (q (q (w 0xc40ae8b910092 0x6402b818101b2 0x16c43da40198102 0x2b0437b89d502ea) (w 0x9dc1b7805d00ae 0x337a00cc0190902 0x34c477404986d6 0x223a040c0570b46)) (q (w 0x5f466340898b46 0x13c402d8036815f 0x15c081403788fa 0x7a05dc4810032) (w 0x36a05fc05d06d6 0x3665c180c18b5a 0x2ee00c80570176 0x168c1e782790445))))) (q (q (q (q (w 0x36e66f80571706 0x6402b84e91706 0x2e0c53c823481d3 0x2042c58cce8207) (w 0x2e0c082c0570b52 0xbf40ad411d80ae 0x24dc13c8c2d0b9e 0x7c51686bb0102)) (q (w 0xf9c2d8805d06d6 0x2e0c081811d0802 0x41c19680e3026a 0x5240a88481090e) (w 0x12141d280e900b6 0x64030805702ba 0x2e405d847b0012 0x184240857e80c3))) (q (q (w 0x15c496801900ae 0x9b402e40618032 0x2ee13c805c8103 0x2a9402a804b0801) (w 0x40408280db0afe 0xe9402a80851706 0x1214552857f075a 0x574030848108f6)) (q (w 0x12e00c803100ae 0x166405980370585 0x15c0ae80190096 0x7545c140198062) (w 0x3aa018c0570032 0x37c02b803101da 0x6600c83690062 0x96c12e85cd1225)))) (q (q (q (w 0x140466b8cce8063 0x2fcc1408142806f 0xcc01b834f0696 0xdc1a5834f17e6) (w 0x9d414389e48067 0x2fcc184804b8712 0xcc0ce815d00b2 0x5740254057806e)) (q (w 0xe62025c0370066 0xc245f9827b00ae 0xdc019819d0096 0x1e740b587868067) (w 0x1e1a019c0370066 0xdc019877902de 0xcc1b18b668067 0xeec2854033806e))) (q (q (w 0x30a2025c2a108d2 0xbfa02bc0d11322 0x17ac3668647065a 0x18628589430e1a) (w 0x17ac2f68b351231 0xe4c20d829c810b 0x91c0f281b90686 0xb6c16e8225051e)) (q (w 0x1d1c36686b50946 0x21453d86211286 0xb4447c881310e6 0xcc575861b0972) (w 0x2163e08cdb111a 0x1b1439e8a8b0945 0xb445f6899101b7 0xcc57589130c36)))))))) (q (q (q (q (q (q (q (w 0x36a06fccdb111a 0x36e30d8cdb0066 0x36c4c8888105b9 0x1c742a640e985a2) (w 0xf040f4852f045a 0xe0436489370c46 0x36c4c882dd01d2 0x132c267891900c2)) (q (w 0x37c43980851576 0x244c25c82d111f2 0x336c446803315d6 0x9cc2c3805c80c3) (w 0x14bc2a6408583c6 0x275c4398ba103d2 0x1c742e6808517e6 0xfc448c822d00ca))) (q (q (w 0x17ac2f685450782 0x188431185ef0a16 0x1b2c4c889370e12 0x12e447c86c50d92) (w 0x22340198aeb1226 0x264406d408599b6 0x244c4f181ca81b7 0x336c446803315d6)) (q (w 0x31444fb40df84b6 0x27441908127161e 0x12e40e380df16f2 0xbfc1968aeb1226) (w 0xb4404284a3111a 0x37e66d80330c36 0x1fc294828b0655 0x1744f88b0f0b5e)))) (q (q (q (w 0x49c31083670e7a 0x274419085ed067a 0x2fcc032891916f2 0x89419688f91026) (w 0x186c04284a305fe 0xcc575891301b6 0x37c1688cdb111a 0xc842b08bdc81b7)) (q (w 0x22340198b7913a2 0x117206fc4b919b6 0x1e7446580df0b2a 0xdbc3f380c701a2) (w 0x19742ae8bff00ba 0x128c12d85cd161e 0xcc17f861b05a2 0x244c06d8cdb111a))) (q (q (w 0xcc042806115d6 0x172030ccdb111a 0x23c442408586a2 0x36e20689ee811f) (w 0x15b206fc5150099 0x148a074c4b91472 0x46434281d7126e 0x73c39f40eb9266)) (q (w 0x406248838e81db 0x197c377829508cd 0x169c4ea4103926e 0x45c0f6410580ba) (w 0x1a2433b82f114de 0x21843fc886d0d9a 0x2cb420486f31086 0x1b140f641178192))))) (q (q (q (q (w 0x264408a86750cc2 0xa4c5f68a9d0d66 0x220c426886905e2 0x32408b880911ae) (w 0x1a9422c8052822f 0x1a62029c0590a36 0x21a202cc1d30406 0x175c2ea8293084a)) (q (w 0x47e49e88d4823b 0x2fb4020c3750081 0x49e0808864824b 0xe04285807d0645) (w 0x1c1c00d8113022a 0x40c4be8a9d0d92 0x40440088bd1332 0x1f6149803901a2))) (q (q (w 0x1ec362805704f9 0xcd414982631312 0x198c092898880af 0x2ec2092c6cd0d6a) (w 0x34447341299692 0x52606884088287 0xcd40b3c285003d 0x5be19a876082d7)) (q (w 0x5ce0858a350b7d 0x5d619a83790d05 0x142c1dd80210135 0x1c24234831505ba) (w 0x194c26681151322 0x2b40ed86c50d96 0x861798335047a 0x17fa04dc39b0769)))) (q (q (q (w 0x200401040ad8272 0x32f406881011162 0x1a5c663841316e2 0x60e068801e8303) (w 0x15ca05ac0b502f1 0x28ac5e841858b12 0xcd4516418d92ba 0x676449885d124a)) (q (w 0x31ba0cfc6a1100d 0x12041ca41b9888a 0x6fe4a988070377 0x26a40b486a10f29) (w 0x15220e5c88302a6 0x15220e8c8f306a6 0xada0e9cbfd16f2 0xfb43fd86cb0582))) (q (q (w 0x16c402e80650fd6 0x1d020eac5a910e6 0x75443d85ed097e 0x218443c88431386) (w 0x27ec38541d590d6 0x21742a487eb00ca 0x16c402e88f30826 0x2b8c03287ac83d3)) (q (w 0x12e42608b49031a 0xb120fec5890a92 0x2f441ca87bb090a 0x19406b83330f2e) (w 0x7f4427828504fe 0x16c402e804d0fd6 0xbcc03040d78232 0x35c5fe8b710a92)))))) (q (q (q (q (q (w 0x28aa030c1190b52 0x16243f58bb30972 0x221466380650a92 0x1740f48061108a) (w 0x1240ea81190b62 0x2e840f280b480c3 0x98436586b30702 0xa1454e8331065e)) (q (w 0x241c42f829305e6 0x16c42a484bf1042 0xcd414240b58232 0x2d447a884f01af) (w 0x12fc2a440b58232 0x7f6442889503d3 0x46403081d1016a 0x186296804903aa))) (q (q (w 0x7c2b3840b094d 0x38c212811906d6 0x54c03080190bc2 0x2d22030c5b100ba) (w 0x1fac0328bd10e22 0x6e41ca41d5809a 0x266350878b0132 0x2643d78c5f0ec9)) (q (w 0x210c0ea887b0bda 0x16a4430887910e6 0x12403085b100ba 0x104c0ea885c8133) (w 0x7560ea801e8373 0x9fc41586a10f39 0x6e40ea8b71140e 0x6e62d8805d0b52)))) (q (q (q (w 0x2bc43508bdb16a5 0x67410086bd0f46 0x464449885d124a 0xbcc0b5885e83ab) (w 0xa43d6416b8232 0xa141be87f510be 0x2a720ffc119060a 0x7fc00f8293033e)) (q (w 0x4642d485b502d6 0x1a843d8416b83aa 0x225413f82970f1a 0x6e40ea816b108a) (w 0x18402480990232 0x574577813e8093 0x1740a980610092 0x49c1ca40498b62))) (q (q (w 0x154232406190d6 0x1a45a68767009e 0xbc005802501aa 0x42c009878b00c2) (w 0x12fc2a482c7020e 0x210c4e180df10f6 0x21b43fc887910e6 0x12463a85a910d6)) (q (w 0x82c32e40138b62 0x1524074804f97e6 0x16a406f88e117fa 0x4642d8804900ba) (w 0x7a442f40558026 0x75c47a4061909e 0x2c1ca4099920e 0x26206ac0c301a2))))) (q (q (q (q (w 0xbcc08c80d50592 0x3a62d481d28133 0x184074809903f9 0x4c08c805503a2) (w 0x4e2d8804918ea 0x76c3628681037d 0x15608c8333130e 0x1f042778a39009d)) (q (w 0x13e65e806500aa 0x201c01486a10f81 0x33dc19083350592 0x2dc45038119009e) (w 0xc6638cbd1026 0x16a42da8c750026 0x4e02485b100ba 0x37c01b80f711d9))) (q (q (w 0x125c050403782ba 0x1bfc49a85530e1e 0x646678515179a 0x4e457f83a4809f) (w 0xdc02780031746 0x57409f83fb04f2 0x16a40a980490026 0xb12009c5b100ba)) (q (w 0x23040e787b9030e 0x252c5f68ba11562 0xfb45e886c51322 0xa4c02680650fd6) (w 0x239201bc84d05e6 0x213417980371566 0xde471886906d6 0x1260a981cb1995)))) (q (q (q (w 0x10c0e7836d0121 0x26441ca82dd0016 0xbcc06a86c50042 0xdac19a884d05fe) (w 0xc06f88d511ca 0x339c4718049006e 0x202446b88691106 0x4e2d8805d0026)) (q (w 0x22f4424823d117d 0x612010c87f10ca 0x108459c87b5065a 0x22bc43f8249049a) (w 0x2434432836b00ba 0x31d201bc01302a6 0xde01b80439812 0x3024024c8c50b35))) (q (q (w 0xde01b836b00ba 0x18f432382c50fe5 0xe540c2851316da 0xa1433f832d0da6) (w 0x22f442489990526 0x54c43f8865121a 0x212201bc0370026 0x41419a836b050a)) (q (w 0x219448688bd117e 0x4c01b815310fe 0x257451c8bd0806f 0x261c2b78422809f) (w 0x22dc2b687b51416 0x82c32e8bf680ab 0x22bc02a80619472 0x19406f88b7051a))))))) (q (q (q (q (q (q (w 0x2524278402f805e 0x309a017c8bd005e 0xe0416b876304b6 0x76c3da86c5065a) (w 0x254c068837b0d02 0x21244cc802f072a 0x243406f8c0918ea 0x4c0a9887f10ca)) (q (w 0x9cc2e6402f806e 0x336445f40558aa6 0x1a84457409990fe 0x15ac2ad87b51442) (w 0x252c4bf874f116e 0x1b14363879101aa 0x2664010892f0592 0x22fc19a80991092))) (q (q (w 0x54c43f8865121a 0xbe01780370026 0x15144c489390c39 0x17b42e585c504b6) (w 0x2624544861c806f 0x1d5c3a986cd126e 0xcd401b85830c6a 0xbc45640378bda)) (q (w 0x1a841ec402f8026 0x2660a987a11706 0x3a62c4818d1695 0x4e0098099005d) (w 0x862017ccfb115d 0xb3430a40f78026 0x163c02d864b02a2 0x1dec0c8845d08f6)))) (q (q (q (w 0xe542a484b900d2 0x19fc3cf832d12ae 0x85c1f782850b3e 0x283408c885913c2) (w 0x283405a85a30026 0x2baa034c0130a5a 0x22e445e80b59332 0x4c07b8b5d00d2)) (q (w 0x4c67e80131a22 0x49e67d886480d3 0x33ec09fca611171 0x255c615891e82d7) (w 0xfbc14280d70f3e 0x3dc5ae811910b2 0x28342d1801300d2 0x6ec3c841858026))) (q (q (w 0x2664149827f0cfe 0x4640c288bd1092 0x1a400980f716ba 0xf3a034c01319fa) (w 0x3de034801302a6 0x2e0a017c171005d 0x3dc03481530b46 0x63653080f6830b)) (q (w 0x3fc1eb816f117d 0x4642d187a10572 0x642f081530c1e 0x6140c6801f19fa) (w 0x26ec034801301ee 0x35407540698026 0x33ec42c89e10b3e 0x237c43a88b911de))))) (q (q (q (q (w 0x3840348013123a 0x168c075c0690026 0x22f405a88ae81ef 0x3840758a6101ee) (w 0x4c4dd80690026 0xc67a8b8281d7 0x3ac034801302a6 0x4c07581710b3e)) (q (w 0x1a400989ba80d3 0x54c1b58baa8027 0x19245ec891480d3 0x162451884dd1692) (w 0x12c0e6809c81d7 0x55c13e87150dd2 0x1324038824d063a 0x27c43a787090c6e))) (q (q (w 0x1b1c365894b134a 0x159424f837f0d8a 0xf5c45f8249066a 0x22c440088af01d6) (w 0x1a41b5805d0b62 0x1a6009852d093a 0x1eb44ac897b07d9 0xccc32484b909ca)) (q (w 0xb6a038c589065a 0xa4c179828502ae 0x33c101409d884e 0x1b144c8809c81d7) (w 0x19e462b807106fe 0x172c12d8c8300d2 0x3aa04ec0130b12 0x80c34f40eb8226)))) (q (q (q (w 0x3fe06780f7841a 0x1a6415589f502f1 0x35c0ab89fe82df 0x54c2138c2105e6) (w 0x1a4641809d18ae 0x16cc08a80ea82af 0x266445f80d713fe 0x315c0ab88011092)) (q (w 0x1a42da85650a5a 0x2764c5809d1906 0x2d2415e8c3f0ff5 0x16241188a3109ba) (w 0x3ae4ca838081af 0x14220abc8790bda 0x101c10281858542 0x3340678aa300de))) (q (q (w 0x187c49b89930e0e 0x16d41c981ef03ca 0xcf43fc886d00f2 0x2cdc2d8887b067e) (w 0x35c43d85ed02ae 0x21e442189c310d6 0x274034801310ca 0x6363f5870a82af)) (q (w 0x217403a823100ba 0x9e46164191917a 0xa14424807500ba 0xcb425881070322) (w 0x287c5a4864908aa 0x162451884dd074a 0x1cc10141918a1a 0x107c2ed81cd0e26)))))) (q (q (q (q (q (w 0x67e2b284b90962 0x45408989f112f2 0x262403d86c5020e 0x18e20dcc3350526) (w 0x1cc43a68229033e 0xbac35d894b0726 0xa4c2b281eb0082 0x44c08a8107066a)) (q (w 0x27fc10f80fe8083 0x454089804112ce 0x1060dc82930aca 0x1ba426481cd0855) (w 0x33410285090e2a 0x2b1c0378073080e 0x1984384873102b2 0x1040ce86bd0d76))) (q (q (w 0x20744818565093e 0x1d442e8293124a 0x2a8c0bb4041917a 0x1d3c49b870915da) (w 0x3fe36386c90d96 0x1cc203827d0309 0x1c2418e8aa302ef 0x18d43ab87550cc6)) (q (w 0x7ac1c98229043e 0x3fc5c3898912c6 0x1fd442f83350bda 0x1b5207fc52d10a2) (w 0x248a0c2cb7f08c2 0x17fc0c28107071a 0x73c1ca87c9030e 0x252c4af89311562)))) (q (q (q (w 0xa4c1c086c51322 0x2a8c0fd418785e6 0x1acc4c887090e7a 0xcbc1c981e51742) (w 0x1e42da852d0662 0x676483882105e6 0x79410f820302dd 0x257c5f68319003a)) (q (w 0xbfc36289911296 0x14b408a8113033a 0x208417982930aca 0x1bc07b416f920e) (w 0x2e8435786b91246 0x334067839303ca 0xa1454e8331065e 0x2084483818702de))) (q (q (w 0x9e403c85b50aca 0x2acc179829300ba 0x10403a80ff05e6 0x27403c81570322) (w 0x14b400985b500d2 0x266455988be80df 0x16d4296804100de 0x2740ab819100f2)) (q (w 0x2aca020c01300d2 0x10447988f50dd6 0x1a404e81570322 0x1a65ae80418026) (w 0xe541d988ab0a81 0x264449b81dd1262 0x1b1436486e700ba 0xe042728b7f118e))))) (q (q (q (q (w 0x1be01f815307be 0x1ad44af88c71831 0x1a640e685db0e6a 0x4413e82030e2a) (w 0x13945bf841f0dce 0x4540898a81191e 0x205c2b28153020e 0x1b8c22e4011807e)) (q (w 0x255c3cf839509ca 0xa1413f867f065a 0x21644f0806f0022 0x14b45068013042e) (w 0x1a40208cfb0b46 0x1741b580b4807f 0xfc45c88bd118e 0x2acc48f403f8082))) (q (q (w 0x33ec2d18a0d13c2 0x1e601f80690082 0x2b9c36385b71679 0xcd402e836b0042) (w 0x22e41eb88bf118e 0x1a4020803f00f2 0x4a01fc0411a22 0x1a601f80418682)) (q (w 0x2341ca81830eb5 0xfc28a801319f6 0x1e40348cf480f3 0x2d5450b85f680d3) (w 0x942c082e316c6 0x4fa03cc5150016 0x27601f80690082 0x22e404e839f1091)))) (q (q (q (w 0x1a445e88af0082 0x3444ff403f807e 0x1a606881028083 0x1ec204ec5890a61) (w 0x27444a8aa9028e 0x27643088450526 0x94205ac58915b5 0x17b45cd8209176a)) (q (w 0x12b421780b5112a 0xa4c4498013013a 0x251a04ec861108a 0x3442078107153e) (w 0x2114047809d072a 0x54c621805d104e 0xfc43f88850026 0x11740808394813b))) (q (q (w 0x310c4138845011e 0x4c0a9809d07b6 0xd0401f887f110a 0x54c1d1408f8026) (w 0x21fc0478088813b 0xdc45f403f807e 0x1dbc09380751032 0x5ac009836b00ba)) (q (w 0x7e42148bb4811f 0xdc423b87b709e2 0x1b746648c56816b 0x1f24084828481ef) (w 0x1d3c576887b10be 0x173412d837f0d8e 0x136c26c8551060a 0x63207fc4b90dba))))))))) (q (q (q (q (q (q (q (q (w 0x1f1a081c2311692 0x8043be87a30d42 0x17407b8103124a 0x21743b780d10526) (w 0x2cda07bc39510f2 0x20ca081c87b060a 0x1e2c03482370d0a 0x1a643d81030d42)) (q (w 0x270c03480d718dd 0x3fc1ca88651086 0x54c04780b501ee 0x1f22034c013007e) (w 0x35e3d685fb0082 0xc1406b810902cd 0x22fc206828281af 0x7c3c4838713fe))) (q (q (w 0x1a440c80d70d42 0xfc05a839501ee 0x1a604781530026 0x27fc68040d796ba) (w 0x7c179816101ef 0x16dc31a40ff807e 0x1b1c19a874f0ba2 0x212401083d7117e)) (q (w 0x35c15d80ff1172 0x1a44938013007e 0x4403740d7811e 0xbcc149867f0b46) (w 0x35c1ca8b5d09da 0x23c034852d124e 0x9a43b640118026 0x1b1439583810332)))) (q (q (q (w 0x1b845f687b51322 0x22e4424899901a2 0x35c1ca8b5d0022 0x4c01f808f00d2) (w 0x34417980f68023 0x10445f406f803e 0x4403788491332 0x249c06b839516ba)) (q (w 0x214a008c08f00d2 0x106009801100f2 0x135439384530a49 0x70456b40698a2a) (w 0x77c1d48a110346 0x1e404981bd07b6 0xe5c1b585150b86 0x170c020832700d2))) (q (q (w 0x1454009803f00f2 0x29e404840418022 0x1be28a8a3d0866 0x1e628a808d10a5) (w 0xc142d18a810329 0x2694598408f82a6 0x21c0ee86c50d26 0x6f446385a300ba)) (q (w 0x10fc034808f16fe 0x1e41938525083e 0x2341ca818300de 0x4c00880410a2a) (w 0x3b42354087807e 0x1b144c889a5173e 0x21c42489990042 0x1bc1938525083e))))) (q (q (q (q (w 0x10404683950306 0x4600980110a2a 0x2d404440419886 0x440a98013007e) (w 0x23e3be87b0810f 0x21143c6878901b5 0x1a840478894816b 0x218442282931032)) (q (w 0xe5406880b50112 0x1044138845010e 0x21fc430803f0026 0x4404e403f8022) (w 0x10403c80888083 0x44009887f007e 0x3415a815a8023 0xbc008403f8972))) (q (q (w 0x25743f58558805f 0x17b431040419692 0x1cf401f804102b6 0x2644477805d0e9e) (w 0x24c42d185b10d5e 0xbc00f86eb0526 0x4d407185e11706 0x54c0b88019154a)) (q (w 0x214c67a402f8022 0x5c40a980131706 0xbe01780110032 0x54c05884db1581) (w 0x1060098011007f 0x16c4413402f805e 0x2694384813680f3 0x160c319874d0eaa)))) (q (q (q (w 0x275409182790b92 0x1e400f80d1015e 0x225406985ed0aa2 0x12e42ff84e50b46) (w 0x178444281530afe 0x2eca03cc87f0032 0x21e5a4895d11a6 0x52c05380350e41)) (q (w 0x2e4258814506b6 0x57404380af0246 0x22142bf85990032 0x224c0a98af300f2) (w 0x2240098011005e 0x2ba01ac02f10fe 0x137c2728525087e 0x1e44b880ae80f3))) (q (q (w 0x22140a98af30026 0x10401a802f0022 0x1f2017c0430023 0xd65b88bfd1812) (w 0x104c67b82f31911 0x2db426e830516e2 0x442898cbd006a 0x167c01780130972)) (q (w 0x25b466a40418022 0x32f203cc5130aa2 0x144c5b68079006a 0x1042ff859f0022) (w 0x54c13780110026 0x8cc53b40358022 0x1062898b6d0a1a 0x1f40208ab319ed)))))) (q (q (q (q (q (w 0x30240218b7105e6 0x167c2098bfd197a 0x9bc01a80110026 0x44663801102a6) (w 0xcdc60f82a4806b 0x1ae43818a2d0a0e 0x251c34186810776 0x4243708c111346)) (q (w 0x44209404381a2 0xdc44e3804e80f3 0x6cc2c0404f89ca 0x13944b88cb10362) (w 0x4465e407d8872 0x1b2c384838e810f 0x16a417987c10f52 0x1f41d9804e8113))) (q (q (w 0x20c587404f811a 0x2904369892f0f22 0x13c04482f302a6 0xe12027c01f02a6) (w 0x5dc0ed80cf019a 0x2a8c47c88130676 0x1c2419a82f30b52 0x282a03ec23d0d96)) (q (w 0x290461b8b810ad2 0xe42041c1530f6a 0x2c8c0ed4089815a 0x20c04481071466) (w 0x1b1c3a7807d116e 0x13c67b8335047a 0x13e00f843905e6 0x1d6c3da84e500c1)))) (q (q (q (w 0xbcc068806b06f6 0x21c027839516e2 0x4c0088035005e 0x60467b406180f2) (w 0x21c027839500c2 0xd4008801302a6 0x54c1b8802f00f2 0x167c0088bfd005e)) (q (w 0x440a9826f0022 0x165c30284c2806b 0xe92027c6490c8e 0x130c40686050f56) (w 0x1540278bd90356 0x44663404f89ba 0x46c0334035806a 0x136409c86dc80c3))) (q (q (w 0x1ae00880350026 0x344520840d0705 0x2dc414982f3050a 0x299c1968413197a) (w 0xf941ca841f08aa 0x54c286804114ee 0xd401780110026 0x1b3c3e0407980d6)) (q (w 0xa142f686c70212 0x2dc467b829305fe 0x1e41828413197a 0xdf203cc02f0022) (w 0x11541f2407d93da 0x14340208a6714ee 0x32f44ff8cf68083 0x201c03e832d0082))))) (q (q (q (q (w 0x1e400f86a10f12 0xbc00880350026 0x106008859f00d6 0x1f141d28255001d) (w 0x2c3c5ec870a80d7 0x16540278a2b0c92 0x2d3c02a806b0736 0xc541ca404f89b2)) (q (w 0x1b1420f8439134a 0xbcc587823d155a 0x104c65e8b7119ee 0x13c09c8831074a) (w 0xbc01a801106e2 0x167c0a980130082 0xfc0088cc70022 0x2d2a009c013006a))) (q (q (w 0x7c4009851906d6 0xbe00989090026 0xf2a01ac0131939 0x9e462b8c6d00e2) (w 0xb440a98c2d04b6 0x8240268b4b005e 0xd400985191436 0x1b041398c2c807f)) (q (w 0x13401f84e51692 0x4c28c8b4b1436 0x4c484802f00ca 0x42c36f84a4805f) (w 0x4c485403f90d2 0x2cda017c02f0083 0xcd42d6885505e6 0x14bc4c8895e809f)))) (q (q (q (w 0x212457386c50526 0x32540278021116a 0x244448785ed066a 0xbe0178013193a) (w 0x4c01780491955 0x13e0098c87124a 0x1563df86a10f35 0x4c4888049005d)) (q (w 0x31cc20f881e80d7 0x2694083811908ce 0x171c58e8a6f0192 0x1b6c28f8395029a) (w 0xbc0098c231572 0x1ac494806b009e 0xbe009890b0026 0xd2027c013121d))) (q (q (w 0xde027802f006e 0x321c179836b0b41 0x321c6308ab31256 0xbe009802f006e) (w 0x18cc067803d15c1 0x1d340ac831f152a 0x27c4344866315e2 0xde25f87350e66)) (q (w 0xbe009802f19d5 0x13e2c484d31079 0x1ae17980ab1331 0x32544848589161e) (w 0x4c48780410026 0x392020c0131222 0x16245874071820e 0xde4363802080f3))))))) (q (q (q (q (q (q (w 0xbc082833506d6 0xd446d81190a92 0x10431780130482 0x1a842d687b480fb) (w 0xa64497880700aa 0x1a74354820d036e 0xf401481d90002 0x5fc18e81a9012a)) (q (w 0xb2436280171296 0x31b41b5806b12c6 0x159446d811900fa 0x24244878739020a) (w 0xcd4317802f0026 0x242c2da80350082 0x12e456f40018026 0x41c14583910bce))) (q (q (w 0x5e21c81db05b6 0x20dc2ff848b14f5 0x30c3488a69076e 0x54c21c801f002e) (w 0x1b144a58991066a 0x5e4b186c70e9e 0xe540c1807103b5 0xdac0358963002e)) (q (w 0x4487833518da 0x4c01780350082 0x564083840e8053 0x4c0148c92807b) (w 0x107c4cd87908053 0x136c0cc84b118e2 0x41c1d7872b0d42 0xe544d2818303b6)))) (q (q (q (w 0x1ac4b180170d8a 0x243c39c805d06d6 0xd402083350026 0xa40a9802f0002) (w 0x40098cea8003 0x5c40098c6c8003 0x16b402a40178002 0x5c0b481630132)) (q (w 0x4c67580010026 0x277412a82888003 0x300a009c2391506 0x28ec3288279134e) (w 0x5e2a782391506 0x1454014c4a90429 0xc34316402f8046 0x162c23c40358c02))) (q (q (w 0x162452240418b96 0x1f624187da80d7 0x1f425983db08f1 0x28cc0ef8be28107) (w 0x12ca041c54f0106 0x61452040878e4e 0x8bc6164089820e 0x5a046ca1b189a)) (q (w 0x5e2a7896b0a26 0x1bea047c9b708f1 0x25621c8479155a 0x1660f381a500b1) (w 0xb7a04ec19b0e55 0xa4c5f6811300b2 0x198437880fa80b3 0x309c16f85ff0d66))))) (q (q (q (q (w 0x1ed4033824f050e 0x22f402180d10526 0x231c45888011092 0x10e0a9835f0b62) (w 0xc8c359870909f5 0x166089811500b2 0x10e1ca80431969 0x10c43281011085)) (q (w 0x1ff2021c39506be 0xd7c00f40a78342 0x9fc04e8a408157 0x22f445780a70f22) (w 0x2ac65a81530b62 0xef2021c043078e 0xe9404ec5511652 0x2b628a806f0d56))) (q (q (w 0x4441b0805d1812 0x8245cd40af86be 0x138c66d8bb507b6 0xf5c45f813d0f6a) (w 0x31c3c8845d0a1a 0xd7c4248293117a 0x198404481588163 0xb7c61386b30bfe)) (q (w 0x1ed4033824f050e 0xa4c45e88bf027a 0x444058835f1092 0x30240a980af0086) (w 0x28c459f408980ba 0x2d2c53f8bf7069a 0x302404480650b12 0x212408880af00ba)))) (q (q (q (w 0x2b44432836106be 0x9fc4338a408113 0x22f445780a70626 0x10c044835f1092) (w 0xf1c5688153015e 0x22658d82148087 0x1c3419c86b500fd 0x141c0aa803705da)) (q (w 0x28841eb88bf082a 0x22b445e88011162 0x13cc26240378526 0x2fdc0748533017a) (w 0xdc032858914fe 0xa3429680c3019a 0x9fc3c881931812 0x21240218153121a))) (q (q (w 0x231c43288bd06be 0x212a03fc05d0b62 0x16c44868865129e 0x1ccc50e40af82a6) (w 0x13414d8511069a 0xdc3da858914fe 0x3024146852d00fe 0x231c0a9890d115a)) (q (w 0x219414980af019a 0x1742d888490086 0x16fa01bc36106be 0x2bc510828b013e) (w 0x243428a80d501be 0x231c6048849115a 0xdc65a81530b62 0x205401bc04306be)))))) (q (q (q (q (q (w 0x3440578cb480ff 0x27e05582930086 0xe5465a8161015d 0x1fc0558293013e) (w 0x344203fc3c70086 0xc66d409f81c2 0x10c01b807f102a 0x10e2b886fa806f)) (q (w 0x28b42eb86310a0d 0x1a0435c872f0e06 0x103c01e81070d06 0x22fc28888af0086) (w 0x212406882930602 0x66c26b403d86be 0x3443be87b5007a 0xc442a786e5072a))) (q (q (w 0x44418088bf1812 0xd7c4248293006e 0xf602e85b110ca 0xe9454187291769) (w 0x12b43da842f16fe 0x22fc45780431552 0x21941af88490526 0x1f6180848300fa)) (q (w 0x1f4053886704e1 0x1b942d88c09007a 0xc040a9835f00ba 0xdc08883110a9e) (w 0x121c3c8403d86c2 0x2bc06880c7072a 0x16c443288490526 0xdc01e8cb506be)))) (q (q (q (w 0x1f60178c08807b 0xf4088836100ba 0x131c35b4037806e 0x1fe0a982f6807b) (w 0xcc4f440ab996a 0x114425840af851a 0x1abc35c82528163 0x2d41278142816b)) (q (w 0xe940588107016b 0x1ed461385ff16ea 0x22bc05b8165050e 0x7c14980190bc2) (w 0x2bc02e85b106be 0xf4a058c0370156 0x47c4058c490942 0x2de0ae81530232))) (q (q (w 0xa4c00c80b50bc1 0x42a05cc35f003e 0x172c2c680b9016e 0x2bc02e8a3b050e) (w 0x2ae05880370156 0xdc078811f0171 0xd8405580b100ba 0x2c62d888648157)) (q (w 0x84a055c0ab078d 0x29c45e83d7002a 0x7c0ae8c6b09ae 0xa4c05a401586be) (w 0x2b4400a890d196a 0xd7c00f80d102a6 0x2ac01b80190bc2 0xcc4764015878e))))) (q (q (q (q (w 0x27628a809c8067 0x145403786ab0749 0x2bc0178088814f 0x44400a80370032) (w 0x2b4001403786c2 0xd7c0888cdb06c2 0xec6798037002a 0xde5108506802b)) (q (w 0x17201dc24303c1 0x9cc02e4089841e 0x2b612182888157 0x17205ac24306e1) (w 0x90c37240b784ae 0x30e12185928173 0x2e3a049c2430125 0x90c56b40c78486))) (q (q (w 0x33659d805c8193 0x330a046c2430119 0x19ec02e40cf8486 0x35e4a6805c81a7) (w 0x17206dc3ab00b9 0x2f0402e40e19992 0x3a6564805c81cb 0x172076c2430b81)) (q (w 0x82c02e40f18392 0x3ee121887081ef 0x41207fc38b00b9 0x69c02e41038486) (w 0x42612183bc820b 0x172015c02b00b9 0x90c057405d8fd6 0x276121809c815f)))) (q (q (q (w 0x1452085c0190bc1 0xf8a088c51116e6 0x26e04980c70136 0x44e00a80011395) (w 0x18244f982f90215 0x4563f783350fba 0x44e39c8c9f0225 0x2ca08dc0150169)) (q (w 0x124c27c82c3160e 0x1ee2dd807a8167 0x99208fc0151759 0xbc411f41278312) (w 0x254c4c2817e826b 0x1af438486d8826f 0xcb4305848e827b 0xc640558749027f))) (q (q (w 0x50e50d8209185a 0x1e420a3c6ab0b35 0x536080814b891a 0x11e448880390402) (w 0x31b467589cb028e 0xb440898015193a 0x36448585190d56 0x546754147802a)) (q (w 0x244409e817e82a7 0x54c63689cb11b6 0x51c0268c9d0526 0x5406c890b0a32) (w 0x51e196848e809b 0x2ac3a4813f06fd 0x252c61686c504b6 0x27fa055ca1b0286)))))))) (q (q (q (q (q (w 0x13209fc2f10196 0x265c498404d993e 0x14d4234414386fa 0x1b144c889a5173e) (w 0x172a0aac0d106fa 0x55e5da858b1952 0x56e089890b091a 0x1046548bb508f1)) (q (w 0x2fe4038892e8083 0xe417a875b0f22 0x244419a815b0082 0x33ac63682d102be) (w 0x327c4e58c9d002a 0x106089890b009a 0x255419686811409 0x3bc2c480391626))) (q (q (w 0xb4c0ac407185a2 0xc6c363868312c6 0x244419a813d06f2 0x10446d811900e2) (w 0x31b46758c9d1396 0x242c0268c9f002a 0x5464f80d90226 0x1a843c840418e72)) (q (w 0x13602a85ad0f6a 0x272c02ac0d10ef9 0x1c617d804d0316 0x236c212803d0099) (w 0x11fc01c813f00e2 0x327414980ab1222 0x242c08982d102a6 0xf639c85190082)))) (q (q (q (w 0x1dda035c4e700d5 0xdec45a87bf0332 0x123417d407182aa 0x135c0ab807105e2) (w 0x1a5c0358911066a 0x8840264071993e 0x4641458683125e 0x1c446d813712a6)) (q (w 0x244419a847f0072 0x5464f8ceb0d2e 0x10401e806b05a2 0x1ce464e81131216) (w 0x99466e83fa807b 0x44c020803d02ba 0x444da403d802a 0x10664f8015007a))) (q (q (w 0x1363f68a030229 0x1fba035cab30fdd 0x1fb443b8ab300f2 0x4a2038c7d505a2) (w 0x512006c065001a 0x340268123184e 0x2a9401580bb02fa 0x1f7c03880190afe)) (q (w 0x1f5416887ed10ee 0x13bc02e8128801b 0xae3f6806b00ca 0x1a7c0bc81b51809) (w 0x257c00e82030d32 0x43c08689911296 0x1ea404b82850d8a 0x159401587a70666))))) (q (q (q (q (w 0xa4c3e587ed0a5a 0x5b4070849a803b 0xb2015c01902ba 0x3400e802b0d42) (w 0x1fb443b87d30faa 0x5401e801105a2 0x231c006cc9f0082 0x198c1228960803b)) (q (w 0xae19a86cd0d6a 0xb600a89d30019 0x92c2f581470631 0x252c4f8895f0bae) (w 0xa4c1f686c51322 0xb40468511117a 0x3400e85b110ca 0xc64125895e8083))) (q (q (w 0x1b1419a89911296 0xb4400a8021117e 0x22f400682930b62 0x16c401688650082) (w 0x2c40064021801a 0x2e0c04588ae805b 0x8400680418b62 0x1882010c015007a)) (q (w 0x22fc2f6802b0e8e 0x1242d889d305e6 0x8401685b1117a 0x360068015003a) (w 0x540088c9f0799 0x3b200ec00d007a 0x1454012800b014a 0x145404688c68043)))) (q (q (q (w 0x7601e800d003a 0x44006805f0799 0xb92015c015007a 0x10fc05c81c30552) (w 0x1bc05385250aa2 0x441e68c9f0a2a 0x338c1e6402d802a 0xaa2024c0150022)) (q (w 0x2e453a81c3086e 0x2ad431085450bd6 0x145455b82d105e6 0xb62026c00d007a) (w 0x1b3435a8381048e 0x2adc145804d0e8e 0x441e68c9f0a2a 0xbcc00a803d001a))) (q (w 0x20442f589d8809b 0xb40108515009a 0xb4400e8c9f0b62 0xf40068011079a) (w 0x12445782f3002a 0x441e68c9f0b62 0xf4006802b002a 0x57)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1058472921126355058),(3,98967590600839),(5,1058472920454709362),(6,1117021912687337527),(7,15503794342),(8,9150643533478849101855),(9,9187564043224032272528),(10,1581242),(11,9335174030110902853747),(12,1761313),(14,1139547060938686519),(15,1490998),(16,581901641863149195329455145007),(17,1121525515335147634),(18,1058472920454586482),(19,16108011567),(20,8892389116449197031538),(21,74962071794730231554039840),(22,5111781311226158137399031484563570),(23,1121528814138876018),(24,8634121119888098861103),(25,128657893703713),(26,1121523862712033394),(27,12987642854850899329056),(28,14362787926),(29,819747502366441519),(30,129208052826167),(31,856722215074999740898906423327),(32,8671010169315599441953),(33,9187564045425673265355),(34,19109802617489906538005272892369387551),(35,1139532211961094177),(37,67797768039999964398932169738355474454),(39,1139547061341741286),(41,75264524642080826546430097),(42,309511306134885213076501815325),(43,37361029557394780168056576227783341733437218488351),(44,10505803149270905880162309335139728564657133371398),(47,1966239),(48,1013430323286057007),(49,326707297479799010224456539914513796038687),(50,139104395567159),(51,10604380207),(52,343045836792535510081774765780566616981618),(55,71032915284526946693070962),(59,326710122738502948880034163708071736770591),(61,170160293405061113285312615736215647551514),(62,1121528813869482031),(63,16106512415),(64,475423383278327734429534240801),(65,5050916749441116773383412951261262),(66,1121523314097201198),(67,76171182131347190535766170),(68,129204227498030),(69,8671010151721199214625),(71,9335174026812033032407),(72,71032915243979706371031154),(73,8670987639222432776239),(74,9187564043225844605042),(76,105558351028255),(77,39050758172415139412622378898407079983),(78,72846451641938078321229871),(79,131956025999456),(80,9150643533480057020530),(81,1008911880117485601),(84,8117553798961654112403),(86,7084346956007787855919),(87,128657893220385),(88,12482723887),(89,1121520015159574561),(90,864793395251626031),(91,11476983854),(92,8560329705972183662639),(95,442414),(96,8486511185786644848673),(97,71032730754029767500193839),(98,995381839714721928),(99,8523413684433464639535),(100,8707921672960638025775),(102,9187537021624724111406),(103,9187564043226314096687),(105,1072107455766801901203598082070),(106,71032915135853724371771415),(107,1121523315976249390),(109,1040455773166034990),(110,1139547609620996210),(111,9335137998015349604466),(112,1085494517279367214),(113,8265006138415519318049),(114,1139539913509019694),(116,1044962122310950958),(117,4464634519132372860960),(119,9335174030110031011954),(120,1121528813869735982),(121,124252666609715),(123,1053941280730873902),(124,9335174026812032729202),(125,86869069389854),(126,76473265746556739791331473),(127,71032915284528045935706158),(128,3579060206901634793503),(129,76170370280931161561890847),(130,1062978719373680686),(132,71032952232041246001872943),(133,704545),(136,916146661986501892092209881143),(139,4422040718792915483330936995831833),(141,102266796490799),(142,916141522391061676920597569591),(143,102265185108015),(146,589389831027239135962893374267281216110614),(147,136904298455197),(150,39881261899389527615064919489227513878),(151,66499000662538279307149450),(152,9335137998015349612658),(153,9335137963375833579550),(154,19647073935783407774810137),(155,2535526531840143661293822783258655),(156,1135039612953878729),(157,9335174025161289031864),(160,8855446079355464384624),(161,215421214094086426220741001247),(164,34759975013187610776698911),(165,136902888505368),(166,616555798359979916693625626648),(167,29318849468124207614500886),(185,37222805907832086584262199461485469718),(186,710615365687965782955581202463),(189,4766938253766190357717882698653718),(199,1139547611097555175),(203,4868320570371933720248125938352150),(214,9187518997881440100524),(215,94018043199622),(217,124804368777350),(220,175867882701268327598532385651151541585783679541837855),(226,9335174030107346280562),(244,4612122917624323768346),(246,3568508561317665510629469065947051408496967690),(248,15436529718),(249,136904768463029),(256,37783174906860529969782809),(259,8892371075658583056529),(264,1085496717980688557),(273,16175046832),(277,16107618358),(284,136905372786861),(285,3894532158230787802892022227140639),(300,139104396075177),(303,1135039062123225181),(306,136904298463389),(307,36272091640008665385730100),(328,4125806661722910743014263376384913609589063714),(335,102816485367922),(337,9335174026812368273522),(339,1017931725836279922),(340,837769598330101906),(345,71946777681972486200700469567958466566),(348,864777999538044961),(357,3772978842397303845547784043626528),(362,1139544860841803964),(368,8043645209524696244251),(378,963870386419859479),(385,16912449583),(394,1540278906819895327),(402,129207784546474),(420,9335173996571838972018),(443,539779337260333621221463228444),(445,26296534919090934823247901),(466,14228750536),(468,127008761258150),(476,27506087995559712257204246),(486,1058472916629209118),(491,1135043453391888462),(509,105563720744993),(510,8671010163816297185394),(511,136905372278830),(536,9187537018878160076914),(543,120410684416114),(545,8080637785666051260531),(555,792721505616273543),(561,103371201177208933120139334),(568,1630359),(572,16711868620),(582,16711778457),(583,1139544862318485692),(588,75264635291046463315312792),(602,139103322218696),(636,16711950540),(649,15705333875),(650,129208120270962),(654,9298276030116244635762),(658,76171477279255118197964914),(659,9298280541963685781725),(668,9335110967620351402099),(677,136904701452454),(684,1008905284121591904),(701,1139539913509404845),(703,1008911880251637793),(706,9335174027361318961352),(716,1008911880251703329),(718,1135039063399170220),(719,1966314),(751,134705409581170),(766,139104933027954),(769,1121528814138884321),(779,9298280537012527595635),(788,711654509138894875),(798,139103053611165),(800,98968060395688),(806,9187564043223428407410),(808,9187564043223227007144),(816,3514655),(822,123705595469969),(825,3449113),(827,3547417),(831,26296202859679909463449626),(835,138548129792031),(836,3547423),(837,1058472920388042866),(839,76473745654662473360932978),(842,1544765462204956694),(845,8670983144970533838963),(849,18611220377559431438428876180721778719),(853,1085496717980950733),(856,1540278906014588953),(858,3547447),(864,98967590625448),(870,3547457),(881,1139539913106628796),(887,3449175),(888,3514711),(890,8043645190834743615543),(893,136905372827879),(900,3514721),(907,15033172015),(908,10603585566),(911,1139539913106604205),(913,120960977551507),(914,1531950),(915,9298240006267967611082),(917,123709756276893),(919,3416435),(923,123159665287320),(924,1884207),(933,1932107468168159302),(935,3416445),(941,436896997912608790),(944,287236849089221411937397956634),(952,121510666264714),(961,1139535512979595432),(964,1116998272919207993),(969,100066161770543),(972,132506722214088),(981,1139544862318362829),(1005,1121528813870358728),(1008,1139547610761887925),(1016,1558366973212639306),(1037,1139544860908757149),(1041,1058469622188712090),(1042,127558852821206),(1046,15704719384),(1050,616566985867709920896671506464),(1053,139104597278893),(1055,132506923630797),(1069,8670987648570161209459),(1121,1540340481685938263),(1123,1966127),(1129,9335137998015349203089),(1132,1544798451580813362),(1144,76171182131347190468673708),(1154,1040455773099180166),(1156,1917158),(1158,981886983951990811),(1176,11437373169657520209951),(1177,10551947470165694996502),(1178,8671014676764995158130),(1179,3449209),(1181,72846488039983529633185824),(1193,86441553801713007995387935),(1207,1139547609016713330),(1214,34759827362673827502284822),(1220,11806479192865622065184),(1223,2398324453952576544793),(1224,3383607),(1228,1116998272918601785),(1230,10469908508),(1233,3210048751038095417370),(1234,3383639),(1242,16107421726),(1243,1139539913509396685),(1244,12885827648),(1245,16107700288),(1253,15436333086),(1254,15704768542),(1257,12885426223),(1262,16174620839),(1271,34759827362673827502284825),(1291,129207784136843),(1296,1135026959375114318),(1301,139104060407989),(1310,1017933926604423282),(1320,1121528814138876109),(1325,990912328907702387),(1342,1139539913106366621),(1345,136905372786864),(1362,1008911880251736097),(1367,127006882013353),(1371,124259109585010),(1379,10551929453568162258970),(1381,1135039612953886924),(1385,16107372568),(1404,8338910223695174844530),(1417,1139547610761625714),(1418,1139547610493157490),(1430,1540294300586926102),(1441,120960977616923),(1454,16107651130),(1460,9298240006267967209642),(1466,8670960626972396986483),(1470,1058466873409265803),(1473,1008911880251097121),(1487,11437373169657520111647),(1488,11437499272096421175334),(1492,1139547611097522381),(1494,105563719991343),(1496,810742502202261534),(1497,864790096045736000),(1512,124806650757288),(1525,1040418382992457758),(1526,11437499272096421175318),(1531,98967590600782),(1534,15705309280),(1540,1916975),(1559,1121530463808970936),(1563,1134992874514653262),(1594,1499182),(1615,1302574),(1620,11879669806),(1630,15704997946),(1632,1121528813870399702),(1635,15705047104),(1637,8265123235304366096417),(1651,15705260122),(1659,16913350780),(1660,10670948406),(1662,16107913306),(1663,16913399932),(1672,16107962464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x327c01585b11179 0x3400a8011079a 0xf6c345402b807a 0x1a45be80930093) (w 0x1bc0168525087e 0x327c010802b0006 0x5400883cd003a 0x34168803d0a2a)) (q (w 0xb6407986208043 0x1c3438386b5126e 0x327c04587168057 0x8400a8011079a) (w 0x143a008c03d001a 0xb4292843f00d2 0x74008800300de 0x34010815d0032))) (q (q (w 0x26e2006c03d05a2 0x4600a888f002a 0x25f409a801b00b1 0x50440087910526) (w 0x123400dc75b16ba 0x2d4008852d01a2 0xf40478039136e 0x26d41688015001a)) (q (w 0xa4c09a8ad2803b 0x33f45ae84870232 0x5245ae4021801a 0x45c3c5402d99fa) (w 0xe2026c039002a 0x26d41688021005a 0x76008801d005b 0x1e1202cc14d0019)))) (q (q (q (w 0x26dc01c8059091a 0xb4168800d011e 0x76008801d05e2 0x212016c4790019) (w 0x1c7c0d98bd10766 0x414515812f0152 0xb42c784e107b6 0x54006803d016a)) (q (w 0x1234006402d85a2 0xf4296801a80bb 0x174168803901a2 0x4400e802d0a72) (w 0x6e1688015016a 0x4400d82f100b1 0xb429c82d10072 0x2b4a00dc9b5003a))) (q (q (w 0x243433f4059890e 0x5cc279881a80bb 0x21a40268425091a 0x172026c60b0072) (w 0x176068812d0b46 0x5243dc863d1035 0x174174862d0aaa 0x182c0268293029e)) (q (w 0x6c010803901a2 0xb44006803d0022 0x10943f88a7c809b 0x17201fc869007e) (w 0x34c37e803f0526 0x15f41ea803901a2 0x6c01080890b22 0xb4400a80b50022))))) (q (q (q (q (w 0x1be43778b2c80bb 0x1ed201fc869007e 0xee2034c3f514fa 0x1a424686f5084a) (w 0x168c01f8293029e 0x15f41ea805d00ee 0xe406885910112 0x2d4008801b0042)) (q (w 0xfe1688015001a 0xcc4197872f0521 0x50c35788d71012 0x2d741498bed02f6) (w 0x18bc30d852d0aca 0xb44010803901a2 0x3404283a703c6 0xa4c46c405d807a))) (q (q (w 0x18b42f58b5d08c6 0x2141d3805d05d2 0x13401f8bd10aae 0xf405a80210072) (w 0x441688015001a 0x6e00d801d0a22 0xd54246858f0c89 0x230c042401d8c16)) (q (w 0x344400d89b48043 0x6e01e800d031e 0x6a01fc5571049 0x7dc09d401b80be) (w 0x1362ab853f0a7a 0xf4006818f0035 0x17604580b48037 0x745d981711761)))) (q (q (q (w 0x35c0728599154a 0xb4402e4069993e 0x54034803d002a 0x1a600d803d001a) (w 0x1ae00c85390919 0x2f442c8808901f9 0x44439986f10042 0x74040806b1996)) (q (w 0x38c2bf8599154a 0xf40068015193e 0x206a00ec01b0216 0x182c24680a3008e) (w 0x1a402e801c8043 0x6c01e82d1002a 0x2e42aa8584803b 0x842ac80e50b22))) (q (q (w 0x11e00c885b009a 0x15e451580510ee1 0x86010858f064a 0xfc2ac85a501c9) (w 0x3416880470042 0x5400d8019007a 0x1662010c01d11de 0x6c006805f00d6)) (q (w 0x1143ef403f802a 0x10942d285a3193e 0x84288803f11aa 0x7443588ef0526) (w 0x63c00d810b0aca 0x12d200dc03d001a 0x35c360401d8aaa 0x13ac19280c91456)))))) (q (q (q (q (q (w 0x2e2010c4f90b1e 0x704072857b003a 0x163c27c401d8042 0x4841ac40219456) (w 0x1a6c41186e3005a 0xb4400e801509f2 0xf400d84d90042 0xf6c27c402d801a)) (q (w 0x6c26c802d0e3e 0x13ac27c402d801a 0x6a010cbd10042 0x6a01fc00d09f2) (w 0x118a022c00d08fe 0x5405a8085074e 0xe408e87330de2 0x13ac2c786430bd6))) (q (q (w 0x74288802d007e 0x34168803d0036 0x70c3718359024e 0x74010803f09d6) (w 0x54168803d001a 0x1d8200ec0450036 0x33f45ae8c9f0c52 0x17ac23f8039118e)) (q (w 0x1b8c53e883b065a 0x74032803f09d6 0x34168801b005a 0x166422b89048037) (w 0x760ae80190afe 0x2d0a010c2e912f9 0x123422889a30932 0x11e401c80d10042)))) (q (q (q (w 0x183400e8b5d136a 0x150c1d483a7074a 0x35c05b8ca90d82 0x2da42ce80c9193e) (w 0x6c00682d1002a 0x11e4660401d807a 0x7601e800d003a 0x285c06180db035d)) (q (w 0x216c04387270e46 0x7435583db064a 0x2b4a00ec01b007a 0x26ec4da8201091a) (w 0x5464f8cff16ba 0x86463800d0036 0x21943e980e30201 0x152a016c01510d6))) (q (q (w 0x296c3cc80e10026 0x11e42a786fb0ae2 0x3437d80208027 0x14221403f807a) (w 0x2b427f803b018a 0x11642a583d113ba 0x15c452d87990446 0x153c23c8013007e)) (q (w 0x3416880150042 0x4e00e803d0036 0x764da820100b1 0x327c67f8b5d1376) (w 0x8600d800d002a 0x34402a899d032d 0x33fc5ae89b50526 0x2dd42718c9f154a))))) (q (q (q (q (w 0xb4400a80210072 0x294446380130036 0x4e01e800d0026 0x8ec031811900f5) (w 0x33fc4dd89b504be 0x159400a8cfd1a22 0x8664f801b16ba 0x4468881711369)) (q (w 0x231c0098021193e 0x96c24382ca8077 0xb401c403f9506 0x3401e82d1007e) (w 0x21ac00a88610076 0x4c434801b10f6 0xb840f4402d993e 0x221444a888310fe))) (q (q (w 0x1a1a01fc0150faa 0xf401d87ef01e2 0xe2022c00d0036 0x8043ca84870202) (w 0xb443ee88d5115a 0x13625f8834808f 0x4dc3cb84870071 0x11c02687df0402)) (q (w 0x6c168803f008a 0x3401e803b0026 0xb664f802d0526 0xb464f80f10afd) (w 0x3401e803b002a 0xb400d8302805b 0x22bc5108834807f 0xfc4e980b10b62)))) (q (q (q (w 0x6c006803d002a 0x104016803b0026 0x4e01e8015005a 0x231c4dd8c9f0039) (w 0x3400d8b5d19fe 0x16e431c401d802a 0x1c343ab804b0a12 0x200409280570de6)) (q (w 0xbac06885a31162 0xb614983350286 0x23f445c86a30371 0xbac177802d102e) (w 0xcd414985650286 0xee64f89b4805b 0x7401c821d005a 0x26ec6888cff05a2))) (q (q (w 0x6c009852d16ba 0x764638015007a 0x8e400e88c70041 0x76009803d001a) (w 0x344446381710075 0x3411c801d0022 0x2b4a009c013007a 0x33fc4da82010926)) (q (w 0x34009801b16ba 0x180a00dc05f0022 0x6c006803d0a9e 0x12421840138026) (w 0x3407f80cd0a2a 0x6e168803d0026 0x33f467f81751265 0x544dd801b013e))))))) (q (q (q (q (q (q (w 0x354168800d0546 0x4c2b28beb16ba 0x231c64f88c7007a 0x762ce80c88037) (w 0x2fac00881711a21 0x6c01e80130aca 0x1cac1fd4011993e 0x540088003193e)) (q (w 0xf4009801b02ba 0xf8409580868023 0x4240e0801c8043 0x24c1ed83a50aaa) (w 0x1454151806f0042 0xe840e388f0803b 0x24457c84410552 0x2404d40218a2a))) (q (q (w 0x1628a8021000a 0x44002801d0169 0xa8c00a801b0032 0x4c168803d001a) (w 0x140118028800b 0xf400680130a2a 0x2732004c59f000b 0x327c00280150002)) (q (w 0x340028c08801b 0x4606e80ee801b 0x182c5d082e9185d 0x35c29f8651039e) (w 0x4e2a780650a26 0x1ac200dc0051211 0x763c580cb0d2a 0x27bc359874b0f29)))) (q (q (q (w 0x11e401c801d0026 0xb543cc87e10b2a 0x30bc1e482e9061a 0xe9c328860b03e6) (w 0x33c29e80e9039e 0x1416885130a7e 0x24006854f00ca 0x760028cbc8027)) (q (w 0x860028015198d 0x3c22887990d1d 0x2e7c14581cf12de 0x153c58a82e91262) (w 0x3e16880110072 0x12e41f884b106ed 0x41c20f84490776 0xc5423485070a16))) (q (q (w 0x1bc43848953158e 0xdec00786b30cc2 0x327c099802101a2 0xba430d80650c5e) (w 0xb44008803917fa 0x4c58a8005003a 0x34004801b0a9e 0x7141868348801f)) (q (w 0xb64065828b0f3a 0x76174806505ba 0x264436280310701 0x16ac446824f003a) (w 0xba40088039001e 0x6c2a78013162a 0x2400282d1002a 0x2ea427c400f801a))))) (q (q (q (q (w 0x34004800f0036 0x46009801a801f 0x4e1cd87990f55 0x13e40578c9f0b31) (w 0x442fe8013091a 0x34007801b0a9e 0x3e0048005002a 0x2b2c32880350e6d)) (q (w 0x462a7823907fe 0x80466084871059 0x2400d800d0a26 0x331c4e6800f19ee) (w 0x4e0028cbd002a 0x339c00980950021 0x331c5fe8cbd009a 0x24002801519ee))) (q (q (w 0x327c006801b001e 0x16a464f8b828023 0x1400a80110066 0x3302008c0051812) (w 0x99a009c51308fe 0x3d4234844b077e 0x1d3c33984670c6a 0x1b1436386c9134a)) (q (w 0x32c0ae83351312 0x160c01c882d05e2 0xfa423f84930562 0x3dc37d85270a1e) (w 0x12242e683a504b6 0x331c65e80130472 0x4409c8c0919ee 0x6c006861b0a9e)))) (q (q (q (w 0xb440028009001e 0x31d43e84005802a 0x2600a8001000a 0x8aa006c005017d) (w 0x3e4638c75000a 0x43ec85b10011 0x140f84001802a 0x32004c73918ea)) (q (w 0x5c0334011823e 0x4004800d001e 0x33040218a5a8027 0x20d461b84b90106) (w 0x16c442488af117e 0x440098c090206 0x1400a800d0162 0x4600780090002))) (q (q (w 0x3c008807d0019 0x11fc008c0090002 0x180c28940138002 0x42a780131982) (w 0x4e008800f0012 0xffc328864d003d 0x40078239000a 0x177c23882e68037)) (q (w 0x194461781f5155e 0x6c08d864d035a 0x8e42e6847f104a 0x42a780110026) (w 0x32004c00f0012 0x2600487d90b62 0x24008c0750131 0x4e4e5800d002a)))))) (q (q (q (q (q (w 0x7cc05e805b02a1 0x125430b87db091a 0x542cc8aa5060e 0x14004801f02ba) (w 0x3c00980170a9e 0x330428986030002 0x42a780090032 0x15fa009c00f0026)) (q (w 0x194200bc0150166 0x3043268053040e 0xfec1328b830b32 0x57400f80170026) (w 0x1400a80010012 0x16c467c4001801e 0x60008005001a 0xa7c0004005862e))) (q (q (w 0x361a280008013 0x2007c3650001 0xda400040138e4a 0x5e1948000802b) (w 0x200cc35d0001 0x844000401b8f06 0x61538000803b 0x2662002c0050565)) (q (w 0x1ad45cf800500e6 0x2eb4009400581a2 0x8639c8012803f 0x162424785eb1275) (w 0xa660480128047 0x2fda016c7190025 0x2664011800d11a6 0x1d45d68067117a)))) (q (q (q (w 0xb401080190026 0x162437d802900ca 0x4c46380210052 0x8e4638012801b) (w 0x34018c7930025 0x9244c7814a801b 0x231c2a7883f049e 0x1d4010801910fe)) (q (w 0x266407540338026 0x1d445e801910fe 0x1d401983d70492 0x4c38c8013001a) (w 0xce00c8bac801b 0xc4009800d1811 0xcc009400d801e 0xc41b980108063))) (q (q (w 0x54016800d0026 0x2c00080e6801b 0x143c940018a2a 0x73c1d384690de6) (w 0x14541e683fd018e 0x1601c800d0026 0x37a000c0250001 0x8c39c800d0262)) (q (w 0x3304011400b8026 0x4600680010a2a 0xe7400385531269 0x145400e851d0142) (w 0x20040f68790800f 0x1b3434486771162 0x119c379806d00ea 0x231c00f8007083e))))) (q (q (q (q (w 0x16640088789000a 0xe41e6800b0026 0x16006800105ea 0x341e6807f0025) (w 0x2adc0048640800f 0x27449a83a50aa6 0xc003801d0d56 0x4c28a8001000a)) (q (w 0x30240078021001a 0x600c80150026 0x1651e8017156d 0x4c355809d0749) (w 0x1c0068515000a 0x9a002c021001e 0x6a003c013000e 0x3407c8b1304b2))) (q (q (w 0x3406f40098b12 0x1c0028009009e 0x84006802e8013 0x93c0154007800e) (w 0x22bc4cc88bd006e 0x24002801300ea 0x1e4c0068515000e 0x3c01680210026)) (q (w 0x4c0308000800b 0xc0104007800a 0xe002800d000e 0x4a002c9d30025) (w 0xc00281710e2e 0x16006801301f6 0x4c03a866d0571 0xc1fd80050002)))) (w 0xa4006801301f6 0x19002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h95 h97 h103 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3993 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R Z1955 u104 104),Z2995⟩,⟨⟨Z393,Z4068,Z393,Z393⟩,Z1225,(R u108 Z2256 108),Z3460⟩,⟨⟨(R u108 Z606 108),Z4148,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1427,Z2435,Z3756⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z2067,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4091,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨⟨Z648,Z4165,Z648,Z648⟩,(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨Z822,(R u98 Z1739 98),(R u63 (R u55 Z2811 55) 63),Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4033,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R Z2112 u97 97),Z3223⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),Z2333,Z3602⟩,⟨Z706,Z1516,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R u55 Z2869 55),Z3956⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4050,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1196,(R u98 Z2163 98),Z3337⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,(R u95 Z1378 95),Z2363,Z3652⟩,⟨Z779,(R u127 (R u95 Z1588 95) 127),Z2697,Z3899⟩,⟨Z964,Z1898,Z2948,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R u55 Z1970 55),Z3003⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4072,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1229,(R u108 Z2261 108),Z3467⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,Z1432,(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z807,(R Z1658 u128 128),Z2781,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2083,Z3112⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,Z2307,Z3559⟩,⟨Z657,(R u95 Z1485 95),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1751,(R u63 (R u55 Z2820 55) 63),Z3942⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4038 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u55 (R u7 Z1139 7) 55),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u82 Z1331 82),Z2341,Z3616⟩,⟨Z719,Z1536,Z2653,Z3866⟩,⟨(R u82 Z912 82),(R u108 (R u98 Z1827 98) 108),(R (R Z2908 u104 104) u119 119),Z3960⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4055,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1202,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3385⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,Z1394,Z2368,Z3706⟩,⟨Z783,(R u127 (R u95 Z1595 95) 127),(R u55 Z2704 55),Z3903⟩,⟨(R u18 Z974 18),Z1905,(R (R Z2964 u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z1058,Z2016,Z3012⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1247,(R u108 Z2267 108),Z3493⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,Z1438,Z2488,Z3771⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2788,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u82 Z1107 82),Z2093,Z3196⟩,⟨⟨Z471,(R Z4106 u103 103),Z471,Z471⟩,Z1288,(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨Z670,Z1502,(R u55 Z2606 55),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,(R u63 (R u55 Z2826 55) 63),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,(R u108 (R u98 Z2145 98) 108),Z3318⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1341,Z2345,Z3632⟩,⟨Z723,Z1541,Z2679,Z3875⟩,⟨Z922,(R u108 (R u98 Z1840 98) 108),Z2912,Z3964⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4059,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1214,(R u108 Z2205 108),Z3432⟩,⟨⟨(R Z588 u44 44),Z4138,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1400,Z2374,Z3722⟩,⟨Z787,(R u95 Z1600 95),Z2732,Z3908⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2969,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1069,Z2021,Z3017⟩,⟨⟨(R u1 Z423 1),Z4081,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1259,(R u108 Z2271 108),Z3505⟩,⟨⟨Z634,Z4161,Z634,Z634⟩,(R (R Z1469 u31 31) u61 61),(R Z2538 u97 97),Z3794⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2795,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4029,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1115 82),Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z486,(R Z4110 u103 103),Z486,Z486⟩,(R u18 Z1299 18),Z2329,Z3591⟩,⟨Z699,Z1509,Z2624,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u55 Z2862 55),Z3951⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,(R (R Z1178 u71 71) u119 119),(R u108 (R u98 Z2154 98) 108),Z3325⟩,⟨⟨Z545,Z4126,Z545,Z545⟩,(R (R Z1363 u31 31) u59 59),Z2358,Z3639⟩,⟨(R (R Z747 u31 31) u47 47),Z1547,Z2690,Z3881⟩,⟨Z953,Z1875,(R (R Z2935 u59 59) u61 61),(R Z3969 u103 103)⟩⟩,⟨⟨⟨Z353,Z4063,Z353,Z353⟩,Z1218,(R u108 Z2252 108),Z3445⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,Z1407,Z2378,Z3737⟩,⟨Z791,(R Z1627 u31 31),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2990,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u55 Z1961 55),Z2997⟩,⟨⟨(R Z400 u71 71),Z4069,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1226,(R u108 Z2257 108),Z3462⟩,⟨⟨(R u108 Z611 108),Z4149,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1428,Z2450,Z3758⟩,⟨Z796,(R u95 Z1635 95),Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1082 18),Z2070,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z823,(R u98 Z1740 98),(R u63 (R u55 Z2814 55) 63),Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R u82 Z1323 82),Z2335,Z3613⟩,⟨Z711,Z1525,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),Z2898,Z3957⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4051,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1197,Z2170,Z3339⟩,⟨⟨Z556,Z4131,Z556,Z556⟩,Z1381,Z2364,Z3670⟩,⟨Z780,(R u127 (R u95 Z1589 95) 127),Z2699,Z3900⟩,⟨Z970,(R (R Z1900 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R u55 (R u7 Z1974 7) 55),Z3004⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4073,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,Z1235,(R u108 Z2262 108),Z3488⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1433,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3763⟩,⟨Z810,(R u34 (R u1 Z1663 1) 34),Z2782,Z3924⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4022 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2086,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z450 65),(R Z4103 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1283,Z2309,Z3560⟩,⟨Z659,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3824⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,(R u63 (R u55 Z2821 55) 63),Z3943⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u55 Z1142 55),(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u82 Z1332 82),Z2342,Z3618⟩,⟨Z720,Z1538,Z2668,Z3868⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4056,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1205,(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨⟨Z564,Z4135,Z564,Z564⟩,Z1395,Z2369,Z3716⟩,⟨Z784,(R u127 (R u95 Z1597 95) 127),Z2710,Z3904⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1059,Z2017,Z3013⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,(R u108 Z2268 108),Z3495⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,Z1440,Z2511,Z3773⟩,⟨Z815,(R u34 Z1719 34),Z2789,Z3929⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,(R u82 Z1109 82),Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z472,(R Z4107 u103 103),Z472,Z472⟩,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨Z671,Z1503,(R u55 Z2607 55),Z3840⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R u55 Z2829 55),Z3947⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,(R u95 Z1157 95),(R u98 Z2148 98),Z3319⟩,⟨⟨Z539,Z4123,Z539,Z539⟩,Z1344,Z2354,Z3633⟩,⟨Z724,Z1542,Z2680,Z3876⟩,⟨Z940,(R u98 Z1841 98),Z2922,Z3965⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4060,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1215,Z2211,Z3434⟩,⟨⟨(R Z589 u44 44),Z4139,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1401,Z2375,Z3724⟩,⟨Z788,Z1606,Z2733,Z3909⟩,⟨Z995,(R u34 Z1917 34),Z2977,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1070,Z2029,Z3071⟩,⟨⟨(R u1 Z424 1),Z4083,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1260,(R u108 Z2273 108),Z3510⟩,⟨⟨Z643,Z4162,Z643,Z643⟩,(R (R Z1470 u31 31) u61 61),(R Z2539 u97 97),Z3795⟩,⟨Z819,(R u98 Z1735 98),Z2804,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4030,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1119 82),Z2103,Z3220⟩,⟨⟨Z489,(R Z4111 u103 103),Z489,Z489⟩,(R u18 Z1305 18),Z2330,Z3593⟩,⟨Z701,Z1510,Z2630,Z3854⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R u55 Z2863 55),Z3952⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,Z1182,(R u108 (R u98 Z2157 98) 108),Z3327⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,(R (R Z1364 u31 31) u59 59),Z2359,Z3641⟩,⟨(R (R Z772 u71 71) u111 111),Z1548,Z2691,Z3895⟩,⟨Z961,Z1886,(R (R Z2938 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4064,(R u7 Z354 7),(R u7 Z354 7)⟩,Z1222,(R u108 Z2253 108),Z3451⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,Z1413,Z2379,Z3739⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2991,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u55 Z1964 55),Z2998⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4070,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1227,(R u108 Z2258 108),Z3463⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,Z1429,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3759⟩,⟨Z797,(R u95 Z1640 95),Z2773,Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2076,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1277,(R (R Z2300 u47 47) u61 61),Z3547⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,Z1478,(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2815 55) 63),Z3939⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4035,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,(R u82 Z1325 82),Z2337,Z3614⟩,⟨Z714,Z1533,Z2647,Z3863⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4053 u103 103),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3341⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,(R u95 Z1384 95),Z2365,Z3697⟩,⟨Z781,(R u127 (R u95 Z1592 95) 127),Z2700,Z3901⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,(R u55 (R u7 Z1977 7) 55),Z3007⟩,⟨⟨(R Z405 u104 104),Z4074,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1236,(R u108 Z2265 108),Z3489⟩,⟨⟨Z624,Z4155,Z624,Z624⟩,Z1436,(R u108 Z2474 108),Z3764⟩,⟨Z812,(R u34 (R u1 Z1666 1) 34),Z2783,Z3925⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4104 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨Z663,Z1500,Z2594,Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,(R u63 (R u55 Z2823 55) 63),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u55 (R u7 Z1145 7) 55),(R u34 Z2135 34),(R Z3229 u128 128)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,(R u82 Z1334 82),Z2343,Z3619⟩,⟨Z721,Z1539,Z2670,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4057,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1211,(R u108 Z2198 108),Z3415⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1398,Z2370,Z3718⟩,⟨Z785,(R u127 (R u95 Z1598 95) 127),(R u55 Z2712 55),(R Z3906 u103 103)⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z2966,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2019,Z3015⟩,⟨⟨(R u1 Z420 1),Z4078,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R u108 Z2269 108),Z3496⟩,⟨⟨Z632,Z4159,Z632,Z632⟩,Z1441,Z2525,Z3774⟩,⟨Z816,(R u34 Z1720 34),Z2793,Z3930⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,(R u82 Z1113 82),Z2097,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4108 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1293 18),(R Z2327 u125 125),Z3579⟩,⟨Z694,Z1504,(R u55 Z2613 55),Z3841⟩,⟨(R u18 Z890 18),(R (R Z1794 u97 97) u103 103),Z2859,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z275,Z4044,Z275,Z275⟩,(R u95 Z1160 95),(R u98 Z2151 98),Z3321⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,Z1355,Z2356,Z3635⟩,⟨(R u7 Z729 7),Z1545,Z2681,Z3878⟩,⟨Z950,Z1852,(R (R Z2933 u59 59) u61 61),Z3966⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4061,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1216,(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨(R Z590 u44 44),Z4140,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1403,Z2376,Z3733⟩,⟨Z789,Z1617,Z2736,Z3911⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2978,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2031,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4085,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,(R u108 Z2275 108),Z3521⟩,⟨⟨Z645,Z4163,Z645,Z645⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨Z820,(R u98 Z1736 98),Z2805,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4031,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1120 82),Z2106,Z3221⟩,⟨⟨Z497,(R Z4112 u103 103),Z497,Z497⟩,(R u82 Z1316 82),Z2331,Z3595⟩,⟨Z703,Z1513,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R u55 Z2865 55),Z3954⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4048,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1191,(R u108 (R u98 Z2158 98) 108),Z3328⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,(R (R Z1366 u31 31) u59 59),Z2361,Z3644⟩,⟨Z777,(R u127 (R u95 Z1583 95) 127),Z2692,Z3896⟩,⟨Z962,Z1887,Z2946,Z3971⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4065,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1223,(R u108 Z2254 108),Z3452⟩,⟨⟨(R u108 Z600 108),Z4145,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1414,Z2380,Z3741⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),Z2992,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u55 (R u7 Z1968 7) 55),Z3001⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4071,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,Z1228,(R u108 Z2259 108),Z3465⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1430,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3760⟩,⟨Z805,Z1643,Z2776,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1088 18),Z2080,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z654,(R u95 Z1484 95),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u63 (R u55 Z2817 55) 63),Z3940⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u55 Z1136 55),Z2117,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R u82 Z1329 82),Z2339,Z3615⟩,⟨Z718,Z1535,Z2652,Z3864⟩,⟨(R u82 Z910 82),(R Z1824 u44 44),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4054,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1200,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3384⟩,⟨⟨Z559,Z4133,Z559,Z559⟩,(R Z1391 u123 123),Z2367,Z3704⟩,⟨Z782,(R u127 (R u95 Z1594 95) 127),(R u55 Z2703 55),Z3902⟩,⟨(R u18 Z972 18),(R (R Z1904 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1053,Z2013,Z3010⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R u108 Z2266 108),Z3491⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,Z1437,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3765⟩,⟨Z813,(R u34 (R u1 Z1668 1) 34),Z2787,Z3926⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u82 Z1103 82),Z2091,Z3177⟩,⟨⟨Z455,(R Z4105 u103 103),Z455,Z455⟩,Z1287,(R Z2324 u111 111),Z3574⟩,⟨Z665,Z1501,(R u55 Z2601 55),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,(R u63 (R u55 Z2824 55) 63),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u55 (R u7 Z1148 7) 55),(R u34 Z2137 34),Z3317⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,Z1337,Z2344,Z3620⟩,⟨Z722,Z1540,Z2678,Z3874⟩,⟨Z917,(R u108 (R u98 Z1839 98) 108),(R (R Z2911 u104 104) u128 128),Z3963⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4058,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1212,(R u108 Z2200 108),Z3417⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,Z1399,Z2371,Z3719⟩,⟨Z786,(R u127 (R u95 Z1599 95) 127),(R u55 Z2716 55),Z3907⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2968,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1065,Z2020,Z3016⟩,⟨⟨(R u1 Z421 1),(R Z4079 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,(R u108 Z2270 108),Z3498⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1447,(R Z2537 u97 97),Z3793⟩,⟨Z817,(R u34 Z1723 34),Z2794,Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4028,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2100,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4109 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z695,Z1508,Z2623,Z3848⟩,⟨(R u18 Z894 18),(R (R Z1795 u97 97) u103 103),(R u55 Z2860 55),Z3950⟩⟩,⟨⟨⟨Z282,Z4045,Z282,Z282⟩,(R u95 Z1166 95),(R u98 Z2152 98),Z3323⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,(R Z1362 u31 31),Z2357,Z3637⟩,⟨(R u7 Z735 7),Z1546,Z2682,Z3879⟩,⟨Z952,Z1866,(R (R Z2934 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4062,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1217,(R u108 Z2250 108),Z3439⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,Z1404,Z2377,Z3735⟩,⟨Z790,Z1618,Z2745,Z3912⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2989,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1268,Z2276,Z3524⟩,⟨⟨Z646,Z4164,Z646,Z646⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z821,(R u98 Z1737 98),(R u63 (R u55 Z2808 55) 63),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4032,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1121 82),Z2109,Z3222⟩,⟨⟨Z498,(R Z4113 u103 103),Z498,Z498⟩,(R u82 Z1319 82),Z2332,Z3596⟩,⟨Z705,Z1515,(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R u82 Z903 82),(R u34 Z1803 34),(R u55 Z2866 55),Z3955⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4049,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1192,(R u98 Z2160 98),Z3333⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,(R (R Z1367 u31 31) u59 59),Z2362,Z3651⟩,⟨Z778,(R u127 (R u95 Z1586 95) 127),Z2696,Z3897⟩,⟨Z963,Z1888,Z2947,Z3972⟩⟩,⟨⟨⟨Z391,(R Z4067 u103 103),Z391,Z391⟩,Z1224,(R u108 Z2255 108),Z3456⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1424,Z2381,Z3745⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),(R Z2751 u125 125),Z3916⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z2994,Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
