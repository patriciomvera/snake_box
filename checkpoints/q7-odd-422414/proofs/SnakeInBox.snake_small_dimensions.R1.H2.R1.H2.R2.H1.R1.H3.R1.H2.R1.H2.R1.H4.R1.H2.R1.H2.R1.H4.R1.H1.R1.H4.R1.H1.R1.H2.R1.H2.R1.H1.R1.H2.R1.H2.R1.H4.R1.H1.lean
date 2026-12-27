import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2081626 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630469667) (lf 90119) (lf 90119)) (lf 827445) (lf 15638012041) (lf 134706483716307)) (node (node (lf 25840603766799) (lf 128656685744206) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 941365585509941392) (lf 3391773)) (node (lf 47830836371463) (lf 12550824083) (lf 977398781112287384) (lf 3424599)) (node (lf 8117288054694580748428) (lf 12685107357) (lf 127558517047462) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 105564793733166) (lf 2617434119) (lf 2617434119)) (lf 1384615) (lf 1053962173263995018) (lf 16443416757)) (node (node (lf 96217938927759) (lf 131956025983066) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 7852433491) (lf 3309863)) (node (lf 48929945346057) (lf 16443154581) (lf 14698569883) (lf 3490145)) (node (lf 720663361889681550) (lf 106115489988768) (lf 9150666052578913616040) (lf 15369175064))) (node (node (node (lf 92918464454791) (lf 119859250413626) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 15906480269) (lf 16376496348)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 5973401671) (lf 3522875)) (node (lf 50031738724379) (lf 16711688373) (lf 1794255) (lf 3375473)) (node (lf 53330676293661) (lf 1876181) (lf 13429720636300764741676) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 133053792796736) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 53331750412361) (lf 3383707)) (node (lf 12013756563) (lf 132504104607913) (lf 53332287348761) (lf 3162439)) (node (lf 102815008776331) (lf 103366643826842) (lf 13060808269526108487714) (lf 83572547584016)) (node (lf 864779649745617040) (lf 5436416071) (lf 1657386792527921200) (lf 10604027934)))) (node (node (node (node (lf 1138823) (lf 1876003) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 58829979639883) (lf 134156727894226)) (node (node (lf 43432789794827) (lf 119861129461846) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 63228026183699) (lf 3408159)) (node (lf 118207768879251) (lf 8929061900174174208146) (lf 1794139) (lf 3359067)) (node (lf 8117414157133615890572) (lf 12953559213) (lf 66528037642313) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 119858445107246) (lf 11208302727) (lf 11208302727)) (lf 1368199) (lf 5436448781) (lf 942167)) (node (node (lf 96217938911367) (lf 15704342624) (lf 96217938911367) (lf 96217938911367)) (lf 96768768655502) (lf 14564368595) (lf 3359023)) (node (lf 10330573015638421438472) (lf 12013854871) (lf 53332555817037) (lf 3342691)) (node (lf 35736342749213) (lf 811075) (lf 1630362445917470762) (lf 136349643374616))) (node (node (node (lf 900812294652559497) (lf 131953878499386) (lf 900812294652559497) (lf 900812294652559497)) (lf 1400875) (lf 1504246261309063182) (lf 134156258083004)) (node (node (lf 1543675923) (lf 136355548954736) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 5839151127) (lf 3375425)) (node (lf 50029859659787) (lf 16711491737) (lf 1695903) (lf 3539313)) (node (lf 53330676293649) (lf 47834057990151) (lf 132507057873069) (lf 133051376877596))) (node (node (node (lf 1155085) (lf 14630469699) (lf 1155085) (lf 1155085)) (lf 129205167022219) (lf 62128917192781) (lf 3211535)) (node (lf 10182981059645553156114) (lf 8855234388183685070992) (lf 66526963769417) (lf 3162443)) (node (lf 8043618172539944263826) (lf 35738222026805) (lf 827491) (lf 10939924496)) (node (lf 811043) (lf 5973352521) (lf 132507057856689) (lf 133051511095326)))) (node (node (node (node (lf 1335435) (lf 15704809578) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 129206509478091) (lf 2007157)) (node (node (lf 81605370651179753903570950) (lf 128657222615126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 26941189349391) (lf 133604958691475) (lf 3522847)) (node (lf 14429659287) (lf 1482931) (lf 1558296054712647754) (lf 3490139)) (node (lf 1288047087694594062) (lf 7084401006900703232156) (lf 16175145161) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 14832738507) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 14832836821) (lf 3522863)) (node (lf 10805780617) (lf 2039989) (lf 12839352759550854397980) (lf 3359083)) (node (lf 53328528793625) (lf 827469) (lf 130307900137643) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 113262583201856) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 114912858267791) (lf 3227907)) (node (lf 3422773267) (lf 132503030849705) (lf 119311441748167) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 53332555735073) (lf 3342711)) (node (lf 88521357598865) (lf 113812943986823) (lf 16175177933) (lf 95668115193886))) (node (node (node (lf 95117487743115) (lf 16107044931) (lf 95117487743115) (lf 95117487743115)) (lf 1417261) (lf 101553901283135817486237712) (lf 3522833)) (node (lf 954862087250813074) (lf 1466419) (lf 136903762043093) (lf 3408207)) (node (lf 85837127537679366701088780) (lf 11658617006051033448476) (lf 1908965) (lf 9664225296)) (node (lf 1859747) (lf 14564270279) (lf 1085497268139327664) (lf 12482723875)))) (node (node (node (node (lf 2617319431) (lf 16241680498) (lf 2617319431) (lf 2617319431)) (lf 1324080283297005574) (lf 129206509461643) (lf 16443662549)) (node (node (lf 113809185431691) (lf 14630518874) (lf 113809185431691) (lf 113809185431691)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3309861)) (node (lf 14429708439) (lf 1482901) (lf 14832853203) (lf 3375457)) (node (lf 10805829783) (lf 175926223011872) (lf 15638012073) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 105565599039546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384615) (lf 15906513101) (lf 136905574121688)) (node (node (lf 114910844559501) (lf 16241279077) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 16443416725) (lf 3359035)) (node (lf 17044376608779) (lf 1384601) (lf 14832803997) (lf 3539307)) (node (lf 35736342732825) (lf 1745097) (lf 129758144315562) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 12885729344) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 13893165199) (lf 3350935)) (node (lf 12013707411) (lf 106114751766673) (lf 14430036119) (lf 3227973)) (node (lf 102814874558611) (lf 103916399648939) (lf 1585320401323098144) (lf 3187075)) (node (lf 106113677893777) (lf 13893165191) (lf 8855504637150434525356) (lf 113260301500446))) (node (node (node (lf 918828891648401546) (lf 119860592590926) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 132505178595473) (lf 3375385)) (node (lf 17044108140551) (lf 12148170899) (lf 136903762043033) (lf 3211601)) (node (lf 103914654638229) (lf 103916399665309) (lf 15638225063) (lf 9664462864)) (node (lf 434217) (lf 15638077641) (lf 1990771) (lf 13825064995))))) (node (node (node (node (node (lf 155655) (lf 14631067738) (lf 155655) (lf 155655)) (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 134706483716275)) (node (node (lf 43432789811215) (lf 131955220676686) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 1728595) (lf 3490077)) (node (lf 10256777027746147745798) (lf 16308986035) (lf 1117012018962530456) (lf 3539287)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 15570878630) (lf 133050571571216))) (node (node (node (lf 4764917767) (lf 11677491246) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 5436448843) (lf 9150688575524852891828)) (node (node (lf 113811198713999) (lf 133055537627226) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 5704933397) (lf 3162411)) (node (lf 10330320810210796666888) (lf 1466535) (lf 990912328639266970) (lf 3514795)) (node (lf 1318945) (lf 581699) (lf 1925227) (lf 128653061865496))) (node (node (node (lf 92919001391241) (lf 12483035194) (lf 92919001391241) (lf 92919001391241)) (lf 1384585) (lf 1695823) (lf 16376496316)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 48934106488855) (lf 3277117)) (node (lf 32437673615379) (lf 16711590041) (lf 1794207) (lf 3457393)) (node (lf 35736342700049) (lf 125358554317000) (lf 13429734148748914294828) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 136352327729216) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 62128917192783) (lf 3178761)) (node (lf 14161240211) (lf 132503030800529) (lf 66526426882073) (lf 3211591)) (node (lf 120409073868947) (lf 103366643761306) (lf 16309379299) (lf 85771570872336)) (node (lf 319523) (lf 5973286983) (lf 1657386792527724592) (lf 15369224222)))) (node (node (node (node (lf 1204359) (lf 1335397) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 50033081278475) (lf 134156727894194)) (node (node (lf 25840603750407) (lf 14362083414) (lf 25840603750407) (lf 25840603750407)) (lf 15906218125) (lf 102158438002440724053245970) (lf 3440927)) (node (lf 87421443301511) (lf 1482805) (lf 51133398278171) (lf 3391835)) (node (lf 1302559) (lf 12953559197) (lf 66528037642281) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 11677728814) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 7315628109) (lf 205616728391766)) (node (node (lf 113811198697607) (lf 16107044960) (lf 113811198697607) (lf 113811198697607)) (lf 96218677297294) (lf 14832804051) (lf 3408175)) (node (lf 88520954929289) (lf 11946737814) (lf 53332555816989) (lf 3178857)) (node (lf 53328528793629) (lf 696393) (lf 1630362445917274154) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 1504246261309030414) (lf 3162371)) (node (node (lf 1812111379) (lf 136355683172466) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 5839052823) (lf 3440961)) (node (lf 50031738740763) (lf 1116998272785121432) (lf 119861130412190) (lf 3252619)) (node (lf 88521357631641) (lf 12027628456416746422278) (lf 15906726093) (lf 136349911810076))) (node (node (node (lf 9887797121270329483274) (lf 786499) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 6862972516324592599178) (lf 62128917192777) (lf 3244303)) (node (lf 86321931657363) (lf 8855301943827497320592) (lf 53332287234073) (lf 3244363)) (node (lf 8043618172539944263818) (lf 35738222026797) (lf 860261) (lf 95667175669776)) (node (lf 1368227) (lf 7047094345) (lf 132506789224625) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 129207314784459) (lf 16712114419)) (node (node (lf 81605370723237347941498886) (lf 131955757547606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417126) (lf 133605092909203) (lf 3178789)) (node (lf 10671546515) (lf 12685058227) (lf 1558296054712647706) (lf 3539291)) (node (lf 1288047087694561294) (lf 1581121) (lf 16175145129) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 15906480331) (lf 136905641238745)) (node (node (lf 82209907356971112272592904) (lf 15705350250) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62125695688745) (lf 16443449557) (lf 3326257)) (node (lf 7969714099905612644488) (lf 1581225) (lf 14832853205) (lf 3391851)) (node (lf 35736342749201) (lf 827477) (lf 129207851638955) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 117660629778496) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 14027448463) (lf 3260675)) (node (lf 5570256915) (lf 106114751783057) (lf 14564384967) (lf 3547567)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 53332287299617) (lf 3424633)) (node (lf 106113677910161) (lf 14430052551) (lf 16175177901) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 16241279043) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 132505178595533) (lf 3178773)) (node (lf 1237015) (lf 63225878437907) (lf 119311441764505) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 1941733) (lf 113259361976336)) (node (lf 368675) (lf 15638012103) (lf 132506990543024) (lf 12483584058)))) (node (node (node (node (lf 4764803079) (lf 16643981347) (lf 4764803079) (lf 4764803079)) (lf 11745435815) (lf 129207314768011) (lf 16443662517)) (node (node (lf 87420906365063) (lf 14630559834) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510375) (lf 1744981) (lf 3326245)) (node (lf 14429642887) (lf 2007221) (lf 14832853195) (lf 3408225)) (node (lf 10805829775) (lf 1441187618913386528) (lf 136905372803273) (lf 119856968712216))) (node (node (node (lf 13745036271623) (lf 12482797626) (lf 13745036271623) (lf 13745036271623)) (lf 11342766217) (lf 14027432077) (lf 16443613405)) (node (node (lf 114910844690577) (lf 16242221170) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 9003002018649834406036) (lf 3391803)) (node (lf 32437673631771) (lf 2039977) (lf 14832738461) (lf 3244397)) (node (lf 53328528777241) (lf 1876169) (lf 129207784521898) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 15369502784) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 936862535504150670) (lf 3482023)) (node (lf 10403111059) (lf 132504104607917) (lf 972895731106496662) (lf 3260741)) (node (lf 102814874558603) (lf 102816351084699) (lf 1585320401323032608) (lf 3219847)) (node (lf 725166411895472272) (lf 14430036103) (lf 1974385) (lf 117658348077086))) (node (node (node (lf 918828892453707914) (lf 13825212494) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 132505178579089) (lf 3424537)) (node (lf 47830836387863) (lf 16308936883) (lf 136903762026649) (lf 3162451)) (node (lf 103914654638221) (lf 12685107381) (lf 15235342503) (lf 9664503824)) (node (lf 827433) (lf 14027399305) (lf 7718330451) (lf 13825761358))))) (node (node (node (node (node (lf 548871) (lf 786467) (lf 548871) (lf 548871)) (lf 1384611) (lf 1663051) (lf 134706483585203)) (node (node (lf 43433863553039) (lf 133054732320846) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 63228026200147) (lf 3522845)) (node (lf 87421443301523) (lf 16308920467) (lf 1117012018962432152) (lf 3211609)) (node (lf 8117414157133615939724) (lf 12953559221) (lf 15168225446) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 113261375242286) (lf 4765048839) (lf 4765048839)) (lf 1433767) (lf 6241755211) (lf 991347)) (node (node (lf 96217938911371) (lf 136354072559706) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 5973385237) (lf 3309867)) (node (lf 10330573015638421454868) (lf 1466519) (lf 1810525) (lf 3539297)) (node (lf 18144022470681) (lf 614467) (lf 59930564976683) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 15369453626) (lf 110511187435657) (lf 110511187435657)) (lf 1908905) (lf 43435743043599) (lf 16376365244)) (node (node (lf 7674638256168252850312) (lf 136355146301546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 5973401623) (lf 3326269)) (node (lf 50029859659795) (lf 12953395353) (lf 1761487) (lf 3482023)) (node (lf 53328528744465) (lf 1630279) (lf 16175177963) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 53331750412305) (lf 3244301)) (node (lf 14161436819) (lf 132504104607889) (lf 66526963769429) (lf 3293511)) (node (lf 120409073868939) (lf 102816283967642) (lf 1089999767986790562) (lf 86871082516496)) (node (lf 352291) (lf 7047028807) (lf 1657386792259289136) (lf 128653464518686)))) (node (node (node (node (lf 1335431) (lf 1876131) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 99739700883462732043010058) (lf 134156727763122)) (node (node (lf 43432789794823) (lf 14362124374) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3473695)) (node (lf 10671562903) (lf 4094074931) (lf 51133398212635) (lf 3440987)) (node (lf 17044242358287) (lf 12685058205) (lf 13282196222757233557544) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 6241755149) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 16241279072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1450033) (lf 16443416787) (lf 3457327)) (node (lf 10805780631) (lf 1581237) (lf 53332555767837) (lf 3211625)) (node (lf 18144022437905) (lf 827465) (lf 1630361895557480490) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 1504245711217672206) (lf 3187075)) (node (lf 1812127763) (lf 106114751783081) (lf 12617969311018801217558) (lf 3473729)) (node (lf 50031738707987) (lf 1531963) (lf 53332555800657) (lf 3277175)) (node (lf 88521357631633) (lf 12027664485213765386246) (lf 15906726061) (lf 10603487262))) (node (node (node (lf 9887797121271134789642) (lf 1876035) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8633859947400709554314) (lf 53331750363153) (lf 3457297)) (node (lf 99516339658901) (lf 8855301943827497287824) (lf 66526963769369) (lf 3293515)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 893029) (lf 102264245534736)) (node (lf 1400995) (lf 5436416009) (lf 132506990739664) (lf 11677319203)))) (node (node (node (node (lf 89070240874630) (lf 16107462768) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 129206375243915) (lf 136905641320661)) (node (node (lf 87420906365067) (lf 133055269191766) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417102) (lf 133605361344659) (lf 3195173)) (node (lf 14429642899) (lf 16443154611) (lf 1558296054712582170) (lf 3244381)) (node (lf 88521357615247) (lf 35738221944865) (lf 16712016073) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 7046766601) (lf 13758980237) (lf 16712114409)) (node (node (lf 82209907429036952849072140) (lf 16107044965) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622097) (lf 16443482325) (lf 3162419)) (node (lf 1269787) (lf 1581209) (lf 14832853197) (lf 3457387)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 129758144512202) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 119859653066816) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 3293443)) (node (lf 5570453523) (lf 132504104607919) (lf 14430134471) (lf 3178821)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3449251)) (node (lf 88521223381137) (lf 13490512007) (lf 132507057627309) (lf 105563719991326))) (node (node (node (lf 112710479126669) (lf 16643981379) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 114912858316945) (lf 3211543)) (node (lf 17044108140563) (lf 11289920812058490978322) (lf 136903762043081) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 2007269) (lf 117657408552976)) (node (lf 434211) (lf 13490512009) (lf 132506722107568) (lf 12886237248)))) (node (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 981897982156300426) (lf 16712114389)) (node (node (lf 96216999387271) (lf 15369715802) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 5973385299) (lf 3162407)) (node (lf 7895918115861830975622) (lf 12685058197) (lf 14832853147) (lf 3440993)) (node (lf 10671579287) (lf 175926222913568) (lf 136905372803241) (lf 10201333784))) (node (node (node (lf 9740205152083120300038) (lf 113262180548666) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 15906611405) (lf 16443482301)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 1761367) (lf 3473723)) (node (lf 50029859676187) (lf 2039961) (lf 995415378645057692) (lf 3342701)) (node (lf 35736342732817) (lf 1745101) (lf 1941613) (lf 119857237147676))) (node (node (node (lf 10403045515) (lf 128655746220096) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 1712209) (lf 3514795)) (node (lf 12013723795) (lf 132503030833297) (lf 1777753) (lf 3293509)) (node (lf 120409073885339) (lf 846779546229620890) (lf 1585320401054597152) (lf 3416479)) (node (lf 864779649745649816) (lf 963883583378350214) (lf 62129722695729) (lf 119857371365406))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 132505178546321) (lf 3522841)) (node (lf 47830433718279) (lf 102816485367955) (lf 136903761928345) (lf 3277139)) (node (lf 121508719763613) (lf 103916399599773) (lf 15571108038) (lf 15369109520)) (node (lf 434221) (lf 15638143177) (lf 7718330419) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335392) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 50033081294923) (lf 133605898215603)) (node (node (lf 25840603750411) (lf 136353267253326) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 63228026216531) (lf 3359007)) (node (lf 10268893331) (lf 133603213598867) (lf 1117012018828214424) (lf 3277145)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (lf 11745419399) (lf 7315497035) (lf 991319)) (node (node (lf 113811198697611) (lf 1876064) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688270) (lf 6241820693) (lf 3326251)) (node (lf 10330573015638421454856) (lf 1368215) (lf 53332555817045) (lf 3309923)) (node (lf 18144022470673) (lf 680003) (lf 1630362445917470794) (lf 133051108442136))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 1504246261309063238) (lf 15839494332)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 5839151175) (lf 3350935)) (node (lf 32437673615371) (lf 16711688361) (lf 1761439) (lf 3506545)) (node (lf 53330676293657) (lf 47834058006599) (lf 132507057873101) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 62127843434513) (lf 3326221)) (node (lf 7748434236364146507923) (lf 7084346957107568115856) (lf 53332287332377) (lf 3342663)) (node (lf 8043492070650799079562) (lf 1548349) (lf 1876069) (lf 9663963152)) (node (lf 417827) (lf 4899528713) (lf 132507057856721) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 15704342563) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 99740291179273090748661770) (lf 133605831098546)) (node (node (lf 43433863667727) (lf 15369683030) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 133605361361107) (lf 3490079)) (node (lf 10268893319) (lf 4094074901) (lf 50033349713947) (lf 3473755)) (node (lf 1288047087694594070) (lf 12684992669) (lf 16712081641) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 14027432139) (lf 8121032793)) (node (node (lf 7600842271574514024582) (lf 16643981408) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 35737416622125) (lf 14295916693) (lf 3506479)) (node (lf 10268876937) (lf 1482905) (lf 53332555702301) (lf 3342697)) (node (lf 35736342749209) (lf 696397) (lf 130307900334251) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 14027448519) (lf 3195139)) (node (lf 5570224147) (lf 97318524493969) (lf 14564384979) (lf 3506497)) (node (lf 50031738707979) (lf 33539064422427) (lf 53332555800609) (lf 3309943)) (node (lf 106113677910173) (lf 13893181639) (lf 130307900154029) (lf 10940039198))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 8633913990596238000266) (lf 62128917192721) (lf 3490065)) (node (lf 117108525703317) (lf 8855301943827363070096) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 1286173) (lf 35738221977629) (lf 1876195) (lf 105562780467216)) (node (lf 1466531) (lf 14027399367) (lf 132506990739632) (lf 11678277678)))) (node (node (node (node (lf 1006706695) (lf 16241279011) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 129207314800843) (lf 136905641320629)) (node (node (lf 96216999387275) (lf 136353804124246) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899384334) (lf 981902380739747986) (lf 3260709)) (node (lf 10671546503) (lf 1548469) (lf 1558295504352788506) (lf 3318163)) (node (lf 10805829787) (lf 175926223011888) (lf 16712016041) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 14832771277) (lf 16712016089)) (node (node (lf 82209907429036952849072136) (lf 16108003440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 14832803989) (lf 3309875)) (node (lf 17044376608787) (lf 2040001) (lf 14832853149) (lf 3506539)) (node (lf 53330676293663) (lf 1679561) (lf 129758144512170) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 12885688384) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 13893197967) (lf 3326211)) (node (lf 10403094675) (lf 132503030849681) (lf 14430134423) (lf 3195205)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3539321)) (node (lf 106113677893785) (lf 14430101703) (lf 15906480301) (lf 10603749406))) (node (node (node (lf 112711552966797) (lf 117661569302606) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 132505178595529) (lf 3277079)) (node (lf 47830433718291) (lf 12550840499) (lf 119311441666201) (lf 3539279)) (node (lf 121506840682651) (lf 12953559227) (lf 15638225095) (lf 119856431841296)) (node (lf 368681) (lf 14564335817) (lf 1085497268139327664) (lf 1335363)))) (node (node (node (node (lf 4764852231) (lf 102266258800686) (lf 4764852231) (lf 4764852231)) (lf 11745435815) (lf 1053955576194228362) (lf 16712114357)) (node (node (lf 113809185431687) (lf 128657491050586) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 6241820755) (lf 3211559)) (node (lf 1253401) (lf 16443220149) (lf 121510733439131) (lf 3473761)) (node (lf 10671579279) (lf 12953559217) (lf 136904835670185) (lf 10201374744))) (node (node (node (lf 84122371432583) (lf 117660227125306) (lf 84122371432583) (lf 84122371432583)) (lf 1450153) (lf 14832738445) (lf 15906611389)) (node (node (lf 7674566190327676371080) (lf 16644874360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 5973401683) (lf 3506491)) (node (lf 32437539397651) (lf 12953493657) (lf 1794263) (lf 3285391)) (node (lf 53328528777233) (lf 1876173) (lf 62129722712141) (lf 10469769244))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 53331750412365) (lf 3547567)) (node (lf 14161207443) (lf 106114751733905) (lf 66526963769431) (lf 3342661)) (node (lf 102815008776339) (lf 103366643826858) (lf 1859683) (lf 3383707)) (node (lf 864779649745649808) (lf 1646665) (lf 1657386792527921232) (lf 10603986974))) (node (node (node (lf 17043571204107) (lf 15369617486) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 1080978823360118984) (lf 3277083)) (node (lf 47830836371475) (lf 133603213615283) (lf 1117012018962530504) (lf 3342675)) (node (lf 6936696433977169445004) (lf 12685107373) (lf 15571108006) (lf 128652524994576)) (node (lf 827437) (lf 14564270217) (lf 7718199347) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23363bc82b91055 0x2082467c56d0b81 0x1dba468c2b90586 0x2346468876b056e) (w 0x221c469c463088d 0xf0a46ac8c9115e 0x1d7c34348d787ee 0x63c46dc6c911b3)) (q (w 0x237e3af86c891bb 0x232445584ed0f49 0x238e0a5818e91c3 0x22943f5884d036e) (w 0x239e06d836091cb 0xe74368c65f0da1 0xe7432e86ce91d3 0x4d41b048eb8d1e))) (q (q (w 0x1d4e3aa875291db 0xf0a477c5630af9 0x1d7c35448f189ee 0x23d60db855c91e7) (w 0x64c47bc8d90e31 0x1ae63af86b891f3 0x80c36e87170d31 0x7242ae48fb876a)) (q (w 0x23fe11c832a91fb 0xe74480c8df0d51 0x241611e85a09207 0x1a42483c75f0e81) (w 0x1d2c39d46918cbe 0x17061da85c10db2 0xaaa337c7230cdd 0x9241b1490984ca)))) (q (q (q (w 0x1aa40c88295026a 0x16d2485c6610d0e 0x4d41b1490d8c02 0x2446181835e921f) (w 0x1f1a489c2b70739 0x1a3248ac8a10a56 0xa4a48bc6ad0e8a 0xdb43e349199206)) (q (w 0x247631388c89237 0x218a48fc627115d 0x7142ae49218c4e 0x52c0c8492388de) (w 0x209a493c1b7124b 0xa52494c8370c4e 0x1f443e9892b849e 0x6dc0d98778925b))) (q (q (w 0x24c6364839c925f 0x24ce0f783070029 0x24d631285631145 0xbd434987590d69) (w 0x162c2f046b58406 0xa402342b38566 0xa9c03085b8926f 0x24e612d82cb0b92)) (q (w 0xe640c8836711d9 0x198432d86c90d1a 0x190a330c6a90d5a 0x1b22354c27d0502) (w 0x17142f648ed8d72 0x24f6112857e9277 0x218c42f88210b1e 0x2506309860c927f))))) (q (q (q (q (w 0x250e1cd88db0325 0x20e24a2c33f0429 0x524a3c38b0702 0x1c8c39049498ffe) (w 0x156c4a6c6cf1297 0x1bca4a8c39b129f 0x1c8c37a46f38e8a 0x23dc2ad46f58d5e)) (q (w 0x25563af870892a7 0x197435f49578e32 0x1aee3ae86ba92b3 0x210a4acc9590e21) (w 0x200c00a495b8702 0x1fd63fa80149007 0x52403c8070029 0x93c3f247f38fe6))) (q (q (w 0x191c14283a092bb 0xd144a2495f8712 0x23c627988f0928b 0xe6a4b0c2250549) (w 0x196c3564963929a 0x259636682970d5b 0x5a60b5800f02d1 0x5ae1e1880d0029)) (q (w 0x1902406c2f106a5 0x1c024b3c5730aea 0x241c34347018eaa 0x1ac632f86b08d0f) (w 0xe244b4c2c70741 0x25b6112832a92d7 0x1a3a29ac5350785 0x247c445465d8cba)))) (q (q (q (w 0x223c3ff82148d1f 0x247e36a83b48fff 0x25be2b985750c85 0x25c641f86271099) (w 0x25ce3ed86270fd5 0x196610186590d35 0xc8c00a805d0555 0x95c1b1835f01c2)) (q (w 0x25d62ba860a8d37 0x18c1af49778ade 0x994152497986c2 0x25f613285b892f7) (w 0x218c4bfc62510c1 0x260e31488609303 0x184c305498590a6 0x26262b185b6930f))) (q (q (w 0x1c644c5c75f0ddd 0x1c2a4c7c44b131b 0x158c30749918eba 0x265630986389327) (w 0x112c4cbc6f30d19 0x266e2e885f29333 0x267610f85930b05 0x64a4cfc2db0741)) (q (w 0x189c44749a19332 0x8942c149a3917e 0x269e11282aa934b 0x26a63e4836d1095) (w 0x524d5c8eb0325 0x1fec00a49ad8fde 0x1efc09e88988ff7 0x15bc2ba8608935f)))))) (q (q (q (q (q (w 0x14ec1c781869363 0xfdc1fe85f49367 0x26de32d8742936b 0x26e641384df106d) (w 0x100e23b85910805 0x26ee13e82890b71 0xe723afc75f0e61 0x25941ce49bd856a)) (q (w 0x16c02f80bc937f 0xe6446f87309383 0xb9e11f82e68e63 0xc444e1c31706c1) (w 0xe644768352938b 0x271e3ac864a91db 0x272610180070d26 0x272e14a89010735))) (q (q (w 0x192e326864b000d 0x1aaa326c27b04dd 0x93c41b49cd8eba 0x11dc1e149cf909a) (w 0x197e32f86c093a3 0x1b0603180650b75 0x17bc2f983f90901 0x27562e285b693a7)) (q (w 0x1794377c9070ddd 0x196e32d86cc920f 0x1d0a4ebc4b50a79 0x1714320465b8cb6) (w 0x14d629985348e87 0x1af44ecc7450e69 0x9f414182a693b7 0x277e11b82a693bb)))) (q (q (q (w 0xd524f0c24f0b55 0x1cca4edc5ab13b6 0x12b424c49e38eba 0x27962de86468933) (w 0x16442f649e786ce 0x1cce4e6873293d3 0x1bea4e6c4b50c8d 0x1ba237dc6d50eb2)) (q (w 0x17d442f46e98eb2 0x20cc15a878093d7 0x27be14782b713db 0xbba4f6c8d113d9) (w 0xa0c1c849f1841e 0x27d6178832a93e7 0xf0a4fbc2090695 0x82417549f98956))) (q (q (w 0x99c15542eb85da 0x1e363c6801485db 0xed400389c70da9 0x81610280148dab) (w 0xd924e3c3030655 0xd9c32349fb8606 0x27fe259864093fb 0x280644481410f75)) (q (w 0x15724b1c9630ab1 0x1c8c3a34a0388de 0x281e25a8608940b 0x167e2cf84f50c71) (w 0x302504c2450c71 0x1562505c437087e 0x63a506c18f11ee 0xc0c3074a0f81f6))))) (q (q (q (q (w 0x284e3ae86889423 0x2856203840b0da9 0x285e1fc83ef0b05 0x190418b82890429) (w 0x18143114a199412 0xb842f74a1b862a 0x11244c68554943b 0xfd40234a1f88c6)) (q (w 0x17d21fac2430056 0x284c3854a218b1e 0x52c28a88e30e17 0x102409e85149427) (w 0x1cd43a2870e9447 0x10242d685110e6b 0x289e47b855c944b 0x20c2328a298322))) (q (q (w 0x28b609d818e9457 0x31c0618027008d 0x277e4ef82aa804f 0x144c517c9570ab1) (w 0x1c8650287209463 0xf0a502c3030c15 0x7440d04a338c32 0x26342234a35812a)) (q (w 0xd8a51cc55d146f 0x289c0c74a3b86ce 0x28fe23185de947b 0x290611085930afd) (w 0x158c521c6190c11 0x291e230855c948b 0x1ec2524c4631065 0x29362958a4b8702)))) (q (q (q (w 0x63a36fc6df0769 0x1c842aa48f791ee 0x1bbc2ef4a4f8bbe 0x294e23188d314a3) (w 0xf0a52ac4630bc5 0x20bc5228a578b96 0x296e4ab855a94b3 0x207a52ec33d0f1d)) (q (w 0x25143c74a5f86c6 0x1fbc0db81b11042 0x8e42bf4945905e 0x182a531c59714c3) (w 0x1912532c61705f6 0xf0c25484ab1432 0x297250cc5cb0c26 0x286452c4a5d89c2))) (q (q (w 0xed250cc7ef105e 0x20bc52b46d98db2 0x15fc01b83dc94cf 0xf642c240378afa) (w 0x299c246892894d3 0x161250cca1914b2 0x177a482c57d120a 0x163c31c4a598b0e)) (q (w 0x29ae0a5881e94cf 0x16e2536c6130c81 0xd5a537c249080a 0x7243b54a718296) (w 0x185c17d860c94e7 0x29de0a5851494eb 0x156a36ec6dd0769 0x29ee2248a79931a))))))) (q (q (q (q (q (q (w 0x292c40f4a7d8106 0xed2525c14b027a 0x263c2ae46fb8df6 0x2084172876a931f) (w 0x1c4253fc1b7036a 0x237c38447118e46 0x237e07784ba8e13 0x1072299c5330c81)) (q (w 0x2a062db85b500ce 0x136a541c5250c81 0x1552542c3c501e6 0x9f41354a878a4a) (w 0x183c033864706b2 0xf0c21887ef1312 0x158c2da882f148a 0x10c432347ef9432))) (q (q (w 0x2a262c785ec948b 0x642545c0830321 0x2a3e0418a8d9332 0xc2211dc23b126d) (w 0x15d4311430983de 0x15960f885648c47 0x9ba135c1ed04d5 0x7b4136426f83da)) (q (w 0x17662b985d884db 0x27b22d0c5710b41 0x7b432649378726 0x27b62ba8a1a8c9b) (w 0x103a1e6c3a30799 0xe94206440f874a 0x9560f28254881b 0xbd22c6c56b0b19)))) (q (q (q (w 0x15b42e142f583ce 0x122e1d3848a8b87 0xf2a10cc1e30431 0x7a42b043cb8746) (w 0x1de03b89b28ac3 0xbb2201c3cf0805 0x79c35a42ed814a 0x26ce1d28a148d6b)) (q (w 0x1a34dc2070d35 0x195c00346558caa 0x193e32780068caf 0x1a328c651000d) (w 0x1a4c10140078ca6 0x1a4e34a82028ca7 0x80a34ac6970405 0x1b5c1da42038d32))) (q (q (w 0xed636d83b48d2f 0x18aa34cc74d0c55 0x1d4431546d78e9e 0x1a063ae86808c57) (w 0x19b233dc7550cf5 0x1c8c341466d8e8a 0x19c636986708d07 0x1a1233ec6d30cf9)) (q (w 0x1d6437046858da6 0x1a763ac869c8da7 0x193a351c7590d45 0x1d6c349464f8eb6) (w 0x1a5e3ad86968d27 0x1b62328c74b0ca1 0x1cfc00346d98e96 0x1a5639f8694800f))))) (q (q (q (q (w 0x1b921dac73f0769 0x1c5c37646db8e2e 0x195638b86548dc3 0x199a36ec7170db9) (w 0x1b1c35346678d8e 0x1ace36386b28d4f 0x195a362c6c70d89 0x7ac00a46578d8e)) (q (w 0x7c60f8801483d7 0x520f6c1ed0029 0x81c00a41ef83de 0x1b1e3fb8014840f) (w 0x52372c80b0029 0x206400a46ed8f9e 0x1c8e40a80148e2f 0x5239fc7af0029))) (q (q (w 0x204400a4745903a 0x563b480148e97 0x852006c00d0429 0x4c10a40118022) (w 0x15a41d485608027 0x15862b78564842b 0x28aa2b2c4ad13d9 0x340f7474d836a)) (q (w 0xdb41cc474f8022 0x1d5621e85f28ea3 0x59a3acc06304d9 0x9b23adc36100c6) (w 0x1d761b2836104fa 0x1ada3b4c00f01c6 0x281a3d7c2f50caa 0x12b430747cf8956)))) (q (q (q (w 0x265c0c847f78c16 0x145a408c44d1017 0xa242ec48158e16 0xd8240ec6451033) (w 0x3fc32b499782ae 0xe824f6c1930202 0x157c2d34a07870e 0x39424b4a158ebe)) (q (w 0x85432b87289437 0x28ae32b86fe8e53 0x44009800d1359 0xbc4241860c9523) (w 0x271c110834a9527 0x202e4058448952b 0x283a54bc08308ce 0x278c2d34a99827a))) (q (q (w 0x2a761ed89ac9537 0x111a54fc4891365 0x1b441cc4aa1878a 0x2a6e54d86f09547) (w 0xe62552c70b0a25 0x1bbc2234aa791b6 0x17242f94aa98bbe 0x1ec425c81829557)) (q (w 0x4d4525813d0c8a 0x2ab607781828973 0x1904557c5bd0bbd 0x2ace01781ea9563) (w 0xe8255ac5c51501 0x2a4255bc2db06e6 0x190432285cd062e 0x2ae6417861d1412)))))) (q (q (q (q (q (w 0x187440ec81d0c81 0x2af62e485ee9577 0x2afe1ce865b0bc9 0x188a560c31f0c8d) (w 0x2b0e3208647063e 0x2a0c3228a191031 0x20bc1e186190a4a 0x122c00f8a2a9033)) (q (w 0x1454224825301a6 0x16b4223881f0a22 0x20c42af83030812 0x12343f786090c1a) (w 0x25543af89290c4e 0x20642aa87191316 0x20bc1e1849b0c32 0x20d441b87ed1046))) (q (q (w 0x28f2129c83308c6 0x28ae2318a39150a 0x6c441083350f1d 0x292c5154a85836e) (w 0x16f432086470c02 0x24143af855f0b4e 0x28e42ae83c50e32 0x20bc2a387d1150a)) (q (w 0x1494204883308c6 0xeac2454a2b9052 0x195c37386ff079a 0x145400f804d01a6) (w 0x255437fc8d30a22 0x155450f87191316 0x1fb441184091456 0x20a44198463106a)))) (q (q (q (w 0x105454e4a2b897a 0x158c24985b5120a 0x28ac4188a190fde 0x94c41a882f1252) (w 0x1f42129c8251052 0x14545258a2b8a8e 0x2b1621885b4953b 0xab423d8a730735)) (q (w 0x16da539c5ef0bda 0x1804526838f04d6 0x14ac54186470f62 0x9cc2e14a4d8a4a) (w 0x23f2139c5ad0b4e 0x11ec367876b1296 0x2a4247ec5ed14e6 0x117447e4a73905e))) (q (q (w 0x208453985930bda 0x186c1b3838b071e 0x14942e88a830c8e 0x2a8a47ec52b0f62) (w 0x1e3c39c8a91838e 0x157c07785a71042 0x12ec2de83670716 0x123454186450c12)) (q (w 0x1ec447e83c30c32 0x2b1e41785250a56 0x2084564c1c112c5 0xab41418a73070a) (w 0x17b42f987b10b26 0x190c21b853b06ce 0x2a72565c5d10c82 0x2a762aa871912aa))))) (q (q (q (q (w 0x17cc2c9828314e5 0x2a7654e845d0bda 0x1c644aa8a231455 0x1dac0e084650aae) (w 0x29cc16d82dd1042 0x17b42f987b10b26 0x2a7432384370a76 0x10242e88acb0c36)) (q (w 0x2b3654e86428aaf 0x117c37dc6fb0915 0x14542aa80d308c2 0x1cdc388894b0a22) (w 0xbec56685bd0b4e 0x1234304860d0abe 0x155c1e1849b0c32 0x20b44178409158e))) (q (q (w 0x155e25e88351046 0x293430084150b69 0x186c54e4a4d9506 0x101421887430c8e) (w 0xf0c52685630b6a 0x20c450c87ef091a 0x155e41a882f0aae 0x24a254ec4090a21)) (q (w 0x20a441282530aae 0x155e00f83cc84a7 0x2b36231844911a6 0x29fe2f98a7f1455) (w 0x2b3e2aa855908ba 0x20dc415862504a5 0x2b46312883684a7 0x2b4e00f86570dcd)))) (q (q (q (w 0x11245668489009a 0x118c288851511a6 0x14e429d83c295ab 0xe2c56cc64715af) (w 0x6ac0db87b11042 0x14e43d84adb905e 0x208225cca230972 0x2b7615682e5073a)) (q (w 0x117423285f30ed6 0x2b643d84adf8ab6 0x2b86417813d1496 0x1442571c5151456) (w 0xf144aa84db0906 0x177c55481110e82 0x286441884090c5e 0x118c276878f0b7a))) (q (q (w 0x16d420285109553 0x2b963f785630906 0x2b94418840915c5 0x28ae56d8a2a95cf) (w 0x2b6e4c8871b0ab6 0x20a42318aa915ce 0x1c4425c85149553 0x157c3e885a70e6e)) (q (w 0x186424686090a8e 0x174441883c30812 0x12e641785bd1432 0x1b4438d8a2b15bd) (w 0x12e457387131322 0x20a44128aa91066 0x2b4441a88371372 0x28ae14186468973)))))))) (q (q (q (q (q (q (q (w 0x10243178a511599 0x13a42de8a191062 0x29343f74a5189be 0x2aa641a8819149b) (w 0x2b341cc86d10ded 0x208455488310812 0x294432383670716 0x149441a84df1066)) (q (w 0x14ac3d8854d0a9e 0x20b429486970dc6 0x2aa627484e51046 0x237e30c848d11bd) (w 0xe62526c5d11499 0xe2c4108adf86ce 0x1ec429285d10c8e 0x155c2234ae98a56))) (q (q (w 0x1b244c58aeb8892 0x2934418840915d2 0x1b8c55488df0786 0x153429586970f62) (w 0x12e429285290a9e 0x13b43c78ad1106a 0x26e427484df09ca 0x208c416882f04a6)) (q (w 0x20a441288371056 0x1b9c069865684a7 0x2936029801f0973 0x2b3446985110a2a) (w 0x162420485ab143e 0x16f450c8a4f1062 0x2ba623187ed1046 0x262c494862715ce)))) (q (q (q (w 0x20d438c875f12aa 0x137423185550c4a 0x2bb641b88331056 0x1c9c56682151535) (w 0x2a6e34b86dd0dc6 0x1d7c2d3855f1209 0x177c5298741078a 0x20c42048a9b0b12)) (q (w 0x20b441785bd1432 0x20cc23188371046 0x29ca577c835097a 0x186c1c78af18672) (w 0x13fc5778a830c8e 0x20d440c83bd0a0e 0x149c29587b115a2 0x20ac57685250a52))) (q (q (w 0x12c44ff4819904a 0x884269858293ff 0x18341898a730b26 0x12c425486451252) (w 0x17442e983c30c32 0x25545714aed905e 0x2bce2aa8aef8e32 0xb8c57ac2dd14e5)) (q (w 0x117423285f30ed6 0x1fbc418840915e6 0x1374565861b099e 0x20bc57689ff0786) (w 0x20d457689ff09fe 0x2064412882b15a2 0x169a576c82904a6 0x1e3c2af81c70e62))))) (q (q (q (q (w 0x2bde41788f10c12 0xd9c1c588211252 0x102430c84a90c8a 0x28642e888310786) (w 0x20a4412882f0b7a 0x23f41e14af9906a 0x2b4441a8af913fe 0x2bb4292852b0f62)) (q (w 0x20bc12984dd1032 0x155a129c8291056 0x1a5c22484470dc6 0xe622abc4e90a9a) (w 0x16442be4819838e 0x1f42576c3d313ff 0xe824a2c547128a 0xf4c2be4af985ca))) (q (q (w 0x156c54287d095f7 0x177c3a3894b0a8e 0x2bf623185bd0c5e 0x296a57fca4b0fa1) (w 0x110c1298ae70346 0x2b4441a89b90a12 0x20c42b18a809603 0x1c644aa85110812)) (q (w 0x120c3e88a850ab6 0xedc1e984db0a8e 0x110c57e81111602 0x20d44dc84dd0a12) (w 0x20dc276878f15a2 0x2a0257ec83308c6 0x158c5764b03876e 0xfcc1f785ec960b)))) (q (q (q (w 0x17cc1fc85ee960f 0x2c2e5828a189613 0x123430682fb15e1 0x17442e983c30c32) (w 0xcbc5394af1905e 0x16441e985830442 0x2bc641a85d315e2 0x2c361ed82290b09)) (q (w 0x1fbc20a8493135a 0x158c58285b51502 0x1dac3688adc935b 0x154c23287130be6) (w 0x20d45808ae708ba 0x13b43c78afd15e2 0x2b9e56889b9106e 0xcd4173838f0a79))) (q (q (w 0x180423e86410c86 0x164457684db0bda 0xedc1dc8b071612 0x14240888af115ce) (w 0x2b4441a89b909ba 0x2bf441b84ed0f1e 0x2bc6156839c95cf 0x14544698a4d15d5)) (q (w 0x10242d58a1f0a22 0xf4c2c388ef1062 0x16f45748a4f07be 0x293623187ed1046) (w 0x14242b18b0315c9 0x102437f8a1e95d3 0x1d7c5268ae91062 0x189c38c898b12aa)))))) (q (q (q (q (q (w 0x208c23185551252 0x20d441b84430fda 0x17d237fcae715a2 0x17441e14a1f85ca) (w 0x2ba6417849b149b 0x1ca24d6cb0b1359 0x169c026801f01a6 0x111c22485150a22)) (q (w 0x1c644c589550ebe 0x1bea394c4090aaa 0x145428880d315d2 0x94a574c823105a) (w 0x1c6c2ac8afd8346 0x2ba62848ae91322 0x252c2ac85d31289 0x2bb42af85a70e6e))) (q (q (w 0x1ca4230845f15d2 0x2b9c3f688230b7a 0x26b441884090c4e 0x1bfc4198929106e) (w 0x110c2848ad1106a 0x122c1d58aea8e53 0x1c32786fd0dc6 0x1444026801f01a6)) (q (w 0x255422384490a2a 0xeae2aa87191316 0x20dc2f685870c61 0x1284567871d0ea6) (w 0x145428880d30df6 0x20c42048823105a 0x110c2848835135a 0x29fc2ac871912aa)))) (q (q (q (w 0xeac22e846108be 0x26b441884090e52 0x1bfc41989290c4e 0x110c3f6882315ce) (w 0x2b4441a8509106e 0x1bfe2b185b48943 0x155c20284091062 0x149c2948823105a)) (q (w 0x3b4099472989be 0x166420081d514e6 0x2a2c2e688ef0ed6 0x1f44204850d1062) (w 0x1a444c585470aae 0x177c1e987490e82 0x14ac3d885bd14a2 0x15342a784df09ba))) (q (q (w 0x1a5c37184ed0f1e 0x14a4411882d09d2 0x2bfc3234a518a4e 0x136c24185470a2e) (w 0x233c2048aa907a6 0x1d042ef85e504ee 0x1ca4378898b1322 0x1374292883314a2)) (q (w 0x1b6439d88350a9a 0x14a4411882d09d2 0x278c13942778a4e 0x20c420485570de2) (w 0x44413b85db135a 0x1cec393862f042a 0x13b436c86dd0f1e 0x20b44dc84e909be))))) (q (q (q (q (w 0x142441b84431046 0x149c2948ad1106a 0x123430442738942 0x2b1c1e184b304ef) (w 0x10242d3855f15da 0x20bc2de8b0b1062 0x8842c1455791fa 0x9da39dc3d30e53)) (q (w 0x2b742fa42778c32 0xd9c57b48cf8b22 0x12340ec86451042 0x2b1c1e182530c32) (w 0x11942a8876b119e 0x1ec4292882f08ba 0x20c420488fd0a56 0x16f42218509135a))) (q (q (w 0x24a42ab87390da2 0x2b4441a84a104e6 0x15444a2855c8aa3 0x174c2ab87371296) (w 0x20d449484a104e6 0x164c39d455195a2 0xe3430c8a730786 0x15443238a83071e)) (q (w 0x1ec4292882f11fa 0x2b4441a84a10a56 0x29622a8c92904e6 0x20c44c588ef0e82) (w 0x118c41a8a9b15d6 0x208c41686970dc6 0xbec30d860a8aaf 0x17342cc8a730e77)))) (q (q (q (w 0x1024418856311de 0x20d41ef83d30aae 0x2bf42ae45578b7a 0x16242ef87471296) (w 0x286441884091536 0x208c41685bd0aae 0x2b4441a85090886 0x9cc25085270a52)) (q (w 0x118c41b86271252 0x160a2abc5511066 0xe3453982210b32 0x1d1e32383d3071e) (w 0x208441bcaa30e49 0x68c1b3838b0aba 0x149428482530c8e 0x155c3a3852b0f62))) (q (q (w 0x24a42a8883308c6 0x149429587b104e6 0x107a129c4430942 0xe3453942738866) (w 0x1b6438a8530883f 0x171c20985b48943 0x10d621a80be8a63 0x94c414853f1251)) (q (w 0x154657683c284a7 0x15622abc6590e5d 0x1c561cc86d9929a 0xfce2c283f30afd) (w 0xd8a3a3c229138d 0xdb456448cf86ee 0x17144868742928b 0x1bfc2188a80921b))))))) (q (q (q (q (q (q (w 0x180c32149ad8ac6 0x29664a9818e94a3 0x15f253fc15b06c5 0x125a54dc587078a) (w 0x1da2551c41d001e 0x97c1b1476981ca 0x2a96552818e9553 0x3d407c80891391)) (q (w 0x64413a836f0582 0x1a441cc839d031e 0x94c415436f8da2 0xcac188830884a7) (w 0x8fc57a8480958f 0xf0a564c5ef0bda 0x13c41e14acf8b36 0x16542be4ad189ea))) (q (q (w 0x2b9e2ca8afa95bb 0x2ba62be83f1006d 0x13ee27e84fb0785 0x13f6258843711ad) (w 0x187c141823f14e5 0x1d0c2c786470bde 0x26ec32348d78b8a 0x14fc4134af58b9a)) (q (w 0x2bde41488350c52 0xe7453982db1041 0x2bee58482ad047e 0x48605b81210325) (w 0x18ce2c386331561 0x191a558c6550d41 0x191257ec5cd06fe 0xcaa57fc61f06f6)))) (q (q (q (w 0x120c26d4b018602 0x2c0e0c7851301e6 0x2c2e1bc82f706c1 0x1734587c38f0c8d) (w 0x2c4e31488349623 0x7242ad894d15f5 0x11f416d876b1042 0x117421b8ac914e6)) (q (w 0x17b4292861f047e 0x235c2c78a670bde 0x94c41584430b8a 0x1914504841e91af) (w 0x2c5619d8a72883f 0x1ec4588841f0c3e 0x2c5220fc5250a56 0x2c5e2e68b158662))) (q (q (w 0x2b8429d836f0f61 0x208c416882f0786 0xe641b386470fda 0x143c581436f8da2) (w 0x20b61ef83d315aa 0x187419b836f1041 0x19dc2bb81030c72 0x23420280070b6a)) (q (w 0x64458185150112 0x12244168ae1031e 0x1c9434887ed1046 0x2c5c38c89551316) (w 0x151c3e88a850ab6 0x2bdc5898827083e 0x20cc4158463106a 0x29ca1b7c25311ae))))) (q (q (q (q (w 0x207c2dc833104be 0x144c288814b080a 0x255458b833b06de 0x1f44542855b0e32) (w 0x20cc231841f0a8e 0x2bdc589882711ae 0x17ba1b7c2531056 0x107e2e2859d047e)) (q (w 0x20b61c6838f14e5 0x151c1b18a6b0fa1 0x17ec1248517026a 0x25543af85a70b56) (w 0x10242de85df0e82 0x20d431488271062 0x20b4323883308c6 0x161c292852b0f62))) (q (q (w 0x2b5246bc5970b1e 0x1d041f1898b12aa 0x102452985df149e 0x26445714a4f88c6) (w 0x2b6c5714a538de2 0x118c46b8a4f0b7a 0x209c2c785951066 0x1fb441185870c52)) (q (w 0xdbc4188409106a 0x235e129882b15ee 0x17b42be845d1541 0x29ae2eb8646949f) (w 0x20b45398ae70786 0x209c30e861f0676 0x14ac3d886290c72 0x2bdc41a882f0a4a)))) (q (q (q (w 0x94c415836f0ac2 0x294c5274aa191ae 0x187c19d8a730bae 0x20bc31c861d0786) (w 0x118c577855a949f 0x175c0e38a4f1066 0xf0c539878f1042 0x2b9c19d833d066e)) (q (w 0x187430f8629104e 0x158441a882f0c72 0x2bdc1b788310812 0x2a8446b82531056) (w 0x12162428a9e86df 0x14ac3d8882d0c89 0x10f457948d78a4a 0x1c7c4db86330a4a))) (q (q (w 0x163c41984630aba 0x13d44178ad109ba 0x14ac58887b08c67 0x255c28a4a4f8a4a) (w 0x29cc5708a4f0ab2 0x160c2b082210b96 0x2a1431983310afa 0x2bdc26985470fa2)) (q (w 0x20bc568882b09ba 0x20d4314882709ea 0x302319c36f04a6 0x98413f84fd015e) (w 0x8a45398af504f6 0xcc42c1823b0442 0x2b843a6876b0c6e 0x16e426985470fa2)))))) (q (q (q (q (q (w 0x101420488310b96 0x2b4427a84f90c66 0x110c4178629104e 0xdbc26e8af7106a) (w 0x15521b7c2531056 0x20cc4c884630e36 0x18ce50c858f15ca 0xfc457484d10fdd)) (q (w 0x183a268c8ef0ac6 0x2a0c319471b892a 0x134426e83fd1432 0x29b2268c6130886) (w 0x18e42ca8a19135a 0x20ac221850909a2 0x14d453644d18c26 0x23ba319c82f1432))) (q (q (w 0x18e23f7c3f107fa 0x20a431987ef0b2a 0x94c1b7861309a2 0xeac2c78a4889a3) (w 0x1c92319c7ed1046 0x29262ac8a1991d2 0x17d441082ad038e 0x1194419876b143e)) (q (w 0x208c1d5845d08c6 0xeae1b785f90fda 0x235a2fbc2dd0bed 0x1572319c6330b2e) (w 0x71c1cc876b929a 0xd9c1c584631042 0x23f432287b11066 0x18cc1d585250a56)))) (q (q (q (w 0x12f456884f90f1e 0x20c420485f9105e 0xdbc129861309ba 0x234c26385108757) (w 0x155438c898b12aa 0x20cc46b863388c6 0x2b223f6c58f0b2e 0x2b2c2e986d115f6)) (q (w 0x18cc2ac88330e4a 0xcec1988a730886 0x1e3c19b8821038e 0x102426e87ed067a) (w 0x94c1b786131062 0x20ac26883ab104e 0x18ce14486448757 0xeac47ec5251506))) (q (q (w 0x184c198833b14e6 0x2b8a1d5c25306de 0x1c7c4aa89b7155e 0x208250fc4630e32) (w 0x29cc3d883890382 0x1f3a416c317105a 0x177c1e18741142a 0x191432185bd087a)) (q (w 0x165450f855b105a 0x2824204882f08c6 0xdbc30986390b0e 0x163c419482d84a6) (w 0x184c31c8831105a 0x1fb2416c25306de 0x235c416882714ba 0xeac30986391412))))) (q (q (q (q (w 0x20ac129836f0812 0x297a1d5c4d11062 0x31c1b681dd032a 0xffc3d889370182) (w 0x14dc27e85d30516 0xd9c32286430a6a 0x1b441ce8399055a 0x71c35485590e4a)) (q (w 0xcec3c7882114e6 0x184c198833d066e 0x20a44158253105e 0x65626e836f0756) (w 0x2c521ffc94b0ab9 0x184c53686450512 0xdbc12981950a4a 0x134621b83c2832b))) (q (q (w 0x29b23d8c30306c1 0x165453985350c66 0x184c31c8a090662 0x20bc1d58829032a) (w 0xd8a0cac25306de 0x2f2129c25f1376 0x174c321436f80e6 0xf0c2e88a6c8757)) (q (w 0x182450d860a8fdb 0x20be1eb857c905b 0x2ae2419c28104d5 0x1ba42074a158956) (w 0xb742f946e9923e 0xf0a50fc5c91437 0x4e44f64a4f9576 0x1c842f149ed8322)))) (q (q (q (w 0x297e1dc853c94a7 0x2a0e15e82c10cb1 0x64254fc37706bd 0x12441e14aa1826a) (w 0x2ae62c38582955f 0x182255dc69111c5 0x11cc4e84ac98c2a 0x274616d85f288e7)) (q (w 0xd9250ec5931439 0x9242d64acb860e 0x28441b2855f15ab 0x207c09a850f0606) (w 0x120c26488e3031e 0x1c643af87250d22 0x1514589882695b7 0x2852570c195104a))) (q (q (w 0x158c304882d0952 0x150457089290c26 0x28560ca88250a8a 0x292c0a587b1103d) (w 0x156456d8a31026a 0x207c52e89b8903f 0x15144138a151062 0x150441485490fa2)) (q (w 0x20ac5708195104a 0x20942a487d1150a 0x157240fc82b032a 0x1572418c5df0e42) (w 0x8a453449b989be 0x8a41ec8582942b 0x15f41fe89049497 0x29a61e78adc94bb))))))))) (q (q (q (q (q (q (q (q (w 0x24a4309833b11ad 0x1514415881f15c2 0x207e4148195104a 0x207a414c3bd0bb1) (w 0x6560ca88250a82 0x280c390c7210bc9 0x24cc1b0481f88de 0x235e4ac83549057)) (q (w 0x17b2494c61f0c89 0x190a4acc3c3087a 0x294c5014a85850a 0x1c842ae4a5388de) (w 0x2b6e0a085128e43 0xd9256eca190ab9 0x158c2dd4ae184ca 0x2b9616982a895c7))) (q (q (w 0x2bbe1618a191405 0x194a38ac4ed0e29 0x1952579c2af0562 0x251257bc1450292) (w 0xda41cc49458a56 0x266e23d899a95f7 0x2c0e15782b10405 0x2c4e1b1831306c9)) (q (w 0x182258ac15d06c5 0xd8a58bc4b30952 0x2741544b198702 0x2c7613283629637) (w 0xaa258fc563162d 0xa9a2f5c5790bd6 0x12a424b4b218596 0xaa432682aa8953)))) (q (q (q (w 0x2c8e1c686448c9b 0xaa24fec9fd0735 0x87c2bf4b2585ae 0x2ca62928558964f) (w 0x2cae2ac89570a21 0x16ec2db84330839 0x26364c68448965b 0x140e28183b90a09)) (q (w 0xd82282c2d9140d 0x35c0c44a07860e 0x100401340d7830a 0xa92013c0c7048e) (w 0x3841af4b2f843e 0x4f40c84b3186c6 0x2cd60df87aa9667 0x7ba59bc42f0901))) (q (q (w 0x7ac1554b3981ba 0xa042f74b3b83da 0x2cfe0e3879a967b 0x20ce2dd88330b69) (w 0x160a5a0c7330b55 0xf5c2c24b4387fa 0x190c21e853c968b 0x15c44174b478c8a)) (q (w 0x24041494b498ade 0xbc01885849203 0x2d361b389ca9697 0x2d3e08b81131291) (w 0x227a5a8c58f0afd 0xf3c5a14b538b72 0x2d5e10b89f496ab 0x2d66327869f0431))))) (q (q (q (q (w 0x16ea5adc6131409 0x2a3a219c5b70866 0x20f43b687d308ce 0x214047876496bb) (w 0x1f64040877296bf 0x119c2f24b6196be 0x20c6231883096c7 0x118c4c6c98d0ab9)) (q (w 0x1f540da876e96cb 0x4ec3dc4b6790ae 0x16da5b4c83d0fb2 0x118c2244b6b8b92) (w 0x118c15b885096db 0x1f525b7c5df0bc2 0x1c5a5b8c851011e 0x2dce45d8011001a))) (q (q (w 0x2dd616682c70019 0x2dde16682c70e9d 0x2114008800d0fe5 0x7b40f582a496f3) (w 0x2aca5bdc011001a 0x2ace15382a500ba 0x191a5bcc01316f1 0x5841b14b7d8a4a)) (q (w 0x2e065988ab296ff 0xd8a5bdc01316f5 0x2e0e12b8b819702 0x1bb25c2c2830d35) (w 0x4c3f1800d0022 0x12d43114b878fc6 0x2e2e3238b898c86 0x345c6c0130fe9)))) (q (q (q (w 0x2e3e42d825704c6 0x216c00680111719 0x2e461658ab2971b 0x2e4e111810f0655) (w 0x2e5605280a90fe9 0xaa412c80a903d9 0x1fd25cbc2cb054a 0xd825ccc15f02c2)) (q (w 0x29ea5cdc36504fa 0xe253dc4650812 0xfcc1ee4b9d87b2 0x2e862b18584973f) (w 0xd7a5d1c5630afd 0x8fc5974ba5862e 0x17345c48afc974f 0xf142c24b8986fe))) (q (q (w 0x2eae25584969753 0x2eb62a386450c1a 0x19024e6c9cd0c45 0x96c32646338c66) (w 0x14f43204baf8556 0x15d41df83c10ae6 0x2ece2e685b69763 0x27741b14bb584b6)) (q (w 0xc445d249dd84ae 0x11942378882974b 0x1f2c2768786976f 0x2294276879a9773) (w 0x210c29587b29777 0x2efe2de8b7c977b 0x17ba5e0c98b0891 0x10242234bc38b8a)))))) (q (q (q (q (q (w 0x2f1e2048448978b 0xd8a5e4c2230655 0x184c3214bcb84ba 0x31421d807a979b) (w 0x10f42ec443b817a 0x2f3e2c3857e8bb3 0x2f461dd8571006d 0x281e50380e30c19)) (q (w 0x176632185d90c89 0x294a5e9c51f1755 0xaa25eac4ed038a 0x2c6a5ebcb4b044e) (w 0x29b43f4421d843a 0x2f663ed89730c52 0x10e41fc85e708fd 0xb401982a888ff))) (q (q (w 0x134625a84d08bcf 0x9f414086470d52 0x2f761bf835e97b7 0xef42404bdf8606) (w 0x2f8e5ed82a497c3 0x2f9614082850549 0x156a5f3c33d12e5 0x17c1374be988c6)) (q (w 0x8245d38beb8552 0x2e1a5f6c23f0472 0x2c525f7c2dd05c6 0x8dc5c34b158702) (w 0x2fc62f685f50ba6 0x2e1c2e982db1611 0x2fce0e487d50472 0x26fa5fac6290fd1)))) (q (q (q (w 0x16445f8847316c2 0x2fc610b87e30772 0x2b062e28ac10e85 0x1f525fbc5d313d1) (w 0xb2c16d87d117e2 0x160c5848bf3055a 0xfe41f7847d0eca 0x2fc62e9820f17ee)) (q (w 0x191a5f9c4370a79 0x156a268c64309a2 0x1f7c0e0852b106e 0x163c2f74bf78faa) (w 0x2fde5fb87dc97f3 0x117431e8bd90a7e 0x2f663f184d106ce 0x2f64320853517ed))) (q (q (w 0xd9c1c783890f56 0x174c3f1845d09a2 0x174c14185f297b3 0x2d8453d4bf797b2) (w 0x15140de87e50fb2 0x1d943e887d50b72 0xb2c16d827b12e6 0x10c42f98a8917de)) (q (w 0xf0c3ef87dd0f56 0x149425a853515ae 0x2f645fb86430c8e 0x6f62e9820f0fc6) (w 0x6f60de8bf10fbd 0x29ee19d8331170d 0x187c5ecc3170c89 0x2fc6204851497df))))) (q (q (q (q (w 0x16825fbc47d0785 0x2fee31b824507fa 0x1adc10c81f905e9 0x7406886550d42) (w 0xa4c14a835106aa 0xe5c36488f30d72 0x1341aa42f5849e 0x1a8647986b9052a)) (q (w 0x93c1cb82f50d92 0x1a8612786a085eb 0x2e1a35bc24f0b51 0x182430b8bfd8442) (w 0x298c5c34bff8ac6 0x300e2b186171803 0x300c30582fb1801 0x10445574c018ac6))) (q (q (w 0xa0413086ff0dda 0xf3c1ec87e31802 0xf0c24886ec955f 0x2abc2dd84330832) (w 0xf3c1ec85630fc6 0x30062cb857e955f 0x1bfc2e78bff170e 0x185430b83c30822)) (q (w 0x158c3f18aaf0c12 0x18561eb8973079e 0x191c2f98283170d 0x9142d046178b26) (w 0x10bc416861b0c2e 0x16c44d6841d077a 0x1bb41ea83db006e 0x158c30a8067060a)))) (q (q (q (w 0xf0c2478a428c2f 0xf5430b84131487 0x158c3f183050dda 0x2c24b461780ce) (w 0x124c3764aaf87ba 0x104c5574bff87b6 0x12543764aaf8786 0x2abc1db83d51502)) (q (w 0x185c30787f717fe 0x158c3f185b100ce 0x106c37646178c2a 0x2ff2551caa3092a) (w 0x182430783150b9a 0xf4c1ea83f31546 0x10cc2db86150772 0x290c1eac5630c2e))) (q (q (w 0x158c3f186170866 0x2413b83dc9487 0xf541e18a43083a 0x158c3f186170866) (w 0x158c13b43d58c2a 0xf5437f87e314ae 0xab406043d592e6 0xf541e989728c2b)) (q (w 0x1734354898887ab 0x182c17d8a63170e 0xf561ea85630c26 0x98430bc73b170d) (w 0x23bc2b18585047a 0x89c1354a4387aa 0x182c07282ff0dda 0x1614107861b0c12))))))) (q (q (q (q (q (q (w 0x295e52183d50ac6 0x1c4a551c2290dd9 0xc145514aaf8d62 0x124c4b94aa38b0a) (w 0x2a8c307860b0c26 0x2ff61ea85631486 0x1d042f2846f0fbd 0x1d9415c829311e6)) (q (w 0x10043768b4b0182 0x1f9c2d08bfd07f2 0x2a8c3058613037a 0x9ec13f825b0fa2) (w 0x9245218a57170e 0x161411e82170b0e 0x1f461ea88ef0ac6 0x161411e85cd0c2d))) (q (q (w 0x1f442db83d511de 0xe3c32443d58ac6 0xfe42d0461795ae 0x137c271879c8fa3) (w 0x1ea427088ae89c7 0x13b43cc4a4389c6 0x3941844a579116 0x225a551c3150c0a)) (q (w 0x21da521ca4314ae 0x1e8a5fec79709c2 0x22b25ffc8a909c2 0xa92601c7a709c2) (w 0x2e1a602c2a900be 0x1fa2603c2e105b6 0xaa2604c62507aa 0x18e2605c241047a)))) (q (q (q (w 0x15d41e085710a02 0x98c59c45018776 0x86259cc36106c6 0x1cb434e8697000a) (w 0x15ac117858d0e56 0x1d940e487de800b 0x21c32b472b925e 0x118c514492f8dbe)) (q (w 0x303e31083c2981b 0x25461b681c112a1 0x2d9a5a7c119169d 0x138c52b472b8e56) (w 0x14ce30c853289c7 0x2f223a7c0130e9d 0x13cc46f4a578236 0x237e0d28a9889e7))) (q (q (w 0x1bea54cc20f1711 0xe9437446fb874e 0x185e10886168dd3 0x281a279c53909e5) (w 0x71c38a4307860e 0x281e2a18bac8e2b 0x2b1a5b3c84516f1 0x10e42404b798446)) (q (w 0x2eb64a585589713 0x2f263b184650f71 0xa94602828104dd 0x304e1968b7a9823) (w 0x2a0260ac42f0839 0x30661df8c178ae6 0xcb45394c1b8ade 0x15cc2f74a738666))))) (q (q (q (q (w 0xc141954c1d8ae2 0x30865ca8c1f8226 0xc145c68259040d 0x6ec3da4c2385f6) (w 0x2ace0318ab2984b 0x309e2bf83f30b41 0x9aa614c3890ffd 0x30ae2db85b500ce)) (q (w 0x1bfc033827b04d5 0x155c2c64c2d9312 0x30be30186408aaf 0x30c608981171675) (w 0x30ce3bc846710f5 0x4459dc0131675 0xb3616382cd16ea 0x3400880130e89))) (q (q (w 0x161261ac8bf16eb 0x18a44454b9f973e 0x30e620485ac986f 0x59a0c3cad7030d) (w 0x10040234c3b81b6 0x1106220807a8803 0x17ba61ec75906c1 0x18645f94c3f8b5e)) (q (w 0x174c2f94bf38be6 0x1da412e81669883 0x16b23b4c36106be 0x1da430647358e6a) (w 0x174c32347698606 0x174c4e683aa9887 0x311e140835e988b 0xa8e151832306bd)))) (q (q (q (w 0x34008801303e1 0xbdc3a74c498ade 0x313600981ea9897 0x59a34ac6950d85) (w 0x196598836300ca 0x195a361c57b08b5 0x195a09bc139026e 0xb5c1534c4f81f2)) (q (w 0xd8c1be8c4a98a3 0x2741554c5386ca 0xd760ac835c98ab 0xdcc12f89111531) (w 0x2e2c414862298af 0x20a618d86238bb2 0xaaa1e8c3d108b5 0xa145c54c598446))) (q (q (w 0xae43b246238c46 0x31761108b9e98b7 0x160a62fc3d50fc9 0x31862c784d9064e) (w 0x318e5d28ba71891 0x3196198833b1891 0x319e08981170f19 0x1e32634c965072d)) (q (w 0x343d080110026 0x132c0c94c6b8f42 0x44006874a98db 0x2cc2637c8b30026) (w 0x340f64c7184ae 0x151443c4c738026 0x343fd4c758a7e 0x31de43f80130022)))))) (q (q (q (q (q (w 0x249463cc13b0f79 0x2d044954c7b8322 0x1ccc14b4b41849e 0x93c4ed47338b4e) (w 0x21ec204889893b7 0x31e60a58c7898fb 0x190a509c4091425 0x9241524c7f86ee)) (q (w 0x1fce60287f29903 0x1cfc403852b1005 0x320e0088013001a 0x44009800d100d) (w 0x6fc0dd8760990b 0x60c02c8078837f 0x52c3d540798312 0x3ec41f4c878282))) (q (q (w 0x1de2644c7910fa6 0x2492645c1ad0362 0x52646c295122e 0x229c64240158022) (w 0x323e0098b72990b 0x324614a86f50891 0x6d4646c0811919 0x11e42fa4c93849e)) (q (w 0x325e04788f8992b 0xe5a0e9c1d30741 0x97c5d943979202 0x326612f89109767) (w 0xa9264dc2490525 0xadc1cd4c9d8506 0x328623c85f0993f 0x21ea651c08f10f5)))) (q (q (q (w 0x2044d54ca58a8a 0x15c431c4ca7856a 0x234442f4ca98aea 0xb4c1d048d193de) (w 0x32ae181860c93df 0xe82628c0a118a1 0x83c4fb4cad85b2 0x171417285f293ef)) (q (w 0x235e46b8514995f 0x32c60a586271111 0x63c079880d0655 0x1b2411c88d90d72) (w 0xc2c1b48afb0696 0x32ce1c9811f035e 0x19cc1f680e90251 0x13c32b864b0dbe))) (q (q (w 0x252c0c883550aba 0x149c46c86b90cf6 0x1b2c367852b0a52 0x6bc1cc87150d92) (w 0x23ea074c0f901ea 0x18c41a583eb0456 0x149c32286110636 0x15642ae85250a52)) (q (w 0x1b2c36787531296 0x224a339c3930c5a 0x113c36e85f50b12 0x8cc11c85830406) (w 0xc6c318834b0b0e 0x14a429386450c22 0x219c1c9862d0a4a 0x80e15687fd111a))))) (q (q (q (q (w 0x2bcc33482bf0125 0x144325864f0ca6 0x64453b80f501f2 0x1c643488955031e) (w 0x1460d785590e4a 0xaa43258087104d 0x3d407c807d0ca6 0x63c0c8822b0472)) (q (w 0x1d5c18d86910696 0x14429282030c8a 0xdac339839d055a 0x47c1c9862d06ce) (w 0x22344338443035e 0x3a446e40518ffa 0x222c44480510732 0x6bc433888d0ffa))) (q (q (w 0x62c2a5811f09c6 0x189c3168cb11966 0x24e1128be480a3 0x3a6312836905e9) (w 0x80e14582850185 0xa4c1048217184d 0x2624033824904d6 0x8ce14785630dfe)) (q (w 0x9ae4458a4315b9 0x14944a88ad70f75 0x2040c842bf911e 0x93c646444f8296) (w 0x162604087da89c7 0x19a616482cf0ffd 0x862274c4e9148d 0x19ce1498295003a)))) (q (q (q (w 0x1d5e2bf8c0b184d 0x252246ec4e50db9 0x101453b4a4782b2 0x118c2a08876991b) (w 0x32ce12483569963 0x32d6008837f12f1 0x225c31285631129 0x1794317855c996f)) (q (w 0x1b3436789b71296 0x2a0e54186e69973 0x16a2215c42b0b81 0x2d2c5cf45a98bba) (w 0x177637383cc8b83 0x87c6004cbb8cae 0x1eea65ec5631803 0xb2c3ff4cbf8276))) (q (q (w 0xb0c5b14cc185a2 0x4140a981a09987 0x183c3fb8496820b 0x331e1f486fa998b) (w 0xaa2664c3870ffd 0xe0c6644ccb80fa 0xfa61f486d48707 0x33261c6838f0ffd)) (q (w 0xe72666c5931785 0x2c2456b494f929e 0x156a667c5d30c8e 0x26dc4a585e3177e) (w 0xe745dfc6cd0d9e 0x334e27286de99a3 0x2a2c66ac70b1445 0x3366584853499af)))))))) (q (q (q (q (q (q (q (w 0x2b6a66dc5190c19 0x17145fc4cdd8a56 0x33862e987fe99bf 0x60a671c13b06a5) (w 0x7244454ce581d6 0x33a607981a099cf 0x222a4a8c52b12a1 0x184c3224ceb8382)) (q (w 0x20de41b8be899db 0x33be1228bc317d9 0x152443b4ce199c2 0x33ce047887699e3) (w 0xf0a67ac47b1501 0x33de2f989b5087a 0x11ca674c07d19d1 0x2eb439b4cf98c3a))) (q (q (w 0x1e6435b81c719f7 0x158c26e84fb1122 0x165441686390abe 0x14e456b853b0a6e) (w 0x2f3467685bd0a4a 0x33f6445888f0c26 0x27a2614c3851851 0xab414b4cff942e)) (q (w 0x105c5b688769a03 0x21c32a4d03880a 0x18643224d058116 0x17841f5858c9a0f) (w 0x9e613a82790bc6 0x33da1f5c5c50be5 0x245c14a4cf78962 0x342e20488d69a13)))) (q (q (q (w 0x29da686c563173d 0xcec3ff4d0f8812 0xed434c4d118662 0x344e12d85b88d33) (w 0x1c1634b870509dd 0x345613d82850b71 0x17cc2fa85d5159d 0x2b3e23d8bf68bab)) (q (w 0x3cc4714bf78baa 0x34662c3893c9a2f 0x33ce20b8cf31a05 0x186c681c3170c85) (w 0x33be1688cee9a37 0x3476165825b12c1 0x1ffc681c31b1a05 0x14268ec5c51a3a))) (q (q (w 0x183432287990a32 0xc6c1888317065e 0x8945f14051907e 0xb2c5f1c5f31612) (w 0x223c02887ff0ba6 0x225268fccef112e 0x225c68f8d218c4a 0x33c268fc8930fb6)) (q (w 0x1dd4197826b08ca 0x222c15682d71982 0x346c1128c1084d7 0x348e58484d09a37) (w 0x346c3ff8ce117c5 0x34846778d1d111e 0x214c68f889704d6 0x23f42ad426b9126))))) (q (q (q (q (w 0xdb41cc86cf1296 0x18d422e86170f76 0x33842f785f31612 0x20fc1988d111982) (w 0x214c445889304d6 0x1dd42378bbe84d7 0x1443ff82c90506 0x222c156839d047e)) (q (w 0x118c65c48fd9a42 0x23f43ed854910ee 0x23f644582ad073a 0xcbc5f1c3390ffd) (w 0x225c0288d2099c3 0x91465b893c80a3 0xa9412d80510ffe 0x33be44b88fd044a))) (q (q (w 0xaa40548cb7173d 0x33bc3ed8549044a 0x1ffa47ec89711fa 0x152416487db00a2) (w 0x118c23788770eea 0x222c156839d1972 0x41c4a44051912e 0x190c301832b1726)) (q (w 0x9bc2b089f704fa 0x30141528c11184e 0x2fb40288bed044a 0x9ac2ed885311fa) (w 0x118c5df4051904e 0xa0c43b88fd873a 0x269c1528457055a 0x173412d85b9044a)))) (q (q (q (w 0x179222bc88b1a22 0x11bc2b089b71a32 0xe743ba8bcd0d9a 0xab433482850506) (w 0xb0c23782be9973 0x2e7c32480a30eea 0x24f41f98b4b0c6a 0x304413e8bcd0ac2)) (q (w 0x89465c82a9054a 0x115c41f83311a22 0x222c413826b00a2 0xa0c622405190a6) (w 0x340c11f8c2d0ffe 0x32dc4ea426b8b8a 0x333426887ff04fa 0x340c13583eb1612))) (q (q (w 0x9ae147888f0b8a 0xcbc3228a431651 0x298215fc31b062e 0x326c4c44457848a) (w 0x1ffc61385cd042e 0xafc690856308ae 0x1b2436788f31296 0x9ac44982b71226)) (q (w 0x1cea135c8971116 0x29bc28a42bf8ac6 0x1b2435c895506aa 0x28043dd836d0736) (w 0x223c29a8ad71112 0x11f44f446498a4a 0x214c135805093ab 0x85c124891884d7)))))) (q (q (q (q (q (w 0x21467887da94c3 0xd9c17a4a6f8102 0x2ca641f87fd10ce 0x16f435b88e90e71) (w 0x1cec2af8b290c86 0x2ca62fc883f0c36 0x1adc2d684270b85 0x19cc35589e3084f)) (q (w 0x1964349873d0d3e 0x15fc2af82f506d6 0x1ffc11585930442 0x223443380e91652) (w 0x20fc12788970ffa 0x3242074c5f90bb6 0x1dd443b8a6f0812 0x222416e845d08ee))) (q (q (w 0x2b5c29b8ccf13d2 0xd9c1b686470f76 0x17e407485d305ea 0x93c3fe888f10ce) (w 0x3a644b8d21107e 0xd441aa813f0d69 0x1af44ec8426827f 0x157c3dd873d027e)) (q (w 0xc2c39d838d0cb2 0x20fc12787fd111a 0x1cc435b413f8bf2 0x17bc2bf85bd0abe) (w 0x17d2213c5930442 0x27e223bc59108fa 0x183432186450ba2 0x1ffc17d861b027e)))) (q (q (q (w 0x176c41f888f084e 0x1744519413f88ee 0x1eec56b86470c8a 0x170e447836706da) (w 0x222450085251a15 0xf0c30c85330c82 0x11e423d838f10ee 0x4fc2e985f309a2)) (q (w 0x20fc127888f0b86 0xabc3ba8d2108ee 0x3a415682b50562 0xbd2074c891112e) (w 0x19ca09fc2b70c4a 0x93c349869f1206 0xf3c202845a8b87 0x191c2af8ad70b5a))) (q (q (w 0x1f410b85bd184e 0x24ac14982b310ee 0x1d7c4db845d08c6 0x1b243668bbf11e6) (w 0x223c2e1822b073a 0xdac1b382b7049e 0x4fc1b687bb06d2 0x1ff441f88971126)) (q (w 0x22440748867111a 0x144445885304d6 0x4fe1418d1081d3 0x4fc3238525129d) (w 0x24ec5e1845d055a 0x18aa09fc58f0b8a 0x15fc32b85610bf2 0xd4410b801d01a2))))) (q (q (q (q (w 0x1ae4350829306aa 0xe6c4e586c911e6 0x109c3ff426b849e 0x9ac1568bf90ba6) (w 0x18b441f87fd10ce 0xace448858f0662 0x2c1c01b8cf90c2d 0x15f43ff85d31512)) (q (w 0x1eec67e856114c6 0x4fc159836706da 0x20fc447858f0662 0x9f44c4413f9116) (w 0x3a2159cd110b9a 0x150c3ed44279a22 0x1eec41f8a010276 0x150c67987da8b87))) (q (q (w 0xd4c2ff8cdd1112 0xe3c4dd87bb0b86 0x25541598895084e 0xe6c36486b91316) (w 0xadc445883f06ce 0x214c074813f1126 0x29dc3ed42b380a2 0xa4c02785490dd2)) (q (w 0x139c10b888918d2 0xf3c3cc85831962 0x118c2348877067a 0x1b245df88f312aa) (w 0x20fc446839b12c6 0x16541ef85a3056e 0xd3c3748514884f 0x160c10b8293049a)))) (q (q (q (w 0x156443b84e7079e 0x25544a5846308d2 0x1b243678bbf11e6 0x223419e839d0f32) (w 0x16541ef82b7107e 0xdb43dd85371112 0x191c2928649084e 0x168c1598d110b9a)) (q (w 0x224c15b888b107e 0x14442980e9027e 0x1eec0a0840c849b 0x33242d685bf08c6) (w 0x165c2fe85e10bca 0x1bac13586d70b0e 0x7406886550ca2 0x26dc149835506a2))) (q (q (w 0x23cc35c875f0d42 0xe6c4e586c90d9a 0x18b43fe886706ce 0x20fc448824f056e) (w 0x16b40a5840c8567 0x19ac37585fd0122 0x11bc32a86510dae 0x7406885bf08c6)) (q (w 0xd541a885e10bca 0x1d7c35089b70526 0x1b342c388f30d72 0xe6c4e5826b0d92) (w 0x2462048c24f056e 0x224c15b857f042e 0x165456c426b827e 0x1d22135c88f04d6))))))) (q (q (q (q (q (q (w 0x161c2f083cf91d2 0x240c14982170afe 0x33f42b0826b0b7a 0xacc048836d0f76) (w 0xadc1268891049e 0x3a4316813f1126 0x20fc3fe886700a2 0x3322028c8531116)) (q (w 0x19a415440918672 0x5544a4832f0446 0x43405081050342 0x1cec22b87fe81d3) (w 0x225c3128cb7112a 0x190c4d689cc827f 0x4fc10785cd1622 0xd5a09fc0910a86))) (q (q (w 0x85c0d0813513ea 0x93c495829300fa 0x9ae4ea8ad8849b 0x936358865f0499) (w 0x2b5c44983df1599 0x1c9c323826b0db6 0x16ac31282150b7a 0x223c37b87390b5a)) (q (w 0x2b5c55683c28567 0x9ac23b81350ba2 0xadc1ca889306aa 0xacc32f824d055a) (w 0x4fc448824f0812 0x43441f888f112e 0x21dc07488270122 0x1dd42a188890a92)))) (q (q (q (w 0x1eec0e387990392 0x6dc3ed81a30382 0x71c3cc833d1116 0x146429888b00a2) (w 0x2492048c2b711f9 0xc1438d40e9811e 0xace2928a76827f 0x1ffa1cac40913c1)) (q (w 0xcb41998383195a 0x30a4656438380a2 0x14419683330ffe 0x189c31488ca881b) (w 0x16fe47c855c884f 0xcaa2e1c26314fd 0x4c006801103d6 0x119444345fd9896))) (q (q (w 0x18ae2ac855b09be 0x19260c989170531 0x19a6144828106c5 0x28c42ac84c911ed) (w 0x12fc2628aa48cd7 0x31b4225466b8cd6 0x1c9438c86911316 0x131426089a08d43)) (q (w 0xdc236bc6a10aba 0x99462a46958d2a 0xa241418bf88db7 0x1bae05582aa8dd3) (w 0x18ac2ac84df0f09 0x1f2c5e489b88e37 0x1dcc23187808e63 0x8f42c2473d976e))))) (q (q (q (q (w 0x23e609e8a0c91ef 0x18ac26f85411149 0x5dc1b048fd8ab2 0xb24153417d82fa) (w 0x23c0c9491784ae 0xaa24d0c0fb1233 0xaa24ddc2cf0436 0x278610d89d5847e)) (q (w 0x20b24fac01118e5 0x440b349f98c26 0x1aa41af4a018026 0x173403285b8941b) (w 0x1962a4854104be 0x28ce295813d0cd5 0x120c243894110c1 0xdfc1bd8c8494df))) (q (q (w 0x2ab636889bc94ff 0x1782566c6c91379 0x193c33a4b298cb6 0x171446246758206) (w 0x17143bf4bb79192 0xce40064bc38f02 0xcf418184269793 0xce419785fc985b)) (q (w 0x311e1bf8c4698ab 0x2292032c37f00c9 0xcf42a08c738c4e 0x16bc66284269937) (w 0x191c0ac828104da 0xe041b0835f12f2 0xc6c3214cb182fa 0x28cc3e54cb786f6)))) (q (q (q (w 0x32e62a481a30fd6 0x32e247cc52b11f1 0x30b464d8cb10c4e 0x1a3c19e85410a8a) (w 0x2f22616c33d0a8a 0x5644a48c470636 0xd844bc86470c8a 0x189444a830302fa)) (q (w 0x225c44781df0702 0x15142a4833d185a 0xe6c03486149793 0x1a04364836702ea) (w 0x236422e89790132 0x63c52c89490d12 0x3cc095810f020e 0x1eec09e852b0346))) (q (q (w 0x1f6c2a0888903aa 0xa62034c5450a92 0x14f4505807d0cc2 0x244430c824904f6) (w 0x1da409882170c8e 0x271c1bf8c4700ca 0x2254181806918aa 0x225c5e481d50c4a)) (q (w 0x223c44588530fb6 0x15240ca833d185a 0x1a60d185450a82 0xd8a04cc36719d9) (w 0xdfc14086330a3a 0x185661e835e8257 0x2f26323851d06c1 0x30b63098cdb14d9)))))) (q (q (q (q (w 0x16da61ec8bb191d 0x2aa2647cc4913ea 0x348c2ea4aa986fe 0xd8c1d5827b0c3a) (w 0x310a2eac37f0cd2 0x32c628e8c9b86fe 0x1c6e38d852b0e61 0x148c03385b104d9)) (q (w 0xd8432385650cd2 0x14dc1c0815d0c8a 0x149436c4731962a 0x16c413946d98732) (w 0x191c24c852300ce 0xe040ae864519da 0x2952033cb150a6e 0x19a45c54273856e))) (q (q (w 0x25bc1b0874f0606 0x17f4291c37f0933 0x22b22d8c339065e 0x2ec42d84a558c4a) (w 0x152c0e581970332 0x2c5619e84bd00d2 0x109a65cc627110d 0x147432382811222)) (q (w 0x33264b784990bfa 0x2e344b384df0db1 0xdfc53f85fd186a 0xce41978cc906ce) (w 0x68c19e8b15025a 0x148e1048522825b 0x1b663e3813d1141 0x2fa458ac94d1225)))) (q (w 0x1d3c4fa8364999b 0x33be556872499b7 0x3212250c89b0941 0x1b22679c3490ba6) (w 0x14ac66a490b9216 0x2284460808f0322 0x33e63e387e70db2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4427691501835755520039),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,564555065922452710034360025104),(19,70427603630808318149271692),(27,1044959372726878408),(40,117660630597718),(50,1058459724436316316),(51,75263712908798533414658194),(52,7637816840460224962713),(59,923333041904107668),(60,544755279439118145865691332752),(72,56823682922940828496551968),(73,15906234541),(76,136905506914365),(107,8117414157133615882380),(116,86441553765684210439553055),(130,5903674262249740066958),(144,47525417885100442990887960881211252750),(149,1099008615904665773),(150,7084391993103103500375),(155,123615100178952994481725446),(159,133605831172243),(180,981886983952629915),(181,7822338331537795268742),(190,995398333932773533),(195,68916151262426398723309708),(202,1425454),(222,132502762274846),(223,684626314707345437),(233,869298093987979409),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(257,8744693534779314937998),(258,92918531571846),(259,95117554827398),(266,23757471843),(268,161630893957126),(270,792729753027223687),(281,6125901792013389058371239960510511),(285,109962371203209),(294,1072104436920664117441204715567),(297,1058456975657246874),(298,10994736881380184383498),(309,8892393618397006635153),(310,1053937981860438154),(311,1053944578930204810),(313,111225344855148633803726895),(315,133605831139541),(316,111234457600773036735569960),(337,6936818041613878378638),(345,12766142244557404200991),(351,16309379253),(358,8412584591307564245134),(371,864788446912544912),(373,1080969475564880016),(374,1058442130840871051),(378,2312459633934371870328195140411426),(387,1099011912359174291),(388,1089973376486105234),(430,6936818042713054355603),(439,53199119357155448965939336),(449,7896044221049846505558),(458,109411771653779054783848495),(459,2398346971951317467174),(469,134156593365165),(474,14794739153262386675778),(485,1468216364308684806),(486,1468220762355195910),(487,202864257794080),(488,7674777890850203615367),(490,133606434652190),(500,16617155289764583561958757454873444358),(501,132506923434160),(505,15168250022),(506,13355909257),(511,1932097572362125344),(512,1049431082355728518),(513,1085486271345270920),(518,963872585577275478),(519,12175328513094859710474),(527,136905372819625),(531,16644980823),(533,269902968788200383292715319340),(537,129207784546474),(538,62871706699349633019265160),(541,435806883542358030672054009992),(544,1067447680156934282),(551,86441553675605619815735313),(555,1851561),(569,1085492868750647503),(571,132504641470609),(575,130307765969102),(578,2332724719933924086383570313297926),(581,12470512451469814947858),(588,9150431840106301423770),(592,539769967974524117407022727196),(596,981904030141407378),(604,98832748210268439733944326),(616,1062974870412394684),(625,264946673646399610962649014289),(628,12987052816778052313120),(633,1094492921246490777),(637,1121521666105114777),(638,125359158403281),(640,136904567341208),(641,136354006220952),(642,869289846577012881),(657,1116995524006092954),(664,1085496717980950733),(665,133606502260949),(666,125359158419656),(680,8892357588502288433356),(683,297137347420929252496962289698),(688,16242262243),(690,136355885244595),(708,7895918079570966880271),(710,1621361843598065704),(719,1121530462063894697),(720,1117024664621220008),(724,109411956121227489735745578),(728,9150611984089651290262),(735,29319698112917294823948302),(736,1017931177355690127),(737,846779546028187787),(746,9187564041574429335706),(748,1099010266178748588),(750,1837515931799576582),(755,96768768532615),(757,8892380107049778143374),(763,8892393620597372199057),(766,8412557569709464420502),(778,8633923006042299809964),(779,1099008064873668765),(785,74962330121231250302075057),(789,871584748658219278653379051537),(793,16376365229),(804,14206428078128464511811598),(805,14351864145614343323654),(806,8633913992245169733770),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3023169),(814,3514655),(815,3547451),(816,91583030719768197303885838),(819,3350797),(820,130304678666394),(821,29319845736439717038383130),(822,3481873),(823,3514641),(824,3547409),(825,11143157505202449629224),(826,212945635287595744712930181126),(829,3449113),(830,3547417),(832,3416349),(833,3514653),(834,3547421),(835,3023135),(839,16644751456),(840,3547423),(841,14499591230488700059682),(842,247606446115881701997610811420),(843,14499591248083033849922),(844,297140067504086453401722355778),(845,846779546028318854),(846,3186983),(848,106690913674791253176475662),(849,3186987),(851,3350827),(852,16375980203),(854,3481903),(856,3547439),(857,3350833),(858,34458075442046894512341010),(859,13355929156955920621615),(860,3383611),(861,3416379),(864,129207784136843),(865,8375758671999640330382),(866,3350845),(867,80273610948675),(872,3547457),(873,3187015),(874,2028448957264014187361744988487686),(875,29319661219454985995280398),(876,8855419025868774957083),(877,8670811983992216232071),(878,14942313105852063088706),(879,15052993570294320398402),(880,3318091),(882,80273610948709),(884,136905372442797),(885,932341341542989959),(886,711649014735487006),(887,3023183),(889,3481935),(890,2744623),(893,282280555275775397087943393298),(895,133606502392010),(896,3449175),(898,2434136767347830231678982132613144),(900,2842945),(901,2842911),(904,3514715),(906,4464548965583463874585),(907,1089951383434608754),(909,7140022261010309280721861058682912),(912,34155991763778153507848224),(913,1080944184179867760),(916,15570878633),(917,105563720646689),(920,1117013116661907613),(921,267427390867211961919565250574),(922,1562807901146923050),(925,16309305525),(926,1080977169931051089),(927,702641815480746012),(929,134156593750236),(930,1116972981198831736),(931,133603213361287),(933,1053922586415644778),(934,3579064710499651502097),(935,1026919683100868776),(936,1441187618846146589),(937,3449209),(938,1085489020191482032),(939,9150666048727065870478),(940,1053937981860438171),(941,539798683541831705747122258066),(942,8633918497494601515146),(943,3383659),(948,40546383076395453259024140977657069724),(949,1445708812606111776),(966,684627416971264024),(983,282270278151781429998077952006),(984,133603280773274),(999,133605831188693),(1000,1117024664621293736),(1014,75264598474123358255087816),(1015,133606435135689),(1017,56221544654215406439940154),(1018,864771402066083904),(1019,133605831123122),(1021,927821796849270862),(1023,963869287847886934),(1025,981864992377716826),(1027,80273610948704),(1029,24181431311140196295327758),(1030,1414228693312036890),(1032,23879015370781403396653070),(1034,1292583126337929242),(1036,1441205211435073561),(1038,1099010266179010764),(1039,34155991763778151360233489),(1044,74962440810706193436082348),(1045,8965964399367460831366),(1046,9003105606939157643476),(1047,127558517186767),(1048,34156139369260888915304480),(1049,8670987639222433071242),(1051,34155733486838174628413472),(1126,783705507583754289),(1127,106115422830746),(1128,8855301942176215605295),(1129,12322934001327489499206),(1130,100954456603859264345817158),(1131,27808651491857247890653210),(1132,3383583),(1133,2629919),(1134,1002768005516987078039959044162),(1135,10551947485558790660121),(1136,1117024659184681049),(1137,10551947470165694996502),(1138,5801383230797183359292692140400662),(1139,846779546229465235),(1140,238048629882912),(1141,157784281055264),(1142,2398346977998832664602),(1143,133606435258566),(1144,1026940026482163865),(1145,3383599),(1146,12986944725439260139551),(1147,128108272861353),(1148,29319808829410534100279318),(1149,2028448957264014187371642338213922),(1150,871584744636806551487048318993),(1151,11946762390),(1152,1445681871819456550),(1153,166580374077472),(1154,9150666049830000328902),(1155,1508768004556062768),(1156,1058448728514674830),(1157,794814331634034506246606020622),(1158,8966203116540420317386),(1159,103366643761179),(1160,133603280773290),(1161,1441214007527989280),(1162,8855419025868775497821),(1163,842269349196734606),(1164,10551893420373096783894),(1165,8855139778499468304443),(1166,136355548889175),(1167,14315123807345938333762),(1168,136352327458880),(1169,12987016787981636935697),(1170,10551947470165694996494),(1171,86441775180659589822799886),(1172,136903963148469),(1173,11142315338119512449038),(1174,747772005199160331514836926478),(1175,136126905203972540194209550650157849239558),(1176,226503757791264),(1177,1094477525801844870),(1178,1058470721632542810),(1179,1080959577744744497),(1180,1085496714558021771),(1181,132506923630800),(1182,15571108015),(1183,8338793078423386849326),(1184,136905506832562),(1185,19647258394216945615552526),(1186,29319808829428677921341469),(1187,103914385440826),(1188,963850593868234838),(1189,3514721),(1190,2892097),(1191,3579082725450198679584),(1192,29319808793399880902377501),(1193,1292586425543950368),(1194,3383643),(1195,2892123),(1196,72846340947973834312122568),(1197,103914385702970),(1198,8633787827675942182942),(1199,120959232483488),(1200,11812593834),(1201,29319845722916825407553568),(1202,1445681871819423758),(1203,1876188),(1204,869298093920985248),(1205,106114617548960),(1206,11946811542),(1207,1876156),(1208,136353804664890),(1209,136353804435486),(1210,133606032556210),(1211,16309330098),(1212,103366643826827),(1213,1058448728581857446),(1214,1062978718233223343),(1215,133053792854080),(1216,136355683762240),(1217,133053792575552),(1218,133055269830720),(1219,136905506963634),(1220,133606502391978),(1221,3383631),(1222,29319698112943136232964110),(1223,29319698112943135964528654),(1224,3416411),(1225,133606435078322),(1226,136905507012824),(1227,846779546229530781),(1228,1292577078822617102),(1229,132504909906065),(1230,132504440135849),(1231,1085473625686253728),(1232,86441406191725022686732313),(1233,16644874454),(1234,15570878639),(1235,11745443982),(1236,8929061886975671803965),(1237,2398292919958622093326),(1238,8966180598542350631118),(1239,981870487116439579),(1240,16309330130),(1241,2028466290842674116885172300431366),(1242,132505715417264),(1243,3481969),(1244,12987052816778589241376),(1245,96218610016398),(1246,1441187618040840209),(1247,2398292928205429145614),(1248,6494024117452704669832),(1249,102816485359770),(1250,12550840474),(1251,133603213492374),(1252,2028404384168011861222355525255174),(1253,19647258394225192691040270),(1254,9150688575525389566132),(1255,9150422825756194070571),(1256,1085497266528592045),(1257,8892393606303452627088),(1258,96218610188430),(1259,1103503419372044444),(1260,3481963),(1261,32644945066126123295170586),(1262,842269349196808334),(1263,96218677321870),(1264,11745435790),(1265,3416427),(1266,14765490285),(1267,14764843069),(1268,132506990543049),(1269,8560226104488653357120),(1270,8296213655892576140887563882962958),(1271,869298093920878737),(1272,8855301946026721869968),(1273,7084401006900703273116),(1274,1026919682631098536),(1275,136352328163480),(1276,9187573047676253159636),(1277,133603213525146),(1278,11806979177636813996064),(1279,132506319397062),(1280,564566551012904980684949651611),(1281,12987016787981636993041),(1282,134156727894203),(1283,9003105586045751910546),(1284,136905573990569),(1285,8154384215269987958920),(1286,1098981675722227885),(1287,10551929440923711389721),(1288,133605831098555),(1289,264946977058585753522872246294),(1290,15168299143),(1291,14027399334),(1292,194068164771872),(1293,1085497266528428177),(1294,132506990420137),(1295,1085496716772614289),(1296,136905372598448),(1297,104576031414278396255133725),(1298,32342381650910976496230442),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,129757137477805),(1302,10551803340134145040406),(1303,1562802403186245664),(1304,29319845736440270149648410),(1305,3579078225696647274525),(1306,5866758253904959512715),(1307,1589814654229102662),(1308,29319698112943136233275424),(1309,102815746965565),(1310,29319698112917294823981078),(1311,13577312604388730871887),(1312,16175087785),(1313,136353804386393),(1314,129756131057852),(1315,64684431138816591129526358),(1316,3579082729848245190688),(1317,15570952327),(1318,1085497817626738888),(1319,75264487762133718606119112),(1320,1094504467058360499),(1321,34156139337730741036646417),(1322,16241336416),(1323,118209446797447),(1324,29319845686869884500394006),(1325,1562802403186180128),(1326,9150666049830000468166),(1327,995415378108162204),(1328,6309538610083787038752),(1329,16711958697),(1330,136905506963637),(1331,136905574195416),(1332,136904365957321),(1333,120960037912749),(1334,136905507045596),(1335,75262716622425737883443264),(1336,11584965138294637936671),(1337,106114550431790),(1338,136905506832565),(1339,12765561280205473407007),(1340,1508759207657734176),(1341,136900741677086),(1342,240188175867049786649616834577),(1343,103916399558752),(1344,8707921672962785788108),(1345,98833855168052293745909794),(1346,134153036505261),(1347,1585388571379564624),(1348,136905372827856),(1349,10551893412126692425745),(1350,24181431293125797785845774),(1351,24181431293125797785845777),(1352,1950111969327939609),(1353,134156726722611),(1354,74962366798520776547041430),(1355,34155069322960886986653713),(1356,1117025764266959021),(1357,15167463495),(1358,12765628834750780817487),(1359,106115422896298),(1360,1288114707726852110),(1361,134704335896755),(1362,27808651527870649867649046),(1363,157784281153568),(1364,129205167038618),(1365,1085496716772638893),(1366,1950094375933706257),(1367,2842927),(1368,10883876259756947619846),(1369,792729752087707787),(1370,8892389113699881304268),(1371,1085473625619144864),(1372,13288915049),(1373,15975290227836303171606),(1374,1085496718383251629),(1375,4169432579004432777248),(1376,132506923532469),(1377,1117025764334338260),(1378,1062978719844114637),(1379,1089973375546343570),(1380,1121529913046376658),(1381,1094477525197996179),(1382,1855518783758925841),(1383,1085492868750647441),(1384,1121521666105204940),(1385,98832305488410670100766730),(1386,1630397080533745738),(1387,125359158263965),(1388,1062974869808316573),(1389,12765561280206010277917),(1390,3579064711051689197600),(1391,175934544551968),(1392,1058448728716075162),(1393,133606435012778),(1394,869290946491195534),(1395,136904366022857),(1396,1044959372928270542),(1397,100957333602311148436799560),(1398,132506319511753),(1399,4169401058205087563793),(1400,175933739245600),(1401,117269494144196338226946082),(1402,129207381868717),(1403,122407096840658888262115334),(1404,1085473625686147217),(1405,1441187618846318624),(1406,129207381745837),(1407,136903963140277),(1408,102815478497427),(1409,122105197422654854925770786),(1410,1094507216374522057),(1411,132506990485703),(1412,132506990485680),(1413,102816485187738),(1414,15168364679),(1415,129757137445021),(1416,129207381631133),(1417,102816485294234),(1418,1589832795231215648),(1419,133605831155925),(1420,102815746990234),(1421,792729752825897095),(1422,1058449279075868826),(1423,133606435135701),(1424,1085463729074946190),(1425,134155184021661),(1426,1085463728604979342),(1427,127558516859049),(1428,1445717610041507888),(1429,29319845736440270149992480),(1430,8670987648019868237962),(1431,96768768688297),(1432,103366643761299),(1433,10551947455322220896270),(1434,5829873742162616893457),(1435,941365585442832528),(1436,6936818041062713122950),(1437,564555066033151200969620537478),(1438,1085495065357689003),(1439,8043465016613079097377),(1440,32644945066125572801159182),(1441,119310502117542),(1442,124259244040358),(1443,1098998170074448028),(1444,15369691343),(1445,15167774855),(1446,57124143269719434202447886),(1447,87421308977238),(1448,136905372745894),(1449,8707845098571758911578),(1450,119310904795302),(1451,10066747431),(1452,19948751938826356519944198),(1453,136905506963643),(1454,4178636939804741314811721683304474),(1455,711647911263723535),(1456,927828394320977935),(1457,13577312602188029493265),(1458,34155733468823776722681870),(1459,837768498281513018),(1460,7600896314770914394139),(1461,1085496717980573866),(1462,12322934001327489499150),(1463,911186135677808726171221499951),(1464,7600923336362504347663),(1465,8929034874177625145458),(1466,9150611980242568675448),(1467,68915892971992665942253714),(1468,8929061897423448850567),(1469,8412526042313250930856),(1470,15839232093),(1471,846779545692659851),(1472,846779546095444138),(1473,846779546095444141),(1474,842270448842809478),(1475,810742502202261534),(1476,1067468024477974672),(1477,1117025764334076084),(1478,864790096045736000),(1479,58035339234529919429312576),(1480,8892118868581959295122),(1481,97868280176775),(1482,7084337941660231131200),(1483,8892118868581690892434),(1484,7084391984856363483200),(1485,102816283992218),(1486,7637699726526800527495),(1487,1017931177355690118),(1488,133606434980006),(1489,133606435258534),(1490,12550840490),(1491,11745444009),(1492,15167963207),(1493,995415378779332754),(1494,1932097572630626336),(1495,6862977020473640075402),(1496,15369715868),(1497,129207784399021),(1498,129207784300717),(1499,1117023007769755754),(1500,9150287705671201398812),(1501,9150566928848098377817),(1502,837755298839748666),(1503,97023233508805795637493792),(1504,1860030631871332366),(1505,1067432284041068560),(1506,12322906976431257542726),(1507,12322906976431257542670),(1508,1062969921200677042),(1509,846779545893945483),(1510,136905507045564),(1511,15167963241),(1512,125909249736910),(1513,995413179554291858),(1514,36574175493945280184918033),(1515,124256626532487),(1516,16376365237),(1517,1026935627428765867),(1518,102816283992234),(1519,133603213549738),(1520,959381633421082768),(1521,963869287847764054),(1522,130303873360038),(1523,117658348625950),(1524,12987016787981905813536),(1525,70729023428980979902275750),(1526,128655344132265),(1527,16711909557),(1528,12765628834750780792858),(1529,606664070385771537973663629468),(1530,133051510874142),(1531,75264524628591469214933137),(1532,136905372827824),(1533,16108036313),(1534,7896134288640320413774),(1535,1053925882802675799),(1536,136904365695145),(1537,1089954680358510679),(1538,96768768655499),(1539,8892199937224012447774),(1540,129203220455454),(1541,128104850071694),(1542,279803768576604355822398685198),(1543,1103507266723184821),(1544,8744810635517526139046),(1545,8412584589108406747304),(1546,981899631557959818),(1547,8671001163217602461900),(1548,1058471821681836238),(1549,129207985979598),(1550,16175112368),(1551,133601804148883),(1552,73449327879534231757643840),(1553,601696894136758918143689146432),(1554,7084252339176946802713),(1555,1117024664151195814),(1556,963876435814318166),(1557,8707921672960638042284),(1558,1121529913717514418),(1559,1094504467058622643),(1560,788217356098846858),(1561,927820695659610193),(1562,1116991675178483832),(1563,14362239072),(1564,13355924648408021327914),(1565,8043492070650799120522),(1566,1089970077414260850),(1567,8892389116999019921579),(1568,132505111232685),(1569,132505916637357),(1570,9150675064173530349741),(1571,130304678707373),(1572,124806650757288),(1573,1026923531391565992),(1574,68915413320611904489603206),(1575,1012654900665982928595003260938),(1576,1085463728873529489),(1577,8412557564211637756058),(1578,1026923530921648278),(1579,1117021913157689517),(1580,96218677100679),(1581,5829819707764255350814),(1582,1017931177355714694),(1583,133601266843678),(1584,136905372655767),(1585,1022419931495760042),(1586,16711966892),(1587,716155913770188824),(1588,2398346971951317434382),(1589,810742502202212376),(1590,10551929462364255281166),(1591,1053941280395296874),(1592,846779546028318867),(1593,136354072313943),(1594,14429143118),(1595,927840490828922958),(1596,981870484633411611),(1597,86446239585456102966550542),(1598,981897975645864011),(1599,134156257861819),(1600,96768768655403),(1601,68916815309192502525001821),(1602,98967590600800),(1603,711654509138894875),(1604,7896044219949998620695),(1605,79167052046361),(1606,12766061180315008196639),(1607,8707921674059747000488),(1608,24181431311148993462222862),(1609,264948488215770193770485899281),(1610,1085495067438088337),(1611,13023757126250176700438),(1612,1094503914685292717),(1613,132505916629165),(1614,851276548451680422),(1615,11806425149670160719904),(1616,8892393620597305114769),(1617,927794302950825999),(1618,14429192270),(1619,2398288416358994722833),(1620,16711983320),(1621,134156727763131),(1622,869298093786661009),(1623,1085496716772778129),(1624,1085487919270305947),(1625,1414224295198343194),(1626,8412557569709867073675),(1627,15839223989),(1628,136353266982990),(1629,212947450041573385342862573574),(1630,1121529913650045097),(1631,7895909072372517560347),(1632,8892294512816187367510),(1633,13577312602188029632529),(1634,8966135553199758000274),(1635,2312442309725920209139147519655954),(1636,614084455110990561109712486487),(1637,96768768655375),(1638,34155733486838174628306976),(1639,8892357567608949940381),(1640,56823682922941378252374048),(1641,1010195645752699359689353789506),(1642,86744375574962615928217629),(1643,2170445636063934371261629612638225),(1644,8892393618399221735600),(1645,8412557569709464420506),(1646,12765583798204147130397),(1647,136905372819632),(1648,117659288150102),(1649,11584825526706189361181),(1650,66497856775238581778325651),(1651,963817603619627025),(1652,720663361888641039),(1653,963817603619627037),(1654,136905506914492),(1655,1589806405744066577),(1656,117658415185998),(1657,9187564046521761734752),(1658,596758434229898203642755399825),(1659,8892357585753643548848),(1660,39881586497184346132182600660891852832),(1661,1634859997224173600),(1663,132506990485670),(1664,1360184397399375886),(1665,1933493),(1666,122406174417886809864421391),(1667,133605428469948),(1668,1292559484488859662),(1670,8966176083396844109958),(1671,104576031414278396255363103),(1672,136903560364118),(1673,1062978718233125037),(1674,129206173704365),(1675,10552217703737335218207),(1680,133055269249110),(1681,8892393618398416175280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081626,get4 s2081626 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081626 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33f62f9847b0a79 0x14ac66accd51665 0x27d450083649a17 0xb7466c8c9a9a33) (w 0x242c1ce4d1b8ba6 0x4dc22f8cd29217 0x644274855b0ab2 0x1b2436788d91296)) (q (w 0x334e66c8646826f 0x14b6297852d0dbd 0x33f2297c8eb1665 0xeac2e98c9b096a) (w 0x190c23d89d699fb 0x34762e283eb0c8e 0x2d4a67ec2dd19f9 0x101428685bd0b4a))) (q (q (w 0x6445b6827317d2 0x23644c589b71296 0x1b2436686cf0492 0x23c15b839b1396) (w 0x2d4e292855a8b4b 0x347e0e587310a95 0x77c0cb81990b61 0x1a419e888f1a3e)) (q (w 0xd9c4854d1f825a 0xa5a693c08f1a4b 0x1b2409b88f30042 0x23c693839b1286) (w 0x18541818d20826f 0x223c66986158b8a 0x65415b8893055a 0x2f8e1bd8be29a53)))) (q (q (q (w 0xadc4498d1b1a52 0x223443381a3026e 0x7543dd87fd111e 0x34a60ca81d10fb6) (w 0x4e401086570a59 0x64414b84e9019a 0x1b3c46c88f31296 0x349c1cd89430d92)) (q (w 0x18543234139811e 0x224c68d8be3112e 0x34a42928139056e 0x7443dd854b0fb6) (w 0x21dc44b8d1f03aa 0x223c3fe888b10a6 0x1a40d18867111a 0x185619e812d032a))) (q (q (w 0x198412482170531 0x19861818911138e 0x1dcc3ec82b51215 0x2f8e0ca854716c2) (w 0xf8c21285270e09 0x112c224855b0aba 0x119455686f70e4a 0x22f44578785114a)) (q (w 0x444330470590ea 0xad431287829a3f 0x151c5b08d1f1216 0x1f92693c381032a) (w 0x11242048d299812 0x1d942328aad0dee 0x2d8429f8d270fba 0x6541c08be30a8e))))) (q (q (q (q (w 0x1f7c68f8a549a4f 0xe045f187051a4e 0x14fc19e81a3023e 0x18542a38b6103be) (w 0x4b6096819500d2 0x21845f1c1350f61 0x1c9434886250322 0x34ae6238c549a4f)) (q (w 0x191c695830312fd 0x251c693855b0a4a 0x218c3b787d508ca 0x4b442d885710a2) (w 0xd340d181df16c2 0x151c19e819500d2 0x2cca096c6150222 0x282c4eb497f8d22))) (q (q (w 0x191c321807d04f6 0x4c41bf8d1f1222 0x22141818d2b18aa 0x68c44387d90c4a) (w 0x2ec40888547032a 0x30d2098c53f03aa 0x17cc65b82dd05c6 0x2fa422e88c9176e)) (q (w 0x264438c8a230ab6 0x14ac599868911b2 0x23c45788a50f96 0xdfc62a49d7832a) (w 0x34be0888d1f1a5b 0x1f22698c6251145 0xab468e4d338c4a 0x22e446388c3026e)))) (q (q (q (w 0x288c5f4881710e6 0x23644c887190c4a 0x23c6998b330d12 0x34765d88d311a5a) (w 0xadc4508c9b18a9 0x200443487bd0272 0x34bc68e85251136 0x14fc0888bb1011e)) (q (w 0x34c42958d329a63 0x23c69781111a3a 0x34bc52a853f1762 0x14fc5d8808f13ae) (w 0x33f467c49d7832a 0x31541bf8c990122 0x14fc5d881110a8e 0x326431287e89933))) (q (q (w 0x4c44eb87df0fd6 0xcf40ca80690346 0x4b40ea86150a8e 0x217c1568aaa8263) (w 0x2fa414b885d08ba 0x315410b8a230ab6 0x271c4c886ad0e32 0x2184344868d11b2)) (q (w 0x21543128b330a56 0x218c3da87d516e2 0x4c442d885710a2 0x14fc088812d03aa) (w 0x65419e86150a8e 0x19aa034c1a300d2 0x6f453d412d8296 0x185615b81318fce)))))) (q (q (q (q (q (w 0x23d42ac84610a59 0x2aae32e894b13da 0x2fe264cc6290f91 0x1a8447a4b899712) (w 0x11944758193098a 0x34761c78c428d43 0x34be43c81410f71 0x34c619e806912e1)) (q (w 0x113a699c4df1289 0x31cc313878511d6 0x34de31387849a6b 0x34d669a8d39856a) (w 0x14ac69dc6270f95 0x34d40ea8c73025a 0x1440ca81a31a62 0x1a3c2a0833d00d2))) (q (q (w 0x33bc47a4d31867a 0x34f60d1876d08ca 0x189c3c286a1110d 0x34e40d1818b16c2) (w 0x65419e8d3100a2 0xdb469d46a180d2 0x64409d8d3a9a73 0x34fe1cd86c911b2)) (q (w 0x34fc6a0c08f1971 0x2a9c0c84d3f9a72 0x350431387cb0276 0x25c435081d51a72) (w 0x1a402881950346 0xcf43478d31067a 0xcf42a489728d43 0xad44a24d318d42)))) (q (q (q (w 0x7443dc88790ee6 0x20f426f81cb0a86 0x1c6a69cc8870fb2 0x744420876d19de) (w 0x68c3e981cb0a86 0x35060e589728e37 0x1e143b18d330eed 0x22944a887ca9a67)) (q (w 0x34cc232862712a3 0x34e46a081df0a86 0xcf43508d310e36 0x1c6e034819500a2) (w 0x1c6c0e8c1d112e5 0x34da38dc33d0d42 0x65438d82b503a2 0x1a8419e806900a2))) (q (q (w 0x32120e8c33d0d1e 0x17ba350ccf31436 0x14ac096471b846e 0x14419e89209437) (w 0x33720e8c06903a2 0x17944244d31898e 0x136c423862f121a 0xf1420284090a4a)) (q (w 0x112c224855b1096 0x1bdc39287490c4a 0x44469e8aad09ba 0xad4232833d109a) (w 0x68c41e88410eda 0x151c2a28b610a7e 0x2b3646c8acc921b 0x2d8463a8773124e))))) (q (q (q (q (w 0x1282699c5470a8a 0x156c47a842d09ca 0x1c6405ac0b509d2 0x119434688d90cda) (w 0x252c05a442d90d2 0x2d643484650cde 0x1abc1cd834f0529 0x10b40c880b50d9e)) (q (w 0x3a205ac2b5114a 0x128605a842d959a 0x13962de83951785 0x112437f84090efd) (w 0x2c242f9845d166e 0xab415b893709ca 0x1b243128783073a 0x1a3446c89e30de6))) (q (q (w 0x1ddc3c280e90d12 0x243419e8d330942 0x15145b0853f0346 0x77c0b78069032a) (w 0x1de2272c1d10a8e 0x210c43d8899085a 0x1a40ca81a309ca 0x10b60e8853f0a8a)) (q (w 0x21241ce82ad07d5 0x156c5f4884708ba 0x264436487191446 0x2ef4599868911b2) (w 0x20f442087b3011e 0xe6c148835489cb 0xfa2148c6cf0d7e 0x156425280c90852)))) (q (q (q (w 0x5cc0ba88e30ab6 0xa44341865d1296 0x34bc3dc836d0a56 0x21943fc887d18ea) (w 0x1514045808f010e 0x17fc66340c98a7e 0x156424e80d50852 0x33740ba83530ab6)) (q (w 0x34bc3dc836d0a56 0x151425e887d18ea 0x1d443de41738a7e 0x32463d88d90d92) (w 0x1a040b941758a7e 0x1c6434489910d76 0x14fc0648c7b11b2 0x156420388dc82e7))) (q (q (w 0x1b721f4c4e914ee 0x13a41f485290a4e 0xfa457d8b0287d3 0x1edc3e087ad0f96) (w 0x5cc1ce87510853 0x1b2438c833d02ea 0x31ec34488d91322 0x6540d184e50192)) (q (w 0x74429f854500d2 0x2a9a064c42d03aa 0x22643df80e906da 0x754064884310f6) (w 0x1a40ca81a3085a 0x3260e8853f0a8a 0x1b24479892d1a51 0xad419e87eb137a))))))) (q (q (q (q (q (q (w 0x15140d1876516c2 0x151c03480c9032a 0x20dc098442d83a2 0x1f743d5852b06da) (w 0x151c2a287d90a7e 0xd54604895c8263 0x1fac1cc86c90d72 0x1eac643836d0262)) (q (w 0x1f4c3ee842d03aa 0x6540d180c90fbe 0x74429f854700d2 0x23bc47b8b8c8193) (w 0x18b44c082bf0ac6 0xed43838b1109de 0x156c1f185250a4e 0xf1442788590e9a))) (q (q (w 0x102442e8465151e 0x77c2328449080e 0x12f40d1811f0ede 0x21442a387d510ae) (w 0x4c629f88550a8a 0x1bec06a8cb315c5 0x13bc31686251302 0x118424e83b50e0e)) (q (w 0x213c42c855b0ab2 0x1014203852b0296 0x33745118a7710ba 0x4c40ea87b50a56) (w 0x1aec4c886f30e32 0x52c344868d11b2 0x21445b88855124a 0x32442b88390faa)))) (q (q (q (w 0x12f42a385450a7e 0x68c034819503a2 0x6dc5664069823e 0x272c0db8d248193) (w 0x4d415a83630492 0x2040db80c90322 0x6dc48540c98702 0x326064819481ab)) (q (w 0x324098cd370ee9 0x2b3459940c9867a 0x14b447589ec83a3 0x23f426f88f508da) (w 0x21a43de88a503ab 0xad40db889b1002 0x34ea0efc1950102 0xad42a081df0a5e))) (q (q (w 0x6540408aad0e4a 0x7443dd41df836e 0x20419e81df1112 0x7462a081b7032a) (w 0x1dd43bb8a330ec5 0x7460db854103a2 0x1c9419e81d5110d 0x1ee428482b5155a)) (q (w 0x1fe443e8b610ee6 0x7442a5887710ca 0x6dc0ca818b0192 0xd7c62389f48193) (w 0xfac16e8c8e83a3 0x2c542ac41d58b8a 0x14dc672806683bf 0x2e72033c15d0702))))) (q (q (q (q (w 0xfc087809f0452 0xed60ad8a4682bb 0xc0c662815d03e1 0xf8e0ac815b0a82) (w 0x10b62138d21112d 0x1cc0c243e387c6 0xe0419c849888db 0x59a1f1c3e31616)) (q (w 0x1b0a252c0090016 0x284423a843100fa 0x2c04071853d0cc2 0x18640b38647020e) (w 0xc0c3b48cb5188e 0xdfc03281b7032a 0x15045d8832f1402 0x309a23ac18b0672))) (q (q (w 0x15845c58c470646 0x1941bf8cfd08ea 0x2ec419c832f1402 0xcf41f185410316) (w 0x312c4e144758192 0x1d3c68c44e98022 0xce4197852309df 0xcf41f184751762)) (q (w 0x326064818b0a82 0xcf4197837f1991 0x21fc087833918aa 0x5940b187fa821f) (w 0xcbc2918c7687c7 0x43c1f1833d0672 0x62c064854b10ee 0x43e1be8bca8193)))) (q (q (q (w 0x1aba033c44300cd 0x19c39843e3975a 0x324221854b00d2 0x4c00a40678316) (w 0xdfc66d4015801a 0xa045fc447586f6 0xc5618a874e8a5f 0x191c664832503a1)) (q (w 0xce4197839906ce 0x64446c86c912ce 0x23c0db81350a3a 0x2aac367451d832a) (w 0x202443687c309be 0x11d461a83990ace 0xcbc24c852306ce 0x6dc19e851d0672))) (q (q (w 0x110c2a58195011e 0x1476033818b0192 0x4de0db8139026d 0x224c3ba8d1b19c1) (w 0x225c09b82b7056a 0x223c3fe87bb067a 0x19c28e8867111a 0x62c06484430a96)) (q (w 0xb7455e4067832a 0x4de1c7846c8193 0x112c47a84c30325 0x117446c898b1296) (w 0xe6406386c90d9e 0x6041b38283025e 0x4be03981b7030a 0x4e61c7853b14d5)))))) (q (q (q (q (q (w 0x3b6076838d0305 0x1912236c5d317f1 0x23ac4724315862a 0x2312261c1b70316) (w 0x24bc493451d939e 0x1b245df88d908d6 0x130c08080ff073a 0x206c45e887506ce)) (q (w 0x229409685290a4e 0x231207fc195036e 0xcbc17a8c351622 0x40640d88750672) (w 0x8840218b550805 0x174c2e88c350786 0x191c464861b0c32 0x4041b380ff0c8a))) (q (q (w 0x65469a84270c52 0x14ac3e58525117e 0x150445281b7025a 0x4061978c3481ff) (w 0x17cc2e98c950b26 0xab415b88c908f2 0x6542a08d3501fe 0x1444b88627036e)) (q (w 0x26aa07fc067067a 0x30d2201c08f036e 0x14dc09b86450c36 0x4bc61a44c386ce) (w 0x130c4b1832f0a4a 0x23ac19c8191026a 0x11943c28403098a 0x6dc69f84270dae)))) (q (q (q (w 0x4be0ca8887011e 0x17d42c985d30201 0x232436b845d0be6 0x23c09782ad056e) (w 0x6544b881b7110e 0xcf407f854b0c4e 0x62c034806700a2 0x3fe5fc88c680cf)) (q (w 0x242a080c4f30785 0x4be2a28887011e 0x1f2c097837d18a9 0x22fc0db88eb1666) (w 0x221c047853f114a 0x3152097c1110a8a 0x22fc1b389d7199e 0xadc46482ad0222))) (q (q (w 0x23c29f8705025e 0x6dc25e8545110e 0xcf40ca8067023e 0x100e0108674825f) (w 0x5141b182490532 0x64c0c881350292 0xe6436488d911e6 0x206c43a84bd023e)) (q (w 0x221c047853f114a 0x22fc0978d2d0a8a 0x65403381b70222 0x29844e3412f867a) (w 0xd9c31288851222 0x130e0888545036e 0x85c1cb824917bd 0x189444289c718aa))))) (q (q (q (q (w 0xe5e088854510fe 0xe5a262c6251109 0x333c67e43978986 0x151443f853f0987) (w 0x151443f8c5506fe 0xad444187730222 0x15141cb82ad056e 0x11dc526826a872f)) (q (w 0x100a291c4f304d7 0x64414b8149028a 0x250c36488d911e6 0x311462a46618736) (w 0x275c0b786950616 0x22ec45c88c70f06 0xadc316834d0c4a 0x35415882b5055e))) (q (q (w 0x4441b381b71a3e 0x205a06ac195011e 0xd9c68f80d50c4a 0x3560ca81b7011e) (w 0x5be0f281e30531 0x23640c881350b61 0x18b44b783990d92 0x3540ca8111011e)) (q (w 0x2ec462a40d5836e 0x3541c0837f0cdf 0x6541cb81110a7e 0x229206ac067025e) (w 0x3a2097c53f067a 0xe3c5e64397954e 0xcbc5ba46758b9a 0x1f2c66788bf0672)))) (q (q (q (w 0xe6445f836706da 0x1b2415682b71192 0x221c07488d911d6 0x654097833d109a) (w 0x3540338545036e 0xd3c4818294825f 0x6dc04788eb0322 0xadc13588a0869f)) (q (w 0x228c279834f055a 0x2d43de87770c4a 0x18b40db836706da 0x31d4047853f113a) (w 0x2dac3a7832a816b 0x227c6348935042e 0x272c124824f0672 0x1694450808f113a))) (q (q (w 0x266c1e1426b836e 0x5d41a7c47709e6 0x9ac15682b50eee 0x228431288a3065e) (w 0x227463a80b50b4a 0x44429f81b71082 0x23cc2018296816b 0x5240a2839d0d92)) (q (w 0x47c47581910326 0x1fc405a84bd036e 0x151441e808f1076 0x1894291884a82eb) (w 0xadc15a88490eda 0x21142728175055a 0x65429f8545036e 0x17344d6417586ce)))))))) (q (q (q (q (q (q (q (w 0x2d5c1ab426b9622 0xce400844038526 0x2624219841d0b9a 0x93c440856315c6) (w 0x23cc35c84030492 0x2214197839d0d92 0x52c43f853f0c4a 0x100e0db81110a8a)) (q (w 0x220c31285231109 0x34cc20182ad056e 0x15140db887f02e6 0x100e0ca80b506ce) (w 0x1a244c883e91605 0x6dc07488d90e32 0x22d429188b887d3 0x2042291c5670ef6))) (q (q (w 0xfa22b3c3a3074a 0x10a4291856702de 0x1c6431282ad056e 0x23ac4c886ad0d92) (w 0x1284344868d11b2 0xda4201808f01d2 0xd9c0ba814b06da 0x2d4316853f036e)) (q (w 0x65403380d5025e 0x18941a7884a82df 0x212415682b50eda 0x139404785a50cc2) (w 0x21143f8883b107a 0x151425e81b7023e 0x5d60ca80b50a7e 0x31dc442826b1101)))) (q (q (q (w 0xce4197862505ea 0x402135c7f910ca 0x220c4cd888508ee 0x34cc13582ad056e) (w 0x14fc2a2887f02e6 0x5d41cb8625036e 0x6dc0ca80b502de 0x19e03380d5025e)) (q (w 0x19c05ac33d115d 0x356033888b0c4e 0x201a080c30b1605 0xcf4347412f82b2) (w 0xe3419c8c8482df 0x17244544173871e 0x5d6124824f051a 0x2ea2135c56318b9))) (q (q (w 0x31f42d6844d0abe 0x165456b428d90f6 0x47c6928660869f 0x226425e886b100a) (w 0x151443d808f0a7e 0x18944574397832a 0xd84114812e87d3 0xc0c4e38221196a)) (q (w 0x22bc31288ad065e 0x6a43df895b067a 0x44442188a7072e 0x130a097c06701aa) (w 0x1de419c8c5514fe 0xab415b82b51156 0x229c0ca8111025e 0x19c42180d50a7e))))) (q (q (q (q (w 0x173420e85b8825f 0x151409c825f072f 0x158c67a44038a7e 0xa3445485c9143e) (w 0x1bcc4ec8299042e 0xa361aa86bd0d5a 0x5d4454828b1311 0x32141468249049e)) (q (w 0x5d629f8545065e 0xa3412789891151 0x191a146c28904fa 0x1aac2de89910566) (w 0x226463e892b1682 0xfca159c87b011e 0x172c64283c30442 0x191a214c8a70b9a))) (q (q (w 0x158c13b8429135a 0x29542a2853f065e 0x14fc2a282b31152 0x5cc3df42b3915e) (w 0xacc1b386610352 0x21ac402811f067a 0x151443d808f097a 0x14fc44c812f032a)) (q (w 0x1a820b9c06701aa 0xd0c1a48cf31a46 0x333c3df42b3914e 0xcbc0ba8c8506da) (w 0x22bc19c8a55114e 0x151443d808f0566 0x22ac29f88990296 0xad43bc82ad056e)))) (q (q (q (w 0xcbc1468c8482eb 0x29541b3853f0a8a 0x23c19e8339115e 0x22640a5854510f6) (w 0x1de415b88ab0a7e 0x5cc0ba8195056a 0x65403380d5025e 0x15042a487dc80cf)) (q (w 0x1f642a1887881ab 0x10243e240d581aa 0x8a40f8412f8f72 0xd844bc815f198a) (w 0x5ce2a18303138e 0x2f9c086833d085a 0xcf44b8417580ce 0x144a0bac175051b))) (q (q (w 0x1452159c515090a 0xa4c29286ab1322 0x34ac10b81350c8e 0xc0c4e3824906c2) (w 0x1fac31287e91222 0x1f4c3f28409067a 0x1f6429f87dd0fc6 0xd2608885470a8a)) (q (w 0xd2419e8c090fd5 0x19c0ca81750a8e 0x10a630a89728693 0x1f9c08881bd18a9) (w 0x5d42a387d30fc6 0x19c0ca8349056e 0x34009873e82eb 0x15c22043498022)))))) (q (q (q (q (q (w 0x15e2f980c7018a 0x19ba220cc990f75 0x12165f38543021a 0x151c08887e318a9) (w 0x19c1c0837f090a 0x55451a417582ea 0x1f4c2a3828c890b 0x2b620bac06702ea)) (q (w 0x1cc05f8203008a 0x80e1278354817f 0x4400680130e45 0x12860e087b8851b) (w 0x204c45a887111f5 0x16dc13e8c2a8987 0x12d456b853c89cb 0x148e32186471612))) (q (q (w 0x14e446b81410f95 0x124407345a58a4a 0x26c3a280ef05e2 0x68451a87cb06a2) (w 0x1ce409a81410cbe 0x19042de839513b6 0x102412786190b4a 0x1f2a073c549110e)) (q (w 0xd9c1b686450a72 0x2edc4d687428b4b 0x169445280e7118a 0x11dc4cd83c30c32) (w 0x10b44648785021a 0x15242a1833d1346 0xad415b82ad0c4e 0x1a403381950852)))) (q (q (q (w 0x39e0ba834d00a2 0x2542214c5250c55 0x17cc291845d071e 0x148e2e982dd1336) (w 0xe3c4a584290c8d 0x11944de89510d9e 0x174c29187850392 0x150c19c832f16ea)) (q (w 0x2f2214c549110e 0x190c04d803f050a 0x309c18286030e8a 0x5fa291c10d0656) (w 0x8a43a2815301d6 0x1e1403984850a46 0x2dd41c780910392 0x118c4a88339065e))) (q (q (w 0x268c2a184291192 0x189c2a48887085a 0x144073833d021a 0x1a40ca8175069a) (w 0x2e1a048c06717ce 0x1f9c073c1bd0672 0x39a214c547056e 0x2a12073c547065e)) (q (w 0x15f426d80bd0c02 0xf0c3e883ef008a 0x4e405f807311e2 0xd9c1b687ab09e6) (w 0x2d7c19c82f5170e 0x1f9c2318c9100fa 0x1f5c3e6842901ce 0x102412781110fc6))))) (q (q (q (q (w 0x14fc3ee8c090fca 0x1fa419785450fb2 0xcf42a387eb0c4a 0x1a40ca81750122) (w 0x53c32a406980ce 0x139452285b48123 0x1f7c2a3816e817f 0xd7a033c06900ce)) (q (w 0x169c12485bd14a2 0x1a62af85610b5a 0x2a02048c14d0121 0xb743b740bf817e) (w 0x39e22e84650be6 0x5d6429853f10a9 0x191a17ac9111071 0x10a62da84e50a36))) (q (q (w 0x29c2242c1ab0f69 0x6ac47c44e5849e 0x148e31388528a37 0x19c19e85a590c6) (w 0x217c2e980e68b6f 0x14ac51140e788c6 0x52c2d888388b97 0x136c2418517026a)) (q (w 0x4e447883c307a6 0x26442e587b509e6 0x189422488610de2 0xce41978b8d01ce) (w 0x1f545b888550812 0x16dc2a3853f0222 0xcf4431885710b6 0x19c428882110ba)))) (q (q (q (w 0x93c39a8a7689e7 0x16de2a285228b63 0x19c19e886309e6 0xcf4033898089e7) (w 0x173421480be8c03 0x158c15f8b8d1766 0x18040338339017f 0x15142d2442989e6)) (q (w 0x16960ad87f489e7 0x19c19e84f30851 0x10a613d89f480cf 0x2fc43f244f38482) (w 0x18561c48c448c03 0xd841b2837313e9 0x195609d81908c57 0x172c0d5897f0e25))) (q (q (w 0x102409e8a968cc3 0x1d3c0098cc48cdf 0x1f94227877e8d03 0x6ac63d4683908e) (w 0x21e43ee87bd011e 0xe1462446959082 0x254c59946a18712 0x6d43b146bd8a56)) (q (w 0xe1461a46bf8356 0x7445e446c38712 0x316c3f346fb92de 0x1c1e3a78cc48e0b) (w 0x1a062a185470d01 0xc4e189831f0c15 0x220218fcb330d29 0x230234ac83d1256))))))) (q (q (q (q (q (q (w 0x1a0239ac849049e 0x14fc3ff46819892 0x2d4c323473f89de 0x1d923bdc94b0e87) (w 0x1f4a35fc6bf166a 0x1eca3e0c83d011e 0x27d218fcc7b063e 0x1f466248b2d1832)) (q (w 0x20fa402c1a70f7d 0x1a0c44f4809997e 0x83c30d85d88d07 0x20de1b98cac9023) (w 0x21661b0897902cd 0x217a033c33500cd 0x1e4a436c7a5038e 0xc5244dc1b70362))) (q (q (w 0x1e2218ac96f1936 0x1e2246ec1b7038e 0x1e5c3cd879101d2 0x18842b0855091ef) (w 0xe5463b45518c36 0x17442a88c6f16ce 0x19142de85c50ba6 0x27122a8c9670c8e)) (q (w 0xe345c6462182ae 0x29b4322828911f7 0x251c3d848fd8c26 0x19ac09681351072) (w 0x218c19d88fc8cd7 0x261433586270a4a 0x3ec27088f90f6a 0x1f543c9889b10a6)))) (q (q (q (w 0x1504147806710aa 0x18a43d3466b8a8a 0xcb461a490b8f32 0xe8416c82df121b) (w 0xccc61a492f83b2 0x191c32285d30c36 0x156449185251192 0x2040c986910e4a)) (q (w 0x3ec313892f0f0a 0xcb44fa49358716 0xe8448882d905be 0x251e1c581d9081a) (w 0x174c30d83330ffd 0x149444986470c8a 0x20fa491c5591246 0x1a44492819117c6))) (q (q (w 0x1dd404089230e4a 0x268c49a8889128e 0x19c521838b085a 0x3124383483f851e) (w 0x3440147078026 0x1ea2491c0130022 0x251e3cc89358c4e 0xa3c0338337107e)) (q (w 0x25ca41fc5450a82 0x151441f8951866e 0x1d8416c8c6a907f 0x25444adc1b50362) (w 0x68c1d0823f065a 0xa3c033838b107e 0x23e43e5483f8a8a 0x23e4444495d914a))))) (q (q (q (q (w 0x25764ae86270f76 0x1b0e36186271851 0x25fe31380fb0f51 0xebc251806b02e1) (w 0x1c33286fd0916 0x204035c0870ca2 0x1c9434886851666 0x14ac13885591462)) (q (w 0x1ffc07a80f9027a 0x1eec44487fd10ce 0xcb4199897f0f32 0x290c21685f912ba) (w 0x15141478067066e 0x15144a88541107e 0x6c40d5878682e3 0x1e240dd87aa875f))) (q (q (w 0x20fc0b883af875e 0xa320b8c28f00ce 0xb6c667428d916e 0x5c60b8866a8917) (w 0x128e4d08463144d 0x28a2328c91d1972 0x1e4404784630276 0x19963c387a50f2e)) (q (w 0x194614780670ca2 0x30d422e82db1881 0x334a335c6270dae 0x23c33546d78ba6) (w 0x10b2328c6511972 0x1944335c6fb0606 0xa3c0338a430a96 0xcb419b83330d86)))) (q (q (q (w 0x191c2e988928ca3 0x15642ae852508c6 0x20240c888d90e32 0x21dc3ff808f0cd6) (w 0xccc52186c30ca2 0x19c2a5832d066e 0x16a41494651851e 0x1d7c3a9855f0c62)) (q (w 0x92430882170d62 0x1c6438e84830c1e 0x24443b489c70e4a 0x3cc2ac8a310606) (w 0x189447c852b110a 0x1ee4443888118ea 0x16a629f828f1106 0x16a40478c0d19f1))) (q (q (w 0x33f40ed45a98a7e 0x13b4443466b956e 0x1af45dd46fd8f2e 0x238437e808f08c6) (w 0x4d433585a91772 0x19c24c84ef18ae 0x194429f8bb1051e 0x1aa2d4c333065a)) (q (w 0x1a443428b33089e 0x3e42ac8a310e4a 0x23e4295862501ea 0x2da463b8c7504e2) (w 0x1fe443287b9110e 0x2452035c4bd107a 0x1c642ac855d08c6 0x1ac047831f11b2)))))) (q (q (q (q (q (w 0x14fc14780670cca 0x19c0358796889f 0x310c641406b851e 0x236438c85590a4a) (w 0x113c035808f063e 0x2742035c53f1762 0x1d82227cc35176e 0x113c27687a3195e)) (q (w 0x2fa422e846511c2 0x2eec29585cb0d7a 0x1a2446c89910e32 0x2ee437e808f063e) (w 0xa3c03385a900d6 0xccc19686510a7e 0x1d2c685880280d7 0x44006808f0fa2))) (q (q (w 0xe2463b83490026 0x2ec4196833300d6 0x1ae19b86510a7e 0x126462b81350c01) (w 0x180218fcb870712 0xc7c3e981411812 0x14ac2ac871912aa 0x13b44a8853f0fba)) (q (w 0xcb419b83330fd6 0x1ac3d587890fb2 0x19c1d7828f00ce 0x189c43b406b851e) (w 0xae42f1431f910e 0x189c4db88930eea 0x113e39e855d0e3e 0x7641c1c6270705)))) (q (q (q (w 0xe2c32385bd089e 0x225c25188c8889f 0x290c2278a430f52 0x113e18f828f00ce) (w 0x128e61a86270ffd 0x1cc4323844f0ba6 0xe2c147854b0a6e 0x18943a38884889f)) (q (w 0x16a644387fb0236 0x18064af81d90e79 0x191c0e88c4b062a 0x1c642ac855d0a4a) (w 0x16a4047819111b2 0x5640ad813512de 0x136a18ac38b0932 0x19140e883250aca))) (q (q (w 0x112c29283c50c8e 0x7464b7846317d2 0x5de64d8177156d 0x5dc3a789f506bd) (w 0x1bcc38c81d111c2 0x23c0c8868d11b2 0x4d418a84dd0dfa 0xa3c033896f0932)) (q (w 0xccc19b832d0716 0x1574292860082ef 0x76465641d18ab2 0x1c6424581d0862b) (w 0xc545b0819111b2 0x31dc41e8c750296 0x1dda245c38b10fe 0x2d622b2c76d01d2))))) (q (q (q (q (w 0x179414b858b03c6 0x3a4450458b8572 0x52c42645a99092 0x15942d4858b114a) (w 0x3d407c8055074a 0x23dc0c981910892 0x1ac4348898b136e 0x1cf439287190e3e)) (q (w 0xa3c033831503a2 0x248a0e8c08f0716 0x1a440748565913a 0xa34231855d0e4a) (w 0x122c29f81d116ce 0xb6c4e941d1889e 0xe2c09c83150ba6 0x156429285508b17))) (q (q (w 0x1a2446c89e30e32 0x162c5b38565124a 0xe2c245808f03a2 0x21320e8c44f0a7e) (w 0x23dc074848b89da 0x23122a8cbbb0dfa 0x2bd42d4c7a309da 0x2fa420284090a4a)) (q (w 0x162c39e88e10892 0x180637e838b062a 0x180463584ed1869 0x1a3446c86f30e32) (w 0x1bf45dd808f0aa2 0x113c29f817703a2 0x19c19683370666 0x1d0a0bbc06b051e)))) (q (q (q (w 0xe2c2c582850e7a 0xcb4199895a83a3 0x19c0bb81a30742 0x5de035838b051e) (w 0x10243218c5f1399 0x1f9c5298b650b7a 0x1f745b087650e0a 0x14fc18a858b09da)) (q (w 0xccc4a88b870fd6 0x1ac1c5832d066e 0x1f6414780670f12 0xb645c3444f82ee) (w 0xe843b2832d0666 0x1e2422781a3038a 0x19c035838b02ee 0x19c4090406b851e))) (q (q (w 0x2aa442e41218d22 0x215449284091072 0x112442981350a7e 0x1a444c589a10322) (w 0x293a0bbc7250e32 0x214c2e9856115ce 0x138447e86471622 0x5dc2ad855d0a4a)) (q (w 0xd2c09c80e7071e 0x226c42d8793171a 0x20e2227c28f00ce 0x249443080f3138e) (w 0x1c9434886250326 0x117423189ea8aa3 0x194629f88528c03 0x154434888551342))))))))) (q (q (q (q (q (q (q (q (w 0x13b4300855d0e4a 0x8fc11c824510c6 0x19c44d87930676 0x249441c4551851e) (w 0x21543928d270d22 0x149429b84ed0ab2 0xc6c198864510c6 0x21442a8844f062e)) (q (w 0x1f5444d8b710f26 0xa3c033817100d6 0x187c30d8980889f 0x15462ac85250c8a) (w 0x157442a84e10ca1 0x39c35e81770ca3 0xa3c033889b0f26 0x2684599817482ef))) (q (q (w 0x217409d820282eb 0xdec42f8ac11072 0x1544231852506ce 0x1a2435d855d0ab2) (w 0x1ed40ba88d90e32 0x1e4c5b8889b089e 0x1f54428828f00ce 0x218a101c17100d6)) (q (w 0x1e4c10184ed0662 0xa3c033817100d6 0x180412380568407 0x119442f876f05c6) (w 0x194202bc45d08c6 0x80c5c680570d7a 0x5dc0ba88d90e32 0x226c22787b503ba)))) (q (q (q (w 0x1f54428879316e2 0xa3c033817100d6 0x1cd455c85e480af 0x24441e284051a2a) (w 0x190c4e6844b0892 0xc542c582850e7a 0x1c7c4db87191316 0x92414b82170716)) (q (w 0x1c9435882ad052a 0xc54098406b8946 0x1ac04284a30716 0xe2c0e783a1066e) (w 0x8ca0b8c5490a8e 0x224444a82b90b9a 0x74a0bac7751126 0x189c44881751a2a))) (q (q (w 0x10141c485470c4a 0x5d64c584490812 0x1f2c4268d31112d 0x112c4aa854702ea) (w 0x188c1d041759316 0x315c0ce819702e6 0x1c642a381750932 0xe240b887250d62)) (q (w 0x31145f9864682e7 0xe242e983ab05b6 0x5de639888882eb 0xcdc0ba854702e6) (w 0x74a0b9c54302e2 0x5d439e41d385b2 0x15242a1833702e6 0x5ce1c481d302e2))))) (q (q (q (q (w 0x1a04009862916e5 0x34da101c5470ffe 0x74c0428775066e 0x2ec4101838902e6) (w 0x5c62a3854302e2 0x15240e781d10741 0x15720b9c38903a6 0xcdc52181750e7a)) (q (w 0x150c1c481d302e6 0x10b20b9c5490a8e 0x14944b383370d02 0x31ac3ff84e10ab2) (w 0xa3c033817102e6 0xcdc65c41718a8e 0x15242a3817110ee 0x27d454f4171865a))) (q (q (w 0x5c20b9c96f1896 0x21409841718666 0x1ae196833700d6 0x4c63cc81c50ee9) (w 0xba439e8a8712bd 0x73e3be801482eb 0x5d42c58c6b038a 0xcdc521832d00d6)) (q (w 0xe2c1d0828f00ce 0xe0c497406b8346 0x152419b854700d6 0x1ae0b881a30716) (w 0x1dca0bac1570931 0x1e5c63b81c5062a 0x19c1c5817500d6 0xcb40b88549051e)))) (q (q (q (w 0x7143b1406b866e 0xd220bac1bf0f0e 0x74a0dfcc6b0376 0x2ec40ba81bf0712) (w 0xa3c033832d00d6 0x1ae19981710a86 0x102442e80bf1309 0x157438c898b0892)) (q (w 0x1524428808508ca 0x1e4c270854310aa 0x1ac429828f00ce 0x217205fc0570a8e) (w 0x2f342de85cd072a 0x1c640b8c75f130a 0x36407841758aba 0x4dc0bf83610a72))) (q (q (w 0x1cc0ba883902ae 0x21445c6834b01ce 0x13842a188550a92 0x214c14780670f26) (w 0x24820dfc1cd0a8e 0x214c0df81d18662 0x1ac05f876f0a8e 0xe3c47d40bf80ae)) (q (w 0x15c03580bf037f 0xd841818982817f 0x5d435482f483a7 0x2e341a580e70c26) (w 0x1e4c270898510a2 0x150c42a885300ce 0x151c0358549051e 0x124429e417580ae)))))) (q (q (q (q (q (w 0x1914503860d087a 0x5d418d8d030622 0x1ac2a180bf130a 0x29ba0bac0570a8e) (w 0x50466e835305e2 0x2e341a5837f1072 0x25540ba8367062e 0x156439287190cbe)) (q (w 0x215405f87b50a56 0x19c3c984e10a86 0x151c0358853051e 0x187407840bf80ae) (w 0x5d6322818901ae 0x5c441c815703a5 0x5d429285550e32 0x2e341a580e700e6))) (q (q (w 0x150c42a854910a2 0x68c2a3885309c2 0x7143b781bb0f6a 0xa3c0338793017e) (w 0x214c0e8805700d6 0x6fc02b806b0a8e 0x1e4c05f81bb0f6a 0xa3c033805700d6)) (q (w 0x39e19d8920817f 0x15c2a3806b10a6 0xa0437f4057817e 0x15143ff406b95c6) (w 0x122c3c840bf98ee 0x5d663a887682e3 0x6fe521853f1775 0x23820e9c42107a1)))) (q (q (q (w 0x156c37e820388c6 0x7143c442338ab2 0x6c43b042b9836a 0x224a15cc2b90eca) (w 0x6ec3e342d9923a 0x12dc07842e98f4a 0x261a078c17f030a 0x83c30a42f58e9e)) (q (w 0xe0e2e28c2a862b 0x14121e8c02d138d 0x46c0f8444f83b2 0x18943c2448b822a) (w 0x221423287828923 0x12de0478b648933 0x141604784630b7d 0x23222a8c5710af9))) (q (q (w 0x221a2c5c8c70c4a 0x11945e044c5898a 0xe4c02b45bf8e32 0x440068c4c8c03) (w 0x1f040a588788c2b 0x188e0c9818f011e 0x2102328ca850bb1 0x321c1a94665977a)) (q (w 0x1df419f80148cd7 0x118c3cb4015836a 0x1a1617d8c6a8ce3 0x15fa37fc6250f51) (w 0xd22382c2210482 0x18a43ed43498f86 0x1e9427088928e63 0x1d0e5ff88908e6b))))) (q (q (q (q (w 0x1ef43e283950f71 0x30c1fd80468e8f 0xe1c4cf43fb817a 0x1da608982068e97) (w 0x2342123c2470801 0x4346334401851e 0x43e0ad810e8efb 0xc52082c1cb0209)) (q (w 0x8445ed4315866e 0x37606e88e68f87 0x155a201c10f0805 0x15b421545578ad6) (w 0x175610885d48857 0x19ba401c1b3194d 0x45c3b441a7834e 0x9e60fb82788cdf))) (q (q (w 0x333a3b4c21117ed 0x6b409048098422 0x1a62d180688243 0x1da241fcc1d19ed) (w 0x6ac35e476985ba 0x20261c788088d7b 0x2f82468c4650891 0x44c0f643b98772)) (q (w 0x14ac3b148e7822e 0xa044fa48f78eee 0x23ee13d826c91f3 0x28b247ec6010d1d) (w 0x2fd43ed491d81f6 0x4c0f58b9e9247 0x5ca0f5c00d0022 0xddc48883a104f6)))) (q (q (q (w 0x86c4bd4173865a 0x254618081ee925f 0x1f7a4adc225184d 0x201635f8779100a) (w 0x1efa4aec38712d1 0xe1c642495f834a 0xd4c5498ada870f 0x32124b4c6b912aa)) (q (w 0x1d2e3a5897b865a 0x8624bfc6911a2d 0x1a4c35a869f0006 0x15b435b400383ce) (w 0xc3411680030ad2 0x13941aa829904ea 0x1ab4001c24f1256 0x1a2434686bb13c6))) (q (q (w 0x24b43f241e78296 0xc3617884e4845b 0x2dea2b4cbeb0549 0x255c5f846938666) (w 0x1ad60a0852b17d2 0x46c08a83270fe5 0x23c0f380e88fe7 0x5ce1998172925b)) (q (w 0x31ea4abc44f1909 0x6d4501498383ce 0x47406d8b38933f 0x270e12b89f49347) (w 0x273e153827f07f5 0x274644d88dd0fa9 0x3024e9c1c50edd 0x1e420bdc0c502f6))))))) (q (q (q (q (q (q (w 0x2b1a4ebc839038e 0x13a2072c32b01ca 0x28024edc36306fe 0xdfc0b2805d13be) (w 0x98c488836506f6 0x97427449eb8606 0x5642d2425d93b6 0x2e643ea81ab0f6a)) (q (w 0xd841248b4c89d3 0xc040f645a586ca 0xe6a4edc36306c2 0x2c542ae49019202) (w 0x179432d891293db 0x1e4a500c2b70c5e 0x12143ea49d393a6 0x1236246860c890b))) (q (q (w 0x1eaa501c1151601 0x121624281c1036e 0x1bb2503c38113b5 0x13a40ac86ed836e) (w 0x1bb43fa44e9890a 0x28b61b687148ddb 0x1f2a4edc36713b5 0x25a43644a338a6e)) (q (w 0x29161688b2e946b 0x1e231fc63f19b1 0x38c307407983c2 0x71c3b04a4781c2) (w 0x2fc43ec4a4d8392 0x6dc5c64a518fca 0x12140ad84e894a7 0x1f8c0db885a89d3)))) (q (q (q (w 0x2986367839894ab 0xaa4155823f1385 0x29ae1368ba49387 0x173e12f85cf0b71) (w 0x1232537c26306c9 0x124c307448d8c32 0xadc4b24a71860a 0x154452e49659226)) (q (w 0x29761568c808aa3 0x29fe3c081c30f49 0x1c8a542c58f15d1 0x17ca543c15f02c2) (w 0x2b940ca4a8f9822 0x144a555c07d011e 0x324c3b94aad8296 0x21ec3ec888110f2))) (q (q (w 0x1e7464587de956f 0x6dc42a42b98572 0x21440e487729573 0x1c445304abd90f6) (w 0x2ae655c87dc959b 0x1ed43c981a50fa9 0x2b8e0d7878695b7 0x1f9a572cb3f10a9)) (q (w 0x305a57ac8a11a1e 0x16fc2ad4b358ade 0x1de22dfc465010a 0x70e526879d0386) (w 0xcac04e830503d9 0x11944a98a8a949b 0xb8c16e8564967f 0x1d5621b87549683))))) (q (q (q (q (w 0x22a4566cacd17e1 0x2adc0ca4b4d8296 0x2ade15682e505aa 0x1de40ca80831255) (w 0x21ec15682e505aa 0x10fc0134b538fbe 0x15dc3044027886e 0xc34305443f8c72)) (q (w 0x16c4389855f0cbe 0xc360a5840917e2 0x16c60db8a5b14ed 0x1f9252dc1a915c5) (w 0x2bd44604a9d953a 0x226407487de95c7 0x6dc5178a7695eb 0x2d5603189a6945f))) (q (q (w 0x5045abc36d11ad 0x22a43df8c7d049e 0x1ed435a885e96b3 0x33743dc4b5f90ba) (w 0x2d325b4c87b10f2 0x215c3df87df06da 0x231451687a2969b 0x1c644aa8bf10f8a)) (q (w 0x6a43ef4a2d8466 0x6a624288570f7e 0x22a463e8a770fbd 0x2a765568a9c96d7) (w 0x31ea5a6cb4d10f5 0x2fc32e82cb1996 0xcbc112833914c2 0xdb438a879700ce)))) (q (q (q (w 0x214444387b90fb2 0x2b325b8c547097a 0x1eac3ea87e506da 0x11dc3e14acd990e) (w 0x1f0e54782a516f6 0xcbc11282d70672 0xdb438a87a300ce 0xd343e288c50efe)) (q (w 0x8945788a8e96e7 0x1c4c0ca845d0da2 0x10245f8892d0b62 0x2cfc1a685f916e6) (w 0x2c922d8c547190e 0x19840ca807d044a 0x21743da876f00ae 0x2dc45668b3f0b62))) (q (q (w 0x321c5d88525169a 0x28d41cc45b18a8e 0x256c1958603146b 0x19c0888339044a) (w 0x1ee41b687150f2e 0x151c6438851110e 0x1aa464e8642959b 0x312419586030126)) (q (w 0x44419c822512b6 0x2d7a5b8c067065e 0x2d345668b71145a 0x151c64385250b62) (w 0x28b616b84768b63 0x136a3b2c2dd0ec9 0x1564241872512fe 0x26924bfc14b1462)))))) (q (q (q (q (q (w 0x1bf40338b710b22 0x1f6456b83d312fe 0x151c292887b10fe 0xcac30385849463) (w 0x6541e984db044a 0x2b5c509892d01e6 0x149445388a90fbe 0x13b467d4a138bf2)) (q (w 0x19c12787890b5a 0x2bb44d2855f032a 0x2b5c20483d30b22 0x14943f187eb0fca) (w 0x24b42d447e38a8e 0x25fc4d2819500ce 0x16a62fc83d30b22 0x15c44d884d50af9))) (q (q (w 0x16a43f14acd8ade 0x16a62a38a130a4a 0x2bec1ce8a8315d5 0x1c9438c86d11316) (w 0x1f9c204846317d2 0x1f543f087cd0fca 0x26ca3f0c547097a 0x1274067880f1162)) (q (w 0x2ab45f88a77011a 0x1a444aa8a59124a 0x2384392871908c6 0x52c4bf8b710466) (w 0xf7c1e985a90fc2 0x284c2928acd15ae 0x33e2d885471462 0x127607581090265)))) (q (q (q (w 0x16a65b88a2d00cd 0x1f7c56b81af0f3a 0x6a439588a710ae 0x16a456b47e18a8e) (w 0x6a43f08a5513a2 0x33e2a380cf0e56 0x2dc41128b410f85 0x19c19c832f113a)) (q (w 0x2cfc38a87770f36 0xd343de8c7906da 0x151c3ee8899114a 0x6fc1f182988b53) (w 0x19c10b824f011e 0xf8e4d28583032a 0x1c541b388110695 0x16442cc8b710f36))) (q (q (w 0x16a456b83d307c6 0x226444f87dd1572 0x227443c88a510aa 0x33e2928547019e) (w 0x14f22ccc5c51611 0x26b42b1843d04ee 0x8f439d8c848f87 0xf4c2e683f311de)) (q (w 0x297a39dc9ad0ac6 0x118c3f347e1876e 0xc8c30547e38fb2 0x26b42b1863b07e6) (w 0x14ec59a85390786 0x25fa067c0cf0f86 0x13640888a590406 0x3122101c14b01e6))))) (q (q (q (q (w 0x25c376460b8c36 0x70c4e988569163 0x321c1b68a3491c3 0x6a444c88570f7e) (w 0x135c192894092ff 0x10fe21f84da9367 0xe645b48a9d10a9 0x1c9438c86d112aa)) (q (w 0xa0c013873d0ab6 0x14f45a383670722 0x77421f84830956 0x163c4bf8331067a) (w 0x26cc30986390a4a 0x9e2a381a9069a 0x226443d830d0fbd 0x196c5b7430d9152))) (q (q (w 0xd3c013443f9226 0x33c30986391952 0x9c1a787c2804f 0x33c3098ca90c72) (w 0x33e1278a24804f 0x159463786611909 0xb6c6038b610692 0x28743aa82e5156e)) (q (w 0x186431d861b0a7a 0x68c4f782b885cb 0x182a32dc233069f 0x2a0432182e105b6) (w 0x2a3a170c5c50b32 0x1a843a78be509a2 0x1f3c2468333044a 0xb5419687550a7a)))) (q (q (q (w 0xc32246c7e11762 0x12340ca82e50c02 0xb962a3834d0a4a 0xb92186c6011131) (w 0x2aac63d42e58f86 0x1de4246c691044a 0x1f7c5b581a70e26 0x22a443d87bf1156)) (q (w 0x182e11282a8834f 0x31ec03e86a1859a 0x1c64348895514a2 0xd3c0d382330e4a) (w 0x151c6438bb11022 0x1e740d281a692ff 0x14520d3c7bf0fbe 0x1c644aa8969025e))) (q (q (w 0x18f40d383af0466 0x151c643897f06ce 0x12343bb412f8a4a 0x8cc63c874d0e4a) (w 0x22643ee81bf075e 0x149419a812f10f2 0x6944c1412f8a8e 0x1efc3ef879d011e)) (q (w 0x15c454889910f6 0x17e4097819500ce 0xb943e185470726 0x20245bd412f804e) (w 0xccc16a832d183a 0x284c0d1874a834f 0x151c1c9805710f6 0x4bc0d381950666)))))))) (q (q (q (q (q (q (w 0xb8456b4233804e 0xb861c5853b166a 0x65417082330619 0x69e0978027034e) (w 0x5345b68ad315d5 0x29442048bc5029e 0x2a741d387cd0fca 0xf4c26d423388c6)) (q (w 0x2b5c1ef82330406 0x2a7457184831362 0x196c38c898b12aa 0x12f41a78a311426) (w 0xe2c19a85470a4a 0x80e0d38027025e 0x1ac432f89d90005 0x52c04787130e1e))) (q (q (w 0x22a443d87df16d6 0x1494101819500ae 0x151c01383930bf2 0x7660ec89ee8007) (w 0x80e2b1833312b5 0x80c0ca80570e75 0xe4c0018b3515ae 0x69c013812f0a76)) (q (w 0x50c07c8cba8007 0x2a2c0c9844b028e 0x1a444c587770106 0x654392871903b2) (w 0x118c2aa81b107be 0x6fc3cd8ad70c02 0x21e444c88a10fba 0xc4348801113a)))) (q (q (q (w 0x4bc1c58335034e 0x9c29284bd0a8e 0x215a001c027066e 0x1284428402796b2) (w 0x50e48d885e825f 0x26942ac8b150329 0x21444418797038e 0x6fe4d28194834f)) (q (w 0x1f0c2d842e5999a 0x16a2186c5470352 0xc3443c88550f86 0xc362a385250352) (w 0x21ec454892d037d 0x6bc3f7848d8fbe 0x17e442b87df0f3a 0xbec62444a187fa))) (q (q (w 0x18243068583046e 0x20fc2f6863b050a 0x6fa11bc9b109fa 0x69c571823301d2) (w 0xff41ef84bd046e 0x25544c587250d22 0x13744e885590e32 0x2b5c29d88f10942)) (q (w 0x151c26789b1061a 0x1fbc292800309a6 0x133c4d8830d15ae 0xb9445040e98006) (w 0x1b441ce82ad107e 0x226455c85590e4a 0xff4074887910aa 0x26c427e830d15ae))))) (q (q (q (q (w 0x149426784d30a8e 0x19a074c00309ba 0x14f4283875505aa 0x3a400184b10fc2) (w 0x2dac5578b52834f 0x22a41e18547136a 0x14940d3853b114e 0x69e07480030962)) (q (w 0x12c43f083350a0d 0x255a119c00301d2 0x204424682b90666 0x13dc1fe83f10a8e) (w 0x229c1198ad70716 0x3a400185f9034e 0x2b5a11bc7c3034f 0x229c11b82e58fde))) (q (q (w 0x6fa0d3c003034e 0x2b5c1fe83f100ae 0xc119838b12de 0x3a60d380e90726) (w 0x151c3ee81b107c5 0x23c41fe83f10f36 0x227c119853b15ae 0x227444c88790a4a)) (q (w 0x1f0a0d3c0e90006 0x3a444e81a705ca 0x133c30640e98006 0x1c4c32f835305e2) (w 0x22a43df814117e2 0x21b20d3c61310f6 0x1554097823388c6 0x2a4c289412f8ab2)))) (q (q (q (w 0x1c9432f8c870cd6 0x4ba11bc71912aa 0x13742a382371512 0x14f421e843709f2) (w 0x12c45a38367034e 0x149400180e90c26 0x1c92097c0e9066e 0x149442a85591522)) (q (w 0x12c45a3836709ba 0x1e6c3de81bb0c26 0x3a4097889909f2 0x4be07483370006) (w 0x144442d8a910e25 0x120c20483670716 0x26c445987a112de 0x2b5c453889d10fe))) (q (q (w 0x13d427c8525025e 0x1f0c097c00301d2 0x14ec59a8ad6834f 0x3a427a812f034e) (w 0x4f466b40038006 0x211c3d987d30eda 0x6e43d540e9907a 0x4be56d8a5b0f12)) (q (w 0x69e3dc8b330fb1 0x8de17f82570e9d 0x20aa172c46514f9 0x1fcc526430d8b86) (w 0x89415282a9180a 0x8dc1b043e385ae 0x89c58d423786c6 0x1236499875c87fb)))))) (q (q (w 0x1286114811b138d 0x1ec4031815903d9 0x135c4e344cf9222 0x230227accab0442) (w 0x89c2c244f788c6 0x7b41af44f987b6 0x170c186893302b2 0x112c20484f6861b)) (q (w 0x5643fd44f7889a 0x1284267453b82b6 0x43e08780108b53 0x7b2172c1b505c9) (w 0xd9c5c045b184c6 0x31dc399055a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8966113035201688485947),(2,4427691501835755520039),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,477896845173195353846318374943),(19,38884340952091715727323499618055446575),(27,1044959372726878408),(40,117660630597718),(43,6510084143),(50,1058459724436316316),(51,1425561),(52,13356465129847771717706),(53,133606435012781),(59,923333041904107668),(60,36557907971070132391120708948521549968),(72,122407096840672632358789126),(73,15906234541),(76,136905506914365),(90,10268639328),(95,810742502201671758),(100,1085496718383227025),(103,264948790484262719457119920175),(106,6040436766),(107,8117414157133615882380),(110,103366643605651),(114,1089987120783999126),(115,105564458377280),(116,38884097513648594466612649689203818528),(118,8117382631936224346265),(120,465519862336850895076083253388),(127,9187568549571364536432),(128,122108185952827929656680482),(130,716158662683549838),(135,8412557569709195894923),(144,1072082975572320985181528924174),(149,1099008615904665773),(150,29319845736439718850330655),(151,864778000343957537),(152,7895891089862395871265),(155,8117346603139205382289),(156,13758734493),(159,133605831172243),(161,8855301932278463569979),(174,113809722318983),(180,981886983952629915),(181,7822338331537795268742),(183,14362550368),(184,9150422813660022513722),(185,133603616317600),(186,113255738163278),(187,136354073329754),(189,62871116281940435107168392),(190,995398333932773533),(195,68916151262426398723309708),(202,1425454),(211,708163967980821409511898349582),(212,105563720744993),(222,132502762274846),(223,15570878510),(225,83572547919905),(231,810742502202146832),(232,105565263683648),(233,4746623651983399795855580090941575),(234,72846451628431127596040337),(236,869298093920854161),(239,34155733486843122430631968),(243,710612040883680386502258581518),(245,68917110610238761711534248),(246,94018043199622),(247,98416089710726),(248,124804368777350),(257,9150679567226556129455),(258,92918531571846),(259,95117554827398),(266,23757471843),(268,161630893957126),(270,792729753027223687),(278,747786512751789650465547075598),(281,72542633411202530060918817),(283,73450656103665879947215002),(285,109962371203209),(291,128103306305670),(294,1072104436920664117441204715567),(297,1058456975657246874),(298,10994736881380184383498),(302,1026923530653221003),(309,8966176083396844134534),(310,1053937981860438154),(311,1053944578930204810),(313,111225344855148633803726895),(315,133605831139541),(316,13578425000094364835885),(326,1080962878159519856),(328,1059696320886729280101571313679),(337,6936818041613878378638),(345,57491443542417847953778846112267059206),(348,86871620321313),(351,16309379253),(358,8412584591307564245134),(364,136355549724784),(368,601711705544291725030481993885),(370,3579082724901046706193),(371,864788446912544912),(372,8855139800492855271457),(373,1080969475564880016),(374,1058442130840871051),(378,75264598415575460902961320),(387,1099011912359174291),(388,1089973376486105234),(390,8965964399368870273158),(393,133605830926517),(394,133057081778349),(399,136353804828750),(420,810742502202245148),(423,7121289985399704453153),(430,6936818042713054355603),(439,53199119357155448965939336),(449,8892389113697733558444),(451,7121294491748782022752),(458,109411771653779054783848495),(459,71032435610629286414073994),(469,134156593365165),(471,711654513232846881),(474,7896048723000072126550),(476,117112015798416),(485,1468216364308684806),(486,1468220762355195910),(487,202864257794080),(488,1094477524929470599),(490,133606434652190),(497,73451135840608436578558010),(500,16643940448),(501,132506923434160),(505,15168250022),(506,13355909257),(509,435805674616520401644369838214),(510,96768768483463),(511,1932097572362125344),(512,1080969473349263407),(513,1058464122482827421),(518,963872585577275478),(519,12175328513094859710474),(527,136905372819625),(531,16644980823),(532,1026919682966642856),(533,32947139713123221101887532),(534,16644980950),(537,129207784546474),(538,62871706699349633019265160),(541,435806883542358030672054009992),(543,4178651781483469062619582400159776),(544,133055269535772),(551,106114483200145),(555,1851561),(566,136905372336301),(569,1085492868750647503),(570,1026924631440031898),(571,132504641470609),(575,130307765969102),(578,864778000343506977),(581,124808999395466),(582,73450877460084016599351430),(584,136349106462736),(588,8929151952371149709393),(590,65289927079803932852248712),(592,133605092712583),(593,1117010367413059752),(594,981871590655615111),(596,981904030141407378),(603,279803768576604378913216659487),(604,98832748210268439733944326),(609,594245071879327059109264850984),(610,136355683876942),(615,1094478076094685318),(616,1062974870412394684),(625,264946673646399610962649014289),(626,94904624852840169098043423),(628,58035339135439730027274273),(631,564566551271195428713596698780),(633,1049464069583937707),(634,1099011914171113641),(635,827016490425324027076103684110),(636,124259243778183),(637,1121521666105114777),(638,125359158403281),(640,136904567341208),(641,136354006220952),(642,279803768576604364068803043350),(653,3579078226246335963158),(654,9150639005139001606187),(657,117660630065216),(662,123314123386407213708361757),(663,1121528810178977963),(664,1085496717980950733),(665,133606502260949),(666,125359158419656),(669,7600900817820719300686),(680,1117024664151597254),(683,36271648728982117673140258),(688,16242262243),(690,981883686357368922),(691,2914887322415409610766),(692,8633913992795529773222),(708,7895918079570966880271),(709,136355684155504),(710,1621361843598065704),(716,132506923376816),(719,1121530462063894697),(720,1117024664621220008),(722,463043377573595008880301309966),(724,1094492919569014941),(728,842269349062525062),(731,113812339368000),(735,29319845682389375690997777),(736,1017931177355690127),(737,846779546028187787),(741,104576031436796394391986205),(743,1058458625931436205),(746,1121528810917175450),(748,1099010266178748588),(750,1837515931799576582),(755,96768768532615),(757,8892380107049778143374),(763,8892393620597372199057),(766,8412557569709464420502),(768,12952805423),(773,11812593806),(778,1026919682631073959),(779,1099008064873668765),(784,102816485204125),(785,5801308950768048777592174132060182),(789,68915893003518413156712602),(793,16376365229),(797,96720965439677298989473824),(799,8892357585753777610928),(804,14206428078128464511811598),(805,14351864145614343323654),(806,8633913992245169733770),(807,14499438098204019736582),(808,1099010266178748593),(809,14315123789751604543522),(810,10551803340134145040398),(811,15089733908562725388294),(812,15089887040847405711394),(814,3514655),(815,3547451),(816,32342344752912628957028366),(818,981886983817895994),(819,3350797),(820,130304678666394),(822,3481873),(823,95118427349130),(824,7600743167640612773912),(825,11143157505202449629224),(826,1121529913650028701),(829,3449113),(830,3547417),(832,8966144539505473159327),(833,5801348568476083368658189708288032),(834,8965923858725416927256),(835,3023135),(839,16644751456),(840,3547423),(841,8412584591307497136300),(842,747786513489713412628992614414),(843,14499591248083033849922),(844,297140067504086453401722355778),(845,846779546028318854),(846,3186983),(848,1026926829993582734),(849,3186987),(851,3350827),(852,16375980203),(854,3481903),(856,3547439),(857,3350833),(858,279806791223248854758038175773),(859,13355929156955920621615),(860,3383611),(861,3416379),(862,3579078221848289452046),(863,711654512695975969),(864,129207784136843),(865,1117010368285614248),(866,3350845),(867,80273610948675),(872,3547457),(873,3187015),(874,2028448957264014187361744988487686),(875,8892357584652185501869),(876,8855419025868774957083),(877,8670811983992216232071),(878,14942313105852063088706),(879,15052993570294320398402),(880,3318091),(882,80273610948709),(884,136905372442797),(885,932341341542989959),(886,58034269170230913495998497),(887,3023183),(889,3481935),(890,2744623),(893,8080520683831147511976),(894,9150512885652569923662),(895,136349643333656),(896,3449175),(898,15168053417),(899,73450656238788712510881960),(900,2842945),(901,2842911),(904,3514715),(906,4464548965583463874585),(907,1089951383434608754),(909,1085497268139008167),(912,34155991763778153507848224),(913,1080944184179867760),(916,15570878633),(917,105563720646689),(920,117658348314654),(921,267427390867211961919565250574),(922,8855401009271242760281),(926,1080977169931051089),(927,564557181837802967308845678678),(929,1053959970750283865),(930,1116972981198831736),(931,7342811698354348181614135569932316),(934,3579064710499651502097),(935,1026919683100868776),(936,1441187618846146589),(937,3449209),(938,132505983885488),(939,9150666048727065870478),(940,1053937981860438171),(941,539798683541831705747122258066),(943,3383659),(946,8892127875780407705616),(948,1121528812594897041),(949,1445708812606111776),(957,15828369368115457949728),(958,87421308977176),(966,684627416971264024),(983,282270278151781429998077952006),(984,133603280773274),(992,7600896314764337471503),(993,73450914506718744699060380),(999,133605831188693),(1000,71032435610616092207415434),(1008,121510666248348),(1009,8855364983771751915550),(1014,75264598474123358255087816),(1018,864771402066083904),(1019,133605831123122),(1023,963869287847886934),(1025,292759816382890001),(1026,86871888756769),(1027,80273610948704),(1028,132502963724445),(1029,24181431311140196295327758),(1030,1414228693312036890),(1034,1292583126337929242),(1036,1441205211435073561),(1038,1099010266179010764),(1039,34155991763778151360233489),(1044,74962440810706193436082348),(1046,9003105606939157643476),(1047,127558517186767),(1048,34156139369260888915304480),(1049,8670987639222433071242),(1051,869297544030847121),(1068,65893393987040002270527634),(1101,864774697848676383),(1112,3894655970672827581642032573849633),(1126,783705507583754289),(1127,106115422830746),(1128,12322861933837510909966),(1129,12322934001327489499206),(1130,100954456603859264345817158),(1131,27808651491857247890653210),(1132,3383583),(1133,2629919),(1134,711652310518341665),(1135,10551947485558790660121),(1136,105563317993505),(1137,10551947470165694996502),(1138,5801383230797183359292692140400662),(1139,94018915721354),(1140,238048629882912),(1141,157784281055264),(1142,2398346977998832664602),(1143,133606435258566),(1144,1026940026482163865),(1145,3383599),(1146,12986944725439260139551),(1147,8043483056850581823504),(1148,1067478468093370536),(1149,1053939631262097546),(1150,136353804722223),(1151,11946762390),(1152,19647258394225192691089440),(1153,166580374077472),(1154,9150666049830000328902),(1155,1508768004556062768),(1156,1058448728514674830),(1157,133055269503000),(1158,1116998822004064376),(1159,103366643761179),(1160,133603280773290),(1161,1441214007527989280),(1162,8855419025868775497821),(1163,842269349196734606),(1164,10551893420373096783894),(1166,86441406101644783734988825),(1167,14315123807345938333762),(1168,136352327458880),(1169,133055269552158),(1170,10551947470165694996494),(1171,86441775180659589822799886),(1172,136903963148469),(1173,11142315338119512449038),(1174,282282671080404632231871774751),(1175,1058448728581857449),(1176,226503757791264),(1178,136349643104280),(1179,1080959577744744497),(1180,1085496714558021771),(1181,132506923630800),(1182,15571108015),(1183,8338793078423386849326),(1184,136905506832562),(1185,19647258394216945615552526),(1186,29319808829428677921341469),(1187,136353804386328),(1188,963850593868234838),(1189,3514721),(1190,2892097),(1191,3579082725450198679584),(1192,102816350814342),(1193,1292586425543950368),(1194,3383643),(1196,72846340947973834312122568),(1197,1117024664151253160),(1198,869290946961080477),(1199,702614320642777113),(1200,11812593834),(1201,29319845722916825407553568),(1202,4169256920475211399182),(1203,1876188),(1205,106114617548960),(1206,11946811542),(1207,1876156),(1208,136353804664890),(1209,136353804435486),(1210,133606032556210),(1211,16309330098),(1212,103366643826827),(1213,106114416181344),(1214,1062978718233223343),(1216,136355683762240),(1218,133055269830720),(1219,136905506963634),(1220,133606502391978),(1221,3383631),(1222,29319698112943136232964110),(1223,29319698112943135964528654),(1224,3416411),(1225,133606435078322),(1226,136905507012824),(1227,846779546229530781),(1228,1292577078822617102),(1229,132504909906065),(1230,132504440135849),(1231,12987016787981636984849),(1232,86441406191725022686732313),(1233,529895163227535145601818878086),(1234,15570878639),(1235,11745443982),(1236,8929061886975671803965),(1237,2398292919958622093326),(1238,8966180598542350631118),(1239,981870487116439579),(1242,132505715417264),(1243,3481969),(1244,12987052816778589241376),(1245,96218610016398),(1246,1441187618040840209),(1247,2398292928205429145614),(1248,6494024117452704669832),(1249,8412557569709665730702),(1250,12550840474),(1251,133603213492374),(1252,2028404384168011861222355525255174),(1253,19647258394225192691040270),(1254,9150688575525389566132),(1255,3570137421548684402711922130141318),(1256,864778000075071521),(1258,96218610188430),(1259,7084387477404552478753),(1260,3481963),(1261,842257801975742525),(1262,842269349196808334),(1263,96218677321870),(1264,11745435790),(1265,3416427),(1266,14765490285),(1267,14764843069),(1268,132506990543049),(1269,73450656099155682109128843),(1270,34155733468824325874638880),(1272,8855301946026721869968),(1273,7084401006900703273116),(1274,1026919682631098536),(1275,136352328163480),(1276,9187573047676253159636),(1277,133603213525146),(1278,11806979177636813996064),(1279,132506319397062),(1280,36574175408367542557073440),(1281,118210050703507),(1282,134156727894203),(1283,842259452316958854),(1284,136905573990569),(1285,8154384215269987958920),(1286,1098981675722227885),(1287,10551929440923711389721),(1288,133605831098555),(1290,15168299143),(1291,14027399334),(1292,194068164771872),(1293,29319808824921777947009053),(1295,1085496716772614289),(1296,136905372598448),(1297,104576031414278396255133725),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,129757137477805),(1303,240188176272918688670088126495),(1305,1117014218320576540),(1307,1589814654229102662),(1308,29319698112943136233275424),(1309,102815746965565),(1310,29319698112917294823981078),(1311,13577312604388730871887),(1312,16175087785),(1313,136353804386393),(1314,132502896591017),(1315,133605830647955),(1316,3579082729848245190688),(1317,15570952327),(1319,75264487762133718606119112),(1320,856725236946700783730016108570),(1321,58035080944080237218766879),(1322,1031429878388105249),(1323,118209446797447),(1326,96218407903275),(1328,235299850911776),(1329,16711958697),(1330,136905506963637),(1331,136905574195416),(1332,136904365957321),(1333,8633918499143869104266),(1334,136905507045596),(1335,842270998598467723),(1336,133605831139475),(1337,106114550431790),(1338,136905506832565),(1340,1508759207657734176),(1341,136900741677086),(1343,8855121781696299016225),(1344,8707921672962785788108),(1346,9187564040476931309774),(1347,8855279415932480438384),(1348,136905372827856),(1349,10551893412126692425745),(1350,24181431293125797785845774),(1354,74962366798520776547041430),(1355,34155069322960886986653713),(1356,1117025764266959021),(1357,15167463495),(1359,106115422896298),(1360,1288114707726852110),(1361,134704335896755),(1362,27808651527870649867649046),(1363,157784281153568),(1364,129205167038618),(1366,12765561280206010277919),(1368,10883876259756947619846),(1369,792729752087707787),(1370,8892389113699881304268),(1373,15975290227836303171606),(1374,927847086018904097),(1375,4169432579004432777248),(1376,132506923532469),(1377,1117025764334338260),(1378,1062978719844114637),(1379,1089973375546343570),(1380,1121529913046376658),(1381,1094477525197996179),(1382,16309330135),(1383,1085492868750647441),(1384,1121521666105204940),(1386,1630397080533745738),(1387,125359158263965),(1388,1062974869808316573),(1390,3579064711051689197600),(1391,175934544551968),(1392,1058448728716075162),(1394,8043645190835213647905),(1395,136904366022857),(1396,1044959372928270542),(1397,100957333602311148436799560),(1398,132506319511753),(1399,4169401058205087563793),(1400,175933739245600),(1401,117269494144196338226946082),(1402,708167594758010030823435526176),(1403,122407096840658888262115334),(1404,1085473625686147217),(1405,1441187618846318624),(1406,129207381745837),(1407,136903963140277),(1408,102815478497427),(1409,122105197422654854925770786),(1410,1094507216374522057),(1411,132506990485703),(1413,102816485187738),(1414,15168364679),(1415,129757137445021),(1416,129207381631133),(1417,102816485294234),(1419,133605831155925),(1420,102815746990234),(1422,1058449279075868826),(1423,133606435135701),(1424,1085463729074946190),(1425,134155184021661),(1426,1085463728604979342),(1427,127558516859049),(1428,1445717610041507888),(1429,29319845736440270149992480),(1430,8670987648019868237962),(1431,96768768688297),(1432,103366643761299),(1433,10551947455322220896270),(1435,941365585442832528),(1436,6936818041062713122950),(1437,564555066033151200969620537478),(1438,1085495065357689003),(1439,29319845682366284873023505),(1440,8892312527214696603738),(1441,119310502117542),(1442,124259244040358),(1443,1098998170074448028),(1444,15369691343),(1445,15167774855),(1447,87421308977238),(1448,136905372745894),(1450,96217670467723),(1451,227808473021317092718367973402),(1453,136905506963643),(1454,4178636939804741314811721683304474),(1456,927828394320977935),(1457,13577312602188029493265),(1458,34155733468823776722681870),(1459,837768498281513018),(1462,12322934001327489499150),(1464,1117026314358546585),(1467,68915892971992665942253714),(1468,8929061897423448850567),(1469,8412526042313250930856),(1470,15839232093),(1471,846779545692659851),(1472,846779546095444138),(1473,846779546095444141),(1474,842270448842809478),(1475,810742502202261534),(1476,75264524543019779370647696),(1477,1117025764334076084),(1478,864790096045736000),(1479,58035339234529919429312576),(1480,8892118868581959295122),(1481,97868280176775),(1482,7084337941660231131200),(1483,8892118868581690892434),(1485,102816283992218),(1487,1017931177355690118),(1488,133606434980006),(1489,133606435258534),(1490,12550840490),(1491,11745444009),(1493,995415378779332754),(1495,6862977020473640075402),(1496,15369715868),(1498,129207784300717),(1503,97023233508805795637493792),(1506,12322906976431257542726),(1507,12322906976431257542670),(1510,136905507045564),(1511,15167963241),(1512,125909249736910),(1513,995413179554291858),(1514,36574175493945280184918033),(1515,124256626532487),(1516,16376365237),(1518,102816283992234),(1522,130303873360038),(1524,12987016787981905813536),(1526,128655344132265),(1527,16711909557),(1528,12765628834750780792858),(1532,136905372827824),(1533,16108036313),(1534,7896134288640320413774),(1535,1053925882802675799),(1536,136904365695145),(1537,1089954680358510679),(1538,96768768655499),(1541,128104850071694),(1543,1103507266723184821),(1544,8744810635517526139046),(1545,8412584589108406747304),(1546,981899631557959818),(1549,129207985979598),(1550,16175112368),(1551,133601804148883),(1552,73449327879534231757643840),(1553,601696894136758918143689146432),(1554,7084252339176946802713),(1555,1117024664151195814),(1557,8707921672960638042284),(1558,1121529913717514418),(1559,1094504467058622643),(1560,788217356098846858),(1561,927820695659610193),(1562,1116991675178483832),(1563,14362239072),(1564,13355924648408021327914),(1565,8043492070650799120522),(1566,1089970077414260850),(1567,8892389116999019921579),(1568,132505111232685),(1571,130304678707373),(1572,124806650757288),(1573,1026923531391565992),(1575,1012654900665982928595003260938),(1576,1085463728873529489),(1577,8412557564211637756058),(1578,1026923530921648278),(1580,96218677100679),(1582,1017931177355714694),(1583,133601266843678),(1584,136905372655767),(1585,1022419931495760042),(1586,16711966892),(1589,810742502202212376),(1590,10551929462364255281166),(1592,846779546028318867),(1595,927840490828922958),(1596,981870484633411611),(1597,86446239585456102966550542),(1599,134156257861819),(1602,98967590600800),(1603,711654509138894875),(1604,7896044219949998620695),(1606,12766061180315008196639),(1610,1085495067438088337),(1611,13023757126250176700438),(1613,132505916629165),(1615,11806425149670160719904),(1616,8892393620597305114769),(1617,927794302950825999),(1618,14429192270),(1620,16711983320),(1621,134156727763131),(1624,1085487919270305947),(1626,8412557569709867073675),(1627,15839223989),(1629,212947450041573385342862573574),(1630,1121529913650045097),(1632,8892294512816187367510),(1633,13577312602188029632529),(1634,8966135553199758000274),(1637,96768768655375),(1638,34155733486838174628306976),(1640,56823682922941378252374048),(1642,264946977058585738679398146062),(1646,12765583798204147130397),(1647,136905372819632),(1649,11584825526706189361181),(1651,963817603619627025),(1652,720663361888641039),(1653,963817603619627037),(1654,136905506914492),(1655,1589806405744066577),(1656,117658415185998),(1663,132506990485670),(1664,1360184397399375886),(1665,1933493),(1666,122406174417886809864421391),(1667,133605428469948),(1668,1292559484488859662),(1670,8966176083396844109958),(1672,136903560364118),(1673,1062978718233125037),(1674,129206173704365),(1678,132505916514461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081626 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d625584b51955 0x196e15b87c10529 0x20f43e987c10cc1 0x18ee31d839c8cd7) (w 0x1c4e45781b70fd5 0x1a638c875f00d1 0x1cee1bb875b153d 0xbd23a5c4930c0a)) (q (w 0xf8c42442f59892 0x6544aa871917d2 0x1f4c074866b1446 0x1ecc0e0883d108e) (w 0x149442185471072 0x1cca074c0031082 0x16f410b82ad011e 0x160c23b855f032a))) (q (q (w 0x2bb42c883e313d2 0xb943b6847d07a6 0x210c42385470fa6 0x22404684b887c7) (w 0x2db45758bf10a22 0x2fa438c898b12aa 0x6dc1f1884908c6 0x1fc425e85470fa6)) (q (w 0x211c20488391076 0x3a456b83df1086 0x14944228841107a 0x18c48840e98006) (w 0x340c39f40638f62 0x32dc1a543e38596 0x17b42c983e300ce 0x10dc2a384bd0eaa)))) (q (q (q (w 0x122c48243e3887a 0x8944f589c709b2 0x18f427a44b98a8e 0x13d61818979196a) (w 0x123454a811502cd 0x2dc425c8cb709ea 0x1f845d885470942 0xf8c25a853d087a)) (q (w 0x3a425a8bb10a7a 0x9b403389f687c7 0x133c488806314ae 0x3a418183e30702) (w 0x20c225cc7c307c7 0x16f442481710b0e 0x26b45828b7111de 0xc421883d07a6))) (q (q (w 0x1f4c0db84b915ae 0x211441c85471086 0x16a21f1c3e30006 0xf8e1f184b90702) (w 0x172c3d9838b03b1 0x6c42ac871912aa 0x1db419a879102e2 0x1f4c02b82e5032a)) (q (w 0x149420485471086 0x211a0b8c83d0726 0xf8c42081710f86 0xb8410142e58006) (w 0x210c02b819505ca 0xc4208171108e 0x136a0b8c3e30726 0x2c0419a857b0a0e))))) (q (q (q (q (w 0x1cec3a5811514e2 0x12d41818b470fc2 0x5f40b9420386ee 0xc0c1f185470406) (w 0x1f0c074417182e2 0x167c1988b6682e7 0x2114309867515ae 0x5c400180e902e6)) (q (w 0x18c1bf8c648007 0x124c5ad84a103e2 0xa074c6131956 0xe0b880e9066e) (w 0xcac52b811503d9 0xcac17888ec81d3 0x2e942fe4171844a 0x80e0168c5882e7))) (q (q (w 0x652170c23f1879 0xa9c0ca42e59386 0x124e4b387ec87c7 0x20f44238cd50f65) (w 0x16243ba44a19082 0x12e60418192896b 0x299a27ac2ad157d 0x13ac36f45898c3a)) (q (w 0x17445fc459189ce 0x2e7c12d85608b3f 0x16a616483fd054a 0x16a431ec33b1879) (w 0x24bc2b0466b844a 0x27dc625823f08ae 0x2182399c2250656 0x1cfe4568601056e)))) (q (q (q (w 0xfd461e827f0181 0xfd619e8c028183 0xfd4213474b885a 0x1d5651d8c9e884f) (w 0x13b43adc0670f4d 0x22b4147875d9196 0x1f06047844a8f7b 0x314a3e1c4791441)) (q (w 0x1f2442581350492 0x2ccc4938191052a 0x6dc45d88d911e6 0x1f36456860110c2) (w 0x1fb622f85290ab5 0x228c04787cd1261 0xcec2a2853f110a 0x180443081b70f7a))) (q (q (w 0x109c44a87e9115a 0x1f3619b88608f7b 0xb1c3f7c25b0549 0x309c2b0832d187a) (w 0x176c3e682250666 0x22b44308601032a 0xcb418a8c3c8f9b 0x21843e688c70666)) (q (w 0x46c08a87168f9b 0x118c4cc89248fe7 0xf1444288a30fd2 0x1f42a2853f0a8e) (w 0x22ec5688baf09b6 0x1e9c0e3833b187a 0x212c3e688ad067a 0xcc4192832301ca)))))) (q (q (q (q (q (w 0xcc4051866a81cb 0x19ac57787828cd7 0x39444a8c03175e 0x71c19d8331187a) (w 0x1f34456833d0f4e 0xb2c23640e58646 0x20062a188a28ff7 0xd4c09d81410fd2)) (q (w 0x26a440c86c90d72 0x231c07280770f92 0xc2407080d90ff6 0x30f43e688ad05e2) (w 0xcf43d3833b0662 0x14bc46340e59096 0x1e0c15682c3054a 0x1fa403e866b1356))) (q (q (w 0x3cc3f9866f175e 0xcec1988c3d0656 0x22b419e87a7038e 0x39607282250f9a) (w 0xb0c151809d0f05 0x22142318cd1055a 0x2e4438b88c70dd6 0xd7c1b18c710646)) (q (w 0x30f4072825706fe 0x1e9c0e3833b0662 0x3963e688ad067a 0x30f4004837f0d35) (w 0x2efa151c33b0662 0xb241ce88c70932 0xcc461e82ad0596 0xcf43d381c70676)))) (q (q (q (w 0x2582297c7cd115a 0xcec1988c3d04b2 0x269a297c0e50a5e 0x964297866b814e) (w 0xcec1988c3d01ca 0x29432a87e88a5f 0x1b2446c89a700fa 0xd9c1c788190f92)) (q (w 0x964151884b0a5e 0xcec1988c3d01ca 0x22b419e87a7038e 0x3d432b40e58f9a) (w 0xd76180835c8547 0x4443f489d11355 0xe4c45680f30232 0x18bc1ff452f8f9a))) (q (q (w 0x11bc1ce8abf0d9e 0xb2446387830392 0x8fc1888c3d0596 0x1f4156852f0656) (w 0x1f3445689a7054a 0x39411288cb085a 0xb8613d82e087ff 0x3841f981871351)) (q (w 0x2b1c2b0835101b2 0x96c13f827d1096 0x9243e688bb04ae 0x89419582f107fe) (w 0x118c2f888c688df 0xf5c2ae888508ba 0x15844d284ed0b5e 0xce422b82450f4e))))) (q (q (q (q (w 0x1ae44a5846f187a 0x10b445686c90d9e 0xcac18882e11196 0x11be1ff80e5044a) (w 0x26a42d783d315b1 0x9143998561134a 0xe4c45d833908ae 0xe641b383ff085a)) (q (w 0x19be3e680e508de 0x36407083f3030d 0x9fc56389a90ac2 0x19bc61e825704b6) (w 0x22ec237839906ce 0xcac18883ff0f9a 0x2843c14187844a 0x61c0db81c90fd2))) (q (q (w 0xcac18882e10552 0xffc11287cd115a 0x20c16b8782830f 0x15144d5895b110a) (w 0x274411f8561055a 0x4441338c050fd2 0x61c07987f30232 0x394216822507fe)) (q (w 0x3963e68393115a 0x2040c3cd090325 0xffe1988c3c85c3 0x9ec08c842d0676) (w 0x2214047852e88df 0x20d4198842d0a8a 0x9ec1568c3d01ca 0x11be11f846f0fd2)))) (q (q (q (w 0xcec48988f901fd 0x236421686c90662 0x1f402f81930fe6 0x39441a87cd1176) (w 0x4444fb40ff81e6 0x30f447c8bf9085a 0x19be3e683931176 0x1e9c00c84ed024d)) (q (w 0x232c34e81110432 0xc2c1988653085a 0x3cc45688171172 0x117422588848ca7) (w 0x160c2f88ca1078a 0x29042c985610b5e 0x231c23786530cde 0x1cfc15882af0f06))) (q (q (w 0x1ab43798295056a 0x1924345868d0cf6 0x39441a87cd0326 0x4722f8c24901e6) (w 0x10b4004800f067a 0x16cc2b046538a8a 0x3022d9c45b0b0a 0x7b408383310676)) (q (w 0x151421685b3006a 0x231c39f8adc8183 0x194c060845d08f2 0x22142a28895084e) (w 0x17c4040808f0f06 0x1f3445687e901fe 0x20623780e5106a 0x2e7c2b0826118c9))))))) (q (q (q (q (q (q (w 0x10b447381170a92 0x20619380810232 0x306004800f0239 0x71c3f4810d0f4d) (w 0x3fe3e688ad036e 0x152444240818102 0x11be456855d08c6 0xd9c3e68b7f1351)) (q (w 0x1cfc50c846e8b67 0x3fc07288350f9a 0x43408c88951806 0xcc4078446f8fd2) (w 0x60418e863c81e3 0xd9c37489630a4a 0x5540e6806f01e2 0x225460187cd115a))) (q (q (w 0x14ac4004181885a 0x22b43e485b312c6 0x1c5c04080ff0f9a 0x22546018113022e) (w 0x2063f48119021a 0x2b7445685490931 0x1f3445680810302 0x44c08b871701fe)) (q (w 0x231c08688951806 0x2063f4811908de 0x11e401b85c50ac1 0x2fe42fa878308fa) (w 0x163c04082ad056a 0x464216846f118e 0x39441a87cd0fd2 0x221464b855c8103)))) (q (q (q (w 0x22b42fa8c9508ba 0x3fc07980e5106a 0xb8c1ff41818102 0x10b42c7818105ba) (w 0x1f320c0c895084e 0x3fc39f831d9432 0x1b521ffc0e5106a 0x228a069c49f01a6)) (q (w 0x1b8c2a0864f028a 0x221440b88730796 0x133447487028797 0x22c04380d30796) (w 0x21cc45c818f0326 0x141439f87cd102e 0x1564072883501e6 0xffc2ae846908d6))) (q (q (w 0x22b407f8081084e 0x1cfc07f87cd11d6 0x60446380e5106a 0x151444240d3912a) (w 0x20d4040808f0303 0x20d21e5c0d301ca 0x34a1ffc0e50f7a 0x139c34c44278a8a)) (q (w 0x109427684eb08df 0x1096224855d0ab6 0x2c0a237c4ed08dd 0x20642978125061e) (w 0x39441a87cd102e 0x11bc364868b0cf6 0x1c64212846108be 0x64c34686f311b2))))) (q (q (q (q (w 0x3fc1e5808101e6 0x4443d38427110a 0x21cc45680d3097a 0x129c09244799172) (w 0x11bc2ac84790dba 0x2214212846108be 0x22b443988b9084e 0x34c08887a7097a)) (q (w 0x1a34379868b0cf6 0xf2c0c988d90e32 0x34e04080ff01e6 0x20406988030f05) (w 0x39441a80f30f9a 0x34e1ce87cc8103 0x3fe456831d0ab9 0xab42a287c30859))) (q (q (w 0x39441a82b50f06 0xf9c01e431d8f9a 0x40c1cc830f0252 0x1c3318af30cee) (w 0x31b401180550c96 0x1f042248191019a 0xc74442808f1232 0x262c07f82b50562)) (q (w 0x1c6436886910cfa 0x21cc45c855d0e4a 0x20d43e688ad102e 0x1b74080403d81ca) (w 0xf0c2c9849b187a 0x11dc2fa85d30ba2 0x21cc45c88bb0be6 0x39441a87cd102e)))) (q (q (q (w 0x117c230849908ba 0xab4456803d110a 0x14b429381508203 0x1c32b867f0dbe) (w 0x24ac066802100a6 0x24640c88297052a 0x34c36488d911e6 0x21cc45c85c51186)) (q (w 0x20d404788ad102e 0x14c32b400781ca 0xa5c14a80cd0042 0x236447989190322) (w 0x11840034053811e 0x22b401e888508be 0x27f43e640078202 0x2a2456140d38a4a))) (q (q (w 0x1b2402986df0936 0x22e4292800701a6 0x20d422e881710e6 0x221422f846101ca) (w 0x292408088ad007a 0x1e3e688ad0202 0xcc42b08a631879 0x14e54485c50ba6)) (q (w 0xf422e8545085a 0x30f2003c7e9000e 0x13b43d38339065e 0xab44568a211196) (w 0xab4620800707fe 0x1d7201ec00707fe 0x2b3c26e88ad0b12 0x1c1ff82b50f06)))))) (q (q (q (q (q (w 0xf43e680e5106a 0x1d2c44a40079176 0x1a01ec0070a8e 0x33bc3c140d38a8e) (w 0x162422e8acf0aba 0x22ec069842d00a6 0x39441a87cd115a 0xa145104053807a)) (q (w 0x1dac4de41019512 0x22b424c8adc8207 0x20d43c182b5007a 0x1a01ec7cd01ca) (w 0x32463240078a92 0x1c542803d0ac2 0x34c216858f00a6 0xf62e48bf8800f))) (q (q (w 0x1c463873f01fd 0x1b52029c0e5106a 0x4a407b80fd094e 0x225419e87a7024e) (w 0xa5c149804f0a8a 0x21cc45c8235045e 0x11ac465873f102e 0x14c231888508d2)) (q (w 0x252c2ac86cb0cf6 0x1c46389130d9e 0x22b43e680e5106a 0x149c2a088a2809f) (w 0x34e2c6872d0d2e 0x11ac43988b9009e 0x14c231888508d2 0x244c367894b0ab2)))) (q (q (q (w 0x39441a8007118e 0x279a027c8ad0f9a 0x13c2f040f78a4a 0x1b3c4a5855901ee) (w 0x20d439f87cd1226 0x1c46388ad01ca 0x20d439f87cd079e 0x240c00388c701ca)) (q (w 0x39441a873f0f9a 0x1782027c007118e 0x105c45140f793ca 0x21cc21585b90a4e) (w 0x92445685bd1186 0x3f60728835049e 0x1f241988b111879 0x8ac2a088a3128a))) (q (q (w 0x230c07e85e10aae 0x1cfc3e68817049e 0x11ac46580e5106a 0x22b40298463110a) (w 0x3fe2928007118e 0x134068801d0f5d 0xd541a889011396 0x258c40b887301fe)) (q (w 0x1b2435c873f115a 0x1f3464f86cd136e 0x39441a8007118e 0x34400e8ab081ff) (w 0x24044e58673009a 0x178200ec35506a2 0x7e400e80fd01a6 0x205c43988b901fe))))) (q (q (q (q (w 0x118c442846908d6 0x1cfc456896300a6 0x26dc36486b911e6 0x231c3e68c9f0d9a) (w 0x3460728835000e 0x3440fb824b0039 0x23cc39f881710e6 0x1f3464f86c90d72)) (q (w 0x39441a8007118e 0x141bf80f6803b 0x150462588a30a4e 0x240410b832b0676) (w 0x1cfc04088ad1176 0x1b344db85251196 0x1c46387cd193e 0x2c62002c0e5106a))) (q (q (w 0x237c50787c9026a 0x22543d387e91146 0x151403385490a82 0x212c002824901ca) (w 0x258c36488d9003a 0x11a4442804f193e 0x22b4029846308d6 0x1c463873f0f9a)) (q (w 0x26fa002c0e5106a 0x118c0c0401d842e 0x18b44f6804f885a 0x231c3e688ad000a) (w 0x160728835000e 0x22b4316804f1401 0x231c07288350f9a 0xffa027c005000e)))) (q (q (q (w 0x39441a873f0a8e 0x1e00388c7000a 0x1400383f51129 0x63a002c04f1196) (w 0x1e07a81250196 0x39400281c70eb5 0x31a002c8ad0f9a 0x2aca027c13309fa)) (q (w 0x118c4c74053801e 0x31e27685588103 0x270a065c2231211 0x29c0f740d18636) (w 0x17412e40d38dd6 0x3de08d87f481cb 0x4207ec37d06b9 0x3fe13189dd13be))) (q (q (w 0xd2a094c2250b09 0x15c42b4133938a 0x57c0b1854a82a3 0x1f404782e48303) (w 0x8be53d87ea83df 0x8d60288aff0ffd 0x2cea125c4310839 0x2c8214bc011001a)) (q (w 0x1f7a172c2cb167a 0xc763bc88a909c6 0x2654531841f0ac1 0x205449243518b3a) (w 0x1dec36743558296 0x2af41658825137a 0x2fe422e877310f6 0x174c08087690dd2)))))))) (q (q (q (q (q (q (q (w 0xd442c4885118ee 0x5aa1aeca670c3e 0x4400685d114d2 0x4045448c490026) (w 0x15d430f835d08e6 0x5ae533858906a2 0x2a021a8c5c509a1 0x2afa1aec5b5085e)) (q (w 0x99431d43cb856e 0xdc1f7857c879f 0x1704605857e87cf 0xb3415443f5984e) (w 0xffe0d78a0e859b 0x214a0ecc37503b1 0x9242dc441791d2 0x25f44138903052a))) (q (q (w 0x105c3a485e30b7a 0x1014028846710a6 0x214c67384091122 0x26f41e78194882f) (w 0x1f6c25a8190879f 0x27401f80c4883b 0x10360d1840c883f 0xd143cc81bb1115)) (q (w 0x33ac42944258f76 0x1eec31087da884f 0x1e6444581bb0362 0x10920ddc40d067e) (w 0x1ffc16f83a106ea 0x68c20688370376 0x3fa16fc4270377 0x42c4a48b3906f2)))) (q (q (q (w 0x55c05081a1020a 0x6dc3cc87db00ce 0xb7c3dd888b038e 0x223c0dd805110a6) (w 0xcd442941058346 0x1dd444581c90262 0x164c2fa4105820a 0x4c633284a08217)) (q (w 0x1f9c3ee86b50fc9 0x1eac3ec87d30fbe 0xdcc1638b808377 0xc41ee41c984ae) (w 0xdd62cb899485bf 0x1fdc0718521092d 0xbfc18983610c1e 0xf76231855c8627))) (q (q (w 0x1baa206c52b0a29 0xfbc16f4425844e 0x87c08582a90b02 0x17143ac42df8b26) (w 0x109e6818ba5138a 0xbfc11b8bd30c19 0x125a11bc3070416 0x11be255851f01c6)) (q (w 0x11ce1be837916f5 0x11e61d0823f0851 0x2722206c1410819 0x8c400b8275061e) (w 0x49c1ce8007024a 0x158c59640078326 0x217c0ec8066802f 0x6dc3c087c70f4a))))) (q (q (q (q (w 0x22ac0da81ab0362 0x5640ad87228357 0x2e9c141828c82b7 0x3920ecc317054a) (w 0x98c45b82ab174e 0x72434940e5844a 0x22dc17b830116ee 0x8944e3858a8933)) (q (w 0x127e5a589a68937 0xa3412b89c70ac2 0x1c8c17b849b0676 0x128611280e50602) (w 0x4d41e788db1515 0x2c743c08a7f0fce 0x242436d80a903b2 0x95c37588830942))) (q (q (w 0x126c19e833b051a 0xbdc391849910be 0x39607282250602 0x76619783390519) (w 0x39611280e50655 0x29ba003c0070731 0x44c08b8723150e 0x1741b243cf81ca)) (q (w 0x2a9a24cc26313be 0x3a44d1819306ce 0x270c5d385e700fa 0x1f9c0d780f3116e) (w 0x217c3d2823f079e 0xc9c19284990666 0x7660ec828d01ca 0xb621e7c2631749)))) (q (q (q (w 0x7641e78ba501d2 0x7660728325064e 0x764198833b0519 0x76412b8bdc83b3) (w 0x1c8a072c0e5064a 0x21220ecc1150236 0x215a1e7c8a10296 0xadc14944999136)) (q (w 0xea42d3886e8937 0x99c2dd44a1874a 0x10bc21a44e38832 0xfac120893a885f) (w 0x5660ac817e886b 0x2dfa28fc381132d 0x23c226452d84d2 0x155e165874e8a5f))) (q (q (w 0x160617b8a45054a 0x1e743ef81af0931 0x2b5c0b341af93a2 0x59e57e8aa90a6a) (w 0x214a24cc6290009 0x1cd4455458b8c52 0x16ce0e386708b3b 0x17865cf84d90b09)) (q (w 0x22aa2f8ca55114d 0x1caa30fc73d1866 0x2cca31dc1a3017a 0x248c2208889096a) (w 0x110636488d90932 0x1c6004807107f5 0x151420084410739 0x1402200c1a90a82)))))) (q (q (q (q (q (w 0x15846134441867a 0x82419183371532 0x1d3a18ac303062a 0xbdc1bb896f0666) (w 0x3ec4454315862a 0x15d42b98c7e86ef 0x27d41cf835e896b 0xccc19681c91826)) (q (w 0x32143008a728393 0x1922280c333065a 0x15ec03e84db06ee 0x291c4e38a0b042e) (w 0x1294283804701c6 0x14f439d8c3b03b6 0x191c30c817d0fc2 0x25e437d86431716))) (q (q (w 0x68c13d82810492 0x65c3ef83350f3a 0xccc196862b08f2 0x724280837306be) (w 0x180419b8315096a 0xc5425a81c9032a 0x14fc2a28002808f 0x6640c9897282fb)) (q (w 0x128c4b6896b01e6 0x1f42c3857f0c06 0x1a443a982cd0c62 0x1564392871d044a) (w 0x25ac34041978c22 0x290c0cb81a3069e 0x340c4e6833502fa 0xccc32186470a4a)))) (q (q (q (w 0x1464416419792de 0x2dea0ccc7cf0c12 0x14fc36141c9873e 0xe1419981c91762) (w 0x65e0cb83890716 0xa340e78bd518d5 0xab416a82d3066a 0x16f42b9832d16f6)) (q (w 0x65c04981970666 0x229407d88e2832f 0x7262a485410fd6 0x1fac2a5891d1465) (w 0x1a820e4c8970392 0x1c9434881c90336 0x11c42688bf0ab2 0x14943d4896b0346))) (q (q (w 0x27340be8a43032e 0x24c323820f0c86 0x24320e4c3350712 0x65e0cb81c90666) (w 0x112a0e4c54719e1 0x118c5fe41db8982 0xcdc0cb42d58b3a 0x30e4652868e832f)) (q (w 0xc56492868913c6 0x22641b9c53f0d1d 0x96c3ef88a9062a 0x157c03e819b0492) (w 0x8944ad82cd054a 0x83c1c483a10346 0x210c16382110412 0x66e19b8047032e))))) (q (q (q (q (w 0xb36108820f0d41 0xb1c10883890dad 0x102440543158336 0x21ec1a783779152) (w 0x114c13e825b066a 0x8942f982a508ba 0x66c166807d058e 0x65c421814b0316)) (q (w 0x151c04987df008e 0xcdc18a88990d1e 0xccc4bd419b832e 0x1f7a0cbc1970336) (w 0x151c47e419b8c02 0xb3619b8197032a 0x22a41c485cd0c8d 0x1894456817d125a))) (q (q (w 0x694347853f1132 0x22bc3ce88430f7e 0x1ac456431590f6 0x52c54b8625080a) (w 0xdcc3bc8899063a 0xc5422788cd0572 0x22bc033884310f6 0x1514347406b832a)) (q (w 0x1804455850100d6 0x65419b82cd0336 0x1efa035c047032e 0x6941998af9070e) (w 0xb340cd81a30572 0x19c3ce806b032a 0xd742f94315832e 0x158c64282db0b92)))) (q (q (q (w 0x226449688a90666 0x151429f88ad10f6 0x22bc18a868f0c4a 0xcdc166819b1086) (w 0x1ac0238197032a 0xcb40cb81950c02 0x2e3c1be8910808f 0x216c19d83310e0e)) (q (w 0x65e233844a80d7 0x66e11c89c513e9 0xb361f083e50bbd 0x86e5bd821b0ad1) (w 0xf4216dc6130ca1 0x31244ba402f805e 0xc0c4fd827d0336 0x7b20cdc3170472))) (q (q (w 0x1ec206ec91101ba 0x66e181832b0336 0x23e206ec06301b9 0x19c1a542398ae6) (w 0x1864247860c862b 0xcb635b88c0863b 0x6620b5c33702d5 0x69448e419982fa)) (q (w 0x1c61048070834b 0x752199c96f09a1 0x62c31141d5886a 0xcde0da8b3e866b) (w 0x109a1a7c1050839 0x1745aa4373841e 0xe1e1c9843e870b 0xb7a07fc16101fd))))))) (q (q (q (q (q (q (w 0x8244e7416185a2 0x9e013889885bf 0x3fa0b3c21102cd 0xb2416f40ff814a) (w 0xb8615a82e085bf 0xe261bf837b1891 0x19121c5c16514dd 0xab4665439f8712)) (q (w 0x22ec001864087a3 0x421f0c5750ae6 0x210a20ec7d11836 0xe94327442793ae) (w 0x86434a869f089a 0x259415b81e30042 0xcd40c883cf019a 0x8646c88f31316))) (q (q (w 0x78e0238a6102a1 0x2d5a10cc5bd0e8d 0x321c12784090a56 0x1f7c3f287ab0fa6) (w 0x191a19ac7d90fba 0x78c1b3836d0432 0x31ec344865d13c6 0x6540a883350262)) (q (w 0x6a40be853f0a8a 0x1e72098c0470a8e 0x1faa0f1c3af12be 0x29ea063c7df018e) (w 0x31c10cca6d0ba6 0x10340dd89550e32 0x1f643f28409069a 0x1f743ef87ab0a56)))) (q (q (q (w 0x31c10c87e6866b 0x27ea063c7df17d2 0x8662d581350492 0x317c52881bb0812) (w 0x1eac29587d907aa 0x1d7c4aa87dd0fbe 0xf5602387d48377 0x10d632383671032)) (q (w 0x294420482190fa5 0x6ec2e287e5066a 0x25543af84350b7a 0x31c39287190da2) (w 0x1f7c3d5852b0fb2 0x1e243ef83af0fba 0x5f42a3853f0a8a 0x6ee5da841c818f))) (q (q (w 0x30542dc42198ac6 0x96c49c82cb0be6 0x1c2c0c843358b92 0x13cc2f644358a26) (w 0x10cc2e3835d0be6 0x60c097435d956a 0x1640c4412f8346 0x4c202cc16d02d2)) (q (w 0x31e0638195011e 0x15fa098c1d712b9 0x136a0b4c5930e36 0xf0c30283d30aa2) (w 0x60e566817d103a 0x2cba0ebc3810619 0x191a186cb270482 0x185421fc37f188e))))) (q (q (q (q (w 0x13542be8585047a 0x2b340be83030c1e 0x21e40a5883c88a7 0x25b418a44a58fb2) (w 0x161411e8315808e 0x261c26b84d50afa 0x18cc3a7423d8c1e 0x135455185850442)) (q (w 0x8f42298acd02fa 0x309c1948182896b 0x8242e985d70b9a 0x1e5c29587148307) (w 0x21e443d88870f72 0x19c0ca80c702a2 0x2584023853f0a8a 0xe3c13e82831312))) (q (q (w 0x184c0c1864706ce 0x115c3a740c782fa 0x114c5668277018e 0x31e25a8609047a) (w 0x1660d18059025d 0x4be005800f0159 0xae20c1c1ab0fcd 0x11c1a541ab80ce)) (q (w 0x29b4144874e847b 0x6a215cc98719da 0x218a229c1a3030a 0xddc43d44b58e26) (w 0x12021bbc7df1132 0x17d42e88acf07de 0x278c61c43ef8bde 0x22a457a824f0d12)))) (q (q (q (w 0x134644c887b1086 0x68c227895d0355 0x33b41448a6c8357 0x11245b68c328513) (w 0x135655d8738889f 0x135e0be828913ed 0x1f4c62f824f1871 0x25b2279c7d90fba)) (q (w 0x19c0be8093185e 0x312402384d70222 0xb3c10e44d7818e 0x1276478849c843b) (w 0x1f7a280c563018d 0x5ec5b045079946 0x1d7c279802100fa 0xd9c1c883990d92))) (q (q (w 0x207432086450872 0x112c37e855c8043 0x1b3c03e898b1296 0x5e41cc80bd0d92) (w 0x12ec1b3839100de 0xfbc322845d0772 0x81402580210bea 0x160c1e284d307b6)) (q (w 0x91412184d102a2 0xc1410d81950676 0xcac4e386030c0e 0x5f429f8545047e) (w 0x8ac104856f0abe 0x6bc06385010442 0x862a384d70672 0x1364025c2450b05)))))) (q (q (q (q (q (w 0x8626b82210042 0x2f63f3808f1105 0x2f62010c0470041 0x86010817d0c36) (w 0xc6c18b830710b1 0x186c59140c785fe 0x5ee18d8bd882f3 0xaaa0bec2d10aad)) (q (w 0x8e42dd40d381a6 0x13f44ac42058b6a 0x11c028422b8962 0x1564119855480a3) (w 0x90e53282048467 0xbfe07180e11281 0x2442183c6850f4d 0x2e1a1f7c06304da))) (q (q (w 0x1f7a21cc2c9059e 0xfc1b743af875e 0x184125403f813a 0x4f464387b28497) (w 0x214225dcc791082 0xf8a268c7b906da 0x12a1f1c07d011e 0x9fc488404b8442)) (q (w 0x5c4431427f850e 0x11c431836d008e 0x213409d818f01e6 0x6943d442878f96) (w 0x221c2a2889700ce 0x19541438195011e 0xa0d2c7cb109a 0xc5c17a40038a7e)))) (q (q (q (w 0xa1e67683751952 0xdd618280db12d9 0x341a26bc457184d 0x7043c944f38a72) (w 0x1efa280c7870f3a 0x267c42b45398372 0x155e1978b8c8aa3 0x2ad2143c289050d)) (q (w 0x32ea2d5c5c5158a 0x7c02684870912 0x2f1c2238bf10a22 0x7e204898b12aa) (w 0xe405581510329 0x1361ec8229008e 0x13842f382ad103d 0x161c0a88857032a))) (q (q (w 0x1e4c525858f10be 0x11c3138863067a 0x1e4c02481ad009a 0x292c2cb8595067a) (w 0x11c3b7862710c6 0x193403587b48093 0x21540ca84e10a36 0x3ec2a0815110ae)) (q (w 0x12404f815d0f26 0xf645d085490faa 0x189c4c288630452 0x12602387f510a6) (w 0x1360238549035d 0x542035c14b0a2d 0x2ac065415d808e 0xc5c1de80788197))))) (q (q (q (q (w 0x125c25584af018e 0x32ac5c985491386 0x95c05580470606 0x2ac06882230dd6) (w 0x158450a40798446 0x11c2a4872a818f 0xedc1fc81d281a3 0x271c06341d38012)) (q (w 0x23ec40440c78452 0x2e6c61d837d06be 0xc94198800d1386 0x24063802d0066) (w 0x110419d85410a92 0xaa412b82ee805b 0x11c05582230dd6 0x30ec1be81888067))) (q (q (w 0x2e6c24b846f095e 0x32ac181827f138e 0x285431a856118ca 0x19c0f082291496) (w 0x11c19d802d0066 0x15242a080090016 0x27dc535823c805b 0x2402383d90096)) (q (w 0xb6016803380ce 0x28542b880790ac1 0x1504005802d1496 0xcac1228c4a805b) (w 0x2e8421640798ae2 0xb411483d9018f 0x4d424c834e8313 0x10043648c5311b2)))) (q (q (q (w 0x319449b825f073a 0x15c40c4833b0b1e 0xf645258ba1142a 0x2c02480470452) (w 0x65406885490012 0xca016c02d0196 0xce11483d9018e 0x2c9452581d30b41)) (q (w 0xcc11186db1376 0xb6016809f0a82 0x2e6c61d837d1419 0xce004832b022e) (w 0x152418181670ac1 0x165431a8c650066 0x2c1148a4b142a 0xb601685410012))) (q (q (w 0xb45d784410019 0x8fc05582230012 0xce05582230552 0x2e605d80b902fd) (w 0x1e92019c3310065 0x2ee3f383cf07fe 0xa42063c58f1495 0x19740f385250132)) (q (w 0x65405d81af025a 0x11c019833d1156 0x18a4004800b0092 0xf645d088c11092) (w 0x228402884990452 0x31c01683cf0316 0x2642a487e68133 0x161c55f4099818e))))))))) (q (q (q (q (q (q (q (q (w 0xadc19e804d1496 0x654004800b0092 0xa22063c5450066 0x2e8422d84210862) (w 0x285463283d90452 0x150400480c708ba 0x1a0c1278c88818f 0x27c14a822d0326)) (q (w 0x236447980c700fa 0xadc2a489130d92 0x240058049005a 0x6541ec82291742) (w 0x151419e804d0066 0x15042a280990a82 0x151401680510932 0x1260058b788067))) (q (q (w 0x66a026c2b70e41 0x284466280e301be 0xb2c15240998606 0x27c204fc22304ae) (w 0x17242dc40c78416 0x2d2c11387568197 0x62611484d681a3 0xf720e9c6290f75)) (q (w 0x120f0c913129a 0xa1c00241e78042 0x18546248b508447 0x8f63af832c845b) (w 0x193213fc3110851 0x9fa196c1f10152 0x2caa13fc32b047e 0xbec662434f89c2)))) (q (q (q (w 0x9fe14d827e877b 0x203a1ecc6ef16c5 0x7960f281e91872 0x40e0e384ed0205) (w 0x30fa0f4c59906a1 0x5860b08a450b26 0xd46080858f07cd 0x25b20b0c2d102c1)) (q (w 0xa8c2c843f98622 0xffe1128b008547 0x318a0f4c1e907d5 0x2e945c643eb8506) (w 0xa940238a450596 0xfac1af4401844a 0x241a1f5c225054a 0x119c2c184490b0e))) (q (q (w 0x1a6c202876f0062 0x312c1418d150592 0x242403e885b047e 0x34c42882a5055a) (w 0x100442f82250602 0x1fd2069c04704ca 0xfac06d82030d82 0x994069896d15c2)) (q (w 0x136406040d3808e 0x2e342f4832f134a 0x11c2dc8d1505de 0x2e9c11282a512da) (w 0x1fd44d38061012e 0x18602389a7172a 0x1442a848706a9 0x2b44c481ad0a82))))) (q (q (q (q (w 0xb2414284050ede 0x1f54007807d1a2a 0x3040e88b8c8183 0x45408388530f26) (w 0xa945d380610226 0x34c41c8225134e 0x2612030c96d008e 0x37c11280e91326)) (q (w 0x25b403082670fea 0x2e844c24061808e 0x25b4030803514ae 0x261201ac225008e) (w 0x9146114061808e 0x89402382a517ae 0x2e3414289888183 0xbec06082410852))) (q (q (w 0x11c42d8ba30ac6 0x1d3a060c035044a 0x11c01a885b0622 0x15dc5fd84da81bf) (w 0x15142a380ac83a3 0xb24184800b001e 0xd44d380df041e 0x37e06980c1047e)) (q (w 0x10a417c80f7158d 0x216c11f80df04ce 0xd40698225008e 0xcec4c040d38182) (w 0xa94188825b0e9e 0xd4060806101a6 0x11c410822510b6 0x260431a8642806b)))) (q (q (q (w 0x17c608826f04fa 0x158449e8225053a 0x17e0238821006a 0x12e2030cb451309) (w 0xcc44c040c1835a 0x115c02f82a90852 0xd42b0822510b6 0x179a02fc0471042)) (q (w 0x312c03c8b390e0a 0x17c12b835906b6 0x158449e822510b6 0x17e0238821006a) (w 0x9bc103810713ed 0x11c4c04079808e 0x3014074898481a7 0x89442d83310852))) (q (q (w 0xd42b0805f08ae 0x17e06980471042 0x37e02381151309 0x1dbc07bc3d9032d) (w 0x1fd4053809710a2 0x34c316893f01be 0x4a41e2893d0b0e 0x1f401a8561093e)) (q (w 0x17c15282ad134e 0x34e0238821044a 0x1dbc07b806110a1 0x2e340be82c910be) (w 0xab4069896d0622 0x269c152830d00fa 0x4a42c383c500be 0x89442d8561127a)))))) (q (q (q (q (q (w 0x17e02380351042 0x18611c827d1799 0x11c5c6862710c6 0xa9414182da81a7) (w 0xcec1988b8d01a6 0x8942ed862710c6 0x17c01a802110a6 0x2692069c0471042)) (q (w 0xcec116810108a2 0x217c49083310b1e 0x216c010885301a6 0x34e02f80471042) (w 0x148a06fc0471841 0x11c431805f0042 0xb2c50b8b8882fb 0xcc419d822d0202))) (q (q (w 0x2084112885b02fa 0x24820bec04701a6 0x74413e8853179a 0x2694608821b0c0e) (w 0x2f5c018802f12da 0xa9460287f50bce 0xd4410822510b6 0x31b20d6c04700be)) (q (w 0x215429f88530e56 0x1d04348898b178e 0x161c5b180f70e92 0x1dbc42f84670faa) (w 0x218c317855083a3 0x65c4c5871905b6 0x7444d283c501ee 0xab411f82ef0506)))) (q (q (q (w 0x37c3ea803510ba 0x217c410822500be 0x1dbc069885102fa 0xbc13740f7808e) (w 0x30140d687f5041e 0x4bc01a80f7054a 0x2084112805f01be 0x34e02380d302fa)) (q (w 0x269c13d823f05dd 0x208411280d30552 0x64c3ea40df808e 0x1c9442986910a8e) (w 0x13b40e2855d0c4e 0x214442b804708ca 0xcc4431876f0b6e 0x25b4079832f0f26))) (q (q (w 0x37c1688b8d05f6 0x34c15489a704f6 0x11c410805f044a 0x11c11f855681a7) (w 0x3de023852281bf 0x5f602383311719 0x9ec07b8863047e 0x34c03e82a9134e)) (q (w 0x3de0238821044a 0x65e112807d13a9 0x46442880830fa9 0xbec431896d0b6e) (w 0x3dc0cb8b8d02fa 0x1f44d382a904f6 0x2084112876f01a6 0x30e2069c05f008e))))) (q (q (q (q (w 0x2154428805909aa 0x92429f85450006 0x1f5404b8839134e 0x46408a848b01ba) (w 0xc5c01a885d14ae 0xc6406f896d01e6 0xcc411284d70abe 0xb3c5c6805f05f6)) (q (w 0x11c41082d70592 0xcc4431852301a6 0x208416482cf171a 0x1e2001c0d3008e) (w 0x319202cc0470266 0xdd402c833100c2 0x2e7c4b68107006a 0x17c3fa830501d2))) (q (q (w 0xaa405182a5180a 0x34c00183fd044a 0x214c07380471042 0xff43fa830501d2) (w 0x34c00182a5180a 0x11c410822500be 0xd62de83948007 0x17e23f85eb1501)) (q (w 0x17e02f8c3f006d 0x17c13783791671 0x1e3463581530342 0x151c2a183fd043e) (w 0x27041b7847b0a92 0x284592847d0476 0x68c2808c5105ae 0x70c3ce88dd0726)))) (q (q (q (w 0x314014824680bf 0xb5c592805f0bea 0x23740e180a10346 0x44c0d0405f8f3a) (w 0xa4037878d02a6 0x140415480c50186 0x70c05083930346 0x269a014c79d11ba)) (q (w 0x23740e1829b0142 0x9fa030c0290f3a 0xaac01487a1033a 0x23740e180a100c2) (w 0x1df40d040c58f3a 0x2840d18009018a 0x3163ce88dd0386 0x34e0aa815303d9))) (q (q (w 0xc5c02d80f11269 0x34c0d0877d0226 0x31ac03082ab018a 0x140401482c9059e) (w 0x151c3cc81a30726 0x1e7446e81c30142 0x2e419085d88053 0x31ac11282ed062e)) (q (w 0x1e3403789bb07f6 0xa402f83930a02 0x70c05081a305be 0x44c3ce88dd033a) (w 0x1e32014c79d11ba 0xa40d0815502a6 0x2841c985010346 0xa63ce88dd0386))))))) (q (q (q (q (q (q (w 0x1e84155827f0551 0x23740e182270142 0xa408b80290f3a 0x2372014c79d11ba) (w 0x1ce202dc79d022e 0x93c15b85ad049a 0x157c3d187a50812 0x160c2c28ba10b1e)) (q (w 0xcac56383110696 0x1e5c57280390082 0x2c014878f0a92 0x16c0d08157084e) (w 0x14040e1809b0346 0x1e7446e85430726 0xa0c00b82da8073 0xc1c1b782dd04f6))) (q (q (w 0x189c3d4832b0676 0x150c2a484990c52 0x68c46e85470f32 0x16c00480390056) (w 0xe4c28081c30136 0xae114879d11ba 0x9ac53286750d01 0x152428087a10ac6)) (q (w 0xac31387a90932 0x23742a387990726 0xd432140398f3a 0x235c387836713b2) (w 0xd6127840917e2 0x149414481790d01 0x109c309833b006a 0xa43c785010f42)))) (q (q (q (w 0x1e6431387a90932 0x1e5c01c87a30a8e 0x23742a18ae50a92 0x123201ac3930f3a) (w 0x55c19d8621021e 0x189c3d48039006a 0x1e6428087a10932 0x237401580290a8e)) (q (w 0x1a0201ac3930f3a 0x1884181833b1736 0x151c3cc89350f42 0x1e642808499026a) (w 0xe4c3ce88dd0a8e 0x14a448f4039806a 0x90c49a40418a4e 0x163c3d4405b880a))) (q (q (w 0x255438c82330c4e 0x23bc62e805b0a22 0x1e6406787a30ac6 0x131c1e2878f0f2e) (w 0x192c39382150082 0x1e2c1e383c90122 0x1e5c3cc879f0f2a 0x16e2fc814f029a)) (q (w 0x1a0202fca370aa9 0x29d40808a2105c6 0x16cc3d286270f52 0x143c285805f08ba) (w 0x150c57287a10906 0x1e5c2a387990726 0x133202fc8dd0a92 0x1bcc380844d19d2))))) (q (q (q (q (w 0x186288870f0e1a 0x25466283290341 0x34342b18833001e 0x1e5c20284090f46) (w 0x1a0419d87a88123 0x149409b81790c4e 0x1e8402d805f00c2 0x242c04887970f32)) (q (w 0x15241c98ae5026a 0x68c46e85430a8e 0x264425f851080b7 0x1304223405f8de2) (w 0x16c2a9854f00be 0xe4213890b0122 0x70c2808035026a 0x151c3cc8ae50346))) (q (q (w 0xac01485490f2e 0xe4c3ce88dd0a86 0xae41485d88053 0xd63c28083110d) (w 0x2e2a01cc61b0009 0xb6c002405b8bf2 0x1864a0800480bf 0x24606d80e112d9)) (q (w 0x25621283850e89 0x2ac1128a030e89 0x19ac4fd89a7085a 0x26c04880948137) (w 0x17602e89a68123 0x2561ba802f0e89 0x232430f81b3157d 0x1fac2c087850b0e)))) (q (q (q (w 0x2a452b809d0b06 0x10b450187450062 0xc15282ad012a 0xa3c45f89a7044a) (w 0x2c72018c09100ba 0x158411f8c4b0506 0x280c3a284f914ae 0x27ec112842d054a)) (q (w 0x30d202ec031117e 0x2417b823f170a 0xc411282a506ca 0x176132803180ba) (w 0x1d14180811312d9 0x315204dc0a50152 0x3ec3d483011736 0x2b7a05cc8bf01e6))) (q (q (w 0x126446c87b10d92 0x225c25a80b90326 0x11c43181630a7e 0x2e603e809b0fd6) (w 0x31604e80970e89 0x98c0f6829d17ad 0x34e02e85610062 0x7b206dc53f0859)) (q (w 0xc4017c263005e 0x34a05cc0b901b6 0x2c40978031005e 0x2b2c002402f8136) (w 0x36e501842c81a7 0x27401882a103ae 0x1fac44386610f96 0x1f405c88a50136)))))) (q (q (q (q (q (w 0x1e14062805d118a 0x162017c8af005e 0xffc04a804b020e 0x24415080db00ba) (w 0xbc05380ab0e8a 0xa017c02f08b2 0x165c574403182a2 0x6644b382870572)) (q (w 0x1e4a010c0210c26 0x294c21c40598052 0xa5a02ec2c9059e 0x142048c2cf0592) (w 0x158c21640958132 0x11944a984b88137 0x2e64c480048157 0x12062c2fb0009))) (q (q (w 0x158c00240db8c1a 0x37e2fc856081bb 0x12073c6130009 0x123c00240f18c32) (w 0x44e24a800481ef 0x1208ac3030009 0x28440024117860a 0x4be53680048233)) (q (w 0x12099c9c70009 0x1f3c002414d84ee 0x5463fb8004829f 0x120a9c5330009) (w 0x2c5c0024155905a 0x5f658f800482c7 0x120cbc5f9158d 0x244400241ad940a)))) (q (q (q (w 0x7165e680048387 0x120e8ccab0009 0xafc00241d799da 0x85653280048407) (w 0x12113ccbd0009 0x17e42164241985a 0x91e13580048487 0x1312126c6810009)) (q (w 0x4fc002426b8bf2 0x18e0318004827f 0x12137c4cf0009 0x27ec00242778cea) (w 0x9fe383800484fb 0x12143c9f90009 0x124c002429b932a 0xa862fc85a8853b))) (q (q (w 0x1215cc3130009 0x8dc0024017802e 0x6660cc8004846f 0x120cdc19b0009) (w 0x25dc00242bf863a 0xbb6564800485b7 0x12144c2890009 0xbd400242ef85fe)) (q (w 0x5e60bc800485eb 0x1210cc2190009 0x13cc00242f987de 0xbfe1de800485f7) (w 0x12024c5f90091 0x307c00240998132 0xc1668680048607 0x12015c5f90055))))) (q (q (q (q (w 0x25400240218042 0x31242b8857e800b 0x174460740958e9e 0xc1e10986470c8a) (w 0x35e06b816d0309 0x3214014c1c70051 0x284154416d971a 0x289a0c2c21f059e)) (q (w 0x13ba184c9a109c2 0xc361a28837067e 0xa240e282830c7d 0x17da189c5d30422) (w 0x347218cc59b08fa 0x174c108831915ae 0xc7658389fe8633 0x12d2190c6290209))) (q (q (w 0x165414d43298c4e 0xdbe1a28b8686b3 0x78a1bac3f11685 0x11c0d741e38316) (w 0xe160e3853886f3 0x1641c28c2510ad 0x327c15b8b28870b 0x54c18e83c2877b)) (q (w 0x54e06e85310b8a 0x7a451080df07cd 0x96c06f41e98b1e 0xc7615482a50b82) (w 0x30740f486e90459 0x89418e8b7a83d3 0x151c3148050878f 0x2cbc13280de8793)))) (q (q (q (w 0x2f5a1ecc23f08ae 0x1f8401b85b10bd2 0x83c015817b1a06 0x37c4e28181062e) (w 0x27140ab8ba504ca 0x150c2a485470686 0xd6c4d3402b80ce 0x19c0ce819f12da)) (q (w 0x25841418094806f 0xf641b28363044a 0xde01b802b00ce 0x95c6248bd113e9) (w 0x19c1ec802b006e 0x32a015c5490a8e 0x37c296825f182a 0x150c08083510dd2))) (q (q (w 0x1e6201bc5490a8e 0xf2401580cb8c52 0x2e7a015c11f0a8e 0x2a4052829f03e2) (w 0x2f42052c5490a8e 0x2a462c419d8ade 0x13fc2cf83c28153 0xcec19881e8833f)) (q (w 0xa7e0ce83c683d3 0x301418888e70655 0x16a1a8c22512c2 0x37c2d783d90722) (w 0xc742e0835116f6 0x67411289610552 0xc7602385470a92 0xc6c14f8913104d)))))))) (q (q (q (q (q (q (w 0x224c66185870c72 0x21dc3ba833b03d2 0x225c081882686b7 0x1b444db835b063a) (w 0x11942ad87250e3e 0x1e643ba88770a56 0x18a43dd88891116 0x15242a385430062)) (q (w 0xc76023802b11c2 0x113a1adc3d9053d 0x23a444986f7082e 0xad4081889703d2) (w 0x11941ad8827010a 0x1443ba88770c42 0x150c444888b0f32 0xac47085490a8e))) (q (q (w 0x40e0238031063a 0x15242a38351053d 0x40e314810283d3 0xaa413280df0b81) (w 0x288430f429f854a 0xee40cf431d88ba 0x7a20cfc9b51442 0x105c46841e98676)) (q (w 0x22243ba8877010a 0x262c3148893104e 0x23842a1855d0e32 0x7a449b831d09ba) (w 0x40c0158503033e 0xc42a38549033a 0xae2a38c37008e 0x144121803705cd)))) (q (q (q (w 0x11c14782eb0a8e 0x8b2042c6290056 0xb441658a670636 0x2d3c1ff80a48207) (w 0x14411280ff1386 0x6542a38549033a 0xac02380c7010a 0x25e447340c78c52)) (q (w 0x312c5d2831712da 0xb2c31480511982 0x2140ca80c705a2 0xac2a38549033a) (w 0x1ec1db823a8057 0xaa416f83fb0876 0xcc4116407b87fa 0x21622e82d50202))) (q (q (w 0x7340ab81370469 0x144292852b03a6 0x4de2a38d10818f 0xdc0638ccd1125) (w 0x14443b81370412 0x90c444888b020a 0x1524023802b0062 0x321201bc5430a8e)) (q (w 0x31940f540c78662 0x4de0ce833b0662 0x4da01bc629006d 0x8942a385490542) (w 0x30c41fc41578056 0x55c4ad80df04ce 0xa8459282ab052e 0x67411280a1030a))))) (q (q (q (q (w 0xae01585470a92 0xae01580370329 0x240201bc5370721 0x15fc3d08217038e) (w 0xab431288bf067a 0xe0c459824f183a 0x2e342b8856f032a 0x229c1088213041a)) (q (w 0x2d2444740a1869a 0x307416b84810c52 0xefc1dd80a10bda 0x25ba050c5730ae2) (w 0x286050815786ce 0x14dc0aa854507c1 0x284320896f0722 0x15d42b78213069a))) (q (q (w 0x2862b983c10422 0x5562ba856f0359 0x554314853f111d 0x25bc1c089670a7a) (w 0xf041df80a1108a 0x15bc191857e8143 0x259a0aac2db0ae2 0x844109896f006e)) (q (w 0x15c42b7893c806f 0x126c37a8bc4830b 0x21fc10b83c508c6 0x22745a4857f0afa) (w 0x8345c685710ade 0x22dc45382110426 0x223c0ca824f0142 0x30ac45980370c52)))) (q (q (q (w 0x8442b9856f030a 0x17c201bc155108a 0x55c64f41558a8e 0x13741ee87250da2) (w 0x20bc43f81551952 0x189431488bf111e 0x15c42ba856f035a 0x8345c68037114e)) (q (w 0x28445b82110426 0xde0238185032a 0x88a050c8e510c5 0xdc1e141558a4a) (w 0x61601b853482af 0x42009c0370025 0xdc0064011806e 0x67601b8ad0801b))) (q (q (w 0x13f20cfc037149d 0xdc27d41ad806e 0x7a601b8ad6839b 0x2dea0f5c0370e9d) (w 0xdc625420d806e 0x84e01b8c528423 0x11d211ac0370bf9 0xdc0ea4297806e)) (q (w 0xa8601b89f483ab 0x932165c0371969 0xdc12e424d806e 0xb5601b89c284bb) (w 0x7ba087c037021d 0xdc56741ef806e 0x5ce01b817285b7 0x9fa027c037009d)))))) (q (q (q (q (w 0xdc07f427f806e 0xb7e01b847281ff 0x10a2173c03708f1 0xdc11b42eb806e) (w 0x86e01b821a846f 0xbd218ec0370c29 0xdc11542f5806e 0xd3601b835c8457)) (q (w 0x242116c0370459 0xdc1864091806e 0xd4601b849c861b 0x40a0a9c03702a5) (w 0xdc0424103806e 0x68c06188e0806f 0x1ac4495839d00fa 0x22ac39c82b70da2))) (q (q (w 0xa142e9828b0d6e 0x26946328857032a 0x55c2af83f1008e 0x12c40d681cd050e) (w 0x22a40738639033a 0x75c0e2843d0b7a 0xdb41de8194810b 0xcf442b83851822)) (q (w 0x1efc2de8843008e 0x7a40ab814f0af2 0x163c2ca88ab00be 0x10f442180850b0e) (w 0xdba02fc1d7038a 0x213a042c131067e 0x93c41d88cf0eaa 0x64409a85ad0492)))) (q (w 0x23cc4f1865d0d92 0xea41d286ab0d5e 0x189419d88748263 0xd94589837f03d6) (w 0x53e079819b06c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,524334),(2,1017933376915390550),(3,29233222134314316329596799642261265991261227237386),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,477896845173195353846318374943),(11,8670951612623363326066),(14,6161505280986202767374),(15,68623728024447678939348061541171216418),(16,1121520565855092850),(19,4746623651378383267495544386707503),(20,83569393803297),(21,1302643),(22,117661637238919),(23,1116995523670302840),(24,1572928),(25,16711803015),(26,9150512881256066441231),(27,616558824696284006235738153041),(28,16443154546),(30,1121528814138425517),(31,435807790716356108556700885127),(32,117269494288334069109948482),(35,193),(36,837765748025778291),(37,1622185),(38,279805884528870633537433624608),(39,4482848325663525781442146834940040),(40,14362820694),(41,96768768565387),(43,6510084143),(44,105563317084184),(45,1117022462577901683),(46,475423383278404302773246763041),(47,75264266329125247538577504),(48,136903291977842),(49,103366643507314),(50,1058459724436316316),(51,1425561),(52,13024423736520999788618),(53,12765556771658043711519),(56,53199119357152700186869899),(59,923333041904107668),(60,74962034730097053971595398),(61,3570137420037231962274057799450762),(64,34155733468823776454246414),(66,7121231429258632699934),(72,810745251450986638),(73,15906234541),(74,810746350761476262),(76,1017933376915988594),(77,136355214287062),(79,1085470326278955143),(80,5801383230797404846343258486087702),(82,797233351983513743),(84,96218677239943),(85,29319845682366284872990737),(90,10268639328),(92,129758144053362),(93,5801363423756554793225886947270721),(94,8855364983772758269967),(95,810742502201671758),(96,10551893411576533925905),(98,12148170866),(99,136900741759072),(100,1085496718383227025),(101,117657945661464),(103,264948790484262719457119920175),(104,1117024664151253127),(105,842266599142613106),(106,6040436766),(107,4462669911486872350414054800588938),(109,134154512908402),(110,15772442738),(111,15705333875),(114,131953946124400),(115,16712114290),(116,7932901688647523549322),(118,8117382631936224346265),(120,16443416690),(123,120410819158130),(126,842268249483878547),(127,842272098110136459),(128,136905372598445),(129,1121528812863365295),(130,14362001441),(133,132505111232681),(135,842272097640358027),(137,120410684416114),(138,12550824050),(139,12013690994),(140,124258908332146),(144,1072082975572320985181528924174),(148,15168225455),(149,1099008615904665773),(150,29319845736439718850330655),(151,136905037152370),(152,750225819909249558652603588622),(153,102815478497394),(155,136903560642732),(156,13758734493),(159,124259511984242),(161,8855301932278463569979),(166,124259244089458),(167,842266599141957655),(168,124259109585010),(169,132506923524210),(170,136903694106717),(171,14228750536),(172,56826413324833400558870668),(173,8855279414832968810608),(174,524335),(176,8892389107102005977257),(177,124259378307186),(179,71031771442257196513116298),(180,132506990690473),(181,136905372663886),(182,7084360466806670032929),(183,14362550368),(184,52896038924129104346480666),(185,842267699728154774),(186,113255738163278),(187,136354073329754),(188,120958427046002),(189,1802421),(190,129207180632178),(192,963883582505574547),(193,1080966725510234145),(194,14832853192),(195,14508844018487257410486286),(196,136355549823111),(202,1425454),(203,837760800223543411),(204,134155587002482),(205,102814673191026),(206,136903762043084),(207,9187559541275551695048),(210,86447346525261846580297759),(211,708163967980821409511898349582),(212,105563720744993),(213,869289846442795041),(214,14832836817),(215,105563720712225),(221,71032730812578761276776616),(222,132502762274846),(223,15570878510),(225,103366643761266),(226,136905036890226),(228,10671013966),(230,136903761952921),(231,810742502202146832),(232,134154512982130),(233,117658214096924),(234,1085496716772671633),(235,136903963148402),(236,1080982118203474032),(237,12322825909438941618190),(239,34155733486843122430631968),(240,34155733468823776118824992),(241,85772107784223),(242,1630431714076123171),(243,1761394),(244,14832697501),(245,98968060395688),(246,94018043199622),(247,6899893022765065953295),(248,124804368777350),(257,15772065906),(258,1058470170803470504),(259,95117554827398),(262,810744701695393960),(264,102816351092904),(265,842266600082219162),(266,136904365744242),(268,71032435610616092408742002),(269,8633913994994620162220),(270,96218610016391),(273,136903963377778),(275,1121525511576952946),(277,1085495068377948360),(278,1121528810447405224),(279,94568604172318),(281,871582330290318916059782643791),(282,842272097908883606),(283,604181540218852525506794217586),(284,130304208887976),(285,109962371203209),(286,1022611016632481673851699683375),(288,1121526064285630578),(289,16644751475),(291,8670933598224786702450),(293,995415378242396303),(294,810742502202269810),(297,1058456975657246874),(298,10994736881380184383498),(302,102815612747915),(309,136353267212366),(310,1053937981860438154),(311,846779544820039794),(313,111225344855148633803726895),(315,1121525511442636914),(316,13578425000094364835885),(318,102815746965618),(319,8043744285425212391538),(323,9187496482084272898162),(324,136903963025522),(326,1080962878159519856),(328,1059696320886729280101571313679),(331,103916399558810),(333,136904768684146),(334,9187564037178060767346),(335,64685132250210928268984435),(336,98967590625448),(337,136129065463146919049809389030130734678022),(345,57491443542417847953778846112267059206),(348,1017931176080744562),(351,120410818887794),(357,842272098311536779),(358,1657386792527667271),(362,842272098110193806),(364,136355549724784),(365,132505379938449),(367,6973711529761297465501),(368,19646778751849431402987537),(370,1085495065290580110),(371,869298094256513184),(372,8855139800492855271457),(373,98967926169768),(374,1121520566325100658),(375,136899600736370),(378,1121495274805854322),(380,8633923006042031358066),(381,117110606110834),(383,8338910223695376171122),(385,91270136619122),(386,8670933598224585375858),(387,1085488469898657973),(388,240186664709775253519741476889),(390,539800194699025152093338149009),(393,1121528813064659058),(394,1116991675581137046),(396,1121528809977520273),(398,98967590600871),(399,136353804828750),(400,14362239009),(404,1116998271308062753),(406,579424551788798115483334361226),(409,129756399468732),(410,8892389109301029232813),(411,3579082724898160984081),(420,810742502202245148),(422,8892389113699881304244),(423,240188176272914189469111025689),(424,64987289796530653948436616),(426,27506087995559712257204238),(428,136903694819442),(441,132503701987502),(442,14564270246),(443,4746623651377128618673754375143438),(444,10604445729),(450,105563586494497),(451,510065452324945934145810718752),(452,124807254859944),(453,986391134678147211),(458,109411771653779054783848495),(459,71032435610629286414073994),(463,1099003118413635752),(469,134156593365165),(471,711654513232322590),(474,7896048723000072126550),(485,4169432579004432769056),(486,1468220762355195910),(487,8855419042361449373723),(488,96218407903247),(490,10603724830),(492,102816082632819),(494,12987016787981637378080),(497,792726998207422479),(500,16643940448),(501,1022419931697111210),(505,15168250022),(506,74962256271193566772322470),(508,12148138134),(510,96768768483463),(513,1058464122482827421),(518,12765583798203610259485),(519,12175328513094859710474),(526,8670951612624034693288),(527,62870636662092568835793031),(533,32947139713123221101887532),(535,7564079388915934544008),(537,129207784546474),(538,27808651527870649867649038),(543,120958829871277),(553,66498004475292510776819745),(566,136905372336301),(571,132504641470609),(578,864778000343506977),(584,136349106462736),(592,199027308986435),(593,1117010367413059752),(594,8043708259925788049435),(596,981904030141407378),(603,279803768576604378913216659487),(605,8043618172539943247899),(609,594245071879327059109264850984),(616,7600923335263932358715),(619,136355549823142),(625,1058470171138973835),(626,94904624852840169098043423),(628,58035339135439730027274273),(634,6530656366031048024096),(635,827016490425324027076103684110),(636,124259243778183),(642,279803768576604364068803043350),(643,927828391099752463),(653,3579078226246335963158),(654,9150639005139001606187),(655,102816283877533),(663,12322780866295170981919),(669,7600900817820719300686),(690,981883686357368922),(691,2914887322415409610766),(692,8633913992795529773222),(708,136905372664021),(709,117660630016064),(710,1621361843598065704),(712,123314123386405014953541657),(718,1080981568514555993),(719,136905372573872),(722,463043377573595008880301309966),(725,8892389113700082729166),(735,29319845682389375690997777),(737,846779546028187787),(741,104576031436796394391986205),(743,1058458625931436205),(746,1121528810917175450),(750,1837515931799576582),(752,1017926776624701574),(773,11812593806),(779,1099008064873668765),(783,131955220938833),(793,16376365229),(797,58034933307062961994530849),(805,14351864145614343323654),(806,8633913992245169733770),(811,15089733908562725388294),(812,15089887040847405711394),(813,6125797787819870336855373083172906),(814,3514655),(815,3547451),(819,3350797),(820,130304678666394),(822,3481873),(829,3449113),(830,3547417),(835,3023135),(839,16644751456),(840,3547423),(843,14499591248083033849922),(845,846779546028318854),(849,3186987),(851,3350827),(852,16375980203),(854,3481903),(856,3547439),(857,3350833),(860,3383611),(861,3416379),(862,3579078221848289452046),(863,711654512695975969),(864,129207784136843),(866,3350845),(867,80273610948675),(872,3547457),(873,3187015),(876,8855419025868774957083),(878,14942313105852063088706),(879,15052993570294320398402),(880,3318091),(882,80273610948709),(884,136905372442797),(886,58034269170230913495998497),(889,3481935),(893,8080520683831147511976),(895,136349643333656),(900,2842945),(904,3514715),(906,4464548965583463874585),(913,1080944184179867760),(916,15570878633),(917,105563720646689),(920,117658348314654),(929,1053959970750283865),(930,1116972981198831736),(934,3579064710499651502097),(936,1441187618846146589),(943,3383659),(946,8892127875780407705616),(1008,121510666248348),(1009,8855364983771751915550),(1014,12986944727088460570656),(1015,1058442681200779430),(1023,963869287847886934),(1025,292759816382890001),(1026,86871888756769),(1027,80273610948704),(1030,1414228693312036890),(1036,1441205211435073561),(1112,3894655970672827581642032573849633),(1127,106115422830746),(1128,12322861933837510909966),(1129,12322934001327489499206),(1130,100954456603859264345817158),(1132,3383583),(1139,94018915721354),(1140,238048629882912),(1141,157784281055264),(1145,3383599),(1146,12986944725439260139551),(1147,8043483056850581823504),(1151,11946762390),(1156,1058448728514674830),(1159,103366643761179),(1161,1441214007527989280),(1162,8855419025868775497821),(1163,842269349196734606),(1167,14315123807345938333762),(1170,10551947470165694996494),(1172,136903963148469),(1173,11142315338119512449038),(1176,226503757791264),(1182,15571108015),(1185,19647258394216945615552526),(1187,136353804386328),(1188,963850593868234838),(1189,3514721),(1191,3579082725450198679584),(1192,102816350814342),(1194,3383643),(1197,1117024664151253160),(1200,11812593834),(1206,11946811542),(1208,136353804664890),(1209,136353804435486),(1221,3383631),(1222,29319698112943136232964110),(1224,3416411),(1229,132504909906065),(1230,132504440135849),(1232,86441406191725022686732313),(1234,15570878639),(1235,11745443982),(1237,2398292919958622093326),(1239,981870487116439579),(1243,3481969),(1244,12987052816778589241376),(1245,96218610016398),(1256,864778000075071521),(1261,842257801975742525),(1264,11745435790),(1265,3416427),(1273,7084401006900703273116),(1275,136352328163480),(1281,118210050703507),(1283,842259452316958854),(1284,136905573990569),(1293,29319808824921777947009053),(1295,1085496716772614289),(1296,136905372598448),(1300,29319698112917294823981070),(1301,129757137477805),(1303,240188176272918688670088126495),(1308,29319698112943136233275424),(1309,102815746965565),(1310,29319698112917294823981078),(1311,13577312604388730871887),(1312,16175087785),(1313,136353804386393),(1314,132502896591017),(1326,96218407903275),(1328,235299850911776),(1331,136905574195416),(1332,136904365957321),(1340,1508759207657734176),(1349,10551893412126692425745),(1350,24181431293125797785845774),(1357,15167463495),(1360,1288114707726852110),(1362,27808651527870649867649046),(1363,157784281153568),(1364,129205167038618),(1366,12765561280206010277919),(1376,132506923532469),(1386,1630397080533745738),(1395,136904366022857),(1398,132506319511753),(1400,175933739245600),(1403,122407096840658888262115334),(1405,1441187618846318624),(1408,102815478497427),(1409,122105197422654854925770786),(1413,102816485187738),(1414,15168364679),(1415,129757137445021),(1416,129207381631133),(1417,102816485294234),(1426,1085463728604979342),(1429,29319845736440270149992480),(1430,8670987648019868237962),(1432,103366643761299),(1433,10551947455322220896270),(1435,941365585442832528),(1440,8892312527214696603738),(1448,136905372745894),(1454,4178636939804741314811721683304474),(1458,34155733468823776722681870),(1470,15839232093),(1473,846779546095444141),(1475,810742502202261534),(1481,97868280176775),(1483,8892118868581690892434),(1485,102816283992218),(1487,1017931177355690118),(1493,995415378779332754),(1495,6862977020473640075402),(1498,129207784300717),(1506,12322906976431257542726),(1507,12322906976431257542670),(1511,15167963241),(1522,130303873360038),(1524,12987016787981905813536),(1526,128655344132265),(1527,16711909557),(1528,12765628834750780792858),(1532,136905372827824),(1535,1053925882802675799),(1536,136904365695145),(1538,96768768655499),(1562,1116991675178483832),(1563,14362239072),(1564,13355924648408021327914),(1572,124806650757288),(1575,1012654900665982928595003260938),(1584,136905372655767),(1586,16711966892),(1589,810742502202212376),(1592,846779546028318867),(1602,98967590600800),(1606,12766061180315008196639),(1613,132505916629165),(1624,1085487919270305947),(1629,212947450041573385342862573574),(1638,34155733486838174628306976),(1646,12765583798204147130397),(1647,136905372819632),(1649,11584825526706189361181),(1655,1589806405744066577),(1663,132506990485670),(1664,1360184397399375886),(1665,1933493),(1666,122406174417886809864421391),(1672,136903560364118),(1673,1062978718233125037),(1678,132505916514461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2081626 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c0a78a3b1285 0x1504434414f919e 0x21941d383a50a2e 0x64434489910ace) (w 0x24ac41d814f026a 0x4c609882950492 0x1aa0a7c1b710d5 0x1f5a035c3a7074a)) (q (w 0x21aa0a7c84f029e 0x29e2145c6f311a6 0x1edc46984630382 0xe8c292853710d6) (w 0x150443241c1874a 0x16f40e0812e86b7 0x11c42783a90b4e 0x21ac46986f113c6))) (q (q (w 0xbb2097c3a3074a 0x8a41f9815701ee 0x814209841b0d8e 0x37409f833b042a) (w 0x21d41ad812f10de 0x79c43888670c4e 0x4be2e48d1281ef 0x79c2a08313026d)) (q (w 0x189c43340f781ee 0x21d2176c1e70383 0xa6a07bc2ed01ee 0x31240a643138b1e) (w 0x1edc0bc8d1d04fe 0x3dc43485250a56 0x79c26f8866829b 0x14444aa87190aaa)))) (q (q (q (w 0x21a41d383a5029a 0x93c41d414d81ee 0x924522827d1046 0x278c28b85ad026a) (w 0xe8c5e286f11322 0x21a41d383a9074a 0xbb443a435b81ee 0x702189c31305db)) (q (w 0xd6c2c1886507ae 0x53443785930442 0x21ac22e831302fa 0x5340f384fe829b) (w 0x53618983f710ea 0xa741448c6502c5 0xc4c0d683f7029a 0x40411f82f4829b))) (q (q (w 0x53417683311442 0x138419e8794829b 0xa42708a3882c7 0xe941d1886b08c6) (w 0x5344388047109e 0x219c19e80298f2a 0x14941cf417d83ce 0x39c0b18b2b0676)) (q (w 0x219c43483a7074a 0x6dc07b81e70132 0x213c43285490fae 0xbb40be886b008e) (w 0x9fc22a8bae82c7 0x4a410a820509c6 0x5f611280dd044e 0x1f43eb814f06a9))))) (q (q (q (q (w 0xe94363864d0606 0x3dc4348047074e 0x53e01981631076 0x29c4d382590021) (w 0x89419d8215029e 0x269c12c8c64829f 0x6cc3b841c1814e 0x1f405187d706aa)) (q (w 0x704363864d0606 0xe94112817d029e 0x21a4023884f074e 0xcc0b1883b01ee) (w 0x1ac2a487d68147 0x93c2d687370e22 0x58c41d83a9074a 0x5420a7c0f710d2))) (q (q (w 0x10443638157022e 0x29a419d82050832 0x53c43780dd042a 0x21d401980a31046) (w 0x79c43288670c4e 0x1ac145870e8147 0x3dc43483a50746 0x21c405181631076)) (q (w 0x4340d0414f829a 0x151c43380290396 0x145c66e81350f6e 0x21ac46986f11322) (w 0x20ec1d383a50746 0x28c07b886902c6 0x53c3eb814d10e2 0xce4144827e821b)))) (q (q (q (w 0x189c0e580ed10ea 0x144429288670052 0x1edc03587d7026a 0x20ec1d385170282) (w 0x264407b886902c6 0x43403e844d0de2 0x151c1d283a30146 0x1bc44c8806b0fae)) (q (w 0x28c086807d089a 0x3dc43481631076 0x219a014c3a50746 0xa42a3806b8c52) (w 0x3b61b68ce28147 0xa4035c54500d5 0xadc66f887081ef 0x1bdc43a88e9055a))) (q (q (w 0xe941d1852f0c4a 0x28c3eb81b70052 0x4364358047109e 0xa4086806b10c9) (w 0x6dc15b813080d7 0x11c42780a30fae 0x34045fc410d90d6 0x12845a885bd042e)) (q (w 0x21d435889e310e2 0x189437b86f1021a 0x3dc432852f011e 0xe8c035886f01be) (w 0x28c3eb8029074a 0x16b452e85e480d7 0x1bc44c589e30e82 0x21c443288d308c6)))))) (q (q (q (q (q (w 0x21d44338b5107ae 0xe941d186250c52 0x4a4112886b0752 0x168c06f893d0b0e) (w 0x3de03588230052 0x1a441ce83d10325 0x2c943b8410d8da2 0x234c041807d10e2)) (q (w 0x219c2a28865089a 0xe941d186f70c52 0x28c3eb886b0052 0x4c60358823044a) (w 0x1f40a0caf10551 0x1b4442787d7036e 0x1ac41182250262 0x53602380a310d6))) (q (q (w 0xe740f582ad0fdd 0x3cc4b683110676 0x189443a814d0326 0x28c3eb81b70052) (w 0x8944358047109e 0x3dc437806b1046 0xa609886910da2 0x1ae04481490321)) (q (w 0x28e01480f5189d 0x1f41f18b130121 0x4c616d85f281ef 0x8c1f280551975) (w 0x14140408a29019a 0xa4231808f096e 0x15619d800c8047 0x63a040c1e70a95)))) (q (q (q (w 0x23ac0c840cd954e 0x53e0728848829b 0xa9403e82ad0299 0xa3c00182651212) (w 0x18943f54003844a 0x58e0dc875082a3 0x157c06e823d0e31 0x14942de82870466)) (q (w 0xb640eb81c505f6 0xe4c44981430c52 0x7120a1c3670a12 0x70c06e826d0502) (w 0x18a416c80630132 0x21241b385091126 0x22ac2ce828f0286 0x5ec0718baa80c7))) (q (q (w 0x31601c80c501b6 0x152071c5ab1581 0x14fc0b740558662 0x1c644dc81a48287) (w 0x76c37b898b0d22 0xd409d84650e9a 0x21343f587cb0f0a 0x201429f80510a82)) (q (w 0x14431381430a86 0x14fc2a0831f0a7e 0x13842ae4035867a 0x50e5f7822c8277) (w 0x5be0808a2105c6 0x3dc48b89bb0541 0x3de03e808f032a 0x10ba071c0e30699))))) (q (q (q (q (w 0x2bc30f80fd03ba 0x101420a898d0e46 0x8ec110831d0b9e 0x134c31b85830662) (w 0x22ac441818309ba 0x65405e8067008e 0xedc2a3854501ca 0x173c20a8722815f)) (q (w 0xcec2bd81731602 0x2be21980af09b6 0x1c8c19d83310025 0x2cb2072c25f04d2) (w 0x3f60078b010af6 0xf4c31c861d02ad 0x9720b9c19d0aee 0x1c8c0b986c10676))) (q (q (w 0x2bc0ce84db01fa 0x2be29f854501ca 0xcac04a859502cd 0x46c19d83310b06) (w 0x242a383db0452 0xcec14b40958016 0xcc416540fd86c6 0x2bc0ec83250676)) (q (w 0x56c48a84350906 0x22ac07280fd026a 0x14fc04a80bd1142 0x2560ca87e70a8a) (w 0x2be4418bc71181 0x156205ec2250605 0x7a2072c91505d2 0x195a027c04f008a)))) (q (q (q (w 0xa436e40fd8052 0x56e014891e8237 0x1a5a0b3c0290dbd 0xa432541738052) (w 0x60e0148af682fb 0x10aa0d0c0291a09 0xa42c841a58052 0x1e01480068367)) (q (w 0x10200fc029003d 0xa415140418052 0x6de1da80508053 0x12ea0dcc1e70571) (w 0x11c01841c18316 0x72e0f183ae838b 0xc22055c1b50155 0x79c12341b18362))) (q (q (w 0x156c29481b2836b 0x239c4b641d791ea 0x5320ecc3eb04c6 0xbac0f78283121e) (w 0x21dc1ec833100aa 0x18a43988243020a 0x416114829f055a 0x11c20edc09d1649)) (q (w 0x5f437c807f0112 0x149c294804102e6 0x27604e88b080ff 0x30c20f806f0dd9) (w 0x27424289d10346 0x3124102409d8e56 0x78e4d580308187 0x1f6423287650fc5))))))) (q (q (q (q (q (q (w 0x816312822e83cf 0x14fc2a385450102 0x1b441ce81c4842b 0x8540f3855b0e4a) (w 0xab42a387df0a8a 0xa0c1428b7c83cf 0x8be11f8b86844f 0x151c1174233871a)) (q (w 0x8bc4948150845f 0x14ac3d582270466 0x151404087df0fba 0x151c29f81e70a4a) (w 0x2df41c787aa82a3 0x178c5f485bd0a56 0x1b3436789b71296 0x67a0f3c7df0fba))) (q (q (w 0xe72113c0df15ce 0x6f43f387e303ce 0x15143ec853f042a 0x151c1ea85470fbe) (w 0x37c31a857e83cf 0xcc45c3825b0d52 0x1fac4b082250676 0x1f9c15b81950c4a)) (q (w 0x5440f383d50102 0x5462a285470a7e 0x54404081bd0409 0x5462a285470a7e) (w 0x894133831101d1 0x67453341e792c2 0x81618d819d8b3e 0x85613d828306c5)))) (q (q (q (w 0x8be11285e107f1 0x95c131821101d1 0xc1a074c961044a 0x27ca108c38d03d2) (w 0x185c321896106fe 0x8945f280470d52 0x2fc11dc6350467 0x2b9c600893d045e)) (q (w 0x9ac25e80df09f2 0x151c29f85450102 0x300411781ba847b 0x6ee29f854509f2) (w 0x25842dc824b1455 0x96c5f2822f934e 0x319411285450a7e 0x204135823d0376))) (q (q (w 0x6ee2a285470a7e 0x1dc4408249072d 0x3642728357017e 0xbc4188800f01c2) (w 0x20f40ba832b032e 0x16e42928c8c80ef 0xcc418e85cd1622 0xa4c124824f1102)) (q (w 0x1ae44aa8077042e 0xcec1ce86c911e6 0x21f426883691606 0x15c023826b0ff2) (w 0x12f40ba883d094a 0x151c29f808102a2 0x151443d81bb032a 0x2ab4235804081b3))))) (q (q (q (q (w 0xd4c08085ff1106 0x1b2419886b9063a 0x1174135887d0736 0x288444140e18442) (w 0x20320cbc2ad056e 0x384364832b0d72 0x75c22e81970736 0x36453087111296)) (q (w 0x3d405181a102fa 0x9ac3fc887d01e6 0x1e5c41e84a500ae 0x20425e817500ce) (w 0x151443d85470a7e 0x6540a880870116 0x244c44140e18376 0x1a2435d807718c2))) (q (q (w 0x11c26888d90d92 0x63c32e82910676 0x1294135805701c2 0x21ec0dd8195107a) (w 0x15140408151097a 0x103a03bc5470a7e 0x2ab428b84e50a52 0x1b840d0848905e6)) (q (w 0xa4403b832701b2 0x1a2432e86bb1322 0x1fe404380e1031e 0x5d441e84a500ae) (w 0x14fc0408151097a 0x21ec0dd81950a8e 0x11740eb40778a8a 0xac415781970cb2)))) (q (q (q (w 0xe7406cc7f910fa 0x2364364871915f6 0x9ac02b8077124a 0x151c29f8081107a) (w 0x21ec25e817502a2 0x6ec0338797032a 0xe7402b40778a8a 0x151443d81bb032a)) (q (w 0x84c1ed853a81c3 0xcec11c87b909b6 0x67435e84ad0966 0xb6c630820517f2) (w 0x65c3b9888308ba 0x5d415682b5056e 0x151443d8057097a 0x92419d8212832f))) (q (q (w 0x6440d38295026a 0x38436488d911e6 0x5d40a88547032e 0x6ec0ca8545097a) (w 0x100c06f40e180ee 0x14ec19183db0b0a 0x14fc040821306be 0x2fc2a2837d0a8e)) (q (w 0x65e25e83310676 0x161450183db03d9 0x97c14980df042e 0x20408781970492) (w 0x6542a3853f0a8a 0xcc419d80bf11e6 0x108c014419d897a 0x15642ad8515031e)))))) (q (q (q (q (q (w 0x255446c852b027a 0x686367894b0d92 0x2fe419d8239032d 0xadc06c88830616) (w 0x6843dc819d055a 0x5d436486cf1296 0x1e5c3fc887d097a 0x21ec02b807700ce)) (q (w 0x384043808b0a8a 0x1de0dd819502a2 0x2fc156846d1105 0xcec198839d1226) (w 0x65402b84bd00ee 0x9ac2a2887b0376 0x15142a3853f0102 0x1de0a2817c80af))) (q (q (w 0x2b0410880df15d9 0x151c29f85450102 0x30d4171810a817f 0x1f2c68e80bf01b3) (w 0x1514040862502de 0x89a070c5470a7e 0x15140408b110272 0xa320b7c5470a7e)) (q (w 0x3940b7833b02f6 0x151404086251192 0x8b2072c5470a7e 0x23dc68e833b017e) (w 0x14ac07280e10922 0x20408f85590a4a 0x2fe2a3853f0a8a 0x404198823f0459)))) (q (q (q (w 0x1fc15940e59442 0x6440c7808d01ea 0x149429580e080ff 0x3d604682b281c3) (w 0x84a080c13d1666 0x4d442685fb15aa 0x10245f88a2f1656 0x189406f88c51482)) (q (w 0x52c585884c82fb 0x3d40c84197826a 0x3d40cb80d881eb 0x4043e5817d143e) (w 0x39440d878501c2 0x204312805702a2 0xc42a3853f0a8a 0x28c2ee40d9808e))) (q (q (w 0x2540c984f701f2 0xf3c0a78b0b01ee 0x1ac25e81350296 0x2324409815100ae) (w 0x14fc2a280810c4a 0x118403f40e18a8e 0x38607086d880ff 0x364409878100fe)) (q (w 0x1a444c589550ebe 0x118405f87250e32 0x14fc2a2808108ba 0x1fe02b81510a8e) (w 0x2c2c07b8095015d 0x4d40a583cf029e 0x54429f85470a8a 0x244154409580ae))))) (q (q (q (q (w 0x3cc0ca822507f2 0x28a40c7807d011e 0x2be2ae87250d22 0x1e0405780950db1) (w 0x189402b81511192 0x151c29f85450102 0x2562ae87191316 0x39416d84f10b11)) (q (w 0x30c2c98728817f 0xf1420288c504a6 0x3dc2258449178e 0x15c05f8197109a) (w 0x3660a8814b026a 0x2c2c19d85d50459 0x52c06c84910eda 0x2043128151026a))) (q (q (w 0x3662a3853f0a8a 0x163c19882e50459 0x6544f080af0922 0x364514807d011e) (w 0x1514040805702a2 0x1c644c585470a7e 0x19a45fc417d8aba 0xcc419d823505ba)) (q (w 0x4f40e087cb18c2 0x15c31280af026a 0x14fc2a2808102a2 0x4bc0ca41978a8e) (w 0x1dfc19d81cf166e 0x172c19883df011e 0x1d8c07281011666 0x65c248876711ee)))) (q (q (q (w 0x1a444aa809502fa 0x1fc2ae87250e32 0x151c29f85450102 0x2d7203fc05702a2) (w 0x11140ca800301da 0x1454047877f0bfe 0x2ccc2e580af0a26 0x1a44231852b027a)) (q (w 0x1c644aa87250cbe 0x2f1c3e2400387ba 0xcec15080f704be 0x7041b0836305ee) (w 0xe640578367026a 0x1b4423187cb0ec6 0xf7438c898b0e4a 0x43c11489da812b))) (q (q (w 0xcec2c283991616 0x3b606f88c5108e 0x2c2c129804b0469 0x16e412d8c648097) (w 0x196c2de81950b6a 0xf3413c8255059a 0xe64373872f0d4a 0x1fc442680a30306)) (q (w 0x10141e280ed0096 0x112c5e380f301f2 0x189425e819316ca 0x151c29f85450102) (w 0x1b4423180470062 0x26dc38c898b0d62 0x1c94348806b0e3e 0x52c09a805707ba)))))))) (q (q (q (q (q (q (q (w 0x894086404b82a2 0x12c047818d032a 0x11c0188151015e 0x15c1ee872508c6) (w 0xcec17580e8815f 0x23c5858363032a 0x4d40a5804b0eda 0x2bc1cc83670922)) (q (w 0x5443128003012a 0x14fc2a385450102 0x1c9436880470062 0xaa2001c05707ba) (w 0x278411289a705d6 0x23c079819507f2 0xc514818f00fa 0x1c94348846302a2))) (q (q (w 0xe03f805707ba 0xfe44d2858f0695 0xb0c0ca814f133a 0x3cc1e2839d056a) (w 0x1b444c580ab0896 0x52c39287190a1a 0x20c3a6855d131a 0x15c0a8800308ca)) (q (w 0xe0238031023e 0x12404f899d1891 0x301405683db09f2 0x53c11283f90552) (w 0xab415a80f3032a 0x1a4409080c1124a 0x151c29f85450102 0x20c05880470062)))) (q (q (q (w 0x1b2024c15100ae 0x19b405b80b30576 0x2a2c1e6868d0076 0x56c28686670da6) (w 0x1fb42ad81d70816 0x1bdc39288d10896 0xee23280830d7a 0xec09082c30091)) (q (w 0x54425e84650106 0x139c023803100ae 0xdc201dc00309d6 0x6cc01486c503ea) (w 0x56a024c0f90a52 0x11241e684070da6 0x156c38c898b0896 0xe741cc82bd0092))) (q (q (w 0x1ac492819301f2 0x13ac27386d10d22 0x28fa024c4630d7a 0xb0415e858d034a) (w 0x1cb40c888d91262 0x1fb42ad81730a1a 0x1c943a48449178e 0x13ac27380490dee)) (q (w 0x6942f1404988c6 0x23a437b8749178a 0x1794343818e8097 0x28c07e858d028a) (w 0xf3402581f303ee 0x6cc0b986d30e5a 0x13ac27385290082 0x124046808908c6))))) (q (q (q (q (w 0x182a025c463129e 0x23c0ca804b055a 0x126312804900fa 0x236436482250281) (w 0x2240ca8029031e 0x2a34294807d011e 0x12c0a480768097 0x13ac02086d3079a)) (q (w 0x96c0f380c28097 0x4a44b0824501be 0x14fc2a28081134a 0x2bec12a406d8a8e) (w 0x65415782991606 0x14340a682ad00da 0x2f1c1e28025080a 0x1bcc364844b0892))) (q (q (w 0x64c34688d90d5a 0x12c000808d01f2 0x54402b80470062 0x104351811b097a) (w 0xc27384eb0a52 0xcec18c81428003 0x204c3b387ad1036 0x1894292852b0002)) (q (w 0xc400180490076 0x2040a88057008e 0x12f42a3853f0a8a 0x14fc07087808003) (w 0x262c392869102a2 0x3241a440258e32 0x1f142c7833b0662 0x9406c87630f96)))) (q (q (q (w 0x189400f80f50202 0xc024803b09d6 0x54402b80470062 0x151c29f85450102) (w 0x262c3928691097a 0x42ad871912aa 0xcc4064822c803f 0x206c0f2858f0676)) (q (w 0x189400f88130ece 0xc400180490076 0x2040a88057008e 0x12f42a3853f0a8a) (w 0x42ad87190ebe 0x1ac051818e8003 0x171468181d4803f 0x18940728785118a))) (q (q (w 0x151c29f85450102 0x97c1ab8848804b 0x10742e685b90492 0x2324460833b0662) (w 0x14542ff8405004a 0x1aec4c8851317e2 0xec312801f0d12 0x153422f81b308ba)) (q (w 0x11c01880490002 0x54402b8003097a 0x151c29f85450102 0xe7414c82c4803f) (w 0x960fe81f904aa 0x92020c2d70f09 0x6c00c844d0812 0x9d41b8830f0246)))))) (q (q (q (q (q (w 0x1bcc364839d0732 0x1a3446c867b0d5a 0x3f404681930d16 0x5240a2813d0146) (w 0x12401d801f0296 0x2040a880470062 0x12f42a3853f0a8a 0x6cc36286b30d4e)) (q (w 0xc02b800108be 0x204c072881a8033 0x124000845d0032 0x12f402380310006) (w 0x204312805702a2 0x62a3853f0a8a 0x9cc27384eb0349 0x1c943a483dd0ab6))) (q (q (w 0xe23182b711d2 0xc0ca825b045d 0x6613885a30b9a 0x2b9c107823b1279) (w 0x112c54d85e48037 0xadc47486f70e92 0x37c00d8195011e 0x189445281510032)) (q (w 0x15140408001038a 0x15c231853f0a8e 0x6419885648033 0x189400088a50676) (w 0x14fc2a385450102 0x1ddc67781948033 0x6b45a081030ab6 0x174c3238bf90a4a)))) (q (q (q (w 0x117419885650dd2 0xcec00c88a101ca 0x40e28625114a 0x14fc2a385450102) (w 0x4400686e48003 0x22f2008c33b0026 0x20400086250662 0x4e2a3853f0a8a)) (q (w 0xccc156801d19fd 0x39437485d317f2 0x54404783870986 0xec42b6856b00ae) (w 0xeb410081fb03fe 0x4c00881c50766 0x2040008625117a 0x662a3853f0a8a))) (q (q (w 0x22d44b0846309e9 0x6c06f833504b6 0x15ac02b8019032a 0x22f40098011038a) (w 0x151404080010c4a 0x253a000c5470a7e 0x191c5fc8525055a 0x39437485d308ba)) (q (w 0xcec1988c6b038a 0x6fa008c33d0002 0x7a466683d30b2a 0x71402b816f0a4a) (w 0x1e9419d833118d6 0x4e19e80010022 0x1d84048807100f5 0x333419b807d032a))))) (q (q (q (q (w 0x1e1c295813d0d7a 0x1e94231801303ba 0x15c0a885470022 0x14fc3cd81c5008e) (w 0x419d833118d6 0xd9c02d4011867a 0x544426814b02e2 0x25b40f58093038a)) (q (w 0x19c08883f90672 0x15140408625114a 0xb52009c53f0a8e 0xfe43128013005e) (w 0x14fc2a28081044a 0x44403380110a8e 0x151404080110dfe 0x600085470a7e))) (q (q (w 0x73a008c10b0419 0x4600882d705a2 0x32143128331115d 0x1514040823f0592) (w 0x4e00085470a7e 0x321412d80df0035 0x22bc4b0833b0662 0x14fc2a280810c4a)) (q (w 0x53200cc0010a8e 0xab400987790106 0x11c42b814b0032 0x54402b88991086) (w 0x215a009c0010a7e 0x6542838047029a 0x2264421814b0026 0x151c29f854502a2)))) (q (q (q (w 0x3241bb40198002 0x163c22e833b018e 0xad4455877901ca 0x18944578019056e) (w 0x215c00981950a0e 0x204421814b008e 0x22640a885470a8a 0xdda009c53f0002)) (q (w 0x22ac072803d08ba 0x3a46428195056e 0x11c42b80130676 0x15140408625115e) (w 0x6600085470a7e 0x22ac00dc2b70329 0x64105820501d2 0x15140408625115e))) (q (q (w 0x215c009853f0a8e 0x1de200cc001008e 0xadc15a88ab017e 0x76000804710ae) (w 0xcec16f8b831909 0x26bc585801d032a 0x4d429f800102a2 0x84a00cc0130032)) (q (w 0xfa200ecc8504ae 0x151c2a280810032 0x2c3200cc0010a7e 0x43c12f880701be) (w 0x22bc19d8c850426 0x2042d286250602 0x11c42b85470a8a 0x40a889af1616))))))) (q (q (q (q (q (q (w 0x7e00981350a7e 0x65400e833b07d1 0x4d44d78b0b003e 0x151c29f85450102) (w 0x64000801302a2 0x215c0a88019029a 0x65200cc001008e 0x6403e808f0c16)) (q (w 0x53200cc05702a2 0x654283815d003e 0x40a885470a8a 0x23aa00ec019055a) (w 0x11c42b8019055a 0x2a8410a401f8002 0x8fc1988c8503de 0x4c02b8151044a))) (q (q (w 0x7c000801d0032 0x14fc2a2808107d2 0x2d2000c0010a8e 0x20400083790c4a) (w 0x4e2a285470a7e 0x6616482c70e55 0xcfc17e84e906c1 0x1d41a8400b8016)) (q (w 0x1cac02180eb02b2 0x2c17382a10352 0x68c2a38b3118e2 0x2e03380130002) (w 0x17410e803f0019 0x68c0d4872b0dda 0xcbc023801d80ce 0x2c00980010a8e)))) (q (q (q (w 0x6a418688048017 0x14fc2a3800b0b86 0x2e03380010346 0x6435f80150109) (w 0x68c1a283a105a6 0x1cac197805c802b 0x4c0008067002a 0x10c1a840198a8e)) (q (w 0x68c0398075041a 0x7400c872b0352 0x4c0338015065e 0x13a00fc5470002) (w 0x1cac07580190212 0x68c005801f01ae 0x6a4197801d0a7e 0x40098067002a))) (q (q (w 0x3bc0ab400b8a8e 0x5fc2298437008a 0x25c029809d0c76 0x64005800f00de) (w 0x151c00a81a90e56 0x19c00980010346 0x19c1c6805c8017 0x2c023872b0352)) (q (w 0x3e2a380010026 0x19c1c783390419 0x151c00080470352 0x2e0058317001e) (w 0x2c000854706f1 0xc6c18880da8003 0xaac11f82ea8017 0x19640b3400f8552))))) (q (q (q (q (w 0xb74171827e8027 0x18a407340158002 0x6600087991486 0x28245f7863318d5) (w 0x7e00080ca803b 0x8cc2ce83cb0329 0x28245338595006e 0x319419886390b0e)) (q (w 0x1e7400e801f0332 0x13740008a430032 0x1524023879300b2 0x11c02c812d0f12) (w 0x6400e85250f32 0x452184dd0f3a 0x8e40e140258f22 0x6641c486430662))) (q (q (w 0xec012879a8077 0x1374504801d003e 0x960008a430032 0x9401ec5950309) (w 0x137400c8639003a 0x14200cc0011486 0x19200ec0010d36 0x40288aa9036e)) (q (w 0xfe0878a06804b 0x6840c781d3026a 0x1b24043808b11b2 0x22343fe89131356) (w 0x65415b87311112 0x214c028837f003a 0xcc19887ff008e 0x10e000802b0a96)))) (q (q (q (w 0xa412880870529 0x23cc4a5855b08d2 0x3e448986c90d9e 0x1cc444687fd0086) (w 0xdfc00e8195056e 0x1674023885300a2 0x943a1844302d6 0x1ffc015854b0066)) (q (w 0x138426e8a430662 0x67a014c0010032 0xa429286470bae 0x5ac01280df14d2) (w 0xac2a584430066 0xcc43ff805106fe 0x1374521801909c2 0x6dc01f40258002))) (q (q (w 0x1752014c00100a2 0x59412e403f9962 0xf2c06f8bce8087 0x8a40ca80030b46) (w 0x11c4298037020a 0x1504284817504e2 0x252401f859d0a86 0xdfc37d83010086)) (q (w 0xcec01283310ffe 0x6427080511486 0xc840008c370002 0x39c01d40038002) (w 0xcc43ff8289004b 0x138400080510676 0xc0008a430032 0x12fc0aa8aa4806f)))))) (q (q (q (q (q (w 0x226426e80fb0296 0x33c0ca40459086 0x3742ca8bff0466 0xcc401b888b097e) (w 0x157c29284dd0536 0x290c14480e70332 0x210c44c80030002 0x1143ef854910f6)) (q (w 0x222c19d8331190a 0x452180190006 0x941114019806e 0x137419d8019004b) (w 0x6600080031486 0xf6111803d0535 0x640018a4309ba 0xe3c02f40198002))) (q (q (w 0xcc41c2816d04ee 0xc19d8019008e 0x9401b80011486 0xc52184dd0676) (w 0x6ac64240038002 0x6bc0e58341068e 0xdc00c80030a86 0x90a001c0011486)) (q (w 0x19f400340198002 0x1c940a386d10d22 0x9ba003c13b147a 0x3141a540378702) (w 0x146c079819b11fe 0x1f6c01680370f76 0x222402380030102 0x640008051022a)))) (q (q (q (w 0x15641b38068808b 0x147c3dd852b0e2a 0xc04d88910812 0x4540238853112e) (w 0x1140e4800100a2 0x6400080051112 0xfb41188012800b 0x334093839d06d6)) (q (w 0x149c33d86c915f6 0x1a2c46c8a3d0a52 0x206c050814b025a 0x5dc4b88031117a) (w 0x11c00180010c4e 0x25ca009c00501f6 0xdc3e540458002 0xb431381770a36))) (q (q (w 0x20402280fb0026 0x1400c80030002 0x173413080b88027 0x80c18281b5063a) (w 0xc52004c0090002 0x6240da8745022e 0x80c071801711ce 0x42a4809b0012)) (q (w 0x2c5d58178802f 0x2f44fb8bed186a 0x46a005c0470002 0x1fb458184a707da) (w 0x494093813b0ab2 0x19e438c8afb073a 0x5a41a540378d92 0x30e42de855f1a06))))) (q (q (q (q (w 0x232401b875f072a 0x2c0ca851d03c2 0x206c45e80470006 0x1c240b14037918a) (w 0x540854049881a 0x5e468e8785186a 0x2324292845d08ca 0x132c0f0834f1472)) (q (w 0x2c01b81950992 0x231420480490f96 0xc7c0bb8627002e 0xc400089710a92) (w 0x640028013008e 0x54098400b8006 0x169c01c80f10b7a 0x262c3af81d111aa))) (q (q (w 0x1c643c28483098e 0x14ac2ac85bf1656 0x654204851f0f96 0xc7c04d81d9118a) (w 0x1524001862702ee 0x404c855f022a 0x6400280130016 0x2f417f8218800b)) (q (w 0x58406e85490002 0x3741fa85490002 0x2e11285490002 0x1d1428280d10329) (w 0x240a9813f1192 0x1fac2a0888701ba 0x150c3f580fb0a86 0x102004c001112e)))) (q (q (q (w 0x27dc003856908ca 0x218c40d88bd044a 0xc07d884d008e 0xc1a009c001112e) (w 0x174c2518185062e 0xab42f9810b08ee 0xb840c3845d0f0a 0x65428e808f0362)) (q (w 0x2402388630026 0x1fac07d8541110e 0x444b80030a86 0x232423180068027) (w 0x22f400c80030026 0x221c02388631036 0x150c3f580fb0a82 0x21340008897000a))) (q (q (w 0x5ec18d8236800f 0xbc11282d5062e 0xd9c17c40138002 0x15642928819087e) (w 0x268446c86c90e32 0x218c0048013032a 0x1fac2a08887008e 0x45400088970a86)) (q (w 0x1400c8003000e 0xb640bd8010800f 0xf7422e84650a4a 0x434392855d0ab2) (w 0x8944b680f313ee 0x2602380030002 0xab44cd847702ad 0x214c40181e30eea))))))))) (q (q (q (q (q (q (w 0xdcc18a40118002 0xb6400880f311fe 0x240ca808f03c2 0x11c4298003057e) (w 0x14240ba85430fb6 0x402881150a82 0x1c3138019000a 0x1e000868e800b)) (q (w 0x71c0034005800a 0x44a38005038a 0x1e1b380cc800b 0xa464d87e10455) (w 0x5ac2c783310ffe 0x26000833b00a2 0x1eec0ca852b03bd 0x24014801d1126))) (q (q (w 0x22242a584430066 0xcec107818b0006 0x1441bf888b000a 0x8c02640098002) (w 0x25442318105032a 0xfc37d88771126 0xdfc00485410086 0x62c001833b1116)) (q (w 0x344410787fd00a2 0x162c00080050c52 0x15408e40118002 0x1484089812b0336) (w 0x1407380610482 0x4e0008051022a 0x400280091a21 0x62c00088530026)))) (q (q (q (w 0xcc400240098022 0x5648981948027 0x1f41d582a70176 0xe740c98367055a) (w 0x62c36886910732 0x52c00340178d52 0x226442180dd00be 0x66400b87250ab2)) (q (w 0xc07382890a4a 0xc4009827f000a 0xcec00480fb0002 0x12a2003c0050022) (w 0x4012806105de 0xcec009827f1736 0x40038115000a 0xcc417a40078022))) (q (q (w 0xcec0024009800a 0xc8c1ba803c802f 0xa2428c818500c2 0x1400b8009003b) (w 0x5e00081368013 0x1e0088009000d 0x1cc2008c0010a95 0x8e00380010056)) (q (w 0x25840ca891300c5 0xe741b382ad0756 0x156439286d10732 0x39c14486a90a4a) (w 0x9600280030002 0xa0c01389610329 0x374421805f071e 0x8435485250076))))) (q (q (q (q (w 0x1419d80e70512 0x258400a88828043 0xe741b382ad0756 0x156439286d10732) (w 0x39c14486a90a4a 0x5643d80050006 0x71400a80250389 0xcec1268021002b)) (q (w 0x440118013000a 0x22840f08194804b 0xd9c15683ab12c2 0x1c943688399073a) (w 0xa2435485250ab2 0x2264002800301ce 0x934012885501aa 0x1419d80110026))) (q (q (w 0x8c0048023000e 0x258400d87e68023 0x1b441ce82ad037a 0x1aa429285590e4a) (w 0x1400180e70512 0xcec009827f0fbe 0x8c2a080050002 0x1c00885490faa)) (q (w 0xc01581ae8007 0x460d78002800f 0xcc400b81c70041 0xc2a48005038a) (w 0x6ba003c0070022 0x11c00180070a86 0x1e42003c01f0007 0xa24292803b025a)))) (q (q (q (w 0x1e74000879901ce 0xcec001879b00b2 0x4c6358005000e 0xc002833b0f12) (w 0x4c00a824c8023 0x1643ce80110a92 0x1c19d80030f36 0x1c0044003800a)) (q (w 0xcf4001c0470006 0x2e7a003c019000b 0x26000800d063a 0x1f2a006c32f0005) (w 0x1a3c42688a51436 0x419e80510c4e 0xd0c00140118006 0x5619c80028027))) (q (q (w 0x2c3a00bc00112e1 0xce425140198126 0x5dc09685250032 0x19c00680010d1e) (w 0x5c00080510006 0x460088003067a 0x4e40f481cd06b1 0x5e00380030512)) (q (w 0x14200dc01304fe 0x7e00880010652 0x44000801b0351 0x114003801f0676) (w 0x9fa002c047000a 0x3400a80bd172e 0x140038001044a 0x3a008c00300ce)))))) (q (q (q (q (w 0x135c1968c05014a 0x1c0058225017a 0xc0338011001a 0x46009800b800a) (w 0xa2400b87e10465 0x934001806701ce 0x2c19d80050022 0x29c0f64005800e)) (q (w 0x4cc00783eb020e 0x3404c8115005a 0x1c0018001044a 0xe411b839e8017) (w 0x1c00081b906f6 0xc03380050416 0x140058080801f 0x2e003800300ce))) (q (q (w 0x2a4103815f01a5 0x1c000827f04ae 0x19c007801501fe 0x1600580050006) (w 0x1c06e8bb50011 0x14001854100ce 0x1e408b896c8017 0x30144b0800f840e)) (q (w 0x1c16b81db0436 0xff40074011844a 0x31241648c0512c2 0x1c112801112b6) (w 0x266248008801f 0xd4033800b001d 0x2e00680050006 0x2400580070039)))) (q (q (w 0x2e0028541001a 0xb3c10e83050ad1 0x1c0008209043e 0x142a0800300ce) (w 0x1400180350016 0x19c29b80188017 0x150400480050006 0x54005800d000a)) (q (w 0x464290827c8013 0x2e00381f103da 0x2c08381810335 0x408a838b1726) (w 0x15040018067000e 0x9000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h91 h92 h95 h97 h112 h115 h119 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2081626 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3997,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z898 18),(R u98 Z1841 98),Z2946⟩,⟨⟨Z308,Z4109,Z308,Z308⟩,(R u82 Z1109 82),(R Z2059 u112 112),Z3452⟩,⟨Z530,(R u91 Z1273 91),(R Z2271 u112 112),Z3719⟩,⟨Z719,(R u126 Z1536 126),(R (R u115 Z2643 115) u119 119),Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4019,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 (R u91 Z952 91) 115),(R Z1903 u97 97),(R u126 Z3010 126)⟩,⟨⟨Z334,Z4129,Z334,Z334⟩,Z1167,(R u34 Z2125 34),Z3505⟩,⟨Z574,(R u82 Z1334 82),(R u111 Z2315 111),Z3762⟩,⟨(R Z771 u95 95),(R (R Z1656 u95 95) u128 128),Z2699,Z3933⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,Z1200,(R u59 Z2178 59),Z3596⟩,⟨Z628,(R u92 Z1433 92),(R u127 (R u111 Z2422 111) 127),Z3826⟩,⟨Z793,(R u98 Z1742 98),(R Z2778 u62 62),Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,Z2016,Z3341⟩,⟨(R u65 Z449 65),Z1226,Z2230,Z3642⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),(R Z2512 u51 51),Z3895⟩,⟨(R Z828 u112 112),(R u34 Z1800 34),(R (R Z2881 u55 55) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),Z1866,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z315,Z4114,Z315,Z315⟩,(R u82 Z1120 82),Z2083,Z3462⟩,⟨Z542,Z1286,Z2276,Z3733⟩,⟨Z723,(R u126 Z1541 126),Z2664,Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 (R u91 Z963 91) 115),(R u34 Z1918 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z343,(R Z4136 u112 112),Z343,Z343⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3536⟩,⟨(R Z591 u28 28),(R u91 Z1381 91),Z2331,Z3774⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3938⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4061,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1023,(R (R Z1982 u47 47) u55 55),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,(R u59 Z2186 59),Z3614⟩,⟨Z633,(R u92 Z1440 92),(R u127 (R u111 Z2428 111) 127),Z3832⟩,⟨Z797,Z1764,Z2783,Z3958⟩⟩,⟨⟨⟨Z247,Z4083,Z247,Z247⟩,Z1069,Z2025,Z3384⟩,⟨(R Z484 u2 2),Z1231,Z2240,Z3661⟩,⟨Z667,Z1501,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2898,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4008,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1881,Z2965⟩,⟨⟨Z322,Z4119,Z322,Z322⟩,Z1132,Z2100,Z3467⟩,⟨(R u91 Z548 91),(R u92 (R u82 Z1316 82) 92),(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨(R (R Z748 u31 31) u47 47),Z1547,(R u115 Z2679 115),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R u98 Z1936 98),(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,Z1187,(R u98 Z2154 98),Z3543⟩,⟨(R u92 Z608 92),(R u92 (R u91 Z1424 91) 92),(R Z2354 u62 62),Z3801⟩,⟨Z784,(R u34 Z1724 34),Z2736,Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4067,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,Z1991,Z3321⟩,⟨(R u1 Z423 1),Z1215,Z2198,Z3619⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),Z2450,Z3857⟩,⟨Z808,Z1779,(R u126 Z2793 126),Z3963⟩⟩,⟨⟨⟨Z276,Z4095,Z276,Z276⟩,Z1076,Z2034,Z3399⟩,⟨(R Z509 u66 66),Z1235,Z2252,Z3682⟩,⟨Z693,(R Z1525 u62 62),(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z2908 u119 119),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4012,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z941 u27 27) u51 51),Z1894,(R u126 Z2997 126)⟩,⟨⟨Z330,(R Z4124 u112 112),Z330,Z330⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3495⟩,⟨(R u91 Z557 91),(R u92 (R u82 Z1328 82) 92),(R u111 Z2303 111),Z3758⟩,⟨(R u111 Z757 111),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u115 Z2683 115),Z3929⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,Z1192,(R u98 Z2163 98),Z3589⟩,⟨Z620,(R u92 (R u91 Z1428 91) 92),(R u126 Z2374 126),Z3809⟩,⟨Z789,(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3949⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4071,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,(R u111 Z2002 111),Z3328⟩,⟨(R u65 Z440 65),Z1222,(R u111 Z2214 111),Z3635⟩,⟨Z650,Z1478,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z817,(R u115 Z1791 115),Z2802,Z3969⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4104,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2047,Z3432⟩,⟨Z517,(R u91 Z1264 91),Z2259,Z3690⟩,⟨Z709,Z1532,(R u115 Z2624 115),(R Z3909 u112 112)⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),Z2912,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R Z900 u2 2) 18),Z1850,Z2947⟩,⟨⟨Z309,Z4110,Z309,Z309⟩,(R u82 Z1113 82),Z2064,Z3456⟩,⟨(R Z536 u27 27),(R u91 Z1274 91),(R Z2272 u112 112),Z3724⟩,⟨Z720,Z1538,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3915⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z960 91),(R u34 Z1906 34),Z3015⟩,⟨⟨Z336,Z4130,Z336,Z336⟩,(R Z1176 u95 95),(R u34 Z2126 34),Z3517⟩,⟨(R Z586 u28 28),(R u92 (R u91 Z1369 91) 92),(R Z2327 u125 125),Z3763⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2700,Z3935⟩⟩,⟨⟨⟨Z184,(R Z4056 u112 112),Z184,Z184⟩,(R u92 (R u82 Z1010 82) 92),Z1958,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,Z1202,Z2179,Z3602⟩,⟨Z630,(R u92 Z1436 92),(R u127 (R u111 Z2424 111) 127),Z3829⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2779 u62 62),Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4077,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,Z2019,Z3351⟩,⟨(R u65 Z450 65),Z1227,Z2233,Z3644⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),(R u115 Z2525 115),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R (R Z2883 u55 55) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),Z1867,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z317,(R Z4115 u112 112),Z317,Z317⟩,(R u82 Z1121 82),Z2088,Z3463⟩,⟨Z543,Z1288,Z2283,Z3735⟩,⟨Z724,(R u126 Z1542 126),Z2665,Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4025 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u34 Z1922 34),(R u59 (R (R Z3042 u27 27) u51 51) 59)⟩,⟨⟨Z345,(R Z4137 u112 112),Z345,Z345⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3538⟩,⟨Z596,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2333,Z3793⟩,⟨Z781,(R u34 Z1720 34),(R (R Z2724 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,Z1025,(R (R Z1983 u47 47) u55 55),Z3317⟩,⟨⟨(R u1 Z411 1),Z4165,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,(R u59 Z2190 59),Z3616⟩,⟨Z634,(R u92 Z1446 92),(R (R u111 Z2430 111) u112 112),Z3854⟩,⟨Z804,(R Z1769 u51 51),(R u126 Z2787 126),Z3959⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4085 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1070,Z2028,Z3385⟩,⟨Z486,Z1232,Z2241,Z3665⟩,⟨Z668,Z1502,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2904,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),Z1886,(R u126 Z2992 126)⟩,⟨⟨Z323,Z4120,Z323,Z323⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3488⟩,⟨(R u91 Z550 91),(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨(R (R Z749 u31 31) u47 47),Z1606,(R u115 Z2680 115),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z3111⟩,⟨⟨Z375,Z4144,Z375,Z375⟩,Z1189,(R u98 Z2157 98),Z3551⟩,⟨Z613,(R u92 (R u91 Z1425 91) 92),(R u126 Z2361 126),Z3803⟩,⟨Z785,(R u34 Z1726 34),Z2745,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4068,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u111 Z1993 111),Z3323⟩,⟨(R u1 Z424 1),Z1216,(R u111 Z2201 111),Z3620⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),Z2453,Z3860⟩,⟨Z811,(R u115 Z1780 115),(R u126 Z2794 126),Z3965⟩⟩,⟨⟨⟨Z287,Z4097,Z287,Z287⟩,(R u18 Z1083 18),Z2040,Z3412⟩,⟨Z512,Z1254,Z2253,Z3684⟩,⟨Z694,Z1528,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z948 91),Z1898,(R u126 Z2998 126)⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,Z1156,Z2117,Z3496⟩,⟨(R u91 Z558 91),(R u92 (R u82 Z1329 82) 92),(R u111 Z2304 111),Z3759⟩,⟨(R u111 Z759 111),(R (R Z1630 u31 31) u64 64),Z2690,Z3930⟩⟩,⟨⟨⟨Z146,Z4051,Z146,Z146⟩,(R u82 Z999 82),(R u98 Z1944 98),(R u126 Z3220 126)⟩,⟨⟨Z399,Z4148,Z399,Z399⟩,Z1196,Z2166,Z3591⟩,⟨Z621,(R u92 (R u91 Z1429 91) 92),(R u126 Z2375 126),Z3813⟩,⟨Z790,(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4072,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,(R Z2007 u119 119),Z3335⟩,⟨(R u65 Z443 65),Z1223,(R Z2220 u123 123),Z3637⟩,⟨Z652,Z1490,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨(R Z825 u112 112),(R u115 Z1792 115),Z2859,Z3970⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4105 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2053,Z3434⟩,⟨Z519,(R u91 Z1265 91),Z2265,Z3697⟩,⟨Z711,(R u126 Z1533 126),(R u115 Z2636 115),Z3910⟩,⟨(R u18 Z893 18),(R u98 Z1838 98),(R u59 Z2926 59),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3999 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z901 82),Z1852,Z2948⟩,⟨⟨Z310,Z4111,Z310,Z310⟩,(R u82 Z1115 82),Z2070,Z3458⟩,⟨Z539,(R u91 Z1277 91),(R Z2274 u112 112),Z3726⟩,⟨Z721,(R u126 Z1539 126),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 (R u91 Z961 91) 115),(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z340,Z4131,Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3524⟩,⟨(R Z588 u28 28),(R u92 (R u91 Z1370 91) 92),Z2329,Z3764⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2710,Z3936⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,(R u92 (R u82 Z1011 82) 92),Z1971,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,Z1205,(R u59 Z2180 59),Z3604⟩,⟨Z631,(R u92 Z1437 92),(R u127 (R u111 Z2425 111) 127),Z3830⟩,⟨Z795,Z1746,(R u126 Z2781 126),Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,Z2020,Z3375⟩,⟨(R u65 Z452 65),Z1228,Z2235,Z3649⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),(R Z2539 u97 97),Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R (R Z2884 u55 55) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),Z1874,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z318,Z4116,Z318,Z318⟩,Z1126,Z2093,Z3464⟩,⟨(R u91 Z544 91),(R u18 Z1293 18),Z2285,Z3737⟩,⟨Z735,(R u126 Z1545 126),(R Z2671 u51 51),Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u34 Z1923 34),Z3071⟩,⟨⟨Z348,(R Z4138 u112 112),Z348,Z348⟩,Z1182,(R u98 Z2151 98),Z3540⟩,⟨(R u92 Z597 92),(R u92 (R u91 Z1421 91) 92),Z2342,Z3794⟩,⟨Z782,(R u34 Z1721 34),(R (R Z2726 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R (R Z1984 u47 47) u55 55),Z3318⟩,⟨(R u1 Z417 1),Z1213,(R Z2192 u47 47),Z3617⟩,⟨Z637,Z1447,Z2446,Z3855⟩,⟨Z805,(R Z1770 u51 51),(R u126 Z2788 126),Z3961⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4088,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1072,Z2029,Z3395⟩,⟨Z497,Z1233,Z2242,Z3668⟩,⟨Z670,Z1503,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4010,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),Z1888,Z2994⟩,⟨⟨Z328,Z4121,Z328,Z328⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z3489⟩,⟨(R u91 Z554 91),(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3745⟩,⟨Z752,Z1620,(R u115 Z2681 115),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z986 18),(R u98 Z1938 98),(R u92 Z3112 92)⟩,⟨⟨Z377,Z4145,Z377,Z377⟩,Z1190,(R u98 Z2160 98),Z3553⟩,⟨Z618,(R u92 (R u91 Z1426 91) 92),(R u126 Z2363 126),Z3806⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4069,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,Z1997,Z3325⟩,⟨(R u1 Z426 1),Z1217,(R u111 Z2207 111),Z3632⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z814,(R u115 Z1782 115),Z2795,Z3966⟩⟩,⟨⟨⟨Z288,Z4099,Z288,Z288⟩,(R u18 Z1087 18),Z2041,Z3424⟩,⟨Z513,(R Z1259 u27 27),Z2257,Z3686⟩,⟨Z695,Z1529,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R u18 Z887 18),(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,(R Z1900 u97 97),(R u126 Z3003 126)⟩,⟨⟨Z332,Z4126,Z332,Z332⟩,Z1158,(R u34 Z2119 34),Z3498⟩,⟨Z560,(R u82 Z1331 82),(R u111 Z2306 111),Z3760⟩,⟨(R u111 Z763 111),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2691,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4053,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R u126 Z3222 126)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1197,Z2170,Z3594⟩,⟨Z622,(R u92 (R u91 Z1430 91) 92),(R Z2377 u112 112),Z3817⟩,⟨Z791,(R u98 Z1739 98),Z2753,Z3951⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z2011,Z3337⟩,⟨(R u65 Z446 65),Z1224,Z2223,Z3639⟩,⟨Z654,(R Z1494 u95 95),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R Z826 u112 112),(R Z1794 u97 97),Z2872,Z3971⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,(R u82 Z1107 82),Z2056,Z3439⟩,⟨Z521,Z1267,Z2269,Z3703⟩,⟨Z713,Z1534,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3911⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R u59 Z2927 59),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4000 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1854,Z2958⟩,⟨⟨Z314,Z4112,Z314,Z314⟩,(R u82 Z1119 82),Z2076,Z3460⟩,⟨(R u91 Z541 91),Z1280,(R Z2275 u112 112),Z3729⟩,⟨Z722,Z1540,Z2647,Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z962 115),(R u34 Z1911 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z342,(R Z4134 u112 112),Z342,Z342⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2135 34),Z3525⟩,⟨(R Z590 u28 28),(R u92 (R u91 Z1375 91) 92),Z2330,Z3773⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,Z1210,(R u59 Z2184 59),Z3613⟩,⟨Z632,(R u92 Z1438 92),(R u127 (R u111 Z2427 111) 127),Z3831⟩,⟨Z796,Z1751,Z2782,Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,Z2021,Z3380⟩,⟨Z455,Z1229,Z2236,Z3651⟩,⟨Z666,Z1500,Z2541,Z3898⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),Z2897,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4007,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1875,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z320,Z4117,Z320,Z320⟩,Z1129,Z2096,Z3465⟩,⟨(R u91 Z546 91),(R u18 Z1305 18),Z2294,Z3738⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1546 126),(R u115 Z2678 115),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R u59 Z3079 59)⟩,⟨⟨Z352,(R Z4139 u112 112),Z352,Z352⟩,Z1184,(R u98 Z2152 98),Z3542⟩,⟨(R u92 Z605 92),(R u92 (R u91 Z1423 91) 92),Z2344,Z3800⟩,⟨Z783,(R u34 Z1723 34),Z2733,Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,(R u111 Z1989 111),Z3319⟩,⟨(R u1 Z421 1),Z1214,(R u111 Z2197 111),Z3618⟩,⟨Z638,Z1455,Z2448,Z3856⟩,⟨Z806,(R u115 Z1778 115),Z2789,Z3962⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1074,Z2031,Z3397⟩,⟨Z498,Z1234,Z2247,Z3680⟩,⟨Z671,Z1512,(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4011,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z1892,Z2995⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3493⟩,⟨(R u91 Z555 91),(R u92 (R u82 Z1325 82) 92),(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨(R u111 Z754 111),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u115 Z2682 115),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),(R u98 Z1942 98),(R u92 Z3117 92)⟩,⟨⟨Z378,Z4146,Z378,Z378⟩,Z1191,(R u98 Z2161 98),Z3560⟩,⟨Z619,(R u92 (R u91 Z1427 91) 92),(R u126 Z2365 126),Z3808⟩,⟨Z787,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4070 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,(R u111 Z1999 111),Z3327⟩,⟨(R u65 Z437 65),Z1218,(R u111 Z2209 111),Z3633⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),(R Z2457 u47 47),Z3864⟩,⟨Z815,(R u115 Z1789 115),(R u126 Z2799 126),Z3967⟩⟩,⟨⟨⟨Z293,Z4103,Z293,Z293⟩,(R u18 Z1089 18),Z2043,Z3427⟩,⟨Z516,(R u91 Z1262 91),Z2258,Z3688⟩,⟨Z701,(R u126 Z1530 126),(R u115 Z2623 115),Z3908⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),(R Z2911 u128 128),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4018,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u115 Z950 115),(R Z1901 u97 97),(R u126 Z3004 126)⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,Z1161,(R u34 Z2122 34),Z3500⟩,⟨Z565,(R u82 Z1332 82),Z2309,Z3761⟩,⟨(R u111 Z765 111),(R u92 Z1643 92),Z2693,Z3932⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z1949 98),(R u126 Z3223 126)⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,Z1199,(R u59 Z2173 59),Z3595⟩,⟨Z624,(R u92 Z1432 92),(R u127 (R u111 Z2420 111) 127),Z3823⟩,⟨Z792,(R u98 Z1740 98),Z2756,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4075,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z2013,Z3339⟩,⟨(R u65 Z447 65),Z1225,Z2229,Z3641⟩,⟨Z656,(R (R Z1495 u95 95) u125 125),Z2488,Z3881⟩,⟨(R Z827 u112 112),Z1799,(R (R Z2880 u55 55) u64 64),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z302,Z4107,Z302,Z302⟩,(R u82 Z1108 82),(R Z2058 u112 112),Z3446⟩,⟨Z525,Z1268,(R Z2270 u112 112),Z3706⟩,⟨Z718,(R u126 Z1535 126),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3913⟩,⟨(R u18 Z896 18),(R u98 Z1840 98),(R u59 Z2928 59),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
