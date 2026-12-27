import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (lf 155655) (lf 26941189349391) (lf 14832853197) (lf 15369175064)) (node (lf 7600842263877932630150) (lf 3825655847) (lf 9298240007368016167116) (lf 113261375242286)) (node (lf 120407060603027) (lf 106115557105825) (lf 139104664395965) (lf 13825253454)) (node (lf 1368227) (lf 7583932433) (lf 3162451) (lf 1368227))) (node (node (lf 11208351879) (lf 35737416622097) (lf 14765719712) (lf 119857237147676)) (node (lf 12013756563) (lf 66524816023577) (lf 7852679251) (lf 15369420854)) (node (lf 85837127663781805736280084) (lf 1745091) (lf 3293453) (lf 15705350250)) (node (lf 1026919682631073954) (lf 14832804051) (lf 3244397) (lf 1026919682631073954))) (node (node (lf 11476885643) (lf 132503030800529) (lf 7047274535) (lf 13087522846)) (node (lf 87421443301511) (lf 35738222026805) (lf 136905641320661) (lf 131953878499386)) (node (lf 87421577519247) (lf 15638012103) (lf 3326245) (lf 136355683172466)) (node (lf 11879653513) (lf 1777753) (lf 3473789) (lf 11879653513))) (node (node (lf 43433863667727) (lf 8929043885775664726162) (lf 1630362445917274154) (lf 1597603)) (node (lf 972865490711134356) (lf 139100906021037) (lf 2039929) (lf 13826023502)) (node (lf 88521357631633) (lf 1679437) (lf 3359035) (lf 88521357631633)) (node (lf 129205167022219) (lf 1558296054712647706) (lf 128652524994576) (lf 129205167022219)))) (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 121510733455517) (lf 133051108442136)) (node (lf 792721505079378060) (lf 100617327796375) (lf 1974479) (lf 128654538260526)) (node (lf 102815008776339) (lf 12953452704) (lf 139104060407996) (lf 131955220676686)) (node (lf 434211) (lf 14698586323) (lf 3473755) (lf 434211))) (node (node (lf 13356032135) (lf 62126769446957) (lf 1859683) (lf 128653330300956)) (node (lf 15944596496403) (lf 1414163272303001626) (lf 7718199347) (lf 133053121708086)) (node (lf 103914654638229) (lf 1876173) (lf 3490077) (lf 15704342630)) (node (lf 100617059377319) (lf 16443449557) (lf 3408241) (lf 100617059377319))) (node (node (lf 9887797121270329483274) (lf 1466419) (lf 66528037642343) (lf 10604036126)) (node (lf 100615985488019) (lf 68723570860085) (lf 139104933028053) (lf 12885450816)) (node (lf 87421510402190) (lf 50033081294923) (lf 3162411) (lf 87421510402190)) (node (lf 1400875) (lf 2040025) (lf 85771570872336) (lf 1400875))) (node (node (lf 113809185431687) (lf 4094074931) (lf 1062978719843958954) (lf 1335398)) (node (lf 1269787) (lf 106115557073053) (lf 8121032761) (lf 835651)) (node (lf 10805829777) (lf 14832738507) (lf 3350935) (lf 10805829777)) (node (lf 4094009387) (lf 121510733439131) (lf 138548129792016) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 96218744414351) (lf 14832803997) (lf 10940022812)) (node (lf 3422740499) (lf 12282282134) (lf 1695919) (lf 138550143057966)) (node (lf 120409073901723) (lf 811075) (lf 3293443) (lf 15369715802)) (node (lf 1417379) (lf 16309248211) (lf 3514795) (lf 1417379))) (node (node (lf 1138699) (lf 106114751783085) (lf 860261) (lf 138548935098396)) (node (lf 954862087519273109) (lf 103916399648923) (lf 134156727894194) (lf 12482797626)) (node (lf 1302559) (lf 13893181639) (lf 3440927) (lf 16912449638)) (node (lf 819747502366670982) (lf 14564352151) (lf 3342709) (lf 819747502366670982))) (node (node (lf 918820095555379338) (lf 100617462112403) (lf 136905372803273) (lf 136350046027806)) (node (lf 10671546503) (lf 68723839311925) (lf 9298262528114529304756) (lf 15369502784)) (node (lf 35736342749213) (lf 129207314784459) (lf 3457327) (lf 35736342749213)) (node (lf 58827026554891) (lf 16711884953) (lf 100065222246416) (lf 58827026554891))) (node (node (lf 96217938911371) (lf 7852204085) (lf 68727060930605) (lf 16643981347)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 16712007896) (lf 16107044931)) (node (lf 12953329821) (lf 14832738445) (lf 3506497) (lf 12953329821)) (node (lf 11879686315) (lf 120960977617050) (lf 10939990040) (lf 11879686315)))) (node (node (node (lf 873787397950750854) (lf 35737416622125) (lf 9298154428528259072156) (lf 105563585773596)) (node (lf 12013707411) (lf 35737953542169) (lf 16175145137) (lf 13087719478)) (node (lf 8043492070650799079562) (lf 1859779) (lf 3514795) (lf 136354072559706)) (node (lf 1876137) (lf 8929206032956583854226) (lf 3391851) (lf 1876137))) (node (node (lf 10403029131) (lf 132504104607917) (lf 1908965) (lf 100066161770526)) (node (lf 30238650343447) (lf 103366643826842) (lf 68727597867093) (lf 12483076154)) (node (lf 1288047087694561294) (lf 1646665) (lf 3178789) (lf 138554169589866)) (node (lf 7046766631) (lf 14497235094) (lf 3219847) (lf 7046766631))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 1117020815994978472) (lf 12215148598)) (node (lf 31337759301653) (lf 106115557187757) (lf 991287) (lf 133053792796736)) (node (lf 18143888220177) (lf 129207314768011) (lf 3309875) (lf 18143888220177)) (node (lf 102815948431499) (lf 16711884953) (lf 113259361976336) (lf 102815948431499))) (node (node (lf 113810124955783) (lf 12685058197) (lf 139104127639725) (lf 102266258800686)) (node (lf 87421711769747) (lf 1441187618913452080) (lf 1711436585662906428) (lf 16644595832)) (node (lf 7084274890716363292816) (lf 13893165199) (lf 3293509) (lf 7084274890716363292816)) (node (lf 15906250925) (lf 51133398294557) (lf 13087473688) (lf 15906250925))))) (node (node (node (node (lf 155659) (lf 1360113478899417126) (lf 16980353243) (lf 10201382936)) (node (lf 1187857) (lf 3825655831) (lf 8855504637150434525356) (lf 119858445107246)) (node (lf 102814874558603) (lf 12953551024) (lf 139104597410012) (lf 15369617486)) (node (lf 1400995) (lf 1513252360850833424) (lf 3342675) (lf 1400995))) (node (node (lf 13355835527) (lf 62126769446959) (lf 1802400) (lf 10469810204)) (node (lf 14161240211) (lf 94300641405253634983526424) (lf 7852679219) (lf 12214648886)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 3424537) (lf 16242221170)) (node (lf 1368103) (lf 16443416787) (lf 3342701) (lf 1368103))) (node (node (lf 13624369291) (lf 132504104607889) (lf 6913024071) (lf 113260301500446)) (node (lf 10671562903) (lf 35738222026781) (lf 136905641320629) (lf 133053390143546)) (node (lf 87971601793174) (lf 15638143177) (lf 3162407) (lf 138554706460786)) (node (lf 15637815465) (lf 1777877) (lf 3539325) (lf 15637815465))) (node (node (lf 87420906365067) (lf 8929061900174174208146) (lf 1630361895557480490) (lf 13825761358)) (node (lf 972861642219094152) (lf 139100906021021) (lf 8121131113) (lf 14630469699)) (node (lf 10805829789) (lf 630859) (lf 3391803) (lf 10805829789)) (node (lf 8633859947400709554314) (lf 1558296054712582170) (lf 131951059927056) (lf 8633859947400709554314)))) (node (node (node (lf 1335431) (lf 97318524510375) (lf 139103053766861) (lf 136349643374616)) (node (lf 3422724115) (lf 100617260679318) (lf 1974447) (lf 131953073193006)) (node (lf 120407194820755) (lf 1597507) (lf 3162371) (lf 133054732320846)) (node (lf 434217) (lf 16309199059) (lf 3490139) (lf 434217))) (node (node (lf 13745036271623) (lf 35737416572945) (lf 1053967672365564066) (lf 131951865233436)) (node (lf 46731190542357) (lf 1414163272302936090) (lf 134706483716307) (lf 136351656640566)) (node (lf 121508719763613) (lf 1876181) (lf 3522845) (lf 16107044966)) (node (lf 100616656707719) (lf 14564368533) (lf 3457393) (lf 100616656707719))) (node (node (lf 86321394720907) (lf 92487031301390908245950482) (lf 62129454243913) (lf 128653464518686)) (node (lf 10671546515) (lf 68723570860077) (lf 139104933028021) (lf 13087801408)) (node (lf 1318945) (lf 58829979639883) (lf 3244331) (lf 1318945)) (node (lf 58827026571307) (lf 1777817) (lf 86871082516496) (lf 58827026571307))) (node (node (lf 96217938927759) (lf 3557187605) (lf 1941613) (lf 15704809578)) (node (lf 32437673631771) (lf 139101174472877) (lf 136905574121688) (lf 1597542)) (node (lf 12953329823) (lf 15906480331) (lf 3375425) (lf 12953329823)) (node (lf 3020251149) (lf 121510733373595) (lf 85772107743256) (lf 3020251149)))) (node (node (node (lf 1597579) (lf 11745452199) (lf 16980353229) (lf 95667980976156)) (node (lf 3422773267) (lf 100617260679318) (lf 131957100495022) (lf 102266795671606)) (node (lf 120409073868947) (lf 1630403) (lf 3326211) (lf 14630568026)) (node (lf 1482915) (lf 14698569875) (lf 3178857) (lf 1482915))) (node (node (lf 1812062219) (lf 106114751783081) (lf 893029) (lf 10603487262)) (node (lf 1237015) (lf 103916399583387) (lf 134156727763122) (lf 13087752250)) (node (lf 10551681742394114621454) (lf 13490512007) (lf 3473695) (lf 131957099724906)) (node (lf 1384489) (lf 14564253847) (lf 3252619) (lf 1384489))) (node (node (lf 1171471) (lf 133602945179827) (lf 136905372803241) (lf 138549069316126)) (node (lf 12282224791) (lf 68723839311917) (lf 9298276040562678857908) (lf 12885737536)) (node (lf 18144022437905) (lf 120410282221707) (lf 3522863) (lf 18144022437905)) (node (lf 90068884478223274941366282) (lf 16711885013) (lf 102264245534736) (lf 90068884478223274941366282))) (node (node (lf 113810124955787) (lf 12685058227) (lf 110016824868412175078228012) (lf 16644333688)) (node (lf 50029859659795) (lf 9298023808193998979228) (lf 2072701) (lf 16107724912)) (node (lf 10805780625) (lf 15906480269) (lf 3522881) (lf 10805780625)) (node (lf 12684992683) (lf 120960977551514) (lf 100065759117336) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 26941189365777) (lf 14832836769) (lf 10469531676)) (node (lf 10403111059) (lf 66524816023605) (lf 132507057856689) (lf 113261912113206)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 3547567) (lf 138553095848026)) (node (lf 1482925) (lf 6241820755) (lf 3457387) (lf 1482925))) (node (node (lf 10403045515) (lf 132503030833297) (lf 1941733) (lf 102265185058846)) (node (lf 87421443301523) (lf 103366643761306) (lf 68727597867061) (lf 15369453626)) (node (lf 1288046537603203086) (lf 598087) (lf 3195173) (lf 133057014022256)) (node (lf 3825606697) (lf 118761350283414) (lf 3375485) (lf 3825606697))) (node (node (lf 43432789794827) (lf 133602945163411) (lf 1925227) (lf 12483584058)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 942183) (lf 136352327729216)) (node (lf 35736342732825) (lf 8043708269824413548682) (lf 3326259) (lf 35736342732825)) (node (lf 129205167038635) (lf 1794139) (lf 119856431841296) (lf 129205167038635))) (node (node (lf 113811198697607) (lf 16443220149) (lf 139104396091597) (lf 105564793733166)) (node (lf 87421711769739) (lf 1441187618913452064) (lf 1711436585126035516) (lf 16912449603)) (node (lf 319523) (lf 113813011087502) (lf 3342661) (lf 319523)) (node (lf 15906349229) (lf 51133398229021) (lf 113259898847256) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417102) (lf 14832853149) (lf 128653061865496)) (node (lf 720655664502898824) (lf 3691307031) (lf 9298240007367613317292) (lf 15369355310)) (node (lf 120407060603019) (lf 12953551008) (lf 139104597409980) (lf 13825261646)) (node (lf 1466531) (lf 1728595) (lf 3359067) (lf 1466531))) (node (node (lf 11208417415) (lf 62125695688721) (lf 1769632) (lf 15369207836)) (node (lf 14161436819) (lf 1531963) (lf 64329148424243) (lf 128655075131446)) (node (lf 121506840682651) (lf 1745097) (lf 3522841) (lf 16643981413)) (node (lf 56628540203047) (lf 14295916693) (lf 3285391) (lf 56628540203047))) (node (node (lf 13624500363) (lf 8855234388183685070992) (lf 6913024039) (lf 119857371365406)) (node (lf 100615582834823) (lf 68723839311931) (lf 139104664576213) (lf 136351925076026)) (node (lf 87971601793166) (lf 15638012041) (lf 3211559) (lf 138555109113976)) (node (lf 15637749897) (lf 14564368537) (lf 3383707) (lf 15637749897))) (node (node (lf 113809185431691) (lf 1482805) (lf 15772442827) (lf 14631067738)) (node (lf 972865490711134344) (lf 106115557138589) (lf 8121131065) (lf 14631329882)) (node (lf 10805829785) (lf 893005) (lf 3506491) (lf 10805829785)) (node (lf 8633913991695749628042) (lf 1558295504352788506) (lf 133050571571216) (lf 8633913991695749628042)))) (node (node (node (lf 1597575) (lf 11879702699) (lf 139103053766813) (lf 138548666662936)) (node (lf 5570207763) (lf 12282380454) (lf 1925327) (lf 133052584837166)) (node (lf 102815008776331) (lf 614467) (lf 3227907) (lf 136353267253326)) (node (lf 10773348927599370633250) (lf 14295916691) (lf 3539291) (lf 10773348927599370633250))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 1089996469384528034) (lf 133051376877596)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 134706483585203) (lf 138550679928886)) (node (lf 8117288054694580748428) (lf 1026937276964864194) (lf 3359007) (lf 16241279078)) (node (lf 100617059360903) (lf 16443482325) (lf 3482023) (lf 100617059360903))) (node (node (lf 112709673787531) (lf 92487031319405306755432466) (lf 62129454243881) (lf 131951999451166)) (node (lf 12282159251) (lf 68723570860061) (lf 9298276040563618513076) (lf 113262583201856)) (node (lf 18144022470681) (lf 120410416455883) (lf 3359023) (lf 18144022470681)) (node (lf 58827831877675) (lf 16711885001) (lf 10939924496) (lf 58827831877675))) (node (node (lf 113810124972175) (lf 7852171315) (lf 68727060930667) (lf 16107462768)) (node (lf 50029859676187) (lf 139101174472861) (lf 16712106216) (lf 15704342595)) (node (lf 10805813401) (lf 13758980237) (lf 3408193) (lf 10805813401)) (node (lf 4094042157) (lf 120960977617098) (lf 86871619387416) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 792729753094504590) (lf 14832738461) (lf 100066027552796)) (node (lf 5570453523) (lf 35737953558553) (lf 1974385) (lf 105565330604086)) (node (lf 120409073868939) (lf 1663171) (lf 3350935) (lf 128657491050586)) (node (lf 1417385) (lf 16309182611) (lf 3309929) (lf 1417385))) (node (node (lf 2885902347) (lf 106114751783057) (lf 958565) (lf 10940039198)) (node (lf 17044108140563) (lf 102816351084699) (lf 133605831098546) (lf 113262180548666)) (node (lf 1288047087694594070) (lf 13893165191) (lf 3490079) (lf 133056611369066)) (node (lf 3288670247) (lf 14161600663) (lf 3449251) (lf 3288670247))) (node (node (lf 25840603766799) (lf 133603213615283) (lf 136904835670185) (lf 11678277678)) (node (lf 12282159239) (lf 68723839311901) (lf 991347) (lf 128655746220096)) (node (lf 35736342749209) (lf 129207314800843) (lf 3162419) (lf 35736342749209)) (node (lf 90068884532266470469812234) (lf 16711885001) (lf 105562780467216) (lf 90068884532266470469812234))) (node (node (lf 113811198697611) (lf 12148170901) (lf 110016824881924623227781164) (lf 16912769148)) (node (lf 50029859659787) (lf 1581121) (lf 1711436585663037532) (lf 16241942642)) (node (lf 12953329817) (lf 1695823) (lf 3547567) (lf 12953329817)) (node (lf 15906218155) (lf 120410617757850) (lf 102264782405656) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 35737416622121) (lf 1802456) (lf 13087506460)) (node (lf 12013723795) (lf 35737953443865) (lf 132506990739632) (lf 119858981978166)) (node (lf 85835946946058649289785356) (lf 1646787) (lf 3383707) (lf 835685)) (node (lf 1876141) (lf 5704933397) (lf 3506539) (lf 1876141))) (node (node (lf 11476787339) (lf 106114751733905) (lf 2007269) (lf 105563719991326)) (node (lf 100615582834835) (lf 102816283967642) (lf 112434528969722038816768052) (lf 12483084346)) (node (lf 88521357615255) (lf 860233) (lf 3227941) (lf 136355548954736)) (node (lf 11879653543) (lf 14497136790) (lf 3391869) (lf 11879653543))) (node (node (lf 25840603750407) (lf 133603213598867) (lf 1630362445917470794) (lf 12886237248)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 942135) (lf 138551351017536)) (node (lf 35736342732817) (lf 8634004080183119200394) (lf 3359031) (lf 35736342732817)) (node (lf 102816082649227) (lf 51133398212635) (lf 9664503824) (lf 102816082649227))) (node (node (lf 113811198828687) (lf 1499191) (lf 139104396091565) (lf 11677491246)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 139104664527069) (lf 16913031292)) (node (lf 352291) (lf 7583948877) (lf 3457359) (lf 352291)) (node (lf 8707709976289488486540) (lf 68725718605853) (lf 119856968712216) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 139103053766869) (lf 131951596797976)) (node (lf 792713258540826760) (lf 11437233557518980268054) (lf 1974507) (lf 11677777966)) (node (lf 120409073885339) (lf 106115489988768) (lf 139104597278908) (lf 128656685744206)) (node (lf 1859747) (lf 12470512450370236071954) (lf 3391835) (lf 1859747))) (node (node (lf 13355901063) (lf 35737416605713) (lf 14765719712) (lf 10469818396)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 7718330419) (lf 131953610063926)) (node (lf 121508719730843) (lf 1745101) (lf 3391773) (lf 16644874360)) (node (lf 88859811120682653817520134) (lf 14832836821) (lf 3375473) (lf 88859811120682653817520134))) (node (node (lf 7453250302387237781643) (lf 8855301943827497287824) (lf 1908841) (lf 15369224222)) (node (lf 12282175639) (lf 33539064504349) (lf 139104664576181) (lf 138550948364346)) (node (lf 87971601760398) (lf 1663051) (lf 3309863) (lf 87971601760398)) (node (lf 1044931881915957384) (lf 1777865) (lf 83572547584016) (lf 1044931881915957384))) (node (node (lf 87420906365063) (lf 3825639475) (lf 15772442795) (lf 835619)) (node (lf 972865490711117960) (lf 139101174472885) (lf 8121032793) (lf 1876163)) (node (lf 106113677910161) (lf 7315628109) (lf 3522875) (lf 106113677910161)) (node (lf 3288703019) (lf 121510733439179) (lf 136349106503696) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 11879702695) (lf 16980353237) (lf 86871887822876)) (node (lf 1812127763) (lf 12282380438) (lf 1925295) (lf 136351119769646)) (node (lf 120407194820747) (lf 680003) (lf 3260675) (lf 138552290541646)) (node (lf 1384611) (lf 133605361361107) (lf 3318163) (lf 1384611))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 827491) (lf 136349911810076)) (node (lf 954862087519248530) (lf 103916399648939) (lf 134156727894226) (lf 105565599039546)) (node (lf 8117414157133615939724) (lf 1630279) (lf 3408159) (lf 16643981414)) (node (lf 783718705347707014) (lf 16443416725) (lf 3539313) (lf 783718705347707014))) (node (node (lf 112710479093899) (lf 102816619602099) (lf 108807751456828358694338600) (lf 133051511095326)) (node (lf 100615985488007) (lf 35738221977629) (lf 9150688575524852891828) (lf 119859653066816)) (node (lf 18144022470673) (lf 113813212455051) (lf 3408175) (lf 18144022470673)) (node (lf 58827831894059) (lf 14564270233) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 113811198713999) (lf 4094107701) (lf 68727060930637) (lf 16241680498)) (node (lf 50029725442067) (lf 7084401006900703232156) (lf 16712106200) (lf 15705071722)) (node (lf 10805813393) (lf 15906611405) (lf 3473729) (lf 10805813393)) (node (lf 7315365933) (lf 990912328639266970) (lf 10200834072) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 1450033) (lf 16980353181) (lf 102265050841116)) (node (lf 10134659219) (lf 66524816023607) (lf 1657386792527921200) (lf 12214362166)) (node (lf 6862900449933387776138) (lf 1728707) (lf 3482023) (lf 131956025983066)) (node (lf 1482921) (lf 133605361344659) (lf 3359083) (lf 1482921))) (node (node (lf 9597722763) (lf 132504104607919) (lf 1876195) (lf 95668115193886)) (node (lf 17044108140551) (lf 103366643826858) (lf 2007157) (lf 119859250413626)) (node (lf 1288047087694594062) (lf 927851487757353094) (lf 3522847) (lf 136355146301546)) (node (lf 3825541159) (lf 14497235142) (lf 3187075) (lf 3825541159))) (node (node (lf 43432789811215) (lf 102816619585683) (lf 1080992018976014504) (lf 12214255651)) (node (lf 6715326495144419672198) (lf 106115557187765) (lf 991335) (lf 131954281152576)) (node (lf 35736342749201) (lf 120410416439435) (lf 3277107) (lf 35736342749201)) (node (lf 102816082665643) (lf 14564270233) (lf 13087408144) (lf 102816082665643))) (node (node (lf 96217938911367) (lf 16443154611) (lf 139104127639757) (lf 100067235512366)) (node (lf 50031738740763) (lf 35738222010417) (lf 1711436585663037500) (lf 16643981379)) (node (lf 12953329809) (lf 1504245711217672206) (lf 3178821) (lf 12953329809)) (node (lf 12685025453) (lf 1810525) (lf 105563317338136) (lf 12685025453)))) (node (node (node (lf 10134610055) (lf 26941189333009) (lf 14765719712) (lf 113260167282716)) (node (lf 14161207443) (lf 66524816023593) (lf 1990771) (lf 12214640694)) (node (lf 85837127537679366701088780) (lf 1679555) (lf 3244301) (lf 1876070)) (node (lf 1876149) (lf 14564368595) (lf 3539307) (lf 1876149))) (node (node (lf 13624270987) (lf 132504104607913) (lf 7047274595) (lf 10603749406)) (node (lf 10268893331) (lf 1548349) (lf 139104933028083) (lf 128655343566906)) (node (lf 88521357582479) (lf 14564270279) (lf 3309861) (lf 138554572243056)) (node (lf 15637749927) (lf 14094483606) (lf 3416479) (lf 15637749927))) (node (node (lf 43432789794823) (lf 6863008549520194945170) (lf 1630362445917470762) (lf 1335363)) (node (lf 119307817394325) (lf 103916399599773) (lf 843831) (lf 13825065027)) (node (lf 35736342700049) (lf 8634058123378647646346) (lf 3211577) (lf 35736342700049)) (node (lf 129205167055019) (lf 1558296054712647754) (lf 9664512016) (lf 129205167055019))) (node (node (lf 6420178585566483398790) (lf 3825655859) (lf 139104127393965) (lf 13087653934)) (node (lf 102814874558611) (lf 1441187618644951072) (lf 139104664527037) (lf 119860592590926)) (node (lf 417827) (lf 7583948817) (lf 3342673) (lf 417827)) (node (lf 1433647) (lf 14832853205) (lf 10201374744) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ea3a3c391076d 0x17523a4c225045e 0x1d263a485cf0446 0x15ac296c5c50a59) (w 0x1d362e2856a8e97 0x4d23a7c74b05f9 0x146c2b9475181ee 0xbfc28c85708ae7)) (q (w 0xf3c19647538a6a 0x1d562e2854c879f 0x1d5e38980f70d79 0x14fa2b0c5c50ac1) (w 0xc6c0c685790b1e 0x15363a6854c8eb3 0x14da3adc5c50b4d 0x16cc2d045378a36))) (q (q (w 0xaea239c4730a7a 0x88c17f45a18392 0x15442d685328ebb 0x1d86161862a8ebf) (w 0x4da3b1c0b3051d 0x91c0fe476581ee 0xf403a8065006e 0x1a8a01bc0110342)) (q (w 0x1cba123c4d709b2 0x91e12386ab09be 0x623b3c1cf0409 0x51a3b4c18504ba) (w 0x135c389476b82d2 0x14e42db85548edb 0x5222aac18d0496 0x1d7c09b476f81a6)))) (q (q (q (w 0x1dce2b0856a8ee3 0x1b723bac16b028d 0x13c23bbc6cf0806 0x1d2c09c477987a2) (w 0xf5c212477b85fa 0x1dfe06181468efb 0x15f23c0c0c30285 0x8fc184457d8b5a)) (q (w 0x16f42df856c8f07 0x1e1e2e285848f0b 0x158a3c4c5190ac9 0x1e36297878b8b7e) (w 0x623c4c7890b15 0x16ea332c6e50cca 0x1bf400c478f8f0e 0x197400c46758cea))) (q (q (w 0x196c00c465d8d96 0x103c196465b8d66 0xd341f946fd8826 0xf141e747918816) (w 0xf3e28b8550878b 0x14122a8c56f040e 0x67c21d843d05de 0x5c08b4793833a)) (q (w 0xc5c1f647958026 0x17142ae4797862a 0x1e6612482a88abb 0x1e6e38684d90d35) (w 0x196634c86590031 0xc1a2a9c51b0aa5 0xcb23cec2eb0462 0x16fc2de479f8816))))) (q (q (q (q (w 0x146628c85348b7b 0x68229ac3d109dd 0x16e429d47a1837e 0x5122afc18d0abe) (w 0x14123d1c10d00e6 0x15023d2c43b087a 0x51228ac18d0a2a 0x2ec0a1454180e2)) (q (w 0x12fc27740bb8212 0xc0c0f882b68f4f 0x130c3d047a985b2 0x60427784f1087a) (w 0x1eae01e82bc8f43 0x19723d6c3930771 0x61414947af80e6 0x1c40a447b18302))) (q (q (w 0x1b323dac10d0f67 0xc5c1df47af8f5e 0x1f40a447b78626 0x1eee11b83028f73) (w 0x12c2239c4730319 0x154417e47bd897e 0x1f0608581428f7f 0x14ca3e1c5bf0b0d)) (q (w 0x8e418347c58afa 0xfb23e4c2eb0f8f 0xb0c31847cb86ae 0xb0c31347cd858a) (w 0xb5434847cf8d7a 0x1d4c09c47d18c26 0x1c942af82a28ea7 0x195433f80188547)))) (q (q (q (w 0x1edc3d880188abf 0x1b8433180188cab 0x9d613a80ae8cc7 0x1ec621b843d095d) (w 0x1f4e103875f0271 0x189a0d7c181035d 0x1f5635e864901d6 0x1f5e16b824f056d)) (q (w 0x1f6621c843d09d9 0x16aa3edc257051d 0x17142cb47dd8a2e 0xb340e782aa8fbf) (w 0x1f8e2a882fe8fc3 0x117c24b875b0b2d 0x1d6e3c282fa8b2f 0x14e4285c5b70a15))) (q (q (w 0x7443f2c18d000a 0x73c10447e78396 0x8142a682fc8fd3 0xa2e124828a8fd7) (w 0x153a2d4c5bd0b51 0x182a2b1c5630b7e 0xaaa14bc295052e 0xbc418147738ee6)) (q (w 0x6540cb823f0fdb 0x1b140e7868e8fdf 0x146e28d85668fe3 0x10b60c384370859) (w 0x51a2b3c5610b75 0x145c2b747f380f2 0x101c3cf45178b56 0x133a3cfc3ed0b57)))))) (q (q (q (q (q (w 0x16b42cd47f58752 0x11860e784608b37 0x14222ccc5bf0b31 0xc5c1fa45ad875a) (w 0x16dc2c047f7862a 0x5ac0a145818aee 0x1a2c11085e28ff3 0x1ff60ff82230ff7)) (q (w 0x13ea3fdc7490ff5 0xf0c19647ff88da 0x20061df83b90662 0xf1c401c3310779) (w 0x201e1d0841c900b 0xe441fa4809873e 0x2036200832c9017 0xcb2407c2cd0c31))) (q (q (w 0x1e43d74811874e 0xdfc2ea47af8d9a 0xf1c19648138dae 0x7dc17748158786) (w 0x206619a83be902f 0x1aba40dc3d50659 0xe84196481d839e 0xffe1ff880c903f)) (q (w 0xa3a410c1c309e1 0x208e06481430142 0x17c62fc85f10031 0xc22412c3c90849) (w 0x209e0cb819b048a 0x147628e85bb09f5 0x22411e802f0109 0x142c2bb482980c6)))) (q (q (q (w 0xb4015831b000a 0x36c06e80ab0152 0x123c215402b82b2 0x140413d84d2805b) (w 0x63e0c7801881bb 0x1dd2285c0630289 0xaf22bbc1450136 0xb6415d482b84b2)) (q (w 0xc240fb8304905b 0x17641108680905f 0x5123fdc7fb0912 0x10aa418c06302d2) (w 0x964149442b886e 0x20d61c883b89067 0xfc441bc3ad095d 0x59405d4839871e))) (q (q (w 0x11541e684ea8177 0xee241dc3a1065a 0x21a41ec3bf067e 0xda41f8408786e2) (w 0x96425a483f87ea 0x210e2df852e9083 0xaaa422c1770845 0xf241dc48478f1a)) (q (w 0x212e0fd85029093 0xfc41f6804306b9 0x213e16a82fa909b 0x14761ef851d0b09) (w 0x161a428c46d08b9 0xf8c3a888439086 0xf4c40d485381ee 0xd2c07683e287a7))))) (q (q (q (q (w 0x126624c84f09037 0x215613b827b056d 0x17aa42bc0eb0269 0x12c242cc5c7029e) (w 0x137c33b485b84b2 0x217e0f0882a90bb 0x1a3c430c4d70d0d 0x219611e830890c7)) (q (w 0xc12433c1bd035d 0x135c347486985da 0x21b604d828e90d7 0x5222bdc57b0635) (w 0xeb420e486f80e6 0x5cc21248718752 0x21d6166861290e7 0x21de1db80270771))) (q (q (w 0x19e243cc2cd0551 0xafc166887b856e 0x21fe0a5842290fb 0xeda440c23f0605) (w 0x13ba441c877066e 0xf2420e48858792 0x222601281ae910f 0x2222445c28d051e)) (q (w 0x2226146828f032e 0x21ee15f82c510f5 0xa3a446c2bb0cf1 0x9ec15c488f813e) (w 0x224e25f85029123 0x19fc1e4848d1105 0x225e07b82ac912b 0x10540b587d10cf5)))) (q (q (q (w 0xfb244cc41d084a 0x115a44dc3510802 0x3dc1f1489d837e 0x15e62bc831a913f) (w 0x12bc25a827709a5 0x225644a88629143 0x220a451c16b0849 0x160418d48a58792)) (q (w 0x16062c8858a8637 0x16122c5c11507e9 0xf0c441474d8e9a 0x108c1d38424914f) (w 0x22ae2b384f89153 0x22b60a1803b028d 0x218643088850d1d 0x21aa457c8950956))) (q (q (w 0x22c634384ad110a 0x15c33d81770b9d 0x14bc27c81370fa2 0x161c2e285bf0b76) (w 0x184c07683e10b0a 0xa3a2c2c14b0d22 0x19dc2c2863701a6 0x1a1c1c2842509be)) (q (w 0xcb4209841507ee 0x12dc342867f0716 0x1a0434188b10962 0x16164578895091a) (w 0x16142c3c3c910c5 0x171602b81368b0b 0x21aa3e8c29505fd 0x1614457c41d0792))))))) (q (q (q (q (q (q (w 0x161644a83910d0e 0x9d2216c3190859 0x61c21540998132 0x98e0c2826284eb) (w 0x1342215c43d099d 0x61413044cf887a 0xe6618b839884c3 0xd6a0f1c18303c5)) (q (w 0x6040d8435b862a 0xcde18983368363 0x97a266c43d0999 0x10f4269425f830a) (w 0x7960c181e489a3 0x120a1afc31506bd 0xc541ae44838876 0x115e21c845686bb))) (q (q (w 0x1202242c43b0909 0x10e422c443b8876 0x120621e87f488b3 0x372016c1870059) (w 0x5f40e940dd875a 0x7560be81d483a7 0x12f2218c431089d 0x5fc1264435886a)) (q (w 0x92e0bf824a849b 0xe1a227c43308e9 0x5ec0d34387861e 0xbd617a87fa834f) (w 0xa8a23ac17f0aa9 0x1edc40042a38ce2 0x134e0be87e6897b 0x120ccc1991075)))) (q (q (q (w 0x144c00245118a22 0x143628680048a27 0x632002c50f0009 0x14ec0c6450f8a72) (w 0x14ee29e818c8a73 0x149a0c6c53f0319 0x16d429145278b7e 0x14a62c885288a47)) (q (w 0x14aa292c5750a49 0x16dc2a1452b8aea 0x14fe2db85488a7b 0x143229cc5b90a71) (w 0x16cc29d450d8b66 0x162d280048a77 0x1442290c58f0a41 0x163c2bc45118b1e))) (q (q (w 0x15262b4855a8a87 0x62289c5690a25 0x64c00c41818302 0x61e0c380188327) (w 0x620c1c1830031 0x64400c4185830a 0x155632f80188323 0x622adc6350031)) (q (w 0x19bc00c45698cd2 0x15e633680188aeb 0x622c7c6110031 0x19ac00c45918ce6) (w 0x662e680188b4b 0x682005c00b0341 0x540d040118022 0x68633081a0802b))))) (q (q (q (q (w 0xb22d9c31904e9 0x10f406e402d886e 0x61e18c818681bb 0x6822aac30b0aa9) (w 0x19042ad41a18dce 0x15a637585688ab7 0x15e22bac6f50ae9 0x18742c745798de6)) (q (w 0x164637c85908b1f 0x622d2c6ef0b49 0xc5c0cc40198bae 0x16d61b4841c8333) (w 0x21e22dbc78b0551 0x9d425745b981e2 0xcb443885850cfe 0xcb4404867f0d0a))) (q (q (w 0x6122dfc67f0d0a 0x108a2e6c0110016 0xb0c17d4611882a 0xf8407886128c6b) (w 0x217232fc3f7082a 0x146c2dc867904b2 0x1a4434186870b86 0x9d425a8249097e)) (q (w 0x161443088630cfe 0x19ec24c830284eb 0x11b415f82d50d16 0x184c13a84f509f2) (w 0x12dc34483f7082a 0x218443184bf0d22 0xf2420e85bf0b0a 0x21d427c427590c6)))) (q (q (q (w 0x78a24cc3f7082a 0x228c17946618082 0x20ac15c863703e6 0x19a630980e901da) (w 0x21f415c80410231 0x16ec27c82bf1132 0x19a633483e10f0e 0xaf415c81f303c5)) (q (w 0x19da335c00f0146 0x1a0c33584df0cd2 0x184c1fb8691070a 0x1e1c32f4613882a) (w 0x184c33c84990b76 0x107434883850d06 0x1a1c43184c3097e 0x12b425b85850b7e))) (q (q (w 0x9d62c3886104ea 0x100424cc8af0d0d 0x14ba13ac5bf04ea 0xe8441b45858b6e) (w 0x12c41d184b48b6f 0xddc3e281368b7f 0x197e42183e48c27 0x19a628381fb0905)) (q (w 0x3c427d878f07c5 0x206a335c2cd07fa 0x9e4056466d87fa 0x50c096812f012e) (w 0x10540b78422815b 0x16a62d484f6825b 0x12ca337c1bb08e9 0x19e61248673870a)))))) (q (q (q (q (q (w 0xa3a344c0090235 0xa3a373c25b0192 0xb6c28446ef8492 0x33406a855e8fcf) (w 0x1fee0de828c8feb 0x13e2400c401110d 0x1e3c1f048098b7a 0x20ee2c083e0906f)) (q (w 0x14ba42ec78509f1 0x135434748619012 0x21d614a884e90e3 0x1476236834b0a39) (w 0x1a1a43cc84307c1 0x9d443ec68d09b6 0x20de41b84f8912b 0xf8244cc2cd01e2))) (q (q (w 0x129627c85b9094a 0x4d4457c74b05f5 0x22ce05983bc9163 0x51a3b1c2490ec5) (w 0x5943bf48b580ce 0x22661fe88988eff 0x11be238846f0eb1 0xc2418281f70489)) (q (w 0x22de2de84f68eb3 0x12a425088ab0b71 0x19a428144a187fa 0x3a41f844a98992) (w 0x22ae25b84ee8cd3 0x12961fe80f10949 0x22e607683fd07c1 0xefa45dc0a5111d)))) (q (q (q (w 0xc6c1c348bd8046 0x22fe06183b88637 0xe622d1c5150b45 0x23061de83b7013e) (w 0x1316262838b095d 0xc22263c4c70961 0xd641f942438486 0xb6c15d48c3822a)) (q (w 0x222644484d0918b 0x982463c27b09a1 0x98615e82bb04e6 0xaea464c2b10a11) (w 0x23360f088cb8206 0xbe2467c1710845 0x12e4237829f045a 0x11be27d84f90976))) (q (q (w 0x2ba25cc2590519 0x25e07280e7012e 0x74a072c8790269 0xef20e9c53b0a96) (w 0x11ec28143338666 0x140e22884f08977 0xfc229dc2c505f5 0xb1417e41018202)) (q (w 0x21e626584ec8a97 0x133a468c2570525 0xc9444a48d384f6 0x23561fb841c912b) (w 0x235e22b8197099d 0x13e246cc4c309dd 0xe5c25a475b8eb6 0x23761d8828e91b7))))) (q (q (q (q (w 0xfb246fc0b90269 0x224a1b5c36f06d6 0xdac1e948e18816 0xd0444148e38722) (w 0x239e12c82b891cb 0x23861e988e311c1 0x1062471c47d0a09 0x23a6443842502de)) (q (w 0x173a475c7470d05 0x22541ed837f11d2 0x21f413a83d50646 0xd041ea88eb10c6) (w 0xf6e431887d04ea 0x222a2e7c2d90605 0xf6c27848e984b2 0x218c43e827507aa))) (q (q (w 0xf6c281868a87b7 0x218c43e827507aa 0x21f413a83d50f4e 0x1c06b43db90c6) (w 0x129616684a490c7 0x23ae03681610289 0x13ba476c1c308ad 0x1942af48ef8992)) (q (w 0x12a4196455f80d2 0xc9419888c08953 0x23ce133847491e3 0xee247ac3691021) (w 0x12ba47bc395019a 0x96414748f98982 0x23f61ca83b891f7 0x89e113822b08e9)))) (q (q (q (w 0x12c2115c369103d 0xe5c080481f8492 0xe5e1cf83988203 0xeda193c3270905) (w 0xae247fc331072a 0xf2443849018ed2 0x240e1e3827490e3 0x23c2064c0c90285)) (q (w 0x1e241554905893e 0x664256887a920f 0x14c01b803d0ef6 0x22320ccc67b0d0a) (w 0xdec1a3804510a6 0x236405987f50332 0x19dc1988805076e 0x52c191868309be))) (q (q (w 0xf5420e83f7084a 0x4ac3a4863704ea 0x5bc0b88163024a 0x10ec212841d0832) (w 0x21f413a832307aa 0x12243458687112a 0x1a441ed8681091a 0xeda0ccc68710d6)) (q (w 0x161c21dc3910662 0x1a040cc887d04ea 0x924146419987b6 0x18de438868c8b0f) (w 0x18dc20e89050df9 0x1a141ed86810d1a 0x240c1edc1990cfe 0xf6c3d381988c6f)))))))) (q (q (q (q (q (q (q (w 0xf6e343886b0c6e 0x6641ed84030931 0x108c1ea86fc8333 0x7e428243db884a) (w 0x18de1d484ce8933 0x3c41f0467b89da 0x9404f81808cff 0x1a0e19a83bc8d03)) (q (w 0xef2342c1dd0575 0xdfc2e846878796 0x1aaa346c69b0d17 0xdfc34d46918542) (w 0x77e0ef82bc8feb 0x13ea435c0410305 0x9c427c4871859a 0x152a138c2d105f6))) (q (q (w 0x144243dc2c50ee6 0xcb243ec0f301ea 0x1074446c4150822 0xb0414c82fa912b) (w 0x86410e818c9207 0x5400886588433 0x12ba10ec00b0d42 0x2032482c3a9073e)) (q (w 0x42432c480d874e 0x1a8410e4909821a 0x242e1728304843b 0x236a486c25d0571) (w 0x243e34c86590ed2 0x244612a84c30961 0x244e15d80a1056d 0x1ffa48ac0ed026d)))) (q (q (q (w 0x159e16687e10ace 0x245e19a806906f5 0x13ba48cc5ab07e1 0xef246bc4f111ae) (w 0xbf2340c3b70d02 0x9cc179491b8ee6 0xaf248fc1f7123b 0x2740c249218512)) (q (w 0x12bc13b825e9247 0x32c3e04925896a 0x249e19f83368f83 0x12d2494c3bf0772) (w 0x9dc25a492b8722 0x1f92496c391095e 0x97c25a47e583d2 0x982497c391125a))) (q (q (w 0x57417e426183ba 0xe7c1de49318586 0x1212499c3351032 0x32c0a1448586de) (w 0x24de06585f0926b 0xa3a49cc10f0289 0xa440d7819704c6 0x24f611285d29277)) (q (w 0x111c25b85a9092d 0x1c9a2d4c4f109de 0x88c3e8493f8fb2 0x15362a682028fa3) (w 0xef24a0c2390b9d 0x16ca4a1c3430682 0x14044694945890e 0x251e45584f891a7))))) (q (q (q (q (w 0xefc1dc8023124d 0xe341d383b8924f 0x252e110854a9293 0xa9c2c3c1a30b0d) (w 0x25362a9851b0406 0x1fb60ca81bd0fd9 0xa3406781af032e 0x11fc284494f851e)) (q (w 0xa2e0d1828a92a3 0x2a607780a90241 0x1ad4077c37f0ba5 0x16403085ca92a7) (w 0x190c02a85d892ab 0x137c382495792aa 0x137c39549598d36 0x137c34a495b8d4e))) (q (q (w 0x3f40a1495d8da6 0x25863ee849692bf 0x1ad432180eb0c3d 0x1934075862a92c7) (w 0x137c32449658d82 0x49420c49678c72 0x18f24b4c41d084a 0x15d24b5c6cd00c2)) (q (w 0x25b639180110016 0x25be11982310015 0x25c611982310b99 0x1aec008800b0cb5) (w 0x25d608882bc92e7 0x8524bbc077028d 0x544b941b18362 0x25e608682ba92e7)))) (q (q (q (w 0x25ee1f483a10731 0x191c00580110ab5 0x172a4bec647002a 0x16b4215497f86fe) (w 0xb425844cd899a 0x254e4a986c08b5b 0x10924c0c0f91269 0x18463088983902a)) (q (w 0x24d24c2c3951251 0x20fc1ae49358212 0x1dc0a4435d87ea 0x34c32a407781a2) (w 0x26260d68292930f 0x19521c6c38d0659 0x262e069806300ce 0x14124c6c1110575))) (q (q (w 0x14f42c9498f897e 0x26461bf85fa8b27 0x19ca4c9c36f0905 0xdfc37f4673896e) (w 0x10624cac5db0e2e 0x108c4cbc323064a 0x266e236864a9333 0x264e28289930a0d)) (q (w 0x26761dc887701ad 0x13b427783431139 0xc9444e84f0933f 0x26864cf84cf0752) (w 0x156a4d1c14b0849 0x125a034c06500d2 0x5dc21249a58892 0x26a616d8302934f)))))) (q (q (q (q (q (w 0x45a4d5c4510939 0x116424e49ad8086 0x193c26d864888b3 0x26c622984f0935f) (w 0xf8a4d9c4df0c71 0x41c1f849b58696 0x23040048336820f 0x62c12549b78732)) (q (w 0x14442a38559034e 0xa9c155801b0126 0x1d542b08203040a 0x14460e782f90ad6) (w 0x158410280330555 0xbe4288856b0eaa 0x73c22f4033839e 0x151e0ba84248a23))) (q (q (w 0x98a4dcc2330611 0x29613b84ad014a 0xa3a4ddc2770519 0x13bc1dc89bd814a) (w 0x10041a983ee937f 0x239647283b687df 0x270611882eb0605 0xa44146809d04c5)) (q (w 0x27161e284249387 0x271e11f823912f9 0x19524e4c4d70c91 0x34c3b7810d0212) (w 0x237e0a688de9397 0x27361db834109e1 0xae415d81dd1245 0x8fc11c821c939f)))) (q (q (q (w 0x274e202842293a3 0x20324eac4151389 0x5a4211480d878e 0xb618c802c93af) (w 0x25ea469c3ad11a5 0x10e444e497b8146 0x1be037855e913b 0x8aa2afc31511e9)) (q (w 0x1b4034422b862e 0x173600a85cc80d3 0xf4a47ac0d51311 0xf344e64989862e) (w 0x21363cb884c939b 0xc6a450c7b11141 0x1f644cf431b861e 0x20a60038828933f))) (q (q (w 0x23c22e6c1a10b99 0x124449448f1879a 0x986007826093b3 0x12820b3c1671051) (w 0x7d424144a1859a 0x10c1f5835e8907 0x25ce35d89729053 0x276e2df84d10961)) (q (w 0x4da45ec01f1179 0x2408b49dd8a32 0xb543ad4117800e 0x135c27886c493bf) (w 0x27861a0833f0d7a 0x1a260a480070d11 0x19aa4f1c2e70605 0x240d749e58696))))) (q (q (q (q (w 0xcdc1de426384c6 0x27a600f829093cf 0x25fa064c0f90191 0x267c14840f982ee) (w 0x27b61c284b493d7 0x27be2ef837f0e09 0x1c344f8c37f0bcd 0x27d62af842293e7)) (q (w 0x1daa015c0310055 0x1d42ad476b80d6 0x542b4407580f6 0x8cc118896f0022) (w 0x4400a859080f7 0x1eda4b7c7270016 0xd2c1f249f781a6 0x27ee1a5846293f3))) (q (q (w 0x13e24fec09b01ad 0x280645c89ff8f1e 0xae21a2c345005d 0x198415c4a038136) (w 0xb5c0cd87d70cc3 0x281e063828e940b 0x238a504c5b313b5 0x2052471c47d099a)) (q (w 0x6f425c4a0b882a 0xdfc3854a0d91d2 0x540c345e58bca 0x283e21b800b0022) (w 0x602508c24f0b99 0x284e0d08011002a 0x1c6250ac2310b9d 0x107250bc62f07fa)))) (q (q (q (w 0x8cc1814a1987a6 0xaec02181189437 0xeb446b4a1d9226 0x2886256899c943f) (w 0x21da511c391095d 0x2dc2894a258722 0x289e1ac858a8a27 0xada216c42d08d1)) (q (w 0x941474a2984b2 0xa3a515c2590972 0x9601281ab1422 0x1412516c03b0ab5) (w 0xcfc40844cd899a 0x20461dc83bf0f6e 0x264c26683270855 0xfae1f58a1c864f))) (q (q (w 0x133a215c02113d1 0x28b24f4c259049e 0x31c2f64a1d803e 0xc9c0fc84cc945b) (w 0x28c611285ca945f 0x2102519c0cd051d 0x19cc27c4a358762 0x19ec278467387c2)) (q (w 0xa4251bc4530cf7 0x9644d74a3981aa 0x28f6246864a9477 0x18dc26783a310ed) (w 0x28fe16e82b88c6f 0x202a448c89110b5 0x1092520c041008a 0x34449b4a4382c6))))))) (q (q (q (q (q (q (w 0x4400a85f0948b 0x291e300800b0c02 0x1692425c84b0a0d 0x1c8400a80110016) (w 0x1c860eb89128b4b 0x292600a800b0305 0x54008800b0cc5 0x126c27647038e06)) (q (w 0x136c2b4449b8a0a 0x1a8a526c5751497 0x3ac3104a4f89b6 0x294e09b876514a3) (w 0x274224dc49b0605 0x6840c084dd051a 0x44005896d0472 0x12fc26585cd002a))) (q (q (w 0x8e4440849b087a 0x13744b6449b8606 0x5450785cd0f7a 0xb9c17584e1127e) (w 0xa3410e496d8936 0x54005818112da 0x138449f80110b9a 0x126c17382eb0342)) (q (w 0x73c0758628843b 0x14bc3c582a70552 0x13fc24e496d94a6 0x8fc24d845309da) (w 0x12fc276421d843a 0x274607b8a508937 0x15a2528c2db056d 0x137c3964a5589be)))) (q (q (q (w 0x1a4c0e786a494af 0x3c407b860e94b3 0x2976076861694b7 0x297e102875f0ec9) (w 0x4400a800b0ad1 0xb9c1824a618e3e 0x299602a8a5e94c7 0xe4441f881107e1)) (q (w 0xd041a1874694cf 0x6141ab88e494d3 0xeb451284b3013a 0x202c534832d0abe) (w 0xfc441f87f714ce 0x105c20e455f8722 0x29b6030837694d7 0xbea537c22305f9))) (q (q (w 0x10c2538c29502aa 0x1f4a539c4410372 0x210c45c4a7580c2 0x88402a875294ef) (w 0x10d42a485b094f3 0x109221ac26d0496 0x10e4275454987b2 0x1d2436b45b1887a)) (q (w 0x11b42884a7b8ffa 0x180c0aa864894fb 0xc5c19088a094ff 0x7645144a818632) (w 0xff45004a8385b2 0x2741dc4a0185aa 0xb423381e2950b 0x241e48383e2950f))))) (q (q (q (q (w 0x135c160829b0065 0x4da019c4d509b2 0x2a2607b82c180aa 0x2992545c16b0289) (w 0x12dc40f4a65839e 0x81400d81a6903f 0x3f44754a8d8406 0x143c29e8a8c91d7)) (q (w 0x1ae03581448a7b 0x223e12d888f0969 0x142a45bc8b70ad9 0x3a43dc450b81f6) (w 0xe1425b8836951b 0x16f43e18672906f 0x2a3e3c6813a8ce7 0x206a548c39d0635))) (q (q (w 0xd0c22b481b9086 0x15ac5384a9389de 0x5b42114a718a5a 0x3ac1544a95882e) (w 0x2a6625f8506952f 0x9fe17d827f0551 0x100454dc3d30849 0x105454d4a9d8846)) (q (w 0x2a860b18a9f8846 0x227a551c75f0409 0x94c4454aa58696 0x267c13b89a0954f) (w 0x2aae3b182a89553 0x1e9c24d834311d9 0x21e42658a9291db 0x131e12984c690f3)))) (q (q (q (w 0x125a227c5a3089d 0x9cc14645a389d2 0x2ab627184969527 0x19ca557c0610ec9) (w 0xd2c2304ab187fa 0x2ace0d489c288c3 0x125a240c4810839 0x5cc2114ab5887e)) (q (w 0x1d9c2b182aa956f 0x8dc4454563839e 0x232e0ee88ca9573 0xae415e81f305e5) (w 0x4e43af82089577 0x2af6339852e8ebf 0x1f4a55fc4db0e5d 0x1543bd4ac180aa))) (q (q (w 0x7c44164ac38442 0x17443e482d8b9e 0xeb61d689e8958b 0x17ca563c8d309dd) (w 0x4e214bc2970d22 0x13542c8469180c2 0x6840088a489593 0x5400881189493)) (q (w 0x2be05780e29597 0x2932071c517092d 0x145e0068013002e 0x1faa330c661056d) (w 0x15d2526c22100b2 0x6041464acd89b6 0x2b460058011159f 0x81a1d7c3af0131)))))) (q (q (q (q (q (w 0x2b4e2b58755050a 0x177a56ac03b0231 0x18ba56bc5d109be 0x14dc48a4ad989b2) (w 0x1bfc078861e95b7 0x2b7e26f86bc95bb 0x159417e82010555 0x137c31342018ae2)) (q (w 0x2b6430a45718c2a 0x2b864e4865095b3 0x222a571c4d70da5 0x2408c4ae59422) (w 0x284451f4ae7800e 0x44c3314ae98022 0x114c3954aeb822a 0x71e0d181a5038e))) (q (q (w 0x39a576c1c30cf5 0x88453240e7875e 0x2b462e68ad0875f 0x1cda577c185159d) (w 0xa0c53a4af18fe2 0x2b4c3a94a758502 0x1a7426f871295e7 0x2bde003833695eb)) (q (w 0x1c1255fcabf0e81 0x136434e4af989ae 0x135426b872c95f7 0x1e2c2b5827e8e5b) (w 0x281a13fc52f0a5a 0x161c1034afd84a6 0x27a427745878552 0x4c00b856893d3)))) (q (q (q (w 0x1c1c236870895ff 0x2c00a858e9603 0x2b8c36d4b038022 0x225e0e7889695c7) (w 0x2922582c78f09e9 0x13745274b0783e2 0x293c52b86a8949f 0x2c26075813694af)) (q (w 0x178256dcadb0b19 0x2c2e35f864b1512 0x193257dcafb0e31 0x81c09b8a319462) (w 0x12c2586c5530a6e 0x3ac3f04b0f84f6 0x1b143a2862f0ca2 0x1b040e787329623))) (q (q (w 0x2b6e56d866c9627 0x2b460d0801515a1 0x9160cb819b0489 0x1ca249ec93d0d81) (w 0x8942ec4b1589b6 0xdfc2f44b178e12 0x2c6e387873f1633 0x8942e980eb0b91)) (q (w 0x2c2c38a4b1d92ca 0x22c1ce84349617 0x16e445c84a509f2 0x1e2c3e185bd0242) (w 0x53c48a852f0a4e 0x1cf21cec2cd00aa 0x180a21ac6a709b2 0x1992252c5f309be))))) (q (q (q (q (w 0x199600a80110016 0x1c2a57ccaf90e19 0x1992385c70509b6 0x292452846658e22) (w 0x4e258fc7a51422 0x12e433d4b2180aa 0x2c8e0cb81bd0386 0x18c438780611229)) (q (w 0x1bfc02c85da964b 0x2c9c1128206964f 0x270a593c7170bb6 0x2c0427d4b299526) (w 0x210c4da4b2b8e1e 0x24fc2e64b2d826e 0x2cc62e687bc965f 0x24a2599c01f1065))) (q (q (w 0x2cd614883bf0052 0x258a59bc1ff0925 0x2ce609c813500c2 0xfb259dc9051141) (w 0xf3422b4b3d88ca 0x135c38f4b3f89da 0x2d0e05284ec9683 0x1b125a2c1ff1115)) (q (w 0x174a5a3c6bd09ae 0x4d402a85db01ee 0x65c5044b498272 0x33406a81869413) (w 0x2c4658887369697 0x2d3636381cf0e71 0x22ec14880291275 0x2cd25a7c3b9077a)))) (q (q (q (w 0x1cb455f4b519176 0x2afe4a08ae48e5b 0x93c5024ae58fb2 0x2d4e0cb8a36940b) (w 0x1cec5aac4db0e55 0x1cd658a873496af 0xaaa5accb410b99 0x1b14578862f01d6)) (q (w 0x4941f48ae696b7 0x126624c899287d3 0x1e9c4c9c3b1095d 0x6f41814b5d897e) (w 0x60a5afc28d1116 0x210418b88bb1456 0xae4020849308ce 0x2d8616d8a2904b2))) (q (q (w 0x1f9c18383e90305 0xa440de8a1087d3 0xb6c3d289a9051e 0x222c129897c8fcf) (w 0x7d405183e896c7 0x28a442082b903e2 0xfa616d82591506 0x2b3a2b1c0550ac5)) (q (w 0x3ac1ce4015802a 0x1b142f3862f0e32 0x9ec181439d8e8a 0xe9404c4a83848a) (w 0x31c50383b901c2 0x1f644d089c28133 0x182c26b860281c3 0x8f455382f0874b))))))))) (q (q (q (q (q (q (q (q (w 0x2a9e1828309105e 0x98e44582631385 0x180a5accb59165d 0x18825b2c60909b6) (w 0x2cba5b3c8570ea2 0xc2441782e7037a 0x1dc410242e7860a 0x2c0e3128b028ee3)) (q (w 0x1e9616d87a5157d 0x1dba55fc2250ee1 0x6bc003842b0236 0x34c59a82910722) (w 0x1fb41484b698dce 0x253c12980d316d2 0x253e26b87308fdb 0x18c49c4b698e8a))) (q (q (w 0x262c06981469273 0x10ae21586549317 0x2dae38984d70e31 0x1f1a45ec3911179) (w 0x34c47d47c785d2 0x20a61b4882896db 0x1d21a2c1c50689 0x7fc53d407580fa)) (q (w 0x5060a08a1c80fb 0x157a50ec0c31489 0x1c7c03d44398872 0x5860b0850a80f7) (w 0x2242285c09d1405 0x114c55c455f849e 0x280e10e8b529123 0x2b0a471c19b11c5)))) (q (q (q (w 0x55c53c4a4582ae 0x29ee58e8a3094f3 0xca227c433089d 0xfac15d40338312) (w 0xfae3ec89a08313 0x5024d0c7d91551 0x5ac2bb41418136 0x2aa61bd84928aef)) (q (w 0x1cf455cc4d70e55 0x43442f8a089587 0x9645408aef11d2 0x204258ec6e71456) (w 0x135c2ef4b5392f6 0x1a244944b6f8bce 0x208c2154689924e 0x34c0a181470076))) (q (q (w 0xfb412d89ac8857 0x28f2493c4b507e2 0xdfc24b864308da 0x28f632985cb1462) (w 0x17825b8c317095d 0x2dce0e78b13044a 0xd6e216848d06b5 0x17225bac0f10c61)) (q (w 0x53c48a4b7782a6 0x1c6c318805516f3 0x17b25bdc6530bd2 0x534315485990b2) (w 0x53442b4b7d8c9a 0x2e06172896e96ff 0x2e0e55b84011389 0x2dde42c814d16ed))))) (q (q (q (q (w 0x2cbc00580110029 0x138416b8b230342 0x2bb2005c1f70fb2 0x22442764011832e) (w 0x269200ac27304f6 0x26442e341a188da 0x2bb607885669123 0x28a418381f1163d)) (q (w 0x1c4a0f8ca6305b6 0x1ea58fc62701e2 0x135c53041a18342 0xb940d085a49647) (w 0xc1410b82330462 0x8c45c041a18612 0x169618483050466 0x9642458a091115))) (q (q (w 0x2df43034a09890e 0x19242248a3c96fb 0x276a224c64d0ca2 0x28f612c85b3140a) (w 0x2e0639582250bbd 0x135c3a28a170ce5 0x14cc1e78b271702 0x11243e981330a5e)) (q (w 0x5dc4ab8b0d0b5e 0x3a408a81990296 0x2cc42f8103057e 0x6040d183090606) (w 0x283458e8a33051e 0x28f42468a2b0972 0x4ce39682591502 0x22ca0c0c37f0bbd)))) (q (q (q (w 0x1f5c4ed4449865e 0x1cb412c84b90426 0x4ce099848f0b66 0x22e251ec1710849) (w 0x3ac5554b0d8f0e 0x5c43134b1d96fe 0xafc1668305164f 0x138e26b84e309ee)) (q (w 0x1c4c5c2c4b71445 0xb3443883fd09ee 0x25360e7894c970f 0xb9403d8b898332) (w 0x189c0b88305057e 0x138c24b85af170e 0x85c23684d70d7a 0x15a4059802a89c7))) (q (q (w 0xa3c51986030702 0x94c57e85df11ea 0x25340cc807b046a 0x1c743748667059a) (w 0x2e22015c525042e 0x5c418281a1057e 0x139c274802b0c4e 0x170c2e087dd092e)) (q (w 0x1af42d9821709c6 0xae26b872908da 0x1ee2368b87164d 0x19243ea8aab16fd) (w 0x1af40ba816b0c06 0x14dc28d81710c4e 0xc0c15f807b0b86 0x1af4394802b0612)))))) (q (q (q (q (q (w 0x4cc2d984d70e62 0x285a015cab90e5a 0xb3443884f7170a 0x2c74328407b8c5e) (w 0x18bc166860b02d6 0x6860ba86c50e8a 0x1c6430581590151 0x7342f38475142e)) (q (w 0x1134132892d15fa 0xbc415582a9046a 0x7dc0758b5b092e 0xc141848651042e) (w 0x127c13e81a10856 0x14dc31782cd0e4a 0x1f742e1851b0a56 0x1cdc236807b0b82))) (q (q (w 0x1ee3a286c50e7a 0x167c2d78ab514f9 0xafc10b8199129a 0x5c418283090b4a) (w 0x1d1439e846d0d8a 0x194406987748343 0x1ea11ac05300aa 0xac39787370342)) (q (w 0xae09985b30e5a 0x1ad4360817701dd 0x20bc41382f080f7 0x6862478305154e) (w 0x14cc3c583cf0b0d 0x5dc09b8b810a5e 0x1f5438282cd00c2 0x52c26b89c90c4e)))) (q (q (q (w 0x6643f681a100f6 0x4cc396848f091a 0x19fa03dc94f0056 0x15843c382a90cf2) (w 0x226c40a888284cb 0x65c55943818722 0xba4118830289c7 0x1ad411e80ee85d3)) (q (w 0xa434344e792e6 0x31c14881bd035e 0x135c38f861089d3 0x1cb403d81711502) (w 0x1c340bb89f080f7 0x50c456811a8a4b 0x1cf429281a08b0f 0x4cc015872d091a))) (q (q (w 0x8f44f8413380f6 0xc2441782e512de 0x1c340998171060a 0xac03d873d091a) (w 0x1ee1c883ec8057 0x2bb2099c2cd152d 0x192c307864507fa 0x1543b841a18c76)) (q (w 0x6860d0864c85cb 0x220a04cc3cb0131 0x15448a459f870a 0x169635b86170ba6) (w 0x1c4c3f0878d1511 0x1af431387d50bbe 0x184626b87310e52 0x5dc0b5814b1392))))) (q (q (q (q (w 0x249c2db88a08cf3 0x5ac33c86878722 0x28240cc84870b66 0x19e60b8872d0056) (w 0x3ac2b2823513b9 0x18bc58886510bce 0x1b140b8816b02ee 0x664243814b0cf2)) (q (w 0x19e6396802b1412 0x90c4e48b770c21 0x10ac34381990132 0x282424385b30cf2) (w 0xe7204cc72d0056 0x1d143288a170486 0x9f421586870132 0x28240cc84870b66))) (q (q (w 0x26601586790e5a 0x242c121cb2312dd 0x19e43c180990f8e 0x40d340998056) (w 0x5fc29c84750a8a 0x10bc21985108003 0x7b413481b50002 0x1d9c44b82ab0412)) (q (w 0x16641e7817f839e 0x3dc29785330f16 0xac245809883db 0x7c40b583e88057) (w 0x78c4208195062e 0xae4020848d0b66 0x1cb412c8a2916c2 0x1e9204cc02b05b6)))) (q (q (q (w 0xac04c82db1102 0x28bc10687d68133 0x135c4f941e385b6 0x123c0f189a883e3) (w 0xa320f1c02b0132 0x78c12c8a290426 0xac16d80990f76 0x78e20189268133)) (q (w 0x1dc2106c7fb1115 0x18bc2f380eb046a 0xb9211ac19915e2 0x1ca43ea85df039e) (w 0x2b845a3823509ae 0x85c0b8816b02ee 0x52c04c81990606 0x78e1c881e284d3))) (q (q (w 0x1cf42f382250469 0x149439e42258332 0x27bc39542e589ae 0xb96246817705ca) (w 0x2e042b1426984d2 0x274426b87290bbe 0x78c5708b47044a 0x52c2d9816b02ee)) (q (w 0x2cf40f142258332 0x8921cec3910806 0x9a415f82ed05ca 0x896015872d0132) (w 0x20bc0de8b2305cd 0x1094280899284d3 0x2cc5b38b77108a 0x159428c82690522))))))) (q (q (q (q (q (q (w 0x2b845a389d10552 0x834274824903c6 0xc1418482bf05da 0xac53180990856) (w 0xb96112872d0b66 0x172a173c4e70d81 0x2ddc42c860f02b2 0x291c0a68b0287d3)) (q (w 0x8f61f4823d16c6 0x2cc2b2851916cd 0x9a44e882910552 0xe74173823d15c2) (w 0xbb410684e90492 0xc14184882f057e 0xac1128a630856 0x1cb404c82e5091a))) (q (q (w 0x1e744dc8242844b 0x7c44f7423d94c6 0x8f40bb82250922 0x7c6561802b044a) (w 0x89632488570c4d 0x1c4a11ec5a50c75 0x113a0bfc72902fe 0x86c10f82c706ce)) (q (w 0x8d45ad8461136a 0x18bc2f387190e1a 0x5fc26b86710e6e 0x1e2c3e18599079e) (w 0x294c4e8852f0a66 0x12244ab8b4715c2 0x5dc396849f03c6 0x9f40a5816b02e2)))) (q (q (q (w 0x121c2d9849509e6 0x2640cc81f10056 0x298c3e482428133 0x7c401580990f06) (w 0x2aba04cc1f10916 0x28ca0bfc06103da 0x82c15b41e384ae 0x28ca0f6ca11051a)) (q (w 0x3343d641f184b6 0x12e410988548417 0x96401685ad13b6 0x157c4ed421b9502) (w 0x87e12c885f0b66 0x8d629b813515c1 0x2ba2121ca8115dd 0x12e2134c2bb05c2))) (q (q (w 0xb8408a8acb0352 0x77451482bd05ba 0xed41bd42c784b2 0x9a40ec8ae885bb) (w 0xcc43c8832c84d3 0xae412b818285cb 0x40c30742e78576 0x153417e42ed821a)) (q (w 0xe76050886c86cf 0x1dba085c10b130d 0x10341f8442b80e2 0x10ce246870c885f) (w 0x279a12dc25b11b5 0x24a41cc8325073e 0x18f43d7876e873f 0xb9e34282e6889f))))) (q (q (q (q (w 0x90a230c8bb1275 0x43c085421f843e 0x28405184b48217 0x12560668a668487) (w 0x139e2b286ef0551 0x2062274c163028d 0x144600489330732 0xaf2292c10f10dd)) (q (w 0x265c44e453983ba 0x15160b884f1051a 0xf241e183b11141 0x157e26088848a9b) (w 0x201400b838d0979 0x12f61a983ec871b 0x158e18b8313076d 0xd4e1a9811507e5))) (q (q (w 0x21322d2c51b0555 0x88c24b44bd897a 0x19c61bf85da8c23 0x272c12c810d0f55) (w 0x187c09986b48cf3 0xd3440a46858c86 0x1be41964687862a 0x1bbe1e483c70e4e)) (q (w 0x1ec440a843b0659 0xf242b147758722 0xf9e1f3837a8f3b 0x13ba3d2c3310df9) (w 0x1e9c4cb47ab943e 0x1a3435347ad82da 0x1ebe0ae85c68d1b 0x17223d8c0d11169)))) (q (q (q (w 0x23f23e3c15b02be 0x1ebc2f547c98196 0x178c0af86068f5f 0x30606087f28faf) (w 0x623f6c2d50ffd 0xf9c1db47fb82be 0x1b043f686c6904f 0x2292417c6170d7e)) (q (w 0x5ac210484d8716 0xc5c00b892490ab 0x43441848598632 0x2206256888490db) (w 0x46a456c0d10fe5 0x1f1c3d748b595ee 0x18542b386a68f5f 0x1c6a45dc6ad0d4a))) (q (q (w 0x2b7c34948db96ea 0x8c00f83bc91fb 0x1c5455787069217 0x21ec2b581cf0a5a) (w 0x11b44f2492785fa 0x1b5436686dd1267 0x253636b86190d9e 0x192c30789330c99)) (q (w 0x17224b7c6450c86 0x17f24b9c15702a2 0x2df430285fb1266 0x1932499c96f029a) (w 0x136439b497f92fe 0x26e607b83e09327 0x1cfc212816f1631 0x210c4dc49dd8e1e)))))) (q (q (q (q (q (w 0x5bc07749e58ea2 0xef4485833693cf 0x1ca24f7c0d30ede 0x1a924f9c6a509be) (w 0x24423a49939326 0xd2c52d89069413 0x17dc0a6863c942f 0x5542f54a1f8c32)) (q (w 0x24ce499896f145f 0x298e07882cd120d 0x2644c94a7d8696 0x1c5c552864c9327) (w 0x2a9606889229513 0x185c417878f0cd9 0x1b2a336c6c70d7e 0x136432c4aa782aa))) (q (q (w 0x16e426f82269557 0x146c49889030152 0x19fc2c685730a56 0x1c142fd85d9070a) (w 0x52c0b281691106 0xfdc4cb861f084a 0xb1437f8701093e 0x290c45186cd0e1e)) (q (w 0x298c52685c8844f 0x1766162834b039e 0x1c0639b84d70e51 0x252a481c48b0331) (w 0x18a42f0867f0e9a 0x73c53e45d98bb2 0x17662ec86d50c32 0x176c0e782c51499)))) (q (q (q (w 0x17643a6c7150d9e 0x52c0b48883070a 0x66411383f7084a 0x241a2ecc9970916) (w 0x236c5a6834b0f9a 0x176439c871b0dba 0x122c0cc822707ee 0x121c4518a43054a)) (q (w 0x15ac25b8264844f 0x996166853b0eb6 0x15942c0859f0cfd 0x1c1c24581990fc2) (w 0x1c3c37f861f15ba 0x17660e78a168b3f 0x25b455782491579 0x192c314806102a2))) (q (q (w 0x252e1628a5b0bb2 0xfdc4cb859f1206 0x1764481496d844e 0x1b5430c82cd142f) (w 0x89c4cb859f12da 0x1e34529496d87ee 0x294e4e880610fc2 0x1b3c31081511206)) (q (w 0x167c4b686450e2a 0x25b61fb8227132e 0x110c0da82850001 0x1d9c09d83770412) (w 0x183c44b846300c2 0x146c2be859b0c46 0xb2416585530a6e 0x17642c6858914c6))))) (q (q (q (q (w 0x296c1a589b5039e 0x2abc3f0860e8003 0x163429b851b1616 0x5dc441838507c2) (w 0xa9452d84250296 0x6641fb89970b3e 0x4ee113896d0916 0x1c5431089a314a5)) (q (w 0x122c0cc813b0c8a 0xfdc11389970b3e 0x1ce43e68a168277 0x5dc18341b587ee) (w 0x1d9c5bd82bf042e 0x122c0cc85d900c2 0x154c29b81b50dba 0x194c46d89b50b1a))) (q (q (w 0x167c09d87390e36 0x121c4cb822707ee 0x73c17a887a8277 0x190c38386cd01ee) (w 0x6d60cc870f0dfe 0x241c52680f70b95 0xa160e7834b058a 0x18f43b28843113d)) (q (w 0x249a142c34b050a 0x178407b82c50442 0x255c142864b0daa 0x88452f42858e9a) (w 0x194c36e8b4d0bd2 0x255c0da82850e36 0x6640a5817102de 0xa941fb848b084a)))) (q (q (q (w 0xa163cc8672836b 0x4ec11384870369 0x6d60e78a4c8277 0x89e35684df0e61) (w 0x160429b82010ec9 0x80607b89b90b1a 0x15ac2b685610509 0x90411d8664850b)) (q (w 0xb2646c89c68483 0x1a72165c099048d 0xb1459542f589be 0x22d44f743078d9a) (w 0x110e06983bd132e 0x50c48580fb15dd 0x34c2218163028e 0xaa440f84f88b3f))) (q (q (w 0x17641628ae28bb3 0x16343c3851b0b76 0x167c57080f71372 0x22841c28395048e) (w 0xa941fb85b30b6e 0x188e150853a8bc3 0x2b622f0c5e116d5 0x1e6c1a5866b147a)) (q (w 0x2644c9843508da 0x2bea332c5e10276 0x17862f086650132 0x54450084e50a75) (w 0x167c2c689c90ae6 0x1b4c1c283950cfe 0x265c44182470c4e 0x139626b82a507ee)))))))) (q (q (q (q (q (q (q (w 0x2cc0638a7f0ea1 0x1e1c1f083850772 0x11bc2e185bb0a6e 0x3dc33386e90e3a) (w 0x272407b82850da6 0x23dc446859f0672 0xa941fb82470e3e 0x4ec26b84e50e56)) (q (w 0x11bc16286d288df 0x364151446f89ae 0x152c13884710376 0x21c45b3853b0242) (w 0x14dc29585bb02a2 0x167c2c687870ca2 0xe5413e82850cfe 0x220c12380f1070a))) (q (q (w 0xa941fb89970c5e 0x1b6c162813b0e7a 0x14643a8427188de 0x182c15481550aca) (w 0x12cc05980c70492 0x2822151c0f70772 0x14ec2a587510376 0x554503860a89cb)) (q (w 0xaa4124826d09ca 0x26e42c685370a36 0x127c25b82a3070a 0x3dc142827d0e4a) (w 0x2222151c3f7058a 0x9241c284b3091e 0x146c3c382a907c2 0xa8c27c85c30b76)))) (q (q (q (w 0x104416283f708e2 0x55430542a381ee 0xee405980c70ea2 0x14dc3c383e1070a) (w 0xa8c27d85c30b76 0x23dc2cf865101ee 0x1b6c1628271048e 0xa941fb846f0e7a)) (q (w 0x276a138c5e10276 0x9c2151c19f086e 0x2a82138cb6b0596 0x52c54f446f8b62) (w 0x1396521844288e3 0x129434682950eb5 0x52c0b28169096e 0xfdc4a6842509de))) (q (q (w 0x1f24272813b1542 0x167e15282710b62 0x1f433f854b0c31 0x16ec0cc85730f0e) (w 0x52c0b4848f0b86 0xe1425b842509f2 0xfdc4cb88a509de 0x2a842cf82710276)) (q (w 0x25722cfc2710b62 0x1f24272859f058a 0x27fc4dc44e5854a 0x22942778385096e) (w 0x167e1fb899712de 0xaa44dc824913d9 0x16ec07b851b0f0e 0xc1e18386430b86))))) (q (q (q (q (w 0x1e1c28d85bb0bb1 0x2a2407b85d98b1a 0x26e22f0c51d0c9a 0x178432580f70bb2) (w 0x223418389cd070a 0x4ec1fb85b30b3e 0xc1e27282710b62 0xee405984710ea1)) (q (w 0x14dc3c389b9070a 0x12dc27c85c30b76 0x229441b84ee88e3 0x167e1fb899714b6) (w 0x66411189a30a95 0xe144dc864d091e 0x16ec2b98787139a 0x13bc25b84f90b86))) (q (q (w 0x17662d8888d07ee 0xe1454f814b13c9 0x16c44a188e50166 0x178423884ea8bc3) (w 0x167c44685d90c7a 0x16c409d83f7060e 0x26d2183c4e504e2 0x2aba238c46d160a)) (q (w 0x14dc24781991346 0x3dc36683e10b1a 0x1b544e683850c7a 0x178427584b708e2) (w 0x18f430c80f7111a 0xb1416686cd0dae 0xfdc2d884e5060e 0x26d2183c2710276)))) (q (q (q (w 0xc1a238c7ff0f1e 0x16942e144e59146 0x17664cd864c8b4b 0x18522f0c171153d) (w 0x17ac2a286658172 0xe14052860f13ca 0x220c166814b02ea 0xfdc4cb859f084a)) (q (w 0xc1c44284e5054a 0xc1c51e813b04e2 0x13964108308860f 0xa322cfc45709e1) (w 0x137c278869d113a 0x265c27788a5014a 0xc1c389813b054a 0x5bc338427184e2))) (q (q (w 0x1c5c37f8271084a 0x662138c3070276 0x5544f24307891e 0x31c069860d0ca6) (w 0x23d40cc46718166 0x52c19b82010e0f 0x110c21283bd0ca6 0x137c12486ad0ce2)) (q (w 0x19fc2c6851b0552 0x1f344418385072a 0xfdc4cb863111b6 0x1cc436e871b054a) (w 0x5bc212420184e2 0x4ec4ee82008ce3 0x17142f4413b84e2 0x52c0bb85370ca6)))))) (q (q (q (q (q (w 0x19fc212858d1146 0x18c446d8883070a 0x1c6c38783f7132e 0x4ee09d8271147a) (w 0x80609d83c915f1 0x161c4a580010da9 0x15344508199072a 0x127c24385b30916)) (q (w 0x992000c3c9054a 0x18ac150815b01e2 0x99636b873d0c0e 0xa9434480d3048d) (w 0xec41ca858684e3 0x9c61e482a504e2 0x24cc39b86230c09 0x161e0a88a2e8a9b))) (q (q (w 0x161c2a58223060d 0x11c41428ae10a9a 0x2b8c162827114b6 0xf241e5800104ca) (w 0xe9c1fb820116d6 0x609d83c90836 0x282c100cb410e4d 0xb2c09d83c90002)) (q (w 0xc1a000c13b0792 0xd2c4284265955e 0x4ec1e48b6884e3 0x135c31740018002) (w 0xa163e782c30277 0x11c612382a509ce 0x11c22a6c2c314dd 0xf844f285810166)))) (q (q (q (w 0x1a2616184e68c47 0xee4492809d0969 0x11c641d84708e9b 0x11c4078813b163d) (w 0x2b8c06983b9070a 0x2a4209dc3f7048e 0xf8c09080a90692 0x15b43c3852707c2)) (q (w 0x180c15082fb0ad6 0x135c38e86270f9e 0x2a454843e3854a 0x14bc1a485270242) (w 0xee40598b6710a6 0x18bc1618623070a 0x127c1f187250c16 0xa1615282848153))) (q (q (w 0x220c06383390151 0x2be431183850772 0x296c1238ae115c6 0x2054c3f70276) (w 0x2a65b580a9082e 0x2a209dc0d50665 0x2a600087a71346 0x1d7a199c78d0559)) (q (w 0xb2c05443498172 0x1bf2054c0010f4e 0x2a43c983e3878e 0x420b82a50002) (w 0x11c63b086d68003 0x2311c29705fd 0x16cc3de40018596 0x2a41e480008ebf))))) (q (q (q (q (w 0x1e2c16182a88003 0x2dfc182852f0d96 0xf2c20d80b30bf2 0x163c28085630f6e) (w 0x4c18f83210832 0x3dc1248017001a 0x2a637289f70c82 0x105c190c79d1501)) (q (w 0x216425a84af0152 0xa940008319062e 0x2a633285ea8003 0x140642d82591111) (w 0x16cc2458665848e 0x1d8600086e5968e 0x265c3b083a11105 0x1d841d386e48ec3))) (q (q (w 0x10a413843a78002 0x16ec1c287df1142 0x1b0416a882f0a3a 0x1afc36386170d5e) (w 0x19cc2b642718d6a 0x194c40d8b248853 0x147638786310e72 0x5742f8886d0b8d)) (q (w 0x20c43e3467382b6 0x19cc2f5858f05da 0x56c30746738262 0x19c3d746e58bda) (w 0x24d433980d1028e 0x287c2c386e480cf 0x19ce40986cc8b0f 0x16cc123821b0a01)))) (q (q (q (w 0xfdc00083a704e2 0x9c61d088a68437 0x109210dc9970436 0x45a343a78796) (w 0x1ce65b682468dcb 0x23ec2c680b30469 0x119c41580e907c2 0xfdc39c82470a02)) (q (w 0x220c1c2814b091e 0x86c13886e50836 0x12ca11ac425132e 0x91c12c888911ba) (w 0x9c4372848f046a 0x86e5b589970436 0xae10d802b048d 0x251a10dc0ed11bd))) (q (q (w 0xb541ef87870b76 0x1b1c30b86af0696 0x8d635b86b50d7e 0x17a42e488750ba1) (w 0xd2c1bb80590baa 0x15f44ac84a513e6 0x16342c4832f0ae6 0x3a409e83e1077a)) (q (w 0x9d427784ad1576 0xf24245816502d2 0x16cc48883850296 0x1a4422483768e73) (w 0x16342c485370afa 0x27cc030834b07be 0x52c39c896712b2 0x22941c283c9084a))))))) (q (q (q (q (q (q (w 0xdde57a848b04ea 0x13e417682d50c79 0x14dc2dd851d026a 0x3a41f0858d0f0e) (w 0x21c1a2849c85db 0x46401d82ed0482 0x2cc06a813d02f2 0x281c55d84b711f6)) (q (w 0xdbc1bb825910b6 0x122c13a89110832 0x22941c28395046a 0x2134212814b0b66) (w 0xac1fb80010792 0x29dc11e4087932e 0x1adc36386170c76 0x13c42298ae4846b))) (q (q (w 0x187c45c8642847b 0x18a445c864a8483 0x9061ef82410696 0x25f40e482d903f9) (w 0x12740d284530412 0xb2616486490c72 0xb2448a80a90271 0x9042c685530a6e)) (q (w 0x2bd42d989110a3a 0x9d44ab8235047a 0x122c451817702ea 0x52c4528385010e) (w 0x1064212836f06e2 0x265c00083f7109a 0x18ea043c02b0792 0x2a635a86af0cda)))) (q (q (q (w 0x8f606986790ca9 0x27ca164c78514dd 0xb6627a895b08da 0xcdc2dd88f5044e) (w 0x4f41f083bd0f0e 0x5a44a98abb01d2 0xbcc0ca859e85db 0x2aec08c8041056e)) (q (w 0x13bc25b82ed0152 0x124c45283850792 0xf2427784ad0986 0x277a054c8a5072a) (w 0x17f4322813501b2 0xdfc2ed817302d2 0x14ac55d80e90242 0x1fb416a85c30a6e))) (q (q (w 0x188436787150e2e 0x2a437f871b0d6e 0x229425b84c3095a 0x41fb814b09de) (w 0x21c01583c9132e 0x1e1c2dd82d88153 0x2bd458d824101b3 0x12dc25683850a8a)) (q (w 0x228c0bb84ef114a 0xfdc04384250152 0x21e01583c9132e 0x6942e840a9890e) (w 0xb5452683670bbe 0x1f44ac895d0ae2 0xb665b684428483 0x6943e880590aa1))))) (q (q (q (q (w 0x1cfc356860d0bd2 0x90438786dd0e62 0x5940b4807d05b2 0x6964cb82750296) (w 0xb54326885d14dd 0x46455d42419402 0x90436342d983c2 0xb6435b86170d5e)) (q (w 0x52c00083f7034a 0x6964cb82750392 0x170c29b891512cd 0x71c1a4424189f2) (w 0x71e303864d0d4e 0x255c4ca82410ae1 0x17a40768abe8483 0x90438d86310ca6))) (q (q (w 0xc0427881c5038e 0x46452482b9057e 0x255c11a81e103b6 0x228c0bb81750a8a) (w 0x123c0e48275034a 0x130c25684ab08d2 0x52c05484ef096e 0x8ac20c842506de)) (q (w 0x22941388385072a 0xac1e485b1010e 0xae00083f7132e 0x2402043ca851339) (w 0x3fc0c140a99196 0x69651488e70082 0x42458665168d 0x22320e3c5b30b6e)))) (q (q (q (w 0x435d83c90a06 0xae2115c1c70056 0x5b4473890d1442 0x10944b484eb0256) (w 0x16c44468a4308a2 0x71c11584150792 0x71e01585b30b6e 0xada115c0ff030d)) (q (w 0x2a43b480ff0306 0x40c11540a99196 0x1b74537873e8457 0x90616487fe846b) (w 0x109213ac0b90d21 0x28ac12342c99416 0x40158b470152 0x37442d824685b3))) (q (q (w 0xb6433242ed8b66 0x16cc2db8b4705da 0x22ac27a42d98002 0xe141ef87870b76) (w 0xfdc1e4888d139a 0x1b1c360834b08da 0xbb635d86b50d7e 0xae407480d907c1)) (q (w 0xe1427784b7095a 0x2a7a054c0a910ee 0x16c41fb80a90256 0xbb424982270792) (w 0xac0e382d90002 0x3660ee81828153 0x69424981271056 0xd162d9813b111e)))))) (q (q (q (q (q (w 0xf242d8888d0152 0x71c00082d905da 0xd1417a40a98056 0x71c38983c9111a) (w 0x405486b70e22 0x123c054c02b05b2 0x4ec115821e838f 0x1404505888d11ee)) (q (w 0x104412382590546 0x71e0e386e50056 0x23f210fc9570409 0xf2423742a38002) (w 0xae4440899c85b3 0x4ac092816d121a 0xf242d88a9f0792 0xac0e382a305b2))) (q (q (w 0x1b044f38a9e8547 0x16c444686b50a06 0x40e383c90056 0x20ac42f81828573) (w 0x4ec15c81a5024e 0x16c444682a311ee 0x71c054802b0792 0x2a60b484248057)) (q (w 0x49e307815d0b95 0x91c0e3c3c90f4d 0x283c59842a38056 0x28a409d886a8573) (w 0x37437e83e311ce 0x376447885b087a 0x1b94151802b0b66 0x239c0208a2885db)))) (q (q (q (w 0xb8c51581a48083 0xbd63a58a6e834b 0x190c3848345826a 0xa8445743498d9a) (w 0x1cf432686070d22 0x14b43488ae086e3 0x2b8c1b88a6f0ad6 0x31c0cc85870692)) (q (w 0xafc074823d0166 0x20ac47b813b11f6 0x119c37e83e31452 0x121c06e848f086e) (w 0xa8c37282ed0056 0x8f615f877a81bb 0xa8c37281a501b9 0x37615180990056))) (q (q (w 0x3720d2c5b3111d 0x2aaa015c02b038e 0x3400980171082 0x12fc37c8319062e) (w 0xc5c3598321095e 0x6000802b0632 0x26da015c973024d 0x376000888304e2)) (q (w 0x49e26c84dd0e81 0x49c35484d50d55 0x23d40668182824f 0xffc06e42718526) (w 0xf24443850301bb 0x2dc2149c6f50e46 0x94c59742a38632 0x73c1fe8a6284a7))))) (q (q (q (q (w 0x130427742ed8696 0x189c16686bc8643 0xdde3ca87f686e3 0x10721f0c7890cfd) (w 0x1d4452e4411958e 0x9f452b4437826a 0x11264e786c28887 0x29d41118af30eb9)) (q (w 0x13e2233c0610446 0x2b4c17f446f85aa 0xa4e24482928957 0xe8c0cb81c5015d) (w 0xee429a877908ae 0x1fc063800f100a 0x2be1e4890b02f2 0x2524478841311ad))) (q (q (w 0x221c10580cd071a 0x1aa439180650aea 0xf2448582930886 0x70c20883028417) (w 0x221a1c6c4f108ae 0xc9447884cf0806 0x2bc2778a83071a 0x1aa410584910792)) (q (w 0x1eaa057c2930886 0x82e37a87230dfa 0x82c198882711e1 0xa4c05783c9110e) (w 0x225420288f0815f 0xf2437a8723110e 0x2be1e48425015e 0x17921c6c9bb09dd)))) (q (q (q (w 0xa4c39d830502ee 0x13061e48411015e 0x662267c3c90821 0x14dc5378b7f0892) (w 0xb5427c85c30ae6 0x100c20287430c5a 0x2cc06388c10c12 0x52c09d89430682)) (q (w 0x10941fb820b12f6 0x12dc47283a3110e 0x1aa437a84ef09e2 0x193c149873b0886) (w 0x130436c83c9015e 0x20142f240af899e 0x221c212820b02d2 0xa4c39d83c901a6))) (q (q (w 0x2be05784430d52 0x1cb209dc99902cd 0x146427340af815e 0x82e1288a3282cf) (w 0x852128c0d50d05 0xa4e0ee81151242 0x4e2224c94308ad 0x140602a84c19546)) (q (w 0xd400e81b70fc9 0x4dc1038205011e 0x9bc29b85530272 0x762b982ff05fa) (w 0x108a01ac4f10131 0xb54537408f93aa 0x6260c4842c840b 0xaf228ec16312bd)))))))))) (q (q (q (q (w 0xd722a2c2570136 0x20a22a8c113013e 0x6c22b8c37b091a 0x6c648e891f032a) (w 0xab60e782490559 0x13aa2bac48d0b65 0x197c3b2457d91ca 0x2354596459f81ee)) (q (w 0x179626d8a608b63 0x10de5b384370d6d 0xc0a304c2e112a1 0xb5c50a8a1b03da) (w 0xa0c255419f833e 0xf5e1eb887283db 0x23a255cab70dfa 0x2c3c330408f82da))) (q (q (w 0x9540cd8487128a 0xfb44d683f084ab 0x2ac1cd811e8c5b 0x18c64a184f0823f) (w 0x193e44383c901b9 0x15e231ac1510c69 0x267a332c0cd01aa 0x3dc360466d84f6)) (q (w 0xe4452b46798e2e 0x80e11182028d07 0x2e182800b0611 0x4ca10dca770435) (w 0x3ac54746a98f1a 0x117437641338266 0x2ba359c30d0622 0x28456a46bb89b6)))) (q (q (q (w 0x1b660f089788d87 0x1712372c1571641 0xb9a37ac22f0e9e 0x7c12c83c90822) (w 0x27a2388c03b0026 0x19ec22b83250686 0x2bfa1a1c24f04b2 0x95c0c28259159a)) (q (w 0x1f410f471581aa 0x460088342843f 0xd7a38dc1c30685 0x1822391c4030826) (w 0x122438546098826 0x1c4c0a88055165a 0x1cd431386d30bbe 0x6640fe823b0d76))) (q (w 0x45401c810307ee 0x9a4284848b01d2 0x65423e82e103b2 0x26c211dc21d0fb2) (w 0x96411d85cd0792 0x28ec3ec8715049e 0x23b890e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619790),(2,14794586003383372562438),(5,9298280515572252205216),(8,623997044361407767617895555249),(10,75264524470952838343073969),(12,657604719695413264),(14,71946493676246668789299004826024402958),(18,8412557571358731853959),(21,711654512695713825),(22,1859759),(25,299613830707999702000601530415),(26,127557845917879),(27,39881627086777164891029225775240962187),(32,1094478076094898315),(51,56523185741245613833986081),(52,932325396946477086),(53,788217906391629969),(55,932325396946477102),(58,932341339932188702),(59,96217939001479),(61,133605428519114),(62,1080969473349263407),(67,7969939295831846011032),(71,125357345972377),(75,65289816489413132611166344),(76,16644579511),(82,134704335896755),(84,14496817297),(86,544757696257681158551681302668),(87,1982578),(93,102815008759955),(96,932333094467477639),(100,824246703410618515),(108,7158178969948368552070),(110,8412710711890286280898),(112,76171514204273409065935028),(113,1445717610041507888),(114,27808651527870649867649046),(115,74054676251068184176828552),(119,837748703112060986),(124,7121168378860896116766),(128,1094495670428213395),(131,990912328639144093),(133,986388934379659398),(139,837756402579759239),(143,703175635050066454381190127628),(147,16644980918),(150,13758603409),(153,37781108803954885181751310),(157,41875103910411664124330974731784257675),(160,85222285762590),(176,87421711687819),(179,10589255339508490526746),(191,18943669410329915909079727572120764447),(192,79172421337167),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,4908927502814793152104576526303388),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(204,1425454),(207,869297544702107823),(208,4868357726708106529163214493966366),(210,133606367748243),(211,10847144912192706764806),(215,95668787273862),(216,41874576557865098696580131602163679366),(218,264943047090355745753244368913),(227,16980582643),(233,2150183021712667094620374800023562),(234,10994736881380184383498),(239,1058448728716075162),(241,12550856851),(242,1053944579064422538),(246,19647073926784454924361742),(248,16308953235),(256,2031845),(257,11142342363015744405542),(258,96718677764131256539545629),(261,12282405011),(262,100617260769454),(268,122105197422654854925770786),(269,37782289539703984942719001),(270,139104932995265),(271,747788326878469900157426458666),(274,86444025976190899132301334),(275,16912924796),(277,1022419930287661190),(282,792357796324581012256233742368),(285,626472924402846347040732201111),(286,57124143269711187126960142),(288,309519165923766780676683456544),(289,133605830647955),(290,1080963428250927248),(291,2031798),(293,11289920813158069854226),(294,11289920815357093109778),(296,118761148833927),(297,8965941876972485673080),(298,1094507213153018030),(301,1094498968963309715),(303,837769598330101906),(304,8929066404873044705419),(305,8929061901823508857000),(306,86446866482031630240448543),(308,76472970648196653763477643),(312,58639654561377445085495434),(314,86441110935733452277014553),(319,86742825904327642453377050),(322,1116978473857425467),(325,100615380688935),(329,542274261241364605049249054859),(331,1116992773347090489),(337,16376553667),(342,11585361481450729627674),(348,76473745663674068514472104),(352,10551749296938616569873),(355,5132051337498636936644635561001099),(356,1026942224095772829),(357,2031809),(364,136902218080413),(366,950373334385877134),(370,626466576730749234180510990490),(371,58639839069354977142194310),(372,106114617548957),(374,37782879876059936313434141),(378,10588940040805330313248),(387,1925166),(397,34458075586179676921987090),(400,136905506881749),(403,626472622208523650349258932396),(409,1292565532004139034),(411,113263121064070),(417,76171514195237072551698600),(418,279794096136885655473190289430),(420,39881018525342558964644665672843083798),(425,990912328303599755),(429,73148720008353628869181578),(430,8634062630277010899082),(431,1053962173263995018),(435,19647258394225192691089440),(437,130306826453197),(440,837755300987322429),(443,986395533261389980),(448,73450914538244491242438850),(451,1522279351851835410),(454,1121515066753458342),(459,1089990971155439762),(460,1089990970819895442),(462,12282192019),(463,8929206029653954936966),(466,16644243480),(467,1310873),(470,9298262516566905512115),(471,264946673867810079443064709137),(482,1026940025743884441),(487,3481903),(489,1121521666105114818),(491,13490135185),(493,1139547610224804000),(496,11621863147636018077725),(497,1139536064883138754),(499,8154447284910385840270),(500,711654513233231905),(501,9298280542513843830951),(503,986403780873633931),(511,1026942225773822146),(520,136905439772861),(532,794830954032359615985265115162),(533,824254949747802251),(534,1090000867967975594),(535,1139531116342124698),(536,13282196222757367775272),(537,136355213410382),(538,136355549462640),(539,86446239720617418101612566),(540,133606300934298),(541,1094495120471482569),(545,1982519),(548,131957033074838),(551,58035191543467790280687646),(555,131957033337000),(556,9150670557825929183400),(560,73147797450454318183530630),(563,34155069282441135797829663),(567,14020088509750529499165),(568,8855301932278463569979),(569,2515288693821595256373964144181282),(570,282280554095039643588122443794),(576,1117027414004433076),(577,1080994218401956011),(578,1135039063399309484),(586,8966144560946687983763),(588,9335151511563211866289),(589,139104933011688),(592,4612203982417885093917),(594,12215058456),(596,5132066196407620016681475903127746),(597,1139536063070675089),(604,133603213631654),(605,1139544862318362829),(606,8634067138824709456011),(608,14508844018487257410486286),(610,139104530219221),(611,1139544311555612853),(614,9335169527061367193780),(615,16712089789),(616,1135043461982617780),(617,2170465435547780508135207559380998),(625,1089973376687399081),(626,1121515067424448672),(627,15791237168294584082458),(628,87421711728782),(640,14508844018487257410486289),(641,136905372664009),(645,103366643605651),(646,14647012050793696149510),(647,14315123789751604543522),(648,1089990970483851399),(649,1012654900665982928595003260938),(650,15089887040847405711394),(651,1982659),(652,3514655),(653,3547451),(654,102815008792726),(656,3318029),(657,3449113),(658,986402128519151755),(659,3416349),(660,3514653),(661,3547421),(662,3383583),(666,16712106137),(667,3547423),(668,842270998598467723),(669,11806479192865622130720),(670,411078048925814595148352666896638757109794),(671,3186987),(672,788217906391629963),(673,14942313105852063088706),(674,842273747041968275),(675,14497095833),(676,16711418009),(677,11806479192865622065184),(678,96718234826097406861639709),(680,70730241049204429214081162),(681,3547439),(682,80273610948675),(685,711649014735487006),(686,3383607),(687,16712098005),(688,3383611),(689,1769667),(691,309519165923766777377276010522),(692,80273610948710),(696,995409330391179406),(697,3547457),(698,1859791),(699,106113543594126),(700,1080944184179867760),(701,15052993570294320398402),(702,9187577545777785454786),(704,3514715),(706,1292566082363998234),(707,864778000343957537),(709,986403780672577675),(711,702641815480746012),(712,1116972981198831736),(713,2957607),(715,34156139382775536758947882),(716,3416427),(717,3481963),(719,27506087995559712257204238),(720,103366643630123),(721,13577348635934797013040),(722,1715904447336759322),(724,75263601827462591728287792),(725,9335079443522806939842),(726,1099011912761753775),(728,534822439094622193466812350478),(729,1917155),(730,14497194187),(731,133605831188693),(732,11585118278274758623261),(734,3416445),(735,133605831123122),(738,10551893412126692425745),(742,1026919683100868776),(743,106115422879917),(748,8855491084563197567006),(752,1121521664561520797),(754,98967590600819),(760,684627416971264024),(772,139101979762861),(776,13577312604388730609711),(777,23879015370781403396653070),(785,96723215973969593341706272),(790,66499000698567076326113426),(792,136903694819478),(794,11806208973589243486237),(795,1135041812513587335),(807,1121521665366884546),(810,824241204979908742),(812,819735405792378934),(813,837749804301860922),(814,864771402066083904),(815,1292583126337929242),(816,8633923006042299809964),(817,927821796849270862),(818,1080964526017429616),(820,120960977616923),(821,4612172457219889520669),(822,1121528261295644839),(823,2312442300053332916468614301057042),(824,14496800913),(825,1080977173152661568),(826,1134987379708313724),(828,8855419042361449373723),(829,1135044011537268916),(831,12765561280206010277917),(832,972886384183664778),(833,14698569910),(834,777488611213829415970521333810),(835,1026941126128033995),(836,129361814882671981582589978),(837,819734304602578998),(838,1080977172481572918),(840,10551893420373096783894),(852,10588994080701652656157),(857,199027308986435),(861,1982567),(865,8043586647342552670351),(876,1058449279075737739),(882,10551830369978246414353),(883,133602944999571),(887,119311240364152),(890,279798327561780294207553093649),(894,1139536064882999490),(896,16644915306),(897,927840490828922958),(899,100617260425262),(901,16242032718),(904,616550663598500932342078627979),(906,842273747645948042),(909,623997044287589266125665755313),(912,846779546028318867),(913,1139539363417907338),(918,2031858),(922,16242262122),(931,133605361385670),(932,864786795631353905),(933,2629919),(934,8966135552099978002614),(936,10551947470165694996502),(937,19647110820264355939139598),(938,3383599),(939,981886980193509403),(940,8855306445777454497936),(941,37783211921949166198521888),(942,11806425149669892284448),(943,1139547611231764658),(945,12281339927),(947,11142315338119512449038),(948,8965991420966902775942),(949,96217938968721),(950,14630723674),(951,100615985512590),(952,14508844018487257410519054),(953,1445688469694529562),(954,8966104024703361974466),(955,995401079087382592),(957,19647258394216945615552526),(958,13490192537),(959,10671562894),(960,87971601793177),(961,132504104542368),(963,3383643),(965,3416379),(968,1139531116141191322),(970,878304192523108507),(971,14765744323),(975,76472970792326687528386754),(976,1121529912374952103),(977,932347937941610635),(978,9335079443522001625282),(979,139104933011672),(980,106115422896301),(981,76171514204273411415015624),(982,616567589962103749681261846681),(983,702645114417717281),(984,87971601719431),(985,788217356300238987),(986,842269348257251467),(987,1597590),(988,932341340804694166),(989,132504104698031),(990,1139547611231699122),(991,19647258394225192422604814),(992,120407261962387),(993,3416411),(994,2744607),(996,133605159592083),(997,990912328639307915),(998,1134992872366907451),(999,837755299443515453),(1000,96718234826095207838384153),(1001,14508844000472858901004302),(1002,837756402579324955),(1003,8855121781696299016225),(1004,2040037),(1005,102816619348115),(1006,3481969),(1007,3383659),(1009,19647110820272602746191886),(1011,9334921798841735151766),(1012,11142315338119445266446),(1013,19647258394225192691040270),(1014,114852565058373786924490781),(1015,9298244486775166017692),(1016,9150422825756194070571),(1017,932333094467453063),(1018,927841586380193809),(1019,14698438810),(1020,106113543651478),(1021,44131105699797613446176793),(1022,1080943079768596527),(1023,14020088508102268911676),(1024,16711901389),(1025,118761148981398),(1026,13893181590),(1027,14497259731),(1028,1878069771875614780),(1029,133605361270938),(1030,1026942225773961410),(1031,7084252354570109820987),(1032,1026942225169875094),(1034,125358889861314),(1035,7084401006900703273116),(1036,115462613680263),(1038,7084387452663326171179),(1041,100616052662419),(1042,2039968),(1045,1094477526070542490),(1046,106115422855322),(1048,87421510361227),(1049,1094477526070509718),(1050,133605361385622),(1052,1094498968963555482),(1054,14094508182),(1055,120410617782426),(1056,1094498968359362743),(1058,14765531281),(1059,1292566082363932698),(1060,16711827606),(1061,139104597278893),(1063,11806479192865420607517),(1064,13356005721448725102666),(1066,120960776151199),(1067,10551803340134145040406),(1071,8966176068551893532811),(1072,1292601820317450300),(1073,6715326495144419672203),(1074,106114214789265),(1075,97318457368710),(1076,139101174235293),(1079,932332544376094859),(1081,14496768145),(1083,14497235079),(1084,1139547611030003880),(1085,37781330205425513064038426),(1086,122407096840658888262115334),(1087,1802273),(1089,972892982059008194),(1090,2040052),(1091,2040028),(1093,100617260744872),(1094,1026942224498704541),(1095,133605830877331),(1096,927825095786635288),(1097,1139547611231781084),(1098,1026939475719635101),(1100,4612208486017445355549),(1101,129207314825421),(1102,131957033336999),(1104,9298276039463033012434),(1105,14497095839),(1108,1745056),(1110,113810192195719),(1112,19647258430245742634549270),(1113,14497136663),(1115,1445724207648178236),(1116,12765709898993713274909),(1117,41875550224940676663520618621694238746),(1118,133605360787591),(1119,118761349963929),(1120,1089990971088339142),(1121,1058466873409495179),(1122,1139516821147566234),(1123,1135043461982617789),(1124,9335115471767922434203),(1126,1058449279075721355),(1127,14765531293),(1128,842273746773524627),(1129,134706416558269),(1130,1769565),(1132,136905506881717),(1134,119311173083314),(1136,76473745663674071132086466),(1137,9335169527061702738093),(1138,1049457474527674562),(1139,1094478076094898330),(1140,1094477526070575272),(1141,932347937874485393),(1142,1139547611231813809),(1143,139104932790485),(1144,1121529362753642697),(1145,282280554205729115229634494482),(1146,100617260753031),(1147,133605159788691),(1148,1121529913046376658),(1149,133603213631638),(1150,12483739706),(1151,1094493470600011923),(1153,1974318),(1154,133605831155925),(1156,6899902026121131114550),(1157,14496686215),(1158,1094478076094660755),(1159,601707171482019217629267410998),(1160,1121529913046163637),(1161,103366643761299),(1162,10551947455322220896270),(1163,113813010653319),(1164,76472970792326687394119834),(1165,19647258443765338347929626),(1169,873796744135131270),(1172,115462546571398),(1173,133605831172274),(1174,133605831172277),(1175,8966135553747634798738),(1176,11806208973588706598929),(1178,102815075917971),(1179,5866749245605387747352),(1180,986376289995858059),(1181,73146875099734884410867846),(1182,8855274904080005603375),(1183,1876088),(1184,132504104689837),(1186,1974499),(1187,14020647011082119643196),(1191,16912449657),(1194,711647911263723535),(1195,927828394320977935),(1196,13825917006),(1197,16107618416),(1198,12886392896),(1200,1914091971288039472),(1201,7600896314770914394139),(1202,8855274911783164182555),(1203,12215107614),(1205,7600923336362504347663),(1208,564559297937638673671957897362),(1210,986391134678106271),(1211,788217906391597191),(1213,133055739748507),(1215,1080950781651836958),(1216,87971601817747),(1217,125358017364128),(1218,1094487969216225414),(1219,824246152782233734),(1220,1121521666105172172),(1221,824246703410528401),(1222,986391685037899935),(1223,1139547611231781052),(1224,927825093705531409),(1227,1135028616763613340),(1228,1135026966354985116),(1230,7969939295830436675730),(1231,136905574187175),(1232,9298280542513843822759),(1233,1769505),(1234,13577348635934797389872),(1235,14497095825),(1236,139101174456496),(1237,1121528814205739184),(1239,16241639454),(1240,136905372663977),(1241,100066162171934),(1242,12765628834750780792858),(1243,73148055839995284340457672),(1244,12765561280206010277919),(1246,1103497919666249878),(1247,1121515066954801302),(1248,139101174358189),(1249,1089973376687440038),(1250,1026932878246936729),(1253,842273746303697030),(1254,16711827657),(1256,981870484633411611),(1257,14698152093),(1259,14765252753),(1260,115460466196614),(1261,9298276039463032750258),(1264,110514274779194),(1265,139101174407344),(1269,1121530463741468822),(1272,1116971880479072335),(1273,15704965226),(1274,1026940025676824736),(1275,13087727775),(1276,12765628834200420999194),(1277,13355924648408021327914),(1278,6715326496793754263686),(1280,37783211917454912755327005),(1281,1121529364297031849),(1282,8633945524040772264110),(1283,12282380441),(1285,1026942225639555229),(1286,1094477526070599854),(1288,8412557571359201657000),(1289,8412526040113757872262),(1290,106115422871725),(1292,1121521666306441410),(1294,87421308977176),(1297,134156727894235),(1298,133605361385607),(1299,1058466323049701515),(1300,1094478076094898346),(1301,133603213631623),(1302,824245603361079320),(1304,8855148803289835233310),(1306,8966135552648190288023),(1307,9298280542513910939817),(1308,12282282119),(1311,1139513522210095258),(1312,133605361016971),(1314,2398346971400487747601),(1315,810742502202212376),(1316,1026919682631098536),(1317,80273610948723),(1319,1491059),(1320,1139516821147631786),(1322,80273610948663),(1324,8633913996085943459883),(1325,711654509138894875),(1330,264946673646399610962649014289),(1331,1094500068474699926),(1332,133606300934345),(1333,16980312221),(1334,12322780866295170981919),(1335,11806425149670160719904),(1336,10588723865274101784601),(1337,1621361843598065703),(1340,2398328957001978265617),(1341,594267439737468380210417491995),(1342,309517351981630540618521722909),(1344,138555110088899),(1347,124806113878154),(1349,106113543651470),(1350,932341340804661275),(1353,103916131229862),(1354,16979828889),(1355,11584825526706189361181),(1356,1139547611231649980),(1357,1121521665232617632),(1358,1121521666239250592),(1359,1121521664561250461),(1362,873796744672108682),(1363,878307482668359705),(1364,8855491108757352857742),(1366,13577348638134156230704),(1367,86441553765684210439553055),(1368,1032515441575152628214060523546),(1371,14765203601),(1373,76169411027718040785748122),(1376,14508844000472858901004305),(1377,16644964464),(1378,1002758937318736161087940681743),(1380,1116972981198831731),(1383,7158160957197448724614),(1384,1026921332435419304),(1387,12214992912),(1388,136351656935452),(1389,309517351944682983435171766286),(1392,16644292638),(1393,16644571200),(1395,981871590655615111),(1397,8080601748622762098766),(1399,873798942822842502),(1400,9150639005139001606187),(1402,14631223386),(1404,16644685902),(1408,8855491110951476633678),(1411,1026919682966642856),(1412,10551803340134145040398),(1414,15237573604870793191453),(1417,8855491099955487432747),(1418,15704416362),(1419,8855364976073895190575),(1420,1134986279256989775),(1423,981870487519322139),(1428,1089975026156232870),(1430,264946977058585738679398121486),(1431,810746350761476216),(1433,8965959893569615552647),(1434,115462546841750),(1435,131957100494895),(1436,5801279234161443803717103689916438),(1437,9298276039463033053394),(1439,1121530463741747368),(1441,1121523864725569715),(1442,100617260695599),(1443,16644522042),(1444,708167595791243854139286085654),(1445,124806851911818),(1446,9298212957725321977899),(1447,8929197011461798740118),(1448,113261979811987),(1449,8929251073900189802646),(1450,16107069552),(1451,16242311280),(1452,98968060395688),(1454,1139547611231699095),(1455,869298094457897134),(1458,16241590296),(1459,86446239585456102966550550),(1460,16913465468),(1461,16644784218),(1462,133603213631647),(1463,16644177936),(1465,594281947880267333963476230187),(1468,10551947454772330766350),(1473,8412701692593316241553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2427783ad0839 0x8ee069823b0e73 0xd4a39dc7110e29 0x13c427683d311a6) (w 0xa4c0fb85cd0386 0x96408a82e70e76 0x1c540098007049e 0xe8c1cc42938fb2)) (q (w 0x13bc27888e505cf 0x4c12c82930792 0xa4e0cc82570e2a 0x19ec388871b0429) (w 0x8ec144824f04b2 0x2a6a1a9c71503ba 0x4c12785cd0c12 0xe8e0a587d90e2a))) (q (q (w 0x132427881c5012d 0x52c2c3853507b2 0xaec1b98482812f 0x105c0818509025e) (w 0x93c1d18097119a 0xc14069823b0e2a 0xf4c21343738296 0x40c446812f009e)) (q (w 0xf64073412f8026 0x71409785870a6a 0xd0c0a587d908aa 0x93c12c83730cf6) (w 0xc1411d80d30e2a 0x7840c440e78296 0x6260ec81fc825f 0x13bc27e812f0925)))) (q (q (q (w 0x221c20b86fd07aa 0x1c5400982590e72 0x7fc3ec80d30476 0x10b424941c58526) (w 0x13bc1e9836906de 0x221c3ec801311a6 0x8ec14981ff055e 0x7160e282590e2a)) (q (w 0x76634887c514d9 0x22141e483ad0841 0x25c13442938296 0x1c54127829305c6) (w 0x39c15887d901a6 0x25c462800a812f 0x52c07382af0562 0x39e12c84ce812f))) (q (q (w 0x19ec073871b0605 0x39e127823b04b2 0x107437e840311e1 0x4c12c80e70792) (w 0x39e3ec81c50e2a 0xd0413480370ae1 0x107427e86fd08aa 0x22141e484f10822)) (q (w 0x8ec07387d90026 0x1c540e28259049e 0x192452285de806f 0x96415f86bb0da6) (w 0xec01e82bb00ca 0x39c0cc87150166 0xdc1a981c501a6 0x11c1ab871284d3))))) (q (q (q (q (w 0x63402581c910fa 0xb4c07485df0a7a 0x1b9402e862705a2 0x7410282fd026a) (w 0x16bc2b985530a6e 0x1c74111846d092e 0x1cc432486e90cce 0x1aec5ab87350da6)) (q (w 0x2cc13e83430366 0x19ec22380970e2a 0x34c0738199049e 0xd4c0e2848d04b2) (w 0x76134823b006e 0x268414840378522 0x93c12c85cd146e 0x6a45684047803a))) (q (q (w 0x1f64568404b833e 0x6f447689c280bb 0x39e0ca888a812f 0x262a0cfc9570fa5) (w 0xb6c00541b382d2 0xf4c278400b860a 0x28540d48a10838b 0x276211dc291051e)) (q (w 0xa3c4f581ad014a 0x190a134c0990522 0x854029813f0266 0x4ce05982490512) (w 0x34c4958b670c85 0x12dc27b85c30a6e 0x16cc099828d133e 0xafc0f9848f1602)))) (q (q (q (w 0x384387861f0296 0x270417483090606 0x2cc04c819b0462 0x1aea070c6b504d2) (w 0x267c38287030986 0x4ce07080990352 0x25c41c68277167d 0x27437087d90466)) (q (w 0xbc2118c099051a 0x123c2d98b5d02e2 0xc241818a931652 0x26407081330462) (w 0xd2070c49104d2 0x26444581bf0792 0x7dc12941338512 0x219418283091652))) (q (q (w 0x2640bb828d09c2 0x8ce25f84988463 0x18b4166841b0b51 0x19340d085d90c1e) (w 0x9a6354885684a7 0x172431481cf0a01 0x94e0a5825304d2 0x1f4c299844112c1)) (q (w 0x18ec23680550272 0x1b0435e86bf0ba6 0x194a129c14b04a6 0x9de5a685e90a02) (w 0x26412980a51109 0x5c404e82490166 0x5ac129c27702d6 0x9144e1848d0466)))))) (q (q (q (q (q (w 0xa340598303042e 0x66409982310132 0xccc09a42178296 0x28c449e8a7b16e6) (w 0x52c12480b304a6 0x16cc5ae816b02e2 0x85c594848d0132 0x6640998231051a)) (q (w 0x8ce1e484e4842f 0x4cc11882170eb2 0x7dc59741338132 0x2641e489be842f) (w 0x94e0b888688463 0xa4e18481bd0eb1 0x85a099c1330461 0xc14184886504e6))) (q (q (w 0x1a14387421789c2 0x81c0d189c311da 0x14bc299878b079e 0x187c32189571612) (w 0x2640a5817102d6 0x6640998b170d6a 0x178417842d381c2 0x2ca40fb81c30936)) (q (w 0xb4c18287590526 0x38409986e10fb2 0x2c220e1c2490132 0x190c4b189570b0a) (w 0x5c40b582bf0c3e 0x1ad418483030296 0xb4c12281c285a7 0x3840cc81330492)))) (q (q (q (w 0x5ac0cf86428387 0x68c149814b033f 0x70c147828d0166 0x3840cc8133162e) (w 0xc2410b820c8267 0x264070813302ee 0x52c58b819e81c3 0x92405982688267)) (q (w 0xc120cfc28d0522 0x122407041c39526 0x38410e8098842f 0x5411c8702848b) (w 0x9a63c183050612 0x1e2c34282491115 0x190c4ab8b090a5e 0x5c40b5861f0fde))) (q (q (w 0x264134814b02ee 0x66407082450e1e 0x38424582170d6a 0x2d7c506801081c3) (w 0x12c14640118606 0x1f6450a823b003a 0x85e07080990097 0x142201bc0370519)) (q (w 0x18240fc882d16a6 0x268416d87e71352 0x26401b87d9003a 0xb6c1f5423b81c2) (w 0x4cc2468a050cc2 0x8ec3d4828f0166 0x2c0bb82170332 0x38404c80370346))))) (q (q (q (q (w 0x1ea41e487a08267 0x26401b813304b2 0x251451a413381c2 0x1f6410e8047051e) (w 0x4cc4a080370f42 0x1eec106421781c2 0x280c50982d70606 0x25040238025042e)) (q (w 0x3843ec821d006e 0x39a070c0990266 0x26c2073c2590916 0x39c3818af911ba) (w 0x2514420848b04aa 0x20ca073c2590912 0x2cca013c029004e 0x7cc28540218042))) (q (q (w 0xc5c42041338a8a 0x142c0f9c183030e 0x2a1c42042179452 0x3c2a2809f0266) (w 0x11a4554423b91f6 0x1bfc5158aea848b 0x54409a852f1562 0x1b3430f870f0c86)) (q (w 0xb7c55d80e9057e 0x3840cd82e104b2 0x9a4248888a84d3 0x34c12c81950166) (w 0xa8c2d681ae84d3 0xa4e0cb827b1526 0x16cc0cc848d0691 0xb1c12242a3805a)))) (q (q (q (w 0x12c41da843d09fe 0xbcc2c382a31082 0x38408180430076 0x39c13482bf0166) (w 0x3a412c829316da 0x91647d80c70566 0x12440aa83450331 0x15e42ad86630be2)) (q (w 0x3a406382450cba 0x2cc11d80e701c2 0x9165b682bf11f6 0x16cc24982dd1081) (w 0xf4022885f03ba 0x8ec122882b03e6 0xf651580e711f6 0xf40208a2b042d))) (q (q (w 0x100c50c403d91f6 0x91622a888a81cf 0x522134c34d06f5 0xe2448c407980f2) (w 0x6ac01b4293864a 0x18f40a785d48357 0x1bba151c02b0c32 0x12fc25742b38786)) (q (w 0x956245825485a7 0x1a0210bc041042d 0x38422742dd8ac6 0xb8e3e584bc85bf) (w 0x1542174c3fd14f9 0x5cc1d34333801e 0xa4e19582928687 0x23921a2c5631105))))))) (q (q (q (q (q (q (w 0x4c459c43498ac6 0xb9618982e486a7 0x74a033c14b00cd 0xf643d6417d82fa) (w 0x3762b180dc83a7 0x18c2097c8cd025d 0xecc2124313879a 0x1b41bd8169028e)) (q (w 0xe260668b5086e7 0x2892097c6d9025d 0x88428043a387a2 0xf562018ae6875b) (w 0x150a208c1150a71 0x29921fcc3fb07f2 0x25c04c43fb82a6 0x5ac07c4097832e))) (q (q (w 0x17602e809881f3 0x2644f181c71385 0x17433681c2887b 0x264182830903ee) (w 0x2620e1c0990466 0xfdc43042338792 0x192444383710b8a 0x111e39885df0faa)) (q (w 0x1aea227c37f01c1 0x2274234c99714d2 0x17242f4819f110e 0x12dc22384f1089e) (w 0x5dc0b8823309de 0x2640e1814b02d6 0x3840e180f901c2 0x221c234864e81f3)))) (q (q (q (w 0x138449f83c9006a 0xdd40e181710132 0x3e4077403581c2 0x3be0e1817701c2) (w 0x3bc37980350e55 0xc0c16b805c806b 0x12c00840ef8b9e 0x13c2008c0350132)) (q (w 0x3e60df804b8792 0xdc008830101de 0x4604c81c3006a 0xbac21e80f900b9) (w 0x4418189e31352 0x270413140358132 0x23b404b887900ba 0xf5428440978132))) (q (q (w 0x27040fc88c510ce 0x5ac265805d160e 0x2c16d899f037a 0x24fc01a8097006e) (w 0x264008825309c2 0x172008c48b0017 0x1e0c18481f7002a 0x560058099060a)) (q (w 0xd600582370419 0x26414483c90719 0x2c11f823900ba 0x11c1184097806a) (w 0x24fc11c8035012e 0x2c04c821d09c2 0x24fc4a08046806b 0x264005821d09c2))))) (q (q (q (q (w 0xf2406e8886808f 0xdd424e8451012f 0x7ec07084e1127e 0x9cc0b8804705e2) (w 0x5401a8303043a 0x26200ac0990016 0x9ec44240478096 0x2c023845300ba)) (q (w 0x2e04c80350606 0x2c0ca80111115 0x3340c8400b802a 0x10a417e401181aa) (w 0xd607b89f8802b 0x11e1ca825d0969 0x1c22025c4df0cb1 0x86a02ec64d00c2))) (q (q (w 0xe1445c4099870a 0x185c16a86c681c3 0x1b0c2b840ef8f9a 0x158c3d283b681f3) (w 0xdcc4fa8424833f 0x61c25a41bd9332 0xee41f889230136 0x1ec1c8887706b2)) (q (w 0x11d4001817c837f 0x17b415086508007 0x70e0698a2c82fb 0x15cc3ee85a305f1) (w 0x13ea106c5c30b82 0x4b44c1421b8b4a 0x2014446841e8463 0x57c2f681c30796)))) (q (q (q (w 0x8843f5814b0056 0x1a40cc85cb039e 0x1904323805300ea 0x13e43af86528057) (w 0x92c019826d0ca2 0x92404980050aae 0x15842de82a70556 0xd9c2b5856d0036)) (q (w 0x73c11082fd0fd6 0x192c24f86330c7e 0xce2488198800b 0x223432984890341) (w 0x190432383ff0dfa 0x5e420b86528127 0xef400280c7058a 0x172c0cc8379091a))) (q (q (w 0x18f413e806900ea 0xdd401e863b0016 0x9442ad803107ee 0x194a002c14b11ee) (w 0x88c570854b0f4e 0x26cc01e82df0c76 0xd1c1ef858d0ae6 0x15c41c283950c8a)) (q (w 0xdd41db874706f6 0x1934248819907ee 0x10940a586490912 0x24c01e89b280d3) (w 0x66432480690662 0x1a61ba8491091a 0x18f431d80ef0055 0xdd4005803d034a)))))) (q (q (q (q (q (w 0x1bf424689670c96 0x19041ff8001111a 0xf24034402b8c8e 0x1431c406995c2) (w 0xf1c324898309be 0x191c034802b0646 0x13c457040058c82 0x41ff83c714d2)) (q (w 0x163208647000a 0x7e4284402b935e 0xd04460406983ee 0x103c0ce85170dfa) (w 0x100c0fb81f9131e 0x185a034c4f100d2 0x274435b80ed14b6 0x24e0ab86f480eb))) (q (q (w 0x244c42582e71091 0x14240fa82b7003a 0x1e5c07341a185c2 0x1204304819d0342) (w 0x3e2073c84b0336 0x20440cf83b301a6 0x103c1cc8609033a 0xb8448982bb056e)) (q (w 0x39c20b840303ea 0x340d7803681f3 0x6860ce819507a6 0x1f6c0cfc2e7033d) (w 0x6840ce80e70806 0x3e426685050922 0x70e30482e10336 0x6840e18133033d)))) (q (q (q (w 0x3e426685050922 0xb84304819d0336 0xd6a07cc0e70806 0x182423c81db025e) (w 0x4be073840305c2 0xe41e980690311 0xb84304819d0026 0x7f410780368267)) (q (w 0x4cc08c876b00a2 0x75c15b82bb003a 0x66c26684930e42 0x100c20b82e10c12) (w 0x14607c812f01ce 0x1cb415b801d13d5 0x39c02884fd03ea 0x26ac37e405185c2))) (q (q (w 0x122c0d080690ac6 0x39c02888e308fa 0x1461708609033a 0x10411d8a2b03e5) (w 0x10617080511452 0x7ac045826b0cdd 0x48c09082fb05fa 0x2028c52b0ae6)) (q (w 0x244c240699016 0x39e0058ad68117 0x1440ad85350b8d 0x2b5c2ea85dd04fa) (w 0x13e425b84a316de 0x1e1c28d85bb0b72 0xba407889b50b1a 0x39c2ea82d507fa))))) (q (q (q (q (w 0xd8c1b2845c80a3 0xb0c3b9863481cf 0x46626a86da81f3 0x1ca2090c3d707fd) (w 0x12243958241091a 0xf4c1fb84250296 0xb5438f86eb0802 0x101431384030e62)) (q (w 0x1a4405983128247 0xdfc2ef81690c92 0x52c102856b0a5a 0xf4c3138731084a) (w 0x1014201871f0dd6 0xffc20081230e0a 0x1caa091c71f0dd6 0xffc1e981230a06))) (q (q (w 0x48e38f86eb0802 0x189a097c0f707c9 0x1d42099c73105aa 0x2d0a0c4c53b0e96) (w 0xf34148828f113a 0x122412880d51032 0xb842058508833b 0x944d083d308fe)) (q (w 0x222c12880d50a22 0x340d58a2b006e 0x12443ec819d0912 0x67e06a8818833b) (w 0x686283884b05dd 0x268a0e1c1510c49 0x70c32341eb8796 0xd0c15141c38da2)))) (q (q (q (w 0x5442c741f58b0e 0x2cec43b41f98cba 0x81626a862e83fb 0x83e21283e30845) (w 0x9fa119c27d048d 0x25143a64237858a 0x91c15283c90722 0x8e626e80af04fa)) (q (w 0x2bc11c84890001 0x221c123423989ba 0x8e611c827d0477 0x20042af89cd0659) (w 0x91c26e80af0722 0x137c375871f04fa 0x92c00088868497 0x9f412384dd015e))) (q (q (w 0x71e0e380ae84a7 0x98e13e824709ba 0x91a135c0b90ea1 0x27ca136c27d110a) (w 0x8e44ad846d091a 0x137c131873104a6 0x88c019425384fa 0x2c7c117801484e7)) (q (w 0x97c3698ad706e2 0x1f240b5816902c6 0x2bd411c895b054a 0x130c13187310496) (w 0x10940a5841d07ee 0x9f4136824709be 0x1d4200ac4dd015e 0xb1411b875b0506)))))))) (q (q (q (q (q (q (q (w 0x12dc26f82630e62 0x92c57a80f704da 0x14dc135423784fa 0x5d427a84a50b86) (w 0x192411b86d304a6 0x10941fb814b002a 0x1cc41258af5083a 0x9b425b84df04c6)) (q (w 0x9f412383c904fa 0x176c02885c8802b 0x3260b180c880a3 0x8c2035c16900d5) (w 0x6b451c423182de 0x8e601a8718846f 0x124449580950e1a 0x92413381bb08ea))) (q (q (w 0xbf417d81cd0fe2 0x1f0c2b582ab0552 0x1c94297852d0f16 0x16cc36d827d0e82) (w 0x1cdc152800b0ca2 0xe141c88238812b 0x8dc27389290b02 0x194438680610332)) (q (w 0x122439e42398e6e 0x1b6c248868f14de 0xaa42b0856b0016 0x4d405982390ec6) (w 0x194424f8095026e 0x10bc45040958e5a 0x18bc38c83911072 0x8e607480eb01ee)))) (q (q (q (w 0x1c3439e823113e1 0x1c9c37c84910916 0x2c36d82c30c5e 0x19442d98239012a) (w 0x8e620b8422812b 0x92e3be83ff0845 0x1502129c36508e5 0x5d44e2425f81f6)) (q (w 0x354066865c84c7 0x8c42e3426b8016 0x9ee1e483a484db 0x37213fc8870749) (w 0x9ec300827f0a06 0x2642141c489074a 0x9c1de4289866a 0x17c430186bb094a))) (q (q (w 0x9e50e827b0212 0xa9e48581e30ca9 0xa9c2f987c90885 0x9ec50e80270292) (w 0xb5e48585f0854f 0x9ec0138149054e 0x1cc4c84027943a 0xa9c4e584a4854f)) (q (w 0x1c08688310b8e 0x9e1418607004e 0x15ac3c388d50cfd 0x17f42f5822f1262) (w 0x43c07d85c7070a 0x34c3b781b30772 0x9c2fa85f7094a 0x9ec1418607001e))))) (q (q (q (q (w 0x18c0398890854f 0xa9e1418607054e 0x2bc26e8b4f0be5 0xa9c50e802704f6) (w 0x1f2416b402783fe 0x1ac3dc889085af 0x9ec16b80270332 0xa9c50e82830c0e)) (q (w 0x9e1538a1d0292 0x17c2035c27b0151 0xef41dc80a30512 0x9ec50e82830c0e) (w 0x1ac2e38027054e 0xb0c53585ea804f 0x9b2035c5f704f6 0x17e4300858702ae))) (q (q (w 0x9b601385ed0bee 0xe1444383f71371 0x2cc26b83b90c16 0x9c2f685fd0ea2) (w 0x180c13d826d0bea 0x4d2144c7870a5a 0x10ec05983ff0cd2 0x14b41448391106a)) (q (w 0x17b413d85f90c02 0xa261368b65004e 0x152c537806b0c19 0x17dc11182890ad6) (w 0xa0c303826d0bea 0x9b6162894680d7 0x13c2035c06b0065 0x107406e800114d2)))) (q (q (q (w 0x180426b860b00d6 0x1ae5b2860304f6 0x1ffc53783070c09 0x14bc29685bd0ad6) (w 0x10140598587026a 0xa0c303827b106a 0xfdc01385ed0bee 0xdd401e84a481bb)) (q (w 0x1ac06e82838002 0xa0a06ecb650c1a 0x17c2141c06b080a 0x289447b82590822) (w 0x21c0ef83328513 0x7640cc8289133a 0xcc405983470bf6 0x20d41ff880b065e))) (q (q (w 0x3b42fe87470722 0x17e430085eb0b0e 0x3a403580270bda 0x3745b2828304f6) (w 0xb5414185ea810f 0x2d9430685f7010e 0x245c2468722810f 0xf406b8179000e)) (q (w 0xdd447f88051306 0x1bf42018b650002 0x18040438413082e 0x1ac013827b0bf2) (w 0x1f74556402784fe 0xbf4106856f09ee 0x9c00584a480d7 0xf4c190832c810f)))))) (q (q (q (q (q (w 0x5e649580ae81bb 0xfc20efc0b9010d 0x211c584420d8806 0x53e02a80eb029e) (w 0x1e5a13fc4b5015d 0x46c54542838806 0xf241a242898aee 0xb5e18b831d054f)) (q (w 0x2114194832b0831 0x22c05742df837a 0x70c0a58b828117 0x171a0e1c5870546) (w 0x17b2170c5cb02aa 0x55e170815f02ae 0xb8607b82c50551 0x2ba173c3c91145))) (q (q (w 0x12c405742eb8722 0xbe625780ae85e3 0x2ba180c4b3015d 0x127c1cc43098ed2) (w 0xc8625f80ae8627 0x2ba194c38b015d 0xe54057432b871e 0xd1625680ae8687)) (q (w 0x2ba12cc259015d 0x202c057425d84ba 0xd8e42080ae86b7 0x2ba1b2c839015d) (w 0x224c05743719142 0xe2e41980ae86f3 0x2ba1c6c49f1181 0x1b9c057438f898a)))) (q (q (q (w 0xe562db80ae8723 0x2ba1ccc5bf015d 0x238405743a58e8e 0xf5646c80ae8767) (w 0x2ba1ebc8e9015d 0x10ec057440b920a 0x107e24f88f0881f 0x2ba080c101015d)) (q (w 0x127c49d4429925e 0x10f649680ae8877 0x982221c911015d 0x243c0574261893e) (w 0x113e24f897a888f 0x2ba1f5c49f07d5 0x1ef40574451921a 0x11764ed80ae88a7))) (q (q (w 0x2ba234ca25015d 0x28ac05744739446 0x11e651480ae88eb 0x2ba23ec4b9015d) (w 0x2a04057447f931e 0x120e24f86368903 0x2ba193c49f064d 0x10e405744939482)) (q (w 0x126653380ae8873 0x2ba216c49f0859 0x1e9c057449b9532 0x12b626380ae893b) (w 0x1cb2257c49f1341 0x127c38544b1893e 0xe061c080ae8967 0x2ba25ac49f09c5))))) (q (q (q (q (w 0x223c05744b991f6 0x96e12d80ae897b 0x118225fc775015d 0x7c40574461893e) (w 0xe7e24f839e83e3 0x2ba163c2c7015d 0x74c0574495892a 0x90e12180ae83a7)) (q (w 0x2ba093c49f024d 0x1ec05740018002 0x130e24f87aa80f7 0x26da262c82b015d) (w 0xb4c05744c7893e 0x13265ae80ae85a7 0x2ba265c8e7015d 0xf4057425584aa))) (q (q (w 0x7ce0f980ae807b 0xe5a10bc217015d 0xe8c0574397893e 0x8601080ae8747) (w 0x2ba24fc8f9015d 0xae40574005800a 0x6fe0df80ae8573 0x2ba034c069015d)) (q (w 0x11c05741a5834a 0x25604a80ae808f 0x2ba266c835015d 0x22f405741fd83fa) (w 0x2be06e80ae899f 0x1b0206ec121156d 0xf24123412188e2 0x6b401482dd08e3)))) (q (q (q (w 0x411d42dd800e 0x34416e829089ab 0xb7426a8a4f05bb 0xb7603b81110922) (w 0x138e22880d90575 0x2422272c2e70595 0x424086898714aa 0xbac1ae410985ba)) (q (w 0x4a413c80b086bb 0xee405380df0756 0x24d412e84510686 0x13742b480a78196) (w 0x2c608482dd09be 0x29a06fc9870cb1 0xaf2094c109149e 0x4a412b88d10422))) (q (q (w 0x2c406f80cb0292 0x6c2058c10905ba 0x150403884e502c6 0x10ac0ee82bb057a) (w 0x4a616e81090162 0xb40a4c4c9048d 0x4a421587b504c2 0x16e2016c1090162)) (q (w 0x3ec3d940b187c2 0x4a626c82b28213 0x293a108c19710f1 0x12ac2e842578016) (w 0x49e1e4812684c3 0x1a8a13cc16313a5 0x2a216ec6ab09ae 0x5342e8863907c6))))))) (q (q (q (q (q (q (w 0x17cc20b861502b2 0x98a1d5c6990d42 0xeac34c86a10826 0x1a840ae826084c7) (w 0x98c34a415d8d32 0x18520aec3ab02ba 0x57643f815d082e 0x2130c3cb084d)) (q (w 0x100416f88a3024e 0x49e0a5815d10fe 0x21fc0ae88a90831 0x2a2093c14b024e) (w 0x1a8409383ff078e 0x17ca093c87f0d32 0x17440ac815d874e 0x49e0a58615024e))) (q (q (w 0x18540a681eb0be5 0x572093c1270c72 0x49c34a814b02b6 0xf641ea41278c2a) (w 0x98e54f824682bb 0x52c16fc6990d42 0x1a841184127824e 0xb2446743ab8d32)) (q (w 0x58c13142c982e2 0x22da131c6990d42 0x1ab4236854b058a 0xf5609384b70642) (w 0xcc434e88b30ea1 0x14b420e888d080a 0x8bc2a5856b0792 0x18e409386990d42)))) (q (q (q (w 0x1a9c1d585d104c6 0x1ab420b8886845f 0x1a842f08695045e 0x1a9c3fa86930d32) (w 0x2117c3ab0ba2 0x140c44a43d9880a 0x1a8411783e18792 0x91a117c2470d32)) (q (w 0xf8634c86a107c2 0xcc445985a10759 0x223420d812b024a 0x49c34c86a10476) (w 0xeac2e882630c72 0x19dc16f81710d2a 0x1a9c3fa822f0922 0x4961d585d107c2))) (q (q (w 0x1b2c30e815b0bf1 0x5c60ca84588257 0x38e537822301c5 0x5e4121809d0931) (w 0xf4c123409d8852 0x100c0e28370845f 0x10e41b283f1107e 0x1a842d982eb0d32)) (q (w 0xdac464883e8477 0xf2440a83710802 0x98e205817905d6 0x11a432c8a270475) (w 0xbac34c883f07a6 0x1a8404e817904ba 0x111c13184688477 0x1a8404e8699022a))))) (q (q (q (q (w 0x97411d82dc84bb 0x1a641a8822e8477 0x16cc234807b0d42 0xd3419b422f8476) (w 0xc0419f83a9065a 0x26c05083bf099a 0xfc4021822f0cb2 0xbac350869900f6)) (q (w 0x1a64350880d0143 0x9762ba823a845f 0x43c4ce80dd0d15 0x1194034809b0cb2) (w 0x1a6c4a286a70b66 0x8bc23484cd04ba 0x1a64175823b0142 0x203c36e409b8d42))) (q (q (w 0x16ec13640a181de 0x8ee1e588be845f 0x802083c405020d 0x10143cb42018fb2) (w 0xac443425d8f2a 0x88c2a5426d95c2 0x122415c86650cea 0x15ac01e85910cb6)) (q (w 0x4e429684db09ae 0x64c2f8856902aa 0x1bc0c7865d0022 0xdd41bd805300ca) (w 0x2c04f83170166 0x80406383b104a2 0x125c23681d48023 0x1af428784410a7e)))) (q (q (q (w 0x1960bd854b0d72 0x1c02037c48d04ed 0x12745a38767091a 0x6dc0f4806500de) (w 0x1f4c260826f0062 0x1ff43ae8a6f00fe 0x14cc1e787dd03fe 0x14c09c852d0ad6)) (q (w 0x17541fd86d480cb 0x1be36786af0bee 0x1234037815700c9 0x94400580b30e92) (w 0xdd401e8199018e 0x127439f40658912 0x1b043bd8ac3058a 0x2cc03286d70fae))) (q (q (w 0x66403e8053018e 0xdd401e84890016 0x4424883b105d6 0x73c58a406584da) (w 0x5ee26d86bd091a 0x13040d184b1006e 0x1f403289a30fa6 0x2cc24484910332)) (q (w 0x9b400883b10016 0xf2008c37b00a6 0x1b4c037806589b6 0x73c380406f8016) (w 0xaec05284ef168e 0x2b0415f81a3051a 0x197a052ca45075a 0x174c5a481b781ee)))))) (q (q (q (q (q (w 0x2942ef80650bb6 0x114021806f02ae 0x66403e8aef06ae 0xdd4248848d0912) (w 0xd1c0058385062e 0x1160db87508087 0x94406380430021 0x2cc04f826d0762)) (q (w 0x196403838c8087 0x13bc27883450489 0x2d1c2a6862080df 0x3943bb856b1586) (w 0x10dc03a84f30a5a 0x107433883f70832 0xf4194832d00de 0x2c1c2831700ca))) (q (q (w 0x268c10083750332 0xd3c1ab84910912 0x441d8826d0166 0xec41288aef0086) (w 0x1072008c09f062e 0xed4008404387ce 0x28407786ae8023 0xbac0088a4e80cb)) (q (w 0x2860728af480df 0xd7a00ac01511f9 0x296021837b0b6a 0x7c06b887300fd) (w 0x4404f8491014a 0x7e24683b50762 0x198203fc011048d 0x2840ca807505e6)))) (q (q (q (w 0x12741a2802b08ae 0x1bc18981d302ba 0xfdc1d0853509e2 0x1234244814b02da) (w 0xe140598425083a 0x7c00380d70a8e 0x1fc1d8809f0022 0x52420c40118922)) (q (w 0x10c2d9831306d2 0x58c09f83a106f6 0xec41da8425083a 0x34c2468011013e) (w 0xc4c00040118022 0x10e1008230803f 0x1bf2037c2010659 0x8041e2407f8402))) (q (q (w 0x28610085aa813f 0xf4a052c2011029 0x80425440e58402 0x4fe10083b281df) (w 0x1e7a0a4c20107b5 0x8044c4415d8402 0x6de1008a1082db 0x1262012c2010049)) (q (w 0x80454f41d38402 0x7a61008a4883ab 0x1252118c2010701 0x80417242458402) (w 0x9b6100868684a3 0xffa137c20107c5 0x80450542778402 0xae6100888c851b))))) (q (q (q (q (w 0x260a047c201011d 0x80425542dd8402 0x25e100809685bf 0x7120dec2010379) (w 0x80412541c58402 0xb961008a9c8497 0x372107c201041d 0x80405740dd8402)) (q (w 0xb1e10082c6815f 0x1782164c2010591 0x80404e43138402 0x98e1008262813b) (w 0xda100c2011019 0x4ba0cdc19b004a 0x18fa097c30f061a 0xc3409783e5151a))) (q (q (w 0x137c3744329861e 0xc2c0ea81f4865b 0x9bc21141d58296 0x52054c1770152) (w 0x4443401584fa 0xcde26b86e884df 0x1bdc40089cd015d 0x1ba418582eb09ae)) (q (w 0x3be20380ee815f 0x1bda19fc48d0dbd 0x12ec072434f89ae 0x21a8c321093a) (w 0x135c37b83510912 0xc2e37480af0616 0xfdc1ef8787045d 0xc3c18683c9083a)))) (q (q (q (w 0xcb434b800b0d92 0xc2c37d80af0dc6 0x8be37486b1069e 0x954000888708b9) (w 0x121c01e85b306ea 0x1a5c185822f04b2 0x9ba117c0af065a 0x1a5c01e80af06ea)) (q (w 0xcdc37b430b865a 0x167a185c30b066f 0x14c039863f03aa 0x1a5c005830f061a) (w 0x1ac405786e3065a 0x18fa029c6df0616 0xf9409780e90ede 0x118c029859d0b02))) (q (q (w 0x1bb40d281cf0aaa 0xc3c188830d067e 0x2bc371830b0d62 0x1b7c1968697033a) (w 0x1604344861a80a7 0x10ac194810901d2 0x1ac400586c901a6 0x1b7c05786e30616)) (q (w 0x1bea039c32d0d2e 0x1acc428846b08fe 0x1bc4188830d0dda 0x139c15f848d045e) (w 0x16242c080b30b36 0x75409780f7008a 0xc3c18680730c7e 0x1b8c18586b10016))))))))) (q (q (q (q (q (q (q (q (w 0x14c33e86df015e 0x692022c32d0d2e 0x1142aa4073891e 0x674029867d00e6) (w 0xcdc36f832d0d2e 0x135c13786f6808b 0x1141ba80af0dd2 0x14e26d86e8808b)) (q (w 0x112039c2c3152d 0x6ac0f4404580a6 0x420e40538336 0x42626d86d2815f) (w 0x3d602d80f5026d 0x4be02280b50a25 0x2b3a0d5c00106a1 0x3fc115827f062e))) (q (q (w 0x3fe23a82590206 0x60a081c14b05b9 0x960f081db004a 0x7560aa8a7104e9) (w 0xd0c1df83310115 0x76e42381348117 0x17dc2ea81530c79 0x2a9c2fc415782ae)) (q (w 0x226c052422b8c82 0x4d2117c2eb037e 0x4e60228139158a 0x26c0bc84bd0309) (w 0x10d213ac4db09be 0x4542bc430b8792 0xe744ad430d8226 0x22c1aa815c861f)))) (q (q (q (w 0x256c5aa82448117 0x12340d2430f861e 0xc461e48ac2834b 0x1094194c28d0845) (w 0xcde005895a865b 0x3d609a80f5025d 0x134a05fc0bf0771 0x114286433f808a)) (q (w 0xd3e022857a8687 0x256a022c04507f1 0x13121a8c375007a 0x6c427140ff81fe) (w 0xfc0cc84c50822 0x15e438481d90926 0xedc234840f065e 0x8341a3820104ee))) (q (q (w 0xc3c37983f507e2 0xbac083862b02a2 0xc2a01fc3370dae 0xfc186846901aa) (w 0x34c4ad403f8166 0x16ca01fc03f0c9a 0x13341318201045e 0xc4405786f3007e)) (q (w 0x4c403a403f86a2 0x149400883f480eb 0xd6a083c357021e 0x4c25f415186ae) (w 0x1afa0d8c3250646 0x1abc36086c70482 0x16ec27c8234841b 0x83415485610ad6))))) (q (q (q (q (w 0xbe413f84b70492 0x12442d984890332 0xfdc0fa80e9091a 0x194083800f0c5a) (w 0xbac1ab81b102ba 0xdd401e800b0026 0x21ea083c151020a 0x5ec35e87310446)) (q (w 0x41c07484db16aa 0x42424881990912 0x43c0fa800b020e 0x4421d41098016) (w 0x3c00383f502a3 0x4240bdc10706ae 0x4140bd41098922 0x9da084c1090922))) (q (q (w 0xfcc2c58011100a 0x4c084811506ae 0xef407284b08213 0x1e44149801104a2) (w 0xd5c00981150b16 0x5ec0d8c109020e 0x284198857082f7 0x2840a883ec8143)) (q (w 0xd5c0078013000e 0xec0d88109020e 0x1a0c007c49102f6 0x27201dc35707ea) (w 0x3c24685b3149e 0xfc2007c03b022a 0x11c04e403b85d6 0x41e26d80008143)))) (q (q (q (w 0x96423a8217051d 0x51c06982268213 0x1dac58c407180e2 0x1c4387873f027a) (w 0x92a038c4910916 0x221c3a2413d82ca 0x1224398810709ae 0x6ec0f388f2820f)) (q (w 0x5ee40e86d482a3 0x136c2b481f30095 0xa9c37c404b8ad2 0xc7424881b189ae) (w 0x6ee2b48183062e 0x15a418b831d0361 0x6ec0f2848d0363 0x1fda025c1830096))) (q (q (w 0x10341bb41bb84ba 0x5c02541e58f2e 0x8f20f3c27111ea 0x3dc35741f38166) (w 0x212411942358d9e 0xa2408d81410146 0x137404e40a38262 0x52c3e08187013b)) (q (w 0x4a442a4141824e 0xc541b984dd07b2 0x5040518043025a 0x52c3d8800b024e) (w 0x4a600084228147 0x2740a0c4dd00da 0x1fe40a280cb030e 0x1ec400581270146)))))) (q (q (q (q (q (w 0x1fdc55240a38296 0x4444ba87f90197 0x8f40a08144847b 0x5063d889350096) (w 0x6f426e80011089 0x24d4025823d14a2 0x5163d8814101fa 0x5040a282b10609)) (q (w 0x2c093814b0146 0x2a401c813a8147 0x4c0b089391062 0x2b201cc14b0146) (w 0x49a051c3c3051a 0x179a054c00b09b2 0x21c412862f02b2 0xb24054814b0072))) (q (q (w 0xc7c15985628073 0xe60548039015b 0x2a632081530bad 0x3400b80d70f6d) (w 0x35e01c800b0086 0x21c005814d15b1 0xac42240d781ae 0x52c412803901ae)) (q (w 0x52c20a82dc8057 0xac1f480870152 0xe9c0a584230072 0x274093402b8296) (w 0x61c0c2845c8073 0xef41cb83be813b 0x52c3f981288153 0x113c0a140d781a2)))) (q (q (q (w 0x4ee06883bb0842 0x8c09d83c90961 0x56430c40238296 0x51a09dc7af0baa) (w 0x8e068814b0046 0x16cc1b840d781ae 0x8bc1e483c30283 0x35c26682eb0402)) (q (w 0x52c0688023041e 0x10c0ab4023801a 0xac0f5858701af 0x9a011c023001a) (w 0x19742ad815504c2 0x1014011802b0296 0x10140a58260828b 0xac0a2801301ae))) (q (q (w 0xa8c00980dc81af 0x156a06ec02b0b0e 0xac06b80dd03f2 0xac0e140d78046) (w 0xf2c0ab40dd802e 0x37420280430842 0xac0a580d7002e 0xfbc3d7865c81af)) (q (w 0x268c052820113ae 0x9e409587c10046 0xac0a581430186 0x42c0c3803881bb) (w 0x1f0401180dd021e 0x113c21140398296 0xe601c82eb0296 0x163c0ad8a1d0285))))) (q (q (q (q (w 0x3760a587c10046 0x3743c089390f5d 0x24e42ea40dd8296 0x19743c0808702b2) (w 0x8c01580dd0c32 0xe413c814b0f82 0x704017403981ae 0x1ba017c0850112)) (q (w 0x24da042c7b7107a 0x175c3db823b02be 0xac18b80130d96 0x4ec04340898046) (w 0x3ec02780a281af 0x1fec32e404f8796 0x109c1e5827b009e 0xac0a584151302))) (q (q (w 0x4ec13d404f8046 0x35a051c02b0796 0x28c21240d78056 0x13c08140a38296) (w 0x4a2027c0890146 0x56c10240a38296 0x5c43f828d0232 0x28c56483c90056)) (q (w 0x21c01189a30792 0xdb401740a383d6 0x8c0a583c7014a 0x1b41b98425062a) (w 0xe40f5814b0146 0x1340174039809e 0xe9c21283c7014a 0x52c03180130046)))) (q (q (q (w 0x662017c04f0072 0x441db4039842a 0x13640283310023 0xac0a583a702ad) (w 0x8ac0218586809f 0x13e015804f03d6 0xcc4037402f805e 0x57c3bf8a4680c7)) (q (w 0x2040c9818f0322 0x197401680890032 0x52c017804f126a 0xf6200cc0230056) (w 0x275c41280671592 0xac32e801903d6 0x13c0a589350046 0xcb406b4019805e))) (q (q (w 0x43441881430186 0xbc02780190026 0x1fec50e40198296 0x1e8c32e851d11d6) (w 0xbc02789350032 0x1b6011802b0296 0x197403681eb00cd 0x8c01580190f46)) (q (w 0x52c017804f126a 0x8e06589748033 0xde2015c1930139 0x75c0cc402f88ee) (w 0x19e195849e809f 0x184a036c5bd0fd9 0x5bc11c4081865e 0x1cdc03087e88113))))))) (q (q (q (q (q (q (w 0x61c0bc40a38e1a 0x40417180c3830a 0x1202065c2eb081a 0x28c36240d783ca) (w 0x3761e584cc8147 0x94a080c26d00f5 0xa7c17b89a503de 0x17fc2f786030536)) (q (w 0x177a081c2a10c0e 0xa34026410b8112 0x3dc5b5404d8572 0xea087cb47021b) (w 0x3a43a2862f081a 0x10bc3ea411981d6 0x3a426b82eb0e62 0x4c40878b470232))) (q (q (w 0x11144fd410f8962 0x121c3808af10146 0x14bc2998599079e 0x1c64397870d155e) (w 0x28e24584890332 0x15ac021828514dd 0x2abc1bf852d0bce 0x466386873d0df2)) (q (w 0x4640cc848f0129 0x1c6424681198262 0x5bc317412b8146 0x246c10785e70586) (w 0x4ac39b8af1075e 0x46424881990446 0x28c39e87190df2 0x43c2588745048e)))) (q (q (q (w 0x5fc38940a3968e 0x121c26b8af90e02 0x466245819904fa 0x4ae30182df0bbd) (w 0x12c412384890231 0xa1454a81028233 0xc1c5618a6f0eba 0x14cc29687dd0ad6)) (q (w 0x184183410388b6 0x40e081813715f2 0xf0404682a101b5 0xedc18d812b0166) (w 0xcec1be8523077e 0x14c41c2839b065e 0x4dc596859f0c26 0xd2c1bf86eb0e3a))) (q (q (w 0x36e0218626811b 0xe1413f824900e6 0x14bc3c587c3006a 0x47c1c3413b8dd6) (w 0x14a42c08049006a 0x139c1b0851f039a 0x2942c1834301f2 0x3d405a8627050a)) (q (w 0x4ac044841d0542 0x17c09d81350166 0xdfc2ef808d00b6 0x1c0433386eb0e26) (w 0x426b8ac315f2 0x28c08c81030b66 0x91c258810f168e 0x246c0b78284806b))))) (q (q (q (q (w 0xebc0e7820f0bbe 0x664111848d0e02 0x2b0c37587130922 0x2d1c051811909ae) (w 0x28c4a78035021e 0x1c041568178806b 0x14bc3c584870b66 0x66457c8061026e)) (q (w 0x6140bc405b8916 0x96c00782eb033e 0x16e244805a80bf 0x1dc2046c403045d) (w 0x664578822300c2 0xefa051c131012a 0x1ec06a83470102 0x1cc313840d0196))) (q (q (w 0xbac09b852f0f16 0x1ee2d981790492 0x924039810b0c4d 0x45a039c5b302f2) (w 0x74c4948085025a 0x159428c81350166 0x1ec02b85df00e6 0x16cc1c780a309ae)) (q (w 0x4c406b8af9011a 0x15e175805b1586 0x16cc0c38b4b0115 0x15c007819f00be) (w 0x2da409880d705d6 0xd408784b1168e 0x8b40014035848e 0x152c53782670452)))) (q (q (q (w 0x14b43c5856b05c2 0x6243a881db0a5e 0x992001c0f7058a 0x1cf400180b302ce) (w 0x1c9422d827d090e 0x1c6407b8035058a 0x542001c4b10d8a 0xaac29d854b0122)) (q (w 0x14b43c5856b05c2 0x15e07b82c50a5e 0xe12380030865 0x16e5a380f70ed9) (w 0x18456182f5026d 0x2d1c1628487060e 0xe01a800300b6 0xe001848d15f1))) (q (q (w 0x2b0c55784890e19 0x21ec0ed822300ae 0x1c6404a87f10332 0xb1413e81310e4a) (w 0x36c2ef40578e02 0x2b0c23680930cd6 0xd2c0bf81990916 0x1c4c37582c504fa)) (q (w 0x9cc035405b89ae 0x2be42448ac308da 0xb14380805700b6 0xc01a8b47021a) (w 0x502001c2470962 0x18bc2c8840906b2 0x1f5402683d880af 0xec06a805709ae)))))) (q (q (q (q (q (w 0xbac12281d306b6 0x13cc07580e901ae 0x2d1c09880030962 0xfdc27c403b806a) (w 0xc042d984b7045e 0x16f4154824902f2 0x2cd202bc2eb0f16 0x404386405b86ea)) (q (w 0x2cc266820100b6 0x35c02b852f026a 0x16e17582c50262 0xa8405980dd010d) (w 0x15b4297853b026a 0xb1409880d700ae 0x12c45a3803b00b6 0xe1238003006a))) (q (q (w 0xd604f880300dd 0xee175883d0461 0x3ac1f884050c31 0xc571405b81d2) (w 0x39424e40038032 0xf34281402f805e 0xc8409f857c80d7 0xcbc1d2407385d6)) (q (w 0xd1c05980e503b2 0xbac1fa81d3107e 0x2061a484ea80f7 0x22641fe84a30161) (w 0x27c0088034810b 0x26a008c06f0662 0xd612b800b002a 0x123401a825709a9)))) (q (q (q (w 0x54092406f8016 0x11c421240878016 0x159c019408b8016 0x127430a822707fa) (w 0x23f44f9847115ea 0x293c123801512b6 0x21c03a806f0016 0x11c44d34035806a)) (q (w 0x54346408d8016 0xd4046c00b011a 0x8741668226806b 0x174452c8247029e) (w 0x66400a86930c2a 0xd4005806f0916 0xd60458177010e 0x21e30a80f11175))) (q (q (w 0x240a045c393017d 0x1fc2114091839e 0x27e0d48198812b 0x662051c1ad0331) (w 0x84c0cc40b183ba 0x32e0ff81ae817f 0x66206ac1ff07ad 0x7fc23040d78ed6)) (q (w 0x376215819881b7 0x662078c1e70331 0x97c0cc40f58822 0x1de03b819881ef) (w 0x66207cc2c70331 0xb40cc40d981b2 0x1c60388198805b 0x662080c9770331))))) (q (q (q (q (w 0x8dc0cc4103896a 0x5ac34c81488217 0x2c16580350c72 0xff4043410d802a) (w 0x23417280330d3a 0x1a64349810d0d5a 0x18e40b581250c2a 0xb2c0058035002a)) (q (w 0xba434e408780de 0xb9434d86ad0122 0x1a940438489043a 0x1a6434982cb00de) (w 0x18e40b581250c2a 0xd60058035002a 0x7d2037c4a10109 0x1cc0004085811e))) (q (q (w 0x130c443402f805e 0x25a043c3c9083e 0x1fc20e406b80d6 0x23619280ee80ff) (w 0x3940468063076d 0xc8c1a6815c80c7 0xf44045406380c6 0x23603981aa8117)) (q (w 0x2122001c00315c1 0x1fa047c0cd0726 0x138405683c9083e 0xe01a800280ff) (w 0x2b8a048c03502f5 0xa1448d40ef806a 0x37c43780e901f6 0x88c0e781a501a6)))) (q (q (q (w 0xc00a8ac3168e 0x91c07787010962 0x46a06fc033091a 0x1e43f9805f02c6) (w 0x1c004800d019e 0x16cc00184b101be 0x122400c8247091a 0x246c2468a588013)) (q (w 0x49430a82c301d6 0x1a4c34a86a70446 0xcc00a8639024e 0xee202fc489006a) (w 0x21c004407981b6 0x18c1c98568810f 0x1234007819d09b6 0x165a031c05f0012))) (q (q (w 0x88c1018441088a 0x1fc141806281b7 0x23c52540638012 0x2402f819d001e) (w 0x15a2031c063010e 0x3c12d81bb04ea 0x18c004805f033a 0x86a02fc48d0b66)) (q (w 0x10741fb804d00ca 0x1b7411a846d0792 0x1b2c36b86d50122 0x71c01980350d5e) (w 0x17c004848d00c6 0x15b44048b4c810f 0x1d41068a6f1236 0xfdc02684b700ca)))))))) (q (q (q (q (q (q (w 0xf24056841d09de 0x88c00484e1006a 0x123403181c70066 0x136043805f0012) (w 0x18ac2dd84b708dd 0x10c2b084ef07ee 0xf242f182ab083a 0x1c5c39f83af058a)) (q (w 0x1b0458987330cf2 0x17c043804d0de6 0x123403181c70066 0x164c539404d8012) (w 0xcf400d8441034e 0x38c3f583670372 0x71c32985d9058a 0x192c11181cf00c6))) (q (q (w 0x13431d863d0c9a 0x242708015006a 0x122400c8033091a 0xf2406980788037) (w 0x240198a4f033a 0xf54442404d8036 0x1a4c35386a50446 0xcc00a80350d2a)) (q (w 0x17e2468009009a 0x212414783451109 0x24026805f01a6 0x2cd2004c4890036) (w 0x2400dc0d305d6 0xf2422484f0809b 0x18e02185de80bf 0xd3c02480ab0239)))) (q (q (q (w 0x115c25380e70672 0x145427882a90a42 0x149c3c58599031a 0x14bc0e68299053a) (w 0x189c11281db1162 0x20c02187d50f9e 0x1b4c32482d70792 0x1c7433386bd006a)) (q (w 0x18a024c1810012 0x1bc16286270126 0xc1c024872880c7 0x31c2b480270062) (w 0x1c1402f80b3019a 0x40c01a810b09b6 0x2d542588009149e 0x34c06b81808063))) (q (q (w 0x5426d86a30e0a 0xc65aa80310012 0xbac40083490389 0xc40dd80030792) (w 0x2413740498012 0x12403ac03100df 0x6c04d40498006 0x1240188009002a)) (q (w 0x2bbc06781008037 0x1e60b180c901ee 0x27dc577811b00ed 0x12b44de81a080ef) (w 0xdfc0284083806a 0x21c0418070810f 0x1dc00380dd1252 0x1e418385b30e02))))) (q (q (q (q (w 0x34c1c889f701ae 0x2be45618b470002 0x1240188009048e 0x6c03a40078036) (w 0x5c0d84007800e 0x26a006c00d0026 0x135400a86a309b6 0x2400a86a309b6)) (q (w 0x1b4c09188868027 0xd425884db002b 0x1944044017800e 0x4dc08283f70a5e) (w 0x1b7413584b7110e 0x133403d808100b6 0x25ac1e482eb00e6 0xd4357863d0d9a))) (q (q (w 0x221a00dc0030012 0xe92018c003080a 0xc04b83c913c2 0xd4a024c009002e) (w 0x1940598a6f0e96 0xd41e48073099a 0x15c39f405b8012 0x259458480730a5e)) (q (w 0xd402e81210c56 0xc00b80070012 0xc02d80490062 0x1c00980170036) (w 0x14443401b8062 0x5c001801b000b 0x6e26d826e802f 0x5c00480350da6)))) (q (q (q (w 0xd0426340318006 0x23bc278838d0692 0x1d5c1e480630e62 0x2d5425986bd0e26) (w 0x1ba024c00909b6 0xc40248003002e 0x1922018c0170006 0x5c00180310036)) (q (w 0x5e004800d0012 0x6e069803b166d 0x2a41cf80290521 0xa600480d30712) (w 0x3ec57783291215 0x34c0b184e90286 0x5c00984b10722 0xee26b89f08063))) (q (q (w 0x164154828b0f7d 0x158401d85df163e 0xc41428a6f0ad6 0xe4400d82230366) (w 0x2b8c5618b4701a6 0x2401a84b115f2 0x1e0098017000e 0x5c0b488231315)) (q (w 0x1334137401b8026 0x2426d83c901a6 0x1c1400d81808063 0x4c00b80070062) (w 0x1c018872b0012 0x2400680170026 0x5e0b98548800f 0x240c003c019000d)))))) (q (q (q (q (q (w 0x2428180968037 0x5201dc3c9000e 0xec0014015806a 0x136c00a80288007) (w 0x293c00d84b10006 0xc014c04d002b 0xbbc40b81708077 0xd4256847b0a12)) (q (w 0x6d400d4049800e 0xa14024810700a2 0x10740b180a5078e 0x6cc01d80010252) (w 0x2be45718b470722 0x91c24385b30e02 0xc0038009006a 0x4a000c019002a))) (q (q (w 0x232014c0030052 0x1c00080150012 0xc01886bc802b 0x189a01ac0130002) (w 0x1c14389872905da 0x2408380350062 0x5400d8013090e 0x400182d90052)) (q (w 0x6004800d000e 0x93c0004003854a 0x260f08000800f 0x2006c3090001) (w 0x44c0004013822a 0x6e0888000802b 0x2014c2b50001 0x3f400040318562)))) (q (q (q (w 0xee15b8000806b 0x2024c2bb0001 0xc126404d857a 0x14612c80008007) (w 0x2027c04f0001 0xb6c00040578162 0x16e157800080b3 0x202ec3630001)) (q (w 0xe2c00040638176 0x1be461800080cb 0x2038c0d50001 0x263400040738886) (w 0x1de49a800080eb 0x203cc1b70001 0x11e4000407b944e 0x20e23e80008103))) (q (q (w 0x2043ca3f0001 0x12e4000408f9282 0x24e0f180008123 0x2052c4c50001) (w 0x132c00040a98666 0x2b612a80008157 0x201ec03d0001 0xdc00040b181ea)) (q (w 0x7600e8000806f 0x205dc2170001 0x10400040218042 0x11e02380008083) (w 0x2063c0f90001 0x29c00040c981b2 0xb60168000814f 0x2066c7a30001))))) (q (q (q (q (w 0x14c00040cf8336 0x35607f800080a7 0x2012c0250001 0x424000403f807e) (w 0x6011800081af 0x28421e81fd0139 0xe54171402385d6 0x11cc175802309a2)) (q (w 0x27c01b4023887a 0x2862578036813b 0x7dc05180210071 0x14c06440218322) (w 0x16c1934039809e 0x1ab416a82fc80a7 0x28e34a81250c2a 0x16c064c8c705e1))) (q (q (w 0x326064803a80b7 0xa9a044c08902ad 0x133206cc2eb139a 0xe3206ec0b30792) (w 0x25c19284f10682 0xcc06c40978792 0x9ba06fc247149e 0x91c52780df0066)) (q (w 0x1c029805081bf 0x7a404f80f0800f 0xc1c06f8007010e 0x16a003c057009e) (w 0x12c402880ab0732 0x1c18385b301be 0x1c25880a4800f 0x82c0f4400781be)))) (q (q (q (w 0x37c04e804f0072 0x13400e805e8073 0x37c0038039013a 0x2fc07840079206) (w 0x1c014805701be 0x31c3838ace803b 0x12c402880d50486 0x37c00e80070b66)) (q (w 0xe640644029860e 0x37c01484b100a2 0x7600e83070b66 0x8442f240298072) (w 0x4c2b440398082 0xcc04b4015802a 0x37c26d8707002a 0x20200ac01d000e))) (q (q (w 0x2c413740218042 0x90c01982f30042 0x204039845301aa 0xc1c2d9800b002a) (w 0xa406f801d000e 0x1e402080a0800f 0x37c00e8051013a 0x1e0168903000e)) (q (w 0x561ac80090859 0x5402481fb0909 0x2603780130012 0x13c401b84551139) (w 0x2212009c3c90072 0x2452580cf0906 0x12c40498013012e 0x9949e)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8080439603642947002506),(1,1378164161628233746),(2,136899801792542),(3,1589294),(4,131957167603827),(5,1581239),(6,873796743262683250),(7,14698537099),(8,954876934147817625),(11,16711360657),(12,33),(13,14698143899),(15,8154442781860782784658),(17,623996741834741925979390132338),(18,8670843513587990061202),(19,12886147096),(21,76171477094560799264915570),(23,9335174026810690650226),(24,12685041819),(26,10671595675),(27,16711606438),(29,12617924778),(30,12281856078),(31,16107061360),(33,13020405905),(34,14942313110800872046621),(35,15167807602),(37,94018043199622),(38,11946770586),(40,12282388594),(44,16980123837),(46,124258908299378),(49,10671562899),(50,100616455241842),(51,1121520566727778418),(52,995408780903792754),(53,16712081614),(54,126035128889809106790522909),(56,100616589164591),(58,120409141100703),(59,10738720915),(61,129207314825355),(62,1080969473349263407),(63,1139547609553821811),(64,103366375325810),(65,12282282098),(66,873803891430596641),(68,9334917279297444184097),(69,136903895752851),(70,9335174030109225533554),(71,16174817453),(72,12282151026),(73,1499283),(74,139101644275872),(76,63775449080547921094746137),(77,120408737988662),(81,96723363592974671228043296),(83,87421510377586),(84,1053962723153600659),(86,16174719090),(87,119861264629874),(93,846777345394131058),(96,932333094467477639),(97,8080547682886104432754),(101,92370185011247),(102,113810192195723),(106,100616723734642),(107,12617965682),(108,136903896186994),(109,747749939867752461023859564586),(110,136903895433239),(112,12766097227253968789533),(114,136903761952962),(115,199018786078797),(146,12215099446),(148,119860593164402),(151,15089589791725851959306),(153,1134992874849968189),(156,1002817873374779577945752330262),(158,120409543663769),(182,136903762010316),(188,124259512238194),(190,9150296712868308394014),(193,873792345753075846),(198,14905419600110310195234),(200,873793445264703622),(201,873797843311214726),(206,136903090692231),(223,8670960626972531114098),(227,16980582514),(233,120406859235442),(234,23878683284364725808521241),(239,83566574952471),(246,19647073926784454924361742),(248,12282126450),(249,57127316186261854995341326),(250,105563720744993),(263,16980132000),(268,122105197422654854925770786),(271,747788326878469900157426458666),(275,16912924796),(281,2031671),(288,309519165923766780676683456544),(291,2031798),(308,986402131606552718),(311,136903829078130),(331,1116992773347090489),(352,10551749296938616569873),(357,2031809),(361,1139547610090717298),(364,136902218080413),(367,139101241286801),(371,16711688351),(373,14698569842),(393,136902218358941),(415,264949393471234821048244518918),(420,128107601871054),(430,8634062628074497851506),(460,124259109585010),(465,1121516714007257202),(467,1310873),(487,3481903),(501,9298280541410305564787),(536,13282196222757367775272),(563,34155069282441135797829663),(564,120411019862130),(568,1777846),(575,1139547610761625714),(585,120407999996018),(589,1139547609687883890),(590,139104932790386),(594,12215058456),(600,2031731),(614,120411019985010),(615,120406120915058),(662,3383583),(667,3547423),(686,3383607),(692,80273610948710),(716,3416427),(728,534822439094622193466812350478),(729,1917155),(776,13577312604388730609711),(777,23879015370781403396653070),(785,96723215973969593341706272),(825,1080977173152661568),(840,10551893420373096783894),(937,19647110820264355939139598),(938,3383599),(942,11806425149669892284448),(957,19647258394216945615552526),(958,13490192537),(1000,96718234826095207838384153),(1001,14508844000472858901004302),(1006,3481969),(1007,3383659),(1009,19647110820272602746191886),(1024,16711901389),(1060,16711827606),(1063,11806479192865420607517),(1064,13356005721448725102666),(1073,6715326495144419672203),(1091,2040028),(1110,113810192195719),(1162,10551947455322220896270),(1186,1974499),(1194,711647911263723535),(1196,13825917006),(1197,16107618416),(1198,12886392896),(1203,12215107614),(1215,1080950781651836958),(1230,7969939295830436675730),(1273,15704965226),(1278,6715326496793754263686),(1280,37783211917454912755327005),(1283,12282380441),(1319,1491059),(1337,1621361843598065703),(1340,2398328957001978265617),(1387,12214992912),(1389,309517351944682983435171766286),(1392,16644292638),(1393,16644571200),(1402,14631223386),(1414,15237573604870793191453),(1430,264946977058585738679398121486),(1435,131957100494895),(1442,100617260695599),(1452,98968060395688),(1468,10551947454772330766350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4e14d82cf05f5 0x1ac0048b37000d 0x65c1f540098962 0x1fa00ac0370196) (w 0x15a400a8009001e 0x67426d80070126 0x242448009149e 0x5601780098962)) (q (w 0x2240fa401d848e 0x35c03081f28043 0x242014c17d0122 0xf400386910166) (w 0x54571402d8012 0x14b40168ae0805f 0x84003875d0ad6 0xfc01782230052))) (q (q (w 0x121c0108007007a 0x5600a801d0012 0x15ac296869112b1 0xa5431c401d8eba) (w 0x213c30a40218bda 0x256a014c6ad024a 0x76003801d090e 0xe1430a8b0d0ad5)) (q (w 0x2124092802915ea 0x7405981df01ba 0x540048247044e 0x280200ec96712ba) (w 0x12dc1a48615070a 0x13bc2788af5024a 0x129423880d9052a 0xa5c0048015044e)))) (q (q (q (w 0x74010895d003a 0x35200ec01912ba 0x68c17982090392 0x20c06b8197032a) (w 0xf3c003800900e2 0xf4030802d0a66 0x2b82010c0070012 0x540108009000a)) (q (w 0x218a002c019003a 0x560e9835d0152 0x119c01f808d048d 0x86200ec009000e) (w 0x11435586230026 0x14b419d83c90ad6 0x245430985b1165a 0x1a7430a834b01da))) (q (q (w 0x1a7c352809b024a 0x24030801d0cae 0x144ae8959000e 0x2b5c02181328027) (w 0xa5426f81d514f2 0x185200ec00703be 0x26c092869d15b6 0x18400e86a50d5a)) (q (w 0x25744ac8009000e 0x6400280270026 0xec4048401392ce 0x5e41cc801f083a) (w 0x1440f8894500ba 0x4c0038b370012 0x12c0004005800a 0x29c0e9807b01a2))))) (q (q (q (q (w 0xd72000c01b05d6 0x4e00d80750926 0x36200dc00904dd 0x8cc04d401d8012) (w 0x91c00d801d0012 0x240698090803b 0x1234002c01d000a 0xdd401e895c803b)) (q (w 0x71a00fc009000a 0xa612380278012 0x240028375007a 0xcd42678268805f) (w 0x5e44ce800d01ca 0xdd401e82eb008e 0x16cc007c00f0012 0xa019c005003a))) (q (q (w 0x29cc21882870316 0x3cc2ac8595067a 0x1f7409a81390c22 0x15ac2b7852d0aba) (w 0x137c14a87d10cce 0x11b400380090172 0xb441ee82408007 0x10fc226818d10a2)) (q (w 0x4e406d86110396 0x1d543ef87dd026a 0x11b42b5856f0a5a 0x195c00382230146) (w 0x1541c140398d3e 0x4bc07387e30afe 0x744225843f0882 0x1f7c3ee80db0c22)))) (q (q (q (w 0xbfc2b5856f0eaa 0x1842020c46d0446 0x16642d3845f087e 0xcfc06d854f0eaa) (w 0x2d4020829d0532 0x1a7c3518039016e 0x2bd423680030cae 0xf44f98227094a)) (q (w 0x1c004800506ea 0x7c01f801d12ce 0x240028375007a 0x122401984e1005e) (w 0xdd401e8247000a 0xe00c8009000a 0x221c09983f70481 0x89c00384df05b2))) (q (q (w 0x12244ad801f004e 0xf400e89f30006 0xe004800506ea 0x18542b683f700d9) (w 0xc09280a3110e 0x89c4ad89f30446 0x74244801f004e 0x141ba803d000e)) (q (w 0xdd401e82470012 0xe00c8009000a 0x27f40348465008d 0x133423481bf133a) (w 0x2417580030016 0x91c00483c9015e 0x2d62002c0030016 0xc40478303047e)))))) (q (q (q (q (q (w 0x2b4005801502f2 0x240018b370036 0x91c00285b3000e 0x1272002c0030016) (w 0x11fc169836f02da 0x12342d980590936 0xc16580090006 0x2643894015800a)) (q (w 0x3c4ce86490c4e 0x129423884df008e 0x540058313044e 0x14004848d0b66) (w 0x38434e401d8006 0x11c00783c9133a 0x49430a86390012 0x174200fc0030016))) (q (q (w 0x3b40bb85370582 0x11c430a84250b1a 0x3c34e8125003e 0x16cc00e86390d5a) (w 0xc0058007091a 0x2c1238015000a 0x123409440058006 0xc004816b0002)) (q (w 0x4c02c80228003 0xa005c00b0012 0x2c094400f85ce 0x2e2d9800902d6) (w 0x33410788ad0055 0x2403b80010016 0x14007800302d6 0x1ec06140018032)))) (q (q (q (w 0x41d182eb0116 0xa043a940038012 0x281c00040058fa6 0x354179400b80a2) (w 0x2d140128197032a 0xdc05e80c50176 0x1440008007051e 0x123400d400f8012)) (q (w 0x19ca001c2470006 0x19415f80b30ef6 0x81c0e481a30102 0xb429983cf043e) (w 0x2401e895506ea 0xb7c4bf800700fa 0xc01e84870002 0x8457040138012))) (q (q (w 0x640018013001e 0x160f680048007 0x362007c0170001 0x19c00088010022) (w 0xe00185b30012 0x18542b5852d16f1 0x88400281250146 0xc56b8af500aa)) (q (w 0x1c014800f12ba 0x40428967048e 0x252001c0090016 0x400181650efa) (w 0x2409e8128800b 0x1e000800302ca 0x13401d803505e5 0x340c181910326))))) (q (q (w 0x1400380c1019a 0xc0b280630012 0x5d41d340038002 0xc64000c0030002) (w 0x1618b80008007 0x136c26f805d0d31 0x1bac0008003000a 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h92 h95 h107 h111 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1132,(R u112 Z2357 112),Z3933⟩,⟨Z349,(R u59 Z1350 59),Z2800,Z4022⟩,⟨Z651,Z1646,Z3222,Z4106⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2027 40),Z3697,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1190,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3951⟩,⟨(R u65 Z449 65),Z1413,(R u59 Z2915 59),Z4043⟩,⟨Z694,(R u98 Z1732 98),Z3378,Z4144⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2148 98),Z3813,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u59 Z2603 59),Z3968⟩,⟨Z543,Z1501,Z2994,Z4061⟩,⟨Z761,(R u98 Z1828 98),Z3496,Z4165⟩,⟨(R u82 Z1008 82),Z2223,Z3877,(R u82 Z1008 82)⟩⟩,⟨⟨Z320,Z1285,(R (R Z2724 u55 55) u61 61),Z3992⟩,⟨(R Z614 u92 92),Z1535,Z3071,Z4080⟩,⟨Z805,Z1905,Z3589,Z805⟩,⟨Z1069,(R (R Z2299 u47 47) u61 61),Z3913,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),Z2362,Z3937⟩,⟨(R Z403 u104 104),Z1381,(R u127 (R u119 Z2840 119) 127),Z4029⟩,⟨Z656,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z4110⟩,⟨(R u18 Z887 18),(R u107 Z2091 107),Z3738,(R u18 Z887 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1197,Z2488,Z3956⟩,⟨Z460,(R (R Z1470 u31 31) u61 61),(R u59 Z2928 59),Z4047⟩,⟨Z709,(R u98 Z1740 98),Z3456,(R Z4153 u115 115)⟩,⟨Z948,(R u98 Z2157 98),Z3827,Z948⟩⟩,⟨⟨(R Z270 u2 2),Z1235,Z2652,(R Z3975 u115 115)⟩,⟨Z550,Z1507,Z3003,Z4065⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,Z3517,(R (R Z776 u95 95) u111 111)⟩,⟨Z1023,(R u112 (R u107 Z2255 107) 112),Z3896,Z1023⟩⟩,⟨⟨Z333,(R u18 Z1293 18),(R Z2751 u125 125),(R Z4006 u115 115)⟩,⟨Z618,Z1540,(R u59 Z3080 59),(R Z4091 u115 115)⟩,⟨(R u112 Z812 112),(R u98 Z1936 98),Z3613,(R u112 Z812 112)⟩,⟨(R u18 Z1081 18),Z2309,Z3917,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1167,(R u112 Z2368 112),Z3942⟩,⟨(R u1 Z420 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 (R u119 Z2852 119) 127),Z4033⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),Z3325,Z4126⟩,⟨(R u82 Z902 82),(R u107 Z2102 107),Z3763,(R u82 Z902 82)⟩⟩,⟨⟨Z194,Z1210,(R u34 (R u18 Z2557 18) 34),Z3960⟩,⟨(R Z511 u66 66),Z1479,(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨Z724,(R u107 Z1777 107),Z3463,(R Z4157 u115 115)⟩,⟨(R Z967 u115 115),(R u107 Z2200 107),Z3849,(R Z967 u115 115)⟩⟩,⟨⟨(R Z295 u66 66),Z1264,Z2690,Z3979⟩,⟨(R u107 Z556 107),Z1513,Z3016,Z4072⟩,⟨Z780,Z1886,Z3540,Z780⟩,⟨Z1039,(R u107 Z2259 107),Z3901,Z1039⟩⟩,⟨⟨Z340,(R u18 Z1303 18),Z2768,Z4013⟩,⟨Z628,Z1551,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4095⟩,⟨(R u112 Z819 112),(R u98 Z1949 98),Z3618,(R u112 Z819 112)⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3921,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1184,Z2380,Z3946⟩,⟨(R u65 Z440 65),Z1406,(R u119 Z2892 119),Z4037⟩,⟨Z666,(R u98 (R u65 Z1695 65) 98),Z3337,Z4131⟩,⟨(R u82 Z909 82),Z2115,Z3803,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1223,(R u98 (R u82 Z2583 82) 98),Z3964⟩,⟨Z518,(R (R Z1496 u95 95) u125 125),Z2977,Z4057⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z3488,Z4161⟩,⟨(R u18 Z974 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3868,(R u18 Z974 18)⟩⟩,⟨⟨Z310,Z1274,(R Z2697 u115 115),Z3984⟩,⟨Z568,Z1528,(R u63 (R u59 Z3025 59) 63),Z4076⟩,⟨Z788,Z1898,Z3560,Z788⟩,⟨Z1057,(R u112 Z2268 112),Z3906,Z1057⟩⟩,⟨⟨Z344,(R u82 Z1331 82),Z2788,Z4018⟩,⟨Z645,(R (R Z1628 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),Z4100⟩,⟨Z824,(R u119 Z2003 119),Z3639,Z824⟩,⟨(R u82 Z1115 82),Z2336,Z3927,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1151 u31 31) u55 55),(R u112 Z2358 112),(R Z3934 u115 115)⟩,⟨Z353,(R u59 Z1351 59),Z2802,Z4024⟩,⟨Z652,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z4107⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u40 Z2033 40) u48 48),Z3706,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1191,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3953⟩,⟨(R u65 Z450 65),Z1418,(R u59 Z2916 59),(R Z4044 u115 115)⟩,⟨Z695,(R u98 Z1735 98),Z3434,Z4148⟩,⟨Z917,(R u98 Z2151 98),Z3817,Z917⟩⟩,⟨⟨(R u65 Z238 65),Z1228,(R u59 Z2608 59),Z3969⟩,⟨(R u107 Z545 107),Z1503,Z2995,Z4062⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),Z3498,Z4166⟩,⟨(R u82 Z1009 82),(R u112 (R u107 Z2250 107) 112),Z3879,(R u82 Z1009 82)⟩⟩,⟨⟨Z328,Z1286,(R (R Z2726 u55 55) u61 61),Z3994⟩,⟨(R Z615 u92 92),Z1536,(R u59 Z3073 59),Z4083⟩,⟨(R u112 Z807 112),(R u40 (R u34 Z1906 34) 40),Z3591,(R u112 Z807 112)⟩,⟨Z1072,(R (R Z2300 u47 47) u61 61),Z3914,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1156,Z2363,Z3938⟩,⟨(R u1 Z414 1),(R (R Z1388 u92 92) u95 95),(R u127 (R u119 Z2841 119) 127),Z4030⟩,⟨Z657,Z1659,Z3317,Z4111⟩,⟨(R u18 Z891 18),(R u107 Z2093 107),Z3739,(R u18 Z891 18)⟩⟩,⟨⟨Z146,Z1199,(R Z2537 u115 115),Z3957⟩,⟨Z472,(R (R Z1471 u31 31) u61 61),Z2946,Z4048⟩,⟨Z713,(R u98 Z1742 98),Z3458,(R Z4154 u115 115)⟩,⟨Z951,(R u98 Z2158 98),Z3829,Z951⟩⟩,⟨⟨Z275,Z1259,Z2653,Z3976⟩,⟨(R u107 Z551 107),Z1509,Z3004,Z4066⟩,⟨Z777,Z1866,Z3521,Z777⟩,⟨Z1027,(R u112 (R u107 Z2256 107) 112),Z3897,Z1027⟩⟩,⟨⟨Z334,(R u18 Z1296 18),Z2753,Z4008⟩,⟨Z621,Z1541,(R (R Z3118 u123 123) u128 128),(R Z4092 u115 115)⟩,⟨(R u112 Z813 112),(R u98 Z1937 98),Z3614,(R u112 Z813 112)⟩,⟨(R u18 Z1082 18),Z2311,Z3918,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u119 Z1168 119),(R u112 Z2369 112),Z3943⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R u119 (R Z2855 u115 115) 119),Z4034⟩,⟨Z663,(R u98 (R u65 Z1689 65) 98),Z3327,(R Z4127 u115 115)⟩,⟨(R u82 Z903 82),(R u107 Z2103 107),Z3793,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1213,(R u34 (R u18 Z2560 18) 34),Z3961⟩,⟨Z512,Z1481,(R (R Z2961 u123 123) u125 125),Z4052⟩,⟨(R Z745 u31 31),(R u107 Z1781 107),Z3464,Z4158⟩,⟨Z970,(R u107 Z2205 107),Z3854,Z970⟩⟩,⟨⟨Z300,Z1265,Z2691,Z3980⟩,⟨(R u107 Z557 107),Z1515,Z3017,(R Z4073 u115 115)⟩,⟨Z782,Z1887,Z3543,Z782⟩,⟨Z1046,(R u112 Z2261 112),Z3902,Z1046⟩⟩,⟨⟨Z341,(R u82 Z1319 82),Z2778,Z4014⟩,⟨Z631,Z1552,Z3177,Z4096⟩,⟨(R u112 Z821 112),(R u98 Z1950 98),Z3619,(R u112 Z821 112)⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3923,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1185,(R u112 Z2474 112),Z3947⟩,⟨(R u65 Z443 65),Z1407,Z2898,Z4038⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),Z3339,Z4132⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3806,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1224,(R u98 (R u82 Z2586 82) 98),Z3965⟩,⟨Z539,(R (R Z1497 u95 95) u125 125),Z2978,Z4058⟩,⟨(R (R Z750 u31 31) u47 47),(R u40 (R u34 Z1800 34) 40),Z3489,Z4162⟩,⟨(R u18 Z981 18),(R (R u107 Z2220 107) u123 123),Z3873,(R u18 Z981 18)⟩⟩,⟨⟨Z315,Z1277,Z2700,Z3986⟩,⟨Z588,Z1530,(R u63 (R u59 Z3029 59) 63),Z4077⟩,⟨Z789,Z1900,Z3561,Z789⟩,⟨Z1058,Z2276,Z3908,Z1058⟩⟩,⟨⟨Z345,(R u82 Z1332 82),Z2793,Z4019⟩,⟨Z646,(R (R Z1629 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),Z4101⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2006 u104 104) u111 111),Z3641,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2338,Z3928,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1153 u31 31) u55 55),(R u112 Z2359 112),Z3935⟩,⟨(R Z401 u104 104),(R u59 Z1361 59),Z2805,Z4027⟩,⟨Z653,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R Z4108 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3733,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3954⟩,⟨(R u65 Z452 65),Z1447,Z2922,Z4045⟩,⟨Z701,(R u98 Z1736 98),Z3439,Z4149⟩,⟨Z935,(R u98 Z2152 98),Z3823,Z935⟩⟩,⟨⟨(R u65 Z239 65),Z1231,(R u59 Z2609 59),Z3971⟩,⟨Z546,Z1504,Z2997,Z4063⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),Z3500,Z4167⟩,⟨(R u82 Z1012 82),(R u107 Z2253 107),Z3881,(R u82 Z1012 82)⟩⟩,⟨⟨Z330,Z1288,(R u119 Z2738 119),Z3998⟩,⟨(R Z616 u92 92),Z1538,(R u59 Z3075 59),Z4084⟩,⟨(R u112 Z810 112),(R u40 (R u34 Z1917 34) 40),Z3595,(R u112 Z810 112)⟩,⟨Z1075,(R (R Z2302 u47 47) u61 61),Z3915,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u119 Z1159 119),Z2365,Z3939⟩,⟨(R u1 Z415 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),Z4031⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),Z3321,Z4112⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2094 107),Z3741,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z159,Z1200,(R Z2538 u115 115),Z3958⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),Z2948,Z4049⟩,⟨Z719,(R u98 (R Z1745 u66 66) 98),Z3460,(R Z4155 u115 115)⟩,⟨Z960,(R u98 Z2160 98),Z3830,Z960⟩⟩,⟨⟨Z277,Z1260,Z2654,Z3977⟩,⟨(R u107 Z554 107),Z1510,Z3013,Z4067⟩,⟨Z778,Z1880,Z3536,Z778⟩,⟨Z1032,(R u107 Z2257 107),Z3899,Z1032⟩⟩,⟨⟨Z335,(R u18 Z1297 18),Z2755,Z4010⟩,⟨Z622,Z1542,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4093⟩,⟨(R u112 Z816 112),(R u98 Z1938 98),Z3615,(R u112 Z816 112)⟩,⟨(R u18 Z1087 18),(R (R Z2323 u111 111) u125 125),Z3919,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1176 u95 95),(R u112 Z2370 112),Z3944⟩,⟨(R u1 Z426 1),Z1400,Z2859,Z4035⟩,⟨Z664,(R u98 (R u65 Z1692 65) 98),Z3328,Z4128⟩,⟨(R u82 Z906 82),(R u107 Z2106 107),Z3799,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1216,(R u34 (R u18 Z2561 18) 34),Z3962⟩,⟨Z513,Z1490,(R (R Z2964 u123 123) u125 125),Z4053⟩,⟨(R (R Z747 u31 31) u47 47),(R u107 Z1790 107),Z3465,Z4159⟩,⟨(R u18 Z971 18),(R u107 Z2211 107),Z3861,(R u18 Z971 18)⟩⟩,⟨⟨Z308,Z1268,Z2693,Z3982⟩,⟨(R u107 Z558 107),Z1516,(R u63 (R u59 Z3019 59) 63),Z4074⟩,⟨Z783,Z1892,Z3553,Z783⟩,⟨Z1048,(R u112 Z2266 112),Z3903,Z1048⟩⟩,⟨⟨Z342,(R u82 Z1322 82),Z2779,Z4016⟩,⟨Z633,Z1606,(R (R Z3198 u61 61) u64 64),Z4098⟩,⟨(R u112 Z822 112),Z1958,Z3620,(R u112 Z822 112)⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3924,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1187,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3948⟩,⟨(R u65 Z446 65),Z1411,(R (R Z2911 u104 104) u128 128),Z4040⟩,⟨Z692,(R u98 Z1730 98),Z3341,(R Z4141 u115 115)⟩,⟨(R u82 Z912 82),(R u34 Z2126 34),Z3808,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1225,(R u98 (R u82 Z2587 82) 98),Z3966⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2989,(R Z4059 u115 115)⟩,⟨Z751,(R u40 (R u34 Z1811 34) 40),Z3491,Z4163⟩,⟨(R u82 Z997 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3874,(R u82 Z997 82)⟩⟩,⟨⟨Z317,Z1280,(R (R Z2721 u55 55) u61 61),Z3988⟩,⟨Z590,Z1533,(R u63 (R u59 Z3031 59) 63),Z4078⟩,⟨Z791,Z1901,Z3572,Z791⟩,⟨Z1063,Z2285,Z3910,Z1063⟩⟩,⟨⟨Z346,Z1341,Z2794,Z4020⟩,⟨Z647,(R (R Z1630 u31 31) u64 64),Z3220,Z4102⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2014 40),Z3684,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,Z2339,Z3930,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),Z2361,Z3936⟩,⟨(R Z402 u104 104),(R Z1362 u31 31),(R u127 (R u119 Z2834 119) 127),(R Z4028 u115 115)⟩,⟨Z654,(R (R Z1656 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z4109⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2088 u43 43),Z3735,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z3955 u115 115)⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),(R u59 Z2927 59),Z4046⟩,⟨Z707,(R u98 Z1739 98),Z3452,Z4150⟩,⟨Z941,(R u98 Z2154 98),Z3826,Z941⟩⟩,⟨⟨Z244,Z1233,Z2647,Z3974⟩,⟨(R u107 Z548 107),Z1506,Z2998,Z4064⟩,⟨(R (R Z775 u95 95) u111 111),Z1852,Z3505,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1021 u92 92),(R u112 (R u107 Z2254 107) 112),Z3895,(R Z1021 u92 92)⟩⟩,⟨⟨Z331,(R u18 Z1290 18),(R u119 Z2739 119),(R Z4005 u115 115)⟩,⟨(R Z617 u92 92),Z1539,(R u59 Z3079 59),Z4090⟩,⟨Z811,(R u34 Z1922 34),Z3596,Z811⟩,⟨(R u18 Z1077 18),Z2307,Z3916,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u119 Z1162 119),(R u112 Z2367 112),Z3940⟩,⟨(R u1 Z417 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),Z4032⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),Z3323,Z4113⟩,⟨(R u82 Z901 82),Z2096,Z3756,(R u82 Z901 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1202,(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R Z510 u66 66),Z1478,(R (R Z2959 u123 123) u125 125),Z4050⟩,⟨Z721,Z1746,Z3462,(R Z4156 u115 115)⟩,⟨(R Z966 u115 115),(R u98 Z2163 98),Z3832,(R Z966 u115 115)⟩⟩,⟨⟨Z282,Z1262,Z2671,Z3978⟩,⟨Z555,Z1512,Z3015,Z4069⟩,⟨Z779,Z1882,Z3538,Z779⟩,⟨Z1038,(R u107 Z2258 107),Z3900,Z1038⟩⟩,⟨⟨Z336,(R u18 Z1299 18),Z2767,Z4012⟩,⟨Z625,Z1547,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4094⟩,⟨(R u112 Z818 112),(R u98 Z1948 98),Z3617,(R u112 Z818 112)⟩,⟨(R u18 Z1094 18),(R Z2324 u111 111),Z3920,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R u112 Z2371 112),Z3945⟩,⟨(R u65 Z434 65),Z1401,(R (R Z2881 u55 55) u64 64),Z4036⟩,⟨Z665,(R u98 (R u65 Z1694 65) 98),Z3335,Z4129⟩,⟨(R u82 Z907 82),Z2109,Z3801,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1217,(R u98 (R u82 Z2577 82) 98),Z3963⟩,⟨Z517,(R (R Z1495 u95 95) u125 125),Z2965,Z4055⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1795 u115 115),Z3467,Z4160⟩,⟨(R u18 Z972 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3866,(R u18 Z972 18)⟩⟩,⟨⟨Z309,Z1273,(R Z2696 u115 115),Z3983⟩,⟨Z559,Z1527,(R u63 (R u59 Z3023 59) 63),Z4075⟩,⟨Z785,Z1893,Z3559,Z785⟩,⟨Z1051,(R u112 Z2267 112),Z3905,Z1051⟩⟩,⟨⟨Z343,(R u82 Z1323 82),Z2787,Z4017⟩,⟨Z634,Z1617,(R (R Z3199 u61 61) u64 64),Z4099⟩,⟨(R u112 Z823 112),(R (R Z1984 u47 47) u55 55),Z3632,(R u112 Z823 112)⟩,⟨(R u82 Z1113 82),Z2329,Z3925,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1188,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3949⟩,⟨(R u65 Z447 65),Z1412,Z2912,Z4042⟩,⟨Z693,(R u98 Z1731 98),Z3375,(R Z4142 u115 115)⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),Z3809,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1226,(R u59 Z2596 59),Z3967⟩,⟨(R u107 Z542 107),Z1500,Z2992,Z4060⟩,⟨Z755,(R u98 Z1827 98),Z3495,Z4164⟩,⟨(R u82 Z1000 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3875,(R u82 Z1000 82)⟩⟩,⟨⟨Z318,Z1282,(R (R Z2722 u55 55) u61 61),Z3991⟩,⟨Z604,Z1534,(R u63 (R u59 Z3036 59) 63),Z4079⟩,⟨Z794,Z1903,Z3582,Z794⟩,⟨Z1064,(R (R Z2297 u47 47) u61 61),(R Z3912 u115 115),Z1064⟩⟩,⟨⟨Z347,(R u59 Z1345 59),Z2799,Z4021⟩,⟨Z650,(R (R Z1631 u31 31) u64 64),Z3221,Z4104⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2021 40),Z3696,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,(R u112 Z2356 112),Z3932,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
