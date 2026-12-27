import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 11879686315) (lf 120410953392339) (lf 66528305946681)) (node (lf 11745222791) (lf 837769598330101906) (lf 121510733439179) (lf 3326251)) (node (lf 50031738707979) (lf 68723839311917) (lf 16242262243) (lf 3252619)) (node (lf 123705863938193) (lf 15638143177) (lf 925743) (lf 123155906297886))) (node (node (lf 11208417415) (lf 3154436111) (lf 7852499029) (lf 1711436585662906428)) (node (lf 1543675923) (lf 1499191) (lf 53332555767837) (lf 3408193)) (node (lf 120409073868939) (lf 139100905971869) (lf 15503777959) (lf 1179664)) (node (lf 56628540137479) (lf 7315497035) (lf 132506990739632) (lf 123157516910646))) (node (node (lf 10403029131) (lf 62126769446929) (lf 1540279456911474710) (lf 3293443)) (node (lf 117110136348821) (lf 66524816023593) (lf 123709890928797) (lf 3424599)) (node (lf 8117414157133615890572) (lf 106115490054320) (lf 7315742795) (lf 1425454)) (node (lf 11879653543) (lf 14027415751) (lf 16309182643) (lf 117660629778496))) (node (node (lf 17043571204103) (lf 132503030800529) (lf 66526963769429) (lf 3408159)) (node (lf 963857191810515078) (lf 103916399583387) (lf 1585320401323032608) (lf 3162467)) (node (lf 35736342749213) (lf 15503909063) (lf 68726792478765) (lf 105563585773596)) (node (lf 129205167055019) (lf 15101206729) (lf 1135043461982863540) (lf 138552827412566)))) (node (node (node (node (lf 9799024774) (lf 136355146301546) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 133605361377491) (lf 1693419987324829752)) (node (lf 44533509398543) (lf 7852171315) (lf 120960977617098) (lf 3359031)) (node (lf 120407194837147) (lf 106115557187741) (lf 7047274535) (lf 3449251)) (node (lf 1008894837821505680) (lf 58829979607051) (lf 1648379043383132206) (lf 133051511095326))) (node (node (lf 110512261177481) (lf 96218744414351) (lf 16443416787) (lf 139104664395965)) (node (lf 10134659219) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 1286173) (lf 9298010295745849426076) (lf 66527500754985) (lf 102264245534736)) (node (lf 127005338443943) (lf 7315628109) (lf 1990771) (lf 136351656640566))) (node (node (lf 13624270987) (lf 132503030849709) (lf 14564384967) (lf 3514795)) (node (lf 47830836371475) (lf 136902151184565) (lf 139103053717661) (lf 3391835)) (node (lf 1288047087694594062) (lf 630857) (lf 7181459499) (lf 1753174)) (node (lf 11879653513) (lf 13960298694) (lf 68727597867123) (lf 128655746220096))) (node (node (lf 9731956875) (lf 8855301943827363070096) (lf 136904298930391) (lf 3522847)) (node (lf 1269787) (lf 103366643826842) (lf 123709890896033) (lf 3309929)) (node (lf 53330676293663) (lf 1646665) (lf 132507057873101) (lf 126454307012636)) (node (lf 1053944579064430763) (lf 15101206673) (lf 2040051) (lf 131956025983066)))) (node (node (node (node (lf 4764852231) (lf 138554706460786) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 1089988771796639890) (lf 16712016089)) (node (lf 114909770817679) (lf 12416622771) (lf 120410617757850) (lf 3522871)) (node (lf 120407060603019) (lf 103916399599773) (lf 128108608643271) (lf 3219847)) (node (lf 1417385) (lf 129207314784459) (lf 7584161873) (lf 126455514972206))) (node (node (lf 1006739467) (lf 96218677297294) (lf 14564368533) (lf 139104597278908)) (node (lf 12013723795) (lf 828762948696850582) (lf 139103322218715) (lf 3293509)) (node (lf 121506840682651) (lf 1441187618913452080) (lf 132506789404841) (lf 123154966773776)) (node (lf 819750800968704134) (lf 15906480331) (lf 1666395641519685682) (lf 119859250413626))) (node (node (lf 15944059559947) (lf 106114751783057) (lf 14430134423) (lf 3457297)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 9298167940976811344028) (lf 3244381)) (node (lf 88521357615247) (lf 1745101) (lf 130307900137643) (lf 1917034)) (node (lf 1400875) (lf 13557612686) (lf 139104933028083) (lf 138551351017536))) (node (node (lf 96217938927759) (lf 63225610002451) (lf 1117015867454570708) (lf 3260709)) (node (lf 32437539397643) (lf 35738222026805) (lf 123709823778976) (lf 3285391)) (node (lf 53330676293649) (lf 7047094345) (lf 139104396091597) (lf 136349911810076)) (node (lf 3288703019) (lf 132506252353737) (lf 1990887) (lf 126458870415456)))) (node (node (node (lf 9597689991) (lf 3288719399) (lf 6241820755) (lf 2072701)) (node (lf 7674638256168252850316) (lf 12416622741) (lf 68725987057755) (lf 3506491)) (node (lf 102815008776331) (lf 139101174472885) (lf 128108608413863) (lf 3441021)) (node (lf 1368103) (lf 129207314768011) (lf 132507057856689) (lf 102266795671606))) (node (node (lf 2885902347) (lf 35737416622097) (lf 1761367) (lf 3187075)) (node (lf 14161436819) (lf 35737953558569) (lf 139103053766861) (lf 3162443)) (node (lf 8117288054694580748428) (lf 106115557171361) (lf 1117024664621465768) (lf 136349106503696)) (node (lf 3825541159) (lf 14027432077) (lf 16443662515) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 53332287348821) (lf 3391773)) (node (lf 118208171532435) (lf 1414163272303001626) (lf 1843297) (lf 3440993)) (node (lf 87971601760398) (lf 1468229558448218118) (lf 1062978719843958954) (lf 2064508)) (node (lf 96218878664843) (lf 62128917192721) (lf 139104933028053) (lf 128657222615126))) (node (node (lf 10671480971) (lf 102816485367955) (lf 1558296054712647754) (lf 3309863)) (node (lf 50029859659795) (lf 33539064438813) (lf 194620672491619) (lf 3424627)) (node (lf 106113677910161) (lf 15638012103) (lf 1135037413930401964) (lf 102265185058846)) (node (lf 3288702989) (lf 8855446076609772716176) (lf 1892535) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 133605092925651) (lf 1693419988130267224)) (node (lf 11745353871) (lf 1089971177462849682) (lf 121510733439131) (lf 3211569)) (node (lf 87421711769747) (lf 68723839311901) (lf 1892455) (lf 3375481)) (node (lf 123708011454621) (lf 14564270217) (lf 876647) (lf 126454441230366))) (node (node (lf 13355901063) (lf 97318524510375) (lf 7852433429) (lf 1711436585126035516)) (node (lf 5570207763) (lf 1396146674501828646) (lf 68725987057741) (lf 3440961)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 132506990543024) (lf 126456051843126))) (node (node (lf 13624254603) (lf 91882494582086001678942224) (lf 1540279456911376406) (lf 3326211)) (node (lf 116560313360530) (lf 106115288719541) (lf 139103322218701) (lf 3490135)) (node (lf 1302559) (lf 106115490054304) (lf 7315742763) (lf 1490998)) (node (lf 12416524455) (lf 14027415695) (lf 133605898215603) (lf 119859653066816))) (node (node (lf 25840603766799) (lf 132504104607889) (lf 66526963769417) (lf 3440927)) (node (lf 963870386419851410) (lf 102816351084699) (lf 1585320401054597152) (lf 3228003)) (node (lf 53328528793629) (lf 14430036103) (lf 68726792233005) (lf 117658213859356)) (node (lf 129204361715851) (lf 16174948553) (lf 1117027414004367540) (lf 123159932829786)))) (node (node (node (node (lf 1105927) (lf 138554169589866) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 120410953375891) (lf 16712114409)) (node (lf 82209907429036952849072140) (lf 4094107701) (lf 120960977617050) (lf 3408183)) (node (lf 102814874558611) (lf 139101174472891) (lf 6913024071) (lf 3506553)) (node (lf 1008911880453062800) (lf 1486246156249423882) (lf 1974385) (lf 136350046027806))) (node (node (lf 109960827576454) (lf 96768768688294) (lf 14295916693) (lf 139104127525053)) (node (lf 10403094675) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 9298023808193998979228) (lf 13282160193960348811304) (lf 105562780467216)) (node (lf 100617059360903) (lf 7315496973) (lf 64329148424243) (lf 138550679928886))) (node (node (lf 11476885643) (lf 106114751783081) (lf 119311441649815) (lf 3547567)) (node (lf 47832446984211) (lf 136902151184553) (lf 139103053652125) (lf 3440987)) (node (lf 1288047087694561294) (lf 178126521466952) (lf 7181262891) (lf 1785946)) (node (lf 15637815465) (lf 114362766901390) (lf 66528306159701) (lf 131954281152576))) (node (node (lf 87420906365063) (lf 1466419) (lf 136904298930389) (lf 3178789)) (node (lf 32437673631771) (lf 103366643761306) (lf 123709622460577) (lf 3309933)) (node (lf 35736342732817) (lf 5436416071) (lf 132507057873069) (lf 128653330300956)) (node (lf 1053937981860438154) (lf 16174948497) (lf 2040039) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 114910844690577) (lf 12685058227) (lf 1810525) (lf 3359035)) (node (lf 120409073885339) (lf 139100906021037) (lf 128108608643239) (lf 3375485)) (node (lf 1482921) (lf 15772377291) (lf 7584161841) (lf 128654538260526))) (node (node (lf 2885787659) (lf 1450033) (lf 16443482325) (lf 139104060407996)) (node (lf 14161207443) (lf 1515577) (lf 123709890977949) (lf 3342661)) (node (lf 103914386186381) (lf 1441187618913452064) (lf 136905372803273) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 13758980237) (lf 1666395090623021106) (lf 123157785346106))) (node (node (lf 24740957921293) (lf 132504104607919) (lf 14430036119) (lf 3277077)) (node (lf 47832446984199) (lf 1531963) (lf 9298167940976811278492) (lf 3318163)) (node (lf 88521357582479) (lf 14228750536) (lf 129207851638955) (lf 1966192)) (node (lf 58827831894059) (lf 1712209) (lf 139104664576213) (lf 119861129461846))) (node (node (lf 10671497359) (lf 11289668611578937106450) (lf 1117012018962530504) (lf 3309861)) (node (lf 50029725442059) (lf 35738222026797) (lf 123709555343520) (lf 3482023)) (node (lf 88521357631633) (lf 7047159881) (lf 139104396091565) (lf 138548935098396)) (node (lf 4094009387) (lf 123709085524113) (lf 1990871) (lf 128657893703776)))) (node (node (node (lf 10134610055) (lf 3288719375) (lf 7852433491) (lf 68727329235005)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 53332555816989) (lf 3522875)) (node (lf 120407194820747) (lf 106115557073053) (lf 15504007367) (lf 3506557)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 132507057660081) (lf 105565330604086))) (node (node (lf 5033385995) (lf 62126769446959) (lf 48934106587159) (lf 3227907)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 121510733389981) (lf 3342667)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 1117020816129196200) (lf 138548129792016)) (node (lf 3825606697) (lf 15906611405) (lf 134706483585203) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 53332287348809) (lf 3490077)) (node (lf 100615985488007) (lf 1414163272302936090) (lf 53332555800657) (lf 3490145)) (node (lf 87421510402190) (lf 14430052551) (lf 129758144315562) (lf 86871887822876)) (node (lf 129204361732267) (lf 15101206733) (lf 139104933028021) (lf 131955757547606))) (node (node (lf 11745222795) (lf 133603213615283) (lf 1558296054712647706) (lf 3326247)) (node (lf 32437673615371) (lf 68723570860077) (lf 133606435250403) (lf 3506547)) (node (lf 123705863954577) (lf 13490512009) (lf 1135039063399170220) (lf 105563719991326)) (node (lf 7315267629) (lf 1728595) (lf 1761463) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 133605361361107) (lf 1693419988130267192)) (node (lf 6420178585566483398790) (lf 1089973376486105234) (lf 121510733373595) (lf 3162419)) (node (lf 87421711769739) (lf 106115557187765) (lf 57731273482279) (lf 3408249)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 876591) (lf 128653464518686))) (node (node (lf 13356032135) (lf 97318524510351) (lf 14564368595) (lf 139104664527069)) (node (lf 1812127763) (lf 1396146674501828630) (lf 53332555702301) (lf 3506497)) (node (lf 8043492070650799079562) (lf 7084401006900703232156) (lf 1908841) (lf 86871082516496)) (node (lf 100617059377319) (lf 7315529805) (lf 132506722107568) (lf 128655075131446))) (node (node (lf 10403045515) (lf 106114751783085) (lf 1540278906820018198) (lf 3350935)) (node (lf 1237015) (lf 136901614297269) (lf 123709890863261) (lf 3539287)) (node (lf 10551681742394114621454) (lf 106115489988768) (lf 59930565173323) (lf 1523770)) (node (lf 15637749927) (lf 14027382927) (lf 1099011914909499570) (lf 123158187999296))) (node (node (lf 9961448974183116652550) (lf 7084346957107568115856) (lf 123709622509781) (lf 3473695)) (node (lf 963870385950048390) (lf 846779546229620890) (lf 123709890961617) (lf 3309923)) (node (lf 35736342749201) (lf 15503777927) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 129205167022219) (lf 14027399313) (lf 1135041812513849524) (lf 126458467762266)))) (node (node (node (node (lf 1543626759) (lf 136355548954736) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 133605361344659) (lf 16712114393)) (node (lf 82209907429036952849072136) (lf 3825639445) (lf 120960977551514) (lf 3424567)) (node (lf 120407060603027) (lf 103916399665309) (lf 6912794663) (lf 3539321)) (node (lf 368681) (lf 14698520779) (lf 7584194665) (lf 138549069316126))) (node (node (lf 109962438189190) (lf 96768768688270) (lf 14832836821) (lf 139104597410012)) (node (lf 12013707411) (lf 12416639155) (lf 123709890978005) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 136905372803303) (lf 117657408552976)) (node (lf 127005875364007) (lf 14027432139) (lf 1666395641519816786) (lf 105565599039546))) (node (node (lf 13624369291) (lf 97318524493969) (lf 14430134471) (lf 3383707)) (node (lf 30238650327047) (lf 864792845495992488) (lf 9298167940976811344076) (lf 3490139)) (node (lf 1288046537603203086) (lf 1679561) (lf 130307900334283) (lf 1835104)) (node (lf 15637881001) (lf 13960298638) (lf 68727597867061) (lf 133053792796736))) (node (node (lf 96216999387271) (lf 63225610018867) (lf 136904298930377) (lf 3195173)) (node (lf 50029859676187) (lf 102816283967642) (lf 123709823844560) (lf 3342701)) (node (lf 53328528777233) (lf 5973286983) (lf 139104127639757) (lf 131951865233436)) (node (lf 1053944578930204810) (lf 132506252353741) (lf 2040023) (lf 136354072559706)))) (node (node (node (lf 4764917767) (lf 26941189349415) (lf 1089990970954113170) (lf 136905641238713)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 53332555817045) (lf 3391803)) (node (lf 102815008776339) (lf 139100906021021) (lf 15638257863) (lf 3391869)) (node (lf 1482925) (lf 14698504331) (lf 7583965233) (lf 131953073193006))) (node (node (lf 2885804043) (lf 35737416622125) (lf 16443416725) (lf 1139544861982818492)) (node (lf 12013756563) (lf 35737953558581) (lf 139103053766869) (lf 3211591)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 136905372803241) (lf 128652524994576)) (node (lf 1035927981128999046) (lf 14832771277) (lf 16443662563) (lf 126456320278586))) (node (node (lf 42333143965709) (lf 132503030849681) (lf 972895731106496662) (lf 3277079)) (node (lf 10256632915856606773254) (lf 33539064487963) (lf 9298154428528259072156) (lf 3375457)) (node (lf 87971601793174) (lf 1630279) (lf 129758144512202) (lf 1982578)) (node (lf 10994736874783114616842) (lf 53331750395921) (lf 139104664576181) (lf 123159664394326))) (node (node (lf 11745239183) (lf 11289920813158069854226) (lf 1117015867454570696) (lf 3326245)) (node (lf 50031738724379) (lf 35738222026781) (lf 1013430876934635680) (lf 3359091)) (node (lf 106113677910173) (lf 14027399367) (lf 132507057627309) (lf 95668115193886)) (node (lf 3020251149) (lf 132505178546321) (lf 1990839) (lf 131956428636256)))) (node (node (node (lf 11208351879) (lf 3154468903) (lf 6241853525) (lf 1711436585663037532)) (node (lf 7674638256168252833928) (lf 12685058197) (lf 68725718605853) (lf 3350935)) (node (lf 120409073901723) (lf 139101174472877) (lf 15504007335) (lf 3539325)) (node (lf 56628540153895) (lf 5436448843) (lf 132506789224625) (lf 117659958689846))) (node (node (lf 5033517067) (lf 35737416605713) (lf 1540279456911474758) (lf 3260675)) (node (lf 1243039680132456466) (lf 66524279136297) (lf 139103053766813) (lf 3359063)) (node (lf 8117414157133615939724) (lf 106115288670369) (lf 1117024664621220008) (lf 1277980)) (node (lf 3825541129) (lf 14832738445) (lf 16309313747) (lf 136351925076026))) (node (node (lf 1171471) (lf 106114751733905) (lf 66526963769431) (lf 3522845)) (node (lf 118208171532423) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3514795)) (node (lf 1318945) (lf 15503794375) (lf 129207784521898) (lf 100066027552796)) (node (lf 129205167038635) (lf 16174948557) (lf 139104664330421) (lf 133055269191766))) (node (node (lf 96217938911367) (lf 102816619585683) (lf 1558296054712582170) (lf 3244331)) (node (lf 50029859659787) (lf 68723570860061) (lf 15705358563) (lf 3539315)) (node (lf 123708011454623) (lf 14564335817) (lf 925803) (lf 117658348077086)) (node (lf 7315365933) (lf 63227757764691) (lf 1117025763931635894) (lf 131956831289446))))) (node (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 120410819158163) (lf 1693419988130136120)) (node (lf 1187857) (lf 1482805) (lf 120410684874907) (lf 3277107)) (node (lf 102815008792731) (lf 106115557187757) (lf 7047274567) (lf 3424633)) (node (lf 864779649745649808) (lf 1663051) (lf 843823) (lf 131951999451166))) (node (node (lf 7305658333200028598407) (lf 97318524477583) (lf 14832804051) (lf 139104664527037)) (node (lf 5570256915) (lf 1396146674501730326) (lf 68725987057693) (lf 3522881)) (node (lf 8043618171440365453450) (lf 9298023808194401697964) (lf 66527500755017) (lf 100065222246416)) (node (lf 96218610196615) (lf 5436448781) (lf 1085497268139327664) (lf 131953610063926))) (node (node (lf 11476787339) (lf 97318524526737) (lf 119311441748119) (lf 3449251)) (node (lf 30238650327059) (lf 106115288719529) (lf 139103322218653) (lf 3359067)) (node (lf 1288047087694594070) (lf 106115221553312) (lf 7181459531) (lf 1572928)) (node (lf 12416589993) (lf 13624729743) (lf 2007157) (lf 126456722931776))) (node (node (lf 87420906365067) (lf 8855234388183685070992) (lf 123709622509769) (lf 3490079)) (node (lf 963870386419851398) (lf 103366643826858) (lf 123709890961569) (lf 3342691)) (node (lf 53328528793617) (lf 1035945575462789254) (lf 139104396091627) (lf 123155772080156)) (node (lf 837765199746654346) (lf 16175079633) (lf 1135043461982617780) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 981902380739747986) (lf 16712114361)) (node (lf 97317584773263) (lf 7852204085) (lf 990912328639266970) (lf 3506487)) (node (lf 102814874558603) (lf 139100906021045) (lf 15638257891) (lf 3187075)) (node (lf 160532187676712) (lf 15772262603) (lf 7584194641) (lf 123156980039726))) (node (node (lf 109962438246537) (lf 96768768655502) (lf 16443449557) (lf 139104597409980)) (node (lf 10403111059) (lf 12282290327) (lf 123709890977997) (lf 3227973)) (node (lf 103914654638235) (lf 35738222010417) (lf 132506789404873) (lf 119856431841296)) (node (lf 127005338427527) (lf 14832738507) (lf 1666395641519816754) (lf 117660227125306))) (node (node (lf 13624500363) (lf 132503030849705) (lf 118211661586583) (lf 3244303)) (node (lf 47830836371463) (lf 1116998273120780468) (lf 8265136760400524181660) (lf 3539291)) (node (lf 88521357615255) (lf 1745097) (lf 130307900334251) (lf 1884262)) (node (lf 8560118009301034123400) (lf 13960265870) (lf 13724936101522781667380) (lf 136352327729216))) (node (node (lf 9731956871) (lf 63225878470707) (lf 1008925627905638600) (lf 3227941)) (node (lf 50029725442067) (lf 1548349) (lf 123709823844512) (lf 3244399)) (node (lf 53330676293661) (lf 5973352521) (lf 139104127639725) (lf 133051376877596)) (node (lf 1417261) (lf 123709085556881) (lf 2039991) (lf 138553095848026)))) (node (node (node (lf 4765048839) (lf 3288719403) (lf 1744981) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 53332555817037) (lf 3440955)) (node (lf 120407194820755) (lf 106115557138589) (lf 15638257831) (lf 3416479)) (node (lf 12081004712) (lf 15772246155) (lf 132507057856721) (lf 136351119769646))) (node (node (lf 5033287691) (lf 35737416622121) (lf 9003002018649834406036) (lf 3162371)) (node (lf 14161240211) (lf 66524279136309) (lf 121510733455517) (lf 3342663)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 132506789159081) (lf 131951059927056)) (node (lf 1035927981531652230) (lf 15906513101) (lf 16443662547) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 1777753) (lf 3375389)) (node (lf 100615985488019) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3408225)) (node (lf 87971601793166) (lf 56630687883271) (lf 129758144512170) (lf 2031736)) (node (lf 102816082665643) (lf 53331750363153) (lf 134706483601589) (lf 126458199326806))) (node (node (lf 96217938911371) (lf 102816619602099) (lf 1794139) (lf 3211559)) (node (lf 32437673615379) (lf 68723839311931) (lf 1859683) (lf 3391859)) (node (lf 123705863954589) (lf 14564270279) (lf 1080994218401956012) (lf 100066161770526)) (node (lf 7315234859) (lf 132506252353681) (lf 1892567) (lf 136354475212896)))) (node (node (node (lf 13355835527) (lf 3154468879) (lf 5973385237) (lf 1711436585663037500)) (node (lf 1204243) (lf 16443220149) (lf 68725987057749) (lf 3375425)) (node (lf 120409073868947) (lf 139101174472861) (lf 127008828350631) (lf 3383707)) (node (lf 30239724199943) (lf 6241755211) (lf 132506990739664) (lf 119858981978166))) (node (node (lf 9597722763) (lf 35737416572945) (lf 12617969311018801217558) (lf 3285391)) (node (lf 99516339626131) (lf 66524816023605) (lf 139103322218709) (lf 3408215)) (node (lf 8117414155484147122316) (lf 869298094524989600) (lf 1925227) (lf 1294366)) (node (lf 7046897705) (lf 15906480269) (lf 16309313715) (lf 138550948364346))) (node (node (lf 17043571204107) (lf 132504104607913) (lf 66526426882121) (lf 3359007)) (node (lf 118209782210711) (lf 103916399648939) (lf 1585320401323098144) (lf 3539297)) (node (lf 18144022470673) (lf 13490512007) (lf 1941613) (lf 102265050841116)) (node (lf 102816082649227) (lf 14027432081) (lf 1135043461982863572) (lf 136353804124246))) (node (node (lf 10671480967) (lf 133603213598867) (lf 1558295504352788506) (lf 3309867)) (node (lf 50031738740763) (lf 68723839311925) (lf 16242229475) (lf 3309941)) (node (lf 106113677893777) (lf 15638077641) (lf 925799) (lf 119857371365406)) (node (lf 7315234829) (lf 63228026216531) (lf 2039929) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16043c880750e65 0xdf41a948158afe 0xf441ba83cc902f 0x1ff42c087909033) (w 0x15fc2c387949037 0x1c7c32f481b9036 0xcd440fc69f103b 0x208e07f81469043)) (q (w 0x1a9a412c3df0799 0x192435246a78c96 0x1c1a413c667066e 0x20ae35188298e12) (w 0x1eca416c3370c0a 0x1c2436c482f81fe 0x138c383c7071063 0x6c00448338c0e))) (q (q (w 0x1b5241bc0b1106b 0x1c7c3814839903a 0x1a4e38f86929077 0x20ec344483d8daa) (w 0x20fe1c984889077 0x22420c37f0a79 0xeb440b48438092 0xf7c1f28352908b)) (q (w 0x19a6325866887bf 0x1db2423c1e10461 0x208a424c7e90936 0x21360b4884b81a2) (w 0xf3a427c2f50ed9 0x15fc3a9485186aa 0x21560e081b490a7 0x1ff242bc22d0462)))) (q (q (q (w 0x5223fec57d0b06 0x594398485981fe 0x11743a4485b82d2 0x217e0ae84e310bb) (w 0xf3a430c27f0011 0x1c3c342486387d2 0x1a160c782750cd6 0xa8a432c0df02b5)) (q (w 0x146429d48678576 0xbdc198486986f2 0xdd41ee835290d7 0x21be148828090db) (w 0x21c610182050c5d 0x562439c6930d3d 0x19c40c7487582fa 0x167a31fc6530c7e))) (q (q (w 0x109442246538ace 0x123424584ef09e2 0x1b4438086ae8ce3 0x1552254c4a90696) (w 0x207c0a548778ace 0xc243df4879866a 0xc543d6487b8fa2 0x2243dc87b063e)) (q (w 0xbac13e887d83be 0x1c5c36b487f85d2 0xf9c27948818e2a 0x221604181569107) (w 0x1b6a443c64d0e25 0x222635286db8dba 0x97c1a3488b89c2 0x223e1f884f2911b))))) (q (q (q (q (w 0x97c448c319032d 0x191c3464893840e 0x197e443865e8c8f 0x514346c83909c1) (w 0x1c5438b86a0828b 0x2244bc335112b 0x2244cc10d0222 0x1b1a44dc10b021e)) (q (w 0x227e36a889d8e3e 0x1a52450c6490d31 0x228e33086958e2e 0x1ec2450c8a10d99) (w 0x1c4a452c89b1132 0x12f43fc48a7913a 0x222e44583349153 0x1aca05ec63f0179))) (q (q (w 0x19d41a5863f8c8a 0x22b61f083529157 0x13bc27984c3097e 0x22c61b083c8915f) (w 0xd4a456c4af1159 0xd12459c4c3097e 0xe3424648b58416 0x1e400448b78972)) (q (w 0x22ee1ed83529173 0x181a344c71f0d11 0x1a2434f48bd9056 0x2306324868e917f) (w 0x1b02461c667054e 0x231e33188c58e12 0x1c7c35e48c98886 0x198a465c7030d7b)))) (q (q (q (w 0x230415448cd8c8e 0x9141a248cf8cce 0x234e25c835291a3 0x1e843ce845d0f51) (w 0x235635e86d48f3b 0x199a38ac7170e29 0xaec3fb46498c92 0x55a333c7a10f8a)) (q (w 0x236608c88d780f2 0x8b246dc245032d 0x1aac1a548dd8106 0x16042c3852a91bf) (w 0x63c32286748a57 0xd2c14686b30c8b 0x23861ca848c8ceb 0x55a471c0b30915))) (q (q (w 0x92c46d48e580ee 0x19b6336818e91b7 0xcd2473c30b05d1 0x45400448e99112) (w 0x78411548eb8232 0x23be03b815a91db 0x7842ad48f18232 0x23d6041815a91e7)) (q (w 0x1d0247bc2530681 0x23ee3a888f98b0a 0x2247ec3950011 0x13ec2ab48ff84fa) (w 0x240e08b81549203 0x22ca482c1170011 0x1c5c364490787e2 0x11ec485c6bf1213)))))) (q (q (q (q (q (w 0x243e2218748921b 0xf6c1e683af09e1 0x9641a249118106 0x21a248ac31d1227) (w 0xe542444869838a 0x1e1c2be8784922f 0x246e0d682309233 0xf3c1e68367009e)) (q (w 0xffc3f2491d80f6 0xbdc17a8772923f 0x1ed417a87689243 0x168c102822a9247) (w 0x52a492c3e70492 0x3b43f14827904e 0x77c11649278ece 0x1692495c07b1253))) (q (q (w 0xdfc29d486d90da 0x2012496c5a30b42 0x8ba497c5830afe 0xb9a498c1a50496) (w 0x1692499c30504ee 0x1e5249ac37d0702 0x1e4a3cac8050b0a 0x1e563ca85810afa)) (q (w 0x1e3e3c785850fe5 0x1d9c3fc849d0fc5 0x24de1db857a900b 0x24e61a7835107f1) (w 0xb3c16881c70689 0xf3a167c29b0c1e 0x654168493b86ca 0x8e419b493d8322)))) (q (q (q (w 0x25061e0859e927f 0xb9c17580b50505 0x1be638486f89287 0xeb41cd47098d2e) (w 0x1c7e38f86f4928b 0xedc2bc49478d3e 0x7344a4c5a50b42 0x253629d85a49297)) (q (w 0x24b42bc834d076e 0x254613e82e8929f 0x254e31088950665 0x255637b87170d15) (w 0x22e237ac8870de9 0x364004488780fe 0xf4c1e7495781ba 0x17dc2f987fe92b3))) (q (q (w 0x1f5c2f887dc92b7 0xa5c174495b92b6 0x1c54382495d8522 0x2586100819692bf) (w 0xba4176820303d5 0x2596387863692c7 0x259e0c780010cd6 0x1e2a4b4c3c30b49)) (q (w 0x1c5c37b496b8b92 0x25b604187408def 0x1f7e40085f70fbd 0x1f7c2f585ed0fad) (w 0x25ae4b5878c8fbf 0x18de31c86370001 0x2231cc37506cd 0xf3a4b7c0db01ae))))) (q (q (q (q (w 0x238c0ad49718046 0x17242d848e3822e 0xf4431c83cc92e7 0x8bc10081ec8c73) (w 0x109c26b49758462 0x25de15d875689af 0xd024bcc87305b5 0x6440c9825f0652)) (q (w 0x1ef40e9879692f7 0x1e5e08e848a83a7 0xd4a4bec2930505 0xf242bd897f87c6) (w 0x123422684010776 0x192c34d49818922 0x1a6e2af86228c97 0x1c4a4c1c5c90c41))) (q (q (w 0x1fc0ac49858d26 0x12c026855c930f 0x262e1c983d09313 0x15742aa82051301) (w 0x17dc2f984ff0726 0x11c024855c9303 0x263e15d8336931b 0x8c24c8c5670aad)) (q (w 0x8ba4c9c19903a2 0x7841164995804a 0x26661878196932f 0x266e2e382ef0c61) (w 0x1dea4cec5670c59 0x1f4004499f8576 0x17ac2f484fe9343 0x17d42fc84fe9347)))) (q (q (q (w 0x234e25a88d2934b 0x102c24849a78912 0x47c24549a9823e 0x12241ad88d29357) (w 0xa7c31649ad87a2 0x82c11649af8c66 0x81c11649b1840a 0x70411649b38406)) (q (w 0x70401081b4936b 0x178a4dbc22d0462 0x11344d649b9852a 0x12c118444d87a2) (w 0x18b414f85e2935b 0x9bc16c49bb8c66 0x26fe2148410937b 0xf3a4e0c2c70681))) (q (q (w 0xa5414149c387c6 0x271e2cd8576938b 0x18ca4e4c52f0b3d 0x1c3c35c49cb8866) (w 0x27360be81548d73 0x22b24e7c9050fd9 0x13bc27988ad895a 0x274e1f384ec93a3)) (q (w 0x18c24eac5250a45 0xde40e749d78616 0x840ad437b86f6 0x121c0ad49d980fe) (w 0x1026204849093b7 0xd4a4eec36107a1 0xbf43b049df895e 0x278e216835293c3))))))) (q (q (q (q (q (q (w 0xf224f2c0830799 0x65413449e786b6 0x168c0e5853a93d3 0x119c1a949eb8b3e) (w 0x5dc27849ed88ca 0x27c6236835293df 0x277a4f9c37706a5 0x78c11849df895a)) (q (w 0x27de107857693eb 0x22d245dc3e11175 0xf4245ac937041e 0xf9c1e449378106) (w 0xd1c14b834493f3 0x64c0ca826713f7 0x1934389862293fb 0x44b286aa8c9b))) (q (q (w 0xa4c1a149658696 0x179a437c86f0502 0xb422f3c629053e 0xd141a189ff838e) (w 0xfc61f883529403 0x13ba501c06702ad 0x11cc502c4f3076a 0xd4a503c34d06a2)) (q (w 0x22ac0c74a0987e6 0x13c41be84ee9157 0x283617786329417 0xd9a507c42f0c59) (w 0xa41a94a1186f6 0x284e05980e48053 0x134a474c8e909bd 0x138a268c4d106a2)))) (q (q (q (w 0x70c0cb44d387b2 0x11400e8008942b 0x28661c983c8942f 0x22aa50dc4b10c61) (w 0xb0421183ab03fe 0x4b43108623057e 0x195c38983330256 0x20e426f41ff8d3e)) (q (w 0x147e28f84fe8757 0x13fa32bc7170cc1 0x7fa50ec5f30bee 0x7fe0b0830301da) (w 0x287e15288cd0295 0x178a510c3030665 0xcca2ddc2950b76 0xeec2bc4a23917a))) (q (q (w 0x289e08e82e8944b 0x193623c864d0d8d 0x1692363c25f0b41 0x23542714a298a5a) (w 0x195e32b86c89457 0x1b2607f847d1046 0x28b611985250b49 0xfc24f8c46b13e1)) (q (w 0x82c51243f187da 0xb9a517c5a50b3e 0x138a518c295053e 0x28d60a48a339072) (w 0x1cf251bc0eb028d 0x11f251cc72102be 0x26d41184a3b8932 0x13402283cc936b))))) (q (q (q (q (w 0x11ec44f84de947b 0x190c34e86ba947f 0x1552520c0010716 0x290e1c7856d8ada) (w 0x1b0a522c10902ad 0x233415248c19182 0x29261658196948f 0x1b06360883109bd)) (q (w 0x51a418ca33028d 0x28ce06888c99192 0x79a525c31f0685 0x1acc1a54a4d840a) (w 0x293e44a86228d67 0x29462bd82050ab9 0x73a361c6dd0d85 0xe5c0044a538056))) (q (q (w 0x295e3538a2094ab 0x1aa43484a598dbe 0x296e1e983c88d23 0x29761e6801f0791) (w 0xd1a52fc2fd05b1 0xf9c52e4a61839a 0x299634882a894c7 0x299e1e48a5d06cd)) (q (w 0x13b2534c0d1028d 0x1aaa535c3bb076e 0x1aae1a586e10e1e 0x173c35886d30dfd) (w 0x231422045cf8696 0x1abc1a546ff8db2 0x29b61c38a668d5f 0x299a537c5d10c59)))) (q (q (q (w 0xd4c45d8a71871e 0xe44257848894e7 0x29de07f847c94eb 0x19ea358c6b10695) (w 0x27aa31fc34b0c7e 0x14d40cb43ed87da 0x1b3636e86cc8cf7 0xa9253cc1210921)) (q (w 0x12d43164a7b81a2 0x296652c84de94fb 0x29fe2e984bf0c59 0x2a062d08259032d) (w 0x13ca541c2ef0681 0x20fa542c4f1085a 0xc241744a87895a 0x14942d04a89820e))) (q (q (w 0x2a3605880089517 0x1882547c3d309c5 0x14b42cf4a91930a 0x179e21985e69527) (w 0x24fac07713e9 0x190c00046418c82 0x18ee31d80008c87 0x63a000c63d0001)) (q (w 0x19bc0c7463d8cd6 0x63e339818e8cd7 0x16221a5c6ad0695 0x1c5c32c45898dde) (w 0x194637986508cb3 0x197232dc6dd0cb5 0x1c3c370465d8d52 0x19b6388866c8cdf)))))) (q (q (q (q (q (w 0x1b8a1a5c7110695 0x1c0431d46738e02 0x19ae380866a8c77 0x2354c7010d5d) (w 0x1b4c32040018de2 0x1ab636986b08c83 0x190a340c69d0d01 0x10a42dd46438d3a)) (q (w 0x1a761db89c68b77 0xf22357c0031239 0x9400446b186aa 0x82c0c8894c8da7) (w 0x1b864f586dd8af2 0xcca371c0f514bd 0xeec2d146ef85ea 0x149c29488aa8de3))) (q (q (w 0x1bce00d80e48a4f 0x299a380c04b03d5 0x3b4534470f871a 0x1c5e2b889ea8e23) (w 0xf3c1e480490735 0x169410585789157 0x464004491d8b3e 0x188c453847c929b)) (q (w 0x271e17e849d01ea 0x188a52fc31b0689 0x190c373465f8cbe 0x2a5e02381ea952b) (w 0x2a6619b882b0c11 0x168c2cf82330a4a 0x2a7600281269537 0x2a0a54fc30b0c65)))) (q (q (q (w 0x229c23d4a838566 0x29261648a48914f 0xbf407a88a70c41 0x16b42a2861c914f) (w 0xf3a2a2c71508f2 0x126024800306ce 0x2a8e5338aa18736 0x221a552c81f0665)) (q (w 0x10a4318488781ae 0xc0c44b8620954f 0x18c244bc5c9093a 0x5ac44b4aa9862a) (w 0x2ab6102857a9557 0x1baa528ca510aa9 0x7f4375c5650d5a 0x2a5654a84f8955f))) (q (q (w 0x1232558c50b0b59 0x1ac0ac4ab38726 0x214602e885080d7 0x121c51e8a5d0011) (w 0x29860e58a60956b 0xd12453c49d114d 0x65a55bc259060e 0x1adc1ac4ab9852e)) (q (w 0x3a42464abb8c86 0x2afe2ec862c957b 0x29a2528c39314a1 0x127423d4ac181d2) (w 0xa7c3194ac381da 0x4f405580c2958b 0x132c1a940ab8282 0x2b1e319813d8992))))) (q (q (q (q (w 0x283a564c2070c65 0x2b2e4dd8a0f885a 0xd12566c5f713d5 0x13e42d74acf84c6) (w 0xde41ba859e95a3 0x168c1bf85a095a7 0x2b5e059800895ab 0x12ae35486d10955)) (q (w 0x1aa62b483910aa9 0x137a368c56715a5 0x2b6e3108ad99102 0xba256ec6790345) (w 0xc2c1754adf890a 0x2b8e3208adc95c3 0xbaa37fc6ff09bd 0x2b96176897d92fa))) (q (q (w 0x194a573c68d028d 0xbaa574c37d0702 0x2dc2084aeb821e 0xe4453a8aed891a) (w 0x13c253ac351095e 0x12740ff4aef87e2 0xc1c0ee82ea83ff 0x2bbc23284ee95e3)) (q (w 0xd34297891c95e7 0x2bde574888e95eb 0x12de25d84b706a5 0x15542ae83bb1559) (w 0x19ac33e81d4955b 0x188a33ec1f10cd7 0xbf42708af99102 0x98c2d14afb894e)))) (q (q (q (w 0x2bfe2b8862c95fb 0xd4a580c5690aa9 0xed440b4b038a66 0x15a42cf4817885a) (w 0x2bb65768488960b 0xcd2583c2f70665 0xe442b64b0985ee 0x15bc18986328adb)) (q (w 0x176c18786309617 0x2c3e08f8008961b 0x17924a8c9510011 0xc8c319429f853e) (w 0x65a588c56f0bcb 0x8041324b138bb6 0x2c5e1f88652962b 0x65a58cc2f711d1))) (q (q (w 0xbcc31e4b1b84ee 0x2c161f88b04963b 0x11ba58fc20f0c61 0xd4a590c34d06a2) (w 0x124c55e4b23876a 0x2c962b9862e957b 0x55a358c3870d61 0x11e2593c07302e6)) (q (w 0x1af444e843d0d62 0x2ab41a88aec8d63 0x14b43c84b2994a2 0x1e463c985830f2a) (w 0x299a3c9c07302ad 0x20fa595c3c906ee 0x205c3164b2d884a 0x2cc61c68aec965f)))))))) (q (q (q (q (q (q (q (w 0x290435b834906b1 0x5401d80a50c86 0x110421e847908f6 0x90c33686828077) (w 0xd2635c838a8487 0x15bc317468391be 0x10cc214883e8d73 0x2cd61a88b309667)) (q (w 0x2afe4698abf06a5 0x2ca2421c843079d 0x12dc2464b298726 0x10f400a8358966f) (w 0x163430e43598882 0xea2c6c5c90c06 0x11c1e6403b87fe 0x2cb62168b2c9673))) (q (q (w 0x163259dc35d0791 0x1b5c36c87151052 0x164c19b44dd89ba 0xe3c580458d8c12) (w 0x123405b8ab48b27 0xd1a55ac393107e 0x1c1c26f4b018312 0x224618e88908e0f)) (q (w 0x180a59ec34f099d 0x163c2c8861d12be 0x52a26ec5c909ba 0xffc358458f81a2) (w 0x47c09080088d63 0x2cfe1d789e292bf 0x12425a0c3970799 0x20925a1c40d023e)))) (q (q (q (w 0xec42cf4825871e 0x25fe1ee897e968b 0x29c24f3c3e313cd 0x283c1a94a71869a) (w 0x16925a3c56715d2 0x1340ab4b49838e 0xec436e4b4b87a2 0x2d165a2891c8dbb)) (q (w 0x1b1a36ec6dd13d5 0x9fc1764b4d8a62 0x11f432b814c84ff 0x1b745334b4f81fe) (w 0x1af444e803a96a3 0x1a0a01dc4df0daa 0x1a1c1394b5381fa 0x2d4e1ce8b5284e7))) (q (q (w 0x25625aac45d09c5 0xd941e8495986aa 0x2d66203848a96af 0x1bea5adc37111bd) (w 0x15c44dd4b5d8d86 0x7040d84b5f86a2 0x2d8e1db835296c3 0x18c431683b713ed)) (q (w 0x2d961a8857693ef 0x11025b3c35f079d 0xffc21e4b6987fe 0x2db62e48a2296d7) (w 0x5525b7c86105d1 0x242c2224b7181ae 0x228416d4b7388f2 0x2dde1bb88aa96eb))))) (q (q (q (q (w 0xd341bb8ae91155 0x13c423688b296f3 0x17543174b7b89e6 0xd4c1dd859e96fb) (w 0x2e062b98a4896ff 0x274a5c1c3db13e1 0x184c2cf4b858962 0x2e2614d8342970f)) (q (w 0x65a5c5c20b0c5d 0x129c56d4b8d860a 0x2e460398158971f 0x11ea5c9c3b300b1) (w 0x126458c4b9581ea 0x2e5e0f1855a9633 0x107c14680a30179 0x4ac23d81bb03f2))) (q (q (w 0x22741998335025a 0x1b7c36a86a70cba 0x107c33a40a385ea 0x4ac0dd81f9074e) (w 0x129c52c40bd825a 0xc0c25388e883f3 0x107e0f082ec851b 0x188a33ac4fb0ab9)) (q (w 0x293c5844a5985fa 0x2e660f282ec949f 0x2e6e188830d032d 0x2e7607b80fb0c85) (w 0x2e7e15f82ff0665 0xbfc199828f0c41 0x8d411b863c9743 0xbdc4bc8b089747)))) (q (q (q (w 0x13142608352974b 0x8d411b818e974f 0x8de14982ec846b 0x44c1754ba985d6) (w 0x741138b609757 0x2d8624d8a3e844f 0x8ba5d6c5170455 0xc6c0cb4baf80da)) (q (w 0x7841754bb1862e 0x2ed62cd822c9767 0x225dbc59d045d 0x145c5db4bb98102) (w 0x2eee03d83d0976f 0x18c25dec425081d 0x6a40cb4bbf8526 0x290601b8a409783))) (q (q (w 0x147a5e1c0250461 0x2dc2444bc58b52 0x10942454bc7891a 0x20c1e74bc9885a) (w 0x13f42e285fc9797 0x137c44f8478979b 0x11fc485843c913f 0x2f4613d82e6979f)) (q (w 0x11c6238834f08e9 0x297a23ac3e909e1 0xebc4f94a5f84ae 0x1e724f9c3cd079e) (w 0xd0a5e9c5eb0bee 0x1d41174bd5862e 0x299c2f6853a97af 0x6d25ecc51506f2)))))) (q (q (q (q (q (w 0x114c0724bdb8a42 0x7140da44538046 0x2f7e0d4822a97bb 0xb9a5c6c3071719) (w 0x168a5f0c2eb016a 0x83402c4be3840e 0x52209cc1390276 0xd741a9420d81da)) (q (w 0x8c25f3c8b717cb 0x5b43ad4be98332 0x2fb6469848a97d7 0xf225f7c3030eb5) (w 0x9244964bf187c6 0x25e419a4bf38322 0x2fd6149832a92f3 0x109c5914bf7840e))) (q (q (w 0x62a591c491091a 0x6440f64bf984a6 0x2fee4ba8857036a 0x24dc4a2c945079d) (w 0x2ffe102819697fb 0x240a600c04b12e9 0x77c572490381b2 0x6d41b089369807)) (q (w 0x8bc11681c3009e 0x1e45a543618106 0xbd40b583349697 0x15745268554980b) (w 0x301e06c8154949b 0xf441e683751645 0x302608d815686eb 0x133a605c3930ab9)))) (q (q (q (w 0x3036318862f0776 0x16c2607c7090b61 0x157c2ad4c1184de 0xed41fc4c13870e) (w 0x305e13782a2982b 0x15ea14fc629053d 0x1c0724c19841e 0x109c2464c1b8006)) (q (w 0x104260eca790822 0xd7c4e14c1f884e 0x24741bc83ce86bf 0x2a9c5f6491d87c6) (w 0xd9a4e1c34f096a 0x130445d4aa787c6 0x1fc49d4bed89e6 0x308e1ae88b29843))) (q (q (w 0xa12612c37906cd 0xddc1b342858526 0x1440298966984f 0x259e299859e80a3) (w 0x1572614c56f032d 0x1102615c5570762 0x59c3954c2d81a2 0x552617c7c50ef6)) (q (w 0x12643ac4c31820e 0x129c26f4c338e96 0x30de2b58556986b 0x135261cc0d1143d) (w 0x30ee27684f30262 0x30ac2ab8c1905d5 0x8ac10181ec9833 0x30fe22e8a3e987b))))) (q (q (q (q (w 0x285e1168a170455 0x285a620c3ff147d 0x75c621c2eb17c2 0x120c2138412988b) (w 0x18bc21985e28827 0x31260eb8196988f 0x229e1ff85c9114d 0x8ac11781d91341)) (q (w 0x1c1c30349a18492 0x312e04181b28e0f 0x312a626c159130e 0x2e42484c4b803a) (w 0x314614b82e6989f 0x314e0e381c30455 0xc4c2b78c471615 0x30066008230988f))) (q (q (w 0x250a61fc3ff187d 0x109c2074c558626 0x272e4e585e298af 0x316611881db12e9) (w 0x155a62dc57317e5 0x317e0ed8c5d8ade 0x31860eb89b305d5 0x1782628c29118a1)) (q (w 0x126c3b949cb9396 0x23ac3d94c638932 0x319e1f885a498cb 0x31a63d9849b0ebd) (w 0x301a635c5670b41 0x4546034c6d8206 0x37403e815a980f 0x31c624c8a3e98df)))) (q (q (q (w 0xbaa639c13f0315 0xa0c1744c75823a 0x129c3f74c7792ba 0xbaa631cc630eca) (w 0x31e608c8157008e 0x20de0ab883705d1 0x258263dc5d10c5d 0x1b045b44c7d838e)) (q (w 0x20de63c88368d83 0x7842bbc3bb0aed 0x314463cc6310c5e 0x70c1174c7f8536) (w 0x320e4ae8a149903 0x4dc09d83bd00b1 0x32160f0855c877b 0x65a5e6c5f11799))) (q (q (w 0xc1c1828c8798a6 0xd341a784d49913 0x201663188049917 0xd1a505cc8b1415) (w 0x15dc3184c8d8596 0x7844a445778c5e 0x31fc1a14c8f8456 0x120c62b4c7f860a)) (q (w 0x8ba241c5c50be6 0xfbc5044c91835e 0x6c010822e87df 0x324e12481969413) (w 0x234c2674c95849e 0x10cc09e83b51166 0x1d040d68782992f 0x30da64cc5850b06))))))) (q (q (q (q (q (q (w 0x71c2d04c9b83b6 0x8bc02381ec993b 0x71c0e1819118a6 0x2eae18a8baa993f) (w 0x2672650c30b0681 0x18ca562c567158a 0x168264bc62f192e 0xc3c3174ca38a5a)) (q (w 0xfc42764ca58bb6 0x32a62b3862e994f 0x622655c5970c59 0x168c656c3e707d6) (w 0x32c6089848a995f 0x18ca659c4990efd 0xe4c1e64cb58926 0xfa403a83cc996f))) (q (q (w 0x32ee45989d29973 0x9a65ec3ff16e5 0x32fe03e80db0356 0x33063ab845d0e99) (w 0x11c1154cc38e92 0x8ac0d6892c808f 0x33160c88203041e 0x16ca023c047045d)) (q (w 0x2d761ff8b6916ba 0x331e0e581c5045d 0x206248ec34d1239 0x2522664c34d0736) (w 0x1dc4944ccb8a6a 0xbac0ef8a8c9253 0x122c4024ccd85d2 0x1a0435d4ccf8926)))) (q (q (q (w 0x1c940b887808d77 0x10c02d485b90b6 0x19c6259867099a3 0x334e27884651175) (w 0xd4a66ac9ed09e5 0x5bc4454cd78bba 0x2c841cd488b85ea 0x82c34e4b219836)) (q (w 0xa7e219829e8d3b 0x2e4a209c0b70825 0x216c6174b938086 0x2f6e0128bda90b7) (w 0x29f25e9c5f917a5 0xf8c4b34a7d8ba6 0x2de61be8b7892cf 0x2b32617c195188d))) (q (q (w 0xc1b04acd8bda 0x27ce21689f286c3 0xa32623c19518fd 0x644665428d82de) (w 0x1c3e1a6870e98ff 0x38e071800501cd 0x300a073c81713e5 0x20c5fe4c03800e)) (q (w 0x28e07a80a297fb 0x19631d864f00c9 0x18ee28e85bf09fd 0xe6a327c5b91371) (w 0x48a4dcc04d090a 0x32e2665c003000a 0x195406a4cd98726 0x8407240d58002))))) (q (q (q (q (w 0x336e01081588cab 0xc5c05f81030779 0x124c24540bf800e 0x33766638196877b) (w 0x337e24d80f51881 0xdd254ec0031539 0x24f41a04ce18726 0x9428c8bdc99c7)) (q (w 0xb0c18c83408a33 0x339e10281ec99cb 0x339a674c551009e 0xd02673c22b008e) (w 0x33b60cb8ceb8586 0x24da677cc8b194d 0x6ca553c9e5154e 0x24b20d9c1930bf2))) (q (q (w 0xa12678c1ad034a 0x1400d82b10bea 0x33ce0818b70850b 0x2ff467accc906cd) (w 0x33e6027863899ef 0xf341aa8387179d 0x33f60258a1699f7 0x13ca67fc10502ad)) (q (w 0x278e50384f113c6 0x79a680c3d31569 0x340e2ab8555009e 0x2f52525c1751495) (w 0x1fc1af4d0582ea 0x342603d80089a0f 0x260a685c08112e1 0x30ac2bd4d0d85fa)))) (q (q (q (w 0x36c158457b8aae 0xe5c31c4d0f8356 0x2da43ea4d118006 0x166c2aa4d138fc6) (w 0x345e16f82b09a2b 0x49268cc0750311 0x76c1154d1b815e 0x347e1df805a9a3b)) (q (w 0x2204bc075012d 0xf8c5294d218216 0x294e2a883c90b2e 0x348e2d183c30aa9) (w 0xba2529ca1114a6 0x1c041744d25815e 0x34a62588a9e9a4f 0x2702695c567153d))) (q (q (w 0x272c59249c184be 0x13144f64d2d8ae6 0x34c601180e09a5f 0xf42499c933032d) (w 0x1ea24cac081132a 0x1340924d338b92 0x2caa69acbe105d6 0x313c1744d3789d6)) (q (w 0x2045ab4c4f823e 0x34e60f08c4296af 0x8b253cc39914f1 0x9dc1724d3b84aa) (w 0x42c1724d3d861a 0x272c3174d3f8612 0x35045b285e29a83 0x350e14d8b658aee)))))) (q (q (q (q (q (w 0x34d24eac35513a9 0x43c69e4d45890a 0x15ec10585569a7b 0xef61fd83bc9a8f) (w 0x169237ac6f51305 0x92c5ef4d49995a 0x353608f8a169a97 0x352a6a7c39314cd)) (q (w 0x139c30b4d5183c2 0x9bc152429f853e 0x321e6288c8689cf 0xb726a9c30f05d1) (w 0x122407483fb181e 0x75c5f04489891a 0x355612f8340981f 0x355e2c385850ff5))) (q (q (w 0x3ac3b24d598e82 0x1edc2c187b49ab7 0x357e2c287509abb 0x3586317856711f5) (w 0x9646aa8b1311ee 0x35564488b138682 0x73c0db808317f5 0x1463581890056)) (q (w 0x24d427583eb000e 0x16842d286270c2e 0xc7c18585ef0bd6 0x97c5898535191a) (w 0x1be4331402b9aaa 0x323418f8188836f 0x73e6aa825f1626 0x1fc0ad845307a1)))) (q (q (q (w 0x18e25fdc009024e 0x2fee5fd800300f2 0x1341e18b2102b5 0x23ea590cbfb0736) (w 0x245c24581ed142e 0x17b423784251642 0x18ac2f586170bde 0xf741f185a10c4e)) (q (w 0xc7c18e830b0b4a 0x14d40e7802b18d6 0xae6aa825f1626 0x35220e7c0ff1ab5) (w 0x32340158179063e 0x2c4c6aa825f0a6a 0x189c27586168057 0x323401585a10b4a))) (q (q (w 0x2c4c6aa825f0a6a 0xb9a237cb810057 0x292401544eb8616 0x245e185862e8c4f) (w 0x2c4e0cc81d10455 0xac2d086151649 0x11bc313831d04b2 0x11be06887488057)) (q (w 0x1e8a30ac5870e9d 0x1c82313c7a50b06 0x10402c416d82da 0x8b2590c1410276) (w 0x2e06001801d03da 0x2fee07a80ff0eb5 0x1d0a6a4c0ed0ebd 0x18c390446f88de))))) (q (q (q (q (w 0x356e1f585a49aab 0xd126b1c0d1054d 0x77462e4d6582f2 0x359e40f8a6898bb) (w 0xcd26b4c01b02a9 0xe40ea423b8476 0x30426b5c2d705b2 0x9441a24c1187fe)) (q (w 0x35be0388d3a9adb 0x35c645d807f16cd 0x11f257ec56715f9 0x26d43a04b7596ea) (w 0x35d60d3822e9ae7 0x1ab26bbc17d02ad 0x20dc0aa4d79893e 0x35ee1078c42906f))) (q (q (w 0x35f6123824d032d 0x35fe251849f0d65 0x35e21ccc3990ab9 0x9e41744d798946) (w 0x360e00981a29b03 0x361615e82b70c89 0x361e0838177106d 0x24ea559c1131565)) (q (w 0x1c40ab406f80de 0x362e03d822c9b13 0x25d2321c6431afd 0x6ac1174d8d8102) (w 0x4145014d8f8102 0x364e1c98a5c9b23 0x18da6cac3950799 0xe4c5314d9781f6)))) (q (q (q (w 0x328c102894894c7 0x15a41c7855a9b33 0x15a41c8855a9b37 0x367e12781969b3b) (w 0x36864f583790b3d 0x1c3a6d1c2991641 0x12bc59843db87b6 0x228c0a64b3186a2)) (q (w 0x6644334da585b6 0x36a611983349b4f 0x284006836f12c9 0x18841d380310846) (w 0x5240a384df09c2 0x1b6c389812d0256 0x1a64349865b0c92 0xbf407584a705b2))) (q (q (w 0xa4c14888f6801b 0x2862988c6a8063 0x2f72095cad511a5 0x22ec27643a7803a) (w 0x196e24d8b948847 0x8b26d5c5830fad 0x319a6d6c85900ba 0x11ac2774daf8a66)) (q (w 0x171c4ce4db195de 0x36d621881409b67 0x26f26dbc5d10c61 0xf326dcc69f0d26) (w 0x327a60ac819182a 0x26f26ddc1cd18d6 0x26f26dec6df0c96 0xeec1a94dbf8d2a))))))))) (q (q (q (q (q (q (q (q (w 0x21626e0c5a3126a 0x98c6ad4dc38cd2 0xaf40cd82a29b8b 0x365e07b8d96857b) (w 0x37065428dc109e1 0xb241a14dc784c6 0x2ec65d881971b93 0x223a6e5c4990c41)) (q (w 0x27c42794dcd93e2 0x130426288bb1b9f 0x13cc26289f09ba3 0x37044414dd389e2) (w 0x13e26eac3e71b83 0x376631e8dd78cde 0x18c26edc5d912fd 0x159c2d14ddd8ba6))) (q (q (w 0x37861fb84f09bbf 0x61423a4de382f6 0x379e22b84ec9bcb 0x120e2e280b70905) (w 0x13ba6f4c3e70b49 0x12c1ba4deb9166 0x156a6f6c55d131a 0x2c0a6f7c2010416)) (q (w 0x2c0e2d185a50aea 0x18ba02bc0570131 0x93c6dd4df1852e 0x37c614d8df09b77) (w 0x7b41154df3832e 0x2b5464b4df5808e 0xfd44e44df78b46 0xd4a563cac707eb)))) (q (q (q (w 0x17243b94df98a6e 0x24bc3fd4dfb8ede 0xaec3ae47fd8ffa 0x37f61ff8972925f) (w 0x37fe40984990fd9 0x1c0c199861b0c0d 0x38060eb89488e07 0x16c2701c239131d)) (q (w 0x77c5754e0587fe 0x381e2988d5a95d7 0xba417682030655 0x1ab41d286229c13) (w 0xbaa11ac2b5046a 0x160c4044e0b840a 0x383e040822e9c1b 0x1692708c22f0e81))) (q (q (w 0x2046484e138a6a 0x138c1eb8d7e9923 0x385611f833687af 0x291e0688a4714d1) (w 0x328e10782071945 0x8c270bc2770655 0x15f43f44e198102 0x1dd42c087869c37)) (q (w 0x387624c86c08eeb 0x1d0a70fc2470459 0x25dc3a34e2192ee 0x3896237873e9c47) (w 0xeae388849b0755 0x16143c385670f09 0xd545b54e278b02 0x1c0f58be09c53))))) (q (q (q (q (w 0x349c1734e2b8506 0x382e1898e0a9a4f 0x38b639c82bb0e4d 0x38be19a83330472) (w 0x123c027855103d5 0xba431985bb1c16 0x12f418a81130c62 0x124c506448f9756)) (q (w 0x2eae7068800941b 0x382e39d84990e5d 0x492659ccb30f19 0x3b43f44e0d808a) (w 0x12843594e318eda 0x19a410644a1894a 0xb6c10b83349c67 0x198440e86950d3e))) (q (q (w 0x86c10f8ba4842f 0xbdc07f821710b2 0x1f4c068879e9c6b 0x18841d28aae9c6f) (w 0x299436246218c3a 0x15e12d805694cb 0x2abe00180050249 0x202271cc0ff0f31)) (q (w 0x98470341d383a6 0xaec22e860884c3 0x24be49787709c0f 0x38ee13783ff0b65) (w 0x38f62d0820f1291 0x38fe40584990fcd 0x1682720c1630ec1 0xe2423f4e43841e)))) (q (q (q (w 0xc74696438981fa 0x38ce71986ce9c8b 0x391e0b181670e45 0x39263df88590f19) (w 0x392e0c9819504cd 0x2fae7238beb0e49 0x1d9a723c163146d 0x58c1d54e4d82be)) (q (w 0x393e12c83408757 0x1cfa728c1690e8d 0x58c39e4e5382d2 0x159c5a64e558e7e) (w 0x39662c087529caf 0xd0c1a082630311 0x359612b8d649cb7 0x35920b6c16d0e79))) (q (q (w 0x129c3b84d65863a 0x5fc6464e5d9026 0x59c39f4e5f84ba 0xb1c4464e618e42) (w 0x5fc12b833e858f 0x22360bf8ace84af 0x340a722c1951c89 0x231c4114d038ace)) (q (w 0x26346884e6396d2 0x399624c803a931b 0x399e3f288030ffe 0x1fba734c3870d91) (w 0xc6c12b4e499c92 0x1efc07f87ee84af 0x297e0bf8a5e9cd7 0x18c39780ff0e51)))))) (q (q (q (q (q (w 0x2032736c14b028e 0x1572737c8090afa 0xc747274e7183ca 0x2e2e5c585769c9f) (w 0x15bc4e5831d0d71 0x31a43d846b9863a 0x97c298894898d3 0x20f416d4e738322)) (q (w 0x82c1334e7589be 0x39e631084e09cef 0x1d9273dc3931499 0x65a73eca371046) (w 0x2ab45764e7f94be 0x399a740c3510722 0x84c3ca4e838b0e 0x235e08288d69d0b))) (q (q (w 0x3022743c2131035 0x390c1a24c0980ce 0xc6c4894e4384b2 0x3a2603c815a9227) (w 0x347a4dcc3af1371 0xac72242118422 0x1ae60ca86b89a3f 0xa120b9c1731b21)) (q (w 0x2c46924285803a 0x2fe0ca80be9a4b 0x36ba696c1951a59 0x58c0064d91869e) (w 0x35166a282ea801b 0x29126b8c34f1ae1 0x5d405f4daf82ea 0x7e60b781f8817f)))) (q (q (q (w 0x1d62722c6a91d01 0xed42d34e818c46 0x126c3914e8b8776 0xab41734e8d8e5e) (w 0x2d825ffcbff055b 0xed44f54e8f81ea 0x18bc21984cf069a 0x7dc16b4e918c66)) (q (w 0x242437b85449d27 0x3a562e487588a8b 0x161c74bc5f90e9d 0x286c59985e29d33) (w 0x3a6e2fc881a8bc7 0xac274ec0db130d 0x34fa0d9c2930366 0x36d4277429384fa))) (q (q (w 0x28e439f4db58982 0x13c44228aec9473 0x13cc5bb89e2908b 0x83c2bd4b77940e) (w 0x1da407a87e48af7 0x3a8625884f09d3f 0x2002751c24b0e81 0x3a9e4068ea58afe)) (q (w 0x1fc2754c1a511d9 0x24ca755c7f50afe 0x11743d9493383c2 0x229c3b347af8f5e) (w 0x9ce0008272914f 0x1d4c756c57f0e9d 0xb92758c5f91d5f 0x8ac11682ab02a2))))) (q (q (q (q (w 0xb0c4968197040a 0x1d044e088f704a6 0xb0c5ff892c9d67 0x3acc3a08e5b04a6) (w 0x2ffe75889c11d32 0xaac1498a1705c9 0x65c102822b17fe 0x23dc12982c3125a)) (q (w 0x3a6475889c10e82 0x202c2c188028527 0xb9664c87848557 0x1d343908b9d07ad) (w 0x52430e8745019e 0x19a438a86db0296 0x181c38687050e16 0x201c2c187fe87af))) (q (q (w 0xf5e2e483d68e0b 0xf5c385cdab0fb1 0x1d5c17287050556 0x1746258d1902fe) (w 0x8142b5822b045a 0xb0c49681970abe 0x1d0447b82530566 0x330c4e0815d0526)) (q (w 0xa4e2fc8e991d62 0x24c411581531a2d 0xcec19c8b8d034a 0x333c32f82aa8587) (w 0x31407080b30296 0xb842d182b10abe 0x244036873f05be 0x694498822b00ba)))) (q (q (q (w 0xb0c0c48b8d1d52 0x3ac40ae8e990e82 0xc2419d833905de 0x2a9a048c5f90526) (w 0x237474c87410aa2 0x1d046878e990e82 0x129c6fd42c39d32 0x18e2172c6230c3e)) (q (w 0x1d41ebc22d0aa2 0x6245eb81ab0312 0xca4018894f0586 0x1d0419d892d041e) (w 0xce4048897b1d32 0x7b2161ceb10526 0x8ac023828514a6 0xc6c0cb81a51262))) (q (q (w 0xcec161817f062e 0x2443a085f909fe 0x3ac414983391d32 0x65c0eb82ac8123) (w 0x94c4e088f719d6 0x27e465686dc8527 0xb7c1588a091422 0x6944a4822b0a6e)) (q (w 0xc1c5c685f91d52 0x5f40c182930672 0x160c3a7429384a6 0x15ac161c751055b) (w 0x65c4928cf1035a 0x1d0412989c119d6 0xb7e75880911d32 0x32b432fcc250b49))))))) (q (q (q (q (q (q (w 0x8bc2a8828513f2 0x24d467742858456 0x21a429d8a19069e 0x253c1428cad0b4a) (w 0x17e44bd892d041e 0x94c14982df0672 0x2440c1817d0e82 0x1e02048ce991d62)) (q (w 0xa165f587311c9a 0x3442149ce990e81 0x27ec0cb42df80f6 0xb1c3a082530673) (w 0xd146628740858f 0x24475882c704b2 0x236c3a040919d32 0x1fe422e87e0858f))) (q (q (w 0x1f8624c84de8fb3 0x1d4c403c57d0ea1 0x2462fa8090924b 0x30f2468c31b11a1) (w 0x7146fa4047808e 0x1da42c1876a838b 0x1f942c187e6926b 0x8b40e882da9423)) (q (w 0x2f5e11283cc94a7 0x15fc4014beb8ab6 0x16043a04bff901e 0x2462fd8090987b) (w 0xbf4625c0eb05b1 0x33162c387f09933 0x13ca667c49d1a19 0x160c3c24ceb9b8e)))) (q (q (q (w 0x92c7544cef8f06 0xa4c3fe86b91266 0x316c67646b98122 0x1ae2499c9c104a6) (w 0xc2c14989330bea 0x15fc3da46b98122 0x74416b49338f72 0x92c0d28df49383)) (q (w 0x3436249883e99db 0x11743fa4d0f87f6 0x1ef23edc80d0fb6 0x126c3f64d178f5e) (w 0x2fec0e7877e9a33 0x33b42b38d229b57 0x17d40cb84ff1262 0xa4c1298c5b19ca))) (q (q (w 0x17e404886b91d5e 0x1ae60b384d28123 0x24c67288e530ef5 0x5b2672ce590e81) (w 0x33b6679815900e2 0x372a6e3c393178d 0x2f1a56cc49915b2 0x1b02556c393155a)) (q (w 0x41c41b4e4d8936 0xfec24986fe9cb7 0x2d0237fc491091a 0x39043bd406980d2) (w 0x3a662fd87489c83 0x106c3414ea988ba 0xe6220dc47d08f6 0x9f4176439983c6))))) (q (q (q (q (w 0x1b545474eb383c2 0x11fc1aa889d079e 0x2a3e31c8387179e 0x1b6435388290b19) (w 0x164454c458d8dbe 0x16362c684e30b2a 0x39040b781690eb5 0x2a6625e848a8b23)) (q (w 0x2f3e3e381690f05 0x1cf2720c31512a1 0x3ad63a3810502de 0x2bc6764eb79262) (w 0x33b675b815d0012 0x294a75bcd210b21 0x35c47a4a538c96 0x3aee2c187c89d73))) (q (q (w 0xf3c35e8355121d 0x62c26f83eb0daa 0x55c0ad80c51986 0x243e26c809100f2) (w 0x1d2c75ec49b1269 0x30dc5fa490f921e 0x7944c882ed05d6 0x17d427f8091121e)) (q (w 0x34f44da8c92921f 0x35640ef80771252 0x13fc4c68eaf121e 0x2192487c73f0bea) (w 0x2196487873f00f2 0xbb41758c371c2d 0x1f1a487c1e51322 0x30fc38549299d76)))) (q (q (q (w 0x1c1449a849b01da 0x17d427f8091121e 0xd541c38bba921f 0x1af444e8b6b08f2) (w 0x30de1ff84df0daa 0x1264155831515d5 0x1c14385845d186e 0x243c4c685f51ab2)) (q (w 0x17d427f88651d5e 0x21944c68a1090cb 0x2ce2432c5f509fe 0x17ec432490f809e) (w 0x6ce4ae81b290cb 0xec720849b0ed1 0x1f5c3ff845d1cce 0x1d042fd85870b0a))) (q (q (w 0x3acc0044b3990ca 0x16b428587fa987f 0x1af438f854516d6 0xffc26f86d50dae) (w 0xaac38284990b92 0x117438545458e16 0x5406a45458a8a 0x2dac07980ed01de)) (q (w 0x1b041ff86bd147e 0x1c2c38289350daa 0x30fc75e82a109be 0x15147208b3910ca) (w 0x217459c8865187e 0x563a585f50bf6 0x35642fd84ff1319 0x3be1608e1481ab)))))) (q (q (q (q (q (w 0x15622a2c5830ea1 0xe5c03d83cd176a 0x354161855983c6 0xd4a06aceaf09fe) (w 0x159c6d047fb8e2e 0x3562fa80d490bb 0x34b2432c45d1d05 0x263668189910406)) (q (w 0x200c2e482f715b1 0x26344328e989673 0x14fc00a874109fe 0x2ed62fa8eaf1ab2) (w 0xf241a683b113d5 0x2dac1aa8c939156 0x231436a84e307a6 0x17442c8663103a))) (q (q (w 0x1e1469ec0ff151e 0x3abc5da85831d72 0x3540048d5d08ba 0x1e1600a874907fe) (w 0x1e1475c8d3d0f05 0x3574382800907fe 0x11747578bb501aa 0x180a3c2c0150e92)) (q (w 0x1af44148b6b0a0e 0x126426f86d50db2 0x1ed43dd87bf0b92 0x25ac2d6450788ba) (w 0x28fc36a80ff0e3e 0xe1c52d4d3d89be 0x242436a847f09c6 0x17442c8661103a)))) (q (q (q (w 0x34f465980ff151e 0x296e1ff83550a16 0x392407f805d151d 0x1b5426f84991966) (w 0x2dac36286bd0cd2 0x11740048eb914b6 0xffc06a8bb50a0e 0x1f1a69ec0150e92)) (q (w 0x141c22e8d3d1672 0x2ce600a80910e92 0x29dc31183a11481 0x1c5441180cf10b2) (w 0x1b5c3c48669113a 0x137c75c86df0daa 0x1f34408849905ee 0x2404f85071672))) (q (q (w 0x1d243c2853f08ba 0x24400a80d5176a 0x694691822e9483 0x2b140cb8b39849e) (w 0xffc44f84931a7b 0x159c2aa83870f76 0x159c69e4da189fe 0x227453b87889a7b)) (q (w 0x227c36a83ff1d72 0x368469e849309be 0x159c2aa83870012 0x11743c28a4118b6) (w 0x2ed406a80150e92 0x1fea00ac4ff1d5e 0x5206ac35107ba 0xbdc4a940158bf6))))) (q (q (q (q (w 0x562fa80148f0b 0x290612781a50455 0x340a00ac0150e95 0x62a5dac9910406) (w 0x31840cb4d3d826a 0x38562e48ada9b43 0x4aa70bc5870f8d 0x18543a0412b8c56)) (q (w 0x25fc32f83c89c83 0x2411284270816 0xdd4248855d091a 0x13fc16183930ab2) (w 0x5675780151c82 0x522acc295177d 0x25fc1e440158bea 0x1f4425387608cbf))) (q (q (w 0x31c61ff8c70977f 0x1f943ff803b0fad 0xb943f747ff8b0e 0xe1c2af82ef08fa) (w 0x7842ae855717c2 0x227438a87ff0e82 0x318c26f86d50dae 0x14fc07480090216)) (q (w 0x832172c4ff1312 0x784116881d00ba 0x1df43a0823303fe 0x1d8c08a8587112e) (w 0x226c3e087d70fba 0x117423187d30012 0x2442fd82e50fb2 0x13fc161898909b2)))) (q (q (q (w 0x544c48b0f002a 0x520ffc2c309fe 0xb9616184ff1312 0x1a123b1c8650e91) (w 0x1b8c52c81bb03f6 0x1dbc58c8b9f1442 0x192c38a87cd1022 0x1b7c36b83ff0d4e)) (q (w 0x1dbe63184df147e 0x1df63e68c710fa1 0xb6c16081f10d09 0x1a9c325833305b2) (w 0x137c70a85cd0dbe 0x2c6417b849915b2 0x1746e186c48fa7 0xffc52d8a8f087a))) (q (q (w 0x1f4c40188110f1a 0x141c3b781030efa 0x141e3a4809f01d2 0x8a411183d719e1) (w 0x180c0f8852687af 0x192c4148b0905b6 0x187c38e87190d4e 0xac41eb85570abe)) (q (w 0xacc15f84a3093e 0x172417b8a2315b6 0x1f943f587ef0f62 0x1d8c3a085070f86) (w 0x14fc27f80e90542 0x2bc05a8eaf0586 0x2440ff82e50012 0xb9675485fb002a)))))))) (q (q (q (q (q (q (q (w 0x2efc1ebc2fd1c29 0x1eb43e687d10ec2 0x1d8e1818b8e8a0f 0x1d7c4908d0d15b5) (w 0x7c416d47638ec6 0xb04006864b0d0a 0x7e43c487bb0dbe 0x17241818c35051a)) (q (w 0x363b18dfb0b9a 0x157424981d11ce9 0x1efc4908393107e 0x45c0868507001a) (w 0x3a4004809f016e 0xb9475484ff1312 0x24415082c303fe 0x30dc385400d802a))) (q (q (w 0x24d43a0849b0bf6 0x43c5088d570e0a 0x220fcc0150012 0x540fc81ff9312) (w 0xffc38541f989fe 0x24d424d85fb147e 0x3a42172ca110e0a 0x13fc2b3899105c2)) (q (w 0x7e408582e50a0f 0x540748eaf09b2 0x17ec38541f9801a 0x141a0fcc1f908ba) (w 0x7e427f81ff0216 0x3400a8eaf09b2 0x7fe15982b083f3 0x7e600a895f03f1)))) (q (q (q (w 0xac20ffc1ff066d 0x24b411181971be2 0x2405a80af1672 0x26444c6898917e6) (w 0x13fc00a82c30ace 0x360fc8eaf001a 0x5602680450c71 0x1c82006c5f50019)) (q (w 0x1d1c50181f982e2 0x5745b8800902ba 0xb9600680911262 0x1c8a283ceb50011) (w 0x385c0b7817100e6 0x141c057810302b2 0x1d04048800d02ba 0x43c75b450785ca))) (q (q (w 0x141c49847638b22 0x1a2283c00d0122 0x1d469d406987d6 0xb9467689308edf) (w 0x36283800d0122 0x5dc0ac42e58eae 0x1df61c689f08a0f 0x1e261c98b231431)) (q (w 0x262c526836509fd 0x286a3e6c0030726 0x6ac6c647d3825e 0x1fae0ef82ec8fbb) (w 0x1ffe00381211839 0x1d02432c22d0e81 0x45c5ac4a0397d2 0x238608d88e09443))))) (q (q (q (q (w 0x11a423284670ff5 0x1e45a04a5b87ce 0x2b6620589aa951f 0x11a44f683b71595) (w 0x2c3e0f087409597 0x26f2384c7091379 0xe344f64b1981d2 0x2d0615d87429673)) (q (w 0x1ffa5acc2ef1379 0xe3c4f64b71872a 0x27ac2b489ec971f 0x274c2338b8f1162) (w 0x30761b2800897d3 0x22ca61bc4810795 0x34d42ae4c7186b6 0x3436129818699db))) (q (q (w 0x34ee3d3857d0f49 0x1aa6e1c16b0e41 0x277c276406b81ba 0x370e6e1873c9bf7) (w 0xf1c51e8c1b02b5 0x254a724c8ab0736 0x16a733c3030b92 0x39d604a809b0412)) (q (w 0x1d12741cbcb0e81 0x77c42b4e919242 0x3aa603f815a9d33 0x351c4cb4eb381ba) (w 0xedc2aa4eb583c2 0x386e70d87e69d6f 0x1f2a711ce230f35 0x3aee3e48eb98afa)))) (q (q (q (w 0x1c8a75ecce70b45 0x356275fc16502c2 0x3fc23d4c9f993e 0x3b0e41186571d83) (w 0x1d32762ce610e99 0x7340cb4ec79262 0x3b2e2be87f29d93 0xbf45ba4ecd8fea)) (q (w 0xb246824ecf81ea 0x3b4e12487409da3 0x1bc20fcc1f90e99 0x2b3c76246f1876a) (w 0xed41dd89ea9dab 0xebc6f786f09daf 0x3b6e47b87409db3 0x13ca0b2c1650e41))) (q (q (w 0x9043994edd87e6 0x3b860c18dd29dbf 0xb5a771c1610e79 0x92c6464ee584d6) (w 0x1d9c0b087809dcf 0x8ba2c8c5910f8a 0x230c0a34ee984aa 0x3bae2b38ad49187)) (q (w 0x18f259ec34d1679 0x78c3a04eed857e 0x3bc60fc87469ddf 0x3b722d3c2590b4d) (w 0x35b47624edd830a 0x325c4f54ef382ba 0x3bde0bf8d6c9deb 0x1d02427c84f0f95)))))) (q (q (q (q (q (w 0x388419b4cbf997e 0x65c12c85a29df3 0x3bf612e8c8c9df7 0x3bfe3a38ee30e7d) (w 0x3c063db857d0f71 0x2dba5f7cbef0f19 0x6bc5d74b6f95d6 0x3c0e1278d74975f)) (q (w 0x396e18481751cb5 0x2bae5758d2116dd 0xccc11982ef1885 0xd0c4fe89fe96df) (w 0x5ec27949fd868a 0x5ac39249ff87e6 0x2dbc19b416b8eb6 0x1fdc0b4878a8e4b))) (q (q (w 0x34862b38ef496df 0x1b8a0b5cebf02d5 0x260a667cccf130a 0x2a8275fc2d9130a) (w 0xf9c2d18a670762 0xf9c3be8b2a9deb 0x83c2d1477d88d2 0x3c1e12987409e0b)) (q (w 0x169a767c49d1d9d 0x96458145758aea 0x15ac6f785a28b4f 0x2dd607a8b749607) (w 0xe12784c8c70889 0x1d0a00cc01f0032 0x1ed200fc73f1872 0x6d21c2c76905fa)))) (q (q (q (w 0x277c4e94f0b803a 0x3c3e4508b949e1b 0x3c46330890908f5 0x1d2a789c3ff01da) (w 0x3c5e2228f1587fe 0xe9e11583a70459 0x35260a388231a91 0x250a78cc49d1cd1)) (q (w 0x3c6e650830b0592 0x3c6c0eb8a491941 0x33b60f08cec9e37 0x259278ec0eb0291) (w 0x2f8a053c419014e 0x4645cc44198ae6 0x2e660038cfc92cb 0x2f8e36286690295))) (q (q (w 0x358a67ec05d0295 0x286278fc6630c8e 0x30c21bec37d06ee 0x6ac4234c3182ee) (w 0x3c8e5b487c29e43 0xf42684ce191a11 0x26d40cb4945928a 0xfe24dac1df18c2)) (q (w 0x13a41e74f258126 0x155c2b58c189e4f 0x3ca6784814c9833 0x9bc795c0eb148d) (w 0x3cbe46084429e5b 0x18c2798c3ff08fd 0x1c246084f33852e 0x3cd612787408e13))))) (q (q (q (q (w 0x65a79bc65708fd 0x89458a49af935e 0xe4c65b855d011e 0xe6c5eb81ea9e73) (w 0x37ca5ebc201121e 0x25fc2ec8617038e 0x37ce100859d0b36 0x7b4001807b19f1)) (q (w 0xc67c4f3b83d2 0x22aa54bc1eb152e 0x2a4c5384c239846 0x2a4e4b3897f06a6) (w 0x250a67cc22b0e81 0x165c64b4f3d98a2 0x14d45a44f3f8c2e 0x15c42998aa29693))) (q (q (w 0x377c2d18a290b4a 0x2a8e4518a689453 0x1c460768f370e21 0x2d2629a8b490c2d) (w 0x1d0200cc01906bd 0x8c43a04f41942e 0x231e46384409e87 0x168c569808f079d)) (q (w 0x3d1e1bc88aa9e8b 0x3d263d886691a91 0x1ffe0f5804f0ffd 0x26962e289a51799) (w 0x7f60fe81f705b5 0x2d7a5e6ce211c45 0x27fc6f54e238986 0x211c3a049ff82f6)))) (q (q (q (w 0x131c0bb84ee9e97 0x37ae4478dea9e9b 0xfc465386250b3d 0x1d027a7c5d90c16) (w 0x32543a04f51936e 0x18944e488b2992b 0x32040cb4f5389da 0x3d5629985a49903)) (q (w 0x17920f4c7ff03d1 0x3ccc30b45e58ae6 0x1ffe2cb81970bb6 0x3d5e07f8f3710b1) (w 0x11ea655ccab0c2d 0xe9c6ac4f5987fe 0x3d7646986309eb7 0x1eee3dd8cbd0f61))) (q (q (w 0x39f465ec8a305b5 0x389477f87bb039e 0x8c54e88f50e7e 0x8941e78355184a) (w 0x65c6528749176a 0x10641cd899103a2 0xebc249813d05de 0x18b431783870092)) (q (w 0x14d4305859914ce 0x268c2f785e90a66 0x24a2305c5ed1452 0x22bc3a647bb904e) (w 0x3562652c15d1262 0x39241e64f5f8106 0x215c6ac4e499ebe 0xf341cd80031ec3))))))) (q (q (q (q (q (q (w 0xffc2224f638bde 0x1c14508870b118a 0x3d8c02e814b0cc6 0x392439f8e25194a) (w 0x28a45eb85e90bde 0x15c445583550bda 0x17ac30586530b3e 0x238c3128b488c17)) (q (w 0x17645a44625832e 0x241af819706a6 0x1c3c1e683950c4a 0x182c2f58f5f0bda) (w 0x234c51046258ace 0x3d7c7b04a2186a6 0x14cc30b895d03da 0x17bc00481171442))) (q (q (w 0x17ac2f6860b0e1e 0x288631285db0ace 0x10da514c0791b29 0xf3c14e802313b6) (w 0x1fc1a988d31eba 0x176c5108d0714ba 0x28a42f6870f0c4a 0x2afa14ec5eb0c16)) (q (w 0x16647ad462592ce 0x2c3414b81ed0c2e 0x2d243188567032e 0x234c1ca85730bb2) (w 0x18942f78a6706a6 0x35624edc5ed0e1e 0x15cc2b38197049e 0x26e405d4a218b4a)))) (q (q (q (w 0x1743dd40bb8902 0x124205dc0bb079a 0x242088a3d072a 0x38940718ca50176) (w 0xa4414c82970c62 0x28842ed86170566 0x14cc00c85a50466 0xa7439f89db069e)) (q (w 0x1c3c31285730ace 0x17a42f785ed0c16 0x160c3f940198bd6 0x18ac3ff40bb8fe2) (w 0x355c3c8429d8ae6 0x26442d085ef074e 0xa740cb8203040e 0x17ac00c85e909fe))) (q (q (w 0x1ecc3778766853b 0x15cc64b460b8f8a 0x18c2312c19707c6 0xf8c4bf813d0bb2) (w 0x6414e86248f23 0x2844789870a853b 0x1740a58705126a 0x327c4a18a97045e)) (q (w 0x216c1f187911eba 0x64439f83eb07ce 0x71c63581c30bd2 0x17b429a86171c4a) (w 0x18962f7897f0bb2 0x1a7c117881d19f9 0x24a46ab83330e82 0x389431282ef0e0b))))) (q (q (q (q (w 0xacc0e381c318d6 0x25fc2ec86170bda 0xa7429a85ef0e7e 0x641f583e710b6) (w 0x3cec7ad429d8bd6 0x1b243f146258b3a 0x35243d8470b8f66 0x1b7c0e78f488f77)) (q (w 0x389438584e115ce 0x2afc3128555070e 0x13fc2f785ed0b2e 0xc8418785e90c2e) (w 0xf741f183d3052e 0x176c1f583e710b6 0x1eea385c1950e7e 0x3a44ae87bb9cfa))) (q (q (w 0x138436f866915ce 0x17b471247f387a6 0x1ffc3f9874c8fff 0x1e447ae8f3f058a) (w 0xa742ed873f0e16 0xfac1f3885b07c6 0x1c1214ec0190bd6 0x267416681c70386)) (q (w 0xa5c15982ef0926 0xf9c39f885b0ffe 0x376c3188cab07d6 0x17ac14e85ef0926) (w 0x327430b429d8032 0x2a744ec42c58a6a 0x2ed4691822f17ba 0x234c2ce84ff0c4a)))) (q (q (q (w 0x185c2f6862b07c6 0xa5c190830f0bd2 0x18a416285ef032e 0x23746ac42c58c56) (w 0x81c2f484ff1322 0x3a22162c2c50406 0xb3600180151836 0xf8c46e859b192d)) (q (w 0x17a427f89911ab2 0x159c64b4535858a 0x70c5ed89448bb7 0x37cc79f822f059a) (w 0x20c2f68ddb11a6 0xb361f185db0bde 0x376c59285ed152d 0xb1429a85db059a))) (q (q (w 0x376c31842c587c6 0x15cc2cd8c80859b 0x32ac14b860f0c5a 0x267229ac0831bb6) (w 0x14d43a08d571bb6 0x1f12162c2c5059a 0x2512166c16d03f2 0xb1414e45358006)) (q (w 0x311200cc5eb0032 0x1aec0ea42c58492 0xf41cf838b8716 0xb64760847f03e6) (w 0x1bec32586cd05ba 0x183e07f85b30dfa 0x168a312c1db1c3d 0x32241a3462987d6)))))) (q (q (q (q (q (w 0x1aee0f082531886 0x1692382c3930921 0x914621470b8a62 0x8aa183c1d7060e) (w 0x2f923c8c22d1e16 0xf7c1e683cf071a 0x1fce05c828287bf 0x35021ecc3d909c1)) (q (w 0x1c923ffcf3d040a 0x6bc70c49db83c2 0x16941e285229443 0x342411843c5845e) (w 0xc3c518862e94bb 0x2afe0f08990952f 0x319a586cdf11a81 0x2d2645984bf0a5e))) (q (q (w 0x2f5e2d08d7b1291 0x167c11985251059 0x12dc559482d8b46 0x148c11383ce9567) (w 0x2f962ee8916844f 0x1c02622c073079d 0x37c4628895d0ace 0x320649e8e4e8e03)) (q (w 0x1506311854108f9 0x30425ebce0117ad 0x34461684e70c02 0x1be446286cf0d22) (w 0x3d1a37cc3ff0d96 0x11246494c89869a 0xebc55044498bee 0xebc1e44aa194ce)))) (q (q (q (w 0x27ac2a68a66993b 0x327e50e89a309fa 0x329622c845b0d65 0x31f61a28c7d0685) (w 0x3bac1f18225079d 0x27b44e94cab86b6 0x17c4280852299fb 0x167466388409a13)) (q (w 0x8c2691c5eb0a46 0x352604188570a42 0x26ea6bdcac50f55 0x159c47949bb8ace) (w 0x8f411f8eec91e7 0x369211fc3350666 0x16ec1744d9585de 0x12c418589d70916))) (q (q (w 0x110c71b877e8b77 0xaec3d64da596d6 0x39443e24ddb8f7a 0x25940f2897c9be7) (w 0xba42f3848a92cb 0x16de2f485b90b6e 0x179e0c885731259 0x2f7a4bec8a31931)) (q (w 0x23042734e01849e 0x153c2754e1f8886 0x16d42df84fd122e 0x2d1c00c4e378be2) (w 0x139c45f8b069c93 0x2a4e2b48a929c9f 0x15720c7c2f1031d 0x330a73ec39703c6))))) (q (q (q (q (w 0x2ccc4ce4eed8bd6 0x3c2e1f1897f11a6 0x26c04e803f00b5 0x16e1c98dec807f) (w 0x26e6ef81cb0ca5 0x31f204ec3931031 0xbac0ba8a4b12ba 0x211a6f6c107062a)) (q (w 0x3c4e0f0822d0382 0x155a79fc6451949 0x2d47064f479346 0x3d2611980a09c1b) (w 0x3d6e0688f090b1d 0x135e24684d70921 0x225619a88951b95 0x1f02668c3b319a1))) (q (q (w 0x32cc3c047c19e46 0x3d760f085569e47 0x3d7e1ff84991d85 0xd1a61ac45d1869) (w 0x27740724f6184a2 0x75c52483409ec7 0x5627b2c22d171a 0x3d9e0418885015e)) (q (w 0xf7432f851b193d 0xd341a88593071e 0x22ec5b38a72993f 0xb7c0f1891a9ed3) (w 0x3dae04180df12de 0x9a27b6c0030029 0x246c00a4f6f8b36 0x17bc04840158096)))) (q (q (q (w 0x112e2258c268123 0x2b842ac81311a89 0x325a275c30b09d6 0xeb41e7491b8d3a) (w 0x17445c543ad87a2 0x25f64be8a369717 0x3a842788b791165 0x372a7b8c3e7115e)) (q (w 0xb647b9cec10b56 0x198434a89090e2a 0x3dd624c885901fe 0x1d327bbc5870e81) (w 0xd745e54e519ca2 0x65462a4f7987c6 0x319e6fc8c6698ab 0x137a6fcc8291c0d))) (q (q (w 0x2b2c4224f7b88ba 0x10be2778ea1085e 0x1caa422cd2502b5 0x5ac3b0877b02be) (w 0x2b2e1a88b0482d7 0x2d7a00cc02b0031 0x131c4f74b058972 0x32261bf8c8893df)) (q (w 0x3912024c04914cd 0xf9c5f4456d8ada 0x39161a68ed697d3 0x1122380c1950e01) (w 0xac72444498bda 0x5602280149c93 0x3d1267bc08319ed 0x4644da4ed787d6)))))))))) (q (q (q (q (q (q (q (w 0x369621c8da4936b 0x1ffa4b2c00712c9 0xcbc11a47ff8626 0x112e011844a846b) (w 0x52006c5ff0019 0x1dc4da40158006 0x30660f08c18936b 0x5223ffc1950ffd)) (q (w 0x208603182391042 0x15e27a2ca690e91 0x16dc2e24f7d841e 0x35d60408d748b6f) (w 0x8cc7bfc8dd0e81 0x275c71b84829f03 0x1c1a71bc30b05d2 0x4843f54f8388ba))) (q (q (w 0x267e4cf87768fd7 0xccc7c2c8891ef5 0x68a7c3c77b0f02 0x2d8c1e6463f8c7e) (w 0x60c2774b639032 0x3e2e07482da9f13 0x65a7c6c0f50ecd 0xffc76145758aea)) (q (w 0x9144d983449f1f 0x96478283449f23 0x1dfc6fe878a9e0b 0x3e560af87649f27) (w 0x1d7a0d2c1a50e81 0x124c253848d114a 0x2443a348a588ee 0x3e6661984e09f2f)))) (q (q (q (w 0x65a7cdce550e99 0x195c0a44f9d8ab2 0x351c116447b88f6 0x2bae18a8aea9f3f) (w 0x24c258fcb1f0c59 0x24c63a6815d191a 0x1f3a0edc1db0f21 0x267c3c54b6f96de)) (q (w 0x376e6ed87989f43 0x1e9c3e582bb1019 0x36dc1078a6e9f47 0x36de15d8b0694df) (w 0x12427d2c2390e5d 0x293a60fc48d183e 0xf9c4874a4f85ee 0x11fc45082dc9f4f))) (q (q (w 0x11127d4c3ff04de 0x1f427d5c2a91182 0x3eb62498499133a 0x3ebe3e5857f0f8d) (w 0x1b4e42381150da5 0xb7417b826f1021 0x33a42d0481185b6 0x3ec6041899711ba)) (q (w 0x3ece2a982231a45 0x3ecc118851d0aad 0x2edc49b8fb10b36 0x34527d8c0831796) (w 0x3443c14d158782 0x205c5bf4fb58f46 0x93c709442d885a 0x2e840fd863c96ff))))) (q (q (q (q (w 0xcd419981bb0c46 0xb5c01c867c83f7 0xdbc05e467d85b2 0x384e2b88632817b) (w 0x12a27dbc13d06a6 0x1df46fd44a98752 0x333e1378cce9bf7 0x220a676cced0e81)) (q (w 0x15fc76f4fb988d2 0x22cc36887509dbf 0x3ab43a787530b06 0x2c942da89908da3) (w 0x99458a82071a5a 0x26c6ef8bcb02fa 0x38cc23e4b1587ce 0x1f943b4878301da))) (q (q (w 0x161c6868740964b 0x57476b8b15164a 0x1744598e491ee2 0xf3c6ef8567070e) (w 0x124c1f388ab13f2 0x1b4425884c3098e 0x2443a146d19d5e 0x1e944c78808962b)) (q (w 0x31ec3aa498f8f92 0x20b615d882c964b 0x31ee1758e0d05cd 0x1ec40768bfb0ebd) (w 0x57c3b541cf839e 0xa401f4bfb8e6a 0x3c440a3402984ba 0x34362b989c8807f)))) (q (q (q (w 0x1c2a5efcbdf0e81 0x2a0c4de470b84be 0x191c330869509ce 0x266c6084a838cc6) (w 0x266e37b8695137a 0x3836048831f1401 0x1d02719ce390f3d 0x34e43a04e39998e)) (q (w 0x3c4612780a09daf 0x1ff27ddcf130e81 0x2c2c31985730bf2 0x17e43684fbd8626) (w 0x2b2c4f64fbd9f7a 0x3cce14d8f329597 0xccc27080bd09bd 0x196434f86d5066a))) (q (q (w 0x2f617a8661103a 0xffc5b4890b1729 0xbac13d8c7c9217 0x17ac5394fbf85d2) (w 0x2a4a235c46b08da 0x25fc7aa446d86a2 0x13246ee4a7386a6 0x1d340b787469527)) (q (w 0x291c3c0416f8e7a 0x9429a4ddd8f42 0x14d6041823110ae 0xdf6596837d06a5) (w 0x1d02596ca1d0ab9 0x2a4416d4fc1844a 0x3a2651e8e889523 0x3f0e6ef809b04c9)))))) (q (q (q (q (q (w 0x107a7e2c0810e81 0xc145e84fc790c2 0x3f260b2874697a3 0x3b061ff86f91d81) (w 0x30427e5c3971775 0x176c3294fcd8b92 0x33c6678822e9f9f 0x29160848d691489)) (q (w 0x2440ae8e9d1d8d 0x332c25b883e9ad3 0x332e1a78ce1080a 0x3a761ff80ff08fd) (w 0xb0a790c0811e41 0x1da2790cf210bf2 0x220a7e8c8030606 0x14e629c853b0702))) (q (q (w 0x1cea7e9cd8f0e81 0x37f639787391bfa 0x1cfa218c4311175 0x3c841494fd59f92) (w 0x3c861f58e588527 0x3f5e583881f1045 0x1f924b8c01b12e1 0x3f663ac87831c6a)) (q (w 0xc923eec0030fb9 0x2e5a192c631163e 0x243c2ad4b97872e 0x2bc382490f872e) (w 0x1ec74c4fdb8166 0x3b8c3ad4e998006 0x107c5fa8bb29dc7 0x27a60c989e89fbb)))) (q (q (q (w 0x3f7e1aa805d1eb5 0x1b1435e86a70e05 0x15ee2bd85568e07 0x2c1a7f0c2531d79) (w 0x77c11b4fe39112 0x1f2211bcccd136a 0x50239ac7350482 0x74416e4fe58532)) (q (w 0x168c5f581e69fcf 0x366c1c785691606 0x5d467f4b0387ba 0x33ce0bb8cf299ff) (w 0x2a726cdc17702ad 0x3740ac815b02ea 0x3fae0ba8c6c9fd3 0x236c7cf8bd109fd))) (q (q (w 0x3e7e0f0899704a6 0xd1c4fd8ab71d91 0x3b262be8808956f 0x52c0a380611b2d) (w 0x124c5628dfe80c3 0x3fbe2a685229fdb 0x1ac0b98c6d0011 0x15ec6a38d3898db)) (q (w 0x10dc4bf4d4783c2 0x3fc61e98d92886f 0x22326e4cdc918f9 0x15444fc4ff38612) (w 0x3fa603f8fe89feb 0x36c42578dcd13bd 0x39ee02d8e7a9b9b 0x3fde1c989e713bd))))) (q (q (q (q (w 0x3f0a7fcc0231315 0x2b262b38ddf1592 0x3f0e7e184191a59 0x24ec1e885531a45) (w 0x32441b281af1442 0x13ac6234d238102 0x2440f08c851286 0x3ff608288e49ff7)) (q (w 0x2fe61178ee917f1 0x14c40d4824f0789 0x8400d8846878b 0x159434086ec9fff) (w 0x1542a181d583aa 0x4b431181f50066 0xcc02a838a8a87 0x4b416d847d03ea))) (q (q (w 0xce32c86951212 0x18ca02ac1e11461 0x13ca096c12f0262 0x3bac2ed41f593e6) (w 0x7160c881c48717 0x15960eb8fbd18a9 0x19661e8804f1289 0xf3a340c52d1b31)) (q (w 0x377a376c22f0a32 0x2041e8438b8716 0x15726ccc39306c6 0x169228fc9370a3e) (w 0x2f744b446ed8dda 0x23b44cb8c85003a 0x2f761ae8bf091db 0x1b54221895909c5)))) (q (q (q (w 0x2566331881d118a 0x144e2d085130aad 0x7dc01e83a103a9 0x1a7c44e8a4f08fa) (w 0xc2c7fd403d9612 0x16641d341d582fa 0xe861a6871683ef 0x177a2ccc0f50ec1)) (q (w 0xf9c4e98f530866 0x1c5e2fb82c28bbf 0x1d3c4298e4517d1 0x22ec38b838f1162) (w 0x119623289ed08d2 0x36a20b2c1650e7d 0x157c36785a30d4e 0x12744e380f508fa))) (q (q (w 0x25d43a0471785ee 0x38f46718948938f 0x3be24f6c09104a6 0x1d1c38e8da98d4e) (w 0x157c11982530c3a 0x1d547ae88ed0b92 0x17cc50e849302ba 0x161c3a089d31106)) (q (w 0x1d3c23282c30bf6 0x1e12476c7590eae 0x1cf40c18747179a 0x124c0ae874b199e) (w 0x11944e988831fee 0x17cc3aa87430eae 0x151447687450eb2 0x17cc3aa45458e9e))))))) (q (q (q (q (w 0x1d642a285c90f0b 0x17dc2f685fb0eae 0x15143688ca68a8b 0x12fc4e948ed88ca) (w 0x1196232854511da 0x11922a2cf11032d 0x17dc75644658bee 0x119623288ed8ea6)) (q (w 0x1d02480c9010ea9 0x283c2394ead9ffe 0xb5a239c56715d2 0x1a443258c171626) (w 0x9546ad4ae984de 0x2c9a589c5850e82 0x1a403780090206 0x1d4c3a7875107d6))) (q (q (w 0x1d042c085870b0a 0x31147d983d09ea7 0x25d43a9857f0e9e 0x8401182550462) (w 0x2bc08380091412 0x3ff46c4807102b2 0x17c43aa4f539ea6 0x125424b88de9f67)) (q (w 0xcb47a9816e91bf 0x5740fc874d1ca6 0x305c10a82d683f3 0xe4c4ee421584de) (w 0x1d043a8874f00ea 0x394e2c0857d0afe 0x1d1c0ae8acf0ea6 0x356c3a94f5383f2)))) (q (q (q (w 0x65c12e81cd1ca6 0x9741a383170636 0x3d4c18d8317032e 0x394e0fc874702ba) (w 0x291448188b91b5d 0x7e43a38e531d8a 0x240c00448b982ba 0x39540b68c0900d6)) (q (w 0x22e63a6815d1172 0x3392481c8570e81 0x1d4a604cacf1ada 0x16142c0875100d2) (w 0x1d041288a1680d3 0x19c0ab804b00d2 0x2e42033c06b0012 0x57472a806701b2))) (q (q (w 0x19e3a681f90e8e 0x1a672f8a5f1761 0x1ffc16883c516c9 0x94c476406b8a02) (w 0x22747ac874a91db 0xf640c486d5023a 0x574390875509b2 0x18ec1184a1781d2)) (q (w 0x286c0be81d518f6 0x124c0988a170e9a 0x78402a82e713ae 0x1d4c128830b1766) (w 0x9141258197188e 0x23b6476874904a6 0x201a50bcb690e95 0x23b6129875311da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1035928528602734689),(10,963870937316548747),(12,139104932995288),(15,55011954355436876929957902),(20,4300385880692834866341770484220049),(21,139104932995265),(24,1085473625216540847),(25,567608602161276513951392656056229189337105),(29,2332739578539458082276755523690528),(30,1393949039022681677936019624959045249339228186),(31,27808651527870649867649046),(35,8633927509092037157030),(36,1035945575999668363),(40,15717511525130361974661126),(42,1103511113872875695),(43,72845455256526777952116878),(45,129207784661131),(48,117578587760862821385158673),(50,1697181528371671154694),(51,1008924524501147681),(52,1121502420826038417),(53,344406966300781607261487822095102711857327),(55,127007552839815),(72,1581239),(75,7674638264414590042248),(77,1139543212648169641),(78,129207314751630),(80,9335137998015349260457),(81,874013476387037888069861900317),(83,28110587807869520008265734),(85,66498742345067554189582476),(93,128658297323616),(94,710606902395427608525661249562),(95,7121258451406152687760),(106,9335169526511208865992),(113,117659959279767),(115,14832836750),(119,11806461178465904492561),(149,9335137990317962666160),(150,1139540458902626459),(156,544755278406032920444406988938),(158,139103053611165),(162,240188175866838093827227697166),(178,86871082803233),(181,864778000343892001),(182,85771571437601),(183,123158188490785),(185,87421711687819),(199,14905261979072161218600),(210,100616656707630),(217,467997858884264306003884032134),(219,3039519),(226,8634125667475641458857),(231,8043618172539943247899),(233,9150639005139001606187),(234,42041744304104299772652122280069292193),(237,71032878224385271357874344),(244,73148646149317538956542123),(250,1013431426153185422),(251,72846525437937515333279914),(252,15032918049),(253,960756330244797690802749276192),(254,1414190210337841178),(255,792336940066679315466660741152),(262,10551947455322220896270),(264,130302598029450),(266,6369444173129812637842476311650351),(267,86742825904327641916506138),(275,70126220951338424229871793),(282,517249968773450285720801619279105248075823),(283,56523739143566725542404230),(285,11806425149670160719904),(287,117277610963797497126060049),(289,33851841631294956146851856),(299,869295894763380881),(304,132506654679185),(313,17531416866987303042629638),(319,1094477525197996179),(322,1008893188419747873),(326,4612122915974116933661),(329,12550856839),(334,9335174030109896605854),(335,616567288136508743590943850657),(341,138554170458236),(342,1884267),(350,11437526291494759424041),(353,1917158),(354,1085470876840091821),(355,106114953125934),(358,1008911880117420065),(359,1103485275215413408),(367,1058472370631991435),(370,1117019163707097185),(387,106115422871725),(402,76473561092630749182853276),(412,869291496649851040),(420,1751958534264283146),(421,216059672625224),(428,103375185313602399407587400),(431,132504641192071),(432,64986588919345491624583307),(442,120410080493710),(445,7416487435123968778406),(446,129207314882764),(450,8486340029207381065789),(452,12765628834200420605963),(453,1139543212648005808),(460,1058470171944280203),(464,9335169526511208890573),(467,8597218666330316988586),(469,29319808829440772280672285),(470,13758939278),(478,120406858768467),(482,1085494518957334697),(491,2535600816706162261670368614023197),(492,12987016787981905428497),(493,1035951624051933389),(495,1040451924674093198),(502,74962293209726507833467080),(503,123709286916241),(504,132506252378321),(506,1085497268072161425),(516,1094495120404332698),(521,133055739748507),(524,1139543210836074669),(525,7018003432872599576236663391862794),(527,1058448728716075162),(529,123709823844564),(534,1085495068377948360),(535,76473598085216232627986592),(536,123709622460565),(539,73753367318046587032838292),(548,8892384605702140387536),(549,126458401448087),(550,1139531116678037646),(553,109413622014098),(562,1843415),(565,1121525514932789462),(566,1121528814138736845),(567,117659958239255),(568,136354476007638),(569,9335169526511544508630),(570,123709823385745),(573,27808651527870649867649038),(577,9003105606939358675099),(580,544759813427198308464242081834),(583,9335169514413695025309),(592,1837521980522823709),(596,32946770778245046251094044),(597,37480131907821365445066780),(603,121510733349021),(616,1135030266232520860),(617,12987016787981636993041),(619,76170591763467142023053466),(622,37783396492999085485949016),(627,11437499272096421175318),(629,626459019985033346628990541982),(643,1013397337870090382),(649,72846488553457116522037415),(652,128106460790951),(655,73148682966223051965128863),(659,36573880323514957748928556),(661,1621353595046060072),(666,70730646931614499184394399),(668,9150634525732052992160),(672,940939006552453628518105317402),(673,4237528169261099874800303179665015762296455185),(674,76473450479741741410148524),(684,139102986346675),(690,9335142496114465693869),(694,8929282601847367581901),(698,72846340857893044396392616),(699,9335151511563211866284),(701,9298240006267967348906),(708,1783487032204247086),(710,36574175444400737622622240),(711,10551929453568162258958),(712,1008911880251736097),(713,132506923581645),(716,7084252335878412132379),(723,9187564032779745763501),(731,73450582456313818746601626),(733,76473708689116180872913050),(743,37481017459623294560436276),(749,9335137998013873062076),(751,74962440810706742990872792),(753,626472622208501127405400195252),(754,1139543211641249949),(755,9335169526511208628397),(773,792349332072929274772731658272),(775,2332739577330310856679650824142879),(778,1884207),(784,7707625169460437423097580949741640),(786,1058442131310518414),(787,128658296979510),(788,132506990280849),(795,213856219643910),(796,1035945575596540038),(797,15235178663),(798,213308745809960),(799,252565158260658866960564805638),(800,222652312666118),(801,37782510950181810334679046),(802,224853617901608),(803,3449143),(804,3514655),(805,3547451),(806,37782916774058281973399612),(807,136355885252787),(808,3481873),(809,1139543212648366288),(810,963870387023831186),(811,2842911),(812,1053962172861079694),(813,12765583798204147130397),(814,3547421),(815,132505379881158),(819,9150593972441799458873),(820,3547423),(821,32038452888361113923944458),(822,216057524879400),(823,3187043),(824,1013430323420307610),(825,3252579),(826,1094503917571096746),(829,1121528814004240556),(830,6368939076971017257972522568499240),(832,76171514199766513923522731),(833,3911088087781599674378),(834,34456378341592113233592338),(836,3383607),(838,1292586425543950368),(840,3547447),(841,3383611),(842,3416379),(845,1711498158918041660),(846,130307833077937),(851,3547457),(852,1085496717980950733),(853,195168951697480),(854,222656742391880),(855,7896143322233626288267),(856,124829265238709666251997271),(857,224306009833544),(860,12987016787981636984849),(861,8892389095555858817184),(862,3383639),(864,284755528881373903497283764246),(865,3514711),(867,1085497268139204777),(868,27808651491856696322809878),(870,3514715),(872,139103657795805),(873,581891969423525057927769604234),(877,3514721),(878,623996742093032377856596467912),(880,623996742093032377856596476104),(881,11585118278274758623261),(885,33853944816845430664527916),(886,8892267492317867663502),(887,11806208973589243494429),(888,132505983885488),(889,963870385950048399),(890,13688047119174080364604),(891,3416435),(892,859166961513258265664530341919),(895,542278793642921171429886263318),(896,9335137971623983227054),(897,849264650346164774728439889952),(898,129207314825370),(899,36574286124867380446691360),(900,287236849089221411937397956634),(901,1085494517749522601),(903,1035948325181456589),(904,225331384312115152915699851293),(906,3416445),(907,4888575735318684794046332956573725),(911,3383667),(914,96720965439677298989531168),(922,8633940996796946661425),(945,58035339135439730027274273),(951,132502896590993),(954,131953073569822),(958,9187564042676491477209),(962,1761394),(964,1058466322378703002),(967,128657894260832),(968,8486322025807343861928),(969,87971601793169),(970,16108044462),(971,990912328639144095),(974,9150593984536427307062),(983,8265105217604838694970),(989,86446239720617418101612566),(992,846816881224440323224990384150),(998,73148683042790293212610695),(1001,76473561115163589048770715),(1004,9298167937122211668057),(1005,9150666047630171045977),(1006,1053944579668435079),(1007,8053899350),(1008,12987070831177367224352),(1013,986391134678147211),(1017,1089987120515678387),(1021,76473708761179823500034248),(1022,16108044518),(1023,76473708765659781815255213),(1026,1135030266030686301),(1027,1917041),(1032,777502515926371432365142917146),(1034,126453434687504),(1035,14832836817),(1036,13557637262),(1037,16108011694),(1038,3383583),(1039,2629919),(1040,19647258389713345988214801),(1041,10551947470165694996502),(1042,129206374768782),(1043,19647110820264355939139598),(1044,3449209),(1045,3088705),(1046,596758433233301089616807780384),(1047,8264979067335235330075),(1048,29319698112917294823981078),(1049,36574286124865180886564896),(1050,83022926962826),(1051,846779545021571226),(1052,2892063),(1053,3088695),(1054,2892091),(1055,129207382008018),(1056,1117024664621293736),(1057,936860336212033670),(1058,6936818032266620067982),(1059,1058448728514674830),(1060,8855419025868775497821),(1061,86441553801713007995387935),(1062,708131022280062442320593084447),(1063,8855301932278463569979),(1064,13959225359),(1065,1966183),(1066,1035927981732978822),(1067,8486322025257252274310),(1068,10551947470165694996494),(1069,1008911880251637793),(1070,76473708761182573487063239),(1071,12987471686730588627024),(1072,1094477525801844870),(1073,123708346867854),(1074,96768432914478),(1075,11437526296992653131814),(1076,136355079839911),(1077,11806479192865622130736),(1078,1085495067773821104),(1079,7121280982050149761170),(1080,139104596893867),(1081,2629947),(1082,1013416029701980302),(1083,1139543212648317130),(1084,19647258394216945615552526),(1085,851266649557827642),(1086,842269349062525062),(1087,6936818045462168944774),(1088,3121505),(1089,132506252411040),(1090,96218006151322),(1091,100615985488015),(1092,2892097),(1093,29319845686888028321480733),(1094,1085473625686122641),(1095,1085491219751575712),(1096,139101174472872),(1097,1139543209829441713),(1098,309520072249192106574746091552),(1099,309521584070549411513952895005),(1100,120407060603014),(1101,102814874558598),(1102,3383643),(1103,29319845736440270149992480),(1104,2842939),(1105,2580767),(1106,542278794823679445675146977338),(1107,4543646026293627706599692049244219),(1108,8265136760946588352608),(1109,1053962173532438726),(1110,123709890978001),(1111,139103322177696),(1112,127008023118026),(1113,139103322218696),(1114,9298240007366338158752),(1115,139102919434394),(1116,123160000913441),(1117,15101231313),(1118,1445722008624758840),(1119,2629943),(1120,2810167),(1121,16926990787607296603275286),(1122,3449175),(1123,1292581477406097430),(1124,26599578080260235488083990),(1125,3088727),(1126,2547999),(1127,1292563332980850710),(1128,869290946961080477),(1129,139103053766856),(1130,2892119),(1131,87971601817739),(1132,102815075917963),(1133,106114953126063),(1134,96768768688287),(1135,1747449987975569480),(1136,120960977199243),(1137,990912325216264334),(1138,788217906391629963),(1139,1139516821147631770),(1140,29319845722916825407553568),(1141,102815008776326),(1142,9335142478522279665839),(1143,788217356300238987),(1144,842269348257251467),(1145,9335137998013403193519),(1146,96217939001494),(1147,1085473625686343855),(1148,1425515),(1149,1917102),(1150,120410147537030),(1151,842273747645841542),(1152,1062978720179241074),(1153,8486322022506594091054),(1154,986375739971551366),(1155,1139543211977187537),(1156,3416411),(1157,284754017687192385712879280150),(1158,1544785255830536218),(1159,129758144364683),(1160,1013422627845570719),(1161,1085473624679514269),(1162,1139543209829310624),(1163,1139544861982597307),(1164,131957100101662),(1165,9335106458522226229425),(1166,1135039612953632910),(1167,8486484121853924925523),(1168,1134992872366907451),(1169,8486340029205837258813),(1170,1966314),(1171,8265123215508995563547),(1172,128658297061440),(1173,102816149790859),(1174,9150670557827942449320),(1175,9150404801458388541468),(1176,9187487451792253632545),(1177,131956831895610),(1178,128658296766492),(1179,111063963394207),(1180,1080987070167130256),(1181,127007552815239),(1182,136351858475181),(1183,11806208971939372072977),(1184,1085497268139286727),(1185,8929070911221921120426),(1186,1053962172860842122),(1187,3039553),(1188,9298244509318241452204),(1189,76171219020309195453202601),(1190,842260551895761030),(1191,623996742093032377854448730280),(1192,6936818045460759527558),(1193,37783211921949166198521888),(1194,3039543),(1195,118208171532426),(1196,86745666869564125003120662),(1197,7651246166),(1198,102816753819802),(1199,120409073868934),(1200,98967926169768),(1201,8633918497494601515146),(1202,73148682898672905106964619),(1203,136905372827849),(1204,1085495067169652879),(1205,9298275992726473170974),(1206,10671480878),(1207,100615985488010),(1208,13959880839),(1209,13651153631026661179442),(1210,8633913992245169733770),(1211,136343804387383),(1212,19647258443765338347929626),(1213,76171218835662161023672476),(1214,37781108803955435071840278),(1215,16174973137),(1216,1135036313412231322),(1217,14020088512500852293692),(1218,3121467),(1219,87971601760391),(1220,129207784136843),(1221,129207314727054),(1222,626472622208528154501192302766),(1223,792356587177400500631468638240),(1224,1139543212648317098),(1225,96216797241383),(1226,111062486999175),(1227,1058448728581857422),(1228,1139514622124327080),(1229,8458391268877788209022059355234330),(1230,1139544862318485724),(1231,7084369466306188484638),(1232,8892118868581690892434),(1233,2040035),(1234,74962403921718345767469234),(1235,1139531116342493384),(1236,986406529451647123),(1237,990912328639144083),(1238,788221204657979531),(1239,1139540462862172328),(1240,130303873360014),(1241,103915594293390),(1242,842272098110136459),(1243,8486322025257252348046),(1244,128657693171867),(1245,76473708765689471984959700),(1246,11585073225236054728730),(1247,1103514963975757970),(1248,1414224295265525810),(1249,1139531116543705242),(1250,1103514961828012178),(1251,8633913987295756763182),(1252,1085497268072218825),(1253,9150688575525389566132),(1254,1013416029702013078),(1255,74959267578856266007511130),(1256,123709756735648),(1257,132506252443864),(1258,1040455769877454919),(1259,1139544860908855483),(1260,91819892490375),(1261,96722736381154319414001696),(1262,127008023068814),(1263,123709890977992),(1264,7084252354570109820987),(1265,9150598488137800417440),(1266,114362766712991),(1267,132505581207753),(1268,1080969475833340048),(1269,9150670557827942711496),(1270,76171477306278366571667631),(1271,1139534414742806685),(1272,136904298930380),(1273,121510599196814),(1274,1058442130840871051),(1275,9335151511563212128465),(1276,132506252296390),(1277,106115020226720),(1278,614090802156015483349516943504),(1279,1139534415279677585),(1280,9150454358654328406176),(1281,93468018196519),(1282,123709555318944),(1283,1117016417008984224),(1284,96768768532615),(1285,9298172442926029996188),(1286,139104059367485),(1287,139104060383445),(1288,128658297274458),(1289,963886330949066886),(1290,101716906573991),(1291,12618554794363924963350),(1292,129207314809030),(1293,1139544861244612796),(1294,1859799),(1295,16926990841650492131688462),(1296,127005338452103),(1297,36574286084320138514333728),(1298,1135037413930541228),(1299,986391685037965471),(1300,120410483187851),(1301,1544788004408262688),(1302,132505110650929),(1303,9298244509318241820880),(1304,134702725243050),(1305,26599578080272879938953242),(1306,29319698112917294823981070),(1307,10551803340134145040406),(1308,86871888756769),(1309,12765709902292852490266),(1310,13959913611),(1311,29319845736440270149648410),(1312,1085468127255675049),(1313,139103993348301),(1314,986376289995956359),(1315,26296202859679909463449626),(1316,136902151184556),(1317,1139516820946149533),(1318,8670987639222433071242),(1319,37782916774043986778521632),(1320,9298240006267967594700),(1321,130872714015405558066536474),(1322,129206240559238),(1323,15975443353523779272733),(1324,14020088505352482938909),(1325,9335137995266167873751),(1326,96218677297298),(1328,128106058031264),(1329,1085496717913841799),(1330,1544764912113598486),(1331,1035945575999684808),(1332,10551929453568162258970),(1333,130307229155533),(1334,1035945575999668299),(1335,1139547611231649965),(1336,1058472370632261837),(1337,1121528812595151024),(1338,8929282601297611768013),(1339,12765561280205473407007),(1340,1058466323049701515),(1341,11437373169657520209951),(1342,1139544312226996437),(1343,1139544312227045589),(1344,8892393620596365623464),(1345,710635919714376543991970873366),(1346,123709354016928),(1347,1058469622188777682),(1348,869297544366383261),(1349,132506990280809),(1350,98416425255046),(1351,129206576210059),(1352,37783211921946417352228890),(1353,1139544310683238557),(1354,3911169165215450349574),(1355,1139540460647653546),(1356,1139531116342124698),(1357,596758433233301074223644999712),(1358,981886983818403975),(1359,1139540462862344379),(1360,70730646945145091893362888),(1361,11621840609843316252698),(1362,1292568831210225696),(1363,72846267097936696846835846),(1364,1139544860908806301),(1365,309521584070549411513952870417),(1366,9298240006267967594643),(1367,981871590655615111),(1368,13651113095330674655303),(1369,1058466322378612893),(1370,129207382008016),(1371,8892380088356604084384),(1372,103916265373864),(1373,3763460089243790032902),(1374,120410079993883),(1375,9335137998015013806255),(1376,10552235715936553009183),(1377,12765709898993713274909),(1378,1139543212648267957),(1379,76473450484245341574242449),(1380,626470506329994821430339289232),(1381,8892389116998886039767),(1382,1085497266998477000),(1383,1085473625686147217),(1384,111838699131638170830815282),(1385,132506990485703),(1386,132506990485680),(1387,116008611299462),(1388,990912328974688403),(1389,37783211944482009621430304),(1390,14905428604010761609222),(1391,8154447280511064170674),(1392,1139516821147566234),(1393,30829305680793252013359110),(1394,8929066404872709161106),(1395,29319845686869884500394006),(1396,1072109273214080734491128037431),(1397,9335146978822566682758),(1398,8929215044004330766538),(1399,1085491220020101280),(1400,1058452027854921882),(1401,1085491220020125856),(1402,9298244509318174605513),(1403,9335137998014946812064),(1404,1589839395187032124),(1405,37782916796570231252451357),(1406,9335137998013805895825),(1407,1139544862318362829),(1408,67706967170390784734363792),(1409,1085496716571394186),(1410,9335169527061702992077),(1411,11806479192865622130720),(1412,11806479192865622065184),(1413,1139539913106481325),(1414,9335169527061367193785),(1415,129205167022126),(1416,1139539913106366621),(1417,132506721591403),(1418,1581110),(1419,9335137998015416770772),(1420,11585253399457786454071),(1421,842273747646120104),(1422,14314966168713455632424),(1423,139104597278893),(1424,544755279439118145865691332752),(1425,986403230916870298),(1426,1139547610761625714),(1427,87421711761553),(1428,76171255940846431783051478),(1429,1035947225669828810),(1430,129207046324394),(1431,1139544861982793937),(1432,1089994819580379341),(1433,134705946779861),(1434,1089992070801309901),(1435,986399382491603098),(1436,1013430327245988043),(1437,127007553306825),(1438,1008927827197239452),(1439,121510599155912),(1440,100063678832697),(1441,1094495119531794579),(1442,9298244509318241714379),(1443,1139543212648243404),(1444,9335137995815923720368),(1445,108862389870731),(1446,1085497268072095913),(1447,27808651491856696255627278),(1448,623996742093032377856999162056),(1449,262470794490314688281878716443),(1450,12987052816778589241376),(1451,127007150432391),(1452,11585406521845049909274),(1453,1747454385418018892),(1454,34760233285634986286137366),(1455,9335169527061703000269),(1456,29319808829438021958082586),(1457,130306356625550),(1458,626472622208523650349258932396),(1459,114362699333767),(1460,12618090910408166268950),(1461,12618090910408166268998),(1462,309521584070535900715876286496),(1463,9150593972440189042721),(1464,1089991520709730443),(1465,27808651550416138681237526),(1466,27808651491857247890653213),(1467,74962034905763282190729376),(1468,1139543211507392713),(1469,1139547610023592096),(1470,1139544312226742453),(1471,1121528812326477993),(1472,70729023428980979902242951),(1473,136904298930385),(1474,1139543211977171160),(1475,9187582063123053093072),(1476,1103488024195801248),(1477,76473745663680669208248497),(1478,106115557187752),(1479,1058469622054576331),(1480,87971601760401),(1481,111611974123661),(1482,12765561280206010277917),(1483,129758144094347),(1484,96768768565387),(1485,103916399558813),(1486,1842004685268148230),(1487,11806479223652350337056),(1488,114859759342597481028821024),(1489,1747432393037717551),(1490,37781330205425513064038426),(1491,123709890822301),(1492,102816485294234),(1493,136355147202680),(1494,1049465718582927530),(1495,1040428282691068039),(1497,1058449279075868826),(1498,76473450479738993235148974),(1499,8892380109248801398926),(1500,96217066496138),(1501,111063963394187),(1502,981904030141407378),(1503,9298023790046486437952),(1504,1040430481714544807),(1505,896312544523829383),(1506,124807925784691),(1507,120960977551507),(1508,120411087610010),(1509,114362498277535),(1510,136352328237113),(1511,8486367051903113371681),(1512,1094480824873951402),(1513,127008626122806),(1514,869295895300276381),(1515,76171219020335034714685615),(1516,1049453075944235176),(1517,109413622153383),(1518,132506654949577),(1519,1040428282355720238),(1520,103366643761299),(1521,1544752266454679566),(1522,9335115467920034455733),(1523,9335092953221707653274),(1524,9150670557277851451607),(1525,8707921663066107158703),(1526,1013431426690056349),(1527,9297870667657008095262),(1528,132504708784326),(1529,9150670557827942441133),(1530,9298023808193931870364),(1531,9298023808193931911324),(1532,72846045561347634715918478),(1533,8633778867209890963487),(1534,8634058120078233428106),(1535,138554573111420),(1536,8633913992245169840270),(1537,8929066404873044705419),(1538,11806208973588706598929),(1539,968376734960574611),(1540,106115489857681),(1541,129207784661162),(1542,76473561110659443088392348),(1543,846779546028318867),(1544,111829918476942290041921591),(1545,129204025663563),(1546,8855446083206707806350),(1547,11437499272096421175334),(1548,76170997623352613364146330),(1549,117659959222411),(1550,127006948868234),(1551,8929210537655118545042),(1552,127007552954503),(1553,626468390562259068386314682572),(1554,1049465171377447046),(1555,1035947225669755014),(1556,1139541013624684712),(1557,129207784546474),(1558,12617969311018801094687),(1559,9335169527061300076717),(1560,1013412731167154326),(1561,138553095626845),(1562,106390084357094681826557981),(1563,8154447284910452949134),(1564,26296202859679909463449614),(1565,623989789920938291659305222299),(1566,1425521),(1567,71031291808897980798419078),(1568,284755528881373903497283764250),(1569,846779546095444138),(1570,114362498146449),(1571,76473413397078220452782240),(1572,842272098110234792),(1573,11584825526706189361181),(1574,8486258970463751626902),(1575,986399381686542483),(1576,102816753819818),(1577,101716571013289),(1578,9335142475223409205418),(1579,995415378779332754),(1580,6862977020473640075402),(1581,9335169526511208620205),(1582,1139539913509134509),(1583,1139539913509036205),(1584,842269349196808334),(1585,1135026963334570077),(1586,8264857502583775559738),(1587,8892344070006086434985),(1588,8265123232005697019962),(1589,1139543212648366256),(1590,968361891486474385),(1591,968370137823658119),(1592,1139534415615680711),(1593,4543804502870635784723267415310476),(1594,986391685037899935),(1595,73146948904731627220058258),(1596,626471413208682846405227020459),(1597,65893393987035604224016527),(1598,869298094256513184),(1599,9298280541963685331113),(1600,9335169526508725649581),(1601,842274846687944858),(1602,1058470170803527855),(1603,842274846889312426),(1604,128658498601161),(1605,1135028616763613340),(1606,1121502421899878560),(1607,623994626140594960057253593254),(1608,127005405601927),(1609,74962293200719308108988614),(1610,132503232192558),(1611,1139540462124204220),(1612,11585118260681968443421),(1613,1085496717980590253),(1614,121509995192518),(1615,16175161549),(1616,1139516821147680944),(1617,1121528813870096557),(1618,1837521980254511180),(1619,1085491220020134100),(1620,1139544862318485692),(1621,76473450479732946726412459),(1622,1085482419967213724),(1623,8892393589807892381852),(1624,990912328639144093),(1625,9298140884736309698590),(1626,139104060145757),(1627,129207314808974),(1628,123708615549073),(1629,1139543211977146568),(1630,1292566082363932698),(1631,7305734899341093560366),(1632,136354474958935),(1633,136354475982937),(1634,126458870366255),(1635,128104850071694),(1636,1053962173062168714),(1637,601709891565230446335587631239),(1638,6936818041062713122950),(1639,37783396492986988307603485),(1640,111611974221965),(1641,1013430877001801888),(1642,1013428127618662560),(1643,1139545409590984885),(1644,1058469622188466321),(1645,752189109372567687),(1646,1049437680969285774),(1647,284755528844466903999347687453),(1648,129207314366606),(1649,9150454358654328373421),(1650,1966254),(1651,8744810635517526139046),(1652,130305752514731),(1653,8892344067806324850833),(1654,581900130816564151433211117614),(1655,128658296782878),(1656,74962293209700666021634190),(1657,1013410532143898771),(1658,579425459663930105698895085702),(1659,579425459663930092505896403078),(1660,96768433111086),(1661,515043205641529215043431448602),(1662,1085491220020125900),(1663,869282149794168971),(1664,129207382007889),(1665,76473450479738993033724076),(1666,869295895300268189),(1667,132504641331335),(1668,1053969871657287846),(1669,114360954577031),(1670,9335137995814782705837),(1671,129207313866835),(1672,1058472370631721099),(1673,846818694760842776950768074774),(1674,8892389113699277267121),(1675,9150593984536695742522),(1676,9150566911255912357917),(1677,8043492070650799120522),(1678,1058442681200779430),(1679,1139543762806513837),(1680,76473708761182573486997692),(1681,129208119844999),(1682,103366643605651),(1683,8633923006042299809964),(1684,9335115474518849102011),(1685,9335137998014611202235),(1686,9335169527061702738093),(1687,1013431426757615773),(1688,963879732268687506),(1689,9150404784419448447030),(1690,65893947393870761792094364),(1691,8486515703133926670497),(1692,1058449279075877039),(1693,131957100298294),(1694,8265136746105329164432),(1695,7121285483450149871763),(1696,9335169527061367193780),(1697,5132063722038993922395282962063532),(1698,66800641758581733673123996),(1699,9298240006267967332527),(1700,7342623892687260213382),(1701,1040437628540108969),(1702,8080516174183870578843),(1703,8671005662968670716104),(1704,8671010152272834715817),(1705,1139513522210095258),(1706,79167991570447),(1707,15705358383),(1708,15705358510),(1709,132506721845393),(1710,128658297012282),(1711,1916975),(1712,1139544862318100654),(1713,11437373169657520111647),(1714,1139516820207952017),(1715,11843201538727830872090),(1716,123157584338977),(1717,777516413555760094553181634604),(1719,1085463728873529489),(1720,123708548309127),(1721,93469830922286),(1722,96768768680071),(1723,1013416029702013070),(1724,1824026575072108616),(1725,72846451592388036992663606),(1726,98967926202513),(1727,1837537373954220104),(1728,846779546430816403),(1729,10847144907794660253719),(1730,1842038771873669164),(1731,1013413282802032797),(1732,788217906391629969),(1733,96768768688267),(1734,8633913992245169700999),(1735,100617126535303),(1736,1121528813467541680),(1737,129207314808967),(1738,57123921881760154756759566),(1739,1751932692720738310),(1740,1058466323385147527),(1741,1013397337870123150),(1742,1085496717511073962),(1743,1085466478122492076),(1744,6899893027718841974926),(1745,4462635249165735560861499163648144),(1746,846816880043695580120248672326),(1747,11437733493362508881970),(1748,15975997360599980179488),(1749,981871590654828571),(1750,708154901664426648692720926751),(1751,986394431937814670),(1752,1121528813467697312),(1753,1139543212648267893),(1754,8301994203254759858316),(1755,96718677800160054364004384),(1756,11843327642267988451354),(1757,9335137971074227364009),(1758,13023919262985399754778),(1759,15385102504420222361626),(1760,1085491219214500000),(1761,85771571175457),(1762,132506721984657),(1763,129207382007955),(1764,1121502422705201312),(1765,14020088509750865256508),(1766,1121528813467689120),(1767,1121520016233693344),(1768,1121520017105748125),(1769,1121520016233332893),(1770,132506252083360),(1771,213862125977699),(1772,3911169165217732329512),(1773,9150449853955188408377),(1774,4543710409148386094868209466605594),(1775,1139543212648169648),(1776,1085491220019675281),(1777,1085491220019667089),(1778,123709823656081),(1779,123709823778905),(1780,132506722246832),(1781,1139543211977146528),(1782,1139516821147476125),(1783,129206173704365),(1784,139104060121269),(1785,1008911873942495263),(1786,8633913992795529773222),(1787,1139543212715114672),(1788,127243907094933251748798519),(1789,75264524637605818181222600),(1790,7505115550092362133623752429551632),(1791,9298276025712023183453),(1792,1085494515534741673),(1793,96718529974000387191210001),(1794,13651113095329869389874),(1795,113643491624268673533354039),(1796,76169411027718040785748122),(1797,9298140877039728304144),(1798,9335169500119573987485),(1799,96768768655495),(1800,96768164479022),(1801,1139543211641512124),(1802,309521584070576447957808676896),(1803,126456722620463),(1804,96218677297287),(1805,131957100593242),(1806,309519770017737215563647942678),(1807,284752808613717738307371589654),(1808,136351656190009),(1809,9335169527061703041229),(1810,117659959279639),(1811,1139541008456212510),(1812,12618469225971206258775),(1813,4908922536848503224489126426689708),(1814,9150404794861318774800),(1815,792356585258722879859044245536),(1816,8855419025868774957083),(1817,8043618185727237677083),(1818,37782289463144991374442527),(1819,9335151513209727836338),(1820,128104447197230),(1821,111829881506892948957519927),(1822,9298244509318241558704),(1823,9298212975316300472413),(1824,1884334),(1825,1085495066498539680),(1826,1117025214175879373),(1827,10551974491763392094230),(1828,1139547611097555148),(1829,1080963428250927248),(1830,284755528844466903997535723542),(1831,309519768837001462063827255318),(1832,123158187483167),(1834,86871888371745),(1835,9335137998015349399721),(1836,1966127),(1837,106115422740637),(1838,9298275991627162722397),(1840,86871083065377),(1841,284753715345052498618726211606),(1842,2535585958705792232934540627861536),(1843,309521584070553915114117136413),(1844,61356379956211997005307926),(1845,9298140900131283918875),(1846,708167595791243854139286085654),(1847,136355549888632),(1848,1058470170803527819),(1849,9298244509318174482601),(1850,515044717463179285298995609736),(1851,8855504605810728960144),(1852,517287686287229437162144277877113368412192),(1853,1058470171944370350),(1854,129207784300683),(1855,869293695404581009),(1856,1711506404114399292),(1857,114362498146350),(1858,16108044335),(1859,16108011567),(1860,114359880827019),(1861,1085495068377850032),(1862,8043483056850581823504),(1863,29319808829438023770046493),(1864,1135009371148263485),(1865,11585046203638290464813),(1866,138546586230899),(1867,1499238),(1868,1035930730847658123),(1869,16107626670),(1870,104576326557677776622018591),(1871,8486484144393913065499),(1872,1139534415481405600),(1873,106114751733806),(1874,136354877866097),(1875,136355549855864),(1876,87421510402183),(1877,131956832206944),(1878,1058448726903808046),(1879,1966310),(1880,1966263),(1881,118208171556999),(1882,76171182131347188388061326),(1883,1058470171273437386),(1884,131954281111616),(1885,131957100380224),(1886,72846414644858892733243558),(1887,309521584070553912365539541018),(1888,299616249518986732075724759071),(1889,27808651527885493341773846),(1890,123155906691105),(1891,123158188507169),(1892,136355146301553),(1893,128657893761120),(1894,131957100642400),(1895,4612095886679368613917),(1896,1121502422235340957),(1897,132503030833198),(1898,72846045642424522569400353),(1899,1058449279075876910),(1900,1085496717645291693),(1901,1085473625686343726),(1902,1013428676904624273),(1903,1035907086716248113),(1904,1121520016233603229),(1905,711654507393851420),(1906,1414228693312036906),(1907,1121502421832769696),(1908,1085463728604979342),(1909,1139543212648112304),(1910,127008627146841),(1911,129204093018158),(1912,123158188392481),(1913,8265010643115799986209),(1914,596757829582516451991780655280),(1915,869298093920854161),(1916,11807033199941621514272),(1917,8892393607402226090152),(1918,1121502421430042769),(1919,105563720744993),(1920,131957100331066),(1921,1085463728806281351),(1922,1085481872359006368),(1923,132504104607790),(1924,1292580927314640918),(1925,1139543212648259793),(1926,1085491219953025224),(1927,11621863147636018077725),(1928,9335137998015349252265),(1929,1058448728514699406),(1930,119854485659731),(1931,12618554794363857715222),(1932,502641438239300500158173913110),(1933,626472924439766858985140256943),(1934,10551803340134145040398),(1935,10588822942266880737311),(1936,14026940463),(1937,9298167939323516395550),(1938,72543814259587258091184289),(1939,1013431425482104974),(1940,26297162157915291007500302),(1941,215419400557778545337688121373),(1942,284752505349182113926925770781),(1943,1400667868462891030),(1944,12765664862997775466522),(1945,139102986379445),(1946,132503030800430),(1947,1292583126337929242),(1948,581900130853547714323231867041),(1949,8634112172070593200299),(1950,8929070911222122463402),(1951,29319735037954830299922472),(1952,792727003308638254),(1953,93469629595694),(1954,10552501410720838311962),(1955,136905037275306),(1956,9335137998015349202993),(1957,1058448727910498350),(1958,1139534415279677597),(1959,9335174032310597853400),(1960,8486322022507198136366),(1962,1121528812326690992),(1963,27506087995559712257204238),(1964,12765664863547799822362),(1965,26297162157928485549760526),(1966,1062978719843836079),(1967,2535585955985303265378411156332566),(1968,869295894897623185),(1969,69822919387088768606519430),(1970,75262753556493017099337870),(1971,96218006151315),(1972,71032878418060948538507399),(1973,1058446529491361943),(1974,126458199761035),(1975,71636566415978035972210832),(1976,139104395993248),(1977,517286689366230118061172669833153459150879),(1978,2535585955985303143781221217329166),(1979,1425511),(1980,1085494517279613087),(1981,12987052816778924843040),(1982,1135037413930401981),(1983,96768433053742),(1984,93469159071790),(1985,36574286124867380379582496),(1986,11843354684208932642848),(1987,37222278495847171376844260680000602142),(1988,1013430876934512797),(1989,1414215499172503594),(1990,8264843959346414444571),(1991,284754017687187866718277197846),(1992,869290946961080462),(1993,7505105637502890508614596360028190),(1994,8043483027159472398353),(1995,1499200),(1996,12987642854850899345440),(1997,123155906789409),(1998,1139531664017686696),(1999,76170997641370311213834382),(2000,9150449851754554531870),(2001,9150666030035837517881),(2002,8043428983966091583535),(2003,132506252042379),(2004,284753715308100463677694885914),(2005,26297162157928486757777430),(2006,604187585622731814663048880192),(2007,131956831944768),(2008,8892389116447317942431),(2009,1892466),(2010,8486322015906839584791),(2011,9335137985368885264541),(2012,1121528813467656352),(2013,1058448728111824942),(2014,1139534413333717165),(2015,8965986917917568270490),(2016,97318255845422),(2017,5132063721132262641663872142262416),(2018,9597673518),(2019,73450914353572713774268550),(2020,105562780213279),(2021,129205905252491),(2022,916113412467674390415538610231),(2023,9335137998015416565948),(2024,9298194926832661831741),(2025,100617126207534),(2026,105563720646689),(2027,309512515282083774287235506198),(2028,5111736738430579021288643240517664),(2029,129207314342035),(2030,623992811276126011666770133146),(2031,60149335686491133622616095),(2032,72846414644862741695029414),(2033,13023964301730452537376),(2034,66497856887841767004807308),(2035,1414224295198343194),(2036,8043748796172604792967),(2037,968380033428332691),(2038,614091105937131996633853861981),(2039,71637525826843542858285222),(2040,129207314210897),(2041,1085473625619013777),(2042,8892398125847408066731),(2044,1058466319089909895),(2045,42041744304104299772508004343214366878),(2046,788217906391654539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2252fcd430aed 0x13640c48115132a 0x324401680969763 0x2c4c3a785970a5e) (w 0x1ffc52f87510b06 0x4c410881931a72 0x25741a2829b13ae 0x3cf40ef8f1b161a)) (q (w 0x24418588ed0682 0x11945a485fc805b 0x26e40168bb10e9a 0x257414d89d70262) (w 0x297c79e81df068a 0x34e40488f1b0ffe 0xb618588ed0682 0x1d44016806b0559))) (q (q (w 0x23b41a08d391e36 0x239a016c30b0122 0x1ae0a8807d10c2 0xb440e6897f0b49) (w 0x24471b829b0ba6 0xb8c1a083071492 0x34e4492830b1886 0x9ac00f40978616)) (q (w 0xacc02e809711ce 0xd043a4834502ba 0x25e2f980910616 0xb8c0cb85d51c6d) (w 0x25a108cc830386 0x77c108822f00d6 0xd141a083071886 0x175463c406b8616)))) (q (q (q (w 0x92c122819717a2 0x1ae185806b04a6 0x303449c86d3079d 0x32147fd848502a2) (w 0x2ecc098898903aa 0xb204bc9d70616 0x7743ca402d80d6 0xb40488d1f18aa)) (q (w 0x8042e88ce280d7 0x756185809110e2 0x1e2c39c81670fed 0x82c2dc862e8423) (w 0x1ac0ea82e71942 0x17a416841d58616 0x1ac0ea8191032a 0x17ac40d406b8122))) (q (q (w 0x32820eac02d0056 0x2444a18f3d1c96 0x2444fe420b8616 0x17460168e40855b) (w 0x17ce2ea827b1c6d 0xfe42a88b3d153d 0x5441e783d1075a 0x37b41748d2705ce)) (q (w 0x15da3ffc1790616 0x21c66938b65052a 0x307a473c1791721 0x3422476c11d189e) (w 0x1a3c361844306aa 0x284693826b054a 0x15dc2dc8a5e9313 0x29a439f49b99a4e))))) (q (q (q (q (w 0xa9413582e901d2 0x110c36286690d22 0x2c342a7852306aa 0x26244dc85f11e7a) (w 0xd0415981c3039a 0x26e6048830b04ba 0x1cfa4feca330e7d 0x21041e448c39186)) (q (w 0xd5446181990a46 0x3a42a8854f13fa 0xacc4ae8c511be2 0x230e0cb817902ba) (w 0xf2a4fec55109d5 0x38c252fc8c906aa 0x1d2465b8a5f0b02 0x17cc43887411986))) (q (q (w 0xb403581d5032e 0x2b7c2674a5f8616 0x18bc5f283af052a 0x27f618589fd153e) (w 0x3284049808f14bd 0x17cc43889fd1186 0x38944dc81970616 0x174458a815d1986)) (q (w 0x2443a4802d03aa 0x6140bf817900d6 0xd02047c1790e7e 0x65c04782630e02) (w 0x5e46618e251372 0xb41858749030a 0x174404881d500d6 0x2f8a047c15d162a)))) (q (q (q (w 0x1d2c3908b6900c6 0x1d04247873f02ff 0x57401687490312 0x1d540ea8cc3011e) (w 0x1cf4726874a830b 0x5743a4874d1bda 0x6143aa81d51986 0x154448b48c38be6)) (q (w 0x31d4476829503d2 0x17cc0c288c3144e 0x616035802d0616 0xd0415981c31311) (w 0x6140cb825f0a62 0x1ac016830b0e92 0x75466185d1162a 0x97c0508d5e830b))) (q (q (w 0x7a6620874a8387 0xa541748a2701d2 0x23ec6958ca90926 0x70c0cb85f30eaa) (w 0x614712874d0e82 0xb418587491986 0x174404881d500d6 0x177c654418582ba)) (q (w 0x17c40ea830b08e6 0x308a0e1c5d1030a 0x3e7427482958962 0x17442f88e230326) (w 0x70c69381d5030a 0x38ac185802d00d6 0x2442f881c31a4e 0x1744035802d0616)))))) (q (q (q (q (q (w 0x70e0168795030b 0x1b14334858f1c4d 0x153c29183551e2e 0x99c0e081cb1a82) (w 0x7a0e0c7551c96 0x2440e083410566 0x1cfa00fc20b0616 0xb8c2dd801f1aaa)) (q (w 0x9ac0e185f10416 0x17440ea806b0e92 0x2c540c2808f02ba 0x5f4712802d0e82) (w 0x15441e8401f8122 0x35540e08341161a 0x2abc78b808506aa 0x60c0c2808f03aa))) (q (q (w 0x7940be8e250e82 0x349c2f8875505ce 0x23142e8802d00d6 0xba40748a690cc6) (w 0x2443a4830b003e 0x2bb20e0cb1502ba 0x34a42f185dd0aa2 0x70e18584b11436)) (q (w 0x17c40e181c10e7d 0x5f400f8d2705ce 0x754035802d0616 0x3a3426f401f8ba2) (w 0x137c42481c189a6 0x23aa0e1c6db0e9a 0xc2c17487ff06ca 0x1cf40798a9483cb)))) (q (q (q (w 0x28fc2d980d30196 0x1d243a583ff16d2 0x16c2079c7551986 0x124c4eb85c71e2a) (w 0x70436a86bd01e6 0x21c429f85d10a06 0x1bec185802d00d6 0x1d4c58a808f0386)) (q (w 0x7c0ea8cc30eaa 0x1d343a4815d030a 0x1dd46f681e504d6 0x7c2e8806b005a) (w 0x193c31740f3830a 0x289c47689c30aa2 0x3cc2478189023a 0xb418588710416))) (q (q (w 0x61404781d500d6 0x1ae2e885f1003e 0x1d242f8817f0ea9 0x754661815d0ba2) (w 0xb43a0809108de 0x123c047801f00d6 0x7c03581430312 0x7e0ea802d011e)) (q (w 0xb43808c090559 0xd0c0ea80911402 0x271200fc30b003e 0x374a016c0b50b72) (w 0x220a035c4c107e2 0x11943a4408f88ae 0x3ce258848a816b 0x32020bfc3e70799))))) (q (q (q (q (w 0x51a0c2c02b0122 0xf8c64941c39506 0x1d520f2c53b06f2 0x291c05a420b9716) (w 0x2d606880b484cf 0xab61f481f51bc9 0x302c1c982251031 0x11be2da87548687)) (q (w 0x123e1a28ab71c79 0x15e4269c3b113f1 0x153e2f487548a77 0x7845d48f131b41) (w 0x9fe13f87548b6b 0x150214ac4c30529 0x1d022a0c9090e2a 0x2dfc3a0441f883e))) (q (q (w 0x37cc4688f9a8b73 0x1d1a2ddc14302ba 0x177e26c85d183f2 0x57472a80691d89) (w 0x1c061406989b2 0x2ac1dc8b2100b2 0x82410380aa8187 0x5041dc8b208157)) (q (w 0xb62104c299052e 0x19f214bc0ff05ee 0x6ee0dd826f056a 0x1d522f1c2491a39) (w 0x9ec3aa45e98bea 0x175e2eb875484f7 0x1d522eac5d50ea9 0x13ec3aa45c58b8a)))) (q (q (q (w 0x17c6430875489f7 0x1d52280c5a90a01 0x16f43aa45c38b86 0x16fe2df87548b7b) (w 0x1d52141c5a90505 0x100c3aa45d38ba6 0x101620287548807 0x1052208c5a90821)) (q (w 0x10343aa44158b52 0x17062e08754881b 0x17822f9c5a90bf9 0x10243aa45e18b52) (w 0x17d62d489be8813 0x1d5227fc5a909fd 0x29f43aa45fd94fe 0x1c062d48aec8c9f))) (q (q (w 0x29d23bacb430ea9 0x16a45af47ff8b52 0x21862d48b289093 0x272a438c5a91805) (w 0x16a420948c38b52 0x120e24187548827 0x30ba468c5a918ed 0x16a469649178b52)) (q (w 0x26e62d48d409313 0x2d9214fc5a9053d 0x16a459849bf8b52 0x19d633a87549387) (w 0x15b24e2c5a91a3d 0x16a44c6456d8b52 0x272e2d48b04931b 0x2dc23e6c5a90f99))))))) (q (q (q (q (q (q (w 0x16a471149d78b52 0x250e2d4894293fb 0x26ea4d2c9a50ea9 0x16a44b249bb8b52) (w 0x28062d48b3492cb 0x10ba50dc5a915c9 0x16dc3aa442f8b52 0x289e2d48c548b6f)) (q (w 0x1d5251fc5a9183d 0x2bac3aa4a5f94de 0x29d67df875494df 0x1d52408c5a91021) (w 0x2f443aa4a7d9526 0x2a0e2d48fc294ff 0x1fca549cfc70ea9 0x332c3aa47f38b52))) (q (q (w 0x15962d48564953f 0x25a28fc5a90a3d 0x16a447640978b52 0x1d565be87548b53) (w 0x1fda476ce2d0e55 0xd8c5fe4ab79a32 0x1f44238adf8006 0x3dba572cc6f023a)) (q (w 0x3d745e589b10126 0x940d38adf132e 0x31bc08e8a1d15ca 0x69e03e80dd02b2) (w 0x2b7e637811d15bd 0x287475a802d012d 0xcec12982e70f0a 0x5e456f81e1132e)))) (q (q (q (w 0x3740ac85fb034e 0x2a4a04bcc6f00fa 0x65c4da8d5109fe 0x7844758ba9060e) (w 0x2b7e12988dc834f 0x23ac57081a71a8e 0x123a572c09703c2 0x20c663448f84a6)) (q (w 0x2b941298b8d1c7a 0x252e0c8894a95d7 0x252c4f680831ec9 0x2b941298aeb11ee) (w 0x29240eb83a695db 0x14b612980910a5a 0x2bb4296895d05a1 0x24457588f71296))) (q (q (w 0x23d2296c25315ca 0x32844688aeb81b2 0x94c29687850616 0x2b943fe452d8122) (w 0x2532296c5f70a5a 0x14b4468c115012e 0x253604b80088a5b 0x2532572c6db09c5)) (q (w 0x399a4a6c8d115d6 0x25c11b4aeb8576 0x25e468894d11e2 0x215a11bcf0f0dc5) (w 0x78e001807703c6 0x1b7a082c10511dd 0x23a426f823314a6 0x1a7c34484e68dc7))))) (q (q (q (q (w 0x18c42b88cd691a3 0x11743f6494d8c66 0x261430f4a538fc6 0x20f4270498585ae) (w 0x306060813e907b 0x1382576c8670fd9 0x1dc424d8e8f0146 0x2c163de87f70f9e)) (q (w 0xbd424d883d05b5 0x196c3b84b0d81ea 0x233c0a64b138fee 0x11542098784919f) (w 0xe4425c87009643 0x5f45e6439186a2 0x260c254861e8e03 0x2e1c31a44a98b92))) (q (q (w 0x934038822e9653 0x9547aa4b318352 0x60c6698f88966b 0x13141f08cd49687) (w 0xf860c18b43174e 0x293a262cbed09dd 0x187a5a1c2330abe 0x13125afc6a10e2a)) (q (w 0x2d960c18ee11706 0xf2a53ac30914e9 0x18a428c85790762 0x1d411783eb1ab6) (w 0x2c94103812a8a33 0x376c7c14b7194be 0x13f25bec7bd0f66 0x25fc56989c91432)))) (q (q (q (w 0x2dfe46985730c9e 0x3e0c15d88f90f91 0x23e4404478f8f1e 0x264431785c70f1e) (w 0x9244b08207059a 0x6440ca825b04b2 0x12c425e84930ae6 0x234c2b9874915aa)) (q (w 0x179a3c7c78516fe 0x81c2f34ad59f66 0x18cc4bf84188bcf 0x2dc42b9864f0f1e) (w 0x137c3a6478f8ae6 0x2dfe40b801896e3 0x15cc46985330b3e 0x16843098018970f))) (q (q (w 0x18cc58f82070c27 0x26225c3c573170e 0x179e3c78b870bce 0x74c15d82150661) (w 0xb5c34886a70e82 0x16420e9c26f0c96 0x5747b882cd1ade 0x16841018bac9717)) (q (w 0x26242f382070ae6 0x18125c8c78f170e 0x4ac15d8b1f0b8e 0x74c47c870d1012) (w 0x149418982ef1722 0x262410385730b42 0x1d020e9c78f170e 0x1f242c28b91975a)))))) (q (q (q (q (q (w 0x168410189c503a6 0x262410385730bce 0x288a0e9c78f170e 0xf9c2fb85c71a2e) (w 0x4ac47c8b1f1716 0x1ef43d68ddb0f6e 0xbbc4e282a103a6 0x81c10183230626)) (q (w 0x2e1c4c485e70832 0x262420c8f0b0f1e 0x285a095c78f170e 0x74e273868f0d86) (w 0x96e2b9825b0c51 0xb322f3c3231311 0x3dc40ae891504b6 0x26e23c7c15d0bce))) (q (q (w 0x385a4dcc1950626 0x5c41a9897f1392 0x33124e2c62f0ba6 0x285e1a9897f1392) (w 0x25fc4e485870e65 0x174c50b89c506a6 0x1d043c785730c5e 0x18cc26582590492)) (q (w 0xb342b98df70ae6 0x96612d815d122a 0x13cc5bc84c306a5 0x18bc2e9825907e2) (w 0x57409585730c66 0xfc42d142598f1e 0x5bc2b985fd04b7 0x964191831d040e)))) (q (q (q (w 0x241c5bd416f8f1e 0x174212cc15d1b62 0x5bc12c816f0056 0x17644bf8b2882df) (w 0xc8c00c85730c6a 0x9644b3813c84b3 0x316c6ac42598ae6 0xc7612c85e6859b)) (q (w 0x2722166c2590599 0x29f41668fb712fe 0xb362b98323063a 0x25fc2c3882d0f8d) (w 0x161c40045d99202 0x1d0448085d90bcf 0xb341c5824912c2 0x9640b78191032a))) (q (q (w 0xc7431785c714fa 0x6160c285730646 0x1de212cc02b1901 0x1ec43d987af0756) (w 0x962166c7490ebe 0x7646c542598542 0x6440eb879083b3 0x355c1628740863b)) (q (w 0xb163da8c5d0626 0x92464d831d1ab9 0xa8416285870e82 0x2cbc00c42c589fe) (w 0x2fcc00cc6130b46 0x15cc2c387410492 0x8cc00c88008757 0x1a7c37783350576))))) (q (q (q (q (w 0x1f1c17a89bd0d26 0x15cc1d58e9f0ed2 0x4ac12c818502de 0x199c3054019858a) (w 0xeae2cc87c2858b 0x124c5a484e10f65 0x1b6c30285c70c5a 0xccc35186a51052)) (q (w 0x14943de8ddb0f5a 0x3e343f145998b42 0x1b6c4de84e10bb3 0x184e34f86a50d26) (w 0x1d8427080f51b79 0x184c199860b0f86 0x18d607a87ec8c27 0x26f41d5892f0576))) (q (q (w 0x199c27086df0c96 0x124c5a482a10c26 0x81c20c83d30b32 0x17ac4dc898905de) (w 0x96400c812b030a 0x184e150857302de 0x1e3e302882b0665 0x17ac4c483e70831)) (q (w 0x37e43f147918032 0x1c2434b87ed0f86 0x87457647af937a 0x1a4c38f82d71c0a) (w 0x1d04717869f0d12 0x1ebc6d583ab11ba 0x1e442fb86290e92 0x9bc3098b1f0b8e)))) (q (q (q (w 0x16841e985250b32 0xbbc10382030832 0x642f589891372 0x5bc09585730542) (w 0x1e3a00cc259030a 0x18d43b8416f8576 0x166600c8ad484b3 0x2dfc2b984191649)) (q (w 0x106600c859914be 0x133c76c824911f5 0x18cc095862f0866 0x6142b98419040e) (w 0x22ca20cc6d1030b 0xfc40c284191a1a 0x640c285730bfa 0x18cc103825a8833))) (q (q (w 0x6142b985fd0832 0x94c1c540198032 0x96e296801e830b 0x10661528d830545) (w 0x14b663588931951 0x3b522b9ce550f01 0x3b1c0ae8f9b063e 0x1d7c76087708b33)) (q (w 0x242c3a546138eca 0x2dec22b86130e8a 0x28e40ae83f31dba 0x3e6c0488743016a) (w 0x50c77f801f0e92 0x3e6c25884931166 0x50c7cd84650286 0x1d042cc8e5887e7)))))))) (q (q (q (q (q (q (q (w 0x131c763831f1de6 0x221f9c14307e6 0x3d9c5a586139a46 0x1d3c3a0875106ba) (w 0x1d4c2bf85810afa 0x65c14d8d608c6b 0x71c31a891504a6 0xd4c18f8a4b068a)) (q (w 0xfcc0ae873f0ba2 0xa6e26584c9098e 0x39d404a804102ad 0xe0c1f7815d00e6) (w 0x370c2e88eff13fe 0x12fc26187471166 0x18d2020c29b0ba2 0x1cfc0ae88b31ee2))) (q (q (w 0x192c5ac409587e6 0x2e5407a86cf1812 0xf94014438387fe 0x12e46048319032e) (w 0xe0c3a584b511a6 0x19c3a4801f0e8a 0x124c0ae8d650e7a 0x2542b980910e86)) (q (w 0xa602083f30536 0xa4020c16d0e99 0x2da2014c29b012a 0x52a04ac3ff121a) (w 0x255471d429b918e 0x1bd47e64383982e 0xfce08c887087df 0x12e63dc8e8f0ed9)))) (q (q (q (w 0x1d0c5b4826f14c9 0x6bc11844bf88ae 0x1b6c5b844c380fa 0x8ee11d87528ae7) (w 0x1fda31ac4930d81 0x8a442246f59bfe 0x244cc811517c2 0x17e40d481af07e6)) (q (w 0x1e3c04188468f1f 0x1ebe15d83328f23 0x474475836517f9 0x11146d486c4905b) (w 0x2ff43f6835507fe 0x21c6416815b018a 0x3cc25a83df0315 0x55c0ad80b311c6))) (q (q (w 0x16740e5884087bf 0x72e61083650a46 0x21c41efc31507bd 0x56c0ab815d199a) (w 0x17ac1f987cf105a 0xf7c42244b590fa 0xf143e543df822a 0x1ebc4c7857d1892)) (q (w 0xd5478b86c50d4e 0x57406283df17fa 0x3d9c0ad82ef061e 0x21f425a8115108a) (w 0x8c411782330396 0x1e3c3c885010106 0x1d241f985eb0e86 0xf7e00f87410bf2))))) (q (q (q (q (w 0x1b1435387af0e8d 0x12d65fe83551e2e 0x1a8438a89830eb1 0x1d1c47184930666) (w 0xbbc0ae80c5096a 0x21147b3815b179a 0xfcc3a18083022a 0x32440d781ca896b)) (q (w 0x17ac28084b50012 0x351a1f9c5f907e6 0x130c6a4851d1f62 0x17e404181e1108e) (w 0xfcc2f58756896b 0x23c21f9c749096a 0x17ac42044b59836 0x92c12981e11a12))) (q (q (w 0x30845108365035e 0x2f04117424b9922 0x3d9c42283050676 0x92c00481150106) (w 0xf7c2fc83f3096a 0x1f421efc7410497 0x3d621f9ce9113c2 0x3e143d744b5893a)) (q (w 0x1e463448c168f1f 0x32416c4b31961 0x11742c648418fba 0xc241a248458576) (w 0x20d603c883490e3 0x224e2f489d70829 0x231e22088cb0c11 0x355a465c0ff1e6d)))) (q (q (q (w 0x232c41148e394aa 0x262c3ee8d589047 0x2cc07082930036 0x30dc27640e18bf6) (w 0x23c620a85e89197 0x17e42fd80e10166 0x24060b487ca81c3 0x2cc070844f1a61)) (q (w 0x1f663ec881281c3 0xfce1f98e910f59 0x241e3f4857f0fc9 0x242e3988e0b09c1) (w 0x38622880e101c5 0x1d3a071c05d169d 0x25fc4b8490d8bee 0x100445d88ca922b))) (q (q (w 0x18b41418e089197 0x383c4ba869d13d2 0x39460d8ce10042 0x13bc0be8177029e) (w 0x109421483e707d2 0x38404188bb084e 0x18b60598451082a 0x1af4153850d0889)) (q (w 0x25e434f8e9f0d12 0x1c044998faf0666 0xc942a783f30e86 0x27a40e881e11f66) (w 0x383c11889450466 0x39460d80210046 0x13bc0ae817d02ee 0x18b420184050e92)))))) (q (q (q (q (q (w 0x2cc1fd80c50106 0x109421483e707d2 0x78645d842701c2 0x7841f38fb31035) (w 0x100e23f874a864b 0x3742278a5507a1 0xc940598ce1082a 0x1e54070814f02a6)) (q (w 0x2d2a0f0c1e107ce 0x7842774325889e 0x78645d8425084e 0x113c2798153079d) (w 0x111e0f080e1088e 0x78422389711425 0x109c20885e883c3 0x78406f80b309da))) (q (q (w 0x221c1e5444781c2 0x10447d9844b11fa 0x2cc2238bbd084a 0x3840f080df01b6) (w 0x38406f87488797 0x17a46708414888f 0x7640d68f3a8897 0x112c3fe41ad845e)) (q (w 0x13bc0a9814f0bf2 0x22ec1f38425084e 0x2cc0f080df0796 0x6b446e415381c2) (w 0xe541ba41ad8106 0x3c9435741d9881e 0x6b40ec834f06a2 0x3dac449801502ae)))) (q (q (q (w 0x54c05980830012 0x6b607080df01b6 0x3b320f0cf990fc5 0x6b43ca43cb82a6) (w 0x138c17a87b28897 0x1af435386d50476 0x33047cb843f0d8a 0x1cf41e883550a9e)) (q (w 0x112c6708397082a 0x1d0422383fb018a 0x37c44983d3035a 0x54c0b985d10166) (w 0xf2a0b9c0e10122 0x153c660843f1456 0xf4c22383fb018a 0xd5404881530ba2))) (q (q (w 0x12c5a584150cea 0x53c08d8f6d009a 0x2cc07080df02e6 0x103c08d81d8829f) (w 0x54c059814f1272 0x3820a7c0e101be 0x1e40a7417392de 0x10fa0a7c0e102e6)) (q (w 0x1e5211dc4e311aa 0x53c0d680e1151e 0x2e4a0a7c0e112de 0x18520d6ccd1164e) (w 0x138c1e5ccc30bd6 0x23c221fc17107a6 0x1b6c21f844b9452 0x10ac639443f8d4a))))) (q (q (q (q (w 0x103c62b81570086 0x1e45148a3d079a 0x17a4470841489e7 0xbbc279897f084e) (w 0x5c411c843f066a 0x1c8221fc091010e 0x37c059844b07d6 0x112e0708173029e)) (q (w 0xe5417284150a9d 0x8ea279c3d10bf2 0x13cc1aa83671dda 0x7641a786af07a6) (w 0x5c421f8741002a 0x36c0a983fb018a 0x5cc03c814f088e 0x112c05980e101be))) (q (q (w 0x54c3a680910e8e 0x36e2408c56802b 0x28aa06fc1530e99 0x330c4b8844107a6) (w 0xfec062874901ca 0x53e00a81530166 0x1d2c24d813f0e79 0x1b5419984e105de)) (q (w 0x238c50141718d3e 0x13c0b88689054e 0x10041cd804d0086 0xf741e1842b084e) (w 0x17dc42183d312fe 0x113c06e80b3018a 0x4fa021c0e1029e 0x65c0d68bf9061a)))) (q (q (q (w 0x36344d088851e06 0x17ac2438d570e82 0x24541d6842b0736 0x36c010807f0046) (w 0x10c22880e51836 0x540a980e10166 0x10e00a874301be 0x185c2ce8e0f1c81)) (q (w 0x25c421284290bd6 0x2cc0728021122a 0xacc5e68451002a 0x10e3a380150086) (w 0x13e20a854f029d 0x36e1c980df0166 0x10c1cb89570086 0x17ac0a7404381c2))) (q (q (w 0x10c3fe845101be 0xd441c6840e8087 0x10c1c9804e82e3 0x10e05980df08a2) (w 0x13e0a9814f0e99 0x1d0402785eb1aad 0x55c010815317f2 0x2cc00a80e500fe)) (q (w 0x24e41e740df81c2 0x38403f815301be 0x2cc00a80e50046 0x10442a7804e81bf) (w 0x36bc0ab817901be 0x1fc06d839b090e 0x2cc0728c1b02e2 0x11440708043002a))))))) (q (q (q (q (q (q (w 0x13e41a83d08087 0x54011844f1425 0x36c059804e81b7 0x330a021c0e10086) (w 0x38406e81530a9e 0x55c0748402809f 0x13c22086bf1212 0x1fc0ae83fb018a)) (q (w 0x37420a80430e92 0x13e1c380b301c2 0xf44027848702ad 0x38456b807f0046) (w 0x306a027c04302ba 0x10c0ae8015064a 0x33fa00ac0e1009e 0x17243ec404380f2))) (q (q (w 0x168a027c6050c12 0x4fc19e83b9077e 0x15a44a740b38276 0xefc56640db925a) (w 0x36c19e82090282 0xb4418b8299111a 0x1e1442485f7069a 0x37e2f68091127a)) (q (w 0x97c4a585690d8d 0x1e1442480df039a 0xc6c06d40df8bda 0x17dc30a40db8682) (w 0x17b42fb80db1e0e 0x25240e28d5881b7 0x97c1a083090b26 0x212406f80db0322)))) (q (q (q (w 0x17dc2f68785143a 0x169c33d8b4481b7 0xd342f98a670056 0x37e1ee809106a2) (w 0x3861ee83b11df5 0x3841e485150ae9 0x37e1ee80df0e16 0x3ecc2a780d516a1)) (q (w 0x37c06ac3dd069a 0x38618f8e1281bf 0x4ee5a6850f1501 0xea06fcc9f01bd) (w 0x1d3447c87e71c7e 0x4fe66187491d8a 0x4fc0ba8fe51a09 0x3841a8865f0766))) (q (q (w 0x327c06f8317111a 0x3ecc50085eb0a06 0x54e05f8008829f 0x53c1b2813f0086) (w 0x37c18b888d01c2 0x28042f58503193e 0x226c673413f9f66 0x32442d185170166)) (q (w 0x23dc12989ed0532 0x3842f583dd027e 0x2ce64f80df062e 0x17cc16488f71ab1) (w 0x37c18b809101aa 0x2ce06d80b3193e 0xed456684bb1541 0x197a06ac3bb069a))))) (q (q (q (q (w 0xebc1a880d50a2a 0x3561dd83b50b3e 0x15544d1850f13d5 0xed41d7859f01aa) (w 0x2ce1a680b30776 0x2ce05981831409 0x2e64477836101c9 0x8bc0f68b81000e)) (q (w 0x6d206ac08311ba 0x2440158c7f0d02 0xd14185848e81b7 0x15fc3c140df84a6) (w 0x17dc00f40e18f0e 0x53e16a8a7a827f 0x1ebc11982ef0715 0x5ba0b8c2bb066e))) (q (q (w 0x1494177813d1b66 0x159c2d0838b1dd6 0x15740748fe682e7 0x7661c98b23035b) (w 0x8ee25885c10915 0x1ae216ac09d134d 0x93c11743258daa 0xd8614a84ec867b)) (q (w 0x36021d9c2f51895 0x6a419e43b5861a 0xee65528146867b 0x29441c98eb71b25) (w 0x31ac663892c8777 0x100e1c9844c877f 0x103e2468bc70245 0x1d044238f130369)))) (q (q (q (w 0xd4c20089a68823 0x10562ac82828803 0x70c212c0ff0e95 0x6460c881da8853) (w 0x1d020edccbd028d 0x9343a0442b9bea 0x1f84440861c849b 0x12542e7443f8932)) (q (w 0x17dc3a44447892e 0x113608486708897 0x351c7cf807d034d 0x25c3a041a784b6) (w 0xf5e25383d6889f 0x16d2228c24f0b49 0x163c534805d01d2 0xa9446681468903))) (q (q (w 0xc440ee8942890f 0x29ec41d86068623 0x12561d1863e891f 0x125e6708fdf1431) (w 0xeca25dc0cf1b2d 0x1bba279ce471146 0x207c2c7450d91a2 0xb3c2e245598f5e)) (q (w 0x169e37b8c108aeb 0x137c3f08289088d 0xdac41486d50c0e 0x20c45238663103a) (w 0x17060688a691466 0x1e9c3e58fa302d2 0xdc422345cf901a 0x182426f87e10512)))))) (q (q (q (q (q (w 0x207441486d50c0e 0x51c41884870cc6 0x111e0a18f9a8513 0x21ba0e7c143039d) (w 0x17b423544878122 0x8260ca820888d7 0x36c2055c1950155 0x654188406b80d6)) (q (w 0x18b662f8c188623 0x92a31fc6d30b69 0x17ec51f4097812e 0x92e2f48395000e) (w 0x92c2fd85f91ed9 0xc02588568497 0x92c03d839513ba 0x197e03d839506ea))) (q (q (w 0x2eec29089ad06e9 0xc03d865f0c72 0x3c24534407b872a 0x3e1c3c5465f81a2) (w 0x15f43b546759f42 0x1abe03d88fa8cf7 0x1e9a363c4b31471 0x16a369c7a30afe)) (q (w 0x16c6ab47958b7a 0xe5420485f709fe 0x356202dc07b0e82 0x1c51f8fb300f6) (w 0x12443ca839500b6 0xe5402d8007147e 0x163c1e9868c80b7 0x2cb46884409892e)))) (q (q (q (w 0x16c022804b072a 0x1a3613882a8892f 0x1ec3a084971aad 0x46c0888f9a892f) (w 0xfa451c479580b6 0xf3408d81110f2a 0x1e561ca805b008a 0x1f2e02d811b0e7d)) (q (w 0x25f240fcfb3092d 0x1d9c3d987f904de 0x20fc543849315ce 0x34432f83fb134e) (w 0x2064090811101d2 0xf341e983d106aa 0x1d2440f87cb0f2a 0x12c2ad8b6313ba))) (q (q (w 0x16c02283950d5e 0x16043d34497892e 0x20663a0817f0f97 0x2bec3d58f0b0f95) (w 0x1d743cc88190f42 0x1abc2ad855f092e 0x4841e683d30f2a 0x16c0258111008a)) (q (w 0xe54125807b0e82 0x1d0473d8d5680b7 0x16c6e3800880f7 0x15a44878b028223) (w 0x16ac152424b87ba 0x299a152c2bb0c0e 0x1b4774439597e2 0xd7c2a889ea80db))))) (q (q (q (q (w 0x17e411883e702fe 0x6ac0408eb10bde 0x125e4318fd48463 0xe616b803905b1) (w 0xb7216ccdb90669 0x198441186950a96 0xbec0fe86228a97 0x11041de84de8ab7)) (q (w 0x1a7c35286bd0db6 0x24e405580c2877b 0x24410482d10056 0x82a055c1c7063e) (w 0x3b440158b251852 0x30e52581c7063e 0x2403e854d1829 0x235c02c81370906))) (q (q (w 0x166c73b869d026f 0x175414c82911be2 0x30c706893d017e 0x71c05584cb0052) (w 0x57418f8a4b068a 0x3bc40488e6102da 0x73416840ab89b2 0x94c1a389fb0b4a)) (q (w 0x17440ae89fa8187 0x73666d8008838f 0x1d2c17783ef0e89 0x21c43ab8c330eb2) (w 0x32340508fdb068a 0x65c0aa8fb304be 0x2fc08189130e92 0x243a9874f1fd6)))) (q (q (q (w 0x57446b80910e86 0x1d443a085870b02 0x17ac660420b91f2 0x3ecc0748c33012a) (w 0x1d2c06280ab0e92 0x25c406e874f02ae 0x82c03f8a45130e 0x13640ae87410b0e)) (q (w 0x15fc691874e8157 0x28246c682530ea6 0x56400481070042 0x2ac0418f67110a) (w 0x1364762815d11ae 0x13642e880ab82da 0xa4648087868417 0xb463d681690ef1))) (q (q (w 0xfbe3c681690fa1 0x3d62265cf670c25 0x16ba309c2db1142 0x264c16e45058a0a) (w 0xbbc4bc46af90ce 0x26f443987ae8f2b 0xacc0cc82a28f97 0xbbc0e883410456)) (q (w 0x1a3c34c89bd05ba 0x2b143df422b84de 0x253240cc4930932 0x1eb240fc321027a) (w 0x1c1241ac7c301fe 0x1d0241dc40b021a 0x3b440cb48439ec2 0x9444988338908f))))))))) (q (q (q (q (q (q (q (q (w 0x95a424cec502ba 0x3afa12bc091127a 0x1d6407f826f0932 0xbbc184831f0e8a) (w 0x21bc0ae834490df 0x1d2c39f87570f0a 0x97404887431172 0x39540348257032e)) (q (w 0x71a12bc4d91d8a 0x3b142c0874104a2 0x1d4a0e3c4d904ae 0x21bc76281c7111a) (w 0x2443a18e550e7e 0x1d2c03487570f0a 0x5b2034c4d91172 0x3832033c4d900ce))) (q (q (w 0x2aa0e3ca4b1e66 0x574034806718da 0x1a6232874c80cf 0x2cfc12f88b10a71) (w 0x37042338469085a 0x2ae1f3888315e6 0x1a212bc3091a71 0x37642d7406780ce)) (q (w 0x115c303425d857a 0x1cec0b3878c857b 0x11942e841678ff2 0x2f3c3f8406780ce) (w 0xb4616887b288cf 0x1d021f7c3ef0ff1 0x1d43a044698ede 0x1cee6be87408a73)))) (q (q (q (w 0x29623b7c2550e81 0x150c16d48718dd6 0x21ce7b387408a87 0x2206041801502b1) (w 0x136c1e783551c3d 0xdac27144db87a6 0x128c6bf8ca50886 0x163c00782a8910f)) (q (w 0x2236068881d0d12 0x224e31882ef0f5d 0x20cc36f85c70d4e 0x9bc15448a189c6) (w 0x1fbc14687e29163 0x1d0245cc7650f86 0x75c3a04307860e 0x2336630874083af))) (q (q (w 0x142e32f850b0c1d 0x2a6a468cb690fd9 0xbdc5b648d587a6 0x23be7f187e091c3) (w 0x1822478c233066d 0x3fc14448fd9052 0x120624087408513 0x1cfa392c7250e81)) (q (w 0x16d43a045cf8b9e 0xec5588b6a8b6b 0x1af424c83ff0b92 0x24063f086d50e3e) (w 0x191c46282a50881 0xf4c57242a59052 0x276c3a0490f8d4a 0x1ec470e87be9227))))) (q (q (q (q (w 0x24be0cc82a6925b 0x24c63bb8e630f31 0x91604882450321 0x1f8a49ecc850e81) (w 0xcbc0dd482f905e 0xcbe0748a348377 0xec48084931af5 0x252e22e853f0f3e)) (q (w 0x234646282a511a1 0x3b223e0c8c50f82 0xfa4aac7db08ba 0x3441ff80ff11be) (w 0x1d243ce8a5308b6 0x252e4a587a892c3 0x1a8c6db81710fdd 0x398c3e087ed0f86))) (q (q (w 0x1fa24c9c74901a2 0x42c1da4999908a 0x22c606888b0876b 0x3d7a4d0c45d1201) (w 0x11743ec878b01a2 0x3a943ed49ad8f3a 0x16343c349b988ba 0x1e1e3bd878b1f42)) (q (w 0x1e924e2c0d11cc5 0x33bc7da80d10b06 0x926124831c93af 0x1c2218ecba709e9) (w 0xb343de44f58b92 0x19ec3b642cd8f32 0x170615d85c08cf7 0x1c26407857d1015)))) (q (q (q (w 0x19d20c8c2470321 0x1e043bd82f50936 0x17541908ca8848f 0x276e57c8f7a8bab) (w 0xcd4199824111d9 0x277678f858e91db 0x9924f0c2f50f95 0x32a456388c30326)) (q (w 0x230e2b389890716 0xc8c19a8f49032d 0xc8646182ef0642 0x26f2191c5e5135d) (w 0x1f3c3d4881305ee 0x27fe7f68196935f 0x99a500c2f70f95 0x3702501c74304de))) (q (q (w 0x1a9c19a4a0584aa 0x16b411986fd1427 0xc8c2e382ef0142 0x124c634899d0c66) (w 0x1eb43d98d170076 0x13dc2b3853f0a06 0x85a191c74907fe 0x3fc42c847b141a)) (q (w 0x10cc41284ce88f7 0x230c65486330e46 0x18c4bc82ef05ea 0x11ec02e821b043e) (w 0x11ee07f87410ace 0xf4c4628e290791 0x3d5c51a8663070e 0x16b61ff80ff10b2)))))) (q (q (q (q (q (w 0x65c2498b110eb9 0x1e744a5803b1d1e 0x13e4307826f0f42 0x84c78885890ce6) (w 0xffc29f858b0a06 0x1f3c22e89928b13 0x162423d879b0f8a 0x32ea23dc3ff0bee)) (q (w 0xf9c4fe89c9168e 0x17dc3a4874508f6 0x152a23dc5f90ace 0x2024426826f01a2) (w 0x3fc3fb87cf0f52 0xaec6ee454b87fe 0x16263ce845d04de 0x63a339ccfb079d))) (q (q (w 0x190411f80ef05e6 0x17c35380ef8c6e 0xfac5aa87270dbe 0x16b402e867307a6) (w 0x398c3d080c9019e 0x3fc0a18589138a 0x11744e2418f87fe 0x63c3cd87c5047f)) (q (w 0x27143a142f38a96 0xbcc1f3836108ae 0x11ec3a285f70e92 0x345c73242f38bf2) (w 0x112a23dc7490f66 0x26bc34c86491096 0x1d1a2a5c0ff0f52 0x152c3a187591402)))) (q (q (q (w 0xbcc2fc874501fe 0x152e64e88aa85e7 0x1eaa179c2f31f65 0x204c3ec87f90b82) (w 0xbce179874a8b5b 0x1494584882b0c05 0x17242d1859f0466 0x2c2451686028b83)) (q (w 0x1c7438c86a71052 0xbdc2e0855f0c3e 0x3dc42cc45c18b92 0x1666179814302ba) (w 0xfbc41782f709e9 0x1d240a182d116de 0x3b020b4c16900ce 0x13c43ab87450926))) (q (q (w 0x1d240ae859902d2 0x3f241f5874b00ce 0x5a617985f90e86 0xf2402e83551e51) (w 0x1be47988387079a 0x5a441a87ad0f9e 0x3f241f5874b07fe 0x1d242fc874301a2)) (q (w 0x14620b4c2f300ce 0xfac03a825500ae 0x5a60b48fb280af 0x17dc68b42d18ea6) (w 0xfbe22e844a85e7 0x131c27ac18108e9 0x376c2c687b28b33 0x258237cc2f30f7a))))) (q (q (q (q (w 0xffc4e2860f1bae 0x1ea413787f70e92 0x20ae422844a8e47 0x16244e2858d0f41) (w 0x1d5c71085f70e92 0x50c16886f901fe 0x20ac3cf45898bf2 0x16243f687e90fc6)) (q (w 0x99a2c4c5f902d2 0x1ea407f826f179a 0x117c55d42678f7a 0x3f407c8445002e) (w 0x29a40688d63185a 0x1af42fb874907fe 0xcdc34f881d0d12 0x13d2120c5030482))) (q (q (w 0x197c5b981cf0926 0xd543a483ff01a2 0x32e41e785f7070e 0x90439483e900ea) (w 0x1e646ed85810e82 0x17e42c482d104ce 0x280c5a082668483 0x16242fc824101fe)) (q (w 0x99e72882418e96 0xf3c22b835d0639 0x3f541f480750ce6 0x1d1407f85810e82) (w 0x50c1ff87531dc6 0x5843a4815d02d2 0x1d2c133824100ce 0x198430085a682d3)))) (q (q (q (w 0x1d244e2884b148e 0x3ecc0b487468483 0x99e37c87b882d3 0x190a168c8451d95) (w 0x3ec07b80cd08c6 0x28047278b6d12a6 0x1741e9832e819b 0x2a8c4d7431d8f9a)) (q (w 0x2cdc55a80e91e16 0x3442798771096e 0x1fdc2fb826f0e92 0x2f742fc87bd0f52) (w 0x2b02197c1690726 0x34415286ff0cc6 0xbcc3cc85f70e92 0x234c55a44f58726))) (q (q (w 0x3a452345899e16 0x1eac59b826f0576 0x1eaa2d3c2f707e6 0x1be622e8e150f1e) (w 0x124c46985a78b4e 0x17dc3a48b570222 0x1232415c39317ba 0x124c55a8111063a)) (q (w 0x16243a485a708ba 0x17e427a882b0bee 0xcbc0b4839317ba 0x1fe40688e4e863b) (w 0x17dc2c48749065f 0xc743d987a10cce 0x17e40b4839317ba 0x1741fd8408863b))))))) (q (q (q (q (q (q (w 0x12dc086809d0922 0x1d2406884f30ee2 0x2408884930bee 0x20341378c3d16ae) (w 0xe4c3de87a90fee 0x34415244f580b6 0x234c02e809c854b 0x1eac25e875d1e3a)) (q (w 0xa943cc87a709ba 0x3dec36f86d90cd2 0x124c2fb874908ba 0x169e5ab8ce489bb) (w 0xe4c26e87a78222 0x393c454876689bb 0x17dc3a480d11e56 0x16043a08b570222))) (q (q (w 0x1fd43d0866704de 0xc7427a84dd0f66 0x3ecc0b483930bf2 0x393c3ac431d8e8e) (w 0x13d65ee8f0c89bb 0x12342078b330fa5 0xe4c25888af0846 0x22b459d440f80b6)) (q (w 0xf9c2d347d393be 0xe4c3e98ab50222 0x151218ec169063a 0xf222a2cac50bca) (w 0xc721e4c35d07ca 0x3f221f2c1431d8e 0x1e9a2d3c15d1bc2 0x3bfc25985a70726)))) (q (q (q (w 0x5a418e83e50286 0x52425d814a863b 0x14aa1f2cba30436 0x180c1b88d790dd2) (w 0x117436f870d16aa 0x14bc11385a48977 0x101c4bf835317ce 0x22295c10d1532)) (q (w 0x169e0f6852b1442 0x16c28089cb0256 0x2b74458412b8f52 0x3ec344888d0c82) (w 0x9bc19a82d90d3e 0xe942b08f3e8bcb 0x1c7436f84e10c46 0x8f428c8738874b))) (q (q (w 0x137a0f7c23303de 0x231436a8887074a 0x184331881d0cd2 0x7bc322863d0486) (w 0xbdc06888090b16 0x1ea415a82b91026 0xb6407b85e480c3 0xbdc3d482b900c2)) (q (w 0x4ac4098e4f1026 0x1d2406884f30ee2 0x161447c826f0bee 0x1ef43fb88090f52) (w 0x5a418e85f90a06 0x26242d3875c80c3 0x16c28082ef05ea 0x6bc4ba412b9396))))) (q (q (q (q (w 0x17e45a041ef8102 0x16ac1ac423d80c2 0x12ac1a583b30d6a 0x3dec5aa83710746) (w 0x1af441486db0c12 0x1a8c35285cb0d26 0x4ac1998a230d3e 0x117430c84770a06)) (q (w 0x2d52095c5f70e92 0x1b6402e8f7b09b6 0x9bc06882a51872 0x1d2422e812b0697) (w 0x17d4449412b8bee 0x12f42958a990d3e 0x29ec3b380e90d12 0x1e841378f2d1bba))) (q (q (w 0x23e21b8c5f70286 0x8f43a883710256 0x1d142fb87491396 0x140403081690bf2) (w 0x17e4710412b863a 0x23841a587aa847b 0xcbc3d0434b88ba 0x1d24095823d0696)) (q (w 0x17e403087450bee 0x50c763831d124a 0xbe46c284a080c3 0x1a5436a89bd1ef6) (w 0x20c4330881d06d6 0x3ac7968e471466 0x14aa095c0d108ba 0x2f34247423d9396)))) (q (q (q (w 0x1d8411e87d10b92 0x17dc3a4845d0256 0x9bc47c81ef0012 0x16c2808f970f36) (w 0x1f243e787ad02d2 0x3b1c03087c5063a 0x1843e48eb90286 0xf92030cfb3063a)) (q (w 0x23a436f85cd0cd2 0xbdc22e8f7b15b6 0xcbe67887408257 0x3dc421789f71d41) (w 0x214461c43718962 0x2d43a2826f1c3e 0x1d0c22b8749179a 0xf9c4e58b8519fa))) (q (q (w 0x17e403081690962 0x1a7c39a898e874b 0x19ec344857d0302 0xaec79684e70ea6) (w 0x1d143a180d11cde 0xdc41d285f70e92 0x18418e85f902d2 0x2d426e41819f66)) (q (w 0x1843a18745179a 0x1d1c7d985f90302 0x57423a8fd48303 0x50c77f84b306e3) (w 0x1860b480610302 0x65c1ff8819113d 0x20478187491a2e 0x263464d800d0bf6)))))) (q (q (q (q (q (w 0x21dc1c987b1070e 0x5a63d987bd09fe 0x9ac119822303fd 0x17406282dd19e2) (w 0x3d5c41186a70c96 0x3fc74e83ff0d9e 0x73c371418183a2 0x2b1440f82ef0926)) (q (w 0x3c0c1af81971a42 0x1f8c529800d0102 0x17ec3a481810fda 0x159c4c68c9b1322) (w 0x13fc43b8393070e 0x126c17a8b748303 0xf0c66e8c6a83ff 0xd3c0cb89eb049e))) (q (q (w 0x326c2b389bb158a 0x4f21d2c4ff10ee 0x13fc4c883a51956 0xe940c78748874b) (w 0x1ea43cf81ff0eba 0x26440e8898d0f42 0x13fc43b8393070e 0x7fc3b8418f8302)) (q (w 0x1a7c0b882c50fda 0xb160e782dd0d26 0x11541a783c113d5 0x31424983fb1376) (w 0x1b340a38a7708fe 0xb743a486990c92 0x26440e880ff1f52 0x164c2b38b47070e)))) (q (q (q (w 0xe9613784ff10ee 0x6740d08d971639 0x219c16e82d7050e 0x93c3448693032e) (w 0x1f940b881730d3e 0x9bc16283a50fda 0xe4c3a28181031e 0x326c43b81d1070e)) (q (w 0x18427f898d1322 0x63e4f384008303 0x6040cec0610585 0x1a2434986ae8303) (w 0x6040308eae8343 0x8cc6c782e48303 0x3dcc14b42879612 0x1a84349889d0e2a))) (q (q (w 0x106a162c2f70d3e 0x372c01b836f073a 0x1c4c53b87e109c2 0x1a6434986cd0db6) (w 0x3dd41628287135e 0x1843f68dff01fe 0xa1e3de881305ee 0x1c74158864b1dc9)) (q (w 0x124c31c86230452 0x240888fdb0bf6 0x2c2415982331b1e 0xe4c02d82f7160e) (w 0x2af4311436f83a2 0x1a84349871505b6 0x3a47a243a58d3e 0x124c088848d1b32))))) (q (q (q (q (w 0x1a4c32487130c46 0xdbc3d481bb0d32 0x7441d28b071612 0xe4c2aa855d0abe) (w 0x161c17b8741050e 0x13fc40087bd1026 0x24020ddc53f00c2 0x1812143c7491a2e)) (q (w 0x138436c88291516 0x162c30e86210abe 0x1264383846308c2 0x149c1ea824286df) (w 0x20a427086050a52 0xdbc38d87190db6 0x11842c3858b0466 0x39e2121c4990e0e))) (q (q (w 0x1a8435287150db6 0x11842318243066e 0x254c38382ff0602 0x126414385fb1bb6) (w 0x90e3da85c90b16 0x346c9859b1b1d 0x20ec6cc800886df 0x343c22043a580b6)) (q (w 0x345c0688b7d0e06 0xece6ed87990e92 0xe944528aeb0ebd 0xdbc3cc83b31b32) (w 0x90c3d883930aaa 0x1ed42e485870e82 0x14fc03084ff0f7e 0x1d62121c1810376)))) (q (q (q (w 0x26843a543a58302 0xece29f85fb0e92 0x7c45cf82c10cd5 0x2a441628953006a) (w 0x3fc24c8f75112a 0x1e4201ac2f70b92 0x36dc0b7869f0a12 0x17243f2879f0576)) (q (w 0x38d401a42c585ee 0xe941d982c5006b 0x6040dd853f00c2 0x3a43e542c58486) (w 0x102c41d870507e6 0xd2c3a48d990012 0x1d221a5c05b0576 0x124c59b89db13ce))) (q (q (w 0xb6c074848d09ae 0xbdc30f871d0c96 0x7441a587ab1a66 0x15542ae855f06de) (w 0xb14354807b0726 0x18427f81bb0486 0x8cc6d641bb8302 0x1c740e8803d0cd2)) (q (w 0xbdc2e489831522 0x6ec3a6403d8e82 0x3a9c01a89068377 0x16c004403580c2) (w 0x2ffc01a8aad0776 0x60403084ff1266 0xd63a681bb0a7e 0x1d020c0c0611756)))))))) (q (q (q (q (q (q (w 0x90e6ab81bb9082 0x90c31382bb0199 0xe9417b81810b92 0x2ec03080351aba) (w 0x274a01ac061006a 0x1844fe8b470da2 0x2d427340cd806a 0x67406687588303)) (q (w 0x6761be840e819b 0x33603080cd1d5d 0xcca162c4b30221 0xdec5ec433396be) (w 0x12b44ef886d10d2 0x2ad450c855d044a 0x8961f38393196e 0x274c07f84930079))) (q (q (w 0x170411284570e96 0x1d3c2c3874107ce 0x14fc2c584ff0566 0x7f407f84a8807b) (w 0xdcc0c386eb0252 0x20a4276860507ee 0xea427786930e2a 0x1a843518493083a)) (q (w 0x254c19984570d3e 0x50c01e88e1160e 0x172429f858b09b2 0x379c2e0403d85ee) (w 0x1d5c01e87448253 0xf6066803500c2 0x12cc02e8f1d1269 0x71443481e5079e)))) (q (q (q (w 0x19a458482331d7a 0x28bc4c1871d0d4e 0xf9c3a081290926 0x1d5c3a282f71aae) (w 0x186401a8061007a 0x1d1c0308eaf019a 0xf624f8526806b 0x5ca066c97f079d)) (q (w 0x17c07741739b3e 0x3be3ee874080bf 0x3dec5aa84931a01 0x6761ed819c838b) (w 0xf9c48e86dd02fd 0x5ce2ea817283fb 0x1c14670840d1771 0x15643a4422580b6))) (q (q (w 0x4f42e9899c8697 0x93c04d8eeb12fe 0x329a127c5d5032e 0x3dea1b7c6d10bfa) (w 0x85c36a82ef196a 0x2242704217903a 0x1a8436b820d180a 0xbd424d8033017a)) (q (w 0x73c0b98e328113 0x1c9c044875c817b 0x5ce01a87848113 0x2220e7c2550c51) (w 0xaec333879f049e 0x159c0e7853f0426 0x1a9c02f87268113 0x1b7c06880c9019e))))) (q (q (q (q (w 0xf4c5aa8831146a 0x5c202fc45d1536 0x22402f87a11ace 0x17a42b380bd039e) (w 0x18462d80350e8a 0xa2202fc1730e92 0x189c4eb845d0576 0x1d2402f80bb1422)) (q (w 0x1d142f4814302e6 0x85a02fc061006a 0x1fc44ad884d01fe 0x161c2b387a30fca) (w 0x17a402f87411aae 0x17e03080350e8a 0xfc458b83810ff5 0x2262b385fd06de))) (q (q (w 0x296c024839b1a6d 0x274c5bc83a109e2 0x17c368808907ce 0x248a024c03500c2) (w 0x173a02fc84f0afe 0x1e143a489b9108a 0xd43ab81431d56 0x1d1407f80610da6)) (q (w 0x171c15e84228113 0x17c414863114fa 0x29a41dc866305de 0x1b443c2874901a2) (w 0x1b4c07f82bb0112 0x1d5c2f48049120e 0x1d6403080350e8a 0x17e07483bc8093)))) (q (q (q (w 0x16247858ad30729 0x2261c987850ace 0xd402480610586 0x21142f486d2817b) (w 0x1d240ce8eab0ea6 0x50c05e87fd0f0a 0xd402480610eae 0x1ebc0a78a68817b)) (q (w 0x1a442f487ab0576 0x71436f86a70cd2 0xfcc2ac87aa829f 0x5fc16285e900ba) (w 0x1d240a787f914c6 0x15fc1c9880f0f0a 0x12405e88030556 0x1d1401a80610eae))) (q (q (w 0x2f347128fd68093 0x17a43c2874b0286 0x2f63a28049006a 0x338202fc05f0771) (w 0x3a437f414f80ba 0x3ec16d4173828e 0x1a1434381f10002 0x5cc06480cf04ea)) (q (w 0x19a43258b090cfa 0x1e740e286df0d4e 0xb0415d82bf0cce 0x61c9853f05ee) (w 0x163c0cec0e9029d 0x1b6c0e287a114d2 0x2c1c34f86a5103a 0x17a43c287490002)))))) (q (q (q (q (q (w 0x12405e87570426 0x2082000c0350e8a 0xf8c3998b2301d2 0x4ac4ad41f187d6) (w 0x1fc40f88ab50926 0x43a085870726 0x12405e875705ee 0x603080350e8a)) (q (w 0x1d2422e89d700bd 0x189c3c28db70576 0x1d5c00080bb0486 0x12417b80610286) (w 0x601a80bd0e8a 0x124c6f48b430b3d 0x27e455a8785184a 0x1841c983e714c6))) (q (q (w 0xd405e80490e8a 0xd2c313405f8002 0x7f402e85e90f0a 0x184000805f1756) (w 0x12417b8619006a 0x1e143a440018e8a 0x15640ce8a6880bf 0x1a7c40e87850e92)) (q (w 0x3a9c2f486d31b6e 0xbdc05e80010ffa 0xd403087450092 0xd672880018e8e) (w 0x3f543a983e91409 0x15fc2c3874102ba 0x304c31140498e9e 0x12401a40bd88fa)))) (q (q (q (w 0x600080610286 0xe2a01acb9d0d65 0x2ed44c88d030402 0xaa40dc8ae28093) (w 0x18613784e701ee 0x52a095c83902e5 0x5ce0a180911c4a 0xf4c2d285171d79)) (q (w 0x5cc40e86d509c6 0x1e9469d88f904a6 0x5ce26c80910f3a 0x1adc1b483fb06b1) (w 0x2e743ae8b370e0a 0x52478e80cf01d2 0x1b5433486bd0296 0x5cc1c981c50dbe))) (q (q (w 0x1e743d487490a06 0x1b620b9c4d90122 0x2d5429282b311fa 0x80c1e985a111ee) (w 0x8b437681ed040a 0x1e9469d88f904a6 0xf5c3d5419d8122 0x48c05b875d134e)) (q (w 0x338404e83651132 0x1740ce83931316 0x2443d4879d02e6 0x13643a4805b0286) (w 0xdac00b84948247 0x110c27184df07fa 0x11c47b41738536 0x23e40b9895504a6))))) (w 0x13643a487510b0a 0x478332 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(6,1035928528602734689),(10,1728663),(12,139104395567159),(15,139102583791803),(20,139103052914721),(21,139104932995265),(22,134702389682331),(24,1085473625216540847),(25,567608602161276513951392656056229189337105),(26,25390246441298027364966406),(28,1414163272303001611),(29,2332739578539458082276755523690528),(30,2535600813684069096083428248813612),(31,27808651527870649867649046),(32,123155772473377),(33,106113543676043),(35,144821576715024845345070905506353440537726216910507843798073262094),(36,9335137998015013798062),(39,7626810007714493832351594782195768),(40,15717511525130361974661126),(42,1103511113872875695),(43,623994626214359417803192377489),(45,1794187),(47,933974),(48,421969244703354975981790823339307602886662),(50,1697181528371671154694),(51,1761313),(52,1761376),(53,1121528813467205789),(54,1085463728604979335),(55,127007552839815),(61,1035952173807517870),(68,9335137998015282503794),(71,132506251952217),(72,1581239),(74,34760011924706101771321366),(75,69822365953252905672663086),(77,1139543212648169641),(78,129207314751630),(80,9335137998015349260457),(81,874013476387037888069861900317),(83,28110587807869520008265734),(85,1085491219684401312),(89,1085486271210987677),(90,123698749366295),(93,128658297323616),(94,7708172374925484602595248007774234),(95,7121258451406152687760),(96,66498779238556251163148428),(97,74962293083605374416052384),(102,132505379848334),(106,579412160262285108082898206879),(109,616566985978696676300192800902),(111,8892384591956231446688),(112,131956831666206),(113,43222492662000807533862934),(115,14832836750),(119,1053944579668107310),(121,1139534415481421978),(130,788217356501565579),(136,129207382007942),(145,2765606861916789514858997160114991691473354783),(148,40047557459937898337490874703765004320),(149,7160232868880579611467456608198678),(150,1139540458902626459),(155,822377115524359389838322970568724917606243131840403306433822707548274),(156,544755278406032920444406988938),(157,8892393620048891617460),(158,139103053611165),(159,139103724642491),(162,240188175866838093827227697166),(167,129207314366479),(169,58337349233919202616754310),(178,86871082803233),(179,9298167906337228292129),(180,344406966280501673237011428596651416567840),(181,864778000343892001),(182,85771571437601),(183,36574286156377732552253472),(184,792358098593123057195991621664),(185,263428911966254295820106588938852823454016788674822158),(191,132506252296334),(192,93700052572913326837129247),(194,9335137998012799221935),(199,9335137989218182725834),(200,8671005642625088069777),(208,8377068488243220769338017951662106),(210,100616656707630),(211,72544220182526423689715871),(214,94909347827387610566189106),(217,467997858884264306003884032134),(219,3039519),(221,70730646787499857239875630),(224,871575679870109442291643645984),(225,3914940843157395123115444261830678),(226,106394143082156856221294624),(227,76473708666583886870077597),(229,74961924229779896350793863),(230,6161933183980342984842),(231,132506990272657),(233,539776616992758523024604848150),(234,139104932602043),(235,102815948431406),(236,777497377402035896648162828338),(237,18136064199188913963876374),(240,106394770294026686327029792),(241,8671005642625087955083),(242,74962293200720958181818536),(244,539776617324822450294512418842),(247,8634116660276319305863),(250,1013431426153185422),(251,72846525437937515333279914),(252,15032918049),(253,960756330244797690802749276192),(254,76171477306278366437712014),(255,29319808766378283138105373),(260,66498631651092862805975184),(261,9664471073),(264,9150593953747551846433),(266,6369444173129812637842476311650351),(274,1058466320700620914),(275,70126220951338424229871793),(277,1059735010793124028277760385050),(280,1058469619772547207),(282,517249968773450285720801619279105248075823),(283,37782326473739374294351901),(285,9335065931621728469106),(286,42041866001036592835398784237108879475),(287,2454456317570696583682623694700575),(288,35559303343562255727295358687598862362),(290,1058472369222705325),(291,337597330264126235231457091032810304815133),(292,8892366574258851537069),(293,132506923409594),(294,97318121644078),(295,76473450479710954547552370),(299,8670839012187721556125),(300,9150566931048664883227),(301,1139516821147607199),(302,4126059831970073725397927969633190445918314540),(304,132506654679185),(307,41210936219633273541051366341257674784),(313,17531416866987303042629638),(317,102816485367922),(319,842266599142613106),(321,819754100241612915),(322,1008893188419747873),(323,2765597333179180155368055130949331845732843552),(326,4612122915974116933661),(328,8855301933377975492641),(329,12550856839),(330,9335106470618532126928),(331,94905288935630121780789279),(333,26599578134303431016497166),(334,9335174030109896605854),(335,616564265563687257995042103411),(338,1042382087327481035551121268767),(341,138554170458236),(342,1013416029769048206),(353,1917158),(354,1058469622188318854),(355,106114953125934),(358,5030592244737567328732507689680954),(359,1103485275215413408),(360,579423642696077408315296374816),(362,9335110967620082942094),(364,284745856294081232413839851546),(367,1058472370631991435),(370,1117019163707097185),(377,9150625515231645474874),(387,106115422855214),(392,8670811987840976789619),(398,9150643533478849101855),(400,3568463638731180204319252985861559943076257824),(401,1551071085004670317703769999350660104031037385438438834208),(402,15200626076826783178769),(407,74962293209700666021363758),(409,37783211994006760236449824),(412,869291496649851040),(414,1085494515534733454),(417,8670987648569288564911),(420,1751958534264283146),(431,132504641192071),(432,9335106470618532085968),(440,1013430875323613217),(442,120410080493710),(446,129207314882764),(449,284755831075917288663650066470),(450,8486340029207381065789),(452,12765628834200420605963),(453,1139543212648005808),(456,9335110967620351402099),(458,8892366589104003563718),(460,1058470171944280203),(464,9335169526511208890573),(467,8597218666330316988586),(469,8043645193032022056987),(470,13758939278),(474,102816485187731),(476,19647258430245742634549270),(479,5132063720829846719331571307241614),(482,1085494518957334697),(484,127007150645393),(485,123159664336943),(491,309521584070576445756839034909),(492,12987016787981905428497),(493,1035951624051933389),(495,69823362131476081516896302),(496,123709488111773),(502,74962293209726507833467080),(503,127001713975385),(505,1135012671697158205),(506,1085497268072161425),(513,1139539913039601806),(514,120410819158130),(516,319901815645798034866075435696049063452686),(518,120410684416114),(520,71032878246906565814698030),(521,121510196109427),(522,9335043393282626437235),(524,767611684168065468537604784168),(527,1058448728715903022),(530,119850727104539),(532,4422043191648207389129865458606102),(533,8633913992795328397358),(534,1085495068377948360),(536,123709622460565),(539,73753367318046587032838292),(543,37783211994024354503131168),(547,123155771564063),(548,8892384605702140387536),(549,1892438),(550,1013430323420323997),(551,118210050646062),(552,1085495067505189033),(553,109413622014098),(562,1843415),(563,8486511185786645037089),(564,132502560841774),(565,136904970084569),(566,1121528814138736845),(567,16443531378),(568,136354476007638),(569,9335169526511544508630),(570,123709823385745),(573,337597330710349140059355640888732772941856),(576,708172733762614003680923615263),(577,9003029042994028437618),(579,869296994677686418),(580,544759813427198308464242081834),(587,8301926651459238215713),(602,104576695600647841765367834),(603,121510733349021),(604,4868238865723254535751849076211744),(605,71780847373202465530526658330112622624),(607,537320987417808517285672173590),(609,1040427732599824519),(610,123709554950301),(613,8671010142375417995402),(616,1135030266232520860),(617,1085497817425354950),(619,76170591763467142023053466),(627,11437499272096421175318),(629,626459019985033346628990541982),(634,8892371098751683199178),(637,129208120270962),(639,15436898419),(640,15705333875),(642,111829918476949987696984103),(643,1013397337870090382),(645,10505725098022843752266862011004689251791003705370),(646,284745856257174233466464870422),(649,72846488553457116522037415),(655,71031845175188647159521395),(662,9335151512113035149505),(666,70730646931614499184394399),(668,9731956782),(669,76171219033846935658741932),(672,126035128862779262621941786),(673,34714165490186653896648644401968018193376327450641),(674,76473450479741744094503069),(677,1053963823471001798),(679,2039922),(684,299607786041985620508739362830),(685,114859537981668596111482906),(690,9335065914029274144883),(694,8670987648570161209459),(697,1932167391618990112),(698,559612373299330689999435989106),(699,9335151511563211866284),(701,9298240006267967348906),(708,1139543212648259784),(710,36574175444400737622622240),(711,10551929453568162258958),(712,1008911880251736097),(713,132506923581645),(716,139103321694353),(724,66196584740194986375766131),(726,23021416385294900060731287759221440807959687061530),(730,1058448727105191982),(731,68312389427989571186147442),(732,1121528812326428718),(733,8264929570068720001055),(734,15235440754),(735,15235178610),(737,124808731189362),(738,1099002567986659442),(744,15033958433),(745,139104664330354),(747,134704470073458),(748,8265123215508995792923),(749,9335137998013873062076),(751,12885696545),(752,1135043461982355571),(753,1085496714558021798),(755,136354877866031),(756,1499250),(760,842271545871089778),(761,1117019165787865203),(766,1139540463198052466),(773,792349332072929274772731658272),(775,2332739577330310856679650824142879),(777,284754017687187867269845041178),(778,1884207),(786,1058442131310518414),(790,8670987630975357657242),(794,547204257560530228344279793686),(795,213856219643910),(796,1035945575596540038),(797,15235178663),(799,71031734548770148672716938),(800,222652312666118),(801,37782510950181810334679046),(802,224853617901608),(803,3449143),(804,3514655),(805,3547451),(806,37782916774058281973399612),(807,1139540462795399282),(808,3481873),(809,1139543212648366288),(810,963870387023831186),(811,2842911),(812,1053962172861079694),(813,12765583798204147130397),(814,3547421),(815,26297162157928485549760538),(819,9150593972441799458873),(820,3547423),(821,32038452888361113923944458),(822,216057524879400),(823,3187043),(824,1013430323420307610),(825,62869381905153601038860314),(826,41210611604507597074156980532410581022),(829,131957100085276),(832,76171514199766513923522731),(833,3911088087781599674378),(836,3383607),(838,11437499269896189689875),(840,3547447),(841,3383611),(842,3416379),(845,1711498158918041660),(846,130307833077937),(851,3547457),(852,1085496717980950733),(853,195168951697480),(854,222656742391880),(856,124829265238709666251997271),(860,12987016787981636984849),(861,8892389095555858817184),(862,3383639),(864,284755528881373903497283764246),(865,3514711),(867,8302030249094074728481),(868,27808651491856696322809878),(870,3514715),(872,139103657795805),(873,131956831862838),(877,3514721),(880,623996742093032377856596476104),(881,29079742750146929419105613692732178458),(886,8892267492317867663502),(887,11806208973589243494429),(888,132505983885488),(889,963870385950048399),(890,9298276029017134923869),(891,3416435),(892,41874373565388964303945757211415248928),(896,9150598470542459920441),(898,129207314825370),(899,36574286124867380446691360),(900,138554573144188),(901,1085494517749522601),(903,1035948325181456589),(904,225331384312115152915699851293),(906,3416445),(907,4888575735318684794046332956573725),(911,3383667),(913,185596095355723900170979260676282363464126104353374239),(914,96720965417101575888158752),(925,98967925956654),(938,1139540460714762354),(945,58035339135439730027274273),(951,132503030603822),(954,986399381619105906),(958,9187564042676491477209),(962,1761394),(963,5030631850959625915637973905571870),(964,1058466322378703002),(967,299610809352780439751368302624),(969,87971601793169),(970,57124143319259579859337242),(971,990912328639144095),(974,9150593984536427307062),(983,11806461178467179749408),(989,86446239720617418101612566),(992,69955653855569445169670854628402978838),(997,299616248522722925113529073690),(998,71032472414028946530689139),(1001,1040455223813562570),(1004,9298276029016866521177),(1005,9150666047630171045977),(1007,8053899350),(1008,12987070831177367224352),(1013,986391134678147211),(1017,950359589014364275),(1022,16108044518),(1023,8670983144970533838963),(1026,1135030266030686301),(1027,1917041),(1032,777502511240898437642916806682),(1034,126453434687504),(1035,14832836817),(1037,16108011694),(1038,3383583),(1039,1139543210299138205),(1041,27506087995559712257204246),(1042,129206374768782),(1043,19647110820264355939139598),(1044,3449209),(1046,1013430326775996573),(1047,8265123232001669980187),(1049,36574286124865180886564896),(1050,8043645209524696244251),(1051,846779545021571226),(1054,1418687215110324256),(1055,129207382008018),(1057,869295893890867246),(1058,36574175444400187866800160),(1059,9187347838004714791069),(1060,75263897281646634898538529),(1061,86441553801713007995387935),(1065,1966183),(1066,1035927981732978822),(1067,8486322025257252274310),(1069,1008911880251637793),(1070,76473708761182573487063239),(1071,12987471686730588627024),(1072,76171182131347190535864435),(1073,123708346867854),(1074,96768432914478),(1075,11437526296992653131814),(1076,136355079839911),(1077,11806479192865622130736),(1079,3914973042294425315473053754777631),(1080,517249969179152950480552359835987601621021),(1081,87971601735726),(1082,1013416029701980302),(1083,1139543212648317130),(1084,19647258394216945615552526),(1085,851266649557827642),(1086,842269349062525062),(1087,6936818045462168944774),(1088,116010222092447),(1089,132506252411040),(1090,96218006151322),(1092,2892097),(1093,29319845686888028321480733),(1094,124824800856404757194203143),(1095,1085491219751575712),(1096,139101174472872),(1099,309521584070549411513952895005),(1101,102814874558598),(1102,3383643),(1104,42041297796421577053251128640680681504),(1105,2580767),(1107,4543646026293627706599692049244219),(1109,1053962173532438726),(1110,123709890978001),(1111,139103322177696),(1112,93695994163116321102151711),(1113,139103322218696),(1114,9298240007366338158752),(1115,139102919434394),(1116,623989487689375270816709279792),(1117,15101231313),(1118,1445722008624758840),(1119,2629943),(1120,2810167),(1121,42041866001037801945564245713115914355),(1122,3449175),(1123,36573843362474465589395478),(1124,26599578080260235488083990),(1125,68010158000122907034435726),(1126,842268248410013742),(1127,16624574865262352122691598),(1128,8539508527287539113596986302324758),(1129,139103053766856),(1130,596758430023418982762189094944),(1131,87971601817739),(1132,102815075917963),(1133,106114953126063),(1134,96768768688287),(1135,1747449987975569480),(1136,309521584070535900715809177632),(1137,1035939524524425263),(1138,788217906391629963),(1139,106113543618705),(1141,102815008776326),(1142,6490985149463174689204974150713376),(1143,309514329630174497402702463008),(1144,1441249191900151840),(1145,9335137998013403193519),(1146,96217939001494),(1147,1085473625686343855),(1148,1425515),(1149,1917102),(1151,842273747645841542),(1153,8486322022506594091054),(1154,986375739971551366),(1155,131956832157786),(1156,3416411),(1157,871585958248666644077842006032),(1158,1761382),(1159,1445770385861312544),(1160,1013422627845570719),(1161,96722736381093845670412320),(1162,132505379463303),(1163,9335169523209788039283),(1164,131957100101662),(1165,9335106458522226229425),(1167,8486484121853924925523),(1168,1134992872366907451),(1170,1966314),(1171,8265123215508995563547),(1172,128658297061440),(1173,102816149790859),(1174,41875103893066900871162440650368221206),(1175,1396207697464320022),(1176,30908242691770971038228546022875070486),(1177,131956831895610),(1178,128658296766492),(1179,111063963394207),(1180,1080987070167130256),(1181,127007552815239),(1182,1058470170803527726),(1183,11806208971939372072977),(1184,1085497268139286727),(1185,6936818044912748806259),(1186,1053962172860842122),(1187,3039553),(1188,9298244509318241452204),(1190,9335137989766931775669),(1191,623996742093032377854448730280),(1192,6936818045460759527558),(1193,37783211921949166198521888),(1195,118208171532426),(1196,86745666869564125003120662),(1198,102816753819802),(1199,120409073868934),(1201,8633918497494601515146),(1202,71031291804385585078034547),(1203,136905372827849),(1204,1085495067169652879),(1205,9298275992726473170974),(1206,10671480878),(1207,100615985488010),(1208,13959880839),(1209,13651153631026661179442),(1210,8633913992245169733770),(1211,136343804387383),(1213,76171218835662161023672476),(1214,37781108803955435071840278),(1215,16174973137),(1216,1135036313412231322),(1217,14020088512500852293692),(1218,37783211994004011390222378),(1219,87971601760391),(1221,129207314727054),(1222,626472622171607639805522198643),(1224,1139543212648317098),(1226,111062486999175),(1227,1058448728581857422),(1228,4868318083307114444611828096360480),(1229,8458391268877788209022059355234330),(1230,1139544862318485724),(1231,7084369466306188484638),(1232,309521584070616983103435628576),(1233,2040035),(1234,74962403881174953736159346),(1236,986406529451647123),(1237,990912328639144083),(1238,23021416385294900060815467984345680526790976036896),(1240,130303873360014),(1241,103915594293390),(1242,842272098110136459),(1243,8486322025257252348046),(1246,11585073225236054728730),(1247,626472622134709627167352127603),(1248,1414224295265525810),(1249,1013430327044579443),(1250,284753715345052498620269723679),(1251,8633913987295756763182),(1252,1085497268072218825),(1254,1013416029702013078),(1255,74959267578856266007511130),(1256,123709756735648),(1257,132506252443864),(1258,1040455769877454919),(1260,91819892490375),(1262,26296202859673312393682958),(1263,123709890977992),(1264,299616248522718419313334919194),(1265,9150598488137800417440),(1266,114362766712991),(1268,1080969475833340048),(1270,76171477306278366571667631),(1271,1139534414742806685),(1272,136904298930380),(1273,121510599196814),(1274,1058442130840871051),(1276,132506252296390),(1277,106115020226720),(1278,9335169526510873321587),(1279,5030634339836985275918524013617245),(1280,309521584070432314625576140826),(1283,1117016417008984224),(1284,96768768532615),(1285,9298172442926029996188),(1287,139104060383445),(1288,128658297274458),(1289,1950094376806252576),(1290,101716906573991),(1292,129207314809030),(1293,6899902032168378056819),(1294,1859799),(1295,16926990841650492131688462),(1296,127005338452103),(1297,36574286084320138514333728),(1298,1135037413930541228),(1299,9334894774494520754291),(1303,9298244509318241820880),(1304,134702725243050),(1307,10551803340134145040406),(1308,86871888756769),(1309,12765709902292852490266),(1310,13959913611),(1311,8080637785666051260531),(1312,1085468127255675049),(1313,139103993348301),(1316,136902151184556),(1317,1139516820946149533),(1318,8670987639222433071242),(1319,37782916774043986778521632),(1320,9298240006267967594700),(1321,9150593986729276547159),(1323,15975443353523779272733),(1326,96218677297298),(1328,128106058031264),(1329,1085496717913841799),(1332,10551929453568162258970),(1333,130307229155533),(1334,1035945575999668299),(1335,9334894770645156020338),(1336,1058472370632261837),(1337,1121528812595151024),(1338,7121285473553672781938),(1340,1058466323049701515),(1341,11437373169657520209951),(1342,1139527816330846322),(1343,869297544567799922),(1345,5132063720829809704225343093735539),(1346,123709354016928),(1348,869297544366383261),(1350,98416425255046),(1351,129206576210059),(1353,71031291772857637833588850),(1354,3911169165215450349574),(1355,1139540460647653546),(1357,596758433233301074223644999712),(1358,981886983818403975),(1359,581898015011903361951812608114),(1360,70730646945145091893362888),(1363,72846267097936696846835846),(1364,1139544860908806301),(1365,309521584070549411513952870417),(1367,981871590655615111),(1369,1058466322378612893),(1370,129207382008016),(1371,9150593986731289845789),(1372,103916265373864),(1375,9335137998015013806255),(1377,12765709898993713274909),(1378,1139543212648267957),(1380,626470506329994821430339289232),(1381,8892389116998886039767),(1383,1085473625686147217),(1384,111838699131638170830815282),(1385,132506990485703),(1388,990912328974688403),(1391,1085473624813813919),(1392,1139516821147566234),(1395,29319845686869884500394006),(1396,1072109273214080734491128037431),(1397,309521584070553915114050027549),(1399,1085491220020101280),(1400,1058452027854921882),(1401,1085491220020125856),(1402,9298244509318174605513),(1403,9335137998014946812064),(1406,9335137998013805895825),(1407,1139544862318362829),(1408,67706967170390784734363792),(1409,1085496716571394186),(1410,41210611604508805926315721856813498400),(1411,11806479192865622130720),(1412,11806479192865622065184),(1413,1139539913106481325),(1414,240187873635531824351873859613),(1415,129205167022126),(1417,856729468851143229779579912251),(1418,1581110),(1420,11585253399457786454071),(1421,842273747646120104),(1424,8154433776309922652310),(1427,87421711761553),(1429,1035947225669828810),(1432,1040427732532715665),(1433,134705946779861),(1434,9187564030580252598417),(1435,986399382491603098),(1436,1013430327245988043),(1438,1008927827197239452),(1441,71635385522569407101362208),(1442,9298244509318241714379),(1443,1139543212648243404),(1445,108862389870731),(1446,1085497268072095913),(1449,262470794490314688281878716443),(1450,12987052816778589241376),(1451,127007150432391),(1453,1747454385418018892),(1454,34760233285634986286137366),(1456,29319808829438021958082586),(1458,136904298733725),(1459,114362699333767),(1460,12618090910408166268950),(1467,74962034905763282190729376),(1473,136904298930385),(1474,1139543211977171160),(1476,1103488024195801248),(1478,106115557187752),(1479,1058469622054576331),(1480,1049465718582886446),(1481,111611974123661),(1483,129758144094347),(1484,96768768565387),(1485,103916399558813),(1488,114859759342597481028821024),(1489,1747432393037717551),(1490,37781330205425513064038426),(1491,123709890822301),(1492,102816485294234),(1493,136355147202680),(1495,1040428282691068039),(1497,1058449279075868826),(1499,8892380109248801398926),(1502,981904030141407378),(1503,9298023790046486437952),(1505,896312544523829383),(1506,124807925784691),(1508,120411087610010),(1510,136352328237113),(1513,127008626122806),(1514,869295895300276381),(1515,76171219020335034714685615),(1517,109413622153383),(1518,132506654949577),(1519,1040428282355720238),(1520,103366643761299),(1524,9150670557277851451607),(1525,8707921663066107158703),(1527,9297870667657008095262),(1528,132504708784326),(1530,9298023808193931870364),(1531,9298023808193931911324),(1532,72846045561347634715918478),(1533,8633778867209890963487),(1534,8634058120078233428106),(1535,138554573111420),(1536,8633913992245169840270),(1539,968376734960574611),(1541,129207784661162),(1543,846779546028318867),(1544,111829918476942290041921591),(1546,8855446083206707806350),(1547,11437499272096421175334),(1549,117659959222411),(1550,127006948868234),(1552,127007552954503),(1554,1049465171377447046),(1555,1035947225669755014),(1557,129207784546474),(1558,12617969311018801094687),(1560,1013412731167154326),(1562,106390084357094681826557981),(1564,26296202859679909463449614),(1565,623989789920938291659305222299),(1567,71031291808897980798419078),(1569,846779546095444138),(1570,114362498146449),(1571,76473413397078220452782240),(1574,8486258970463751626902),(1575,986399381686542483),(1577,101716571013289),(1580,6862977020473640075402),(1582,1139539913509134509),(1583,1139539913509036205),(1585,1135026963334570077),(1586,8264857502583775559738),(1587,8892344070006086434985),(1589,1139543212648366256),(1592,1139534415615680711),(1597,65893393987035604224016527),(1598,869298094256513184),(1599,9298280541963685331113),(1603,842274846889312426),(1604,128658498601161),(1605,1135028616763613340),(1607,623994626140594960057253593254),(1609,74962293200719308108988614),(1610,132503232192558),(1611,1139540462124204220),(1612,11585118260681968443421),(1615,16175161549),(1617,1121528813870096557),(1620,1139544862318485692),(1622,1085482419967213724),(1623,8892393589807892381852),(1625,9298140884736309698590),(1627,129207314808974),(1631,7305734899341093560366),(1632,136354474958935),(1633,136354475982937),(1634,126458870366255),(1636,1053962173062168714),(1638,6936818041062713122950),(1639,37783396492986988307603485),(1642,1013428127618662560),(1644,1058469622188466321),(1646,1049437680969285774),(1647,284755528844466903999347687453),(1648,129207314366606),(1650,1966254),(1652,130305752514731),(1653,8892344067806324850833),(1654,581900130816564151433211117614),(1655,128658296782878),(1657,1013410532143898771),(1658,579425459663930105698895085702),(1659,579425459663930092505896403078),(1660,96768433111086),(1662,1085491220020125900),(1666,869295895300268189),(1667,132504641331335),(1669,114360954577031),(1671,129207313866835),(1672,1058472370631721099),(1673,846818694760842776950768074774),(1674,8892389113699277267121),(1677,8043492070650799120522),(1680,76473708761182573486997692),(1681,129208119844999),(1682,103366643605651),(1687,1013431426757615773),(1690,65893947393870761792094364),(1691,8486515703133926670497),(1693,131957100298294),(1694,8265136746105329164432),(1695,7121285483450149871763),(1698,66800641758581733673123996),(1699,9298240006267967332527),(1700,7342623892687260213382),(1701,1040437628540108969),(1702,8080516174183870578843),(1703,8671005662968670716104),(1705,1139513522210095258),(1707,15705358383),(1711,1916975),(1716,123157584338977),(1717,777516413555760094553181634604),(1720,123708548309127),(1721,93469830922286),(1722,96768768680071),(1723,1013416029702013070),(1730,1842038771873669164),(1731,1013413282802032797),(1732,788217906391629969),(1736,1121528813467541680),(1737,129207314808967),(1738,57123921881760154756759566),(1740,1058466323385147527),(1741,1013397337870123150),(1742,1085496717511073962),(1745,4462635249165735560861499163648144),(1746,846816880043695580120248672326),(1747,11437733493362508881970),(1749,981871590654828571),(1752,1121528813467697312),(1754,8301994203254759858316),(1755,96718677800160054364004384),(1757,9335137971074227364009),(1759,15385102504420222361626),(1760,1085491219214500000),(1761,85771571175457),(1762,132506721984657),(1763,129207382007955),(1764,1121502422705201312),(1765,14020088509750865256508),(1766,1121528813467689120),(1767,1121520016233693344),(1768,1121520017105748125),(1769,1121520016233332893),(1770,132506252083360),(1773,9150449853955188408377),(1775,1139543212648169648),(1777,1085491220019667089),(1780,132506722246832),(1781,1139543211977146528),(1783,129206173704365),(1786,8633913992795529773222),(1789,75264524637605818181222600),(1790,7505115550092362133623752429551632),(1791,9298276025712023183453),(1792,1085494515534741673),(1793,96718529974000387191210001),(1795,113643491624268673533354039),(1796,76169411027718040785748122),(1797,9298140877039728304144),(1799,96768768655495),(1800,96768164479022),(1802,309521584070576447957808676896),(1804,96218677297287),(1805,131957100593242),(1810,117659959279639),(1815,792356585258722879859044245536),(1820,128104447197230),(1821,111829881506892948957519927),(1822,9298244509318241558704),(1824,1884334),(1825,1085495066498539680),(1826,1117025214175879373),(1828,1139547611097555148),(1831,309519768837001462063827255318),(1835,9335137998015349399721),(1836,1966127),(1837,106115422740637),(1838,9298275991627162722397),(1841,284753715345052498618726211606),(1844,61356379956211997005307926),(1845,9298140900131283918875),(1846,708167595791243854139286085654),(1847,136355549888632),(1848,1058470170803527819),(1849,9298244509318174482601),(1853,1058470171944370350),(1854,129207784300683),(1855,869293695404581009),(1856,1711506404114399292),(1857,114362498146350),(1858,16108044335),(1859,16108011567),(1860,114359880827019),(1861,1085495068377850032),(1863,29319808829438023770046493),(1864,1135009371148263485),(1865,11585046203638290464813),(1866,138546586230899),(1867,1499238),(1868,1035930730847658123),(1869,16107626670),(1870,104576326557677776622018591),(1871,8486484144393913065499),(1873,106114751733806),(1876,87421510402183),(1877,131956832206944),(1878,1058448726903808046),(1879,1966310),(1881,118208171556999),(1885,131957100380224),(1888,299616249518986732075724759071),(1889,27808651527885493341773846),(1890,123155906691105),(1891,123158188507169),(1895,4612095886679368613917),(1896,1121502422235340957),(1897,132503030833198),(1899,1058449279075876910),(1901,1085473625686343726),(1902,1013428676904624273),(1903,1035907086716248113),(1907,1121502421832769696),(1911,129204093018158),(1912,123158188392481),(1914,596757829582516451991780655280),(1915,869298093920854161),(1916,11807033199941621514272),(1918,1121502421430042769),(1919,105563720744993),(1920,131957100331066),(1921,1085463728806281351),(1922,1085481872359006368),(1923,132504104607790),(1925,1139543212648259793),(1932,502641438239300500158173913110),(1936,14026940463),(1937,9298167939323516395550),(1939,1013431425482104974),(1943,1400667868462891030),(1944,12765664862997775466522),(1946,132503030800430),(1948,581900130853547714323231867041),(1949,8634112172070593200299),(1952,792727003308638254),(1953,93469629595694),(1955,136905037275306),(1957,1058448727910498350),(1958,1139534415279677597),(1959,9335174032310597853400),(1960,8486322022507198136366),(1964,12765664863547799822362),(1965,26297162157928485549760526),(1966,1062978719843836079),(1967,2535585955985303265378411156332566),(1969,69822919387088768606519430),(1971,96218006151315),(1972,71032878418060948538507399),(1973,1058446529491361943),(1974,126458199761035),(1976,139104395993248),(1979,1425511),(1980,1085494517279613087),(1981,12987052816778924843040),(1982,1135037413930401981),(1983,96768433053742),(1984,93469159071790),(1989,1414215499172503594),(1991,284754017687187866718277197846),(1992,869290946961080462),(1993,7505105637502890508614596360028190),(1994,8043483027159472398353),(1995,1499200),(1996,12987642854850899345440),(1997,123155906789409),(1999,76170997641370311213834382),(2000,9150449851754554531870),(2002,8043428983966091583535),(2003,132506252042379),(2004,284753715308100463677694885914),(2005,26297162157928486757777430),(2006,604187585622731814663048880192),(2007,131956831944768),(2009,1892466),(2011,9335137985368885264541),(2012,1121528813467656352),(2013,1058448728111824942),(2014,1139534413333717165),(2016,97318255845422),(2018,9597673518),(2020,105562780213279),(2021,129205905252491),(2022,916113412467674390415538610231),(2023,9335137998015416565948),(2024,9298194926832661831741),(2025,100617126207534),(2026,105563720646689),(2028,5111736738430579021288643240517664),(2029,129207314342035),(2030,623992811276126011666770133146),(2032,72846414644862741695029414),(2036,8043748796172604792967),(2039,71637525826843542858285222),(2040,129207314210897),(2041,1085473625619013777),(2042,8892398125847408066731),(2044,1058466319089909895),(2046,788217906391654539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67614d8d0f09bd 0x16cc07483fb0e09 0x39ec10e84f705ba 0x33040ce41f18e82) (w 0x1b5445881b9008e 0x20741598647118a 0x140c2c78c390cc6 0x9bc3a480d109b2)) (q (w 0x330427140478246 0x1bb434783d30db6 0x6643a988b104a6 0x1d4447c857d12ea) (w 0x80626c805b0122 0x3a4088849315cd 0x32dc670836507a6 0x11c02e82011316))) (q (q (w 0x11e3a4812301a2 0x15f43a983e71fc1 0x22c40cc875111f2 0x19c2091c6630c8e) (w 0x28dc074873d0306 0x1d3458a80d114d2 0x1d343a48b150246 0xbe43364123808e)) (q (w 0x43433b89bd0ece 0x5c24881a301d2 0x34414d844307f6 0x6e446286610d2a) (w 0x163c33186471162 0x124200bc26f1872 0x16bc1fd84f7035a 0x5a0d1c3930b62)))) (q (q (q (w 0x16c3fb80090c02 0x1f4c1378c39051e 0x84c5ab81110346 0x1bdc32388b103e2) (w 0x163c33086630d2a 0x5e1c9826f0a06 0x1fe43b386951931 0x1f4c46984b70cc2)) (q (w 0xd94074811114d2 0x1744c58ce1013a 0x9bc0918393002e 0x3ecc3a48047162a) (w 0x71422e812a802f 0x5c3a240478726 0xd416e40178bee 0x8740cf836b0746))) (q (q (w 0x22c422184e31ef6 0x1a5432388c50daa 0x1984331881d07fa 0x9bc068858f0536) (w 0x6e40b9403588ba 0x191c46286d51162 0x163c50f8663103a 0x1ae2091c26f01a2)) (q (w 0x184032868f0db6 0xaa2030c0f701f6 0x3e00780111e5e 0x1c5417d8e930c3d) (w 0x287c3308d850d2a 0x1bdc56840118296 0x52c00886610dce 0x3894731401184de))))) (q (q (q (q (w 0x50c048879d0f3e 0x8fc406406589b2 0x184534412b8fd2 0x48c02e800f12b2) (w 0x1c8a007c26f01a2 0x16040078a5308ba 0x1d24032812b0afa 0x1fb2007c4d90122)) (q (w 0x1862d787ef0b92 0x5c28185f7001d 0x1af41928728801f 0xffc43d8c2d1dee) (w 0xcb43a482cd050e 0x1ec43de84d90286 0x1d042fb80910f32 0xbcc3dc853f0b02))) (q (q (w 0x136400b800f1e02 0x3894498400f9f66 0x50c048879d0f3e 0x10a2032c74909b2) (w 0x3692091c0d104a6 0xfac36183cf06aa 0x18c154872f0d1e 0x1fb401a805d0442)) (q (w 0x9bc0688143138a 0x6472b89fe806b 0x11741ff89ad1d86 0x23e43a8803514a6) (w 0x50c04881230e82 0x3c03280d109b2 0x1bb201ac749002e 0x2b143db88f904a6)))) (q (q (q (w 0x138c1e9870b032e 0x1af4249805d0daa 0x2da436080190536 0x1ec4179892d07fe) (w 0x1d2403280d1006a 0x3c26c80170122 0xaa2007cfb30bee 0xb7201ac2dd043a)) (q (w 0x7d423a4065843e 0x17403181830e5e 0x25f41f380110eca 0x1fb43f787e30b92) (w 0x186c3fc401184de 0x1bdc4e989bd1822 0x115c33084930d2a 0xffc4e2884b1d86))) (q (q (w 0x46068801101fe 0x98c2d781b71cd9 0x2244317838b0b8e 0x159c72b898d09ee) (w 0x1d0428180d10022 0x2c5413788fb11f2 0x112c00b800f19ca 0x60c5bb40118e8a)) (q (w 0x447d9412387ce 0x17dc13782408023 0x386c7808e6f01fe 0xe7c20e86aa8257) (w 0x208c761836d09f2 0xffc4e2865f0c1e 0x9bc068874b01fe 0x4410985030896)))))) (q (q (q (q (q (w 0x5c58a812b0a7e 0x344214412b8e8a 0x5cc034874882e7 0x94c00b800f162a) (w 0x3ecc3a280110256 0xdf44e8400f8bd6 0x46033815d0ffe 0x126435f899b101d)) (q (w 0x124c3ed87f516d2 0xd1c1288ec4802f 0xa4088406982ba 0x24941c9886116ae) (w 0xf24762402980ce 0x4447cd8393096e 0x4ae280839316ae 0xa20b9c5bb1091))) (q (q (w 0x339400781430256 0xa400889248053 0x23045b44029801e 0x1a41598cc314f6) (w 0x1d2406881430e96 0x2443a1826f00ce 0xa4672800f0e8a 0xb242dd81968257)) (q (w 0x5cc09541a38596 0x33940078143065a 0x5ce03a82ac8257 0xa2c0f985490cd5) (w 0xb7474e80370372 0x24240a684e7137a 0x1afc33486910c96 0x12fc5b48b5d0d8a)))) (q (q (q (w 0x19c3a480d108ae 0xde07f874304de 0x1d5a0d6c15d0989 0xdc27784931d82) (w 0x1d0c033874902ba 0xa43a582130122 0x3c0958ce50e8a 0x1cbc5b28f94836f)) (q (w 0xdc0d68a388373 0x5cc3a281b70372 0x339410980290256 0x3c048815d0286) (w 0x37142888a188053 0x874467403787d6 0x172424480e900c6 0x59c25b8b370e62))) (q (q (w 0xdc142820b0422 0x39ec5ee85890bd6 0x1d2406881430726 0x2443a1826f00ce) (w 0xa400788fb0e82 0x1a54032814c806f 0x196347868b0c92 0x8741108d95067d)) (q (w 0x19427388b10566 0x19c3a480d102ba 0x1094048874304de 0x3c014874104c6) (w 0x50c7624037806e 0x1dc201bc037001e 0x328c18d8525009e 0x352c0cb80191c86))))) (q (q (q (q (w 0x26f416b80eb03a2 0x2ba4345870d0d2a 0x27ec15982ef09ce 0xdc1298069068a) (w 0x3440ae814304de 0x19c3a480910e86 0xde3a28029001e 0xf9c57a89df09e1)) (q (w 0x460ae8f710022 0x124c3a580ff0129 0xf9c44184f108ae 0x19c3a480d102ba) (w 0x3c00880910e86 0x3ecc3a280370052 0x462be8736801f 0xa61e88bc310ad))) (q (q (w 0x50c034832d0345 0x13e0078eae806f 0x262c1a98a9f06cd 0x3c1614065813a) (w 0xfac03a86ec80d3 0xe4c0c7898081d7 0x109c539412b8d52 0xe4c38285f3091a)) (q (w 0x94c04886a90256 0x3c27f80e9009e 0x59e18f8184829b 0x536034814d0849) (w 0x3fc0a682250e95 0x6d207fc06901d2 0x3664201812f12f6 0x3c27f80910256)))) (q (q (q (w 0xd1c47b805d045e 0x21bc3a5412b84a6 0xefa097c8051bfe 0x13842f6812f0ace) (w 0x23dc09586ed07a6 0x1a5c3238c170566 0x8bc0e8819905ba 0x1d240a4805d045a)) (q (w 0x8ac06886490db6 0x1a4048826f0386 0x3fc007804f04a6 0x4be67483a68257) (w 0x156c3b883d510e1 0x204c22c845b09c2 0x2240ce8493021a 0x1ce402e81110012))) (q (q (w 0x2c0c0238065132a 0x3ac1c982df044a 0x162c00781430122 0x1d242a782530a7e) (w 0x4bc1ca40658f0a 0xf4c1aa85a30b4a 0x1d246618f991192 0x198434a871500ca)) (q (w 0x29a440e86d501a2 0x4ac2a787850e92 0x94c007806901fe 0x76a032c091009e) (w 0x31ac17783a703a2 0x1d240688065030a 0x24407f812b0f0a 0x13c1298069001e))))))) (q (q (q (q (q (q (w 0x1960078e41162a 0x3fe1fd84930811 0x3b12032c0650e99 0x2440a1825301d6) (w 0x194027800f1c82 0x1d0c05a80658e8a 0x94c6f4410d8122 0xdf476e8379010a)) (q (w 0x286455a84af13be 0xf9c02d8a63196e 0x13c0328143010b 0xacc10e8eda8257) (w 0x60416e82a905de 0x191c3a1826f137a 0x51c33086630d2a 0x10940488065021a))) (q (q (w 0x436027812b0e8a 0x60c5b280c31eed 0x39a2061c3e70122 0x13c43f28b2b0926) (w 0xf9c0c180c31106 0x30944fc40c3816a 0x32bc1d3808119d2 0x94c6ea8de90dda)) (q (w 0xf9c00781430122 0x3c643ac408180ca 0x274c2788b471a6e 0x29b4364412f87ce) (w 0x4bc24986d11916 0x1d042c387e50ed2 0x2d43c280c30102 0x3c086824b0e8a)))) (q (q (q (w 0x13c095806507ce 0x33aa040c0910e86 0xf6c1be40c387ee 0x39c6d1410d93a2) (w 0x13145ea8317140e 0x1d2a073c06702ba 0x124c0fa838701c6 0x220c3a284f11656)) (q (w 0x3c086804f07ce 0x1d24068815d00ca 0x244040874300ce 0x278c1c08a2e801f) (w 0x27446e68f7109e2 0x48a027c3e70156 0x1960c1806b07c2 0x152c0fa83c71655))) (q (q (w 0xf9c055888309e2 0x3e007806880d7 0x1a60698a951c75 0x2852040c00f0e7d) (w 0x8bc312884313f6 0x1d6109807504a2 0xe4c440808305a9 0x45c7ed815481c7)) (q (w 0x1fc229898a821b 0x2440868009130e 0x734600412b80b6 0x4be44280831ece) (w 0x1d5414c83ad026d 0xc7c0b382cf038e 0x282446d80231496 0x5642438009024e))))) (q (q (q (q (w 0x20c7b3824503c6 0x153c7d98091110a 0x14d4025812e826f 0x54c0cb4143910a) (w 0x261c03f8ff8829b 0x54e02d810d0012 0x59e7b381e30011 0x22420c0c3eb15f9)) (q (w 0x11bc654852d14c2 0x28620c7c1370092 0x3c2c2c4856715a6 0x6b609788fa8347) (w 0x54e02d808102a6 0xd1c4fd8dbb032d 0x6d6015898d04a6 0x26dc18f8dc90be5))) (q (q (w 0x59c0ac81271fd2 0x39f444280831ece 0x6de04884ff1036 0x348c0258d491f95) (w 0x71a025c8850996 0xffc01d84b90926 0x16043fa87db0fd2 0x17ac3a4804b0e82)) (q (w 0x2440db85030bee 0x1d409b41b78a7e 0x54c0db8fb31036 0xf8c2ed41378102) (w 0x143c09d86530632 0x63c2b381b509fe 0x54c09b80190302 0x3d8c0ac41378102)))) (q (q (q (w 0x239403b804d0286 0x6b447c8003000e 0x54c04881370ea2 0x82468241378102) (w 0x24e41d688db099a 0x49c68580231412 0x1d40f1816702b2 0x206c44280831ece)) (q (w 0x22d45cb413b8122 0x3d9c6918009151e 0x56209dc13b19ca 0x20c0b382531412) (w 0x74405e41818122 0x1ed41c28e9f05b6 0x604720418f8fca 0xcf419c41b58276))) (q (q (w 0x6de04182531f22 0x2cc09c86350e95 0x11c466180c50152 0x24081879302aa) (w 0x1d92054c74911ae 0x1ec43f68a5307ae 0x8dc4d087708167 0x2cc1ff847b04de)) (q (w 0x1d2429f80a9100a 0x17dc28181530eb2 0x3ecc2f5874d0102 0x54c09b813b036a) (w 0x192c01a40a98102 0x3cc40f040358d22 0x9bc01a86cf0dbe 0xf4c07483870e8a)))))) (q (q (q (q (q (w 0x1d24062815707a2 0x261c03f802312e2 0x6dc3a080a91fd2 0x54c09d81b51f66) (w 0x150201ac1370102 0x3c0433d86d705fa 0x94c1e984e11c36 0x2e6451e880501d2)) (q (w 0x23e402188e50eb2 0xd43a68751035a 0x2c540408153026e 0x65c5c48ca8806b) (w 0x10e00c8e571122 0x1861378e3b00c1 0x17cc73d80830805 0x2741fc40a989fe))) (q (q (w 0x39ec04ec08313ca 0xe4c2f689a30722 0x29441db89e48167 0x4de1c98e7b0aaa) (w 0xe4467283930139 0x24405980a90bee 0x2d5c60a8110813b 0x13fc67283930106)) (q (w 0x2040bc809d026e 0x196c39e409d806a 0x1b5444e874b07fe 0x24343a48cc30382) (w 0x5d40bc857f0e8a 0x3aba054c753006a 0x1d92054c0a90bd6 0x27405440b38076)))) (q (q (q (w 0x1d0204ec74d0102 0x27449240a993ca 0x2747d98eae813b 0x4de0418cdc813b) (w 0x614129831918d6 0x4dc720413b8092 0x32a419d831918d6 0x6409d84ff08de)) (q (w 0x4de01a8081013a 0x1bb416b83d31079 0x94c46e808303a2 0x161c25382fd0e82) (w 0x1d3c3ac873d04de 0x5d404e80910e8a 0x36644824153806a 0x61602d89811cf6))) (q (q (w 0x54e040813702a5 0xbf42c380e90a85 0x1c8439e874f09ae 0x1b7c325865d0726) (w 0x6b626f86d70e2a 0x1d2c17e80f50065 0x63c2c387210e7a 0x192c44e8715035a)) (q (w 0x137c36f86d50dae 0x1d140bc853f0b16 0x330c3ac824b02ea 0x20409b81530f0a) (w 0x25fa07ac035013a 0x201455a883f080a 0x5d404e80f50926 0x54c09b80350102))))) (q (q (q (q (w 0x1d040418bf881eb 0x3d40a9854e826f 0x18cc59e8fce81eb 0x4ec448850f0346) (w 0x4ee00c85671cae 0x45c0a88c1d1315 0xe4c02d8c9f09ae 0x2cc66f874a82a7)) (q (w 0x1d142fb87491986 0x318c7d985030a7e 0x5d407a813b02a6 0x17ac04e8081006a) (w 0x20c376403581ea 0xb0a07ac09104a6 0x2434661413b806a 0xc6406a88f682a7))) (q (q (w 0x94c6fa81a9032e 0x1d44048808111f2 0x27400c813b006a 0x1a045db89ec81ab) (w 0x3540418adf01ea 0xd43a888f904a6 0xd609d809d0102 0x172460b85050c09)) (q (w 0xd43a6408384de 0x59c54e8884806b 0xd4c18b8db4813b 0x261c50488db00b2) (w 0x78c488809d1ae2 0x24403a8167048a 0x9443a0407582fa 0x377c1298f7681ab)))) (q (q (q (w 0x3e007878307ce 0x37ac57b83ed168d 0x3e2b3800f02fa 0x97c26a807f0299) (w 0x2a142788a7113e6 0x220c6ea8f05151e 0x30c09583e70156 0x13c03540ab82fa)) (q (w 0x34bc4478ba680d7 0x11b46e740f595e6 0x5f47dc813b87ce 0x14cc517414d8102) (w 0xf9c3be8dfb09da 0x2040be806a82eb 0x12c672414d829a 0x562025c17d0122))) (q (q (w 0x84c0d841ad8046 0x6ae0d587408363 0x1d020d7c1af0e81 0x84c0f3407d80fa) (w 0x6e610981ea836b 0x1d020e0c21304c9 0x1dc3a041c383be 0x1c6038874080ef)) (q (w 0x1d020e3c2290e81 0x88c3a041a98352 0x76e4958740839b 0x1d020efc9b10e81) (w 0x26cc3a041e1926e 0x7ae4fa874083cf 0x29320f8cbb70e81 0x2ff43a041f38426)))))))) (q (q (q (q (q (q (q (w 0x80e62387408403 0x1d02102cc430e81 0x31643a04209991e 0x8466298740841b) (w 0x1d0210bcccd0e81 0x28243a0421f91ea 0x8964ca87408447 0x1d02114cd0b0e81)) (q (w 0x33dc3a0422b954e 0x8be6078740845b 0x1d0211bcc870e81 0xc43a0423f9a9a) (w 0x90666c87408063 0x1d02121ce190e81 0x84c4c6424b97d6 0x94e1098e7a84a3))) (q (q (w 0x1d0212aca410e81 0x84c3e6425f91ca 0x9d643f874084cb 0x6ca024c2130091) (w 0xe643a041b38426 0xa2e61f87408513 0x1d02147c21312c5 0xe9c3a04299975e)) (q (w 0xaa66c487408537 0x1d02156cbb30e81 0x26d43a042bd8c5a 0xb0635d8740857f) (w 0x1d02164c8850e81 0x317c3a042cb9eba 0xb3e55f8740859b 0x1d0216ace7d0e81)))) (q (q (q (w 0x23cc3a042db97ae 0xbe6781874085bf 0x1d0217dce010e81 0x1fac3a042fd9442) (w 0xc6e4cb87408633 0x1d0218fcf910e81 0x3dac3a043259ef2 0xce66ba8740865b)) (q (w 0x1d0219dca5d0e81 0x84c564433d8c7e 0x15602a8740867f 0x2a0a1a5c3c50e81) (w 0x348c3a043598426 0xdb629a874086d7 0x1d021b7ca930e81 0x3ff43a043739d32))) (q (q (w 0xe166a3874086f7 0x1d021c5cf9f0e81 0x383c3a043919fba 0xe662b28740872b) (w 0x1d020fbc1f70e81 0x1bb43a0439f8a3e 0xe9653787408747 0x1d021d3c5e30e81)) (q (w 0x21f43a043438686 0xede37187408767 0x1d021ddcb310e81 0x2cd43a042498492) (w 0x78e0f18740877b 0x1d021dfc4c30e81 0x4143a04097812e 0xf066008740820b))))) (q (q (q (q (w 0x1d0212dc25b0e81 0x69c3a040df81be 0xf162288740834f 0x1ea1e4c2131d35) (w 0x352c3a0407b8426 0x1b6036874087ab 0x1d02118c2310e81 0x22043a04245848a)) (q (w 0x95e12b874087af 0xc82071c0e30e81 0x6dc3a043218426 0x3ae0758740836f) (w 0x1d02109c2131185 0x7bc3a0412f825e 0x59e0b3874083df 0x1d021f0cb570e81))) (q (q (w 0x6443a040298052 0xde01b87408323 0x1d020a1c1430e81 0x6043a0417382e6) (w 0x15e02b87408303 0x1d02127c24f0e81 0x6843a041cf839e 0xf962a287408343)) (q (w 0x1d0204ec09d0e81 0x3b9c3a0407580ea 0xfb6033874887d3 0x121c68285f30ae9) (w 0xc5c033815d0122 0x262c1e8809d0aa6 0x88c0118f43058e 0xf5c0b381590042)))) (q (q (q (w 0x574048896d10e6 0x344218bc081006a 0x3a1c18b407980f2 0x83c0998328862f) (w 0x2b3c4fd80990b46 0x1cc3c983eb04c6 0xc5c2c381808133 0x1d3c01a808102ba)) (q (w 0xfa4423809c8267 0x6060958091048a 0x20401a815d0255 0xd40ae818084c7) (w 0x39fa0c0c1330102 0x3bf405781271da2 0x98c0ae879311ce 0x4cc01a806700f2))) (q (q (w 0x82c3f841278102 0x60401a81270b0e 0x50c02d812e824f 0x57404081270122) (w 0x49e0938d5f006a 0x1c44fd831f032d 0x1d3206ac3bb01aa 0x57409380d50416)) (q (w 0x25206ac0350102 0x239c07480c5002e 0x1fd43ed820b0f26 0x19c0ae87e90f72) (w 0x3ecc131803507da 0x3542c08081024e 0x57404c820a802f 0xd40ae80430e9a)))))) (q (q (q (q (q (w 0x17ac0408017024e 0x1bcc0ab4017824e 0xd6033815d02aa 0x5e06a80171abd) (w 0x10e27b8e3b09f5 0x5e04880170e85 0x204499804b1e01 0x4ac03a4099802e)) (q (w 0x5c0be87fd1d0e 0x1d4025801680eb 0xffc7d5404b8102 0x3140cc8e1b06aa) (w 0xf0408d8b4b0e92 0xb2409785f710ea 0x9bc0258e8512da 0x1d404c801702fa))) (q (q (w 0x3ecc03a404b8102 0x2aa025c0810096 0x2040258017001e 0x27241ae8fee801f) (w 0x6c44f1852f17ba 0xf9c0db8c210e16 0x5c0be80910bee 0x3e040804b001e)) (q (w 0x20244058ccf0ed5 0x161403287e70f6e 0x1ac0db8f71009e 0x12c040817d001e) (w 0x3ecc035404f802e 0x2040be804f001e 0x532007c04b002e 0x5c025800f0bd6)))) (q (q (q (w 0x439f400f962a 0x157c4c24017801e 0xe4c2ae855503a2 0x13e00787468097) (w 0x68406280e9043d 0x1d14137806589ce 0xaec0b8869f0d12 0x17cc027896d00ce)) (q (w 0x3abc27f82510542 0x4b43b8406b802e 0x1fb40ac821f03fe 0x1ac3de87f712ae) (w 0x159c0d1896d009e 0x74443b838703c6 0x13fc12885f31322 0x1ae15080171d5e))) (q (q (w 0x1ac027884500bd 0x174202fc7530e9a 0x1d5c02f8075801e 0x20642e8e8280bf) (w 0x3eb43b083ab0065 0x1f0c3958b550dae 0x14fc00787ad0f8a 0x1d9c2ec80328133)) (q (w 0x1e3c3d987e30e62 0x2643d784930d42 0x174c177899d0992 0xf4c4bf83e3192e) (w 0x14fc04481cf0102 0x17c3c287490ace 0x2d5204cc06b002e 0x262055c45d11aa))))) (q (q (q (q (w 0x3e0204cc00f0ba2 0x2c3455b888b03a2 0x2043f6877107a6 0x1f3c3de8089049e) (w 0x1f3c0fc87f7001e 0x1ac00b800f0132 0x3312044c05f0032 0x1ac3c287490156)) (q (w 0x1b6c15d80890ace 0x17c02781710d4a 0xf3a02fc0890bce 0x1ae1f5807310ba) (w 0x17e02781f900bd 0x1a9440286db0389 0x1dcc49086ef0f1e 0x42467040898576))) (q (q (w 0x17c3ac409992da 0x12c6e587e480bf 0x13fc13785c90106 0x714477874a8097) (w 0x12c3c2874908ba 0x1c7c38a88290db6 0x1a8435186a50d12 0x1d146db82f70d3e)) (q (w 0x12e02782bb00be 0x338401481d11f15 0x12c3a6405f8726 0x202025c75700ea) (w 0x3d4239407587ce 0x782041cf4d02ee 0x8c7a88a0f0aa2 0x3d344f785071176)))) (q (q (q (w 0x3560bb816712da 0x5c02580751d5d 0x378c1f3833e81eb 0x3c07a86d11d0e) (w 0x171207ac0170096 0xa047d48141086a 0xe1c5c98553064e 0x218c26089e903a2)) (q (w 0x1d247a1820d07a2 0x840118f690446 0xf5c48380e901ba 0x366c283887302ce) (w 0x24cc00781770132 0x3a1c4b682a103c6 0x3a7c24e80328043 0x214c40187330ed2))) (q (q (w 0x17c483809d02f6 0x1ebc34f86a10d26 0x3ebc4b680211d22 0xa840078e871266) (w 0x7d427840338a7e 0x5dc06ec3e712da 0x1cf4767874a8237 0xa845ed8f4303a2)) (q (w 0xe8c1c38f3512da 0x25b40bf805f1d06 0x1a7c34982a107ce 0x46c74887590f5e) (w 0x3d4019804f0e8a 0x2a6a02fc04b002e 0x13c422b84930d36 0x46e1f38177098a))))))) (q (q (q (q (q (q (w 0x2a14722837d09a9 0x49e1f3888309e2 0x13fc500807b1d3d 0x3c2c387c70f6a) (w 0x16f40a887048257 0x63a096c253196e 0x4ac09687e5093a 0x1c5408d8769024e)) (q (w 0x1a7c3508693113a 0xf9c15d82f71b6e 0x161c3da87c71006 0x3c07a803300be) (w 0x272019c0170096 0x57415080e301aa 0x17e01980170096 0x17f457740d59d0e))) (q (q (w 0x12457b84ff1166 0x12c02f80d50ace 0x370a02fc03302ba 0xcc02580990482) (w 0x27204cc04f002e 0x57402582a10042 0x26400b805f0066 0x17e0ae80dc8043)) (q (w 0x12c00b80330042 0x863ab874f0b0e 0x163c074814f1069 0x22019c00f14d2) (w 0xcc3bd404b9f8a 0x2c6410f4033801e 0x393c34f80c50d26 0xdc204cc2f7160e)))) (q (q (q (w 0x374a04ec15d1ba2 0x3560bb84c51706 0x1c14246805d01fd 0x3bfa06ec39319c2) (w 0x3a406e409d813a 0x290c72440e394d2 0x3fe2a7802081eb 0xf741c7824b0b45)) (q (w 0xe1c1e8411b8ad2 0x111423c805d06aa 0x19a435e889d0296 0x82095c6df0daa) (w 0x1a54408412d8bda 0x38c06e866101d2 0x3763e8878d0ff2 0x1a7c1598b070065))) (q (q (w 0x1a6434986170c92 0x2ccc6a781d90b2e 0x46c1be8749069e 0x3abc1c985550042) (w 0xd4c1a18a728067 0x302c0e880dd0066 0x9bc27f80f5001e 0x1d24010811b0e8a)) (q (w 0x142a019ceaf025a 0x200c3f78e6b07fe 0x1f0a06ec26f0f1a 0xa5a071c7c51ebe) (w 0x38c3a5884b1146 0x4ce3a4826f01a2 0x155c1c3855f0c99 0x116c34141418aba))))) (q (q (q (q (w 0x11e43f084e1073a 0x1a6408086cd0db6 0x5040e882d70c26 0x32cc3bf82f707fe) (w 0x105c099877b0f02 0x9bc27f80f50a7e 0x34407141338e92 0x223432140e38ef6)) (q (w 0x3c8c07d80f7105e 0x2c2452782d90d3e 0x8cc2af80e305ee 0xd4c539836912ce) (w 0x3c01980dd0266 0x9bc27f80f50a7e 0x84757811b0e8a 0x1f1a019c12d0e92))) (q (q (w 0xcc2c3807b1fb2 0x13fc07a800f0e8a 0x892019c0211d5e 0x32dc11585550b36) (w 0x38e4b68393030a 0x13fc07a80330e96 0xd2207bc0211d5e 0x11e427081fb073a)) (q (w 0x1b3436d869f0e26 0x184c34c86930202 0xbdc0a081d105ae 0xffc29f84990e8e) (w 0x9bc3ac80f70e9a 0x3c2f687490e8a 0x3abc01084ff01ea 0x192c4e08f4681ef)))) (q (q (q (w 0x11e432686cf0abe 0x1e448f81f3070e 0x13fc2ff85ed0fbe 0x3c3e382f70fca) (w 0x1f9413784990f6a 0x1ec3da87f11006 0x3d401980f70b0e 0x3fc0108eaf09fe)) (q (w 0x1e63b780ea8067 0xce00785d10065 0x16e46fd8f391b21 0x1ee1f3811b1b9e) (w 0x1dec3e180d11f1d 0x34432487ba81d7 0x36ac4de873f0d32 0x259c5a18d9081eb))) (q (q (w 0x37417b80f5174e 0x17b43a4874501d6 0x373c0ae8e490a7e 0x27c44e9849307ce) (w 0xcc27f807b0236 0x37600780211d5e 0x3ae4b88a9d1d51 0x322c07585ed06cd)) (q (w 0x1ec06e80d51d06 0x39241f3800f09fe 0x8408d89f113a6 0x842a78eaf0066) (w 0x574033813a8043 0x8630a80208067 0x55203dc2ef1951 0x99c3d640dd818a)))))) (q (q (q (q (q (w 0x11743c340eb801e 0x338207ac78b0f02 0x3d44b68009022e 0xe4c1f085f70e92) (w 0x26643f640f780b6 0x3fe60d810481f7 0x40c10f80c503a5 0x2f3466180ff0012)) (q (w 0x4061b582a10e92 0xb6207dc0fb0fc5 0x96458282f50b2a 0x3c1f787db0ee2) (w 0x46e3a480fb07fe 0x12e474788450ee1 0x1d2407d83ff0236 0x1d9c2ec89e081f7))) (q (q (w 0x1d1c08080fb0fee 0x3ac07b874901ea 0x3c1508021063a 0x1cfa075c0210bee) (w 0x3de0078021063a 0x113207dc58d0ea5 0xdac004410182ee 0x5dc1bd811b90e6)) (q (w 0x1cf407489e0825b 0x1cf2099c0c5043e 0x4b43ab81330a1a 0x3dc3a2874712ee) (w 0x3ae075800f0042 0x134777839f03d5 0x574164811b009b 0x3ae075802101ee)))) (q (q (q (w 0x5c43a488890155 0x1e3408dc5670bee 0x1e2c4cf83ef11c2 0xc743bd87790542) (w 0x35aa096c00f0042 0x19e433f8419031a 0xc9409e41438c82 0x2643ac413d87ca)) (q (w 0x50a04cc13d0576 0x143401c80d30196 0x1d9c344869305ea 0x17dc08d869f0e92) (w 0x9bc281853f02e2 0x2940a1411b8576 0x305c27380390026 0x1f2c34f86890d26))) (q (q (w 0x46c1f980138f5e 0x140c29f82bb0132 0x9bc075800f0042 0x1d5c02780f70e8a) (w 0x37204cc00f0ba2 0x1d645008e4f01d2 0x2f343a3875702ee 0x139a041c2a10106)) (q (w 0x5c434f86890266 0x2d1c6f587010e8e 0x29604182a113fa 0xfcc3a382bb0025) (w 0x84281853f014a 0x2643a2808304de 0x1d5c00780eb01ee 0x3ac07b809900be))))) (q (q (q (q (w 0x2752041ce590027 0x10f40218e070332 0x1af438f882910ce 0x26634f86a30d12) (w 0x19bc27c82190705 0x1ebc19b82f11746 0x140c29f83ff0132 0x28fa04cc2bb04de)) (q (w 0x21aa052c1090726 0x1a9c348864b042a 0x13dc12940dd85ee 0x4245ee8b3681d7) (w 0xdf427a40f78726 0x46e2fb87ff0726 0x17dc0d183230f61 0x1ec2099c00f0092))) (q (q (w 0x124c24c83d3156a 0x1efc2e487071066 0x376c3d982f30266 0xb5a099c00f0f7a) (w 0x16bc10e85c700f6 0x1a24349871f10ce 0x1ee13781710d3e 0x1a9c36683211625)) (q (w 0xffc71d86fd0df6 0x17dc0d187490fda 0x13c02484f700f6 0x3c00980830266) (w 0x1e0209ec2a10042 0x3c010831d025a 0x50e1f58c44825b 0x22404c80f70fdd)))) (q (q (q (w 0x2263a487f90fb2 0x37421d86fd12e5 0x1d2404488e11c9e 0x9bc01082bb0bee) (w 0x2cda044c013025a 0x1fc13240998212 0x3a2c6f781b481ef 0x1e2426b85111b3a)) (q (w 0x26407b8111139e 0x16c1c9825317ba 0xe4034409988ee 0x1a7c06586fd0d26) (w 0x9bc5838e4f01ba 0x158c527406985ee 0x19bc35686451746 0x1382065c6e50dce))) (q (q (w 0x1c4c58480f7846a 0x1bec38f86a70db6 0x32c27c80610dfa 0x116c03482b9056a) (w 0x1fb437a803b08b2 0x204c2fb87490132 0x4f409680890fee 0x140c29f82a10266)) (q (w 0x4c02780830042 0x3dc40bd835880c3 0x13dc03d406987ce 0x124c4a9407b8092) (w 0x1d642e482f70252 0xaec3a2807b07ce 0x18402780830026 0x177c3d940618eae))))))))) (q (q (q (q (q (q (q (q (w 0x177c3e2407b801e 0xbbc10985d88113 0x86410e833105ba 0x68c3f1826f0706) (w 0x1bf4353864b0cce 0x177c0d187e30086 0x4c02484f70112 0x20c030807b07da)) (q (w 0x10e1508021001e 0x3f342d780eb0fc5 0x1fe42e480dd0dfa 0x9bc1f682bb0bbe) (w 0x4c03d80430112 0x1fda021c00f00c2 0x18400780430bbe 0x27f45a38dea8087))) (q (q (w 0x1c3404786068093 0xaec3ac85c901ba 0x1ee0ae80490e8e 0x1ac434f8bcd10d5) (w 0x1fb411984570926 0x46c6ea888309e2 0x1ec3e7881307ce 0xfb402187450092)) (q (w 0xa84041806102ba 0x3ecc009800f0042 0x3dc19a40138042 0x10e34f86d50e26) (w 0x4e00985eb0041 0x3bc2010c117043d 0x4c492404980e2 0x31449783c080c3)))) (q (q (q (w 0x3c024815902ae 0x87a03dc15d0026 0x1822041c96d0782 0x20a4450863716b6) (w 0x124c252842101e2 0x1f2c51186a301a6 0xbd4377850d0f1e 0x2404f823d0eb6)) (q (w 0x3e84030805b03de 0x14042fb874907de 0x43c5804f0026 0x2261508745001e) (w 0x65c2d283e3103d 0x4c215834b0a2e 0x4c28080610032 0x3c000801319de))) (q (q (w 0xf4c2b888aa811f 0x369427180ab06aa 0x1a7c35286bd0db6 0x1d6c0478233066e) (w 0x216c044877f048e 0x17dc1f7874900f2 0x1e047d0878b19de 0x13c00780010542)) (q (w 0x2263a2801300c2 0x16c08284530cb1 0xa847bf81ed000e 0x25b403080190026) (w 0x9bc3448064800f 0x24d2032c96d0576 0xcdc3778233000e 0x2eac15d80650d3e))))) (q (q (q (q (w 0x2243a28013009e 0x3fc5aa860a800f 0x3dfc1d181ed07a6 0x1a7c36a83370466) (w 0x17dc4b680650e92 0x18400c82a1001e 0x22400382bb0026 0x1e3ab804f0e8a)) (q (w 0x55c05786550781 0x574033804902b2 0xa840078089000e 0x1a7c47840078026) (w 0xf9c4b680650746 0x5c03082bb0542 0x1d5c0278745000e 0x184003801700be))) (q (q (w 0x33434e864e800f 0x3d0c1b68bdb1d06 0x25b479d88651ae6 0x3ecc00c80130542) (w 0x1c00b80610f0a 0x1c0098d5e800f 0x17e00982c2800f 0x1e02f85eb000d)) (q (w 0x1961a6842d15fd 0x1ea044c0070eb1 0x1dbc6e0407b92ee 0x17dc02f408f87ee) (w 0xea422f80a68133 0x260c47089730666 0x26f401c87570b92 0x34c349871f0e2a)))) (q (q (q (w 0x2c1c727869f0d42 0x1d244bb82f704de 0x13c00387590132 0x15c2c840398e8a) (w 0x15e6af815d10b6 0x55c34580e91b7d 0xbdc02b807b0092 0x357c3a287470112)) (q (w 0x4c150803902ba 0xe6007800700c2 0x15e0418c1b138d 0xe601c8fb300bd) (w 0xf3c5a2886900ad 0x25b41f385f702fe 0x17c00380130542 0x357c00b80610072))) (q (q (w 0x1e02f85eb0026 0x1ddc3c581bb0f01 0x4e0078001000e 0x2201cc0070e85) (w 0x8602d896f0042 0x12402bc32d02b1 0x3db412f405f9d8e 0x186033815d025e)) (q (w 0x251202bc96d00ad 0x17e401c407b99ea 0x17bc00b40839d5e 0x1e5402740178072) (w 0x74407482331a42 0x87c197816907c6 0x159c03a80811322 0x25b427f8039065a)))))) (q (q (q (q (q (w 0x2ea03ac083002e 0x226077808185ca 0x3e9c74482af1e85 0xf9c0bf83a10736) (w 0x1d407780210112 0x5c4b680390106 0x1d607180828043 0x1ecc3d882870f7d)) (q (w 0x28c3b840998f7a 0x341db84e10fda 0x1fe445387e2813f 0xf4c38b40a38fee) (w 0x27c40987ed0ee2 0x201402780a3001a 0x18e4081838707e6 0x25b4041800f0012))) (q (q (w 0xcb410f804d01d2 0x5c03a80990e92 0xe4010853f09fe 0x34541ff8672809b) (w 0xbc5d28cbf0fde 0x3d0c11981d11986 0x341c03682f91f2e 0x26402681ab1fa6)) (q (w 0x14fc4b680830e92 0x13fc010807501d2 0xe400b832d043e 0x30ea017c0390bf6) (w 0x17ec6138367069e 0x8c40bf8e83071e 0x87c03a802f07ce 0x13fc01c8083065a)))) (q (q (q (w 0xbe010801712da 0x8401781fd0111 0x5c4b680390106 0xe42f480390bde) (w 0x1e0200bc0390bf2 0x592006cd69001a 0x1dec0068021811e 0x360ae80570f16)) (q (w 0x18400980210ef5 0x1d0c0ae8083001a 0x3c0008007002e 0x600387430bf2) (w 0x360ae803300bd 0x34030809d1d8d 0x1d0c0008083001e 0x42f58007002e))) (q (q (w 0x166477f40018c2a 0x17e400040079faa 0x11b472440018072 0x3e5a283cc801b) (w 0x1d1a009c2310011 0x8cc44b40179b86 0xbe0478fd48043 0x1052019c2d30001)) (q (w 0x1e1400f4039890a 0x1dd4025404d8002 0x2c3c1b983930052 0x24f427f85e90002) (w 0x286a027c0010726 0x26aa01cc0010072 0xe45f080b90c56 0x58c39f40398002))))) (q (q (q (q (w 0x17e0ea800080af 0x2030c2770001 0x9ec000406d84f2 0x20e182800080eb) (w 0x2044c30f0001 0x774000408f861a 0x27e58780008133 0x2051c5f10001)) (q (w 0x47c00040a78242 0x2be08980008157 0x2065c11d0001 0xb8c00040cd8232) (w 0x376087800081a7 0x2071c1070001 0xc2400040eb822a 0x3c6085800081df))) (q (q (w 0x207bc2e70001 0xba400040ff85d6 0x41618a80008207 0x2083c2ed0001) (w 0x70c000410983ae 0x43e18580008217 0x2088c27d0001 0xb8400041138626)) (q (w 0x45e4758000822b 0x208cc1db0001 0x2a24000411b9462 0x47e5788000823b) (w 0x2090cb0b0001 0x2f84000412984fe 0x4be5c68000825b 0x2099cae10001)))) (q (q (q (w 0x20dc000413d8406 0x53e0198c64829b 0x20a8c2050001 0x245c00041638412) (w 0x5a67a5800082cb 0x20bfc8cd0001 0x25740004181980e 0x63610b8000830b)) (q (w 0x20c7cb1b0001 0x3494000419994f2 0x6ae69a80008343 0x20d8cd3f0001) (w 0x354c00041b5989e 0x6ee1178000836f 0x20e1c2370001 0x257c00041cf847e))) (q (q (w 0x74e44d800083a3 0x20eacb9b0001 0x9d400041d79a8a 0x6ce0d9800083b3) (w 0x20edc28b0001 0x254400041dd8ec6 0x7ae6c3800083c3 0x20f6c7250001)) (q (w 0x396c00041ef9c12 0x7d6147800083e7 0x20fcce710001 0x33b400041fb9286) (w 0x80e156800083ff 0x2102c41f0001 0xaf400042098f2e 0x83615f80008417))))))) (q (q (q (q (q (q (w 0x210aca970001 0xb0400042179566 0x8961658000843b 0x2115c2cf0001) (w 0xb6c000422f9dae 0x8de16f8000846b 0x211ecfbb0001 0xc1c000423f9226)) (q (w 0x91e4b280008483 0x2125cad90001 0x3174000424f8632 0x94e18d800084a3) (w 0x212cca1b0001 0x13ac00042638b6e 0x99e513800084cb 0x2137cfbd0001))) (q (q (w 0xcf4000427598f6 0x9e6554800084ef 0x213dcff30001 0x154000427d94fe) (w 0x9fe1b7800080ab 0x9ca140c3730001 0xe1400040338066 0xa1e1c5800084e7)) (q (w 0x2145c3910001 0x3ab4000428f8526 0x7e00f80008527 0x214bc3990001) (w 0x16a400042a19752 0xabe1d28000855b 0x215ac3b30001 0x92400042b994ea)))) (q (q (q (w 0xaf641680008493 0x215fc44f0001 0x23640004097812e 0xb2e1ef80008583) (w 0x2167cc310001 0x37c000425b84b6 0x4fe09f800081bf 0x2169c8ff0001)) (q (w 0x26a400042d7876a 0xb6e208800085b3 0x216ec5b50001 0x120400041a7834e) (w 0xb86188800085bf 0x65a000c2570001 0xb8e0bf82579ae6 0x1ff2173c3870051))) (q (q (w 0x103413142e9809e 0x1d72175c2b50146 0xbb63d487ab186a 0xde76380370e7d) (w 0xd4a178cf350671 0x3f144bf835f0e1e 0x10142eb85c485e7 0x1e1417882f3032e)) (q (w 0xbde055800905eb 0x124414d83c30789 0x2e464a819704ae 0x92412c82a1020e) (w 0xc16044819685f3 0x924083824f05ed 0x309c1e7424f89fa 0x29cc179897f1f82))))) (q (q (q (q (w 0xac45b829d1792 0x13c161429d8bda 0x206147808085e7 0x1d1c5e680fb0e99) (w 0x216c2f9845508ae 0x14e41e387f30162 0x157415082590266 0x27c3ab82dd040a)) (q (w 0x944a240fb89fe 0xc1e7e2839505ef 0x1ff207dc0fb0ff9 0x13fc07d830984e6) (w 0xc2e04f87fc81f7 0xa840048fc505c5 0xa04185830d8252 0x99409e40fb81f6))) (q (q (w 0x9e209ec10f03f6 0xb6c12b8aaf00aa 0x52423e805d0926 0x8fc34f881d113a) (w 0x1b4c4838faf0576 0x15741c3813d01c2 0x1d5c0748273059a 0x3ec18587fd09fe)) (q (w 0xf6440a405585e6 0x1cfc0a4881d0daa 0x3f140e9875318c6 0x134122825700ba) (w 0x99607482f304fa 0x1d4c2c6857f02a5 0x1d5c3698faf0576 0x3ec185805504ca)))) (q (q (q (w 0xcec7e282f680ab 0x99607b812d0146 0x94202ac0550ff9 0x3dc03a81970b7e) (w 0xb6c11e8aaf020a 0x946074814900ba 0xa42166c07504ad 0xc22148c4670afe)) (q (w 0x19c27f8291003e 0x64416680f685ef 0x164442d81050a72 0x74c1424191809a) (w 0xa42142cfc50a72 0x6460c88285050e 0xc1a142c0ef1f35 0x216c0ee808f0e76))) (q (q (w 0xbcc13282850b22 0xc2c02a82f70322 0x9ca02ac0fb0502 0x1543a640fb943a) (w 0x1c4476f876c80ab 0x3ebc06883ff10f2 0x14e407086d3120e 0xb74177810500ba)) (q (w 0x27c2ae838701fe 0x195c798419189fe 0x1d24369890705be 0xe1c0c880e901c2) (w 0x1d2427f809f0aba 0x153c2f687fd003e 0xc220c8c2f300aa 0x1542a7819109fe)))))) (q (q (q (q (q (w 0x3a402e82dc8323 0x6420a3c1470296 0x9ca01bc055006e 0x1562a7805f09fe) (w 0x65c12b83c30135 0x27c2b38237042a 0x3c1c4b482868323 0x1814251803c83bb)) (q (w 0xbfc38a88290c3a 0xccc35086a30602 0x1f0c2e482bb047e 0xf63cf87e50fde) (w 0x3a422a83c705b9 0xe1c23c847d07f6 0x19a444e8147018a 0x117438e87130e92))) (q (q (w 0x126421f861d08ae 0x77401e87590b92 0x155c2ae855f03ee 0x1d5c124819109fe) (w 0x3440a2403d813e 0x174631874907a6 0xa6c00087850b4a 0x604f8f07050e)) (q (w 0x1b543f085ad0fa1 0x1d2422e82df103a 0x9240c880010f0a 0x1d2c140830d01d2) (w 0xdc04f8757007a 0x174173400185e6 0x19a444e81491476 0x1d247bd86df0daa)))) (q (q (q (w 0x43d584990f0a 0xf418680e90e96 0xdc12481910502 0x1cfc04f875705e6) (w 0x200c1ab86368003 0x3f422d849911be 0x2da4222847901f2 0x23143a583ff1e62)) (q (w 0xb7c33086631212 0x268c2ae838701a2 0x1d243a1873f013e 0x644000854f0bda) (w 0x1d3417980370492 0x874234885a8003 0x27c01b800102ba 0x160c0a940018586))) (q (q (w 0xd7c7db40378ea2 0x4141578a7d1f8a 0xcec3448da6807b 0x3dc096869f04d6) (w 0x252207cc2bb03da 0x3b6a07ec2490536 0x3c1c63f8a49025e 0x52614782e4828b)) (q (w 0x17ec0a083ff0fa9 0x3aac11587f9100a 0xb4c0e980f705de 0x414782d503b6) (w 0xbcc3f184ff013e 0x42f480010292 0x42f780010102 0xcc2a385b28003))))) (q (q (q (q (w 0x33c5d0838908f2 0x227438f87150192 0x1b5436b812b0d4e 0x6ea019c3ff0dbe) (w 0x17ca040c1970226 0x1ea064c001057e 0x25b41408201035a 0x1f416e40cf857e)) (q (w 0x1ff2095c1e304fe 0x1d4051819705e2 0x87c0bf801504c6 0x4ac27e896d00b6) (w 0x50600080c90196 0x6420d6c2bb047d 0x6ee12d8faf0492 0x2014143847d1171))) (q (q (w 0x27c01483870376 0x1a9c0d6889d12da 0x117442f86df0daa 0x1d0c0a082bf0e92) (w 0x3d0411980e301d2 0x1d5c064812b01d6 0xa4c6b98243189a 0x3a0c1e9809f1206)) (q (w 0x40f1896d04ee 0xec431940298e9a 0xafc0548aa10736 0x332448d896d1992) (w 0xafc4b6807b060e 0x3c1c14689288153 0x1ff449a80370556 0x2a407183070466)))) (q (q (q (w 0x1ec011821f022a 0xdb410082bf12da 0x40a080290502 0x4740b640298e9a) (w 0x97c03e80490146 0x57406482a902ae 0x59a01bc0010052 0x1260ac80cf0526)) (q (w 0xdc071816d00e2 0x4014815d0282 0xde4b680488053 0x2ea014c0290e99) (w 0xa3c0a4814f05ba 0x1dc169404992da 0x1c616e820500fa 0xa601480490001))) (q (q (w 0x4dc0c5885501b5 0x63409a87fd00f2 0x13c16480291206 0x87c00a848b12da) (w 0x4da024c0010196 0x1a743fe8967096e 0x1244ec82290446 0xb2410f80150916)) (q (w 0x40658029009e 0x804011807a8093 0x25b4140821f05ba 0x1240008077857e) (w 0x166c0d382688147 0x27c27f855703be 0x24c2a78253047a 0x25b413b82531d06)))))))) (q (q (q (q (q (q (w 0x3340544093806e 0xc0c50940bb8002 0x3c1c25a89290d9e 0x1ff450882ab126a) (w 0x153c11982bf0e92 0xdb418381150176 0x3a402480290126 0x334075800901c6)) (q (w 0xda049c0010146 0x4049815d0092 0x42f780288003 0x3f042d187fc8003) (w 0x277c512835b079e 0x102c12580f3115a 0x17cc084804f0002 0xbe43fe4029856a))) (q (q (w 0x122a014c04f0052 0xd8c1e788cb115a 0x3f142f983751672 0xd4a014c0010052) (w 0x122a024c8bb16ce 0x122049c4ad080a 0x1e1417583db1f8a 0x16c027830d09fa)) (q (w 0xa22024c0010126 0xaf2049c1990b7a 0x325414582730b86 0x7467c82c7040e) (w 0xa8411d809304fe 0x27c16e82050406 0xa84171401d8002 0xa601480488127)))) (q (q (q (w 0x18ac2768b8f0be5 0x2ee14d8de88147 0xf0c0518273192a 0x80c2ae82250542) (w 0x32627f809f05ba 0x22aa067c0010ffa 0xf9c4fe8cfd18e2 0x3242f980cf01b7)) (q (w 0x29aa08ec0010052 0x168c61285790892 0x3f140e38fc102c6 0x33c1f381fd1926) (w 0x42400080290192 0xa840cb411d823a 0x4cc78380fc8257 0x4d606d85f28267))) (q (q (w 0x209a09bc0010192 0x2f346778929016a 0x2d60fe805d0e86 0x4cc09b80fd0466) (w 0x4064811d019e 0x1d40db40cf8052 0x37a429b8ef4823b 0x4740cb8f350267)) (q (w 0x1e14084809f0052 0x47606780010616 0x4ce0008133129d 0x4ce0998fc103f9) (w 0x4241858785023a 0x33c0148001013e 0x4de140830c823b 0xf3a067c0cf023a))))) (q (q (q (q (w 0x1b8208ecfc506c6 0xd6c4e98fc10de2 0x36c649844903fa 0x17cc08e82b50156) (w 0x27c000830b07ce 0x33f42f940db819e 0x425887fd13fa 0x12c0fe4141809e)) (q (w 0x2ac05380010ffa 0x12e0a080cf009e 0x94c557859904d1 0x7fa0a0c2db1ae6) (w 0xf0c05184ed098e 0xa5c2f98b8f0282 0x8942ae8273027a 0x346c22a40a389fe))) (q (q (w 0x240c2098131078e 0x335408e8acb17d2 0x28c1f381f70be6 0x42ae8c2b044a) (w 0x2051c28109fe 0x3c1c05a411d826a 0x1ff408e80fd0466 0x36c06780010146)) (q (w 0x6b47d7404b8096 0x23b43a340b58da6 0x22408982570a72 0x12c04f804d05de) (w 0x9e206dc81d0d3e 0x3dc092802d098e 0x94439f402d825a 0x43a9802d01b6)))) (q (q (q (w 0x13c140804b019e 0x3ec71240db813e 0x1da207dc0db028e 0x3bc24e876d0afe) (w 0x241c5ff80b5017a 0xcaa05ac2ef013e 0x1a7c05a40bd93d2 0x198440e89090e2a)) (q (w 0x13c06780e901f6 0x1d1a05ac0db0eae 0x1d43a182c701f2 0x12c05a822f01ee) (w 0x2d6070809f0eae 0x23c06dc187024d 0x3c1c64a807501ee 0x9240c880790176))) (q (q (w 0x12c000809f016a 0x386557807a816b 0xad207cc0b50ff9 0x34c08480ab05ea) (w 0x3dc401e818681a7 0x34c0998001009a 0x42407c80790f0a 0x13f402580cf0002)) (q (w 0x9f4163403d816a 0x2dc5de89d2809b 0x46c12789a50906 0x2ec3c28c9500ea) (w 0x2d427e803d01f2 0xf602580cf0002 0x166c025c18709e1 0x2bc2ae8225090a)))))) (q (q (q (q (q (w 0x27c0e7876f1e0e 0x73c0268efe816b 0x19c2f9801d015e 0x32200ec09f007a) (w 0x7404f80010146 0x7404f8136803b 0x19c00f8006809b 0x65c7518346800f)) (q (w 0x27c122827d0386 0x90c01284968147 0x28c77f81d31f8a 0x27c01e815d0002) (w 0x3f5200ec04d003a 0x19c2f94025849a 0x5cc51c404d807a 0x2de0ae82b90147))) (q (q (w 0xdc426284e516ed 0x3bfc064c06702ba 0xf400e8049016e 0x28e2024c04d0002) (w 0x39c07040b7815e 0x4541a28c7d1f82 0x5740b980b700ce 0x3bc51c40cf8002)) (q (w 0x90405b80cf04ca 0x2de0ae800102e6 0x2dc77f80af0191 0x4140804d0092) (w 0xba00ec01d007a 0x3c1c05d402f82ba 0x5143fe403d80aa 0x7404f810900be)))) (q (q (q (w 0x92401581448093 0xf601e80008057 0xac00e80490ffa 0xae00e8049007a) (w 0x1574112803904e5 0x13fc3fe809f040a 0x5d414e82f8807b 0xf4000801d009e)) (q (w 0x1265f7877a807b 0x2d40ba877d1709 0x400e803d05d2 0x18ac276403d89fe) (w 0xb74101804d8786 0x504026802c80ab 0xe5c4f8856f00aa 0x1574615822504e6))) (q (q (w 0x13fc000801d013e 0xb601e802b0ffa 0x27c4308860d00c9 0x9e41fb8186809b) (w 0xef40c3405589da 0x15426388b309d2 0x740268deb1e9e 0xae016802b0002)) (q (w 0x27c05d82a11929 0x2a846448a2e809b 0x34dc3088b4480ab 0xf9c02a8db113a6) (w 0x185c55c81d680ab 0x7dc4e984c10866 0x894235804d1876 0xb0c04f855d1856))))) (w 0x400e83e70b72 0xb4124803d09fe 0x7600e854f0056 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873774),(3,139103321702433),(6,1139547611097555158),(7,9298244509318241714318),(8,131951059886096),(9,8670983125174760587310),(10,1728663),(11,105563586428961),(12,139104395567159),(14,126456052301870),(15,16980295873),(16,438268557303517604303000043549),(18,7084346954357848522785),(20,9150621008882971131950),(23,8892344059007882084385),(24,1085473625216540718),(25,480499473612541301117799788218527395348511),(26,819742553691799585),(27,8486484158691457359918),(28,626469296813802820954270023795),(29,2332739578539458082276755523690528),(31,27808651527870649867649046),(32,123155772473377),(33,4594123668199524474959420227150868515209469984),(35,581898011617301592982373523478),(36,9298023791149957226526),(37,68010194857569609493741712),(39,129208053096494),(40,15717511525130361974661126),(42,623997044324487281515031118038),(43,86867928424477),(45,1794187),(48,12282405043),(51,1761313),(52,5132063720829809780786535752163375),(53,76473708761182573486661777),(54,12148170899),(55,127007552839815),(56,1058446528417579054),(58,12148170866),(59,8486484158691390210094),(60,132503366148142),(61,70730646931632089155584134),(62,87420772081710),(64,1139509673046728750),(65,12953559221),(66,8892389113150192492702),(68,16980091061),(71,12685058205),(72,1581239),(73,93468824289326),(74,34760011924706101771321366),(75,1040426082593824814),(76,15772000427),(77,1139543212648169641),(78,1121520015159574561),(79,15771983918),(80,9335137998015349260457),(81,68009198517198155231379489),(82,71032472540121490766577779),(83,14698111115),(84,626468390525334036895602130990),(85,14698111123),(89,296752146233715724539042364193283535798300),(94,623994322433409538252004884624),(95,7121258451406152687760),(96,66498779238556251163148428),(97,1085491218207735953),(101,14698143899),(102,10671579275),(106,136904298455197),(109,41875712501564687424706402668814499984),(110,10537361547),(111,1085496166010060846),(113,10671595675),(117,10671579283),(119,12953559197),(120,10537361555),(121,1139534415481421978),(122,5030631860631401515556407588683806),(123,12617924778),(127,12617859226),(128,123709756268701),(129,12617924762),(130,16980091037),(131,11946770586),(132,11611234350),(133,11476754478),(134,1058466319694028947),(135,16980123837),(136,12282388627),(138,12684976283),(139,10671579270),(140,11812298798),(143,129205569691802),(144,139103993299117),(145,614091105900270054031100485789),(148,93468824330354),(149,94569409872026),(150,12617859219),(151,12953559208),(156,544755278406032920444406988938),(157,9187564045425270505632),(159,16980435137),(161,132504440004753),(166,103364831731866),(168,103365905563694),(169,136354475065433),(178,1139547060938580083),(180,129203757498414),(181,864778000343892001),(182,85771571437601),(183,36574286156377732552253472),(184,792358098593123057195991621664),(185,1013416029769048110),(191,95118091730990),(192,118208238706835),(194,12416622746),(198,846761402475528238),(199,100617327837352),(200,1139543212647874606),(206,58490798723040213455458141154419326990),(208,12617703571),(209,139104396075227),(210,100616656707630),(212,127004935774254),(213,8043694750227223527580),(215,127004801294382),(216,869292596027170963),(217,57128497300358411217584175),(218,120410080772243),(219,139100369076378),(220,1053936882281431087),(224,7084346956007787855919),(226,106394143082156856221294624),(229,74961924229779896350793863),(230,97318256042030),(232,14698111110),(233,10537361542),(234,12684951709),(236,846777345595457582),(237,8670793958046955520046),(240,846777345595490438),(241,8671005642624014049326),(242,74962293200720958181818536),(243,103915459821614),(244,539776617324822450294512418842),(245,123707675893917),(247,9298023803246062305434),(248,8892380109248801128494),(249,12953313437),(250,1053940179675463727),(252,129207784521867),(253,846776797584769139),(254,76171477306278366437712014),(255,71032730812568864195575854),(257,129205233991726),(258,129204562903086),(260,120960977617055),(261,1058470168857100334),(262,98966717947950),(264,101716235460654),(265,42041866001037801945564245711974719535),(266,139104060088490),(267,129207314743453),(270,1085496715765874734),(271,87421510402094),(274,129758144512046),(275,70126220951338424229871793),(276,114359343833134),(278,579425459663930083708394061870),(280,1058469619772219438),(282,9298244509318241452078),(286,129203958825006),(288,12953428014),(291,8670789457197181001843),(294,97318121644078),(297,129204428587054),(298,1085468126920122414),(299,810742502336348206),(300,819748601005752435),(302,4126059831970073725397927969633190445918314540),(304,132506654679185),(307,1139510772894089331),(311,139103321907373),(313,1135039063265132590),(314,8043627186336402997391),(315,8670866018390040985646),(317,132504104444049),(320,126456052146222),(321,819754100241612915),(327,1499271),(330,9335106470618532126928),(332,1040428280677720110),(335,616564265563687257995042103411),(336,12148097178),(338,1042382087327481035551121268767),(341,138554170458236),(342,8080637785668333068403),(346,94018043166766),(351,14429708334),(352,10738720907),(354,1058469622188318854),(356,87971601793070),(357,8523359626942741372974),(359,123705729720470),(360,579423642696077408315296374816),(361,100617327558790),(362,129207784005678),(363,12147990675),(364,120410953302163),(366,129202952192046),(368,1058445979601313907),(370,1117019163707097185),(374,7140032177225303954452694742515744),(381,1085494515199189038),(382,127005002620974),(386,139100905898152),(400,3568463638731180204319252985784975656311185440),(413,93469629628462),(421,1085494518957285422),(428,5132063720829809704225341080231983),(432,9335106470618532085968),(438,70730646931614498848759854),(442,120410080493710),(467,1085496714423746606),(470,13758939278),(476,19647258430245742634549270),(479,1040424983082360878),(484,16107626543),(485,123159664336943),(490,1040437628204556334),(493,1035951624051933389),(502,704545),(506,1085497268072161425),(536,123709622460565),(539,73753367318046587032838292),(547,123155771564063),(562,1843415),(564,132502560841774),(568,136354476007638),(602,104576695600647841765367834),(605,71780847373202465530526658330112622624),(610,123709554950301),(616,1135030266232520860),(617,1085497817425354950),(619,76170591763467142023053466),(639,15436898419),(640,15705333875),(649,72846488553457116522037415),(668,9731956782),(669,76171219033846935658741932),(677,1053963823471001798),(679,2039922),(684,299607786041985620508739362830),(694,8670987648570161209459),(697,1932167391618990112),(699,9335151511563211866284),(701,9298240006267967348906),(711,10551929453568162258958),(712,1008911880251736097),(713,132506923581645),(744,15033958433),(749,9335137998013873062076),(752,1135043461982355571),(756,1499250),(761,1117019165787865203),(778,1884207),(797,15235178663),(803,3449143),(808,3481873),(812,1053962172861079694),(815,26297162157928485549760538),(820,3547423),(826,41210611604507597074156980532410581022),(838,11437499269896189689875),(851,3547457),(856,124829265238709666251997271),(864,284755528881373903497283764246),(867,8302030249094074728481),(890,9298276029017134923869),(891,3416435),(892,41874373565388964303945757211415248928),(898,129207314825370),(899,36574286124867380446691360),(900,138554573144188),(901,1085494517749522601),(904,225331384312115152915699851293),(911,3383667),(951,132503030603822),(964,1058466322378703002),(969,87971601793169),(974,9150593984536427307062),(983,11806461178467179749408),(992,69955653855569445169670854628402978838),(1001,1040455223813562570),(1004,9298276029016866521177),(1005,9150666047630171045977),(1007,8053899350),(1008,12987070831177367224352),(1017,950359589014364275),(1022,16108044518),(1026,1135030266030686301),(1027,1917041),(1035,14832836817),(1038,3383583),(1042,129206374768782),(1043,19647110820264355939139598),(1044,3449209),(1069,1008911880251637793),(1083,1139543212648317130),(1084,19647258394216945615552526),(1089,132506252411040),(1102,3383643),(1110,123709890978001),(1111,139103322177696),(1116,623989487689375270816709279792),(1117,15101231313),(1118,1445722008624758840),(1119,2629943),(1122,3449175),(1123,36573843362474465589395478),(1128,8539508527287539113596986302324758),(1137,1035939524524425263),(1156,3416411),(1157,871585958248666644077842006032),(1159,1445770385861312544),(1162,132505379463303),(1164,131957100101662),(1170,1966314),(1171,8265123215508995563547),(1172,128658297061440),(1178,128658296766492),(1181,127007552815239),(1183,11806208971939372072977),(1184,1085497268139286727),(1187,3039553),(1190,9335137989766931775669),(1193,37783211921949166198521888),(1205,9298275992726473170974),(1206,10671480878),(1208,13959880839),(1211,136343804387383),(1215,16174973137),(1219,87971601760391),(1224,1139543212648317098),(1232,309521584070616983103435628576),(1233,2040035),(1247,626472622134709627167352127603),(1249,1013430327044579443),(1252,1085497268072218825),(1254,1013416029702013078),(1260,91819892490375),(1262,26296202859673312393682958),(1263,123709890977992),(1265,9150598488137800417440),(1276,132506252296390),(1278,9335169526510873321587),(1283,1117016417008984224),(1285,9298172442926029996188),(1288,128658297274458),(1292,129207314809030),(1294,1859799),(1295,16926990841650492131688462),(1303,9298244509318241820880),(1308,86871888756769),(1310,13959913611),(1321,9150593986729276547159),(1323,15975443353523779272733),(1332,10551929453568162258970),(1350,98416425255046),(1365,309521584070549411513952870417),(1371,9150593986731289845789),(1377,12765709898993713274909),(1378,1139543212648267957),(1385,132506990485703),(1397,309521584070553915114050027549),(1408,67706967170390784734363792),(1424,8154433776309922652310),(1427,87421711761553),(1443,1139543212648243404),(1446,1085497268072095913),(1449,262470794490314688281878716443),(1456,29319808829438021958082586),(1460,12618090910408166268950),(1467,74962034905763282190729376),(1480,1049465718582886446),(1491,123709890822301),(1493,136355147202680),(1503,9298023790046486437952),(1506,124807925784691),(1510,136352328237113),(1513,127008626122806),(1518,132506654949577),(1519,1040428282355720238),(1528,132504708784326),(1530,9298023808193931870364),(1531,9298023808193931911324),(1533,8633778867209890963487),(1549,117659959222411),(1552,127007552954503),(1554,1049465171377447046),(1558,12617969311018801094687),(1562,106390084357094681826557981),(1564,26296202859679909463449614),(1585,1135026963334570077),(1587,8892344070006086434985),(1598,869298094256513184),(1609,74962293200719308108988614),(1610,132503232192558),(1611,1139540462124204220),(1615,16175161549),(1620,1139544862318485692),(1622,1085482419967213724),(1633,136354475982937),(1648,129207314366606),(1657,1013410532143898771),(1660,96768433111086),(1667,132504641331335),(1673,846818694760842776950768074774),(1677,8043492070650799120522),(1693,131957100298294),(1694,8265136746105329164432),(1707,15705358383),(1711,1916975),(1723,1013416029702013070),(1737,129207314808967),(1762,132506721984657),(1763,129207382007955),(1770,132506252083360),(1780,132506722246832),(1790,7505115550092362133623752429551632),(1793,96718529974000387191210001),(1797,9298140877039728304144),(1800,96768164479022),(1802,309521584070576447957808676896),(1805,131957100593242),(1810,117659959279639),(1815,792356585258722879859044245536),(1820,128104447197230),(1822,9298244509318241558704),(1828,1139547611097555148),(1836,1966127),(1838,9298275991627162722397),(1847,136355549888632),(1849,9298244509318174482601),(1856,1711506404114399292),(1857,114362498146350),(1859,16108011567),(1866,138546586230899),(1867,1499238),(1876,87421510402183),(1881,118208171556999),(1885,131957100380224),(1890,123155906691105),(1891,123158188507169),(1897,132503030833198),(1916,11807033199941621514272),(1919,105563720744993),(1923,132504104607790),(1936,14026940463),(1939,1013431425482104974),(1944,12765664862997775466522),(1946,132503030800430),(1952,792727003308638254),(1953,93469629595694),(1955,136905037275306),(1964,12765664863547799822362),(1965,26297162157928485549760526),(1982,1135037413930401981),(1993,7505105637502890508614596360028190),(1996,12987642854850899345440),(2000,9150449851754554531870),(2002,8043428983966091583535),(2009,1892466),(2016,97318255845422),(2018,9597673518),(2020,105562780213279),(2024,9298194926832661831741),(2029,129207314342035),(2040,129207314210897),(2042,8892398125847408066731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa600e80cb0051 0x79c139863b01ed 0x3c9c1f382690242 0x5a411e82531d06) (w 0x5f44b6809f04ee 0x7f43fe402b82f6 0xac1b681150152 0x25b4140803700ee)) (q (w 0xa6014801d0002 0xe454689cd17e9 0x814101810100fa 0x78c03b820b05ba) (w 0x268c2ae8f470a9e 0x27c014801d0002 0x32c0158036805b 0x400e81e3005a))) (q (q (w 0xcac0c2829e8057 0x3a0c1148379031a 0x82407988ad13be 0x153c6bb801502fe) (w 0x25b41648077043e 0xa400e800101aa 0x2a402a87fc802b 0x415f836d022a)) (q (w 0xac00e80cb019a 0xac200ac0150052 0x346c0cb81a50422 0x27c07b81050112) (w 0x11a40ea80da803b 0x83c00e827304aa 0xb5416981db01ee 0x17a427f85ef044a)))) (q (q (q (w 0x41188091009e 0x1ff400ec09f002a 0x101c79a8c668053 0xae07980890102) (w 0x7f47be8fc10b45 0x41c1ed82b50056 0x16c0ec82d30bf6 0x41f38015051e)) (q (w 0xb62fd80148057 0x1ec6128fc10b49 0x54147810b005a 0xb600083e71926) (w 0x1694769818f020d 0xac016825503ca 0xae00083e7002a 0xac01bc5ef0029))) (q (q (w 0x1cb201cc01d0052 0xa3c15a403d9bfa 0xb400a80390156 0x3da016c01d0052) (w 0x1692026c26f060a 0x28440f289350042 0x11400480ab01e2 0xaac14781fd07ce)) (q (w 0x740268bab1252 0x954048802f0072 0x401485e9005a 0x32547a0401d802a) (w 0xa400e80610222 0xdc01c8015005a 0x5403887fc803b 0x3340094021803a))))) (q (q (q (q (w 0xa3c116401381d6 0xa606680cb057e 0x401080130ff9 0x1c4015801d002a) (w 0xa2010c01d002a 0x400e80210026 0x201a000c037002a 0x14f2009c753040a)) (q (w 0xf3c291837f1c72 0x560d783651f8a 0x65a00ec09f1249 0x41ea82a10482) (w 0x389443c4021803a 0xa63a480f50e8e 0x1f043bd86a30f5d 0x22bc22b87431872))) (q (q (w 0xa45e681871c4a 0x93438285f70e92 0x4140408bdf0466 0x1d5c010826b0002) (w 0x80c17782dd00ba 0x7412c82a10fe6 0x1f04331402b8026 0xde5e68c38805b)) (q (w 0x1e343d789471f25 0x1d243a180370ef6 0x1d5c13587050bee 0x80c17782dd00ba) (w 0x401582a10fe6 0xae010801d0026 0x246469d85591d75 0x24c177803780ba)))) (q (q (q (w 0x17dc3a4875701fe 0xac010801d0002 0xe6133812a8057 0x80c29c81d502d5) (w 0xac010892505ba 0x1140128bde808b 0x7400080210056 0x6bc08c80088043)) (q (w 0x81c094800119f2 0x96010801d01fe 0x940cb81a90675 0x8400980750252) (w 0x40a009c001003a 0x39cc0cb812f0062 0x4240098001027e 0x7c41e7401d813e))) (q (q (w 0x6bc1b28fc50a46 0x9617687a08043 0x1d843e286d51869 0x163c2ac881d0fa2) (w 0x1dec4b5816e8057 0x384402e87570056 0xbbc71e85250a2e 0x2efc22e8e148057)) (q (w 0xaa018c7d10f8a 0x14041a5819705ae 0x3852015c109013e 0x1d743ce87a1094e) (w 0x148a022c7a90f56 0x14541e7404d9282 0x3df4026859d009f 0x3f040e68375071a)))))) (q (q (q (q (q (w 0x112026c09f0002 0xd2c0cb82d70056 0xbbc084809f0a02 0x3df42d1402b8e92) (w 0x13401583e71386 0x8415a801d0bee 0x4009809f0a02 0xaec49383b8809b)) (q (w 0x34440280310df2 0xffc076865e8063 0xd5401887ed0ee2 0xac33a8fc10cb2) (w 0x65c16b8805008a 0x1d2417781090696 0xae04f85010bee 0x168c28a84d31ef9))) (q (q (w 0x3a02ac3e71bd2 0x1547e086590a2a 0x40c026802b07ce 0x6dc01082b5003a) (w 0x1404000834b032e 0x3e0848013013e 0x3a00eca531171 0x65c01082b500da)) (q (w 0x42400980010696 0x216a007c09f0a02 0x57406f802f00f2 0x3e009809f001e) (w 0x32541d3856b0a25 0x4c17d82a1032e 0x112015c00f0002 0x254a018c7490062)))) (q (q (q (w 0x1e344b5875b093a 0x1163bd8fa10efe 0xa8464a8b911c79 0xe617d803901fe) (w 0x1e843f084990065 0x4a019c7490f3a 0xac00780010072 0x1f6a007c0011f66)) (q (w 0x198c75d82a505a2 0x4e3a48d3b14d2 0x1d0c068802d14d1 0x22ec1b0802b88ae) (w 0x1d2400985770bba 0x3a4009c73f0bee 0xad405581150212 0x3c04f8501002a))) (q (q (w 0xfa016c001027e 0x1c2470d83ff093a 0x12d201cc7491c4a 0x19843848e1b1212) (w 0xe448c404d94d2 0x3c4055802d0e7a 0x17dc7378015056a 0x3a404f85010002)) (q (w 0x13469d402d801e 0x26fc01cc73d1232 0xad405580f1005a 0x42fb8749002a) (w 0x3c08a810901d2 0x1642016c09f0a02 0x1e000813f000e 0x3aec0ae80a30e99))))) (q (q (q (q (w 0x1cf402b891902c2 0x400a82b501e2 0x3c016809f0a02 0x2ac01082b4802b) (w 0x27c280800f0002 0x54c3e0402d802a 0x13653480d10cc6 0x2f4c3d083ff16c1)) (q (w 0x140c026879f0eba 0x2f744a6404d8e92 0x27f41f3839b052a 0xffc22e8b6080bf) (w 0x1e2c3bf875b0f02 0x3a409f805f009a 0xd2c0cb81150216 0xb42fb87490212))) (q (q (w 0x140401082b501e2 0x3c0008015013e 0x62428a853a809b 0x3c1c65682350b46) (w 0x294a02fc00101be 0x198c3e089091eb2 0x18653480d10cc2 0x1eac3cf80330f35)) (q (w 0x1d2440280610f4a 0x152c28a8a2e8067 0x12e1f3804b00c3 0x201401980490ce9) (w 0x3c4026805f0096 0x842fb82b50e92 0x424074800100f2 0x5404f8501001e)))) (q (q (q (w 0xa6415a4021805a 0x164442d80f10ede 0x840ae80df005e 0x27c0078001002a) (w 0xa200ac0011f66 0x65c02e8bdf0466 0x4fc177808904ae 0x8600a800104ce)) (q (w 0x6ac19d8bc507a1 0xa60ff812d04ea 0x1a8c22b87c10e85 0x61c3a38ef9115e) (w 0x17dc3a480211c4a 0x65c29c8bdf0466 0x4fc133808904ae 0xbf40e881d30052))) (q (q (w 0x8600a800f0002 0x2f41ea8083032d 0x3d0c67c8539040e 0x84016c57b0a3a) (w 0xbf40e881d30052 0x8600a800f0002 0x29c019c2fd0011 0x3c024c0010156)) (q (w 0xdc12b404b802a 0x1d5c09f82670112 0xde17785f70e92 0xce07880dd0065) (w 0x17dc3a480370071 0x99c00989be806f 0xcc01b8757027e 0x3a400a80210096))))))) (q (q (q (q (q (q (w 0xcc01c8001001e 0x3a400085f70e92 0x12c0108015001e 0x8613381908027) (w 0x201bc5f70001 0x282c4f140338066 0x74423483e7030e 0x5400082fd006e)) (q (w 0xc40224039801e 0xa4177812f0072 0x74401080370066 0xbec00782fd0eae) (w 0x8600080150026 0xce2b38215032d 0x7600e88051eb1 0x2201bc30502a1))) (q (q (w 0x854096859b147a 0x99c01b8c950112 0xde00082fd05f6 0x4bc02280550061) (w 0x8417d815105de 0x4c3ab80370092 0x542fb82fd03a6 0x13b201cc00f0002)) (q (w 0xc41f380610056 0x1d2407482ef008a 0x3d0c29083d08057 0x74c01582750356) (w 0xdc01c8f070bee 0x3c17e87570092 0x8400080150026 0x1c01680288027)))) (q (q (q (w 0x417e81d103a6 0x5cc0088bfa800f 0x15c48c874d02be 0x1c0ae81d30e7a) (w 0x4c00a800105fa 0x74c77f4007801e 0x3c00082fd000e 0x216a003c013002a)) (q (w 0x87406f4011805e 0x1dbc0788f408043 0x8401780110b22 0x3c009815d000e) (w 0x17e40008fb3002a 0x17ac00040078002 0x25c7d94007800e 0x1c0008109001f))) (q (q (w 0x25b40f380fe8023 0x1c00882bf0596 0x83400440138002 0x441df80130252) (w 0x3a008c0070002 0x1c0008011032a 0x4241df80088023 0x1c07580cd0002)) (q (w 0x1c0008011001e 0xa8a003c6150003 0x1a32007c26d056e 0x6141a04011818e) (w 0x15ec0fd40138106 0x6844b888e2802b 0x25fc2f98ad31642 0x10cc7248b4706a6))))) (q (q (q (q (w 0x454319862f075e 0x44c8856710ee 0x357c000402189fe 0xae09f87468053) (w 0x198c10c8647054d 0x1a016c14b104e 0x17ac003402b8056 0xc62fb8006805f)) (q (w 0x2ada01bce590001 0xd5401f838713f2 0x1dc47ad80ed0e22 0x5c43f6832107fe) (w 0x4fc2c7881d0d3e 0x22fc77c403981a2 0x25dc110821b054e 0x2242ee8ca8808b))) (q (q (w 0x9841fa819706a6 0x1262b38739104a 0xaec0b888bf054d 0x17403182210092) (w 0xdc00c81a30072 0xc43a480d10056 0xa4000873f005e 0x138200cc743000e)) (q (w 0x116401f847916a6 0x1143a3402b8932 0x1d1c4bb802c8073 0xc43a480d10bd6) (w 0x2016c0070002 0x26843e740398072 0xe201fc7c30f8a 0xc43a480d10bd6)))) (q (q (q (w 0x1fe2016c007005a 0x1ba01cc7d9033a 0x1ce4022c00907d6 0x71402287308093) (w 0x2c02022c05b0092 0x8cc10c89dd0566 0xe4c5ee82170002 0x1b540558045010e)) (q (w 0x1262f5858f103a 0x39740048ff109c1 0x142023c05b008e 0x972025c26d04e2) (w 0x66c0258a1f056e 0x142025c053033e 0x2c4ee8011037a 0x234045804b001e))) (q (q (w 0x242e48d9307a6 0x12402387f70ece 0x135c0558039008a 0xe4c02d8bdd042e) (w 0x17ac29f85030002 0x1bdc00c80d1193e 0x194433186470cc2 0x163c40e86d50cca)) (q (w 0x1c01b85f70e92 0x1f645b4400b805a 0xffc015400f8fde 0x1984484845b14a6) (w 0x180a008c81d0daa 0x172430384bb037e 0x445b484df0fda 0x198c46288290cd2)))))) (q (q (q (q (q (w 0x344a008c81d0daa 0x2c007801102a6 0x17ac29f85030002 0x198c462801901a2) (w 0x1c2fb87490b1e 0x115c0c184c48017 0xffc5618b690e7a 0x2c04287590e96)) (q (w 0x19843318909118a 0x1d2406880190b1e 0xb400380370bee 0xfac0278dc48017) (w 0x2c02e80630e42 0xdc0038001005a 0x1d0c39f80011abe 0x3e45e83368017))) (q (q (w 0x7e2005c5f90015 0xfc3e84011872e 0x161c005874e8033 0x9ec762400b8002) (w 0x3b1c005402b888e 0xe60828212805b 0x30b42c38e970e85 0xe1c23c86cb118a)) (q (w 0xddc3a589f907fe 0x278c22b84930966 0x220c04e84f11dfe 0x47e483eb005a) (w 0x2c1f6806702ba 0x1534113402d806e 0x17ac0918bdd1392 0xddc6ea809100ce)))) (q (q (q (w 0xf9c2788ba70702 0x28e4003815d1106 0xf9c06184f10d8e 0x57401b802d0056) (w 0x6e2005c73f0016 0x7d412c8283032a 0x2c12380088057 0x1cc69e8154805b)) (q (w 0x3f6c1c98dc7036a 0xf0c1ac403f99c2 0x2874035815b10ee 0x176a022c5f701b2) (w 0x2a340fa4047820a 0x2342024c00100b6 0x38ba025c0c51986 0x24ec64b83eb05de))) (q (q (w 0x40108567001a 0x136005807f1a0e 0xd941ee839b07a1 0x54c383404f9276) (w 0x200c15d85c90932 0x1e8c3e387f11002 0xfc02285f70fca 0xdc005802d0bda)) (q (w 0x355a028c0010b0e 0x14600080510bee 0x17ac000858702a5 0x26c4878e2e80a7) (w 0x18cc0cb82ef04c2 0x65a02ac567158a 0xbbc0448e2f04c2 0x10cc36f8ca90d4e))))) (q (q (q (q (w 0x15424984cf09be 0x1d1c64f816500a6 0xdc2f580010072 0x1ac43a540398e9a) (w 0x14e26f86d507d6 0x38bc181803b0fdd 0x2cc36f86a700a6 0x64631815309be)) (q (w 0x3a5400740538e92 0x3e37a8e0b0472 0x1b7c353893f0e41 0x330c5e6800f09be) (w 0x642c38053164e 0xe43a687490b0a 0x401b800b0bd6 0xe600685f2801f))) (q (q (w 0xb401f800f0e9d 0x14400085870016 0x3e00085850ea2 0x17bc2fc82e50fe1) (w 0x3e00780010b0e 0x1b6401fc04b0f3d 0x1d240628f990d82 0x1fdc1ff88c68097)) (q (w 0x304249804b0fc6 0x14942988197011e 0x148c0a98bcd0032 0x1d2406289d90bd6) (w 0x25c41e98eb3051e 0x16403f81570316 0x8c0a183510006 0x11c2a9874f1d52)))) (q (q (q (w 0xac12c80a505c2 0x25c40a183d10316 0xa3c0ab89150046 0x341c03f8ea91d66) (w 0x2c0078003000a 0x42c28587006e 0x3e08b800a8007 0x724798803f004d)) (q (w 0x1a8c28e80a1113a 0x1344c880330d3e 0x5942ed8747022a 0x24ec68380cb01d2) (w 0xd941e883870bd6 0x17dc147874900fe 0x2c0018037001e 0x747988fa4804f))) (q (q (w 0x138470187f6803b 0x1a9c36a80251216 0x6400e86cf113a 0xe1c3a48027100a) (w 0xf4c1f583d1051e 0x24ec1b285eb0bee 0x1fc07180cb01d2 0x42c28003001e)) (q (w 0x200a00cc00b006e 0x843d187df15d6 0x38c3b484390bf6 0x10c52b401d8016) (w 0x3f4422d86cf113a 0x1e8c01d8f591006 0x7414787d70072 0x164c24d8353082e)))))))) (q (q (q (q (q (w 0x1f943e387f10ed2 0x32c074801909fe 0xc0078d0701c6 0x2c00085870b0a) (w 0x13c6ab4019806e 0x32c007807f0032 0x2c0008003019a 0xb62001c5d1006e)) (q (w 0x5e43c9400f8726 0x1e2428d84fe8033 0xe4c26b834d0ada 0x10dc385401d803e) (w 0x2e405681970bc2 0x1c6c740402180da 0x65c5a6855f0ae6 0x8408182ef0106))) (q (q (w 0x54c23885810ea6 0x47c00085030bd6 0x7cc00e880509a2 0x2c0018031003e) (w 0x244000802d0c2a 0x4c0cb401d8006 0x72c1bf83f9169a 0x47c00c85eb0a46)) (q (w 0x154c1d6897113b2 0x3aa401183d10aa2 0x1412c861500fe 0x2440058001003a) (w 0x7a2002c0290006 0x1d3a009c7491986 0x1d34009801d8bd6 0x38c00f88050b0e)))) (q (q (q (w 0xc400280e90196 0x16001800b0002 0x3bc05f8c7d0361 0x57404880350082) (w 0x6c1608019151a 0xc005815502ae 0x5b2009c00502ba 0xf2c04a40199e42)) (q (w 0x3144b880190fc6 0xfb40ae8117130e 0x32c071880501d2 0x140098067003e) (w 0xe000800b0006 0x2fd2002c17b0f25 0x7ec2ab80150ad6 0x200a009c2a1020e))) (q (q (w 0x1ccc02282391556 0x20043e387e50ed2 0x3c2f685871d0e 0xc00280010bee) (w 0x309414f400f8016 0x7bc2f98a19030a 0xab43e988ad02aa 0xe4c6e38fdb0172)) (q (w 0xb4001800b0e0a 0x40068358802b 0x37a2006c00307ce 0x7ec0098bf70a1e) (w 0x3fd2009c2a1020e 0xf9c6f485a30a2a 0x1d2c555873c8033 0x9ac01e87570eb2))))) (q (q (q (q (w 0x64c34f81ef0e3e 0x6411981c11df2 0x17cc3a380130132 0x1d4c0068015003a) (w 0x400785870b02 0xb40058003000a 0x220c22b87c0801b 0x160471787530d46)) (q (w 0xbbc06287490e8e 0x35416287430302 0x340bb81eb059e 0xc0028001005a) (w 0x17e427f40058016 0x1a41e4400d8022 0x33cc06b81b303de 0x3416981e10012))) (q (q (w 0x2c00080050bde 0x3962002c0290006 0x3aa44b8800987ce 0x14001800b0002) (w 0x17ac09d8e86800b 0x2c001817d0002 0x3400489e2801b 0x604087810d1416)) (q (w 0x401681f3029a 0x35dc00d817d0122 0x26001800b139a 0x7d2006c4650005) (w 0x340728c1b0162 0x6c04880010012 0xc00589cd1aee 0x140ae87928013)))) (q (q (q (w 0x167a006c00b0012 0xddc1c08bf10aa2 0x39641f3888313c6 0xb045468107005e) (w 0x6c03380030002 0x140ae815502ae 0x4e2000c00b0012 0x281c5bb88170862)) (q (w 0xc00b80d5098a 0x6c024800d00ce 0x574160815502ae 0x40058009000a) (w 0x17ca000c00b022e 0x30841e78363051e 0xbc005800100fe 0x3ecc001803707ce))) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h95 h103 h111 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1103 82),Z2091,Z3087⟩,⟨(R u103 Z345 103),(R Z1282 u81 81),Z2307,Z3525⟩,⟨Z638,Z1515,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3854⟩,⟨Z818,(R u98 Z1839 98),(R u63 (R u55 Z2815 55) 63),Z3972⟩⟩,⟨⟨(R u65 Z128 65),(R u55 Z1148 55),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z408 1),Z1341,Z2342,Z3615⟩,⟨Z664,Z1545,(R u123 Z2640 123),(R (R Z3895 u12 12) u76 76)⟩,⟨Z937,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z225 65),Z1202,(R (R Z2193 u47 47) u59 59),Z3325⟩,⟨Z504,Z1412,Z2368,Z3719⟩,⟨Z723,(R (R Z1654 u95 95) u128 128),(R u55 Z2703 55),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u82 Z997 82),(R u103 Z1985 103),(R u123 Z2954 123),Z4068⟩⟩,⟨⟨Z305,Z1227,Z2235,Z3462⟩,⟨(R Z560 u76 76),Z1481,(R (R Z2459 u47 47) u64 64),Z3765⟩,⟨Z780,(R u103 Z1789 103),Z2762,Z3946⟩,⟨Z1064,(R u103 Z2042 103),(R Z3013 u114 114),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4160,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨Z363,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨Z648,Z1529,(R u55 Z2601 55),Z3861⟩,⟨(R Z825 u76 76),Z1872,(R u55 (R Z2829 u39 39) 55),Z3978⟩⟩,⟨⟨Z186,Z1167,(R u98 Z2151 98),Z3222⟩,⟨(R u65 Z434 65),(R (R Z1367 u31 31) u59 59),Z2351,Z3620⟩,⟨Z671,Z1551,Z2656,Z3902⟩,⟨Z950,(R u34 Z1922 34),Z2912,Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u123 Z2204 123),Z3337⟩,⟨Z525,Z1433,Z2374,Z3735⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1719 34),(R u55 Z2713 55),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u82 Z1008 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2966,Z4074⟩⟩,⟨⟨(R u103 Z330 103),Z1234,Z2255,Z3467⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2476,Z3799⟩,⟨Z787,Z1799,Z2782,Z3955⟩,⟨(R Z1071 u81 81),(R u103 Z2046 103),(R u127 (R u123 Z3045 123) 127),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),(R Z2114 u97 97),(R u123 Z3105 123)⟩,⟨Z388,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z653,Z1534,Z2623,Z3868⟩,⟨(R u82 Z906 82),Z1886,(R u55 Z2865 55),Z4028⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2358,Z3639⟩,⟨Z701,(R (R Z1628 u31 31) u64 64),Z2680,Z3909⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z4055⟩⟩,⟨⟨Z249,Z1216,(R u123 Z2212 123),Z3395⟩,⟨Z531,(R Z1444 u76 76),Z2378,Z3745⟩,⟨Z752,(R u98 Z1739 98),Z2736,(R (R Z3935 u12 12) u76 76)⟩,⟨Z1023,(R (R (R u103 Z2010 103) u111 111) u119 119),Z2992,Z4078⟩⟩,⟨⟨Z334,Z1251,(R Z2272 u76 76),Z3493⟩,⟨Z626,Z1501,(R (R Z2485 u111 111) u128 128),Z3823⟩,⟨Z797,(R u34 Z1811 34),Z2793,Z3959⟩,⟨(R u18 Z1077 18),Z2054,(R u127 (R u123 Z3055 123) 127),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u55 Z1136 55),(R u34 Z2122 34),Z3177⟩,⟨Z403,(R u82 Z1328 82),Z2332,Z3595⟩,⟨Z658,Z1539,Z2630,Z3876⟩,⟨Z917,Z1898,Z2898,Z4034⟩⟩,⟨⟨(R u1 Z211 1),Z1190,Z2170,Z3318⟩,⟨(R u65 Z452 65),Z1399,Z2363,Z3661⟩,⟨Z719,Z1644,(R Z2695 u114 114),Z3916⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R u123 Z2942 123),Z4061⟩⟩,⟨⟨(R Z296 u66 66),Z1223,Z2224,Z3452⟩,⟨Z551,(R (R Z1470 u31 31) u61 61),Z2435,Z3760⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1769 u33 33) u39 39),(R Z2749 u119 119),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1052,Z2031,Z3003,Z4119⟩⟩,⟨⟨(R u103 Z341 103),Z1267,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z631,Z1508,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨Z811,(R u98 Z1828 98),(R Z2804 u114 114),Z3965⟩,⟨(R u18 Z1088 18),Z2063,(R u127 (R u123 Z3062 123) 127),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u103 Z346 103),(R Z1285 u81 81),Z2309,Z3546⟩,⟨Z645,Z1516,Z2594,Z3858⟩,⟨Z819,(R u98 Z1840 98),(R u63 (R u55 Z2817 55) 63),Z3975⟩⟩,⟨⟨(R u65 Z129 65),Z1156,(R u34 Z2137 34),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z415 1),(R (R Z1363 u31 31) u59 59),Z2343,Z3616⟩,⟨Z665,Z1546,(R Z2643 u119 119),Z3896⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z227 65),Z1205,(R (R Z2195 u47 47) u59 59),Z3327⟩,⟨(R (R Z509 u66 66) u76 76),Z1421,Z2369,Z3722⟩,⟨Z724,(R (R Z1655 u95 95) u128 128),(R u55 Z2704 55),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u82 Z998 82),(R u103 Z1988 103),Z2958,Z4069⟩⟩,⟨⟨Z308,Z1228,Z2240,Z3463⟩,⟨(R Z561 u76 76),Z1490,(R (R Z2460 u47 47) u64 64),Z3769⟩,⟨Z781,(R u103 Z1790 103),Z2773,Z3950⟩,⟨Z1065,(R u103 Z2043 103),(R Z3015 u114 114),Z4124⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,(R u82 Z1115 82),Z2103,(R u123 Z3099 123)⟩,⟨Z377,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z650,Z1530,(R u55 Z2606 55),Z3863⟩,⟨(R Z829 u76 76),(R (R Z1875 u33 33) u39 39),Z2859,Z3979⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3223⟩,⟨(R u65 Z437 65),Z1369,Z2354,Z3632⟩,⟨Z694,Z1552,(R Z2670 u50 50),Z3903⟩,⟨Z960,(R u34 Z1924 34),Z2922,Z4049⟩⟩,⟨⟨(R u65 Z237 65),Z1213,Z2205,Z3339⟩,⟨Z528,Z1438,Z2375,Z3737⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2716 55),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u82 Z1009 82),(R (R u103 Z2007 103) u119 119),Z2968,Z4075⟩⟩,⟨⟨Z331,Z1235,Z2261,Z3488⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2479,Z3816⟩,⟨Z791,(R u34 Z1800 34),Z2783,Z3956⟩,⟨(R Z1072 u81 81),(R u103 Z2047 103),(R u127 (R u123 Z3049 123) 127),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z2115 u97 97),Z3111⟩,⟨Z399,(R u82 Z1319 82),Z2329,Z3589⟩,⟨Z654,Z1535,Z2624,Z3873⟩,⟨(R u82 Z907 82),(R u103 Z1892 103),(R u55 Z2866 55),Z4029⟩⟩,⟨⟨(R u1 Z200 1),Z1182,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z447 65),Z1394,Z2359,Z3641⟩,⟨Z705,(R (R Z1629 u31 31) u64 64),Z2690,Z3912⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),Z4056⟩⟩,⟨⟨Z261,Z1217,(R u123 Z2216 123),Z3417⟩,⟨Z532,Z1447,Z2379,Z3756⟩,⟨Z755,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1038,Z2011,Z2997,Z4114⟩⟩,⟨⟨(R u103 Z335 103),(R Z1256 u17 17),(R Z2273 u76 76),Z3495⟩,⟨Z627,Z1502,(R (R Z2486 u111 111) u128 128),Z3830⟩,⟨Z805,(R u34 Z1813 34),Z2794,Z3960⟩,⟨(R u18 Z1081 18),Z2055,(R u127 (R u123 Z3056 123) 127),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u55 Z1139 55),(R u34 Z2125 34),Z3196⟩,⟨Z404,(R u82 Z1329 82),Z2333,Z3596⟩,⟨Z659,Z1540,(R u123 Z2634 123),Z3878⟩,⟨Z922,(R Z1903 u97 97),Z2901,Z4035⟩⟩,⟨⟨(R u1 Z212 1),Z1191,Z2174,Z3321⟩,⟨Z455,Z1401,Z2364,Z3670⟩,⟨Z720,Z1646,(R Z2697 u114 114),Z3917⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2948,Z4062⟩⟩,⟨⟨(R Z298 u66 66),Z1224,Z2228,Z3456⟩,⟨Z555,(R (R Z1471 u31 31) u61 61),Z2446,Z3762⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 Z1777 103),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨Z1053,(R u103 Z2039 103),Z3004,Z4120⟩⟩,⟨⟨(R u103 Z342 103),Z1268,(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨Z632,Z1509,Z2525,Z3840⟩,⟨Z812,(R u98 Z1829 98),(R Z2805 u114 114),Z3966⟩,⟨(R u18 Z1089 18),Z2064,(R u127 (R u123 Z3063 123) 127),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨Z347,(R Z1286 u81 81),Z2311,Z3553⟩,⟨Z646,Z1527,Z2598,Z3859⟩,⟨Z823,Z1850,(R u63 (R u55 Z2821 55) 63),Z3976⟩⟩,⟨⟨(R u65 Z130 65),Z1158,(R u98 Z2145 98),Z3220⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2344,Z3618⟩,⟨Z666,Z1547,Z2647,Z3897⟩,⟨Z948,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R (R Z2196 u47 47) u59 59),Z3328⟩,⟨Z512,Z1424,Z2370,Z3724⟩,⟨(R Z746 u47 47),(R (R Z1656 u95 95) u128 128),Z2706,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u82 Z1000 82),(R u103 Z1991 103),(R Z2963 u125 125),Z4070⟩⟩,⟨⟨(R Z323 u39 39),Z1229,Z2250,Z3464⟩,⟨(R Z562 u76 76),(R Z1494 u95 95),Z2472,Z3773⟩,⟨Z785,(R u103 Z1791 103),(R Z2776 u50 50),Z3951⟩,⟨Z1069,(R u103 Z2044 103),(R Z3016 u114 114),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2109,(R u123 Z3100 123)⟩,⟨Z378,(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z651,Z1532,(R u55 Z2613 55),Z3864⟩,⟨(R u18 Z890 18),(R u103 Z1880 103),(R u55 Z2860 55),Z3980⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R u123 Z1371 123),Z2356,Z3633⟩,⟨Z695,Z1606,Z2678,Z3907⟩,⟨Z961,(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R u123 Z2210 123),Z3341⟩,⟨Z529,(R Z1441 u76 76),Z2376,Z3739⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),Z2732,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u82 Z1011 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z2978,Z4076⟩⟩,⟨⟨Z332,Z1239,Z2266,Z3489⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨Z792,(R u34 Z1801 34),Z2787,Z3957⟩,⟨(R Z1074 u81 81),Z2051,(R u127 (R u123 Z3050 123) 127),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1130,(R Z2116 u97 97),Z3112⟩,⟨Z401,(R u82 Z1323 82),Z2330,Z3591⟩,⟨Z656,Z1536,(R u123 Z2628 123),Z3874⟩,⟨(R u82 Z910 82),(R u103 Z1893 103),(R u55 Z2869 55),Z4030⟩⟩,⟨⟨(R u1 Z206 1),Z1184,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨(R u65 Z449 65),Z1395,Z2361,Z3644⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),Z2691,Z3913⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),(R u123 Z2940 123),Z4059⟩⟩,⟨⟨Z262,Z1218,(R Z2218 u111 111),Z3427⟩,⟨(R Z533 u12 12),Z1453,Z2380,Z3758⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,(R (R Z2747 u119 119) u125 125),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z1046 u17 17),Z2026,Z2998,Z4115⟩⟩,⟨⟨(R u103 Z336 103),(R Z1259 u17 17),(R Z2274 u76 76),Z3496⟩,⟨Z628,Z1503,(R Z2487 u128 128),Z3833⟩,⟨Z806,(R u98 Z1826 98),Z2795,Z3963⟩,⟨(R u18 Z1082 18),Z2056,(R u127 (R u123 Z3057 123) 127),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u55 Z1142 55),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z405,(R u82 Z1331 82),Z2339,Z3613⟩,⟨Z660,Z1541,(R u123 Z2635 123),Z3879⟩,⟨Z926,(R u34 Z1906 34),Z2904,Z4039⟩⟩,⟨⟨(R u1 Z213 1),Z1196,(R (R Z2191 u47 47) u59 59),Z3323⟩,⟨(R (R Z483 u2 2) u12 12),Z1403,Z2365,Z3716⟩,⟨Z721,Z1649,(R Z2699 u114 114),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u18 Z984 18),(R u98 Z1949 98),(R u123 Z2952 123),Z4063⟩⟩,⟨⟨Z300,Z1225,Z2229,Z3458⟩,⟨Z556,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z777,(R u103 Z1778 103),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨Z1058,(R u103 Z2040 103),Z3010,Z4121⟩⟩,⟨⟨Z343,Z1273,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨Z633,Z1510,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3841⟩,⟨Z813,(R u98 Z1836 98),(R u63 (R u55 Z2808 55) 63),Z3970⟩,⟨(R u18 Z1094 18),Z2067,(R u123 Z3068 123),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨Z353,Z1288,Z2320,Z3559⟩,⟨Z647,Z1528,(R u55 Z2600 55),Z3860⟩,⟨(R Z824 u76 76),Z1852,(R u63 (R u55 Z2824 55) 63),Z3977⟩⟩,⟨⟨Z139,Z1161,(R u98 Z2148 98),Z3221⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2345,Z3619⟩,⟨Z669,Z1548,Z2655,Z3901⟩,⟨Z949,(R u34 Z1918 34),(R Z2911 u128 128),Z4046⟩⟩,⟨⟨(R u65 Z232 65),Z1211,Z2200,Z3333⟩,⟨Z524,Z1425,Z2371,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R u55 Z2712 55),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u82 Z1007 82),(R u103 Z1997 103),Z2965,Z4073⟩⟩,⟨⟨Z328,Z1231,Z2254,Z3465⟩,⟨(R Z563 u76 76),(R (R Z1495 u95 95) u125 125),Z2474,Z3774⟩,⟨Z786,(R Z1796 u97 97),Z2781,Z3952⟩,⟨(R Z1070 u81 81),(R u103 Z2045 103),(R Z3017 u114 114),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R Z2112 u97 97),(R u123 Z3101 123)⟩,⟨Z387,(R u18 Z1303 18),(R Z2327 u125 125),Z3578⟩,⟨Z652,Z1533,(R u123 Z2622 123),Z3866⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u103 Z1881 103),(R u55 Z2862 55),Z4025⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R u123 Z1387 123),Z2357,Z3635⟩,⟨Z700,Z1617,Z2679,Z3908⟩,⟨Z962,(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4054⟩⟩,⟨⟨(R u65 Z239 65),Z1215,Z2211,Z3385⟩,⟨Z530,(R Z1443 u76 76),Z2377,Z3741⟩,⟨Z751,(R u98 Z1736 98),Z2733,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1021,(R (R (R u103 Z2009 103) u111 111) u119 119),(R Z2990 u50 50),Z4077⟩⟩,⟨⟨(R u103 Z333 103),Z1248,(R Z2271 u76 76),Z3491⟩,⟨Z625,Z1500,(R (R Z2484 u111 111) u128 128),Z3821⟩,⟨Z793,(R u34 Z1810 34),Z2788,Z3958⟩,⟨Z1076,Z2052,(R u127 (R u123 Z3051 123) 127),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u55 Z1133 55),Z2117,(R Z3123 u128 128)⟩,⟨Z402,(R u82 Z1325 82),Z2331,Z3593⟩,⟨Z657,Z1538,(R u123 Z2629 123),Z3875⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u103 Z1894 103),Z2897,Z4032⟩⟩,⟨⟨(R u1 Z207 1),Z1187,Z2166,Z3317⟩,⟨(R u65 Z450 65),Z1398,Z2362,Z3651⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2692,Z3914⟩,⟨(R Z969 u81 81),(R u98 Z1943 98),(R u123 Z2941 123),Z4060⟩⟩,⟨⟨Z287,Z1222,Z2223,Z3451⟩,⟨Z550,(R (R Z1469 u31 31) u61 61),Z2381,Z3759⟩,⟨(R (R Z774 u95 95) u111 111),Z1766,(R (R Z2748 u119 119) u125 125),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1051,Z2029,Z3001,Z4118⟩⟩,⟨⟨Z340,Z1262,Z2276,Z3500⟩,⟨Z630,Z1504,Z2488,Z3835⟩,⟨Z807,(R u98 Z1827 98),(R Z2802 u114 114),Z3964⟩,⟨(R u18 Z1083 18),Z2057,(R u127 (R u123 Z3061 123) 127),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u55 Z1145 55),(R u34 Z2132 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z406,(R u82 Z1332 82),Z2341,Z3614⟩,⟨Z663,Z1542,Z2636,Z3881⟩,⟨Z934,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z221 65),Z1199,(R Z2192 u47 47),Z3324⟩,⟨Z491,Z1407,Z2367,Z3718⟩,⟨Z722,(R Z1653 u95 95),Z2700,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R u123 Z2953 123),Z4064⟩⟩,⟨⟨Z302,Z1226,Z2231,Z3460⟩,⟨Z557,Z1478,(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨Z779,(R u103 Z1779 103),Z2753,Z3945⟩,⟨Z1063,(R u103 Z2041 103),(R Z3012 u114 114),Z4122⟩⟩,⟨⟨(R u103 Z344 103),Z1280,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨Z634,Z1513,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3848⟩,⟨Z817,(R u98 Z1837 98),(R u63 (R u55 Z2811 55) 63),Z3971⟩,⟨(R u18 Z1095 18),Z2076,Z3071,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
