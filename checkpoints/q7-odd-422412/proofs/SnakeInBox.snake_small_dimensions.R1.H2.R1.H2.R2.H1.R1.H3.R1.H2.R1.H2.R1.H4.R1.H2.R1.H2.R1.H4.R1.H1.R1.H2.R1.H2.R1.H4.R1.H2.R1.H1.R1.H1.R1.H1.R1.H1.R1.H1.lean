import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981370) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7852171285) (lf 121510733439131) (lf 3522847)) (node (node (lf 113811198697611) (lf 133056342933606) (lf 113811198697611) (lf 113811198697611)) (lf 1728707) (lf 1612345848116297766) (lf 3318163)) (node (lf 10478164980977407000588) (lf 8634058124478159274122) (lf 16175194319) (lf 95667175669776)) (node (lf 15637749927) (lf 63227757748243) (lf 141303956283609) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 16241942642) (lf 11208351879) (lf 11208351879)) (lf 101717107957927) (lf 68725987057693) (lf 3424567)) (node (lf 3422724115) (lf 47834057990151) (lf 66527500754985) (lf 3309929)) (node (lf 88521357631641) (lf 15906480269) (lf 141303419314385) (lf 100065759117336)) (node (lf 783720904639398026) (lf 7852433491) (lf 141304224719085) (lf 15704342563))) (node (node (node (lf 13624270987) (lf 14362083414) (lf 13624270987) (lf 13624270987)) (lf 101717107974297) (lf 6510338079) (lf 3547567)) (node (lf 30238650343447) (lf 1646665) (lf 1630361895557480490) (lf 3391859)) (node (lf 1384611) (lf 131405532717199) (lf 134156727894226) (lf 10469457948)) (node (lf 11142112669538808283150) (lf 12617996333166656897094) (lf 3187075) (lf 128654538260526))) (node (node (node (lf 43432789811215) (lf 136354072559706) (lf 43432789811215) (lf 43432789811215)) (lf 4228341815) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 32437673631771) (lf 50033081278475) (lf 68727060930605) (lf 3375485)) (node (lf 100616656707719) (lf 62127843418129) (lf 139104664576213) (lf 10603675678)) (node (lf 132503030800529) (lf 66526963769429) (lf 3244301) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 16443154611) (lf 990912328639266970) (lf 3309861)) (node (node (lf 113811198828687) (lf 133056611369066) (lf 113811198828687) (lf 113811198828687)) (lf 1745091) (lf 127008828350631) (lf 3473761)) (node (lf 121506840682651) (lf 7315529805) (lf 16040943791) (lf 13087408144)) (node (lf 12416524425) (lf 120410953392339) (lf 141303956185273) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 12349530278) (lf 121510733389981) (lf 3391803)) (node (lf 5570453523) (lf 118211393167559) (lf 136905372803303) (lf 3457387)) (node (lf 88521290514584) (lf 52232104534087) (lf 8892402629997261095088) (lf 113259898847256)) (node (lf 7315234829) (lf 14564368595) (lf 1153060609204256956) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 128657222615126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 136901614297241) (lf 6376054863) (lf 3342661)) (node (lf 47832446984211) (lf 14564270279) (lf 1071986469458690218) (lf 3539315)) (node (lf 1482925) (lf 1071971074416656526) (lf 133605831098546) (lf 117658213859356)) (node (lf 131403384938639) (lf 12617996332616565440534) (lf 3260675) (lf 138550143057966))) (node (node (node (lf 43433863667727) (lf 15435874400) (lf 43433863667727) (lf 43433863667727)) (lf 21475344440) (lf 8929278099347788546210) (lf 3342675)) (node (lf 50031738740763) (lf 129206509478091) (lf 132507057873069) (lf 3506557)) (node (lf 127005338427527) (lf 132505178595533) (lf 9150688575524852891828) (lf 117658348077086)) (node (lf 63225878454323) (lf 119311441764505) (lf 3522833) (lf 548922)))) (node (node (node (node (lf 1335443) (lf 786499) (lf 1335443) (lf 1335443)) (lf 16443220149) (lf 1810525) (lf 3359023)) (node (node (lf 1225023080250851340) (lf 136355548954736) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1745101) (lf 1044962122311188646) (lf 3162467)) (node (lf 10551960982613777399830) (lf 14027432139) (lf 1974385) (lf 126453501706256)) (node (lf 58827026571307) (lf 120410819158163) (lf 1153058410180837560) (lf 14362001443))) (node (node (node (lf 1138699) (lf 15369617486) (lf 1138699) (lf 1138699)) (lf 3825655833) (lf 1135028616763703500) (lf 3522875)) (node (lf 14161240211) (lf 118210990497927) (lf 136904835670185) (lf 3285391)) (node (lf 811043) (lf 12322848423588720623630) (lf 1666395641519816786) (lf 126454038577176)) (node (lf 15906218155) (lf 16443449557) (lf 25636356158) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 1414164371814563866) (lf 53332690018385) (lf 3293511)) (node (lf 31337759301653) (lf 15638077641) (lf 1071985919098699946) (lf 3408249)) (node (lf 1368103) (lf 53331750412365) (lf 66528306159669) (lf 128653330300956)) (node (lf 1071953480082833550) (lf 14497276102) (lf 3326211) (lf 113261912113206))) (node (node (node (lf 113809185431691) (lf 16643981408) (lf 113809185431691) (lf 113809185431691)) (lf 2621496) (lf 958565) (lf 3473751)) (node (lf 120407194837147) (lf 129207314800843) (lf 139104396091597) (lf 3408255)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 66528306077785) (lf 15369224222)) (node (lf 100617462112403) (lf 1117012018962530504) (lf 3326235) (lf 14630469690)))) (node (node (node (node (lf 1543626759) (lf 15704342595) (lf 1543626759) (lf 1543626759)) (lf 11437260579666835947558) (lf 53332555816989) (lf 3506479)) (node (lf 7674566190327676371080) (lf 1630279) (lf 66528037642343) (lf 3408231)) (node (lf 10738720922) (lf 14832771277) (lf 202317723664464) (lf 138548129792016)) (node (lf 58827026554891) (lf 133605361344659) (lf 1711436585663037532) (lf 786467))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 8120639529) (lf 1135028616360984732) (lf 3440961)) (node (lf 29139004497941) (lf 127008023044231) (lf 1925227) (lf 3482023)) (node (lf 1859747) (lf 131405666967751) (lf 134706483716307) (lf 86871887822876)) (node (lf 1433647) (lf 48934106587159) (lf 17249050865) (lf 119858445107246))) (node (node (node (lf 43431850270731) (lf 126458467762266) (lf 43431850270731) (lf 43431850270731)) (lf 516155) (lf 1585320401457315920) (lf 3244363)) (node (lf 972878685320454292) (lf 8560262142083443769480) (lf 62129722712109) (lf 3506553)) (node (lf 56628003266567) (lf 62128917192783) (lf 112434676543674628493180980) (lf 10603487262)) (node (lf 97318524493969) (lf 66526963769431) (lf 3482023) (lf 12214640694))) (node (node (node (lf 113810124972175) (lf 15705350250) (lf 113810124972175) (lf 113810124972175)) (lf 680003) (lf 2007269) (lf 3391835)) (node (lf 120407194820747) (lf 8634058124478226456770) (lf 9298226494919463764140) (lf 3539327)) (node (lf 7046766601) (lf 1728595) (lf 1693419988130267192) (lf 133051511095326)) (node (lf 1089970077883973778) (lf 12765570287955625000986) (lf 3522845) (lf 15435874362))))) (node (node (node (node (node (lf 1138823) (lf 16912449594) (lf 1138823) (lf 1138823)) (lf 12416622771) (lf 121510733373595) (lf 3178789)) (node (node (lf 96217938911367) (lf 136354877866086) (lf 96217938911367) (lf 96217938911367)) (lf 1859779) (lf 1612345848116068390) (lf 3375457)) (node (lf 1279072873654468628) (lf 1679437) (lf 16175194287) (lf 100065222246416)) (node (lf 12416589993) (lf 102157552558725185994768402) (lf 136905641238745) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 101167352135846) (lf 139103053766869) (lf 3473719)) (node (lf 3422740499) (lf 56630151012359) (lf 66528037642313) (lf 3359083)) (node (lf 88521357631633) (lf 8707854109071898132620) (lf 141303419117745) (lf 10201022488)) (node (lf 1053937981860438178) (lf 7852466261) (lf 141304224719069) (lf 15704809578))) (node (node (node (lf 11476885643) (lf 14362124374) (lf 11476885643) (lf 11476885643)) (lf 136901614297269) (lf 6376087639) (lf 3178821)) (node (lf 47830433718279) (lf 5973352521) (lf 130307900137643) (lf 3424627)) (node (lf 1482915) (lf 131405532684431) (lf 134156727894194) (lf 10469531676)) (node (lf 97318524510375) (lf 12617996333166656897046) (lf 3195139) (lf 131953073193006))) (node (node (node (lf 43433863553039) (lf 138553095848026) (lf 43433863553039) (lf 43433863553039)) (lf 4228341807) (lf 133606435250403) (lf 3457359)) (node (lf 50031738724379) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 127005875314855) (lf 62128917192777) (lf 139104664576181) (lf 10603749406)) (node (lf 1080961228892078224) (lf 66526963769417) (lf 3244303) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (lf 12685090997) (lf 120960977617050) (lf 3326245)) (node (node (lf 6420178585566483398790) (lf 136355146301546) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1679561) (lf 1071984270166999238) (lf 3490145)) (node (lf 121506840682637) (lf 5436448781) (lf 16040911055) (lf 113259361976336)) (node (lf 15637881001) (lf 133605092925651) (lf 141303956054201) (lf 1597603))) (node (node (node (lf 900812294115631238) (lf 117661569302606) (lf 900812294115631238) (lf 900812294115631238)) (lf 12282380454) (lf 139103053766813) (lf 3440955)) (node (lf 12013707411) (lf 127007486189767) (lf 132506789404873) (lf 3506539)) (node (lf 88521156264080) (lf 52232104534031) (lf 9445818464107209818288) (lf 117657945423896)) (node (lf 11879686315) (lf 14832804051) (lf 1153060609204125884) (lf 16912769148))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 1116994424494424216) (lf 6376054815) (lf 3162439)) (node (lf 47832447049751) (lf 15638012103) (lf 8781713157805590528170) (lf 3309941)) (node (lf 1876141) (lf 1071971074416623758) (lf 2007157) (lf 119857237147676)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3285391) (lf 12214288438))) (node (node (node (lf 81604190059559036492267526) (lf 15704342624) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 21475344440) (lf 827491) (lf 3359063)) (node (lf 85231410240267290920763402) (lf 113813212455051) (lf 139104127639757) (lf 3539325)) (node (lf 127005875298439) (lf 114912858316945) (lf 9298262528114529304756) (lf 119857371365406)) (node (lf 63225475784723) (lf 136903762043081) (lf 3277079) (lf 1597498)))) (node (node (node (node (lf 1597587) (lf 1597536) (lf 1597587) (lf 1597587)) (lf 1499191) (lf 53332555817045) (lf 3408175)) (node (node (lf 1225023080250851336) (lf 138554572243056) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1876173) (lf 1071984270166769830) (lf 3195235)) (node (lf 10551960982613777399822) (lf 14832738507) (lf 1657386792527921232) (lf 128652524994576)) (node (lf 58827831877675) (lf 133605361377491) (lf 1121530463204868280) (lf 14362632278))) (node (node (node (lf 5033271307) (lf 126457662455886) (lf 5033271307) (lf 5033271307)) (lf 8120639543) (lf 995415378645057692) (lf 3350935)) (node (lf 14161436819) (lf 127008023109831) (lf 8855486620552901755048) (lf 3375473)) (node (lf 1368227) (lf 12322848423588720590862) (lf 1666395641519816754) (lf 128653061865496)) (node (lf 12685025453) (lf 16443482325) (lf 2105583) (lf 13087653934))) (node (node (node (lf 112711552868493) (lf 14630518874) (lf 112711552868493) (lf 112711552868493)) (lf 11584834533905444192282) (lf 12986944728738600517712) (lf 3342663)) (node (lf 119309428007061) (lf 15638143177) (lf 1941613) (lf 3424633)) (node (lf 30239724216359) (lf 62127843434573) (lf 68727329415253) (lf 131951865233436)) (node (lf 1071952929991475342) (lf 14430126278) (lf 3350935) (lf 117659958689846))) (node (node (node (lf 87420906365063) (lf 16912449632) (lf 87420906365063) (lf 87420906365063)) (lf 1597507) (lf 1876195) (lf 3490135)) (node (lf 120407060603027) (lf 120410416439435) (lf 139104396091565) (lf 3441023)) (node (lf 8486322021408760414342) (lf 941365585509941392) (lf 66528305946681) (lf 126454441230366)) (node (lf 133602945179827) (lf 1117012018828214424) (lf 3375389) (lf 786490)))) (node (node (node (node (lf 4764917767) (lf 15705071722) (lf 4764917767) (lf 4764917767)) (lf 11437260579666835947542) (lf 68725718605853) (lf 3522863)) (node (lf 7674638247921714299016) (lf 56630151028807) (lf 62129454243913) (lf 3424615)) (node (lf 87971601793166) (lf 15906513101) (lf 141303419347177) (lf 86871619387416)) (node (lf 96218878664843) (lf 8043744303020015894674) (lf 208915598835820) (lf 1335392))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 8120639513) (lf 6510338139) (lf 3473729)) (node (lf 46732801187861) (lf 7896134315035445444742) (lf 59930565173291) (lf 3506545)) (node (lf 368681) (lf 114912858267791) (lf 134706483716275) (lf 10940022812)) (node (lf 1360121175480811558) (lf 52232775721031) (lf 17249018097) (lf 11677728814))) (node (node (node (lf 25839664226311) (lf 128657491050586) (lf 25839664226311) (lf 25839664226311)) (lf 516151) (lf 1585320401323098192) (lf 3342667)) (node (lf 972878684850651272) (lf 1663051) (lf 68726792478797) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 53331750412305) (lf 139104933028083) (lf 10940039198)) (node (lf 132503030849705) (lf 53332287348761) (lf 3514795) (lf 15369420854))) (node (node (node (lf 113811198713999) (lf 16108003440) (lf 113811198713999) (lf 113811198713999)) (lf 811075) (lf 1892455) (lf 3473755)) (node (lf 711654513434574986) (lf 8043708269824413548682) (lf 9298240007367613317292) (lf 85771570872336)) (node (lf 11879653543) (lf 50033618231379) (lf 1693419988130136120) (lf 136350046027806)) (node (lf 1482805) (lf 12765570287955624935450) (lf 3359007) (lf 15704342586))))) (node (node (node (node (node (lf 1204359) (lf 13825065027) (lf 1204359) (lf 1204359)) (lf 12685058227) (lf 120410684874907) (lf 3195173)) (node (node (lf 113810124955783) (lf 138553901154406) (lf 113810124955783) (lf 113810124955783)) (lf 696397) (lf 1612345298024710182) (lf 3408225)) (node (lf 1279072873654468620) (lf 7315497035) (lf 16040943847) (lf 9664151568)) (node (lf 11879653513) (lf 102158438002440724053245970) (lf 136905641107641) (lf 475171))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 12349530290) (lf 121510733455517) (lf 3211577)) (node (lf 5570224147) (lf 98530627489893313900199942) (lf 66528037642281) (lf 3391851)) (node (lf 88521357598865) (lf 1695823) (lf 9445818464107210014928) (lf 10201096216)) (node (lf 1053936882281627786) (lf 7852499029) (lf 141304224719037) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 15369683030) (lf 13624369291) (lf 13624369291)) (lf 101717107875993) (lf 6376087631) (lf 3195205)) (node (lf 47832447000599) (lf 7047094345) (lf 129207851638955) (lf 3473779)) (node (lf 1417385) (lf 1071971074416656582) (lf 134156727763122) (lf 13087506460)) (node (lf 96218744414351) (lf 12617969311018801217558) (lf 3219847) (lf 133052584837166))) (node (node (node (lf 25840603750411) (lf 827488) (lf 25840603750411) (lf 25840603750411)) (lf 4228341791) (lf 8634112179769926238370) (lf 3490127)) (node (lf 50029859659795) (lf 99740291233316286277107722) (lf 139104396091627) (lf 3416479)) (node (lf 100617059360903) (lf 62127843385361) (lf 139104933028053) (lf 13087522846)) (node (lf 1466419) (lf 66526963769369) (lf 3457297) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 14630469699) (lf 1335435) (lf 1335435)) (lf 12416622741) (lf 120960977551514) (lf 3211559)) (node (node (lf 7600842263877932630150) (lf 138554169589866) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1745097) (lf 1071984270166999206) (lf 3514795)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 16040911023) (lf 117657408552976)) (node (lf 1400875) (lf 118211795902611) (lf 1153058410180968664) (lf 13825064995))) (node (node (node (lf 900812294652502150) (lf 119860592590926) (lf 900812294652502150) (lf 900812294652502150)) (lf 1515577) (lf 139103053717661) (lf 3473723)) (node (lf 14161191059) (lf 113812943986823) (lf 132506789404841) (lf 3539307)) (node (lf 352291) (lf 52232104501263) (lf 9445818464106941382832) (lf 119856968712216)) (node (lf 12684992683) (lf 16443416787) (lf 1153060608667254972) (lf 100067235512366))) (node (node (node (lf 9887797121270329483274) (lf 133055269191766) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1414164371814629418) (lf 6375989279) (lf 3211591)) (node (lf 84022336846697872777953286) (lf 13490512009) (lf 1071986469458493610) (lf 3252619)) (node (lf 1876149) (lf 1071970524325265550) (lf 68727597867123) (lf 10469769244)) (node (lf 1071953480082866342) (lf 118761685926086) (lf 3293443) (lf 12214362166))) (node (node (node (lf 87420906365067) (lf 16107044960) (lf 87420906365067) (lf 87420906365067)) (lf 2621502) (lf 860261) (lf 3408215)) (node (lf 87421711769747) (lf 129207314784459) (lf 139104127639725) (lf 3359103)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 9298276040562678857908) (lf 10603986974)) (node (lf 32439284424723) (lf 119311441666201) (lf 3244315) (lf 13825065018)))) (node (node (node (node (lf 873787397950750854) (lf 1876163) (lf 873787397950750854) (lf 873787397950750854)) (lf 31339772698647) (lf 53332555817037) (lf 3440943)) (node (node (lf 114909770817673) (lf 138554706460786) (lf 114909770817673) (lf 114909770817673)) (lf 1876181) (lf 1071983720075411622) (lf 3342691)) (node (lf 10551960982613777367054) (lf 15906480331) (lf 202317723697256) (lf 131951059927056)) (node (lf 32438747488267) (lf 120410953375891) (lf 1153058409375531192) (lf 14630469667))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 66524279136281) (lf 1135028616763703452) (lf 3375425)) (node (lf 945853788618653843) (lf 118211393151111) (lf 9150634525732254580904) (lf 3441009)) (node (lf 1400995) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 131951596797976)) (node (lf 15906250925) (lf 1761367) (lf 2097390) (lf 113261375242286))) (node (node (node (lf 918828892453707914) (lf 14630559834) (lf 918828892453707914) (lf 918828892453707914)) (lf 139100905906333) (lf 1585320401457348696) (lf 3162443)) (node (lf 119309428072601) (lf 14564270217) (lf 68727060930667) (lf 3449251)) (node (lf 56628003282983) (lf 53331750412361) (lf 68727329415221) (lf 136349911810076)) (node (lf 97318524526737) (lf 1777753) (lf 3416479) (lf 119858981978166))) (node (node (node (lf 113809185431687) (lf 15436914790) (lf 113809185431687) (lf 113809185431687)) (lf 581699) (lf 1908965) (lf 3539287)) (node (lf 120407060603019) (lf 129206509461643) (lf 139104127393965) (lf 3473791)) (node (lf 8486322024707295297670) (lf 1080978823360086160) (lf 66527500640313) (lf 128653464518686)) (node (lf 133602945163411) (lf 1794139) (lf 3391773) (lf 827450)))) (node (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 11437260579666835849238) (lf 68725987057749) (lf 3359031)) (node (lf 7674638256168252850316) (lf 56630687899719) (lf 62129454243881) (lf 3457383)) (node (lf 10738720910) (lf 15906611405) (lf 141303419347153) (lf 10939990040)) (node (lf 129204361732267) (lf 8929206032956583854226) (lf 208915598835804) (lf 1876131))) (node (node (node (lf 10403045515) (lf 138552290541646) (lf 10403045515) (lf 10403045515)) (lf 66524279021593) (lf 6510338135) (lf 3506497)) (node (lf 86321931657363) (lf 8486430125394151096454) (lf 1630362445917470794) (lf 3539313)) (node (lf 434217) (lf 131405532717255) (lf 134706483585203) (lf 95667980976156)) (node (lf 1360121175480811534) (lf 52232775720983) (lf 141304157634800) (lf 15369355310))) (node (node (node (lf 43431850270727) (lf 131956025983066) (lf 43431850270727) (lf 43431850270727)) (lf 516143) (lf 1859683) (lf 3359055)) (node (lf 972878685320454280) (lf 50033081294923) (lf 68726792478765) (lf 3187075)) (node (lf 100617059377319) (lf 62127843434513) (lf 136905641320661) (lf 95668115193886)) (node (lf 132503030849681) (lf 66526426882121) (lf 3547567) (lf 126456051843126))) (node (node (node (lf 96217938911371) (lf 128658296356966) (lf 96217938911371) (lf 96217938911371)) (lf 1630403) (lf 57731273482279) (lf 3490139)) (node (lf 981870491076804746) (lf 8634004080183119200394) (lf 16175194347) (lf 86871082516496)) (node (lf 12416524455) (lf 63228026216531) (lf 1693419987324829752) (lf 138549069316126)) (node (lf 7852171315) (lf 12765570287405265141786) (lf 3473695) (lf 16107044922))))) (node (node (node (node (node (lf 1335431) (lf 13826023502) (lf 1335431) (lf 1335431)) (lf 12148170901) (lf 120960977617098) (lf 3227941)) (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 11953940565911115726914) (lf 128108608413863) (lf 3440993)) (node (lf 88521223397517) (lf 6241787981) (lf 16040943823) (lf 9664225296)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 141303956185305) (lf 1335354))) (node (node (node (lf 891803995215036551) (lf 16912449603) (lf 891803995215036551) (lf 891803995215036551)) (lf 101167352135846) (lf 139103053766861) (lf 3359035)) (node (lf 5570256915) (lf 98531217785703672605851654) (lf 108807751456828358694338600) (lf 3441003)) (node (lf 88521223381137) (lf 52232238784587) (lf 9445818464107210014896) (lf 13087473688)) (node (lf 1417261) (lf 7852433429) (lf 1153060609204256988) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 136901614297257) (lf 6376087583) (lf 3293509)) (node (lf 47830836371475) (lf 14027399367) (lf 1071986469458690250) (lf 3506547)) (node (lf 1482921) (lf 936862535504150670) (lf 1099011914909499570) (lf 113260167282716)) (node (lf 131403384971431) (lf 12617996333166656798742) (lf 3227907) (lf 136351119769646))) (node (node (node (lf 25840603750407) (lf 1876064) (lf 25840603750407) (lf 25840603750407)) (lf 4228243487) (lf 8929260084949279064226) (lf 3162451)) (node (lf 50029859659787) (lf 120410416455883) (lf 132507057873101) (lf 3473789)) (node (lf 127005875364007) (lf 62128917192721) (lf 139104933028021) (lf 113260301500446)) (node (lf 32439284441139) (lf 136903762043093) (lf 3490065) (lf 138550679928886)))) (node (node (node (node (lf 1597579) (lf 14631329882) (lf 1597579) (lf 1597579)) (lf 16443187381) (lf 120410617757850) (lf 3309863)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 1876169) (lf 8781695141208057757862) (lf 3539297)) (node (lf 1302559) (lf 7315496973) (lf 16040714415) (lf 9664462864)) (node (lf 32438747504683) (lf 133605361361107) (lf 1153058410180968632) (lf 13825761358))) (node (node (node (lf 900812294652559497) (lf 13825212494) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825655849) (lf 139103053652125) (lf 3506491)) (node (lf 12013756563) (lf 127008023060679) (lf 136905372803273) (lf 3178861)) (node (lf 417827) (lf 12322848423588720623686) (lf 1990771) (lf 10201333784)) (node (lf 11611234445) (lf 14832836821) (lf 778303) (lf 11677417518))) (node (node (node (lf 112709673787531) (lf 136353804124246) (lf 112709673787531) (lf 112709673787531)) (lf 1414164371814629402) (lf 53332690051161) (lf 3260743)) (node (lf 1253401) (lf 14564335817) (lf 1062978719843958954) (lf 3375481)) (node (lf 1026919682631073954) (lf 1712209) (lf 66528306159701) (lf 126454307012636)) (node (lf 1071953480082866318) (lf 14497276114) (lf 3318163) (lf 13087719478))) (node (node (node (lf 96216999387275) (lf 16241279072) (lf 96216999387275) (lf 96216999387275)) (lf 21475344440) (lf 893029) (lf 3424599)) (node (lf 87421711769739) (lf 120410282221707) (lf 130307900154029) (lf 3383707)) (node (lf 8486322024707362447522) (lf 114912858284177) (lf 2039929) (lf 10604027934)) (node (lf 63225878470707) (lf 136903762043033) (lf 3277083) (lf 14362001466)))) (node (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 30239992635415) (lf 68725987057755) (lf 3457327)) (node (lf 114910844690577) (lf 1026937276964864194) (lf 1908841) (lf 3359079)) (node (lf 88521357615247) (lf 13758980237) (lf 202317723697232) (lf 133050571571216)) (node (lf 58827831894059) (lf 133605092909203) (lf 2072701) (lf 14631067738))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 8120639541) (lf 1135028616763637916) (lf 3408193)) (node (lf 15944596496403) (lf 127007486173319) (lf 9150666052578913616040) (lf 3457393)) (node (lf 1466531) (lf 114912858300615) (lf 1666395090623021106) (lf 136349643374616)) (node (lf 15906349229) (lf 48934106587207) (lf 17249050873) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 103915929829532) (lf 1585320401457348688) (lf 3195211)) (node (lf 119309428007049) (lf 15638012041) (lf 62129722712141) (lf 3473785)) (node (lf 56628540203047) (lf 62127843434569) (lf 112434528969722038816768052) (lf 138548935098396)) (node (lf 132503030849709) (lf 66526426882133) (lf 3449251) (lf 12214599734))) (node (node (node (lf 96217938927759) (lf 15704342629) (lf 96217938927759) (lf 96217938927759)) (lf 614467) (lf 1941733) (lf 3359067)) (node (lf 120407194820755) (lf 129207314768011) (lf 8855504637150434525356) (lf 3506559)) (node (lf 7046897705) (lf 1080978823225868432) (lf 1693419988130267224) (lf 131951999451166)) (node (lf 819754100241744018) (lf 12765570287955625001034) (lf 3490077) (lf 1876026)))) (node (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 11437260579116744491030) (lf 53332555767837) (lf 3408183)) (node (lf 1204243) (lf 56630687948871) (lf 66527500755017) (lf 3539303)) (node (lf 10671571086) (lf 14832738445) (lf 141303419347121) (lf 95667712540696)) (node (lf 129204361715851) (lf 1744981) (lf 208915598770268) (lf 15436374118))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 94300641405253634983526424) (lf 6510338127) (lf 3522881)) (node (lf 954862087519248530) (lf 8486466154191170060422) (lf 1630362445917470762) (lf 3359091)) (node (lf 10773348927599370633250) (lf 113813078204559) (lf 133605898215603) (lf 100066027552796)) (node (lf 1360121175480778766) (lf 47834326425623) (lf 3162371) (lf 126455514972206))) (node (node (node (lf 25840603766799) (lf 133055537627226) (lf 25840603766799) (lf 25840603766799)) (lf 516127) (lf 63229100089443) (lf 3408207)) (node (lf 1269787) (lf 58829979639883) (lf 68727060930637) (lf 3219847)) (node (lf 127005338443943) (lf 62128917192781) (lf 136905641320629) (lf 100066161770526)) (node (lf 132503030833297) (lf 66526426882073) (lf 3383707) (lf 128655075131446))) (node (node (node (lf 113810124955787) (lf 131956831289446) (lf 113810124955787) (lf 113810124955787)) (lf 1663171) (lf 1612345848116297798) (lf 3539291)) (node (lf 1286173) (lf 8634058123378647646346) (lf 16175194343) (lf 10939924496)) (node (lf 11342766217) (lf 50033618214931) (lf 13872496542763149099064) (lf 11678277678)) (node (lf 7852204085) (lf 121510733439179) (lf 3490079) (lf 16241279034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1454184846f09c5 0x10fc19744e38a32 0x4ec271489786b2 0x138e16782968277) (w 0x16cc1a6834b05d2 0xd3416383489133 0xaa41e8489b8b66 0xba444fc297113b)) (q (w 0x228e37786969143 0x17ea452c4850c6a 0x22a631a88a78dde 0x1a6c455c6d50c29) (w 0x96c0ab84850376 0x22b644187e50f8e 0x22be434849910e1 0x9b2458c6ef0c69))) (q (q (w 0x442454c1111152 0x10ec12f811181d2 0x22ce430877b1002 0x22d603d836b0691) (w 0x176436b48b78b66 0x11fc119869d0af2 0x1b5e43488710fae 0x9bc31fc5dd0c7d)) (q (w 0x131c29c83ce9173 0x16cc154829705d2 0xf542b085a108f2 0x177c2fd88b29177) (w 0x96c118826f0c6a 0x1b4a45ec7e50e6e 0x230631c88bf8daa 0x230e36986d50d69)))) (q (q (q (w 0x22ec1e848c58a32 0xb3c1f948bb87aa 0xd1429c83cd118f 0x16842db85b3098e) (w 0x177436d48c98ac2 0x232e11d826e8db7 0x22bc466c4630915 0x21b42db85b3092e)) (q (w 0xb4c1e848cf8b72 0x234e12c87f291a3 0x1b4c2eb86391196 0x8ec2a588cf0afe) (w 0x16dc43888bb0e5e 0x234e469826e91ab 0x228446bc3ed052d 0xf4c29c84c705d2))) (q (q (w 0x15842d084790b66 0x236637786109143 0x97c2bb81bd0d9e 0x1cc438d871f0932) (w 0x15fc24c87be8e3f 0x175c30886d3037a 0x9bc31a86390bbe 0x97412d87ac8e63)) (q (w 0x1c7c11d873091b7 0x1cdc06088bc8e3f 0x236c38f87e50ef6 0x45445386ce8e3f) (w 0x10ec11980c10af6 0x21743f087770e6a 0x8ac46d871f1122 0x15c04380850042))))) (q (q (q (q (w 0x3062a584791132 0x1c7e36986d50d0d 0x1cd62bd873188b2 0x1f8421d88998466) (w 0x116245ec89110ba 0x126428c48dd8882 0x1ad446e877311bf 0x12642bb48e18d0e)) (q (w 0x5406083d091c7 0x16e42db83970a7a 0x122c17888d51176 0x1584174829711a2) (w 0x228446482f508f2 0x16842d984c9031a 0x229c34140c187a6 0x1b4c2eb88e09143))) (q (q (w 0x1bdc2d848a791c6 0x4542ff85db1193 0x16c208ac44104be 0x23562ef88d18dda) (w 0x1bbc36748e58d9e 0x30429c83d291cf 0x23a611d857a8183 0x15ea475c3f3079d)) (q (w 0x238411985d70da6 0x1a0a470c8830fba 0x228446e48ed8dde 0x2384453877b1166) (w 0x1bbc37648bd917a 0x1164470c5b10d06 0x1f9421d825b11df 0x228c36748f190c2)))) (q (q (q (w 0x1264471847f11e7 0x23de377862691eb 0x116412888f98d06 0x1ff447dc43b04b6) (w 0x23c247ec85d0fc2 0x23ec3fc48ff91ea 0x23f447f88590fba 0xd3c45e811f01be)) (q (w 0x16e42db85b30692 0x21fc1b3871091f7 0x1ddc1b386fc91fb 0x22dc04488bd022a) (w 0xfc19181af0342 0x16dc47d80570676 0x63415982990b72 0x2d405e8754822b))) (q (q (w 0x67c06f80e3002a 0x55c10b87c704a6 0x175c314869b090a 0x16c437886f30baa) (w 0x1f94400843b04b6 0x85e0c688f510c2 0x8cc19dc8e50af5 0x1f843aac43b04b6)) (q (w 0x152c10b889110ba 0x21643aa87dc842f 0x23ac08a82171106 0xa642dc85b70a96) (w 0x117426682b50566 0x101c2d085b3098e 0xaa414b82e90b46 0x2304137411588f2)))))) (q (q (q (q (q (w 0x1a723aac57b042f 0x22de242869d8bb2 0x5f40a7819d02e1 0x45445ec22b044a) (w 0x16cc26682b50566 0xaa414b82e90b42 0x23d4434411588f2 0x14ec08a886d10e2)) (q (w 0xba4263845d0a72 0xa6415982a9052e 0x11e42d988bb0182 0x16842dc85b70a96) (w 0x1322060c5630ac2 0x4562d981350272 0x1f4c45dc25b0b61 0x9742d848c183ea))) (q (q (w 0x4ec0fb821302b6 0x1714357860d0277 0x118434886930b82 0x1e4429788f50906) (w 0x1a5c24c88431012 0x230436985d70d6a 0x238c36785df0dda 0x118409d848082b7)) (q (w 0x173c35786930c1e 0x193432885c10b8a 0x5c0ad82a50c96 0x1bb435a88c1002a) (w 0x1b4c2ef85d70d2e 0x14bc24c88e30d9e 0x4ee42188090f22 0x840b681f50029)))) (q (q (q (w 0xb440a7834b033a 0xaac24a848b0302 0x152c09d884702b7 0x213c2b18597064a) (w 0x13242dc884b0b6e 0xbc441f843b05ea 0xb0408a80c11082 0x16cc26382e9052e)) (q (w 0x4ee23c85610b42 0x8b430d86db0afd 0x1edc0b682250382 0x53c1a5819d00ae) (w 0x5440c0849705a2 0x16cc15584950916 0x15fe0c6854b08f2 0x211c2e2c8e511c5))) (q (q (w 0x143f782590afe 0x152c09d85490736 0x212c2db884f0ac6 0xba414b84c90b72) (w 0x20fc21d84790ac2 0x21042d984c705e2 0x4ee2d081150182 0x8cc2ef86cf0af1)) (q (w 0x22f42d887d30dda 0x152c23c847b0932 0x9bc45886108aff 0x8b43db860d8382) (w 0xd2c06d819d00ae 0x60416882d7029e 0xaac24a848b02a2 0x1fbc12c857f108e))))) (q (q (q (q (w 0xe6c29e80ad000a 0x212c2db884f0ac6 0xa5c264818d0b72 0x10ec23c856105d2) (w 0x16cc26382f1107e 0x168408a80c11082 0x56e2d9815a815b 0x9322bfc8e70c39)) (q (w 0x16c437885d50c52 0x7943f782590c1f 0xf9439580ad0a92 0x20fc21d813b07aa) (w 0x131c26482f1031a 0x21042db884f0b66 0x2b62d081150182 0x15e409dc22d0449))) (q (q (w 0x8aa328c4990c97 0x1a5c240869382a2 0x117432886cf0bbe 0xbc420346518932) (w 0x8cc47285788d5f 0x19443e946db84b6 0x1abc41f843b0db6 0x14e429d88470932)) (q (w 0x210442580ad08c6 0x16dc2a580c1109e 0x168408a85a30b72 0x9fc14184c6815b) (w 0x16842d980ad0183 0x5c403e88a6815b 0x841a783d5002a 0xa641a6834507a2)))) (q (q (q (w 0x8940a8817d0906 0x126423d85b30456 0x194640d87a30d2e 0x19442ef86cf0c95) (w 0xb4425b464b8932 0x1254245834502c6 0x16cc325887d0566 0x16e4443854b08f2)) (q (w 0x192e43585b71116 0xb44328c181096d 0xacc24a848b068a 0x1e462dc85b70b66) (w 0xe5c32586db0fbd 0x222c24c854b0a92 0x21243c8887d0b6e 0x10ec2dc888708f2))) (q (q (w 0xf3a325c0ad10d6 0x115236dc8e307aa 0xd8c14383e10826 0x1a442e086430a32) (w 0x1a1c35a847f08c2 0x1b4c2ef85d70d2e 0xa5c18186db0d9e 0x14f41e982990552)) (q (w 0x14bc2a5843b0c96 0x206c40c87a10ac2 0x222c24c886b10ee 0x21243c8887d0b6e) (w 0x16e4056888708f2 0x1e461c984068c97 0x21242d1864b10b6 0xaa41e9464b815a))))))) (q (q (q (q (q (q (w 0x211e17382971087 0xd2c458c31109c5 0x1bb445d87de9183 0x1b3c00a85df03ea) (w 0x21f414b86db05d6 0xf4c15982a9056a 0x1524423885b0876 0x1e8c2b0854b08f2)) (q (w 0x222c2dc88871036 0x2b4424886b0b6e 0xbac00a46db8c96 0xaa415a8847852e) (w 0xd9c453887c9177 0xf44389849507aa 0xd2c03a80850042 0x16cc1758311002a))) (q (q (w 0x1aca453c81b0f46 0x146437688e78dde 0x96443e84990b62 0xd3c16887fb0916) (w 0xbfc14b80410696 0x216c21d88bb114e 0x192c36d8393072e 0x15842a584790b66)) (q (w 0x16e4443881b0f46 0x212443585b71116 0xacc1e9464b815a 0x192c23285390db7) (w 0x2b43d1881b1092 0x9740df40ad88f2 0x124c0a881670f82 0x21f411984970fbe)))) (q (q (q (w 0x1b4c471857b0aee 0x1a1c2ef85d70c22 0x192e2d984590d06 0x192a453c36f052d) (w 0xd341a28057069e 0x4fa45dc54b0b66 0x58c304814f034e 0x1f7c32382290b9e)) (q (w 0x8cc11b84a3050e 0xdec43e8177045a 0xf04471857b0aee 0x177c2eb866b0da6) (w 0xc0c22c86830d0e 0x11e41a782c7052e 0x20643d187a10a96 0x10f41ec88771036))) (q (q (w 0xc8c14b41a78532 0x21f402582ab0947 0x1b4c2f288e30122 0x1a1c34485d70bb2) (w 0x206c2a5847908b2 0x97447088dc8b9f 0x1ec03c87c10eea 0x10f41ec85cf0e26)) (q (w 0x7d411245cf80ae 0x8b411987df0bcb 0x177c31a826f11d7 0x1f0400a825d11a2) (w 0xd9c389807b00e2 0x69c1a480230b9e 0x16cc203885b1176 0x158c2b085a30b42))))) (q (q (q (q (w 0x16e4443881b0f46 0x10f42db888b07b2 0x4320d3c0ad10d6 0xbac18b8015017a) (w 0xadc3998127052e 0x8ec38987510556 0x15ec1b3841910fa 0x1b3c22c845511c6)) (q (w 0x1e8c2a584790d06 0x122411540bd9036 0x9ba086c1f50a92 0x18e408687df04b6) (w 0x23ac2bd86d30bae 0xadc14b82eb002a 0x118447a887d0556 0xa1c32185c10d22))) (q (q (w 0x152c23c836306be 0x20643d187a10a5e 0xd7e14c88771036 0x23ac15582b7108d) (w 0x1b4c471857b10fa 0xd7c22c86870bae 0x177c33583c106f6 0x168c2a58479017a)) (q (w 0x206c3d185610b4a 0x222c1ec85b9110e 0x2b4435843d0b6e 0x152205ec299034e) (w 0x119400a835f815e 0xb9c14b82ab055a 0x216a1b1c40b05e6 0x168c23c8363017a)))) (q (q (q (w 0x69c40d87a30ac2 0x1c4c1b3864a817b 0x1f7a1b1c05700ea 0x21f4119849302d6) (w 0x175c36988e30af6 0xa5c16884590d0e 0xd8c1a5834f0622 0x206c2a584790b66)) (q (w 0x1fec12c88ee86c7 0x16cc020834b069e 0x237438f857a8913 0x102c07b877511d6) (w 0x206c1a7831105fe 0x170602b864a8b4b 0x1f0412e88eb0ea9 0x17041b3871300f6))) (q (q (w 0x122400a85a50696 0x16cc0d380bd06c6 0x1e8c2b085a30a96 0xf642dc88871036) (w 0x21ac21e85b71116 0x96446840bd815a 0x15ec36787fb0bbe 0x222c1ec854b11d6)) (q (w 0x2b4435843d0b6e 0xd8e1b188ba834f 0x19cc47185db0db1 0xa6415b83c110fa) (w 0x10f41ec854b06c6 0x1226341845886c7 0xd24335834f0bbe 0x103414c803d0782)))))) (q (q (q (q (q (w 0xd8c00a82f31176 0x2f41bc81a70736 0x222c43583d9087a 0x16cc3d1881b110e) (w 0x15842d185b90b6e 0xafa05ec0ad076a 0xfc231834d1136 0xc17a84cd098e)) (q (w 0x22643ee41a78b66 0x23d444c87e086c7 0xd8e1ec843d06c6 0x169643688af0dad) (w 0x9bc24282151165 0x18d434d85ff0242 0x177c2eb85db017e 0x1bcc37b80dd01b6))) (q (q (w 0xf6c2d887370dda 0x6740a788f10306 0x1f94456825b03a2 0x169421e83631106) (w 0x14ec1a786af0456 0xd240c6845d0a72 0xfc417484cd098e 0x94011801f052e)) (q (w 0x16cc14c82b7055a 0x16e42db854b08f2 0x542b185610b46 0x168408a83b5034e) (w 0x8562ee8600817f 0xd341a582e9114d 0x9b2156c5b300ea 0x1bb42ef83638c6a)))) (q (q (q (w 0x169612c83f18b62 0xfc22e0c68d0bcd 0x169440045cf887a 0xd8a300c43d0bcf) (w 0x21c2325c1bd11b2 0x180605685b70c02 0x12641b388c511c5 0x8cc11487e08d23)) (q (w 0xd2c0108755045a 0x59411446d78b66 0x1b5c1a788ee8db3 0x10f42dc854b0d22) (w 0x23f447746d787b2 0xf6421e85b90dae 0x101c29c84c68daf 0x168c2d085b305e2))) (q (q (w 0x1ff434887f88b47 0x152c1ec86d704b2 0x5405f82ad0b72 0x168408a83b5034e) (w 0x1fca36bc4790ac2 0x1db412f811301d2 0xd3c1a58057010a 0x175c2fd86b50a32)) (q (w 0x16cc36786d30bbe 0x1cce46c86b28d6b 0xd3c0c685190376 0x1eec1a584c904ba) (w 0x5440b280210a76 0x8cc3eb8229044a 0x110c35a8579045a 0x1b5c43688cf10a6))))) (q (q (q (q (w 0x168c2dc854b0b66 0x4541da81a7002a 0x1c1235ac0bf0b42 0x177c37685b104b2) (w 0xf6424c85770d9e 0x1c3c38a8711087a 0x16e42a586010d6a 0x69c00a80bf055a)) (q (w 0x168408a80ad076a 0xab623c8561017a 0x15240c0815b096d 0x118c24584950992) (w 0x16cc05f839b055a 0x15842dc85b708f2 0x69c2d181150ac6 0x168405683b5017a))) (q (q (w 0x33412f826e817f 0xa9c32785cb0bd6 0xf041e182750036 0x18e4469843d07b2) (w 0x1b4c2ef85d70cd6 0x183200dc5790d9e 0x6c40087c704b2 0x894116824b019e)) (q (w 0x67402b816d0426 0x5441bc814f0696 0x152424b818105a2 0xaac0ad848b092a) (w 0x131c17482970582 0x11e42d9847b08c6 0x15842db83250a96 0xed40d381150ac6)))) (q (q (q (w 0x63404f80050b42 0x56e0fa88bc8037 0x96419d82330fba 0x21a421e83d90ff2) (w 0x16dc2a584791106 0x142d081150ac6 0x152c2e241a78036 0xa9c0ad87e0854f)) (q (w 0x16e423c83d90466 0x142d081150ac6 0x69e21e81a70036 0x22ca153c00502b5) (w 0x1f1a156c77b0196 0x171602b8089037a 0x171408f80df04a1 0x18a430b85ff055a))) (q (q (w 0x1bdc2ea85d90bb6 0x10f42d886f10dea 0x16dc0c688010b6e 0x69c153c2a70fca) (w 0x4542b185b708f2 0x69e00d85a30b42 0x442153c5b7054d 0x16c2065c43d0196)) (q (w 0x1b3c2ef86ed087a 0x69c15383d90af6 0x4542b1854b08f2 0x44600d85a30b42) (w 0x15e4119815b0fad 0x16c437685df0d9e 0x4542b1854b08f2 0x22bc43880050b42)))))))) (q (q (q (q (q (q (q (w 0x110c2dc886d0b6e 0x6c2d1811110a6 0x96c0ad87ca8223 0x11e400d811104b2) (w 0x142d081150ac6 0x1e41b7834a8037 0x23d434882990e0a 0x1fe440087fd07b2)) (q (w 0x16e42db85b30fe6 0x45612c85ce8223 0x56e112822d0ea9 0x8cc0a882230fad) (w 0x1a6c2bc8481045a 0x1bcc2ef85d70d9e 0x214c22185b10dda 0x21b44388869115e))) (q (q (w 0x152c0888259022a 0x132422e85b90b6e 0x11fa088c5a10b66 0x1a6c47183fd076e) (w 0x17542eb86cf0cf2 0x1bb437886f30bbe 0x1db422180e90b62 0x21c443488af10a6)) (q (w 0x8943ee411590da 0x238c2bd822d0466 0x10f412c83d911ca 0x1f943498484834f) (w 0xff445982ad077e 0x176c33c869b0bfe 0x1bcc37b85d50bae 0x1dec07485b10de2)))) (q (q (q (w 0x9640d3888310c2 0x56c3f041a7887a 0x32e1ec82590196 0x8b411982250fc1) (w 0x17ec2ef86cf0af6 0x21743bb83d90196 0x96408a81a71122 0x15da065c5b90b6e)) (q (w 0x12641ec825f11ca 0x20043fe8761087a 0x44406587f30ff2 0x14ec16d82e9052e) (w 0x1324266845d08c6 0x11e42d980bf0036 0x15842dc85b70a96 0x2f42d185a1015a))) (q (q (w 0x16842d980bd0182 0x2b61b384588037 0x2f612c825b0f95 0x2fe21d843d107d) (w 0x214a060c0f70815 0x32e05f88410886 0x1d82088c0e90225 0x97c12c87af0112)) (q (w 0x23041a6411584ba 0x10320d3c5b302b7 0xbcc1a68223807a 0x11043b542a78b66) (w 0x111c3b642ad8876 0x6f21dbc2ad10a6 0xefe3ae8761032e 0x97429dc2590f5d))))) (q (q (q (q (w 0x106409087488b43 0xf641f2883f0e56 0x14622d1c45908ae 0x1acc13784590aea) (w 0x21622bac6350d06 0x15022e2c83f0566 0xe2c2e5c3cf0762 0xb2c24384b48b9f)) (q (w 0x17ee107856c890f 0xf4200ec01d0059 0x1a5a300c2c7059e 0x193e289860d91ce) (w 0xaf4348c369052d 0x18d41354693858e 0x80c0fb46b58bbe 0x6b40d885a88da7))) (q (q (w 0x1bde47b86348daf 0x1232388c4e50a49 0x1b94342471582ce 0x1e4c00a476b8dc6) (w 0x2243e847a19016 0x1f400a47c78f5a 0x1eb43e78783108f 0x20a442387c890ef)) (q (w 0x177c37048478f56 0x184630881be9107 0x18f4445c25904d9 0x115c448c68b0bb6) (w 0x229e346868a9133 0x22ce22b88ad8c7a 0x1842331c6b90cc5 0xcca308c6350bbe)))) (q (q (q (w 0x22ee34185df0cba 0x1882332c68d0cc9 0x228422b48bd8bae 0x1b8c37286369183) (w 0x19de3778676918b 0x1b9431448cf8d06 0x203c3cb801491a3 0x203e12e826c8f2f)) (q (w 0x52459c8b304d9 0x523d5c7ab1052 0x52414c79b1026 0x19223c3c7eb0f0e) (w 0x234e30582870ba6 0x16c246ec2b30689 0xb9c20646f38de6 0xfa446b48e7884e))) (q (q (w 0x1ee4044882c91af 0x23c6371859c91d7 0x23ee3cb807f1059 0x20ba30bc5d90c2d) (w 0x5247ec82900fe 0x202c3c9882b00fe 0x21023c9c8fd087a 0x1e4c47fc43f0892)) (q (w 0x20bc04487ba8f27 0x20ac04487b69203 0x1eea480c901087a 0x523dbc7b7087a) (w 0x101a3cec2970f3a 0x215a481c27f0502 0x218a482c8670876 0x1872483c8730876)))))) (q (q (q (q (q (w 0x18fc44549098dde 0x87448486349217 0x11dc23c85a6921b 0x19be36a866e921f) (w 0x1af2335c6ef0cd5 0x18d2488c5190bba 0x1e0c00a491391aa 0x177430d49158f9e)) (q (w 0x198248cc1bf122f 0x59c115491b8cde 0x247e2138296923b 0x1f5c3e983d90fc9) (w 0x248e33586829243 0x17fa492c6e50dc5 0xfbc2c845ff8bb6 0x177c313824e924f))) (q (q (w 0x222c495c6351253 0x24be1198870925b 0x1b7c30249318fae 0x47a302c13f0c4a) (w 0x1a2c22b46258112 0x190c14345db8bb6 0x4fc2e9860a9267 0x182e179840c8ba7)) (q (w 0x164249ac25b0ebd 0x10f43b649378ab6 0x10ec3cb444b8896 0x236434149399052) (w 0x22b6456826c9277 0x1fba49ec63d04d9 0xf3a49fc7f3087a 0x4dc1154941872a)))) (q (q (q (w 0x1f408f49438266 0x9f414083d2928b 0x97412d87c6928f 0x243648682709293) (w 0x187a4a5c25b0fad 0x87c4a6c24f11a2 0x1dae3b5845a843f 0x9b24a7c55b0a85)) (q (w 0x3dc08c49518c22 0x255607b801492a7 0x1a0c32ec6ef0cb9 0x19e6372867892af) (w 0x1872336c3f90cda 0x156c2c6461d8d6a 0x17f633185fc92b3 0x18824adc90d0fad))) (q (q (w 0x9f415f46219156 0x1d7413287ae857f 0x99c13187609157 0x101a455c8ab04cf) (w 0x1434249495d85e6 0x59c0e9495f82ce 0x1ddc24c848292c3 0x183428c49638ee6)) (q (w 0x1dcc3bb849912c6 0x8fe302823e92c7 0x18163bf87b30029 0x251c3bfc9430029) (w 0x201c3c780148f67 0x210422087688f1f 0x11043b947698896 0x117c3ba494390d2))))) (q (q (q (q (w 0x117c43549658ef2 0x25964b2844110de 0x259e3b8844110cd 0x1e6e3cd84410eb5) (w 0x15024b1c9630ef5 0xf3a4b4c47308f2 0x5c24b5c3e9071a 0xb4425a41718266)) (q (w 0x163a4b6c52b0a4e 0x1ada4b7c47508f2 0x106c42949718bb2 0x13ea4b9c74d10e6) (w 0xdda4bac4770636 0x1a8a4bbc28d0522 0x25e636786a38dde 0x9424bdc2b70695))) (q (q (w 0x1754478497d832e 0x9ba368c57b0da2 0x55c308c5af0c22 0xb6c1bc840e91e3) (w 0x2606399851492ff 0x18ac4c1c6d50d85 0x261e2d78268930b 0x4624c4c6ef0d7d)) (q (w 0x5f40b7498b8242 0x263e15a8026931b 0x10fc21d88f111d5 0x21400a48eb80ae) (w 0x1674462826a9323 0x1b82462c5af0842 0x1aca4c9c4bd0d46 0x1b9430f49959312)))) (q (q (q (w 0x220c35f49978d82 0x1afe0f785330b3a 0x13e2441c8f70d9d 0x23e422d499988ee) (w 0x24ae495826a91f3 0x65c0e086210431 0x214a310c5af03de 0x16fa4cdc82f088a)) (q (w 0x430185bf8dba 0x15343bd499d827e 0x177c370859c933f 0x268e37286c09343) (w 0x1b3a2bfc57f0431 0x54424249a59312 0x26a62d7826c934f 0x26ae36086e50d31))) (q (q (w 0x1df24a8c15712a1 0x16bc325499f933e 0xafa4d7c197135b 0x234434c49b1858e) (w 0x175430981ba9367 0x26de12889b58c52 0x20a24dcc6170375 0x26c41a449bb81ee)) (q (w 0x1bdc13649b1869a 0x26fe0d581a4937b 0x18a44e0c6e50c25 0x10e61d584389387) (w 0x1cda30ec61d0435 0x94239bc2310466 0x16bc13586f78dee 0x271e04b812a938b))))))) (q (q (q (q (q (q (w 0x23120b7c13302dd 0x153421f87470466 0x21bc21f88389393 0x1f5c21f87d09073) (w 0x21c421f883a9397 0x20f421f88729077 0x10ec21f882c939b 0x18ac127482d9336)) (q (w 0x273e208859c9337 0xa5a4e8c4210b39 0x7bc12949d386da 0x55c0e049d58b5e) (w 0x17762ee863093af 0x119a318c54d0b39 0x1b82233c13908e6 0x276e12789d991ee))) (q (q (w 0x13424eec0850239 0x16724efc043008a 0x20a4076897313b6 0x21cc2d787f303de) (w 0x14d24edc0df076e 0x13424cbc219132e 0x20aa4f0c03f0082 0xbc44f1c82f087a)) (q (w 0x15f24f2c8ff0196 0x14624f3c45b0e3e 0x12642be49e986ce 0x27b627284c893d7) (w 0x1d9a4f7c5d90c75 0x1db23b3c43f0882 0x1d9e3b3882f089a 0x169a4f8c3b705e2)))) (q (q (q (w 0x16bc49549f38a96 0x27d645785149257 0x24aa4f7c9ef0d6d 0x8cc41d49f783de) (w 0x1c6c220872e93f3 0x27f602b81bc93f7 0x17644ffc63b04d9 0x1d7a500c5150d6e)) (q (w 0x247a3afc7d70882 0x280e203891f8846 0x108e21184270f39 0x201e409843f100d) (w 0x6f24f1c8ff13c5 0x26062d787bb1302 0x1d924ebc5af13ad 0x1e6c00a88290882))) (q (q (w 0x199c36e86028f37 0x55c3104603827e 0x175430981be8c43 0x27ca360c5370d82) (w 0x1d72502c53109a6 0x1dd23aec7bb0882 0x1aa2503c86b0882 0x282e3168a098d72)) (q (w 0x27da506c17b039d 0x8442b44a0f81be 0x2752508c5ad0b4e 0x65c509c4851366) (w 0x1a9250ac45f02ae 0x10fc3c74a178dca 0x175c4cd4a199052 0xde429b86c38d86))))) (q (q (q (q (w 0x25364a682189337 0x282e1288a0b097d 0x286e2ea862904a1 0x18a450ec5af04a1) (w 0x175431b888a943f 0x25c44f44a1f943e 0x27a439981bc9443 0x288e48f840c8e67)) (q (w 0x6f44e0c9c10d49 0x2642512c5af0982 0x1f3c3c189cb00fe 0x1fb421f87f28f07) (w 0x23f421d88fa9323 0x23ee4168325010a 0x289e3f8843b0fe5 0x10ec42c4a2981ee))) (q (q (w 0x10ec42d485990d2 0xa042074a2b90d6 0x10fc4194a2d84fe 0x1b74333483390d2) (w 0x12644f346678c86 0x152c2bd49e786ce 0x195636e8654945f 0x1b76430882512a9)) (q (w 0x255604280890c09 0x167a518c0f70f0d 0xca42424a3389aa 0x175c352869b0982) (w 0x70430986150baa 0xca62d7845f032e 0x145a2ebc393081d 0x1b5434d46a589aa)))) (q (q (q (w 0x1b56159834c8d37 0x142c46e4a358a16 0x28de01283d291bb 0xf3c51cc3af052d) (w 0x28f618c86011477 0x28fe044850f0691 0x29060108025068d 0x12d2521c2a90689)) (q (w 0x2916292852b030e 0x8aa523c2b507a5 0x83c2b54a4983ca 0x12fa525c58d0b2a) (w 0x1aa428a81bb08fa 0x17542ec86b30c26 0x189c314862d0bbe 0x65c2d784d504a2))) (q (q (w 0x17662d78a0a8bab 0x16322efca050979 0x62c2594a058a96 0x120a505c58d0b22) (w 0x74a306c5190c1a 0x264c2cf4a4d833e 0x293e30b81bc9327 0x294628780890699)) (q (w 0x5c230dc9110c35 0x2446115822502fa 0x1c76393871d0029 0xa1c00085bf0c85) (w 0x143428484648b7f 0x5060a080148c87 0x16cc2c684791495 0x17660cb85d88e4f)))))) (q (q (q (q (q (w 0x4fa529c9c313a9 0x220c4f54a5591a6 0x295e1d885a69107 0x119252cc5dd049d) (w 0x10fc435446588e6 0x10fc3dd4835906a 0x22b422a4a5b8f6a 0x10d41488436915b)) (q (w 0x10de29e85a6886b 0xf3a52ec68d0d75 0xbb42064a5f8726 0x235c1e84a61884e) (w 0x29961d9854094c7 0xd121c7c38f0816 0xfac2c64a6785e2 0x62c2c844b18962))) (q (q (w 0x16cc36a4a698b1a 0xc3c0d48a548dab 0x167c11b8239074e 0x9ac08181050b3a) (w 0x8de31a85f30dc2 0x8e620783130815 0x1bc22f9c1f10449 0x29ae2d883f70cf2)) (q (w 0x16fa536c43b082e 0xbf2537c2dd05c2 0x29c62058407008a 0x29ce104853d0ad1) (w 0x12f227cc31d09f1 0xb340164a7589aa 0xb360c4802d803e 0x29de1e3892308b1)))) (q (q (q (w 0x16fa508c5b31421 0x13e22dfc37f06f6 0x13e62968525036a 0xfdc35486b90cf5) (w 0x1162354c2df0982 0x1841ad81131142 0xf94398857c9143 0xc6420647318932)) (q (w 0x21cc2db887094f3 0x6e00d854494f7 0x28362878a0d03a5 0x29f6022803d0691) (w 0x1152378c6f10b61 0x2a061fc8a7f919e 0x1ad62d886b50dd9 0x16cc17484eb098d))) (q (q (w 0x2a16092811c9507 0x234a52eca5d0d15 0xcba1d1c13f0746 0x16c2469c45912ae) (w 0xd6428946f58dea 0x2a2620c88ac950f 0x1152545c17b02e1 0x1b8e37186e50d0a)) (q (w 0x1bc2546c4211159 0x105c4564a8f8dca 0x192632482869523 0x11fa549c51d0b69) (w 0x16ec2da464f8c9e 0x1bb44768452952b 0x19ce346867291db 0x145252cca590df1))))) (q (q (q (q (w 0x2a5e34b86ef0d66 0x16c412985dd0df1 0x2a6e4ec859e9533 0x22e43474a9d849e) (w 0xd240118344953f 0x85e10b857c9543 0x11fa551c35908ad 0x233c22b4aa58d36)) (q (w 0x1ae43448456954f 0x60c11446b78d6e 0x58e0b1848c8d73 0x125253fca7f07ed) (w 0x18a2328c48b0ca2 0x1632314c251151e 0x169a547c4a90b76 0x2a42554c5b70ab6))) (q (q (w 0x1a0c22b4a918876 0x2ab628385b49557 0x1bb637686ef1555 0x12ca555c3d51159) (w 0x2ac61148aaf8302 0x1462323c647050d 0x1a2e345868d0d76 0x15b235dc4470b61)) (q (w 0x2ace2a085490412 0x146255ac0cf0199 0x1a5c37784990d66 0x13f454a469788fe) (w 0x23b647685b08ddf 0x115a55bc5b90b69 0xd6c030833112ae 0x199e33382869573)))) (q (q (q (w 0x19f245dc8bb08b1 0x13f42da467d8d1a 0x2af61d784069577 0x291252cca590b61) (w 0x2a7c22a4abf89fa 0x131c02382fa9583 0x1bb435d4ac38992 0xa7c19746bb882e)) (q (w 0x26f64de82528ddb 0x44a313c9a10c4d 0xa6419949a180c2 0x2b1e118826e958b) (w 0x72233c28308cd 0x4e4232401d82fe 0x7e609b81f888cb 0x5d20b6c13302d9))) (q (q (w 0xa041cd41758266 0x15a623c85688737 0x11a22b5c4790ad5 0x9f415d44698272) (w 0xe76140839c8577 0x68a0d0c1350341 0x4d40d241a3826a 0xbee13f82fa834b)) (q (w 0x121a0b9c13302e5 0x9f415e448788ea 0x7de09b81f6857b 0x15b22fdc4790bf5) (w 0x9fc17f456d88f2 0x13de23b84f685ff 0xbe217ec27f05f9 0x9fc18042f984fe))))))))) (q (q (q (q (q (q (q (q (w 0x22c613f88b08603 0x12da259c4750965 0x11dc27d44b788ea 0x12d623a84b488ef) (w 0xeda27dc1370da5 0x1fc4aa46d391f6 0x2556099898c91f7 0x190a4c6c135137d)) (q (w 0x11e453946438272 0x15662388558937f 0xb8a172c27705c9 0x11b425342e384ee) (w 0x155e2388556894f 0xe0a1c3c279070d 0x9e41c2438384f2 0xa9613a82a4870b))) (q (q (w 0x1da2098c13108c1 0x1e4c3b444619202 0x1e0e3c1875e8f27 0x293245ac50f1169) (w 0x9f4349490180fa 0x293608c83b68d27 0x28f236ec7a90db9 0x22ac1df4a3d928e)) (q (w 0x2fe05f85a2877f 0xab210fc261043d 0x10f453b426191d6 0x168e13b8a6e855b) (w 0x2282469c43f11a5 0x9e42df48a1889a 0x23ae21d8a808b7f 0x256a35dc4410d75)))) (q (q (q (w 0x1734000494b9296 0x17462e880008b9b 0x22e1c5c30001 0x172400045c78b8e) (w 0x1726303813e8003 0xa1a09fc609027d 0x1be42d842878c8a 0x17d637285f48b63)) (q (w 0x17a22fbc68d0bed 0x19042fc45e98c82 0x181e36f86568bf3 0xa1a2e1c6df0b85) (w 0x1b342e342878dbe 0x172636685c88b8f 0x1732000c6b10001 0x1a0432345cd8d02))) (q (q (w 0x17c631985f08c13 0x522e8c6330ba1 0x50c00a41338266 0x4e609c80148287) (w 0x5209ac1350029 0x1e2400a4137826e 0x19063ad80148c67 0x52322c79f0029)) (q (w 0x1e9400a46478f4e 0x1a0639d80148caf 0x52346c7a90029 0x1bfc00a46b18f46) (w 0x1e003814e802b 0x53a006c00d029d 0x1e2c0a740118022 0x11ac13d8130829f))))) (q (q (q (q (w 0x11ae14184648263 0x121a234c47308d1 0x11cc32144878302 0x1b361d689be8c87) (w 0x18ca09cc2830271 0x20540a7463384e6 0x118647f8460829f 0x190236fc5091201)) (q (w 0x205c32246418eca 0x191e41086468c8b 0x1a0232bc81f0cad 0x209434646818e8a) (w 0x1ac640d86b08d1b 0x25f200ac7090029 0xae41cd426384c6 0x1bb2372c0b3026e))) (q (q (w 0x19e432f46ed85be 0x1be6071824e8cf3 0x4da37fc9710a29 0x232a384c00d000e) (w 0xb7c535473b8c7e 0x1d6e28083488e8b 0x9b23c4c31d0a55 0x128452a478b8c7e)) (q (w 0xa641a3479f893e 0x1e9648d83348f47 0x2992278c4f11489 0xeb42a447a78756) (w 0x17f408943ad8a86 0x10417f45fd866a 0x26623d4c34b068a 0x2056292852d036a)))) (q (q (q (w 0x205e2d581b709ed 0x2a3a40dc34f0a2d 0x25c428b481f8aba 0x20964f782709043) (w 0x1a52480c78b0cfd 0xde42a246958ba2 0x256e3c586ac9237 0x167c4bec9d904a1)) (q (w 0x12a625484f89333 0xf4a27cc1e50275 0xae41e949bf872e 0x19e633c83f693df) (w 0x16d2532c9250d31 0x18fc1384a6b8a02 0x11da539c6eb14df 0x840994a778362))) (q (q (w 0x153420d86d09503 0x2b262a687548da3 0x29d2565c0730239 0x153422f88e312f2) (w 0x2b362d083f092f3 0x137e27084df14a9 0x181607c80f70c09 0x169a567c4d50a25)) (q (w 0x9aa2b2c565102e 0xde41e74817845a 0x15a6108856895a3 0x16b2569c02307a5) (w 0x1ab22b4c5a70ad2 0x199c1c2473b8e76 0x199e1ac88ec870b 0x10b6216842f052d)))))) (q (q (q (q (q (w 0x23b646488a71545 0x15a452bc3af14ad 0x2b5e26a859895ab 0xabc27f84ab0915) (w 0x233256cc4630957 0x118c26348cd8a0a 0x15f40ff855895b7 0x2b7e1ac88ee95bb)) (q (w 0x15862b0838b0a81 0x150a56ecadd0aed 0x642e845638ac6 0x19a4199832f006e) (w 0xf041e380a5070e 0x19a61bc8540870f 0x14cc29880a90705 0x139c17684c68153))) (q (q (w 0x139e1ac84588707 0x1c462dc84fd0e21 0x9aa570c29907a1 0x1b8c2ce4ae38ae6) (w 0x2b9e0d681a095cb 0x1232574c54d15ad 0x1152575c4950596 0xc4c5614aed8842)) (q (w 0xf42561c46315b6 0xb4c3884adb8572 0x2bc1124aef859e 0x2bce14f83c095e3) (w 0x9ac2b9c5730b39 0x2bde16d840c95eb 0x206a57cc35d0a31 0x109414b481b89a6)))) (q (q (q (w 0xc7453b4afb8852 0xf4253bc4c709a2 0x48c08c4afd8562 0xde416d85de95ff) (w 0x7e22efc40b081a 0x2c0611582290406 0x13fc2544b0382d6 0x15c56244a98b76)) (q (w 0x22c2562c11f07a2 0xf9c14b48b18752 0x10c0d04b0587d6 0x2c1e26384d109de) (w 0x138a584c3b31495 0x102a271c3af0632 0x90c2c74b0b81e6 0x26a586c5b70ace))) (q (q (w 0x260c2984b0f80aa 0x125c2454b118de6 0x2c5612185909627 0x15aa58bc22d0d69) (w 0x176a58cc4b3028e 0x233c1fd45db869e 0xdf457948cf88aa 0x157e2af8b149637)) (q (w 0x101a58ac1b70b55 0xa5a58ec31d062a 0xd645674b1f8632 0x142c159848a959f) (w 0x2c8e1d486ae9643 0xf42592c1b10341 0x159414b4b27856a 0x152c11685928acb))))) (q (q (q (q (w 0x134401f83488b27 0x2c8a17ac50705ea 0x15345724b23875e 0x2ca633583c095cb) (w 0x1152595c337080d 0xde41e9471f8e3e 0x2cbe143864c965b 0x11fa598c28d0865)) (q (w 0x1b2c2ab4b338532 0xb9c46b45578c12 0x2cde1cb83ce966b 0x15761c5855d0a81) (w 0xd12292c3150a49 0xda44e94b3985d2 0xdb4257881493a7 0x20562dd8501052e))) (q (q (w 0xa5a521c36d1485 0x295e2728aef14ae 0x15f2577c2a90f51 0x182436548e591ca) (w 0xf4c19f84089677 0x2c2e1cc8b0a967b 0xf4259fc3a90739 0x2c436d4b418566)) (q (w 0x122c16986509687 0x2d1e3c586c8968b 0x163a5a4c31b052d 0x2b2558c2471562) (w 0xf025a5c3670d16 0x159c2c84b4d86fa 0x2d462ee8250969f 0x15e22c1c5830b4d)))) (q (q (q (w 0x1f525a9c8711262 0x3e439f80bd1512 0x10843f34a8981de 0x1f8409185b90e7e) (w 0x23bc1ad83590e06 0xbcc08d80bd0fa2 0x2a24208840d0082 0x2d5405e88ac96ab)) (q (w 0x2d5e12e88ac96ab 0x2b25aacb551229 0x1b43818b5991c2 0x2a443f385b90fc2) (w 0x2d543ea8915017a 0x1cfc091870296b7 0x22b43418419015a 0x1f845ad811b11aa))) (q (q (w 0x2f454887e70b72 0x24545448b550faa 0x46e07c811e815b 0x2a263c1843b0faa) (w 0x2d56266851f039d 0x2b648a8a890159 0x8dc33b8ad107f1 0x16ec3f387e51242)) (q (w 0x1f441ac87e10b72 0x115c1a782c314fa 0x106405683d51122 0x1cfc3e580bd0faa) (w 0x1f3406f80ef01f2 0x2a242d987d90f02 0x3b448a4237922a 0xb0e0908119007a))))))) (q (q (q (q (q (q (w 0x104420b840d0fa9 0x1e2c22485b08f03 0x10f412e83f08fb3 0x108456048918fae) (w 0x22443ec87c69243 0x25241f847d9817a 0x23c448c08d064a 0x252600581b9000a)) (q (w 0xe541e9833f081d 0x10ec3ea80f71513 0x6e4047808d1292 0x1f643e9800b000a) (w 0x1cfc2108b56811b 0x25225abc1231293 0x272c5ab811901da 0x236046870300f2))) (q (q (w 0x9743e889cb15bd 0x2b7e12e8b589293 0xf3c1e982c9123d 0x1f5407b8395167a) (w 0x1e43818adf0876 0x1f9c2dc87e11292 0x1f4c3ed87cf011a 0x6e4448408d8fb2)) (q (w 0x1f5421d800b000a 0x1f4c1ea83cf072a 0x1f82448c08d0fb2 0x10643f285bb11da) (w 0x1f44390873f07ca 0x97403c81250246 0x4643ea843b1122 0xf541e780b1072a)))) (q (q (q (w 0x1f5c3ec87d3011a 0x1a3c3c08456811b 0x2b123c0c25d0f16 0x15d4056865d07aa) (w 0x16dc2dc87e50fc2 0x1f4c12e87810fce 0xf402087830fb2 0x1f5c03f87d106b6)) (q (w 0x23448a806d0e06 0x1a3c31f880e815b 0xf54046878308b2 0x8c3ec87d307a2) (w 0x1f5c04287d106b6 0x23605680730e06 0xf4c1ea82991175 0x1f2a056c43f079e))) (q (q (w 0x1a0c33b83f901c6 0x15d621f841908ae 0x10fc45380bd1191 0x1f9a3c0c08d0f8e) (w 0xf9420b87e50b6e 0x1c843c0845908ae 0x1f542ba873f0586 0xd6c0568379072a)) (q (w 0x1c0c3e38057087e 0x1eb4041887700ee 0x1f5c3ec87d3011a 0x2b62d287ca811b) (w 0xad4161c4050699 0xea40ad4575948e 0x1c8652382b507a2 0x3dc11b873f8b66))))) (q (q (q (q (w 0x10ec21e87d50fa6 0x2343ed87cf1396 0x23408f87d7015a 0xf9411d8ac0815b) (w 0x1bde37b888a846f 0x39e07280e70b99 0x22d2295c5b90a55 0x1064475478185d2)) (q (w 0x1e2e22e8b128f07 0x1f1e1d883a90a81 0x73a3e7c46709a1 0x3dc08f47d983ae) (w 0x28340b981d28fb7 0x1f9610285aa8fc3 0x19b65a6837d0cd9 0x74a1c1c38314ed))) (q (q (w 0x101a3f3c1d1131a 0x1232407c40d0162 0x2241a5487782be 0xa7c3d28b1a9123) (w 0x112437683868f4b 0x2322476c66b0cba 0x614016494984be 0x85a016c099013a)) (q (w 0x23cc24140998932 0x27611d84990afa 0xf420c2c18102e5 0x23ce08e82178046) (w 0xf424c6c0e304c5 0x1de2560c2290b16 0x262429b886f0882 0x8b40f282690c6a)))) (q (q (q (w 0x1d7c4b282290456 0x119c1bc815709a2 0x2042eb840f0eba 0x16cc3cd803f007a) (w 0xad40a883b70b5e 0x1d9c1598943067e 0xc7426642698ed2 0x1abc4f88297031a)) (q (w 0x11941d882510a0e 0x18d42a4854511ee 0x16bc4fb826b10de 0x2bc06f801312ce) (w 0xf4c15483cf1686 0x1fcc3b48767072a 0xfbc3974013876e 0x4c56fc2311262))) (q (q (w 0x1da41db8395079e 0x6344be40138ebe 0x283a4bec4cd0b3a 0x27ec582877b046a) (w 0xedc3b382e711ae 0x11043b289670ed2 0x2c4e523879a941f 0x283e2208a0f0ec1)) (q (w 0x1de42a480af1625 0x27c423d8465141e 0xedc3b3840505e6 0x283e22087650ed2) (w 0x283c589c6db0ee5 0xedc3b38769080a 0x6343994a0f8882 0xda418d84cd0eee)))))) (q (q (q (q (q (w 0x1d7414b8469092e 0x180424a84930dfa 0x1d404383930712 0xf43cd8a470042) (w 0x2374159834d00ae 0x259c2d7850b1686 0x1d941db87670ed2 0x18045a447338882)) (q (w 0x2cf62838a67098e 0x2b0411680990ef5 0x55c3af85b50452 0x1d741b48777037e) (w 0x15c0108087052e 0x16bc550834d0c02 0x1ccc1e883d51286 0x1d9415a8a470712))) (q (q (w 0x1da43b383b70882 0x29243af4ac192ce 0x35c0c4802e9693 0x62631f89a881af) (w 0x1df25abc9710d49 0x1b24352853113e6 0xc6c0c489f38d7a 0x1d944b3834f09c6)) (q (w 0x1de41bc82b507a2 0x281c28087770b66 0x291c1c9850712ca 0x142c4a18769076e) (w 0x17a40484b598ece 0xd9c191804b13e6 0x246115875e8097 0x6fc29b81571691)))) (q (q (q (w 0x1af435989171312 0x247c02545e98b5e 0x1a9428b877d09a6 0x1d437e83670bd2) (w 0x2d641a38a4100ae 0x1db43b289670516 0x16cc3bc8379056a 0x143c3ae85010eee)) (q (w 0xe4c2838965140e 0x250c3b483b7148e 0x27a2025c7670a16 0x15c03a86fd0bd2) (w 0x231c24c83471482 0x12c58288d70ef6 0x1ddc4a1875d12ca 0x1404285850f0a0e))) (q (q (w 0xf443b6876512ce 0x1de41c48379056a 0xedc3b38a470726 0x16dc3bd404b8ed2) (w 0x14644f9877d0932 0x1acc50389650d4a 0x119c46c8917167a 0x1ccc56087771286)) (q (w 0xa5c20683690636 0x2a841a7860109c6 0xe4c1c487790096 0xad452383d106f2) (w 0xedc3b3876912ce 0x27ca025c76d0eca 0x1a5a463c5af16a2 0x231c2db877b0932))))) (q (q (q (q (w 0xa642ea81970efa 0x1e6c01e834d0ec2 0x10344078a0701be 0xddc18d8319098e) (w 0xedc3b387690c02 0xd9c04785110096 0x14bc23d84670eda 0x1dec1348a4a8d2f)) (q (w 0x245c24b8499037e 0x1a9426a86bd0c9e 0xeac48f83cb0efa 0xbd4206840f140e) (w 0x15c045800b007a 0xd141a482990552 0x16bc23d84670d2e 0xedc3b3876912ce))) (q (q (w 0x23c0dc804b0eca 0x1a5e297876d06ce 0x1ccc3008a7906ed 0xedc3b3876911ba) (w 0x29f40458348901f 0x22e203840f147a 0x131c300831b06ed 0x119c34b896505ea)) (q (w 0xe541c9879b0ef2 0x203c4a1808b06f2 0x1d9c3b48967011e 0x6e4025876d076e) (w 0x28f4595408b8a22 0x2d5c373469787a6 0x1d9a4f9ca33101f 0x259c14b83890d2e)))) (q (q (q (w 0xdbc1db87690eca 0x193a1b7c76706d6 0x117c4cf88f508a2 0x1da2228c77b0932) (w 0x1d9414b8abd079e 0xeda47ac967076e 0x27645194a79880e 0x37c3b089d984c6)) (q (w 0x9442a58626957b 0x4d405787610a8a 0x133453e8467031a 0x2af4503850714ee) (w 0x104418e840f01be 0x23d445a875d14f2 0x259c2d78a030efa 0x1ddc46e8765076e))) (q (q (w 0x1da43b3836f148e 0x189e3b387691086 0x1d842ecc4d30bb1 0x22d606f84010646) (w 0x1c9c35384971549 0x1df426a8451097e 0x22d402488e7031a 0x1d745038965009e)) (q (w 0xf2c2878507052e 0xd1c1a482990552 0x1db43b2896700e2 0xdbc3b388dd1286) (w 0xe4c3bc83890eee 0x13e3b483b70c4e 0x23d615a8075068d 0x1a7c53bc9170379)))))))) (q (q (q (q (q (q (q (w 0x2b0620783b6954b 0x65c1318a4f0c59 0x1b844e84a4f8b5e 0x1514128854b11ee) (w 0x27462668467031a 0xc745278a07160e 0x1ce420383af052e 0x2bc07983cf0ec2)) (q (w 0x1d743be8ac101be 0xaa402b807b1406 0x189c28083450692 0xedc4b385af072a) (w 0x1d9c46e876d0eca 0x13a03dc76906de 0x1ec3cd80710eb6 0xdbc3b3876911ea))) (q (q (w 0xad403a834a809f 0x89411688c480e3 0xb203dc77d133e 0x29140db80550252) (w 0x1d7c03d85b90b56 0x2c141d88a0f0ef2 0x3cc1e785490e72 0xe543b68403015e)) (q (w 0x25ac4f882b308ca 0xb9c1a582a9052e 0x1c43cd876512ce 0xbcc3b4836f0a02) (w 0xb63b383b7009e 0xf3a094c91f0815 0x189e2058403875e 0xaa401682e7052e)))) (q (q (q (w 0x1c43cd83950696 0x13c179836f0a02 0xedc3b287690ece 0xebc205402d92ce) (w 0xcfc1e9475b852e 0x1c43cd8395005a 0xbcc3b4836f0a02 0xb63b383b7009e)) (q (w 0x1d9a462c151037d 0x177a421c7691086 0x1dea2efca171346 0x125c24c82d9160a) (w 0x5444c742d98eca 0x177c34c82d90902 0x16cc285894312ca 0x1de403a80710052))) (q (q (w 0x10141c983ff0f36 0x259c1548843072a 0xbcc173836f0ed2 0x27c45038767076e) (w 0xa60168777009e 0x27aa421c3d30ed1 0x11fc45186cf0276 0x11942b089650932)) (q (w 0xe241e783d508f6 0x1dca47ac3b70ed2 0x1dec3af88f50566 0x2bc1e783e7141e) (w 0x210c14c82b50f36 0xa5c48f83890816 0x1d943b489670052 0xbcc17389f10eda))))) (q (q (q (q (w 0x1ddc3b383b7009e 0x11443bc4029805a 0x2bc1e78549160a 0xe543be84d50eca) (w 0x102c208899288a3 0xe54228838f12ca 0x250c232879b052e 0xa6415982b50552)) (q (w 0x1db43b2876912ce 0xedc17982e705b6 0xa43be84d50ece 0x27c4503802d0eee) (w 0xe541e94451809e 0xe4c1c78ab2931f 0x1dec1f289790ef2 0x1a6c240438f8efa))) (q (q (w 0x2c141e849798d4e 0x298c4fd838f1327 0x1da44b3847b08ca 0xb9c16d876d0eca) (w 0x27c45038767076e 0xa40168777009e 0x263c3cd402988a2 0x1d9c3b4850b00e2)) (q (w 0x1014421402d876e 0x114401689430052 0x1d9c1b7804f05e6 0x1dac5194029876e) (w 0x269a027c367005b 0x1c6370822b1146 0x1afc564813b0ebd 0x16d42dd877b133e)))) (q (q (q (w 0x1de44b2804f0eee 0x16bc05787610a92 0x11ec2328a070efa 0x1bf43b687650822) (w 0x242c34f436f8052 0x103a228c47f071f 0xedc1ea8a7906de 0x1da442182b50f36)) (q (w 0xdbe3b483cf0ece 0x29f235fcb090b19 0x1d9c4b38ac1147a 0xdbc4ae836f0ed2) (w 0x2af21b7c3b70ece 0x103c3bb875d0822 0xdbc280850f080e 0x1d9c503877d076e))) (q (q (w 0xaa41738a3a86df 0xedc1b7876512ce 0x1dae3b387691086 0x283c3bc807b0ebd) (w 0x1ce41e783ad160a 0x1dac20580f3015e 0xa5c23d84650eda 0x1d944b382a905ce)) (q (w 0xedc1b782f30f36 0x1d9c3b48843056a 0x292c58c8a0a80f7 0x14c44ca851281e7) (w 0xdbe3bd899f0932 0x64c2aa855314a9 0x1a8c4c484bf0a62 0x204043879a8aab)))))) (q (q (q (q (q (w 0x12144d585308ed7 0xde42dd8269133e 0xa641c989650ef2 0xbac23d86930692) (w 0xa5c1ca82b50f36 0x1da403d83890552 0x14043b28967076e 0x1d9c28085b50ece)) (q (w 0x262436788e885d7 0x14c44fd83d511d3 0x1dec4cf8a63164e 0xb9c17988150f36) (w 0xedc3b48967068a 0x274c3b385010eca 0x1d943b3896705d6 0x1de41c4839506f2))) (q (q (w 0xedc03d839312ca 0x164c29842eb8ed2 0x1acc31f8989130e 0x2c1416886a50d7a) (w 0x1e6a168c367052e 0x1d9c15385938096 0x108402742a7876e 0x12c3cd80f50e72)) (q (w 0x103415380f307aa 0xb4414582e70632 0x1db43b2876712ce 0xde43be80290dfa) (w 0xe4c3bc8389072a 0xa9e3bb8769076e 0x1af42f489171189 0x143c02b875d0d4a)))) (q (q (q (w 0x16bc1738345068e 0x264c1db83790ece 0x11ec3b28967054e 0xa437e836706de) (w 0x281c3be84d50eda 0x1de44b282eb0eee 0xde43b483b70726 0x15543b042a780f6)) (q (w 0x126c18186a50d66 0xaa43278297093a 0xd9c26a82a70532 0x1de44b282eb0eee) (w 0x1ec1bc83930712 0x1d9c3b48967140e 0x1d8c3ac8765076e 0xa437e876d0ede))) (q (q (w 0xc6c17a407b8efa 0xad4154879b052e 0x141c263876912ce 0xa5a153c9f10ece) (w 0x299c18d89751486 0x131c26881b1054e 0xe541c9838908ce 0x1d9c283876912ce)) (q (w 0xf32168c9f1076e 0x1abc2838a6709c6 0x1d9c34b876885d7 0x131a17ac967076e) (w 0xebc14b8b1d13a2 0x1e6c05783cf0ec2 0x2bec39c82f514fa 0x103c06f82eb0552))))) (q (q (q (q (w 0x27c416886af148e 0x16bc3be807b0a0e 0xedc3b3876912ce 0x1ee23d876d0eca) (w 0xbae17582a91405 0xe2423382a71679 0x27c417583950726 0xedc3b3876912ce)) (q (w 0x7f40bc83a285d7 0x116c4f484d709b2 0x12fc29885370126 0x268c2e088a70d66) (w 0x184c30c88d9142e 0x1d841df81970127 0x1044160836d0eee 0x1d74473840d052e))) (q (q (w 0x12c3cd8081007a 0xd141a6834f00ae 0x1d8c3ac876712ce 0xa437e876d0ede) (w 0xe241ca8379140e 0xedc1c989650ef2 0x11ec03d82eb0ed2 0x24c1df404b8eca)) (q (w 0xd9c3b787630eb2 0x1962049c761032e 0x5e617181fd0b92 0x14dc0aa84d709b2) (w 0x6ec25f84c10a62 0x1acc48b86a31312 0xd1a17ac5af0d7a 0xb0404980570c02)))) (q (q (q (w 0x134c17a85168127 0x1044049891e85eb 0xe4c3bc83790eca 0x65c17a88c68127) (w 0x24c20680df0ec2 0x1d641fa83250062 0xe4c3bc83790ede 0x1ddc3ae859306ce)) (q (w 0x12c2d985010a1e 0x1bf43b6876712ce 0x25941ca8a070052 0xbac3b483b70726) (w 0x12e3b2847b00f6 0x1a4c18d88c70eed 0x37c1bc88b5069e 0x10343b081970076))) (q (q (w 0x16e404587768127 0xa437e80930b66 0xe4c4b28779140e 0xad43cd847b05d6) (w 0xa5c03d891f072a 0xe243b3804b0552 0x1d944b383b70ed2 0x74c0a889628127)) (q (w 0x1a4c2da850f0b6e 0x1d742878a7d069e 0x1034021803d0126 0xad4154879b123e) (w 0x1d9c4b3804b0532 0xe5403d847b0eca 0x12e1db87690712 0x1dec11d83e50131))))))) (q (q (q (q (q (w 0x16bc2dc85b70eee 0x177c31b89a88127 0xaa453189fb0126 0xb9c20283ff052e) (w 0xe243bc89650096 0x1d9c3b489670726 0xbac50383b70eda 0x12e3b2847b00f6)) (q (w 0x101c2058a0f079d 0x1d9a17ac3b70ed2 0x23d43bd436f94d6 0x1e6c2b28297015e) (w 0x1d7c14c82b50552 0x102c17a82e71086 0x1da44b3895d080e 0xbac1db876d0ece))) (q (q (w 0x12c3b2847b00f6 0x288434442f58eee 0x138c16a845b05b2 0x109c15483cd07aa) (w 0xd9c17a8411123e 0x1da44b3836f0eee 0x1db43b283b70ece 0x12c03d80290dfa)) (q (w 0xf3c59a808a85b3 0x16e43bb809313f6 0x1da44b382d90b66 0x1bf43b687650ece) (w 0x12c1db807b0052 0x54414c860c8117 0x8cc3af822907a6 0x1af431f8987045a)))) (q (q (q (w 0x1dec1b384990a32 0x1da42dc85b70eee 0x1ec01486fd0eda 0x1d7428785b50096) (w 0x2c4c014c7670116 0x2d12025c7690ece 0x11a458282970956 0x1d944b389f105ce)) (q (w 0xa43b982b30a16 0x1da41c483930ece 0x138c206407b876e 0x259c03d88dd0e66) (w 0x1db43b287670ed2 0x12c1db80290ee6 0xa43b982b307a2 0x1da2014c7690ece))) (q (q (w 0x21ca025c7670db6 0x152c4be407b8b72 0x1fcc2a4854508ca 0xc6453e879b015e) (w 0x101c06f88730822 0xb9c11c8b1d1406 0x110440989670b5e 0xaa415a804b0052)) (q (w 0xedc3b487671086 0x24e59183ce8117 0xaa40458297076e 0x259c3b487671086) (w 0xb6601484411026 0xa5c16c84650b95 0x110440989670116 0x210c154804b0052))))) (w 0x45c7690ece 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,6715326496793418268767),(10,657604719695413264),(13,77682819057231393572929642),(14,109962371203209),(20,10603978782),(22,37783101309056312685559888),(37,127007687163999),(39,37783101309056312685559825),(56,14057243240761935020102),(61,141303418421344),(69,1094505565428891743),(70,1157525170463825974),(72,801732003741032502),(73,8670956121173679292623),(76,4464621029226359275576),(78,36574175471422335722242073),(84,916177787583101432530488442964),(86,141299459285046),(94,1491007),(95,871575682010008341325995057232),(96,990912328638914707),(101,14631485535),(107,977391082718494857),(115,122407096840658888262115334),(121,42540407648904716585547831254831497416),(134,8966158066798841749651),(136,86441664500193498298048526),(138,13892706367),(141,120407194714251),(148,76472970792326687394119834),(152,194621209395299),(153,873790146729820294),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,12282380345),(159,14905419600110310195234),(160,873791246241448070),(161,873797843311214726),(167,107214464712872),(173,589328375478400849638631948430),(177,8781695141208057634985),(182,819750800968704134),(183,1035927981531660455),(184,1035923583082487942),(185,1035927981128999046),(186,1035927981531652230),(188,159268764894556518296407285341241594888202),(194,1049465169229701254),(196,3547231),(208,95669055742090),(209,128654538801323),(210,128654404575370),(211,636370096971245300084798668942),(251,100067639189650),(252,133052988022930),(266,3547423),(267,118761685377159),(271,2176963526167573512214),(273,990912328101912715),(283,4464548966684787458073),(284,120410617782426),(287,2434136757675242939008448914014232),(304,65891733401726465262157879),(305,1414189110826229786),(307,10603716655),(308,77680826426030275947126823),(323,14499591248083033849922),(338,12027664488512367419398),(339,581900130595252765992888189023),(342,3579064714900986707990),(349,963883583378350214),(350,1035941177416278150),(351,1035945575462789254),(353,71939166891348054796099726),(358,109413823348873),(360,76170997641380207288107103),(369,12175256455500821782538),(370,12175328519691929477130),(373,9335110973666322792543),(380,1053962173398221003),(381,981897982156300426),(382,1053955576194228362),(383,1053962173263995018),(384,1053962173398212746),(404,2332742054721694262400277683683342),(413,4464634535077439062072),(431,1094498968359100563),(433,3375166),(449,623993719557086378655062008010),(450,2312442308819152052944432278290450),(451,31243321877580584061201579937868077580969868541986),(455,2940987),(461,981902380739747986),(462,1089990970819895442),(470,133605831123122),(475,14631026783),(504,770110),(513,121510465020114),(529,626464461110510858233543999622),(534,9335079443521531822237),(538,138553297944732),(539,77380587602342030803099827),(540,1135028616293875868),(549,10603978839),(552,468430992672604219),(560,117657341517870),(562,128658297348290),(563,16242229475),(564,133056612294850),(565,15705358563),(571,1135039063399170220),(579,136355079839911),(580,1855536379099545680),(593,4787213233618450788608549353701516),(595,13282196222757367775272),(596,623997044324487282064988283088),(597,1085494518957662409),(600,9445854496201354322089),(601,1080992019110232232),(602,1117020816129196200),(603,1117024664621220008),(623,20771479616325677961960456857401491490),(625,1026942225639678146),(627,12987016787982040105039),(632,42540427928838137853405614699615723720),(635,1080994218401956012),(636,12281389107),(637,101717040849042),(658,77380144857964063808397515),(661,9335137999664952508592),(669,11677458478),(682,309054709487424923829200449573778367269989843795771426),(683,2434178864865468816033824912195636),(684,13724936101522781667380),(686,1121529913046393045),(687,9445854495651665469621),(688,1139544311555875029),(689,1139544311555596466),(692,77380587624863328548651220),(693,1135041812513849524),(694,1135043461982617780),(697,14020088512499308765241),(698,71939166909362450419794055),(703,13909124285543915864102),(705,77380587629363629439811801),(720,1425471),(721,2028466290842674116885172300431366),(722,770107),(728,28991799358),(735,2028466291749516060052333485178886),(737,14499438098204019736582),(738,8043712770668483002454),(739,14647012050793696149510),(742,14942159955973048975366),(743,133605831139541),(744,15089733908562725388294),(745,15089887040847405711394),(746,309519165923816336765191839770),(747,1094495120404332698),(748,71632802856803546689822746),(749,1932159145617375324),(750,3547451),(754,133603012305043),(755,16643981406),(756,61314008576797263646943247535996002318),(760,3350811),(761,101167352160403),(762,3416349),(763,3514653),(764,3547421),(765,1135043461982617785),(766,232756606401022289577106423822),(767,3514655),(768,14430118089),(769,12507342870528068485154),(770,8080457618041523453998),(771,3219787),(772,14942313105852063088706),(773,990912328437547147),(774,4169432591649823309862),(775,423372453793120298),(776,427872754080202766),(779,3481903),(781,166583595761744),(782,279253966913945622),(784,2332742054721694172326636405776398),(786,113811198828698),(787,986406530190033050),(788,423372453793054746),(792,1711436585998639196),(793,80273610948675),(799,3547457),(800,711649014735487006),(801,131406874820783),(802,1035908187906162790),(803,1089951383434608754),(804,15052993570294320398402),(805,34088014921742),(807,34156139369264188121284678),(808,614090803816416130059610947782),(810,3187019),(811,1080944184179867760),(814,3383631),(817,3481935),(818,3514703),(819,34155733495852522252394558),(820,134156727894099),(821,3383639),(822,284754622187009192525403045914),(823,3449175),(825,3514711),(827,3383643),(828,12359741918334014865482),(830,3514715),(832,702641815480746012),(837,194071386456144),(838,1116972981198831736),(840,72846193301957053192405186),(841,72846267160992591470190726),(842,13097485548602093813766),(845,3449191),(846,3481959),(849,3383659),(850,1657393389933256784),(852,264948790558054204299589312554),(855,1058466873409683663),(856,1053922586415644778),(858,6308741176),(859,1661881595122647120),(860,100617193595046),(861,4612122917624391122975),(863,633901471628318969762189910232),(864,284755830743763300397787430926),(865,1670869550574747674),(870,136355885244595),(872,37783396492986990253768733),(873,119856566493279),(874,9482666903612025290894),(875,1153060609203740843),(876,101167352111239),(877,127008023134415),(878,74959267578856266007511130),(879,1058442130840871051),(881,1715924790651093080),(882,571994192429384540482069487754),(886,826976288808761382545797021775),(887,16712081643),(888,27918057534),(889,28186492990),(890,28454928446),(891,34088820228122),(892,11584965139944509423645),(895,233653805088872),(900,68915929865480813025755282),(904,1139543212648366288),(906,8781695141208057634991),(910,684627416971264024),(911,1697910392141611096),(912,71939498950755779808968839),(915,76171514204272862397399252),(920,299615645461932319830211756057),(922,36574286124868479958515768),(923,136349642858551),(925,199569481121817),(927,77681896593925268388823175),(930,32342234076958386819817534),(938,544999332492329016),(941,564566854609590102376618410138),(942,95668115595310),(943,100066162106422),(947,13825720415),(948,14362591327),(949,7637740263321761865823),(959,873798942822842502),(960,1058459725644292241),(961,3579078226249758515226),(963,80273610948666),(964,77380144857958016494444720),(965,1071983718195601507),(967,927821796849270862),(968,1094495670428688586),(969,963850594203779167),(971,981864992377716826),(973,711649014735487071),(974,64080595611984007657504902),(975,20106703344301110340738612848971055138),(976,963850593868234838),(977,936862535503691847),(978,2332732148481149351820365128089614),(979,133605831188693),(980,71939720325196013834436806),(981,1134987379708313724),(985,968374534997622918),(987,117659421892654),(995,133605831155925),(999,8929296117594790117546),(1004,8892402596458196713614),(1005,120407194755214),(1008,589328979572240649896141635718),(1010,9445872510600199184563),(1011,8781704117616959930506),(1027,13826023519),(1031,1715940185089073232),(1035,21476352062),(1037,202326046023793),(1039,9187573055923462799573),(1040,233653805088848),(1042,3022904),(1044,80273610948704),(1046,14631419999),(1049,126457662455903),(1050,128656685744223),(1052,133054732320863),(1053,136353267253343),(1057,115462009765983),(1059,76168193357941247314985006),(1068,126458467762271),(1083,8781695141208057569449),(1089,11621993764121249251384),(1093,2621499),(1096,8781587041620982096031),(1099,12322934001327489499206),(1100,436900847076114491),(1101,1157538917245329550),(1102,118761685901513),(1103,68916741679864187494957250),(1104,29319698108430187871027217),(1105,3383655),(1106,1445712111812001830),(1107,3514721),(1108,423372451913875478),(1109,11678236735),(1110,436900847076180030),(1111,1117019159009239136),(1112,1026940026213769419),(1113,436900847076114494),(1115,1914086473058533414),(1116,29058646072),(1117,29319919509901367858216974),(1118,3449143),(1119,3449209),(1120,1292586425678266448),(1121,3088753),(1124,28723363902),(1125,175929981124633),(1126,1094503917638443206),(1127,29319919527921814285664282),(1128,3416379),(1129,3579064711052628934726),(1130,27716730942),(1131,8412692696941886718105),(1132,3383599),(1133,12215238719),(1134,1040449725382910154),(1135,1657391190909968464),(1136,23690199102),(1137,13872496542763753201752),(1138,4464580491881910616120),(1139,1139531116141191322),(1140,1670901989993283609),(1141,3579082731499056414746),(1142,4605259070036403376382635194481843891018940450),(1143,436900846807679038),(1144,3800457151938784780302),(1145,972895727750733959),(1147,3383611),(1148,1418687215110389840),(1149,932332543839166510),(1150,5866722219609308266574),(1151,14362075215),(1152,2842686),(1153,14765744323),(1154,15369715807),(1155,138553095848031),(1156,3383607),(1157,3547195),(1158,279253966913847318),(1159,140754468774108),(1160,1035928531555958918),(1161,21542715454),(1162,819735405792378934),(1163,3547439),(1164,1950092726666313742),(1165,134156727500883),(1166,127005875388591),(1167,9335079443522806939842),(1168,37782510954694209008238621),(1169,2892119),(1170,3416445),(1171,9445854496201354182809),(1172,1860020734924308506),(1173,427874403951722522),(1174,34088820293658),(1175,136345884762167),(1176,136351656443961),(1177,14315123807345938333762),(1178,100066161844254),(1179,9445872513350522044600),(1180,981864992377716831),(1181,2892079),(1182,3506238),(1183,14362075194),(1184,120411020517523),(1185,126454441230431),(1186,96217939001483),(1187,1761475),(1188,28723363871),(1189,819707912497971222),(1190,18740527172059268993302554),(1191,1139547611231699122),(1192,463904850170994702),(1193,120407261962387),(1194,1035929631336022183),(1195,2892111),(1196,9445872513350522175704),(1197,2973758),(1198,990912328639307915),(1199,1044962120432017583),(1200,8781690611216728539278),(1202,8929278060856559296607),(1203,15369224287),(1204,16309330130),(1205,118211795427475),(1206,5192910949640875522083311016345768),(1207,140754200338616),(1208,3481969),(1209,1135026963334561885),(1211,131955691233424),(1212,1634863846253150246),(1213,8781690624962771140743),(1215,120406858686539),(1216,430837289810681596004524179470),(1217,3449203),(1218,3039547),(1219,21475614776),(1220,3383667),(1221,87421711761561),(1222,11585037213481465929757),(1224,13825204282),(1225,9187505487633588994242),(1227,287236848757067426420650033190),(1228,37782916774042337511030810),(1229,63775080177195494465224730),(1230,2028404384168011861222355525255174),(1232,86441664446150300890513425),(1233,3416435),(1234,3088755),(1236,2621535),(1238,52229956780046),(1239,481937390890770446),(1240,71939572733228475556675718),(1241,2941243),(1242,1418667970636628006),(1243,2287662003359341395994),(1244,1914063929647382566),(1245,8080390061846948790368),(1246,279255615845777434),(1247,133605092802707),(1248,2973999),(1249,2580783),(1250,427874403951656986),(1251,941349639705297048),(1252,510078448904772661006981390391),(1253,113261912252470),(1254,138552290541663),(1255,208922041360500),(1258,94904920018759747295854618),(1259,91277699838055891182370830),(1260,37783101309053561691562010),(1261,41875103816321571124116825364163715127),(1262,113810192195719),(1263,1071985919098314891),(1264,1071985919098216587),(1265,14362984543),(1266,129206979223647),(1267,299615645461932318731236999185),(1268,1657386792259428369),(1269,13872496541113814548536),(1270,9335137999664885547178),(1271,127008023134343),(1272,129206240657503),(1273,563012083009683536),(1274,13577920657409239253088),(1275,4243179011357148635162),(1276,1117005963661353015),(1277,86871619919896),(1278,1360165706708410410),(1279,3473470),(1280,62129655578686),(1281,76472970792326687528386754),(1282,1153058409375531125),(1283,128653464518751),(1284,3481963),(1285,633900564749477809754446954696),(1286,932341341543014542),(1288,626472622208519147851827871956),(1289,19109741770262304066006187318280765466),(1290,2332742054721694221867881574293530),(1291,3416427),(1292,927821796849270879),(1293,1878035133433724954),(1294,1414182513756422170),(1295,52230762086426),(1297,76472970792322289347608730),(1298,32342381664412427180392462),(1299,14630510650),(1300,716157562768842810),(1301,128657491050591),(1302,14698438810),(1303,1693488158186602552),(1304,8080390061846948790330),(1305,1711436585461702748),(1306,1040449725315760270),(1307,118211594215559),(1308,8412710712439907877058),(1310,1026942225505468625),(1311,936862535503962271),(1312,936862535503896711),(1313,8892402618450711232713),(1314,5192910949640875522083311016607944),(1315,118211594543239),(1316,12282282035),(1318,119857506107487),(1320,932356186829086879),(1321,91580374014819517065412634),(1322,2028448957264014187371642338213922),(1323,633901773564594440842977575106),(1324,423372453793120282),(1325,113261375381550),(1326,3023201),(1327,133605361385687),(1328,1139539913039519898),(1329,8412683683694915371161),(1330,3121511),(1331,8781708645408662216902),(1332,1153058410180837545),(1334,4612122917624525439038),(1335,3547192),(1336,70730278001252019864174786),(1337,3121208),(1338,13356005721448725102666),(1339,1950092726666346510),(1341,141295566651488),(1342,1071971074416271499),(1343,29319919527921814285729866),(1344,873790146729861258),(1345,9482765993800218829005),(1346,87421443252366),(1347,13577312604388730871887),(1348,8080642292014457708687),(1349,1035925232752582790),(1350,4612122919274195435549),(1351,1121530463808970968),(1352,563003285842886718),(1353,132507124998353),(1354,16712081646),(1355,197369921372264),(1356,3468267141473241481242),(1357,173181470867548),(1358,37782916774042337511096346),(1359,23689936952),(1360,1071971074416656519),(1361,12987016787982040137807),(1362,1616826354240929806),(1363,1562802403320496208),(1364,1139547611231781084),(1365,977334451762331710),(1366,17181794511),(1367,8855486620552901755047),(1368,5192913426427722217508428378988713),(1369,76171477315282266889027794),(1370,84025989410114156860948486),(1371,16980517102),(1372,29319919527915216276021265),(1373,17181843691),(1375,5192910949640801730603416551030984),(1377,4929214864481350121460823431430338),(1378,827009236169709322312612446287),(1379,175926021644313),(1381,87971601719431),(1382,1425502),(1383,111225787599529900205940815),(1384,14497275987),(1385,118211594018951),(1386,77380587624863328548651225),(1387,14020088509751939129436),(1388,8966203116541158547657),(1389,127008090284167),(1390,931043344219167655751412547668),(1391,8006855301971831103543),(1392,14497275975),(1393,1441218409064505406),(1394,37783396492990289191600216),(1395,103915527168138),(1396,114852565094406983399596124),(1397,1071983720075436198),(1398,12987070831177568550941),(1399,589330188904037271079055098057),(1400,101167351947411),(1401,103366958029716727928602703),(1402,114859759342613425759658046),(1403,120960977158219),(1404,1657386792259280913),(1405,8412710713539151020189),(1406,118761685852295),(1407,87421711761553),(1408,133053189243026),(1409,1089998115698786439),(1410,9187505488733838868674),(1413,1094495670428213395),(1414,1139547610493149365),(1415,4219246330294658328979492876402824),(1416,4280162592940142247998),(1418,9445872510601340354733),(1419,12415909950),(1421,846785747288966696202599587919),(1422,130306826453197),(1423,8412710709691464351938),(1424,1044962122311327951),(1426,130303806234762),(1427,118761685901447),(1428,15237433991633413226566),(1430,14430027859),(1431,12064621030353373036610),(1432,995415378108162204),(1433,1612398074985767010),(1435,133605160050835),(1436,8781708639361281138886),(1437,13761721485134651785282),(1438,39050697325186630726076606199868473538),(1439,1089990971155439762),(1440,127008090284239),(1441,1040449725315375251),(1442,614090803816416130059611087046),(1443,3039294),(1445,4169432588352228098065),(1446,103367400751576146292432966),(1447,9445872513348709843125),(1449,13873068536200514306144),(1450,636374026755025878766524383374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da216cc0af0c4d 0x1ec43642f58806 0x1b3c2bd89eb0a9a 0x8b40a884851146) (w 0x1ee2da82250456 0xf54582836f90e2 0xbd42058013079e 0x204c1db896705b2)) (q (w 0xa4220886f0532 0x250c04589650522 0x210c15a879b0096 0x25b216cc7670ed2) (w 0x1d3217ac14503ae 0x37c0708409084a 0x1354407859a81c3 0x1da41f383ce8747))) (q (q (w 0x7a42508602877f 0x93c23f80a90326 0x1774451898904a2 0x16bc4e786eb0dc2) (w 0x21941db83f50896 0xe7c01484410f32 0x5440e940a98a9a 0x228c13184850eba)) (q (w 0x64e37586e10bba 0xb8c0cb805f1449 0x24cc0e986550eba 0x11fc242849f02a2) (w 0xedc1fa8767064a 0xa422088651022 0x16742cd830d071e 0x21b41b8870f0326)))) (q (q (q (w 0x10c53e834f0746 0x15340548409007a 0x1fcc07083bf10e2 0xc41798a0310e6) (w 0x259c503896505b2 0x12c4a18813076e 0x1d9c42182a90532 0x1104045886f0ed2)) (q (w 0xedc049839f0052 0x1aba049c7670ed2 0x21c2054c2e70706 0xa642da807b0b76) (w 0x280c054896510de 0x12c4a1808b08ce 0xf3c1ea8013015e 0x101c18c8a7d0f36))) (q (q (w 0xa5c173840f056a 0x259c42182a90126 0x1d9c01484411026 0x28ca03dc769076e) (w 0x4c03d886d00e2 0xc6453e879b015e 0xa6420784070822 0x25945038873056a)) (q (w 0xa5c1738a030152 0x1da442182a90126 0xa4220881312ce 0x22c3b383b708ce) (w 0x261a009c04b1286 0x12e242869f0c7e 0x37c20889d90fe5 0x280c207840710e6))))) (q (q (q (q (w 0x259c1e982a9067a 0x21b440983b70ed2 0x1d7401484410a02 0x4c2838a070a1e) (w 0x2b5443940138ece 0x14c2038c4d309aa 0x22e471807b934a 0x290402b85e90a29)) (q (w 0x6dc27b831b068e 0x153443985690b56 0x22bc038808b0a96 0x21bc1c4837910e2) (w 0xf2c1ea80290882 0x1d742d984050a22 0x141c4b28a070a1e 0x1da41db80130726))) (q (q (w 0x24e3b3850b1286 0x1c12388f10ebd 0x125c2c7822d0416 0x290402b85e90a2a) (w 0x134c18d84f5068e 0x21bc1bc85a70b56 0x1d742d984050796 0xe4c28389650a1e)) (q (w 0x142c4a183b70026 0x204c4b38b050ece 0x1da404980290882 0x3860cb87f28153) (w 0x1d740148441097e 0x141c4b28a070a1e 0x1da41db80130726 0x28243b3850b1286)))) (q (q (q (w 0x62436441938d8a 0xde4054854b0a62 0xe4c283896510de 0x142c4a183b70026) (w 0x1da401484410ece 0x5440ab80908153 0x143c3ae850b1286 0x2a5c24040918ece)) (q (w 0x1b1429b81e50122 0x110443783790dfe 0xe4c28389650052 0x250c3b483b70026) (w 0x6ea0c4c7670a16 0x174c0c884bf1382 0x7f42a980910c92 0x64c29b853103ca))) (q (q (w 0x13540c4849d0936 0x2c1418180a910e6 0x20444b385af0126 0xde43cc88651026) (w 0x1d74014844110de 0x141c4b28a070a1e 0x1da41db80130726 0x24e3b3850b1286)) (q (w 0x17c0de8a1b0c25 0x65c14b836b0e1e 0xf41a387f3059e 0x1d7450380930f36) (w 0x259c2d7850f0a0e 0xa422088130ece 0x1da41e58389072a 0xedc009840501be)))))) (q (q (q (q (q (w 0x17a446f8a7a8127 0xe4c43783790b6a 0x1d7400983b70ed2 0x5e2054c0290882) (w 0x14c40aa81990322 0x6fc0de8a750a6e 0x1acc48b86a31312 0x259405486a50d7a)) (q (w 0x11ec2338b3d140e 0x21941fa83250b5e 0xe4c43783790f32 0xc0c010834f00ae) (w 0x10141a282cf052e 0xf43cd80870eba 0xe24049815b072a 0xf2c4098967076e))) (q (q (w 0x11043b380130ed2 0x63453b40a98052 0x11a428c84cd0d7a 0x21a42498495092e) (w 0x8418d875d0152 0xb3c3cd8297010e 0xd1402b803d069e 0x16bc202809302b6)) (q (w 0x1104409876712ce 0xe241c983950052 0x4c3b483cb076e 0xedc4f8840c810f) (w 0x16bc30d81be8127 0x2a4040875c8153 0x1e6c1738345069e 0x125c0a88021160a)))) (q (q (q (w 0x15c2458495168a 0x1d9c4b3850b02b6 0xe5401484411026 0x1da41e583b70712) (w 0x56a054c5110026 0x1d9c4b3850f0ed6 0xe5401484411026 0x1da41e583b70712)) (q (w 0x182c3b3415b8026 0x1a920bcc087076e 0xddc47388730bd2 0x21bc1bc8767059e) (w 0x259450385110eba 0x204c23480a91286 0x1da41db80130726 0x11040ad80870126))) (q (q (w 0x17a428c41898052 0xd141738b05115e 0xde43b389670312 0x25943ae83cb10de) (w 0x204c23480a91286 0x1da41db80130726 0x11040ad80870126 0x8f404c41898052)) (q (w 0x153c2a886490ba6 0x6444fd88710116 0xb9c51288d7160a 0xd841b2834505b6) (w 0x1d43878189069e 0x16bc0bc879b0042 0x2194408876712ce 0x21bc1ca83790f32))))) (q (q (q (q (w 0x56c3ae83cb07aa 0x2a44a18965140e 0xa4220881308d2 0x1da41db80130726) (w 0x1d602b80870126 0x1d9c03a83410819 0x25e203ac087076e 0x1c401384bd02a2)) (q (w 0x2c143cd82d5115e 0xb6c17382f3052e 0x259403a81a7081a 0x281c23480a91286) (w 0x1d9c4b380870126 0xe5401484411026 0xf2c1db83890726 0x1302038c0130ed2))) (q (q (w 0x16bc39d407581c2 0x235c4fd8b0510e2 0x204c4b3876705ce 0x1da41db80290882) (w 0x12ac4a1896500ea 0xb9c5038469052e 0x1d741c982db13e2 0xe24038886d02b6)) (q (w 0x204c3b38967076e 0x4c3b480290882 0xd14521869080eb 0x1c4436850100ea) (w 0x204c3b389670796 0x4c1c480290882 0x1e6a038c3b70ed2 0xf443b440758446)))) (q (q (q (w 0x15541b1408780e2 0x1354327849d0936 0x1e6443288110b5e 0x4c1c9886f06f2) (w 0xa42208769076e 0x1142045c9430606 0x21cc2da85b7115e 0x281c4b287f30116)) (q (w 0xacc4a18467054e 0xda443680870532 0xe4c1ca8767069e 0x1da40098389052e) (w 0x11044098967076e 0x1d41a440878052 0xe543b38087164e 0x1c43b483b70026))) (q (q (w 0x1c43b48767113a 0x1da444e876680eb 0xc8c2ec87f2810f 0xf4415a879b0076) (w 0xa5c06f875d072a 0x281c1c98965010e 0x103428589430a0e 0x1c403a87670a1e)) (q (w 0xedc3b480130712 0xa4220881312ce 0x21c19c83d0810f 0x1c43b4876700ea) (w 0x1d4173889e80eb 0x204c3b3896700e2 0x1da41db80130712 0x1d72038c0290882))))))) (q (q (q (q (q (q (w 0x11043b3850f01c2 0x246434f40758052 0x1d740ab8485010f 0x1e6c14c80570102) (w 0x16bc55083450692 0x1d9c46e8943072a 0xedc009807107fe 0x2c142c6408b8ed2)) (q (w 0x12042a58497115e 0x18544d1869b0a62 0xd1c02b89d70c26 0x259c473891f0552) (w 0xe4c43783791026 0x1104280886d0802 0x143c3ae81570052 0x1d9c46e89430116))) (q (q (w 0xedc009807107fe 0x15c3d140938ed2 0x245c34d81c1090a 0x135425f86ad0d4e) (w 0x16bc03a809310e6 0xa4220850110da 0x22c287875d02ae 0xffc3b388dd1286)) (q (w 0x1da41db801300e2 0x1d4283886a80eb 0xa422087670116 0x22e17582d080eb) (w 0x10044738993115d 0xedc48f82a90026 0x1d9c038881312ce 0xa4220886d0ed2)))) (q (q (q (w 0x245c07081c08127 0x281c2d784810d3e 0x1104409808b12ca 0xedc00983930052) (w 0x242054c9430ed2 0x1a644d1853703ca 0x22c4b2886f06f2 0xedc00983931026)) (q (w 0xa422089430ed2 0x56e5a385368123 0x6642e985c303d6 0x219440885af0322) (w 0x281c43783790f32 0xe4c409808b12ca 0x11041db87690026 0x250c0ac81550052))) (q (q (w 0xcc05d810082f3 0xa1c2e985f50072 0xc1426c861305c6 0x5e44c081bd144a) (w 0xa9432686530c0e 0x5540ac809108fe 0x21b43ae80930152 0xd1c280850f00ae)) (q (w 0xb04154874d068a 0x259c2d7891f0856 0x20441fa83250896 0x281c208879910ca) (w 0x1104409808b12ca 0x23744a183930052 0x4c03883ff0ece 0x2602019c769076e))))) (q (q (q (q (w 0x204c0458a0701c2 0x1d7400980290882 0x22e4364403980ae 0x8a40f2822d0a6e) (w 0x2ac2048c5af0456 0x29040b881470ad6 0x22bc35f83eb0122 0xde44b38039092e)) (q (w 0x1d43af886f0712 0x14444a1839312ca 0x281c019887309aa 0xffc3b388dd0116) (w 0x4c3b483b700e2 0xe601484411026 0x16d401c850110d9 0xe601484410ece))) (q (q (w 0x135457486ff0dcd 0x3cc4368871115e 0xd2415483cb0a02 0xe244b38039068e) (w 0x22c503841110de 0x1d9c46e83931026 0xedc009807107fe 0x110401988730ed2)) (q (w 0x143c2da40338052 0xce3b380330073 0x20424280870eb9 0x1e6c14c805704d2) (w 0x16cc55083450692 0x250c04589650066 0x204c3b385af11ba 0xe4c1ca80290882)))) (q (q (q (w 0x4c03883ff0ed2 0x180414b4033876e 0x4c1c480710632 0x204c4b383b70ed2) (w 0x4e01484410066 0x28641ca80f7081d 0x1184044882d00fa 0xa600980830372)) (q (w 0xb243ad83130181 0xe5407b83cf07a6 0x6e423080831432 0x4c03e8089105a) (w 0xa601488671026 0x74c019c18d0ded 0x37c2d78a3700e3 0x1f6c07c8a190fe6))) (q (q (w 0xa400989e3105a 0x22e2d7807080eb 0x7bc048c5af1259 0x22c0b289cb0127) (w 0x286403a83931072 0x1f6c06f80f90fe6 0x4c014882d13c6 0x16bc118861c80eb)) (q (w 0x4c03a811e8153 0x2cfc1e840758052 0x38608e80128177 0x103c20683ab163d) (w 0x6920bcc2c70203 0x1f9c3f08173028a 0x150410481f68313 0x1194049886f0a92)))))) (q (q (q (q (q (w 0x1f5c52882f1080a 0x22c0b48165004a 0x37c07c80f71052 0xa44098013023e) (w 0x6220c8c7f300ea 0x8920c4c7e10086 0x79409588af0492 0x25c048886d0c1a)) (q (w 0x29440e782990d26 0x29f40228043069e 0x47c06f811d0fe6 0x1d4065873f0026) (w 0x216440988670052 0xe5c1af41938322 0x173c0c481930266 0x544009811f08ca))) (q (q (w 0x1d40c880cb0e7e 0x66640988670052 0x1b545a1804501f9 0xa641ea836e834f) (w 0x8941e983cf0b16 0x25da0f4c0af0162 0x64c0e780970a46 0x7a407e8a7d0086)) (q (w 0x6240cc886f08be 0x47408f81a710b2 0x1cfc0a8886b0026 0xa403a81910196) (w 0x20a20ccc81310ce 0x1cfc0cc80ed01de 0x32c03a881310ce 0xa4009811f0322)))) (q (q (q (w 0x69e124812a8333 0x1f9a0ccc1990b69 0x6640f4c1d30086 0x6660148013023e) (w 0x16d429189770325 0x544159809702e6 0x1b7c52881cf141a 0x3bc53e80450086)) (q (w 0x64406580750006 0xa4009811d023e 0x27443841938332 0x7743c0886d160a) (w 0xf5406a872f0256 0x8941e983cf0532 0x2bc05888590fc2 0x219c0998b4301da))) (q (q (w 0x64406580751026 0x64c0cc811d023e 0xa400981cf02a2 0xd2c45883d083d7) (w 0x7f615a8a4714a2 0x4ac1b8809d10d9 0x25ac1f3872f10e2 0x88e1ea829902a2)) (q (w 0x4ac1f788af0c19 0x1a4c14b886d0f02 0x66408e834f0446 0x2d0c42c80ed02a2) (w 0xf4c1548299079e 0x219c0fe81330162 0x4c08f88130326 0x64406580750052))))) (q (q (q (q (w 0x7404d812a8447 0xd2417488d700aa 0xf4c1e782a90446 0x3b405881c3033a) (w 0x47c409813303d6 0x7f40c98199023a 0xa403a81910196 0x37c038801310ce)) (q (w 0xa400985af023e 0x1524437401d8fe6 0x20c4a98a188053 0x20b400980e100fa) (w 0x1c616482bc80ab 0xe5403ac3d3079e 0x1f40418a190323 0x278c416850d0026))) (q (q (w 0x46c50c41938a1e 0x143c41681930fb6 0x15220ccc013003a 0x7bc43781eb8726) (w 0x8242a4422383ca 0x247a11ec3930a82 0x152c1e985ab0562 0x117c29b853306f2)) (q (w 0x8f40fb854884d3 0xc9c53a42878726 0x18b44b88a090a2e 0xa9e2d784d5049e) (w 0x16b40d9856704ad 0xa4458e8a110b4e 0x2734501891f05fa 0xf4c0e582b1054e)))) (q (q (q (w 0x20bc2d98867146e 0x37c001850310da 0x117c3f9822301e2 0x47c10982871072) (w 0x4c0c987db0332 0x204c321882d13c6 0x14344198509106a 0x117c4cd801d0a1e)) (q (w 0x84c11182871072 0x20cc40986430b5e 0x1f6c28488350a1a 0x278c08f87f301be) (w 0x74287882d0326 0x8b449542a78026 0xb06115822903ca 0x37c15389cb02ca))) (q (q (w 0x64c0cc811f0fe6 0xa9e009801d0a1e 0x161415880d507e5 0x15041e983cf0762) (w 0x8ac11481f90726 0x9a426a89cc859f 0x18ac5048983097e 0x20e4129845f0c5a)) (q (w 0xb3c4e582870446 0x71c0d28149035a 0x37c3f982a7031a 0x1f6c0cc8003023e) (w 0x21b441a80550326 0x142441689e31066 0x143c321850d0a06 0x219c409801d0b66)))))))) (q (q (q (q (q (q (q (w 0x20e200ec0130b5e 0x22c51b83930126 0x20ac08f87ed01be 0x4c4168083087a) (w 0x24b2049c01d087e 0x190c143883903de 0x47c06f87ed0126 0x4c2d780050106)) (q (w 0x7421e843f1056 0x24e1098807105a 0x64c3ed811b0f1d 0x10fc41680130126) (w 0x10c08f4199803a 0x4c3ed81d30f1e 0x24c416801d087e 0x27241f7883a835b))) (q (q (w 0x10f421f882b0256 0x9a457d840a84d3 0x201c09489cd1072 0xb2421f8831105a) (w 0x28641ca83d3079e 0x6b403e8077022e 0x10f421f882b0026 0x24c02a882d003a)) (q (w 0xb243ad41298332 0x6661e983cf0472 0x20c40cc41ad872a 0x20b440381290726) (w 0x7421e843f1056 0x3e407b8a188253 0x1d6a134c82d0026 0x6b409942398472)))) (q (q (q (w 0x10f421f882b1062 0x4a4403882d003a 0x9aa094c09304d2 0xa9e2d785bb13f2) (w 0x24c13489450251 0xf944f340938026 0x8a410182ce8253 0x47c13481650456)) (q (w 0x20b432181930fb6 0x24c4e58055100e 0x10f421f882b0026 0x5940454193803a) (w 0x37c08b82690fda 0x15400e843f0026 0x1560c980931396 0x1f404181ad0f65))) (q (q (w 0x20b44188055023e 0x4c04989cb100e 0x7421e843f1056 0x24e0b3822880ab) (w 0x64e2d787371219 0x6b609a813303a5 0x9f613e827f14a1 0x9fe02a86250025)) (q (w 0x7940f785491099 0xbc420284650122 0x940b487d314a2 0x10f449f808b02ca) (w 0x3dc0d680df003a 0x143c13f80f904fa 0x5a600980550112 0xad4523840514a1))))) (q (q (q (q (w 0x3e407b81ad02d2 0x9f4287808904fe 0x7f20b4c01300aa 0x21720fec50f0112) (w 0x1cb4095809d03ba 0x8942c580d50dba 0x216405787e1039e 0xf541e982991686)) (q (w 0x22c0a880b1079e 0x3b43f8850f023a 0x10f441f81fd0f2e 0x7421d816910ae) (w 0x154044811f01be 0x524587427f8026 0xfcc125812b0522 0x5742c580d5059a))) (q (q (w 0x220c4ea42cf844a 0x1b7442f885d046a 0x2c142a485290e5a 0xba426284c311ae) (w 0xb3c3ea8189030a 0x22c13f818d0386 0x47413e850f0b6a 0x216405787f101be)) (q (w 0xaa419b80ed1686 0x2c41e783d507a6 0x215c0fe80450f2e 0x4c02a8089023e) (w 0x10f421d8169107e 0x3540954185803a 0x2741b8885c859f 0xa6451f811d0256)))) (q (q (q (w 0x3b40c28a510b8a 0x47c05883cf07aa 0x20fc00980550112 0x7421d872d087a) (w 0x1b72168c6dd02d2 0x2c1442e85130932 0x134c18d851d12e2 0x119c4ea84c70c5a)) (q (w 0x1fc406f885710be 0x16042b642d5869e 0xb542a2801b0762 0x6240b984b9028e) (w 0x28fc13e80890faa 0x2c40578a510566 0x16d442b81fd0f2e 0x35416841738a1e))) (q (q (w 0x6340b982250b16 0x16d4045827f02a2 0x1e5c05780b1079e 0x1fc406f811d0a1e) (w 0x20fc0fe8089023e 0x61452885c510ae 0x10ec0b4843d0026 0x242045c055003a)) (q (w 0x47c3f880df03ca 0x5a400980550112 0x2172048c01d0876 0x228c0eb84830932) (w 0x9bc1208635001a 0x8b40d3812b10c2 0x54404b8091044a 0x74c50687e1039e)))))) (q (q (q (q (q (w 0xacc04580ef0086 0x294451f82990b8a 0x16bc08e811f030a 0x20fc0fe850f0112) (w 0x10ec0b48857087a 0x760098055003a 0x1b4a02ac54910bd 0x4c08e81191686)) (q (w 0x5b2045c0cb105a 0x24624584950302 0x28c0f786950261 0x12140cb81950032) (w 0x6ec0df821d0432 0x18d446c89091146 0x28e0ab85af04de 0x4741e780b10da5))) (q (q (w 0x1cb44308a4d07de 0x32c00982310466 0x4c4130811c8263 0x22c42c88530026) (w 0x21405789108263 0x4c08e81190da6 0x5a6045882d003a 0x4c60b481310fa9)) (q (w 0x9440cb8aad10d5 0x5a600e87bb0b5e 0x5b600986d30239 0x5440ab822b0fad) (w 0x222c31a88d9037e 0x46402b8a29015e 0x22c42c816d023a 0x10ec3dd80130b5e)))) (q (q (q (w 0x1f5a045c01d0262 0xea41e8413195be 0x26ea0b6c2b5148e 0x464009417381f2) (w 0x6144ee8172830b 0xa5a0c4c08b0026 0x103c155831d0722 0xbc453384cd081a)) (q (w 0x219c0c6819710d6 0x25ea0d3c50b1026 0x65c4db42618a16 0x18b40cb89b884ff) (w 0x16cc283816910d6 0x5a600e87bb0b5e 0x8bc14c80a310d1 0x134409f834d08c6))) (q (q (w 0x21ac2e6886f05e2 0x6540f681e703de 0x93c0c68197031e 0x18d446c88f70376) (w 0x219440885af04da 0x5a400e87bb0f32 0x12e0ab804a827f 0x12c22e82231299)) (q (w 0xae4098883302ae 0x16bc1e983cf0532 0x272c4f1801d0f76 0x7bc11589ca8263) (w 0x23dc127816983ca 0xe4c44588390c6a 0x7b6010802307a6 0x16bc06f82690fe6))))) (q (q (q (q (w 0x624070811913c6 0x9320c4c08b0026 0x9360de82239386 0xb462d78a530379) (w 0xb562688b25098d 0x1e1c16cc1970c95 0x15c2d788fb0d62 0x254c009808500fe)) (q (w 0xb8e04580130a0e 0x37c13481ed0fd9 0x16bc171882b030a 0x62421f843d0116) (w 0x25c44f4883683db 0x124c36284970a36 0x134422e84670a6e 0x6340cb8835099a))) (q (q (w 0x20e421f801d0f6a 0x5a458080ad05a2 0xde420283931072 0x84011870b07a6) (w 0x9a43f685b500e6 0x22c00980df01ee 0x10f441581ed00ae 0x62421f801d0f6a)) (q (w 0xa1c3234073830a 0x12520c2c7930272 0x4cc47886450566 0x15c47d87930272) (w 0x626009808500fe 0xf4406e82a90055 0x8b4119868d07de 0x251c0a080790312)))) (q (q (q (w 0x4c03f80850f26 0x21403f81ed122a 0x1c743d9801300e6 0x1cc042807f0f26) (w 0xb6442440dd8026 0x254c06e414185e2 0x22a06ec0130116 0x622045c01312a6)) (q (w 0x16d43d980ad0462 0x3740458793128e 0x7b4039807f010a 0x12c41940738026) (w 0xf4c22e82990572 0x27dc41c8393050e 0x1cc070404b9396 0xd340bc834880e7))) (q (q (w 0x37615980908117 0x38635882f109a1 0x18b434e848508be 0x5e609c85af049e) (w 0x1ac40cb845f1425 0x55c0f781790a0e 0x260c1bc853682f3 0x275414c862b07a6)) (q (w 0x19140cb845f02f2 0x4d4283850b0d62 0x1ecc48a81ef128e 0xb0e16183d283db) (w 0xa6415981790c89 0xa1c32381ed0586 0x1e1c09a87b3122a 0x3e407b86050272))))))) (q (q (q (q (q (q (w 0x2a720bcc94701be 0x134442d41ed8842 0x7421d87b9142a 0x5f40fc82248587) (w 0xb465808171028e 0xacc23382c30faa 0xed41a682990b8a 0x1fc4022804301be)) (q (w 0x740bc89390876 0xf4a161c52f0026 0x1f5450a82990176 0x142c42d885905a2) (w 0x37c29782c30a0e 0x5e421d87f10f72 0x26da05dc013003a 0x1ee40cb80df0b5e))) (q (q (w 0x65c50e42c3803a 0xb6600e843b0f72 0x216c42c81570585 0x10ec3dc85070a16) (w 0x16bc4da42e3803a 0x94421d801d0f72 0x37c2d7885b032e 0xb9e00e843b0f72)) (q (w 0x12641e783e710c1 0x217414b864f0716 0x1174269851d0636 0xbae55684d1099a) (w 0xa642e2815705ce 0x29f41a6834f0c02 0x24144a383b505c6 0x1fc43dc80450086)))) (q (q (q (w 0x4c00e81790876 0xd3c4a382ea85c7 0x54416042eb8c02 0xa642e282eb05ce) (w 0x37c1da8a7d069a 0x1fc40228043120a 0x740bc82e30faa 0xb02173c43b0026)) (q (w 0x26cc24142eb81be 0x37c175815105b2 0x15041e58a0a85b3 0xb6424c88610ab6) (w 0x241c48282990552 0x216442e80df0baa 0xb6600e843b0f72 0xa5c115831b086d))) (q (q (w 0xb0c271860102a2 0x15841e983d1068e 0x21642ea890705b2 0x142c42d846510ba) (w 0xb9c2d985070a02 0x2ec42f82e30faa 0x37c21d87b90fe2 0x24e40228905128e)) (q (w 0x2ee009801d02f2 0x16bc48881e51379 0x1eec0cb847b01be 0xb0e00e80bb0fe6) (w 0x21c449788af0af1 0x21cc2a1854b0ab6 0x7944ea886f0baa 0x185446888bf04a6))))) (q (q (q (q (w 0x1f5c0ab81bb0c26 0x12e40cb84650586 0x1eec4a380df0b5e 0x2ec436801d0fe6) (w 0x2294445425388f6 0x141c26882c388ba 0xb6600e87bb02ae 0x1be426988210c59)) (q (w 0x1f5c48881e5099a 0x10c00e85af05b2 0x3bc3a68853008a 0xd3c23d80130fe6) (w 0xa6449c850714fa 0x94c4358507069a 0x740bc8939008a 0x94e05d886d0026))) (q (q (w 0x10c16cca930999 0x24e42808a7d008a 0x263420d8a9a85c7 0xb4450a87d685cf) (w 0x743dd80df10de 0x5544ce42eb8fe6 0x2dc3cf848302b2 0x1a742fb81030172)) (q (w 0x137426d88710e5e 0xf9c1f4862d0c5e 0x25cc1e7898d05ce 0xbac2b0838b120e) (w 0xe7c171886b08ca 0x29f41a686930532 0x28d442c82530a02 0x1eec429874d0fe6)))) (q (q (q (w 0x2ec40888650f32 0x24e401880ef008a 0x5e4482894701be 0xa205bc013003a) (w 0x216425c8a1508ca 0x1672014c01d0f76 0x11742a5848514ca 0x86205cc5490a8a)) (q (w 0x22f4397810301a2 0x18bc31583ef0bee 0x153437c821f10e2 0x2e443789db03de) (w 0x37c2d785970836 0x214c1e98299079e 0x2ee00e87bb02ae 0x6c49889f710dd))) (q (q (w 0x2ec43985b50b6e 0x1f5c014886b0a0e 0x21644a380df0e9a 0xf4c14c801d1222) (w 0x217c11989f68053 0x16d42db801b10c2 0x295200dc85b0a0e 0xc2c0d482c502ee)) (q (w 0x16742cf8201074e 0x40c082845b0432 0x229c45e86e10906 0x18ac47b869d0bee) (w 0x7bc127862d0c5e 0x241c21080b910be 0x215406f85af0036 0x1ee40ab880d0f2a)))))) (q (q (q (q (q (w 0x15200dc01d0876 0x6c25c8a1508ca 0x10ec3dc874b0faa 0xf3c14c83d50052) (w 0x2c442c891107a6 0x2d0c51480ed015e 0x740bc80b70016 0x6e009894701be)) (q (w 0x1fc4014c1970ded 0x15621d80df0b5e 0x216a05bc23b0131 0x1ee439f8aad00aa) (w 0x6c4a3801d120a 0x14c43ff40558876 0x14c205dc1970976 0x1f8c068c251130a))) (q (q (w 0x6ec0ab847d0f96 0x107c59741558b5e 0x229c242845b054a 0x1f2c3a086c702ae) (w 0x65c25d80bb0fd2 0x11b430b869d02aa 0x1ffc22f853082ab 0x1b1405d825102b3)) (q (w 0x145c24d81550c5a 0x1f2a05dc5af13d2 0x16bc12881bb02ae 0x5620aac5dd122e) (w 0x1acc4c48155032e 0x14d205dc0bb0d7a 0x22240f7824f130a 0x5562d787df0ff6)))) (q (q (q (w 0x117c0f786c30a61 0x1eb43e287af02b3 0x1c140ac870282ef 0x5540bb80bb0e2e) (w 0x152c2c281f9044a 0x16b42d38a110422 0xa5c181836b0636 0xf5419285af121e)) (q (w 0x2ee1a785070b66 0xa5c47b826310f1 0x4ac135836b0c6a 0x16bc112822d01aa) (w 0x556300894700e6 0x65c3ef81ef1111 0x18d447b8251049e 0x10844ec41599116))) (q (q (w 0x18d40f2892882ef 0x16bc0ac888b02aa 0xe4c20283470a0e 0x291c02a80f10aea) (w 0x6c0b682b507a2 0xb20aac0df0026 0x1d0440187fb0842 0xd3c28383d502aa)) (q (w 0x10141a386010176 0x3c42ba83930802 0xf44523837900aa 0x1400b816d056a) (w 0x37c00989470036 0x1c02016c01d076a 0x108414b804f06d6 0x1cf43e487bd0f82))))) (q (q (q (q (w 0xed400e80bb005a 0x5c002894701be 0xf441ea837902da 0x141c200839301e2) (w 0x10141a386010aea 0x6c15a8a4700aa 0x7bc29a402d8026 0x18ac11289830fba)) (q (w 0x8442c2825103f2 0x16b42d38a110a96 0x65c18d8177110a 0x1fe443e874f052e) (w 0xb43df88751102 0x251c06f801d0b5e 0xde41e8816d000a 0x16cc200839301e2))) (q (q (w 0x18042ba850b0a0e 0x291c02a8405068e 0xb6009801b056a 0x16bc2d3854b01a1) (w 0x108447c8262809f 0x117c18d804f1126 0x223c3fe8297032e 0x221c43f87c30ea6)) (q (w 0xd3c300802d10f6 0x141c280850b068e 0xe4c20284010b66 0x7402a80f10aea) (w 0xde40b6894701be 0xad41e883d5148e 0x287a016c0130036 0x743dd804f832e)))) (q (q (q (w 0x141c43580df0fe6 0x6c4a388670e42 0x134c266401b805a 0x15611a8128805b) (w 0x2ee397843b0e59 0x3463dd843b0f71 0x21d2094c1ef0431 0x55623984751642)) (q (w 0x5663eb843b0fa9 0x2172068c01d01a1 0x217a0b6c86d0876 0x21820bbc86f0876) (w 0x5e6119892f0876 0x846430843b10e1 0x6e009801b023d 0x87e418843f10cd))) (q (q (w 0x8d616982cb07a1 0x7bc41c83930261 0x9b431a88f7049e 0x1fcc13480df0b5e) (w 0x20ca098c213105a 0x5440ab80270572 0x94e00e801b14b6 0x47a131c1e71339)) (q (w 0xa1c41c41318262 0xb2e4fc804a854b 0x4c6009801b0261 0x28dc20283930f9d) (w 0x20d427e82c102d6 0x7452d818d032e 0x20b43f9826901be 0x130450b869885c7))))))))) (q (q (q (q (q (q (q (w 0x117c196832b090a 0x28dc1c988390652 0x7452d882d02a2 0x37c1718a1e85cf) (w 0x25c44fa42e38fe6 0x93c557862d0b1e 0x133c26984770516 0x81410481a10b56)) (q (w 0x7940fc82210292 0x1fcc10f801d0b5e 0x20ea104c46710da 0x8b42d782430132) (w 0x133c0c689c485d7 0x1c1258b0509de 0x89411680d505d6 0x21b410f80730412))) (q (q (w 0xf441ea883302c2 0xe4c2338807004a 0x1fcc160816b146e 0x16cc16a4209905a) (w 0xe4c233801d0412 0x1fcc160816b146e 0x65c1734209905a 0x10142008209106a)) (q (w 0xb040b58a371066 0x20bc09889cb05c6 0x37c00e8a5b0fe6 0x4c08f80f904d2) (w 0x20d2098c01b105a 0x7452d85af0052 0x89411689c48413 0x740d0814903f2)))) (q (q (q (w 0x16bc210899885c7 0x89436687e485cf 0x13ac0038b0505d6 0xb9c41e82eb89da) (w 0x87c17184cf09a6 0xf441ea883302c2 0x16cc41b8807004a 0xe4c233820905aa)) (q (w 0x1fb4160816b146e 0xb8e00e882d087e 0xf5410f880705d5 0x171c2f0804c85cf) (w 0x116c18580a106ce 0x229c0828103049e 0x1bac37485f90bba 0xb9c4e684210b3e))) (q (q (w 0x63c0ca84cf09a6 0xb542d982e3031a 0x296c2d788370412 0x1e344028017003a) (w 0xf441ea883302c2 0x28dc1c98467004a 0x10fc3f682c102d6 0x13f416a404d905a)) (q (w 0x28413f88348143 0x10041c98467009a 0x5440b58a37080a 0x7452d85af0582) (w 0x1fb407c826901be 0x3c4098843f0e8e 0x4c00d882d023e 0x13fc15385b4809b))))) (q (q (q (q (w 0x18d429b845f1066 0x275431588f71306 0x7bc00e8a5b032e 0x20ec4e489cc8143) (w 0x20d427e86ef156e 0xde41c988390142 0x16ec16540a1905a 0x272c00e8a5b105a)) (q (w 0x11ac50a82a482c3 0x5842da84fd106a 0xf4c14c82b91066 0x7452d882d0142) (w 0x2864e5843f0fda 0x20ec4fc857f13d5 0x26d44ea41618b5e 0x2c7417684cf031a))) (q (q (w 0x119c0f78161160a 0x201c41685af1072 0x1fb410f801d14b6 0x5ae00d883307aa) (w 0x94c0b582c3050d 0xae400f88330412 0x20dc1e983cf0532 0x1343f689cb0142)) (q (w 0x37c134882d01e2 0x4c421f8013023e 0x13ac267416b8036 0x5142c781a10ad6) (w 0x25540b78aaf028e 0x51e23382d50b66 0x134c27581ed1399 0x254017416f8b5e)))) (q (q (q (w 0x6840d781450646 0x51c013816f099e 0xf2c58283ef07d6 0x87c4038073003a) (w 0xe24200840501f2 0x284104883903de 0x1d1c134804d1396 0x4c421f87ed01e2)) (q (w 0x119c009811f01be 0x6c416816b0726 0x16b457384ce805f 0xac414b80f302de) (w 0x87c403802f07a2 0x20e40f783890802 0xe4c23382d50b66 0x1d1c13480a10412))) (q (q (w 0x5ac20280df01e2 0x10fc3f6804d1396 0x4c08f80f90262 0xb2c00e801b105a) (w 0x9a400e8a5b08f6 0x4c421f87ed01be 0x272c4168013023e 0x296a017c01b009a)) (q (w 0x1fb406f801d0596 0x272c4168131087e 0x4c08f8269009a 0x8c402540958036) (w 0x272c00e8a5b105a 0x2b6c04a83ef0e52 0x1fb4026802f1066 0x37c1348131087e)))))) (q (q (q (q (q (w 0x1f6c00d8013023e 0x6e00d882d0026 0xbe436843f106d 0x6c02b85af0499) (w 0x12e00e8a5b032e 0x7940b480211221 0x12e00d801d0096 0x272c4eb81ef0445)) (q (w 0x15c2d781970096 0x20cc00e8a5b0036 0x13044bf85368097 0x275c3098a171346) (w 0x8c038404d88be 0x2642038c3d3079e 0x133a025c8390096 0x256176840d063a))) (q (q (w 0x8c26880411431 0xe5458283d10e4e 0x20d404a8297046a 0x45c1c984670096) (w 0x20b40388389043e 0x1cc009801b128e 0x7bc4fc89968097 0x7452d85af02ae)) (q (w 0xb440108b00812b 0x20ec2a680948143 0x63411181c0812b 0x55c0f780950096) (w 0x27344c880a11396 0x7452d80570b5e 0x20e41ca83791066 0x20b400d80710726)))) (q (q (q (w 0x120c1ea8ae08097 0x1c44017849902c2 0x1a7414b8601046a 0x86441a862314c2) (w 0x16bc41d89f90c42 0x87c4a3811700ae 0x20cc0ab804b0712 0x2844e581ef14b6)) (q (w 0xe4c41c801d072a 0x6c039801300e2 0x281204ac991105a 0xa5c5828535046a) (w 0x20d430f8a611346 0x15c2d786210432 0xde410f8947022e 0x296c41981570712))) (q (q (w 0xe5405089cb03de 0x1c41c98839003a 0x20b400d80730026 0x12c04a85b71322) (w 0x2c1411a859481e7 0x132098c947052e 0x298441a804d832e 0x16dc079822d0262)) (q (w 0x2844e581ef012a 0x296c08b80571322 0xe24419821f003a 0x1c41c98839072a) (w 0x12c00d80730026 0x16bc05b404b905a 0x840118494812b 0x1c3c21f870a8143))))) (q (q (q (q (w 0x6f40cb8990816f 0x16bc4d4863511b2 0x6c00e8a5b00ae 0xe4c23440f3906a) (w 0x251c01180a107a6 0xf3c15782388263 0x15da0a3c94707a6 0xf5422e849700f6)) (q (w 0x8c56d80a10926 0x20e450c854d0042 0x51c1bc8393072a 0x2adc4e6821f022e) (w 0x1bbc41d804b09fe 0x1cc00d882d01e6 0x15342cc407b8026 0x20e420884d3124a))) (q (q (w 0x175c20684cd0c6e 0x1ec020803f1352 0x273407986ef1076 0x6c08b84ff156e) (w 0x12c416801300e6 0x123424b851480f7 0x3ce41a846909aa 0xa5c58282af07a1)) (q (w 0x54407984cd063a 0x18ec46c8971037e 0x165c2de89a90c6a 0x87c4a380570b5e) (w 0xbc2eb803f0096 0x103400e8a5b00f6 0x10408b840f0712 0x1cc00d85b5105a)))) (q (q (q (w 0x298c09540f38026 0x247c213842b055e 0x251c07989cd02c3 0x1034036804b043e) (w 0x20b40098073022e 0x23f2079c01b0082 0x5820b4c36706ba 0x12c206806d043e)) (q (w 0x251c41681170082 0x58603980130036 0x20d40b089f31399 0x103420880f30a0a) (w 0x12c4168073022e 0x1b405b81690082 0x1ec01780030016 0x16f2036c0130036))) (q (q (w 0x1ec2da84930b0e 0x286456d80230042 0x45c10f8147072a 0x6c025806d105a) (w 0x280205bc0730026 0x11a426a8491092e 0x273405b8505106a 0x841c989470b5e)) (q (w 0x51c1ca8a190046 0x1cc08b821f0096 0x6c009806d105a 0x15a2017c07b005e) (w 0x247c20683150b06 0x16cc2488235052e 0x844a3813108d2 0xa5a03dcadb0046))))))) (q (q (q (q (q (q (w 0x14145308493046a 0x84011802f00f6 0xe4c1c483951432 0x87c025806d028e) (w 0x6c4a38117105a 0x192a017c0730026 0xba427584cd031a 0x8d41ca829701a2)) (q (w 0x125424983a90272 0xacc36d815507a2 0x251c02b85af08f6 0xbc283808500fe) (w 0x2412025c0130036 0x251c14b837714ce 0xea4017850700f2 0x4c00d83d107a6))) (q (q (w 0x1b4c1cb846680db 0x6c08b88e71506 0x1ee017801300e6 0x5b4108809510b1) (w 0x18041f68a670176 0xf441ea807b00da 0xbc2838ab707a6 0xf5404a406d8b6e)) (q (w 0xe344b583cf0176 0x2a9203dc01b0da6 0x1174266847f031a 0x1ec14b8a8309d6) (w 0x5b410888590932 0x15c2d7890501a2 0xa6455b85b7128e 0x12c036833f0552)))) (q (q (q (w 0x6c01785070b6a 0x2a24211840c80f7 0x1b4154833f00f6 0x45c28385b50096) (w 0x21403f8073128e 0x12e009801b005e 0x1a3448a82330311 0x21403f89470f66)) (q (w 0x1b6009801b005e 0x1b6c328839708d1 0x5e4478407b8566 0x25600d80d100ae) (w 0x8b41e783d50131 0x23448882290166 0x84403d8859012a 0x1b4544890502da))) (q (q (w 0x16bc2d985b90b6e 0x1cc4a38117003a 0x4c00d802f010a 0x7bc360407b8096) (w 0x117c0ac8a2702ae 0xe5c05981771222 0x3443698a2b10b2 0x21402b801d0b5e)) (q (w 0xd0c1e983790a16 0x256009801b005e 0x25454488e70f39 0xd0c1e983d10752) (w 0x251c08b807b0b6a 0xbc042807f00e6 0x1ee02580130036 0x1c74346841100a9))))) (q (q (q (q (w 0x5432b89150c8a 0x2a2420687b31052 0x14042858341012a 0x1e403f8073022e) (w 0x4c00d802f010a 0x1ea4544806c80ab 0x298c1e883eb00aa 0xa2c14786010552)) (q (w 0x251c08b804b00f6 0xbc03980130036 0x1360f7804c8097 0x19143c3818501c2) (w 0x4d447d891501ba 0x7454487b30272 0x1cc4a3811700ae 0x6c017808500fe))) (q (q (w 0x16bc4a840558026 0x15400d80d100ae 0xcfc16a406d8b66 0x7d4059846707a6) (w 0x2164036808d1222 0xbc042807f003a 0x16cc02a86d30026 0x14842de406d8036)) (q (w 0x8d42c382971672 0x1b6c5a084930752 0xbc4a3806d0566 0x12c2d98055120a) (w 0x28ac4d78a268097 0x16cc02a80d10096 0x1e1a025c01b00ae 0x24543588645009a)))) (q (q (q (w 0x2a2432387b311f6 0x142c1a080950bae 0x15c02585b50a0e 0x21403f8073022e) (w 0x12e009801b005e 0x136145860115dd 0x117429b81ef144d 0x142c00e82130122)) (q (w 0xe5c0bb83790566 0x21403f81330db6 0x268c0098947005e 0x12c0a881bf0c26) (w 0x6c02b85af01a2 0x894116861080ab 0x1b6c059805502b2 0x12c099815100ae))) (q (q (w 0x3444a3808500fe 0x156009801b005e 0x121422f82d51455 0x5dc233885902a2) (w 0xcfc1a1829903ea 0x5d448880b307a6 0x12c099801d00aa 0x4c4a3808500fe)) (q (w 0x344043801b005e 0x12c0a880570b5e 0x12c0998a890036 0x251c017807f010a) (w 0x1cc009801b022e 0x6c00e87b68037 0xbe2d78140803b 0x212428b85070059)))))) (q (q (q (q (q (w 0x18ec0c6819712e2 0x24fc017888b0c96 0x6c06589e30b5e 0xb61b3801d087a) (w 0x8ac11681510c21 0xbe20780b3044a 0x2794266881b0691 0x65c4b888490a0e)) (q (w 0x222c325863b031a 0x7400d89e30b5e 0xd2444d81008097 0x141c4f28aad00ab) (w 0x12c3f7406d93c6 0x4c016870d00f2 0xb621e801b13c6 0x2a82025c057023d))) (q (q (w 0x141c4f284cd1036 0x9440c681971092 0x18d431d88f712e2 0x3e407b87a11116) (w 0x32c4f185af01be 0x4c00e843d127e 0x1b4065407b8036 0x1ec08f406d8036)) (q (w 0xb6009802d00ae 0xd3402a82b702e5 0x6c06589e30026 0x1562d9881310ce) (w 0xa642a283790789 0x125c437850b0926 0x7940f788690a96 0x2643aa857d02a2)))) (q (q (q (w 0x3141ef81930152 0x21044f185af019e 0x22fc31a866b0036 0x24bc438888b0c72) (w 0x2bdc260407b805a 0x21ac48f8173032e 0x117423182ab056e 0x74009848d0926)) (q (w 0x278c285881310ce 0x98a043c01b0196 0x63c0ca805b0192 0x6ec308821d0432) (w 0x2794511405b8b5e 0x65c2da886b0b7a 0x144400e801b0196 0x236016881310ce))) (q (q (w 0x1f6c41482f30115 0x5cc04681bd00ae 0x54424982ab056e 0x125c252850b00b6) (w 0x16bc04c857d10d2 0x204400e80cb13c6 0x1e64432881310ce 0x242446c801b1082)) (q (w 0x222c31c88bf0c6a 0x494387892f10e2 0x1cc009807b0e5e 0xc2459d405b805a) (w 0x2d4c28a85190ab2 0x16f42cb8087092e 0x79c285886f0b6a 0x86c434815103de))))) (q (w 0xeec1de80a31296 0x24bc02d83d707ba 0x744f185af10e2 0x1e6443288110a22) (w 0x1a8c484801b1082 0x25c431c88bf0c6a 0xb43eb888b0c76 0xb7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,1294431),(10,657604719695413264),(13,1761375),(14,778286),(20,481919248948912154),(22,7584096351),(23,542278794713089065319930388494),(25,94012405407770),(28,17181565103),(37,10671570959),(38,8781704141259748794569),(39,481937390890770458),(42,9482666896460836765791),(45,1116992770730090555),(54,8670996642021493555295),(56,1035946125889749135),(57,1310815),(58,1035946125889749126),(73,127005942538415),(78,36574175471422335722242073),(80,1071983720074961031),(86,141299459285046),(92,601702334265828478457691553830),(94,1491007),(95,871575682010008341325995057232),(96,990912328638914707),(101,14631485535),(107,977391082718494857),(115,122407096840658888262115334),(134,8966158066798841749651),(136,86441664500193498298048526),(138,13892706367),(141,120407194714251),(148,93695994050526330485137446),(153,873790146729820294),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,12282380345),(159,36391815195004016798385341149684645894),(161,873797843311214726),(167,107214464712872),(173,517967838720802866),(177,8781695141208057634985),(184,1035923583082487942),(185,986375739971518560),(200,8486488680436113498246),(204,8412701704141544112282),(209,128654538801323),(210,128654404575370),(211,38385900741038269482062781359736610859),(214,71938244391981243870298246),(244,8781704117616960037006),(245,1094498968963571890),(251,100067639189650),(252,133052988022930),(254,8412683685342639022215),(266,3547423),(267,118761685377159),(283,4464548966684787458073),(286,1094498968963571893),(287,2434136757675242939008448914014232),(304,1040445877024571527),(307,10603716655),(318,113812541137055),(342,3579064714900986707990),(349,963883583378350214),(350,1035941177416278150),(351,1035945575462789254),(358,109413823348873),(359,977382834770772112),(364,8892402629445961728170),(370,12175328519691929477130),(378,5192910949640875522083311016337581),(380,1053962173398221003),(381,981897982156300426),(382,1053955576194228362),(383,1053962173263995018),(384,1053962173398212746),(413,4464634535077439062072),(450,2312442308819152052944432278290450),(451,31243321877580584061201579937868077580969868541986),(461,981902380739747986),(462,1089990970819895442),(470,133605831123122),(504,770110),(513,121510465020114),(534,9335079443521531822237),(538,138553297944732),(540,1135028616293875868),(563,16242229475),(564,133056612294850),(565,15705358563),(571,1135039063399170220),(579,136355079839911),(580,1855536379099545680),(593,4787213233618450788608549353701516),(595,13282196222757367775272),(596,623997044324487282064988283088),(600,9445854496201354322089),(601,1080992019110232232),(602,1117020816129196200),(603,1117024664621220008),(623,20771479616325677961960456857401491490),(627,12987016787982040105039),(632,42540427928838137853405614699615723720),(636,12281389107),(637,101717040849042),(658,77380144857964063808397515),(661,9335137999664952508592),(669,11677458478),(683,2434178864865468816033824912195636),(686,1121529913046393045),(687,9445854495651665469621),(688,1139544311555875029),(689,1139544311555596466),(694,1135043461982617780),(697,14020088512499308765241),(720,1425471),(721,2028466290842674116885172300431366),(722,770107),(728,28991799358),(735,2028466291749516060052333485178886),(739,14647012050793696149510),(742,14942159955973048975366),(744,15089733908562725388294),(747,1094495120404332698),(749,1932159145617375324),(754,133603012305043),(755,16643981406),(760,3350811),(761,101167352160403),(764,3547421),(765,1135043461982617785),(766,232756606401022289577106423822),(767,3514655),(772,14942313105852063088706),(775,423372453793120298),(786,113811198828698),(788,423372453793054746),(792,1711436585998639196),(793,80273610948675),(799,3547457),(800,711649014735487006),(801,131406874820783),(802,1035908187906162790),(804,15052993570294320398402),(805,34088014921742),(811,1080944184179867760),(814,3383631),(817,3481935),(818,3514703),(819,34155733495852522252394558),(820,134156727894099),(821,3383639),(822,284754622187009192525403045914),(823,3449175),(825,3514711),(827,3383643),(828,12359741918334014865482),(830,3514715),(832,702641815480746012),(837,194071386456144),(838,1116972981198831736),(841,72846267160992591470190726),(845,3449191),(846,3481959),(849,3383659),(852,264948790558054204299589312554),(856,1053922586415644778),(858,6308741176),(859,1661881595122647120),(860,100617193595046),(861,4612122917624391122975),(870,136355885244595),(872,37783396492986990253768733),(875,1153060609203740843),(876,101167352111239),(877,127008023134415),(879,1058442130840871051),(881,1715924790651093080),(882,571994192429384540482069487754),(886,826976288808761382545797021775),(887,16712081643),(888,27918057534),(889,28186492990),(890,28454928446),(900,68915929865480813025755282),(906,8781695141208057634991),(911,1697910392141611096),(912,71939498950755779808968839),(920,299615645461932319830211756057),(922,36574286124868479958515768),(930,32342234076958386819817534),(938,544999332492329016),(959,873798942822842502),(961,3579078226249758515226),(963,80273610948666),(964,77380144857958016494444720),(965,1071983718195601507),(967,927821796849270862),(968,1094495670428688586),(969,963850594203779167),(975,20106703344301110340738612848971055138),(976,963850593868234838),(978,2332732148481149351820365128089614),(979,133605831188693),(980,71939720325196013834436806),(981,1134987379708313724),(985,968374534997622918),(995,133605831155925),(1004,8892402596458196713614),(1011,8781704117616959930506),(1035,21476352062),(1039,9187573055923462799573),(1042,3022904),(1044,80273610948704),(1059,76168193357941247314985006),(1083,8781695141208057569449),(1093,2621499),(1096,8781587041620982096031),(1099,12322934001327489499206),(1100,436900847076114491),(1104,29319698108430187871027217),(1105,3383655),(1107,3514721),(1108,423372451913875478),(1109,11678236735),(1110,436900847076180030),(1113,436900847076114494),(1115,1914086473058533414),(1117,29319919509901367858216974),(1119,3449209),(1120,1292586425678266448),(1121,3088753),(1124,28723363902),(1125,175929981124633),(1126,1094503917638443206),(1127,29319919527921814285664282),(1129,3579064711052628934726),(1130,27716730942),(1131,8412692696941886718105),(1132,3383599),(1133,12215238719),(1136,23690199102),(1138,4464580491881910616120),(1140,1670901989993283609),(1141,3579082731499056414746),(1142,4605259070036403376382635194481843891018940450),(1143,436900846807679038),(1145,972895727750733959),(1147,3383611),(1149,932332543839166510),(1150,5866722219609308266574),(1151,14362075215),(1152,2842686),(1153,14765744323),(1156,3383607),(1157,3547195),(1160,1035928531555958918),(1161,21542715454),(1162,819735405792378934),(1163,3547439),(1165,134156727500883),(1166,127005875388591),(1167,9335079443522806939842),(1168,37782510954694209008238621),(1169,2892119),(1170,3416445),(1171,9445854496201354182809),(1178,100066161844254),(1179,9445872513350522044600),(1181,2892079),(1182,3506238),(1183,14362075194),(1184,120411020517523),(1186,96217939001483),(1187,1761475),(1188,28723363871),(1191,1139547611231699122),(1195,2892111),(1196,9445872513350522175704),(1197,2973758),(1198,990912328639307915),(1199,1044962120432017583),(1200,8781690611216728539278),(1204,16309330130),(1205,118211795427475),(1207,140754200338616),(1208,3481969),(1217,3449203),(1221,87421711761561),(1232,86441664446150300890513425),(1238,52229956780046),(1240,71939572733228475556675718),(1247,133605092802707),(1251,941349639705297048),(1263,1071985919098314891),(1264,1071985919098216587),(1265,14362984543),(1266,129206979223647),(1267,299615645461932318731236999185),(1270,9335137999664885547178),(1271,127008023134343),(1273,563012083009683536),(1278,1360165706708410410),(1279,3473470),(1285,633900564749477809754446954696),(1302,14698438810),(1303,1693488158186602552),(1304,8080390061846948790330),(1305,1711436585461702748),(1308,8412710712439907877058),(1310,1026942225505468625),(1311,936862535503962271),(1314,5192910949640875522083311016607944),(1315,118211594543239),(1316,12282282035),(1320,932356186829086879),(1323,633901773564594440842977575106),(1324,423372453793120282),(1326,3023201),(1327,133605361385687),(1329,8412683683694915371161),(1332,1153058410180837545),(1334,4612122917624525439038),(1335,3547192),(1336,70730278001252019864174786),(1337,3121208),(1341,141295566651488),(1342,1071971074416271499),(1343,29319919527921814285729866),(1344,873790146729861258),(1346,87421443252366),(1347,13577312604388730871887),(1349,1035925232752582790),(1350,4612122919274195435549),(1351,1121530463808970968),(1352,563003285842886718),(1354,16712081646),(1356,3468267141473241481242),(1359,23689936952),(1360,1071971074416656519),(1361,12987016787982040137807),(1363,1562802403320496208),(1364,1139547611231781084),(1365,977334451762331710),(1367,8855486620552901755047),(1369,76171477315282266889027794),(1370,84025989410114156860948486),(1371,16980517102),(1372,29319919527915216276021265),(1373,17181843691),(1375,5192910949640801730603416551030984),(1377,4929214864481350121460823431430338),(1378,827009236169709322312612446287),(1379,175926021644313),(1381,87971601719431),(1382,1425502),(1383,111225787599529900205940815),(1384,14497275987),(1385,118211594018951),(1387,14020088509751939129436),(1388,8966203116541158547657),(1389,127008090284167),(1390,931043344219167655751412547668),(1393,1441218409064505406),(1394,37783396492990289191600216),(1397,1071983720075436198),(1398,12987070831177568550941),(1400,101167351947411),(1401,103366958029716727928602703),(1402,114859759342613425759658046),(1404,1657386792259280913),(1405,8412710713539151020189),(1406,118761685852295),(1407,87421711761553),(1408,133053189243026),(1409,1089998115698786439),(1410,9187505488733838868674),(1413,1094495670428213395),(1414,1139547610493149365),(1416,4280162592940142247998),(1418,9445872510601340354733),(1419,12415909950),(1421,846785747288966696202599587919),(1428,15237433991633413226566),(1430,14430027859),(1432,995415378108162204),(1433,1612398074985767010),(1435,133605160050835),(1445,4169432588352228098065),(1446,103367400751576146292432966),(1447,9445872513348709843125),(1450,636374026755025878766524383374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133402a818d13f9 0x134c26a886b13ca 0xb400e801b0b5e 0x54c094855680ab) (w 0x1a84253813d045e 0xe9418382c50c12 0x167c2cd85170a2a 0x742d7847b00aa)) (q (w 0x242446c88651022 0x25c431b89250c6a 0xb453d888b0c76 0x5cc00b813e80ab) (w 0x15c435806d01be 0x16bc0dd81bf032e 0x6c06589e30026 0x23644098867003a))) (q (q (w 0x5e016888b0c6a 0x21a428580550b69 0x6c4f1801702ae 0x16c2b7802d003a) (w 0x47a00bc02d0fae 0x94402b805581be 0x4c00e85af037a 0x222c31a88f711b2)) (q (w 0x45c017879280b7 0xd3c1a48aa100ae 0x279426684d30a2e 0x6340cb886b0a0e) (w 0x222c31d897100b6 0x6c06589e300e6 0x4c00b802d003a 0x21b200bc01b127e)))) (q (q (q (w 0x5c00d884b087a 0xdc457d812a802f 0x32c4f1807306da 0x204c43380170036) (w 0xbe08f8012805b 0xb417881a708d5 0x2c2c2078541127e 0x152c2a6886f0732)) (q (w 0x236445f81bd0af6 0xf7c13786350c72 0x16bc397812b0476 0x32c55b887300e6) (w 0x14042da85bb10e2 0x23fc04288fd00ae 0x10f4009802f00f2 0x7400d89e3002e))) (q (q (w 0x103c18e8438805b 0x21ac4f284cd081a 0x192c0c6893f032e 0xbc02b802d0242) (w 0x7403980130b5e 0x14040658ab7087a 0xb600d89e3002e 0x14044f282d90691)) (q (w 0xbe00d89e3002e 0x24fc06f804f0039 0xcc017404f8036 0x24fc027886b005f) (w 0x10f401680df022e 0x6c03980130b5e 0x37c2d7802e805b 0x4c49f8073022e))))) (q (q (q (q (w 0xa4424402f8036 0x16bc06f893f005e 0xa600d802d003a 0xbe0cb804b1359) (w 0x1fc04283990f41 0x21244f2806d081e 0x278c009893f005e 0x202c422801d0196)) (q (w 0x76014801b005a 0x1d54090823b0e55 0x18c4210844f0e92 0x249400e884d0a9a) (w 0x2144427826d0c6e 0x16d42dd802d1082 0x1cc00985af156e 0x6c4f180170a02))) (q (q (w 0x5e1b682be8027 0x98200dc0570239 0x544524401d810a 0x16a410281f68053) (w 0x13ec2c7402d89d6 0xb4140829705a6 0x156c2a185410166 0x7da016c7c70b6e)) (q (w 0x1504059802d029a 0x1642016c55b0a86 0x2cc01685b709f6 0xb62ad85430a82) (w 0xbe264831509a1 0x16bc20c8aa707f5 0x3400387868067 0x20c08e404b8fee)))) (q (q (q (w 0x16e1ec88ea809f 0x73c0e6803d1501 0x1ce12f893480db 0x1e620d8a731465) (w 0x1b203dc2590ec1 0x8aa03fc50303ae 0xeb42fd408582ca 0x97c03d40878a86)) (q (w 0x23628181cc8117 0x24616f835b0065 0x25603e80830285 0x7440cd80830269) (w 0x2360eb808d0a06 0x2661e780d50239 0x28e010808902e1 0x1232054caeb0575))) (q (q (w 0x5f40e640b788c6 0x49456540bb8306 0x32620c86b6818b 0x19ea02dc37d00b5) (w 0x2c542d340cb916e 0x8aa068c6cd0802 0x257c3fc40dd815e 0x15f414c829f092e)) (q (w 0x1a1c32e88bf0666 0x1fbc1ec84590d06 0x1fcc1e787ed06b6 0x35402b80890e0a) (w 0x16bc08c811f024a 0x924400808b045a 0x1f9a070c5a104b2 0x382079c1d3033a)))))) (q (q (q (q (q (w 0x2bca080c22b0166 0x1ffc1cb87ef07b2 0x1a1433589250c62 0x16bc21084570d06) (w 0x2ca208bc37904b2 0x1a0c1ec8129853e 0xe641cb80bf0fde 0xbd205fc3790b5e)) (q (w 0x4c62dc84f30a06 0x14240ce84ed0991 0x228c240845f0ff6 0x1ff424c85190d66) (w 0x2fc23387ff0262 0x1fdc1ad81171006 0x2fe12c87f91002 0x22a08ac115023d))) (q (q (w 0xd6c45d4117823e 0x1d0405f87f28263 0x1c1408c80e10242 0x4543f6811700ee) (w 0x16840b387f70022 0x964045810102a2 0x2fe12282490482 0x1912070c083023d)) (q (w 0xa6414f849712be 0x197445f83330afa 0xf6422c86830d0e 0x1ecc3d0882906b6) (w 0x23ec3c7868d002a 0x15c041807d00ee 0x22c11685af023e 0x168405f824904ba)))) (q (q (q (w 0x2fe12c825b0f96 0x4060c1817d0395 0x45620b84190ead 0x12641b388250a31) (w 0x1ff43fc87050fe6 0x72c28681d51002 0x240b2807f03a6 0x2fc12c822d000a)) (q (w 0x1fc209ec0bd0492 0x1fb438287410122 0x37c07c80918ff6 0x37c07b8090827f) (w 0x1fcc048c13f0f0e 0x4740908125027f 0x14620a0c5090a1e 0x12641b384190d6e))) (q (q (w 0x1fe438287410fe2 0x3b407b88010ffa 0x1fc20a3c2590b5e 0x3e428c87410192) (w 0x1e1c24c836701de 0x20043fe87f90e0a 0x3260a382590b5e 0x75c0ea81670fe6)) (q (w 0x4f40a081cf03a6 0x2f412480bf04b2 0x9643c3413d8116 0xa6c2df87ee828f) (w 0xfe43fc80710546 0x197433b81670666 0xb7417086830456 0xd6c20c803308ae))))) (q (q (q (q (w 0x1c143f687410fe2 0x3dc05887f50f0a 0x16bc0a380ed015e 0x20c02b80df04b2) (w 0x1fcc044807700fa 0x2f405f8259027a 0x42019c5a10116 0x51e025813d8fee)) (q (w 0x91412082590066 0x9640a34033817a 0x107c4768682829b 0x279c1ae84590e82) (w 0xf640908705053e 0x13c06287f90fda 0x143428787f30a5e 0x2340e88b010ffa))) (q (q (w 0x6740b280830ff6 0x1e1440085a10fde 0x16bc00280090fd2 0x5340d58259045a) (w 0x2f41208249048a 0x151a062c0330116 0x1a1c3ff88bf145e 0x59c22a805b08d6)) (q (w 0x1fcc07983d90832 0x37c11685af0282 0x16840ce87ef1002 0x9041248245029a) (w 0x1d0405880af017a 0x1e1c07b87f101da 0x22c0198043018a 0x8aa02dc259017e)))) (q (q (q (w 0x1e1c057805b038a 0x2f402182590b42 0x16e0628033017e 0x48404c839301f9) (w 0x214027808303f2 0x262062c241000a 0x2bc058822b038a 0x16c2d080c50f66)) (q (w 0x2fc05e80330086 0x7142d040338116 0x16e3d980af0456 0x2c1204cc12b0239) (w 0x26404d824b06d6 0x251c0a4814b035e 0xaf40e182cd02fa 0x266164822b02ce))) (q (q (w 0x106c36880b90ffd 0x2743fe8ab71006 0x443fc82431002 0x1fc40b381c70132) (w 0x16843fb87230e82 0xcc116805b04b2 0x5f40a880f701da 0xf3c1ea80af0456)) (q (w 0x1ecc05883d30532 0x1ff40ee82ce80b7 0x4f41218801013a 0xcc12c87230ff2) (w 0xf540be815101da 0x8ac0b3811d0532 0x2c41e983cf015e 0x2640ea812a8133))))))) (q (q (q (q (q (q (w 0x59c15e850f039e 0x2bc11580ed0066 0x2c41e983cf0592 0x168408e805b0f66) (w 0x26636d80a280b7 0x26403881670b41 0x2c4115817d00b6 0x12a02dc7b3015e)) (q (w 0x26c40081d50486 0x1c8c3c1812b07ca 0xb1c3f987410066 0xcc1e882cd057a) (w 0xec077800b01be 0xde40be803d023a 0x1fc42d0816700ea 0x26602d80f904b2))) (q (q (w 0x2641ea87830fe5 0xde412c87410fe2 0x3e407780df00ea 0x2662d0816700b6) (w 0x143c53e89c700d9 0x251c01985a10132 0x47407780430016 0x200a04cc05b007a)) (q (w 0x6cc0da85a900f2 0x1fc402587fb0ffa 0x1d429e82590e82 0x16cc28685030a1e) (w 0x40436f81d30396 0x8ac58082030b42 0x10c07780f90132 0x8b402d800b007a)))) (q (q (q (w 0x464019812a80b7 0x1e602d811f00ee 0x1fcc04cc5af0261 0xf3c1e983d50532) (w 0x15c0b3822b0166 0x1dc38280890fda 0x3ac47540a3823e 0x168c00084130bde)) (q (w 0xa6c32e833105c2 0x116404c86830546 0x132a05cc35b0b5e 0x105c3fd880309da) (w 0xbec242845708be 0xa2c34d86830022 0xaf4330865d0486 0xf4456288010532))) (q (q (w 0xd6c05c83d507ca 0x5440be81c50392 0x119c3ff822b0fe6 0xe5c05980ff0fe2) (w 0x1fe403c8379072a 0x1fb438280a300e2 0x1fdc3fa87850e46 0x43c01985af0fd2)) (q (w 0x27c044807700ae 0x16c08f807d0f66 0xd9c398405b84b2 0x16e02d85a080e3) (w 0x92c0b282030455 0x69203cc0330b42 0x20c0e581d10a12 0x5140c1817d0b42))))) (q (q (q (q (w 0x16c03c80a38006 0x9c1f580d680f3 0xdd4251402787a2 0x694180814b0362) (w 0x1424321850f0aba 0x2e60e581d10a06 0x190c2ae83010945 0x52c0da80f30a12)) (q (w 0x2e605c81e306ea 0x2e2025c2590095 0x42407881070562 0xc4a3812b004e) (w 0x9e041811d023e 0x2e61e785850a81 0xe4c07e8123004d 0x3cc0fe86430172))) (q (q (w 0x474025814b011a 0x5940418b01023e 0x28c03c82430b42 0x251c02d8003000a) (w 0x10643a040278066 0x1974198405b8fe6 0x28e272852680f3 0x2f205cc2df065d)) (q (w 0x1f400a4027804e 0x124a00ac08300ee 0x19e419a40bf8a0a 0x108443140c58b5e) (w 0x16a206bc1150e96 0x152c48d41018ab6 0x16441698aae820f 0x3d420641158b1e)))) (q (q (q (w 0xa441b9413185ee 0x74401f81a4827b 0x60c0be81450176 0x52e02280fa8283) (w 0x53613680131225 0xfea0a9c5030b69 0x1624114415585be 0x586178834882b3)) (q (w 0x5a622f88b70de9 0x1c8a0b5c03301b1 0x4620b6c80107be 0x2cc0fc416f81ba) (w 0x3dc07c813282e7 0x5de3d987a082eb 0x89403e80b30f65 0x5e608f80e1079e))) (q (q (w 0x7320bec46b0a91 0x14242da403f807e 0xfe01f81d0830b 0x6060c3818103a1) (w 0x29f40218523039d 0x62614f82ac830f 0xb7c22f80cb07f9 0x14342da40cb8b5e)) (q (w 0x14412b85ac831f 0xa0c23440518642 0x65614186428327 0x2ada080c5b70201) (w 0x4438441a189fa 0x28e27e80a2834f 0x1bb20d7c2810dc9 0x11344d041b1888a)))))) (q (q (q (q (q (w 0x4462238110837f 0x25220e0c4451635 0x2453141c38882 0x71e4818a70838b) (w 0xe120e4c9691565 0x1458141cb84f2 0x79e238855683c7 0x1aa208ac96f0229)) (q (w 0x11bc26f41ed888a 0x26004872083df 0x6620fbc46d0f3d 0x14c0284199928e) (w 0x14e21f84e680a3 0x28a0d3c14f034d 0x99408840a38b72 0x7f62218b4c8223))) (q (q (w 0x295a102c43f1545 0x10fc33342098b72 0x84e22287448423 0x19b210cc5051585) (w 0x11243d2421b8886 0x61e2808186843b 0xcca028c31f00a1 0x10f414f835b00c6)) (q (w 0xeb42b68542843f 0x8be0b28b008447 0x1c62118c50d12c1 0x1d1a11ac83d06b6) (w 0x120a11cc6fb06b6 0xb7c10e424d853e 0x28fc00b8a50849f 0x1ecc0598074802f)))) (q (q (q (w 0xf42128c027044a 0x7d41154253857a 0x98e02389b084c3 0x12da036c04300d9) (w 0x622132c48d15d6 0x17cc008426986b2 0x9fe578811884df 0x4ca143c29d0b7d)) (q (w 0x233a147c22902ca 0xbc23b42918832 0x95c2d5402f8992 0x2a605484948537) (w 0x9f41478af10c49 0xa8e16f84c0853b 0x892148c5af0521 0x152c2a342a5804e))) (q (q (w 0xaa638f857c854f 0x1c00680110271 0xcc11242ab88e6 0xade0ae8228855b) (w 0x140c15cc1dd039d 0x251c1648a38857f 0x8a2160c3cf07a6 0x16dc0c740218042)) (q (w 0xbc0da84c88587 0xfe4083859c805f 0x232446a867d0dc2 0x6d614f8386820f) (w 0xb2e02180470bad 0x1e00880070269 0x1fba166c53b07e1 0x1ffc3fc87f1049e))))) (q (q (q (q (w 0x13f44f6424f8ff6 0x1fcc11b8722859f 0xe4c0cc42d18026 0xb5622685fc8333) (w 0x6ea16cc25914b1 0x147c01741bb831a 0x1632017c5b30992 0x72216ec47908ea)) (q (w 0xa0614182810512 0xcca144c0770571 0x141c0b042b9853e 0x3a402f811282c3) (w 0x44e00985b080bf 0xb8e2d984ad10ed 0x606246818104c9 0x16cc4f0819f039d))) (q (q (w 0x53412c87ee84cb 0xba622086b485cf 0xbae2a483ad0735 0x50217ac55b0b55) (w 0x28e0c585030146 0x183a17dc3e308a5 0xb2180c259032e 0x1942e6430388c6)) (q (w 0x13f4295430580ce 0x64c248430789ca 0x21c11240bf817e 0xc2612c8b16810f) (w 0x28a185c20b0b51 0x83c18540a383b6 0x12cc16985908617 0x58a169cb0d0ace)))) (q (q (q (w 0x7cc2b141638316 0xc6e1ad8488861b 0xba218fc4170b39 0x7540e742e984be) (w 0x7640ae81d0839f 0x53c006800683b3 0x77c0f081a6800f 0x81452e8a86801b)) (q (w 0xd643458204829f 0x78654f820483bf 0xb62190c35b0d75 0x11b42bb432383ca) (w 0x8b4174432788e2 0xcae2d287868653 0x402196c5a50fd9 0x22a212ac4ed04aa))) (q (q (w 0x19c18280e7018e 0x171c2f680ea81cf 0xbea19bc0a7060b 0x19ac0da42fb86aa) (w 0xa1c1e341b58cba 0x127c56e42878786 0x174420986cb0c92 0x31c54888ad01ce)) (q (w 0xf640338065050e 0x1bcc33788d50d9e 0x19420a88ac80cb 0x6ac003406587b2) (w 0x31e1ec833a80cf 0x1fec3ba805f0e25 0x1fe410f870480bf 0x6ae0d382ea81cf)))))))) (q (q (q (q (q (q (q (w 0x87e40181110ef9 0xa1e3f680690ec1 0x6aa02fc05f10b5 0x2002008c0110556) (w 0x90c5a741ab87ca 0x6ae0d587228673 0x116422a84170469 0xcf60d3894e8677)) (q (w 0x8a41e9802500e9 0x87e10f8862867f 0x17a1a0c3190861 0x65c446405f84ce) (w 0xa6459642679006 0x1a0c1ad80788687 0x4562ad811480f3 0x1fe43fe80710e09))) (q (q (w 0x16c3f840719002 0x8d4210823880b7 0x1fb211ac8ad11de 0x1fba073c7ef01ce) (w 0x1c8a11cc72307b6 0xb44400407180e2 0x3e44b48198868f 0x964472434b8726)) (q (w 0x1a343c386570932 0x16dc17a434d8c8a 0xd562db893685eb 0xa221afc50d0e29) (w 0x112415c42898a06 0x2e622280b88573 0x18a21b0c2591531 0x964048436384b2)))) (q (q (q (w 0x6d622481b48123 0x61a1b2c50f1121 0x10fc17d41878102 0x556222815485f7) (w 0x78208ac5b70229 0xd6c19841e184ba 0x4f6146813c86cf 0xc6a1b5c4991695)) (q (w 0x1c1407387ed0cba 0x8940b9833e81cf 0x9fc01087b282e7 0x8608c811d007a) (w 0x102c20381f50295 0x5b43f7431b8a92 0x1fc420d874082db 0x1c141b587f2867f))) (q (q (w 0xdae12c87fd0ff2 0xdb63f783d90fe5 0x200c3f98a8d0e81 0x200415487f286df) (w 0xdc61ea8ad08553 0xe4c18d87a70391 0xdce0cb83608637 0x20021bac0990e09)) (q (w 0xa4242436d86da 0xf441bc82990a6e 0x9c0104029879e 0xdde0ae803e8043) (w 0x47a0b8c17f02e1 0x16943f8438380ee 0x2a121c3ca91070b 0x1b8c18f438980ee))))) (q (q (q (q (w 0x2cc580431f882e 0xe241b5438f8456 0x584076805a86d7 0x11c09a81a50c4a) (w 0x5440e881d303aa 0xd9451f8299013a 0xd3c1ac87ed0a1e 0x1c4154873100ee)) (q (w 0x12643f587230476 0x97c03d82590ff2 0x97c03d85a106d6 0x5e41c480c880e3) (w 0xf540d5836d0066 0x1c412f807b04b2 0xfc412c87fd0b42 0x2a2c0b8809a80e3))) (q (q (w 0xf641e782e6813b 0x3dc3d940c987aa 0x5c64ab82b882c3 0x57410680d30495) (w 0x179459b822b016a 0xb6205ac1f5072e 0x179a069c2e909f2 0xea4129407180e2)) (q (w 0xfc20bcc39d051a 0x1bc15f420d9156 0x97c4a2807a80df 0xae61f885a104a7) (w 0xcea0bcc17900e9 0xd843c242d991c2 0x87a096c12d025e 0xa5a032c77d00ca)))) (q (q (q (w 0x105c57a412f89e2 0x87e46a86e10c6a 0x99214bc1db06ed 0x4ba017c19f005e) (w 0x16e43b8871b12d6 0xc7e2a6831e84cb 0x50c09b82cf0445 0x200a0a1c139026a)) (q (w 0xb3e12c87ff063e 0x15c127431f87e2 0x1ec312811f0fda 0x291219dc25904be) (w 0xd141458293062a 0xcec1f843158f52 0xcee56682e707b2 0x47c3f680570439))) (q (q (w 0x131c03d82db0c4a 0x1fe43ff84e504be 0x119c2818259059e 0xb9c19d83f107b2) (w 0x94210ec071159a 0xcee12f807b0c4a 0x1c8c4b583ed025d 0x260c1a780291196)) (q (w 0x1bcc47786350d36 0x1fec22f833b11aa 0x140c3fb87f90ffe 0x6842dc87b3128e) (w 0x149417f402980e2 0x15c3f38349090e 0xc5402682650222 0x6842dc85030c4a)))))) (q (q (q (q (q (w 0x2cc40b8224809b 0x964465804d00ea 0x23bc31a85ff069e 0x9644a388d51192) (w 0x1c43d9831f0052 0xa615c8acd043a 0x51c0eb84e90a51 0x1a4c0b482410ff6)) (q (w 0x1fe43ff81ab0676 0xc2414c85030fee 0x8940a8815d090e 0xf441c680b3071e) (w 0x1ecc01483d50192 0x1c456682b9043a 0x1dc14f83748053 0x189408f87ed00ae))) (q (q (w 0x229c54881c300f6 0x2d420b82e708aa 0x2adc3fc87871006 0x1eaa026c0710a06) (w 0x169402641119522 0x13615c8acd0052 0x13205ac0b50f65 0xa405a82e707b2)) (q (w 0x732014c2b9159a 0x13628181db02ba 0x2ada014c0290709 0x222c3fc40b58a06) (w 0xf442b88b32825f 0x2254446845f1622 0xde42088af5110a 0x18d41ea840f081a)))) (q (q (q (w 0x1bcc34d88d50dc2 0x117c2d287fa82d3 0x16943ff41ab8a62 0x7340d5812e839b) (w 0x260c46a863515c6 0x23a439141ab8de6 0x1d041bc898b0a62 0x2b9420884210816)) (q (w 0x1fec03d854d08be 0x97c3fc87ff1006 0x1c120e6c3f104b2 0xb9c14f88d306b6) (w 0xbc412887ed15fe 0x10343a082db05ee 0x1ec57284110842 0x97c3fc87ff1006))) (q (q (w 0xa40e683f104b2 0x1c140308366839b 0xafc2d287610fda 0xb6c020804705e6) (w 0x16d401781688083 0x1044a2808b08ce 0x22c46486650a06 0xf544a087b3128a)) (q (w 0x2b340e683d905ce 0x1fb2017c0710052 0x115400b86830252 0xde43fc841107fe) (w 0x2b3405a802e802f 0xa7c097402f80e2 0xbcc195404785ce 0x19cc1e08047065a))))) (q (q (q (q (w 0xf6446a88c90c6a 0x1e1a023c5a105ce 0x4a612c806184a6 0x21a020c9450081) (w 0x19940208139026e 0x1c40948a2d1192 0xde41cc8393008e 0xa4017840b081a)) (q (w 0xf6452f82e68083 0xa401788ad07aa 0x1684023c0410822 0x15141d985fa8253) (w 0x184097c1f50bca 0x5c173406184b2 0x22c030839306da 0x11c014807104b2))) (q (q (w 0x5e01780410252 0x5c014c0b51599 0xb3c3f8401780e2 0x5e2017c3f104b2) (w 0xf6417385b5030e 0x140c00b800b005e 0x322020c071159a 0xbc1ec81770162)) (q (w 0x1d42017c0170082 0xd8c0cb8267151a 0xd3c53e404186de 0x140c03788ef046a) (w 0x3d40458041059a 0x10606f804301f2 0x11e12c8a310115 0x3c43d58a8d0d01)))) (q (q (q (w 0x11c1f8406181ee 0x6aa094c041008f 0x3e404580c906f2 0x1904194822682d3) (w 0x5a40b081370266 0xf6417389471282 0x1c4017812907aa 0x277c0234129802e)) (q (w 0x4a427e802f08ce 0x2442017c01700e2 0x65c1b140478a06 0x26c2094c6b10f0e) (w 0x58209bc045007a 0xa4017416181f2 0x3bc032402980e2 0x1eac06b8885104e))) (q (q (w 0x16c1b98750805f 0x39c180805e80cb 0xb342808229013a 0x3bc35a822d0b6a) (w 0xec01e81e500ca 0xbc2dc812905d6 0x2a44096846b0a5e 0xd3c2d8821501be)) (q (w 0xe14456841911de 0xb3437988bf064e 0xbe17383d90b42 0x151c2a5813b018d) (w 0x168401780af0162 0x242017c2e708d6 0x3bc021806f026e 0x140c12c808b0f0e))))))) (q (q (q (q (q (q (w 0x1bc09b82d88077 0x140c01d81110086 0x17c057808680bf 0xf640178503156e) (w 0x5c038838505ce 0xa92017c46b0052 0xfc4045804b03e6 0x1ecc021829700fe)) (q (w 0x140c0178947002e 0xbe0388029159a 0x12e05780b10a91 0x11ac0148017005e) (w 0xf64020832a805f 0x1b34068829a80bf 0x11407a8407008e 0x37c45684110252))) (q (q (w 0x17c18685b907b2 0xa40388017005e 0x16e42d085b508d6 0xbc16682e700be) (w 0x832023c071002e 0xbc025804702c2 0x11e00b802908d6 0x1843c380d30c81)) (q (w 0xb9c1ec803b0082 0x5c235804b01be 0xbc0148047016a 0x3d418d403b80e2) (w 0x2d401d81610f66 0x11ac017804b008e 0xbe014801700e2 0x11401e804316a9)))) (q (q (q (w 0xd3c294403b89fa 0x12d40eb84e90e6a 0x17ec0ae828d0556 0x3242a5822d041e) (w 0x12c2a282250456 0xa040a180af0162 0x2b340c280b50076 0x5c014802f09fa)) (q (w 0x1e9c218401780e2 0xbe0028b008053 0xee0e382ef080d 0xbe2020c3990181) (w 0x4c2d240438626 0xf4410b82bc808b 0x4f41a04047823e 0x17e00984568097))) (q (q (w 0x214c43082370e59 0x964191810680c3 0x10c2032c0e30026 0x115a037c28b051a) (w 0x4c1ad806300f2 0x6bc09c822280c7 0xeac15e80ef012a 0x13c1e88119023a)) (q (w 0x2cdc0378435079e 0x15ca03cc4350242 0x1bc445682e9124a 0xc74014407f8026) (w 0x6fa014c21908c6 0x21e009835b1182 0xd02048c3190f11 0x2afa04ec4a9103e))))) (q (q (q (q (w 0x23ca063c319063a 0x1e2a064c2bd0212 0x2e425e8acf0532 0x1b9c32e86a312e2) (w 0x28cc26a83590dc2 0x3241e840d185be 0xb745054047808e 0x1a3c31f8ac68193)) (q (w 0x35e456885281a7 0x22b2071c6690425 0x472073c2590026 0x71207ac11f0212) (w 0x4c03041078562 0x4460ee81d080c3 0x118c18e85610865 0xa2c59841298432))) (q (q (w 0x16e409480c6825b 0x82421780c7825a 0x4f600984548277 0x1220a1c1530b41) (w 0x4d2024c78700fa 0x18a024c049128a 0xb3438287f305be 0x12400987ed0ff6)) (q (w 0x12a2031cb3715b6 0xebc1f984310526 0x974030416980de 0x12442b87b90952) (w 0x5a459b8adb00c6 0x104409081230096 0x42c0848043008a 0xc843f94043886a)))) (q (q (q (w 0x1263f687610e0a 0x122025c08b068d 0x49c02540618116 0x10d4022841100c2) (w 0xb7404e404b8086 0x12c3f840618b76 0x122025c061008a 0x24c0398127008a)) (q (w 0x10c418c816901aa 0x10c0258435075e 0x1044049807301ae 0x5a406a83d50086) (w 0x12c1d784310632 0x4c021820d0026 0xcda021c0451006 0xfdc0aa803500ba))) (q (q (w 0x1a0c32e86770662 0x4c16f835b08ae 0x1c1403b811c806b 0x1e1407f810f006a) (w 0x4c55c40498fd2 0x72c07281548097 0xf841f1867d06a2 0x2a440e188b30426)) (q (w 0x24458240618026 0x18440085bb013a 0x22c025870503ba 0x10441da80490ec2) (w 0x1fd43fb84ff0a5e 0x1fec16f87f31006 0x11421a80430fda 0x84a021c0450fe2)))))) (q (q (q (q (q (w 0x1fec024c8ad06e2 0x104400987f30fda 0x10e02280430b42 0x1fc2030c3e10395) (w 0x11a021c0450086 0x84c53f808b07aa 0x1fb43fd87f305be 0x1bc21a80130822)) (q (w 0x1e9c02281c906f2 0x54a021c04308d6 0x10e02180638b76 0x4c456837114d9) (w 0x1fcc3f687fb05be 0x11440185a10822 0x10e02287f10086 0x1ff43f9835913e5))) (q (q (w 0x1fb43fd880300e7 0x10e20880450086 0x1e2048c497029d 0x104416888ad07aa) (w 0x4c02287f31002 0x1e4174876080f3 0x20043e580bd0466 0x5a03cc0450fe6)) (q (w 0x27600980f50106 0x274045807f0ec1 0x104401487f300f2 0x200c4008043086a) (w 0x87c4564079808a 0x200420885a11006 0x1e402287f30026 0x1fe1d5840280f3)))) (q (q (q (w 0x27614982950861 0x133206bc2050ff9 0xc4c18e84fd0376 0x614166815701ae) (w 0x1fe43f987ed0822 0x16ec06b40e58026 0x235448b868301ca 0x1f2c3f980bd0b62)) (q (w 0x1e402284110fda 0x10c014807f0862 0x14e406440d78026 0xecc06440e5879e) (w 0x2740378431160a 0x10c3778078813b 0x6f449d820481eb 0x11c2678287031a))) (q (q (w 0xb343f6841101ca 0x39600987fd030a 0x168407283d50421 0x1fb43fe8411030a) (w 0x42614381bc81cb 0x27418e831301c9 0x10d402287f301ea 0x10c014806f00f2)) (q (w 0x67c0428176813b 0x14fc0458109059a 0xed41e78047166e 0x5da023c013031a) (w 0x2161da819f0db2 0x179404285a1070d 0x245c02383d50b16 0x1fcc3fe82050d1e))))) (q (q (q (q (w 0x11420887ed1006 0x1e42dd80d7086a 0x16cc18e84cd098e 0x27403f84310626) (w 0x4c03780430052 0xa402287f08053 0x11541a880608053 0xbec0aa80a708ae)) (q (w 0x235446486830cfa 0x10441da88010426 0x1fb43fd87f30fea 0x38a021c013017a) (w 0x1c8a023c7fb08d6 0xf541f7845501a6 0x18600987f30822 0x1ff40f0818f0599))) (q (q (w 0x1841aa8a8f045a 0x2f43f987cb0822 0x11c009855b0b6e 0x104405e80430ab6) (w 0x1fb43f880290a5e 0x12640ef4043808a 0x1be06380478ffa 0x20043f687f70822)) (q (w 0xa409487f90fe6 0x1fc2194079808a 0x1ff203cc04300f2 0x2b6426988cd0122) (w 0x1fb42088219055e 0xa402287f7085a 0x1fb40d08046810b 0xa420887f91002)))) (q (q (q (w 0x1fcc0218079010a 0x176c1834047808a 0x95c13581b30c7a 0x8b427281010616) (w 0x4b403083550192 0x156c2db87f30822 0x53c3fe40618026 0xc2c24b84af09a6)) (q (w 0x12c415583550b1a 0x10bc2168255160a 0x1fdc20880bd00c2 0x156c2db87f30f96) (w 0x10c0238303005a 0xb601480450fda 0xfda021c0130091 0x19dc05c80478686))) (q (q (w 0xd6410286830cba 0xcf2024c01305be 0x168402140618556 0x225a021c7ed02a6) (w 0x1a0c32e8677008e 0x104402187fd040a 0x4c3f987ed05be 0x16e402487fc8087)) (q (w 0xa420887f30086 0x1143fd87f10fda 0x1fc03784328087 0x10443f981290ff2) (w 0x1fb43fb80430052 0xaa2023c0451002 0x1c8c3fe823b0932 0x2bf408383d50276))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc04280170ff2 0x1044023842f085a 0x1fdc021802d0052 0x11e00980451002) (w 0x4a455d8aab0191 0x156c20887f3025a 0x10c0c285a1008a 0x4c01480470b6e)) (q (w 0x12c42af81468093 0x10bc12a842d160a 0x1243fb855b0b6e 0x11c01680450086) (w 0xa602287eb0052 0x1162016c0130781 0x4c1fc40438026 0x11e00983f6808b))) (q (q (w 0xf22024c013078d 0x4c1fe406f8026 0x1fe009833080f3 0xcba042c0130665) (w 0x4c19a40918026 0x29e0098730813b 0xb3205cc0131131 0x4c49040c78026)) (q (w 0x34e00983668193 0x2bb206bc0130699 0x4c00b40e38026 0x1c60098070802f) (w 0x8a2009c0130d69 0x140c3ec40e5804a 0x4064ab805e81eb 0x742083c3a103dd)))) (q (q (q (w 0x1f407a41098106 0x1b6005806c81eb 0x42e10380ab03f1 0xd6402189570109) (w 0x49e11d80128243 0x34a094c35b00bd 0x34e1ad805f12ae 0x98a096c1670929)) (q (w 0x68c0d280030102 0x4ee057811e8103 0xce2009c22d0025 0x96c0a6414f8b6e) (w 0x19620d806482af 0x5320b4c19d039d 0xb7c02541778116 0x12b427f852c8097))) (q (q (w 0xb1c01182ba830f 0x57c0c381d1091e 0xe6a0afc503095a 0x2c61d584010162) (w 0x61e1ab83530c91 0x102a0ceca6f0d91 0x1c20a5c4070296 0x1c6049822902ca)) (q (w 0x8c2009c0130449 0x13020d1c50d0142 0x2bc20741ab92b6 0x6ce1ac80a6835f) (w 0x3ca042c35d0109 0x143405480030142 0x2b401c40a182ce 0x168412d807b0fa2))))) (q (q (q (q (w 0x60c10180108073 0x74401780f30456 0x3c414e81ad02ca 0x22413e80ef01da) (w 0x4da017c6250a1e 0xcc14e80930006 0x1894287802f0256 0x9643fb8089023a)) (q (w 0xfbc1b48070805f 0x1141bc83cf11ae 0xd3c02f86830cee 0x29f43f8805b0256) (w 0x2414e816101de 0x1fdc3f9802f004e 0x37c287827d04b2 0xe4044811d0c4a))) (q (q (w 0x29f2004c5a100f6 0xbe287806d012e 0x2bc14882a50471 0x5d43f987410fe2) (w 0x37c12c81650266 0x37606e81ac80e3 0x74c04082f101f9 0xb6c03880dd000a)) (q (w 0x9f4044850f0c4a 0x1c428780dd056a 0x9f4044862505b6 0x247405781ac8103) (w 0x28fc1b28081003a 0xe2428781d5012e 0x22408e802f0246 0x26c200ec27d0c4a)))) (q (q (q (w 0x1c405782db054a 0x7440b381650266 0x474091802f003a 0x143c00486250712) (w 0x168403d827d0112 0x2612c87ed0072 0x26004810f0115 0x4f200ec2b3137d)) (q (w 0x91c114402f87b2 0x1c628182968073 0x256203dc55b0a81 0x141405b40818b6e) (w 0x2de0028190812f 0x3d2007c00f00d9 0x314004406d8336 0x26604c8008818b))) (q (q (w 0x2201dc95d0075 0x62400440d381a6 0x3ce134800881bb 0x2207ac5b705a5) (w 0x76c0af40cb8196 0x5e2b7801681fb 0x3f207ac24301e9 0x105c06840fd85c6)) (q (w 0xd6025803481a3 0x1d32025c0f11315 0x21cc3f9885300ca 0x1c8c11d880080cb) (w 0x57e0bd86b8826f 0xbd455481b7034d 0x8ec0534175929e 0xbd40db8aa8814f)))))) (q (q (q (q (q (w 0x62614f802c82f7 0x24720c8c1231595 0x1174233853703ca 0x48c382419b8a5e) (w 0x69e16b80da8247 0x6b602989230311 0x7d41cb801d02f9 0x5f6004814c803b)) (q (w 0x29a2013c0270115 0x22c49e41b78ab6 0x6f60db80608377 0x6dc16e820b00c1) (w 0x1862db82f506aa 0x6de3fd845f0ff1 0x1820dfc39315a5 0x924114406182f6))) (q (q (w 0x3a607480788387 0xb20bec32502f9 0x1411741c587b2 0xe5c08683d28393) (w 0xf9c1c583ce821b 0x4b6286812c8397 0x14340b381e30151 0x236c056818e839b)) (q (w 0x192056c25b0116 0x4404687fd01a2 0x9c0a081f30ff6 0x64c1308093123a) (w 0x22c004825907ea 0x143423982830b2e 0x118c3ff401182ce 0x168405682590022)))) (q (q (q (w 0x1c0f9891c8023 0x28407281a302c6 0x143400483250152 0xd7c23a812d02ce) (w 0x1960138092800f 0x2474033c20300cd 0x68c011816303a2 0x11d403280a901ca)) (q (w 0x14340b3812d06be 0xc9405680110b42 0x1940e640118012 0x1684050c009064a) (w 0x66a068c0110a5e 0x8b4173837d033a 0x16840b380650452 0x46056801101a2))) (q (q (w 0x1f9a056c1930141 0x1c12068c1390106 0x61c02e87fd0222 0x17c41508091013a) (w 0x19f40aa80eb060a 0xdec1bf86ab0cca 0x8c40c681ed0546 0x1174068803100fa)) (q (w 0x2b416f8261000e 0x143408780090ff6 0x1fa43fa878502ce 0xc603282e704b2) (w 0x1ba003c463000d 0xb8418282a10186 0x19cc33e8047008a 0x4e40cd809f0d8e))))) (q (q (q (q (w 0x1ffc05081e306fa 0x8a40198723000e 0x1fa417380310dbe 0x9640b380650f0a) (w 0x168407f810f0012 0x1e05e80110116 0x96400384170fe5 0x8ac0af8066800f)) (q (w 0x14240e981d1051e 0x1fcc20b80350ff6 0x3fc00481910e0a 0x1fac3fb87e90f0a) (w 0x3bc3c3808302ca 0x4604580ed04b2 0x5c402f4031822e 0x1fcc004841706b6))) (q (q (w 0x20c382825105ce 0x22c018805700ee 0x1c3fc8009064a 0x444a280bd04b2) (w 0x4fa008c08b017a 0xc4a2800f03ba 0x96400483250116 0x79a001c5030972)) (q (w 0x6a4162845f03ee 0x16741d38201061e 0x6c424284830b3e 0x1a743708103020a) (w 0x19ec33b85f90cc6 0x2414f81550cfe 0x59412882e700aa 0xc9404587e702a2)))) (q (q (q (w 0x9643f487850ff2 0x3e28184b90012 0x1ffc2ce81f5054d 0x197c1bc837d124a) (w 0xb9c14f809d018a 0x15c04182510f0e 0xc940458003001e 0xcfc3a080bd0ff2)) (q (w 0xb7c00883f504b2 0x1c25c846b0012 0x229c10287f28007 0xc039400f8dd2) (w 0xfd412c833f0012 0x3c00440038022 0x7fc11f400f84b2 0x33c1388499093a))) (q (q (w 0x24382812b15f2 0x9643fa878504b6 0x127408380468063 0x13340ef82db0936) (w 0x90c137828f033e 0x1c8c0fd80a71002 0x5a409281d9028e 0x19dc4b8803100ee)) (q (w 0x1a3c34186890c7e 0x13843f9820506b2 0x3c2cf859d09a6 0x1c3fc808b0012) (w 0x1fdc3f48785017a 0x441fa833f0fd6 0x96400187fb0a12 0xde422e8546801f))))))) (q (q (q (q (q (q (w 0x7f401684850ffe 0x4f4341866b1146 0xb9c11c81f1053e 0x5440b282510f0e) (w 0x7643f98147033e 0x5a41448111024a 0x1fe4004832500ee 0x932018c50904b2)) (q (w 0x249c2c782e7092e 0xd601980090b76 0x59401a80171001 0x9643fc822902a2) (w 0x1a0c45180330a96 0x1fcc095835b00be 0x242a580310e0a 0xcfc05e80070116))) (q (q (w 0xc3fd83f50022 0xc612c800f0ffa 0x4943f981290e09 0x11609b8270806b) (w 0x229c01a8a9504b2 0x167437586e90c7e 0x142400787fd0062 0x22c00480030ff6)) (q (w 0x441fa8259067e 0x1ff400d81208007 0x1fe4173829f00c6 0x96411c8009000e) (w 0x2f404580030042 0x4f4347863f008a 0x841fa833f0472 0x4405e808b0006)))) (q (q (q (w 0x3e12c87f304b2 0x1794147807d0239 0x2f401982590fd6 0x5ac08582ac8037) (w 0x84173821b07aa 0xc612c87ff0116 0x6c01880df0231 0x84173829f001e)) (q (w 0x1fe405e833f0006 0x2412c83f50022 0xe2d080070116 0x38a003c2590ffd) (w 0x1c089400f87b2 0x18fc003826c8023 0x40403f40078022 0x103c20582db0822))) (q (q (w 0x6e0ae80388023 0xc60b28167002d 0x1a01ac66313fd 0xc401403983d6) (w 0x1161c980068007 0x1a023c52f03f1 0x118c003405583e6 0x17e29f800680bb)) (q (w 0x1a032c52f0739 0x175c00340678ab6 0x1ce2f2800680df 0x1a03fc52f03c5) (w 0x2c2c0034091966e 0x28611e8006813f 0x1a053c94f000d 0xb2c00340bd94be))))) (q (q (q (q (w 0x316297824e8187 0x5ca071c199000d 0x45400340eb8a5e 0x3fe1a5800681db) (w 0xe3a080c12f000d 0x14bc0bc41038a5e 0xa60148006820b 0x1a083c791000d)) (q (w 0x14bc05f40418082 0x1ee03d8006817f 0x1a040c081000d 0x5ec0034097812e) (w 0x44e0de80068217 0x1a08ac175000d 0x434003401d803a 0x2b629780ac821b))) (q (q (w 0x1a08bc52f0391 0x72c003406180c2 0x4b613080068253 0x5da003c1bf000d) (w 0x36c0bf802b024a 0x884055800501b2 0xac05581a68057 0x9240a78595008e)) (q (w 0x4ec115402b8b6e 0x2ae3d98914808f 0x2e206cc0ef1289 0x1a04414842106b6) (w 0x5442387870f1e 0x224041807d0372 0x251c4a28132802b 0x14340c040b981c2)))) (q (q (q (w 0x96400187f081b7 0x3be1ac88d28007 0xd640da83a10311 0x22405441258cd6) (w 0x1e1a044c50d01b6 0x1dfa054c0f701f2 0x9643fb40db80fe 0x19401440f7829a)) (q (w 0x19607b88d68053 0x247a097c0f71479 0x3dc582413381ee 0x4ee07b826e8273) (w 0x38a09fc0f70581 0x3dc00640e381ee 0x44e07b8112801b 0x6aa07bc0f70229))) (q (q (w 0x9ec13b80c7032e 0x2012063c7e904b2 0x9dc074411582fa 0x9d40e240e984f2) (w 0x2404074415584f2 0xd444b40e9901a 0x1fa412c827704ea 0x57e40e8811022a)) (q (w 0x2574037812f14f9 0x1140af850105e6 0x1a415f87b080df 0xf4043870705aa) (w 0x22c13b827501be 0x38c408876302be 0xf603788050186 0x104401d81310295)))))) (q (q (q (q (q (w 0x11400580ff007a 0x208c09387248017 0x2f4176813900ca 0xee083808b04e6) (w 0xc5c383800d0135 0x284450801f0622 0xf4c40282fd0072 0x2f4523846b07aa)) (q (w 0x2c408800713de 0x41c0af808b0ec6 0xec022840b01be 0x7408680b6800f) (w 0x1f3401d80070c66 0x1fa2003c00b02ae 0x204404883d501ce 0x10a407d401d8822))) (q (q (w 0x2c02280e3027e 0x1e003801d000e 0x6840998051038d 0x209c1a7809b0b72) (w 0x4ac06488d3001a 0x8b4013820301aa 0x1d0c402822b023a 0x9400f802301ca)) (q (w 0x3c41ea82b50592 0x38c05e83d302c2 0x9dc13a8045000e 0x20440ab87cd04e6) (w 0xc40f4400782be 0x10400a8823023e 0x54c05a85030b76 0x55c3e68811018e)))) (q (q (q (w 0x1dfa005c81902be 0x27c06c80f101c2 0x1f3413980c70016 0x1d0a005c81902ae) (w 0x232c392804b001e 0x18fc34187e904b2 0x209c0aa86750cd6 0x2c37781a11046)) (q (w 0x57c00388091022 0x554491802e8017 0x54c0638818801b 0x208c007c5bb0dde) (w 0x20440058411001a 0x2e003880902be 0x6ea006c00f02bd 0x1c40481550ce6))) (q (q (w 0x208a003c8110016 0x3a4003c007001a 0x19fa005c7e904b2 0x47c06f80791216) (w 0x20343f4827904ee 0x1e0058763000e 0x15c04e82590069 0x9dc13a8115000e)) (q (w 0x9643f440078fd2 0x9e413d815a8017 0x4c00581e5000e 0x1e0ab87cd0016) (w 0x2e2d981590919 0x1ea006c2590ff9 0x1fca007c10b0162 0x84173825901e6))))) (q (q (q (q (w 0x22c12d82590f96 0x4c11c87f28027 0x9643e5808b0042 0x32a009c03304b6) (w 0x1fc40b783b902a2 0x3c0548787018a 0x11ac02b808300fa 0x61408e80df0ff6)) (q (w 0x11ec2db85a10232 0x1f2c01082e7053e 0x24045825b04b2 0x2d43fe40138026) (w 0x4e12c85a10026 0x32a00ac2c30b41 0x8a43f8815106fa 0x11ac147800f01f2))) (q (q (w 0x61413f80df0ff6 0x1fe414f80130232 0x16840048147002a 0x22c01082e70fd6) (w 0x16dc12d82590f96 0x4e08e808a801f 0x524121813b012a 0x22c3f585a1001e)) (q (w 0x3e12d82590f96 0x22c08c804f0151 0x1fca00ec5a104b2 0x1e1c057891d002e) (w 0x464009808300fa 0x22c12d87cb0b42 0x92a009c2591002 0x8ac00bc0330406)))) (q (q (q (w 0xc0078012803f 0x48c02d400f803a 0x1fcc021813d06b6 0xfd40e0866b0d06) (w 0x1fe4007808b0012 0x1bbc0db401384b2 0x54401884851002 0xd6c38280770222)) (q (w 0x19ac34e86830086 0x96c3e580090ce2 0x140c04582590ff2 0x59405440218b42) (w 0x22c03b81110706 0x140c12d82590f96 0x2ad409540238b42 0x47c00080f10bd6))) (q (q (w 0x26402c80570032 0x1241c080230e0a 0x96c3f98021005a 0x1fe414f8785021e) (w 0x1c045800904b2 0x2be2010c2590fe2 0x4dc24c857d1186 0x8e00482591002)) (q (w 0x33404780cf0255 0x178c2f580f100d6 0xdc2e38001023e 0x3bc1c080570032) (w 0x1fcc0d6812101e6 0x4c3f88021001a 0x43c12e8009053e 0x3c3c2825b0116)))))))) (q (q (q (q (q (q (w 0x600382590ff2 0x2ac08280f90171 0x45c07581f10452 0x2419282a5004e) (w 0x96c12c87cb0116 0x9641b6400f8b42 0xab405980108027 0x1e1c3f9823906b6)) (q (w 0x47c4a2870500ae 0x2408b80a90706 0x3c17380010b42 0x22c12d82590f96) (w 0x92401582288023 0xc3f98239055a 0x41ea80130022 0x96c3e5800f05ce))) (q (q (w 0x77c006400184b2 0x18424b808d0822 0x16dc040814f0226 0x4b43f585a10012) (w 0x96c12c87cb0116 0x196c56b82e4801f 0x24942e88285083a 0x29400c8125036a)) (q (w 0x3743418685006e 0x4840d6805301de 0x1c004829f06b2 0x200c3c282e70472) (w 0x1e00183f504b2 0x1e00380630ff9 0x16840078003017a 0x96c12c87cb0386)))) (q (q (q (w 0x96400385a0801f 0x462db8142800f 0x1b5c03d819503a5 0x6b40a3805706f2) (w 0x4400680f50242 0xa7c00385b700ce 0x70c2d0800905ce 0x3c1ea825b0f96)) (q (w 0x9643fc80010fe6 0x3c0138228801f 0x3e12d82590f96 0x17c01480f70005) (w 0x2ac03a805501fe 0xa9401380730252 0x40458009064a 0x4612d82590f96))) (q (q (w 0x3b400180a9023d 0x89402a814700da 0x1cc147807d02ca 0x9643e580010fd6) (w 0x4e04585a104b6 0x29c2db818508d5 0x4c0198221000e 0x168400781650022)) (q (w 0x96c3e580010ff2 0x1682000c2590fe6 0x1fcc12d87cb0062 0x1e12c80011002) (w 0x4003801f0451 0x612d82590f96 0x9643e581670015 0x46a003c5a104b6))))) (q (q (q (q (w 0x1c02e80d100fa 0x22c096850d0b6a 0x1f2c00085a102ce 0xa003c25b04b2) (w 0x1e0008007002a 0x1fcc20882db01a5 0x304207870500ae 0x2a40818383008e)) (q (w 0x5436f80030f0e 0x22c003807f015a 0x9643e5800102ce 0x2472003c5a104b6) (w 0x40b38229002e 0x168412d82590f96 0x5040494001800e 0x168412d87cb0a1a))) (q (q (w 0x1fc2003c2590002 0xdf406d891d035e 0x2ec02e82e7098a 0x1b7c1148163004e) (w 0x5743f5808b000e 0x1f2c2d0850d0002 0x2003c25b04b2 0x168412d87cb0036)) (q (w 0xadc000400b84b2 0x9642d0825b0f96 0x460d987f2801f 0x1fc400e8021001a) (w 0x20043fc800906fa 0x9140b68723045a 0x964000825b0f96 0x4e007802705ce)))) (q (q (q (w 0x1c8c40080110011 0x42409a401184b2 0x22c02680710a06 0x1f2c000815d0fd6) (w 0x562d0825b04b2 0x4b400a80110019 0x8b412281830026 0x1c3fc800b001e)) (q (w 0x9643e5800102ba 0x1fe2003c5a104b6 0x8b42d0850d0022 0x96c3e58247048a) (w 0x35a005c2590002 0x62c116812d012e 0x9c123824502da 0x744041803f0282))) (q (q (w 0x5740c1800d0016 0x96c12c87cb0002 0x212008c5a10116 0x66c14c86c50cc6) (w 0x8c3fc8089017e 0x20c03b80110e0a 0x5b400581d100ae 0x91401381830316)) (q (w 0x5740458009048e 0x1f2c00685a10002 0x2e007825b04b2 0x3f40104007800e) (w 0x103c20584c50202 0xc1fa801d0152 0x9c051816d05ce 0x140078247048a)))))) (q (w 0x1c40ed8015034a 0x241928007009a 0x96c12c87cb0116 0xe00081450b42) (w 0x76c00a80b30455 0x9643e5800102ba 0x2c00185a104b6 0xa6800306f2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h24 h30 h32 h55 h59 h61 h64 h75 h93 h95 h111 h112 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4063 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1308 18),Z2309,Z3467⟩,⟨⟨Z342,Z4155,Z342,Z342⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R Z693 u16 16),Z1904,(R u127 Z2840 127),Z3900⟩,⟨(R u82 Z1000 82),Z2080,Z3109,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1369,Z2345,Z3575⟩,⟨(R u1 Z414 1),Z1764,Z2656,Z3799⟩,⟨Z804,(R u98 Z1950 98),Z2902,Z3923⟩,⟨(R Z1070 u93 93),(R u34 Z2125 34),Z3214,Z4007⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4115 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1423,(R u63 Z2392 63),Z3620⟩,⟨Z518,Z1799,(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u82 Z901 82),Z2000,(R (R Z2959 u123 123) u125 125),(R Z3945 u93 93)⟩,⟨(R Z1155 u55 55),(R Z2191 u59 59),Z3318,Z4029⟩⟩,⟨⟨⟨Z309,Z4131,Z309,Z309⟩,(R u63 Z1566 63),Z2513,Z3683⟩,⟨Z621,Z1867,Z2768,Z3873⟩,⟨Z951,Z2027,Z2997,(R Z3965 u93 93)⟩,⟨Z1227,Z2235,Z3375,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3495⟩,⟨⟨Z346,Z4159,Z346,Z346⟩,(R u98 Z1732 98),Z2636,Z3761⟩,⟨Z701,(R u34 Z1917 34),(R u127 Z2847 127),Z3905⟩,⟨(R u82 Z1010 82),Z2091,Z3115,Z3991⟩⟩,⟨⟨⟨Z174,Z4102,Z174,Z174⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2364,Z3591⟩,⟨(R u1 Z426 1),Z1777,Z2678,Z3806⟩,⟨(R (R Z826 u96 96) u112 112),Z1969,Z2908,Z3928⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),(R Z3225 u125 125),Z4014⟩⟩,⟨⟨⟨Z244,Z4119,Z244,Z244⟩,Z1430,(R u63 Z2399 63),Z3641⟩,⟨Z528,(R u98 Z1827 98),(R Z2748 u125 125),Z3841⟩,⟨(R u82 Z910 82),(R Z2008 u111 111),(R (R Z2964 u123 123) u125 125),Z3950⟩,⟨Z1174,(R Z2196 u59 59),Z3323,Z4033⟩⟩,⟨⟨⟨Z320,(R Z4135 u112 112),Z320,Z320⟩,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z2539,Z3706⟩,⟨Z634,Z1881,Z2783,Z3878⟩,⟨Z962,Z2040,Z3015,Z3970⟩,⟨Z1242,Z2253,Z3399,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1332 82),Z2329,Z3536⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4163,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u98 Z1739 98),(R Z2644 u123 123),Z3765⟩,⟨(R Z747 u16 16),(R u98 Z1932 98),Z2859,Z3912⟩,⟨Z1027,Z2097,(R Z3120 u123 123),Z3995⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,(R u32 Z1400 32),(R Z2376 u112 112),Z3596⟩,⟨(R u65 Z450 65),Z1781,Z2693,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61),Z3934⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4020⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,(R (R Z1471 u30 30) u61 61),Z2440,Z3649⟩,⟨Z568,(R u98 Z1837 98),(R Z2752 u125 125),Z3859⟩,⟨Z917,Z2013,Z2969,Z3956⟩,⟨(R Z1180 u95 95),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3327,Z4038⟩⟩,⟨⟨⟨Z330,(R Z4139 u112 112),Z330,Z330⟩,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨Z648,Z1892,Z2793,Z3882⟩,⟨Z966,Z2047,Z3085,Z3974⟩,⟨Z1264,(R Z2270 u112 112),Z3449,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1363 u59 59),Z2333,Z3542⟩,⟨Z401,Z1746,Z2652,Z3786⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u98 Z1942 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3917⟩,⟨Z1039,Z2109,(R (R Z3198 u61 61) u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1412 32),(R Z2381 u112 112),Z3616⟩,⟨Z471,Z1792,Z2700,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z1990,Z2946,Z3940⟩,⟨Z1129,Z2174,(R u127 Z3292 127),Z4024⟩⟩,⟨⟨⟨Z304,Z4127,Z304,Z304⟩,(R u63 (R u32 Z1557 32) 63),(R (R Z2460 u16 16) u64 64),Z3665⟩,⟨(R Z614 u75 75),Z1850,Z2757,Z3863⟩,⟨Z936,Z2019,Z2990,Z3961⟩,⟨Z1214,Z2229,Z3335,Z4042⟩⟩,⟨⟨⟨Z335,Z4144,Z335,Z335⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3735⟩,⟨Z659,Z1899,Z2804,Z3886⟩,⟨(R u18 Z986 18),Z2064,(R (R Z3093 u59 59) u64 64),Z3978⟩,⟨(R Z1286 u93 93),(R Z2299 u61 61),Z3458,(R Z4059 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4064 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1316 82),Z2311,Z3488⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R (R Z694 u16 16) u30 30),Z1905,(R u127 Z2841 127),Z3901⟩,⟨(R u82 Z1007 82),Z2086,Z3111,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1389 u95 95) u123 123),Z2361,Z3577⟩,⟨(R u1 Z420 1),Z1765,Z2664,Z3801⟩,⟨Z805,Z1955,Z2905,(R Z3924 u93 93)⟩,⟨(R Z1071 u93 93),(R u34 Z2131 34),Z3215,Z4008⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1424,(R u63 Z2394 63),Z3632⟩,⟨Z521,(R u34 Z1810 34),Z2736,Z3837⟩,⟨(R u82 Z903 82),Z2003,(R (R Z2960 u123 123) u125 125),Z3947⟩,⟨Z1156,(R Z2193 u59 59),Z3319,Z4030⟩⟩,⟨⟨⟨Z310,Z4132,Z310,Z310⟩,(R u63 Z1568 63),Z2525,Z3684⟩,⟨Z628,Z1874,Z2778,Z3874⟩,⟨Z952,Z2028,Z2998,Z3967⟩,⟨(R Z1234 u96 96),Z2240,Z3385,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨⟨Z347,Z4160,Z347,Z347⟩,(R u98 Z1735 98),(R Z2641 u123 123),Z3762⟩,⟨Z712,(R u34 Z1918 34),(R u127 Z2849 127),Z3906⟩,⟨(R u82 Z1011 82),Z2093,Z3116,Z3992⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4103,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2365,Z3593⟩,⟨(R u65 Z440 65),Z1778,Z2679,Z3808⟩,⟨(R (R Z829 u96 96) u112 112),Z1973,Z2909,Z3929⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),(R Z3226 u125 125),Z4016⟩⟩,⟨⟨⟨Z247,Z4120,Z247,Z247⟩,(R Z1446 u96 96),(R u63 Z2401 63),Z3642⟩,⟨Z531,(R u98 Z1828 98),Z2749,Z3848⟩,⟨(R u82 Z912 82),(R Z2009 u111 111),Z2965,Z3951⟩,⟨(R Z1176 u95 95),Z2198,Z3324,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z321,(R Z4136 u112 112),Z321,Z321⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨Z639,Z1882,Z2787,Z3879⟩,⟨Z963,Z2041,Z3016,Z3971⟩,⟨Z1245,Z2257,Z3427,(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1341,Z2330,Z3538⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4164,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u98 Z1740 98),(R Z2645 u123 123),Z3767⟩,⟨(R Z748 u16 16),(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64),Z3913⟩,⟨Z1032,Z2102,(R Z3121 u123 123),Z3996⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4108,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1401 32),(R Z2377 u112 112),Z3613⟩,⟨(R u65 Z452 65),Z1789,Z2696,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61),Z3935⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),(R u127 Z3250 127),Z4021⟩⟩,⟨⟨⟨Z289,(R Z4124 u112 112),Z289,Z289⟩,(R Z1473 u61 61),(R Z2456 u64 64),Z3651⟩,⟨Z607,(R u98 Z1839 98),Z2753,Z3860⟩,⟨Z922,Z2014,Z2971,Z3957⟩,⟨(R Z1181 u95 95),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3328,Z4039⟩⟩,⟨⟨⟨Z331,(R Z4140 u112 112),Z331,Z331⟩,Z1659,(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨Z651,Z1893,Z2794,Z3883⟩,⟨Z967,(R Z2059 u112 112),Z3087,Z3975⟩,⟨Z1265,(R Z2275 u112 112),Z3451,(R (R Z4056 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1364 u59 59),Z2339,Z3543⟩,⟨Z402,Z1752,Z2653,Z3787⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1943 98),Z2896,Z3919⟩,⟨Z1052,Z2112,(R (R (R Z3199 u30 30) u61 61) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1413 32),(R u63 Z2385 63),Z3617⟩,⟨Z478,Z1794,Z2707,Z3831⟩,⟨(R u18 Z890 18),Z1991,Z2947,Z3942⟩,⟨(R (R Z1151 u24 24) u55 55),Z2175,(R u127 Z3295 127),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z306,Z4128,Z306,Z306⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2461 u16 16) u64 64),Z3670⟩,⟨(R Z615 u75 75),Z1852,Z2761,Z3864⟩,⟨Z938,Z2020,Z2992,Z3962⟩,⟨Z1215,Z2230,Z3337,Z4043⟩⟩,⟨⟨⟨Z336,Z4146,Z336,Z336⟩,(R u34 (R u1 Z1669 1) 34),Z2594,Z3738⟩,⟨(R Z665 u93 93),Z1900,Z2805,Z3896⟩,⟨(R u82 Z997 82),Z2065,(R (R Z3094 u59 59) u64 64),Z3979⟩,⟨Z1288,(R Z2300 u61 61),Z3460,(R Z4060 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1319 82),Z2320,Z3489⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1911 34),(R u127 Z2843 127),(R Z3902 u93 93)⟩,⟨(R u82 Z1008 82),Z2088,Z3113,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2362,Z3582⟩,⟨(R u1 Z421 1),Z1768,Z2665,Z3803⟩,⟨Z808,Z1958,Z2906,Z3926⟩,⟨(R Z1074 u93 93),(R u34 Z2134 34),Z3216,Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4117,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1428,(R u63 Z2396 63),Z3633⟩,⟨Z522,(R u34 Z1811 34),Z2745,Z3839⟩,⟨(R u82 Z906 82),(R Z2005 u111 111),(R (R Z2961 u123 123) u125 125),Z3948⟩,⟨Z1167,(R Z2194 u59 59),Z3320,Z4031⟩⟩,⟨⟨⟨Z314,(R Z4133 u112 112),Z314,Z314⟩,(R u63 Z1569 63),Z2537,Z3686⟩,⟨Z631,Z1877,Z2781,Z3875⟩,⟨Z960,Z2030,Z3003,Z3968⟩,⟨Z1235,Z2242,Z3395,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨⟨Z349,Z4161,Z349,Z349⟩,(R u98 Z1736 98),(R Z2642 u123 123),Z3763⟩,⟨Z723,(R u34 Z1922 34),(R u127 Z2850 127),Z3907⟩,⟨Z1023,Z2094,(R Z3118 u123 123),Z3993⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1394,Z2374,Z3594⟩,⟨(R u65 Z441 65),Z1779,Z2680,Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),Z1976,Z2910,Z3930⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),(R Z3227 u125 125),Z4017⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4121,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1469 u30 30) u61 61),(R u63 Z2402 63),Z3644⟩,⟨Z533,(R u98 Z1829 98),(R Z2750 u125 125),Z3854⟩,⟨(R u82 Z914 82),(R Z2010 u111 111),Z2966,(R Z3952 u112 112)⟩,⟨(R Z1177 u95 95),(R (R Z2217 u111 111) u123 123),Z3325,Z4036⟩⟩,⟨⟨⟨Z328,(R Z4137 u112 112),Z328,Z328⟩,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨Z645,Z1886,Z2788,Z3880⟩,⟨Z964,Z2043,Z3017,(R Z3972 u112 112)⟩,⟨Z1247,Z2258,Z3445,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4090,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1349,Z2331,Z3539⟩,⟨⟨Z397,Z4166,Z397,Z397⟩,(R u98 Z1742 98),(R Z2646 u123 123),Z3774⟩,⟨(R Z749 u16 16),(R u98 Z1937 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3914⟩,⟨Z1037,Z2103,(R Z3122 u123 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1404,(R Z2378 u112 112),Z3614⟩,⟨(R Z455 u75 75),Z1790,Z2697,Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z3936⟩,⟨(R u82 Z1115 82),Z2170,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4022⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4125,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1546,(R (R Z2458 u16 16) u64 64),Z3661⟩,⟨Z610,(R u98 Z1840 98),Z2755,Z3861⟩,⟨Z924,Z2016,Z2972,Z3959⟩,⟨Z1211,Z2223,Z3331,Z4040⟩⟩,⟨⟨⟨Z333,Z4142,Z333,Z333⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3724⟩,⟨Z653,Z1894,Z2799,Z3884⟩,⟨Z969,(R Z2062 u112 112),Z3091,Z3976⟩,⟨Z1277,Z2276,Z3452,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1366 u59 59),Z2341,Z3572⟩,⟨Z403,Z1754,Z2654,Z3789⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u98 Z1948 98),Z2899,Z3921⟩,⟨Z1053,Z2115,(R (R (R Z3200 u30 30) u61 61) u64 64),Z4004⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4113,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1414,(R u63 Z2388 63),Z3618⟩,⟨Z486,Z1795,(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨(R u18 Z891 18),Z1996,Z2948,Z3943⟩,⟨(R (R Z1153 u24 24) u55 55),Z2177,(R (R Z3316 u96 96) u112 112),Z4027⟩⟩,⟨⟨⟨Z307,Z4129,Z307,Z307⟩,(R u63 (R u32 Z1562 32) 63),Z2488,Z3680⟩,⟨(R Z616 u75 75),Z1854,Z2762,Z3866⟩,⟨Z948,Z2021,Z2994,Z3963⟩,⟨Z1218,Z2231,Z3339,Z4044⟩⟩,⟨⟨⟨Z340,Z4153,Z340,Z340⟩,(R u98 (R u65 Z1689 65) 98),Z2598,Z3739⟩,⟨(R Z669 u93 93),Z1901,(R u127 Z2834 127),Z3897⟩,⟨(R u82 Z998 82),Z2076,(R (R Z3096 u59 59) u64 64),Z3980⟩,⟨(R u18 Z1297 18),(R Z2302 u61 61),Z3464,(R Z4061 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨⟨Z345,Z4158,Z345,Z345⟩,(R u34 (R Z1729 u2 2) 34),Z2630,Z3760⟩,⟨Z699,(R u34 Z1916 34),(R u127 Z2846 127),Z3904⟩,⟨(R u82 Z1009 82),Z2089,Z3114,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4101,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1391 u75 75) u123 123),Z2363,Z3589⟩,⟨(R u1 Z424 1),Z1769,Z2671,Z3805⟩,⟨Z814,Z1960,Z2907,Z3927⟩,⟨Z1076,(R u34 Z2137 34),(R Z3224 u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1429,(R u63 Z2398 63),Z3639⟩,⟨Z525,(R u98 Z1826 98),(R Z2747 u125 125),Z3840⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),(R Z2962 u123 123),Z3949⟩,⟨Z1168,(R Z2195 u59 59),Z3321,Z4032⟩⟩,⟨⟨⟨Z317,(R Z4134 u112 112),Z317,Z317⟩,(R u63 Z1573 63),Z2538,Z3697⟩,⟨Z633,Z1880,Z2782,Z3877⟩,⟨Z961,Z2031,Z3004,Z3969⟩,⟨Z1236,Z2252,Z3397,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,(R u98 Z1737 98),Z2643,Z3764⟩,⟨Z724,(R u34 Z1924 34),(R u127 Z2852 127),(R Z3909 u112 112)⟩,⟨Z1025,Z2096,(R Z3119 u123 123),Z3994⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4105 u112 112),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1399 32),Z2375,Z3595⟩,⟨(R u65 Z449 65),Z1780,Z2690,Z3810⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z2912,(R Z3931 u112 112)⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),(R u63 Z3246 63),(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z277,Z4122,Z277,Z277⟩,(R (R Z1470 u30 30) u61 61),Z2436,Z3647⟩,⟨Z565,(R u98 Z1836 98),(R Z2751 u125 125),Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z2968,Z3955⟩,⟨(R Z1179 u95 95),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3326,Z4037⟩⟩,⟨⟨⟨Z329,(R Z4138 u112 112),Z329,Z329⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨Z646,Z1887,Z2789,Z3881⟩,⟨Z965,Z2044,Z3071,Z3973⟩,⟨Z1248,Z2259,Z3446,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1355,Z2332,Z3540⟩,⟨Z399,(R u98 (R Z1745 u66 66) 98),Z2647,Z3784⟩,⟨Z752,(R u98 Z1938 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3915⟩,⟨Z1038,Z2106,Z3177,Z3998⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1407 32),(R Z2379 u112 112),Z3615⟩,⟨Z460,Z1791,Z2699,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1985,(R (R Z2938 u59 59) u61 61),Z3938⟩,⟨(R u82 Z1120 82),Z2172,(R u127 Z3291 127),Z4023⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,(R (R Z1547 u93 93) u96 96),(R (R Z2459 u16 16) u64 64),Z3663⟩,⟨Z611,(R u98 Z1841 98),Z2756,Z3862⟩,⟨Z935,Z2017,Z2989,Z3960⟩,⟨Z1212,Z2226,Z3333,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z334,Z4143,Z334,Z334⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3733⟩,⟨Z657,Z1898,Z2802,Z3885⟩,⟨(R u18 Z985 18),(R Z2063 u112 112),(R (R Z3092 u59 59) u64 64),Z3977⟩,⟨(R Z1282 u93 93),(R Z2297 u61 61),Z3456,(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1367 u59 59),Z2342,Z3574⟩,⟨Z406,Z1763,Z2655,Z3792⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u98 Z1949 98),Z2900,Z3922⟩,⟨Z1065,Z2117,(R (R (R Z3201 u30 30) u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1418,(R u63 Z2390 63),Z3619⟩,⟨(R Z510 u66 66),Z1796,(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z1997,Z2958,Z3944⟩,⟨(R (R Z1154 u24 24) u55 55),Z2185,Z3317,Z4028⟩⟩,⟨⟨⟨Z308,Z4130,Z308,Z308⟩,(R u63 (R u32 Z1563 32) 63),Z2499,Z3682⟩,⟨Z618,Z1866,Z2767,Z3868⟩,⟨Z950,Z2025,Z2995,Z3964⟩,⟨Z1224,Z2233,Z3341,Z4045⟩⟩,⟨⟨⟨Z341,Z4154,Z341,Z341⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z671,Z1903,(R u127 Z2837 127),Z3899⟩,⟨(R u82 Z999 82),Z2077,(R Z3097 u64 64),Z3982⟩,⟨(R u18 Z1303 18),Z2307,Z3465,(R Z4062 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
