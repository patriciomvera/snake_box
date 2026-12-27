import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793625) (lf 113812943986823) (lf 128108608643239)) (node (node (lf 25840603766799) (lf 126454441230366) (lf 25840603766799) (lf 25840603766799)) (lf 3288670217) (lf 5436465227) (lf 135806129692899)) (node (node (lf 954862087250813074) (lf 15369453626) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619602099) (lf 7852433429) (lf 2023647)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 1558295504352788506) (lf 3178821))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 106113677910173) (lf 7047094345) (lf 16712016073)) (node (node (lf 927828394254614662) (lf 14362632278) (lf 927828394254614662) (lf 927828394254614662)) (lf 58827831894059) (lf 8191291231262545068174) (lf 13724904574675183108148)) (node (node (lf 118207768879251) (lf 13825065027) (lf 118207768879251) (lf 118207768879251)) (lf 4094107701) (lf 1540278906820018198) (lf 3244303)) (node (lf 120409073868947) (lf 33539064487979) (lf 53332555816989) (lf 3424599))) (node (node (node (lf 92919001391241) (lf 133051108442136) (lf 92919001391241) (lf 92919001391241)) (lf 417827) (lf 58829979623499) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 12885426222) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906250925) (lf 14027399313) (lf 16577880295)) (node (node (lf 7896026205551489900690) (lf 136353267253326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1396146674501730326) (lf 1777753) (lf 3490079)) (node (lf 121506572230797) (lf 35738221912093) (lf 14967038159) (lf 3162467))) (node (node (node (lf 13624369291) (lf 128653330300956) (lf 13624369291) (lf 13624369291)) (lf 1876141) (lf 5436448843) (lf 1648375744579616814)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 133605361377491) (lf 136905775456473)) (node (node (lf 101715094446217) (lf 827488) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 119311441666201) (lf 3506487)) (node (lf 122606352326799) (lf 811075) (lf 827491) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 18143888220177) (lf 127008023109831) (lf 1108013067185963206)) (node (node (lf 25840603750407) (lf 376867) (lf 25840603750407) (lf 25840603750407)) (lf 7046766601) (lf 5302214671) (lf 134706483716275)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 133602810945683) (lf 14295916693) (lf 3195139)) (node (lf 102815008792731) (lf 106115288703129) (lf 121510733439179) (lf 3293509))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 82208726765350394861289480) (lf 1335392) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 129205167022219) (lf 999912930287337614) (lf 136905641320629)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 12416622771) (lf 122610110881991) (lf 3277077)) (node (lf 8043618171440365453450) (lf 1414162721943142426) (lf 12839366271999003951132) (lf 3391835))) (node (node (node (lf 900812294652559497) (lf 10940022812) (lf 900812294652559497) (lf 900812294652559497)) (lf 1466531) (lf 129206509478091) (lf 15906726061)) (node (node (lf 1543675923) (lf 14630469678) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 63227757764691) (lf 16577781943)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 135802102669491) (lf 53332287348809) (lf 3260709)) (node (lf 990879889489084564) (lf 1441187618913452064) (lf 53332287299617) (lf 3178857))) (node (node (node (lf 86321394720907) (lf 10940039198) (lf 86321394720907) (lf 86321394720907)) (lf 30239724199943) (lf 6241755149) (lf 15638077617)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 11879686289) (lf 981902380739747986) (lf 136904835801273)) (node (node (lf 7969822190145161576596) (lf 16241279072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 1117012018962530504) (lf 3391803)) (node (lf 8191075032088930599054) (lf 1679561) (lf 1908965) (lf 3424633)))) (node (node (node (node (lf 1006706695) (lf 119856431841296) (lf 1006706695) (lf 1006706695)) (lf 53328528777233) (lf 963883583378350214) (lf 1108012517094375590)) (node (node (lf 113809185431691) (lf 12482723875) (lf 113809185431691) (lf 113809185431691)) (lf 15637749927) (lf 114912858300559) (lf 1108019665061036242)) (node (node (lf 47830836371475) (lf 119859653066816) (lf 47830836371475) (lf 47830836371475)) (lf 133603213598867) (lf 16443482325) (lf 3326211)) (node (lf 102814874558603) (lf 136902151184553) (lf 999920078253867210) (lf 3342663))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 725166411895472272) (lf 14564335817) (lf 130307900334283)) (node (node (lf 114908697059469) (lf 15704342563) (lf 114908697059469) (lf 114908697059469)) (lf 1417261) (lf 53331750363153) (lf 16712114357)) (node (node (lf 118208171532435) (lf 117661569302606) (lf 118208171532435) (lf 118208171532435)) (lf 16443187381) (lf 135804116164759) (lf 3522841)) (node (lf 51131384569883) (lf 12550750362) (lf 121510733389981) (lf 3244381))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 10773348927599370633250) (lf 129207314800843) (lf 15906480301)) (node (node (lf 3422773267) (lf 15435874350) (lf 3422773267) (lf 3422773267)) (lf 3154468903) (lf 63227757748243) (lf 66528305946681)) (node (node (lf 84628054252200188107194376) (lf 136353804124246) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107986675685277862) (lf 48934106505241) (lf 3457327)) (node (lf 1302559) (lf 106115221553312) (lf 1585320401323032608) (lf 3211631))) (node (node (node (lf 112710479126669) (lf 105563719991326) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 13758980237) (lf 15570960560)) (node (node (lf 86321931657363) (lf 136351656640566) (lf 86321931657363) (lf 86321931657363)) (lf 12953460881) (lf 1744981) (lf 1121531562716496056)) (node (node (lf 1269787) (lf 15704342629) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 1117012018828214424) (lf 3277117)) (node (lf 999886538786652302) (lf 1876173) (lf 7047274595) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 128652524994576) (lf 4764852231) (lf 4764852231)) (lf 53330676293657) (lf 5436416071) (lf 15638257865)) (node (node (lf 113810124955787) (lf 1335363) (lf 113810124955787) (lf 113810124955787)) (lf 15637881001) (lf 113813078204559) (lf 1108019114164240562)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 1540279456911474758) (lf 3514795)) (node (lf 120407194820755) (lf 9150449853405433594024) (lf 999919527894007962) (lf 3277139))) (node (node (node (lf 9740205152083657170950) (lf 10201374744) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 864779649611399312) (lf 14564270217) (lf 129758144512202)) (node (node (lf 114910844690577) (lf 16643981347) (lf 114910844690577) (lf 114910844690577)) (lf 4094009357) (lf 14027448521) (lf 16712130803)) (node (node (lf 118209782210711) (lf 15369617486) (lf 118209782210711) (lf 118209782210711)) (lf 31339772796967) (lf 9076798002144061571222) (lf 3359007)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 995415378645057692) (lf 3440993))) (node (node (node (lf 10403045515) (lf 119857237147676) (lf 10403045515) (lf 10403045515)) (lf 1417385) (lf 981897982156300426) (lf 876591)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 118211795902611) (lf 1693419987324829752)) (node (node (lf 88520954929289) (lf 126458467762266) (lf 88520954929289) (lf 88520954929289)) (lf 1515577) (lf 66526963769369) (lf 3309875)) (node (lf 1288046537603203086) (lf 106115221553312) (lf 133606435250403) (lf 3391859))) (node (node (node (lf 1171471) (lf 119857371365406) (lf 1171471) (lf 1171471)) (lf 1035927981128999074) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 63225878470707) (lf 6241853525) (lf 1999084)) (node (node (lf 32437673615379) (lf 16643981413) (lf 32437673615379) (lf 32437673615379)) (lf 101717107974297) (lf 1558296054712647754) (lf 3440961)) (node (lf 35736342749213) (lf 56630687948871) (lf 6913024039) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 9664053264) (lf 1138823) (lf 1138823)) (lf 35736342749201) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 43432789811215) (lf 128653464518686) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 5436465223) (lf 135806129692883)) (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945179827) (lf 14564368595) (lf 2015454)) (node (node (lf 85232590957988797898440714) (lf 133056611369066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101717107875993) (lf 122610379350227) (lf 3195205))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 5436416009) (lf 16712016041)) (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (lf 102815948431499) (lf 936862535504150670) (lf 13724918087123332661300)) (node (node (lf 87421443301511) (lf 14362001475) (lf 87421443301511) (lf 87421443301511)) (lf 7852204085) (lf 122610110882003) (lf 3457297)) (node (lf 120409073868939) (lf 33539064487963) (lf 53332555767837) (lf 3490135))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 811043) (lf 58829979607051) (lf 15906726093)) (node (node (lf 7674638256168252850312) (lf 548910) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 941365585509941392) (lf 16577880279)) (node (node (lf 7896026202252887867526) (lf 119861129461846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146124410372118) (lf 53332287348821) (lf 3522847)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 14967038111) (lf 3195235))) (node (node (node (lf 13624500363) (lf 133051376877596) (lf 13624500363) (lf 13624500363)) (lf 1876149) (lf 6241755211) (lf 15906709713)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 119307280490633) (lf 1876064) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 136903762043033) (lf 3522871)) (node (lf 87421577519247) (lf 630857) (lf 860261) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 35736342732825) (lf 118211393151111) (lf 1108013067185963174)) (node (node (lf 43433863667727) (lf 1335342) (lf 43433863667727) (lf 43433863667727)) (lf 11879653543) (lf 5302181903) (lf 134706483585203)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 102816619585683) (lf 14832836821) (lf 3227907)) (node (lf 120407194837147) (lf 136902151184565) (lf 121510733439131) (lf 3342661))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 106113677893785) (lf 14564270279) (lf 1925227)) (node (node (lf 82209907429036952849072140) (lf 1876131) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 837764100167843978) (lf 1712209) (lf 16443662549)) (node (node (lf 118207768879239) (lf 15704342595) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 122610110881943) (lf 3375385)) (node (lf 8043618172539877081226) (lf 102816351084699) (lf 14832853205) (lf 3440987))) (node (node (node (lf 1138699) (lf 10469359644) (lf 1138699) (lf 1138699)) (lf 1859747) (lf 113813212455051) (lf 130307900154029)) (node (node (lf 1812111379) (lf 786478) (lf 1812111379) (lf 1812111379)) (lf 26941189316623) (lf 63228026200147) (lf 16577650871)) (node (node (lf 48932092911641) (lf 126458199326806) (lf 48932092911641) (lf 48932092911641)) (lf 101717107859607) (lf 66526963769431) (lf 3309861)) (node (lf 990879889489084556) (lf 1441187618913386528) (lf 1585320401323098192) (lf 3211625))) (node (node (node (lf 112709673787531) (lf 10603577374) (lf 112709673787531) (lf 112709673787531)) (lf 56628540203047) (lf 14027432139) (lf 15839592656)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 1089988771796639890) (lf 1121531563521933528)) (node (node (lf 7969822186296669536392) (lf 16643981408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 977398781112287384) (lf 3440955)) (node (lf 999887088878043286) (lf 1745097) (lf 1941733) (lf 3449251)))) (node (node (node (node (lf 2617319431) (lf 9664462864) (lf 2617319431) (lf 2617319431)) (lf 53330676293661) (lf 1035941177416278150) (lf 1908841)) (node (node (lf 87420906365063) (lf 12483584058) (lf 87420906365063) (lf 87420906365063)) (lf 12416589993) (lf 122609573945543) (lf 1108019665061036210)) (node (node (lf 47832446984211) (lf 12885688384) (lf 47832446984211) (lf 47832446984211)) (lf 8929043885775664726162) (lf 14832803989) (lf 3350935)) (node (lf 120407060603019) (lf 136902151184537) (lf 999920078253867162) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864779649745649816) (lf 15638077641) (lf 130307900334251)) (node (node (lf 97316510998665) (lf 15704809578) (lf 97316510998665) (lf 97316510998665)) (lf 3288703019) (lf 12396576851988690042896) (lf 136905641074869)) (node (node (lf 118209782145171) (lf 119860592590926) (lf 118209782145171) (lf 118209782145171)) (lf 16443154581) (lf 122609976533143) (lf 3244315)) (node (lf 51131384569877) (lf 102816283967642) (lf 14832853149) (lf 3318163))) (node (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (lf 1384611) (lf 120410416439435) (lf 15906480301)) (node (node (lf 5570256915) (lf 15704342574) (lf 5570256915) (lf 5570256915)) (lf 3154468879) (lf 102158438020455122562727954) (lf 1693419988130267224)) (node (node (lf 84122774184073) (lf 14630518874) (lf 84122774184073) (lf 84122774184073)) (lf 1107986675685277846) (lf 66526426882073) (lf 3506479)) (node (lf 1288047087694594070) (lf 12953518256) (lf 1585320401054597152) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 10603749406) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774343) (lf 14832771277) (lf 129757943038128)) (node (node (lf 99516071190675) (lf 105565599039546) (lf 99516071190675) (lf 99516071190675)) (lf 864788446778294416) (lf 6241820755) (lf 1121530463204868280)) (node (node (lf 32437673631771) (lf 15705350250) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 1794139) (lf 3309885)) (node (lf 1318945) (lf 1876181) (lf 7047274567) (lf 3219847)))) (node (node (node (node (lf 4764917767) (lf 133050571571216) (lf 4764917767) (lf 4764917767)) (lf 53330676293649) (lf 5973286983) (lf 15638257833)) (node (node (lf 113810124955783) (lf 13825064995) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123400) (lf 122609439694991) (lf 2007157)) (node (node (lf 47832446984199) (lf 128655746220096) (lf 47832446984199) (lf 47832446984199)) (lf 4094074931) (lf 12617969311018801217558) (lf 3547567)) (node (lf 102815008776331) (lf 9150418326558640242840) (lf 1810525) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 15369175064) (lf 84122371432583) (lf 84122371432583)) (lf 1335331) (lf 15638012041) (lf 129758144512170)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686315) (lf 114912858284177) (lf 16712130791)) (node (node (lf 118209782145159) (lf 126457662455886) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796951) (lf 9076770979996205891734) (lf 3408159)) (node (lf 121506840682651) (lf 33539064504349) (lf 14967070935) (lf 3490145))) (node (node (node (lf 11476787339) (lf 10469769244) (lf 11476787339) (lf 11476787339)) (lf 1482921) (lf 1053955576194228362) (lf 843855)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 133605361361107) (lf 136905775554793)) (node (node (lf 119307817394327) (lf 128657491050586) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558581) (lf 136903762043093) (lf 3359031)) (node (lf 88521357615247) (lf 581699) (lf 1053968771944571042) (lf 3424627))) (node (node (node (lf 17043571204107) (lf 10603986974) (lf 17043571204107) (lf 17043571204107)) (lf 1035920284480454790) (lf 14832738445) (lf 1666395641519816754)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 63225610002451) (lf 5973385237) (lf 1999068)) (node (node (lf 50029859659795) (lf 16644874360) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297269) (lf 12765561280206010400794) (lf 3506497)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 6912794663) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 53328528793617) (lf 118210990497927) (lf 135805190037703)) (node (node (lf 43433863553039) (lf 133051511095326) (lf 43433863553039) (lf 43433863553039)) (lf 3825541129) (lf 5436465167) (lf 135806129692851)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 14832804051) (lf 3162371)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 122610379350219) (lf 3227973))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 106113677910169) (lf 5973286921) (lf 15638012073)) (node (node (lf 44533509398543) (lf 14631067738) (lf 44533509398543) (lf 44533509398543)) (lf 129205167038635) (lf 999913480378728590) (lf 16712114419)) (node (node (lf 100615985504407) (lf 14630469699) (lf 100615985504407) (lf 100615985504407)) (lf 4094074901) (lf 119311441748167) (lf 3522833)) (node (lf 6862900449933387776138) (lf 1414163272303001626) (lf 53332555702301) (lf 3539287))) (node (node (node (lf 900812294115631238) (lf 86871887822876) (lf 900812294115631238) (lf 900812294115631238)) (lf 1368227) (lf 99740291179273090748661770) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 13825065006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907596) (lf 1728595) (lf 16577880247)) (node (node (lf 7896026205551489900678) (lf 14362083414) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107957927) (lf 66526426882133) (lf 3178789)) (node (lf 720662262378037388) (lf 1581121) (lf 14966972575) (lf 3309923))) (node (node (node (lf 7453250302387237781643) (lf 136349911810076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1026919682631073954) (lf 6241787981) (lf 15906709681)) (node (node (lf 12013756563) (lf 12214599734) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 6789122479188201341064) (lf 15435874400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 136903762026649) (lf 3211577)) (node (lf 122606218076303) (lf 696393) (lf 958565) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 53328528777241) (lf 127007486173319) (lf 1044962122311188646)) (node (node (lf 81605370723237347941498886) (lf 12214255651) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12416524455) (lf 114912858300615) (lf 135805995344083)) (node (node (lf 47832447000599) (lf 113262583201856) (lf 47832447000599) (lf 47832447000599)) (lf 133603213631667) (lf 16443449557) (lf 3260675)) (node (lf 102814874558611) (lf 136901614280857) (lf 121510733373595) (lf 3162439))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 106113677893777) (lf 15638012103) (lf 7181459531)) (node (node (lf 82209907429036952849072136) (lf 15435874339) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1053944578930204834) (lf 53331750412305) (lf 16443662517)) (node (node (lf 118209782161559) (lf 16241279043) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 119311441649815) (lf 3424537)) (node (lf 1286173) (lf 12550815914) (lf 121510733455517) (lf 3490139))) (node (node (node (lf 1812062219) (lf 100066027552796) (lf 1812062219) (lf 1812062219)) (lf 434217) (lf 129207314784459) (lf 1941709)) (node (node (lf 3422724115) (lf 827438) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 63228026216531) (lf 9150697582724241866934)) (node (node (lf 84628054252200188107210772) (lf 128657222615126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617327796375) (lf 53332287348761) (lf 3326245)) (node (lf 990878240020267148) (lf 1441187618644951072) (lf 12986944727638820388896) (lf 3309929))) (node (node (node (lf 112710479093899) (lf 100066161770526) (lf 112710479093899) (lf 112710479093899)) (lf 88859811120682653817520134) (lf 14832738507) (lf 15839592624)) (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 12953460905) (lf 1089990970819895442) (lf 1121531563521933496)) (node (node (lf 7969822190145161576584) (lf 15435874405) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 1117012018962530456) (lf 3506491)) (node (lf 999887088878043278) (lf 1876169) (lf 2007269) (lf 3506553)))) (node (node (node (node (lf 4764803079) (lf 15369109520) (lf 4764803079) (lf 4764803079)) (lf 35736342700049) (lf 1035945575462789254) (lf 13282128667113555558440)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (lf 11879653513) (lf 114912858267791) (lf 1108019665060905138)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 8929061900174174208146) (lf 16443416725) (lf 3449251)) (node (lf 120409073885339) (lf 136901614182553) (lf 999920078253801626) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 119856968712216) (lf 22541666230281) (lf 22541666230281)) (lf 864779649745649808) (lf 14027399305) (lf 130307900137643)) (node (node (lf 114910844559501) (lf 16241279011) (lf 114910844559501) (lf 114910844559501)) (lf 4094009387) (lf 14027448525) (lf 16443416757)) (node (node (lf 100615985488007) (lf 13825212494) (lf 100615985488007) (lf 100615985488007)) (lf 1098979476296319124) (lf 9076798002144061571270) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 35738222026805) (lf 14832803997) (lf 3375457))) (node (node (node (lf 10403029131) (lf 113260167282716) (lf 10403029131) (lf 10403029131)) (lf 1417379) (lf 129206509461643) (lf 876647)) (node (node (lf 5570453523) (lf 16241279022) (lf 5570453523) (lf 5570453523)) (lf 3154436111) (lf 120410953392339) (lf 1693419988130267192)) (node (node (lf 101715094462613) (lf 14630559834) (lf 101715094462613) (lf 101715094462613)) (lf 1107986675685179542) (lf 66526963769429) (lf 3522863)) (node (lf 1288047087694594062) (lf 12953518240) (lf 1859683) (lf 3482023))) (node (node (node (lf 918828891648401546) (lf 113260301500446) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005875298439) (lf 15906513101) (lf 1990771)) (node (node (lf 117108257235091) (lf 12482797626) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 7852433491) (lf 16443613405)) (node (node (lf 50029859676187) (lf 16241279077) (lf 50029859676187) (lf 50029859676187)) (lf 94300641436780481642561560) (lf 51133398278171) (lf 3350935)) (node (lf 18144022470681) (lf 125358554317000) (lf 57731273252903) (lf 3416479)))) (node (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 88521357631641) (lf 7047028807) (lf 136904835915977)) (node (node (lf 711647915559436422) (lf 13825761358) (lf 711647915559436422) (lf 711647915559436422)) (lf 1400875) (lf 122609439662223) (lf 66528306159701)) (node (node (lf 87421443301523) (lf 133053792796736) (lf 87421443301523) (lf 87421443301523)) (lf 3557187605) (lf 1540279456911474710) (lf 3383707)) (node (lf 120407194820747) (lf 9150449853405299277976) (lf 53332555817045) (lf 3359063))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 319523) (lf 8560262142083443769480) (lf 129758144315562)) (node (node (lf 7674566190327676371080) (lf 12214255662) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 14027448465) (lf 16712130775)) (node (node (lf 6715326495144419672198) (lf 128656685744206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501828646) (lf 9076798002144061472918) (lf 3440927)) (node (lf 86322065875085) (lf 33539064438813) (lf 14967070927) (lf 3514795))) (node (node (node (lf 13624270987) (lf 15369207836) (lf 13624270987) (lf 13624270987)) (lf 1876137) (lf 1053962173263995018) (lf 843823)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 120410819158163) (lf 136905775554777)) (node (node (lf 101715094462601) (lf 133055537627226) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 119311441764505) (lf 3408183)) (node (lf 122606352326811) (lf 614467) (lf 1089997568963535010) (lf 3506547))) (node (node (node (lf 43431850270731) (lf 10604027934) (lf 43431850270731) (lf 43431850270731)) (lf 3288670247) (lf 15906480269) (lf 1666395641519685682)) (node (node (lf 117110136316053) (lf 12483035194) (lf 117110136316053) (lf 117110136316053)) (lf 92487031301390908245950482) (lf 7852499029) (lf 1933532)) (node (node (lf 32437673615371) (lf 128658296356966) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719529) (lf 1558296054712647706) (lf 3522881)) (node (lf 18144022437905) (lf 118211393167559) (lf 135805324288227) (lf 86871082516496))))) (node (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 53330676293663) (lf 127007083520135) (lf 135805190037671)) (node (node (lf 25840603750411) (lf 136350046027806) (lf 25840603750411) (lf 25840603750411)) (lf 7046897705) (lf 5302214727) (lf 134706483716307)) (node (node (lf 17044108140563) (lf 133053390143546) (lf 17044108140563) (lf 17044108140563)) (lf 133603213615283) (lf 16443416787) (lf 3187075)) (node (node (lf 87421711769739) (lf 136355683172466) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297241) (lf 122610379350171) (lf 3260741))) (node (node (node (lf 10134610055) (lf 10200924184) (lf 10134610055) (lf 10134610055)) (lf 106113677910161) (lf 7047028745) (lf 136904835670185)) (node (node (lf 44533509398541) (lf 786467) (lf 44533509398541) (lf 44533509398541)) (lf 129204227498123) (lf 999913480378695822) (lf 136905641320661)) (node (node (lf 118208171548823) (lf 786499) (lf 118208171548823) (lf 118208171548823)) (lf 7852171285) (lf 119311441748119) (lf 3178773)) (node (lf 8043492070650799079562) (lf 1414163272302936090) (lf 12839352759550854397980) (lf 3359067))) (node (node (node (lf 900812294652502150) (lf 10469269532) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400995) (lf 120410416455883) (lf 15906726093)) (node (node (lf 1204243) (lf 14362001454) (lf 1204243) (lf 1204243)) (lf 26941189349391) (lf 50033618231379) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 14362124374) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107957911) (lf 48934106603545) (lf 3195173)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 1004422578034032798) (lf 3342691))) (node (node (node (lf 24740957921293) (lf 10603487262) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 5436448781) (lf 15906513073)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 133605361344659) (lf 136905641107641)) (node (node (lf 7969714099905612644488) (lf 15704342624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 136903761928345) (lf 3359035)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 1876195) (lf 3375481)))) (node (node (node (node (lf 89070240874630) (lf 117657408552976) (lf 89070240874630) (lf 89070240874630)) (lf 35736342732817) (lf 127008023044231) (lf 1108013067185733798)) (node (node (lf 87420906365067) (lf 12215148598) (lf 87420906365067) (lf 87420906365067)) (lf 11342766217) (lf 122609573945547) (lf 135805995344051)) (node (node (lf 30238650327059) (lf 117660629778496) (lf 30238650327059) (lf 30238650327059)) (lf 133602945163411) (lf 14564368533) (lf 3293443)) (node (lf 120407060603027) (lf 106115288604825) (lf 120410684874907) (lf 3211591))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 106113677861009) (lf 13490512009) (lf 7181262891)) (node (node (lf 97316511015053) (lf 15436374118) (lf 97316511015053) (lf 97316511015053)) (lf 1053936882281627786) (lf 53331750395921) (lf 16712114389)) (node (node (lf 100615985488019) (lf 16643981379) (lf 100615985488019) (lf 100615985488019)) (lf 12416622741) (lf 118211661586583) (lf 3490073)) (node (lf 51129237069845) (lf 12550815898) (lf 14832853197) (lf 3539291))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 827437) (lf 129206375243915) (lf 1941677)) (node (node (lf 1812127763) (lf 1876014) (lf 1812127763) (lf 1812127763)) (lf 3288719375) (lf 50033618214931) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 133055269191766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 66526426882121) (lf 3309863)) (node (lf 990879889489035404) (lf 106115288670369) (lf 1585320401323098144) (lf 3342697))) (node (node (node (lf 95118293082253) (lf 102265185058846) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707719) (lf 15906480331) (lf 15839396016)) (node (node (lf 10182981059645553156114) (lf 133053121708086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11879653521) (lf 1089990970954113170) (lf 1121531563521802424)) (node (node (lf 7969822190145161560200) (lf 15436914790) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 1117012018962432152) (lf 3522875)) (node (lf 999887088878010510) (lf 1745101) (lf 1892455) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 126453501706256) (lf 2617368583) (lf 2617368583)) (lf 53328528744465) (lf 1646665) (lf 16712016103)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 15637815465) (lf 122609439695047) (lf 1099011914909499570)) (node (node (lf 47830836371463) (lf 15369502784) (lf 47830836371463) (lf 47830836371463)) (lf 8929061901273685835922) (lf 1761367) (lf 3482023)) (node (lf 102815008776339) (lf 7084382990303170461848) (lf 990912328639266970) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 10201333784) (lf 40133852274697) (lf 40133852274697)) (lf 864779649745617040) (lf 15638143177) (lf 129207851638955)) (node (node (lf 97317584773257) (lf 16241680498) (lf 97317584773257) (lf 97317584773257)) (lf 4094042157) (lf 114912858316945) (lf 9150688575524852891828)) (node (node (lf 118208171532423) (lf 13825253454) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 8191327264458147414166) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 14832738461) (lf 3408225))) (node (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (lf 1482915) (lf 129207314768011) (lf 876623)) (node (node (lf 10134659219) (lf 16643981358) (lf 10134659219) (lf 10134659219)) (lf 11142049619144025096206) (lf 133605092925651) (lf 1693419988130136120)) (node (node (lf 119307280507029) (lf 15369715802) (lf 119307280507029) (lf 119307280507029)) (lf 1107986125593821334) (lf 66526963769417) (lf 3162419)) (node (lf 1288047087694561294) (lf 12953452704) (lf 106993846205060452603936802) (lf 3359091))) (node (node (node (lf 918828892453707914) (lf 117658348077086) (lf 918828892453707914) (lf 918828892453707914)) (lf 819747502366670982) (lf 14027432077) (lf 64329148424243)) (node (node (lf 99516339626131) (lf 113262180548666) (lf 99516339626131) (lf 99516339626131)) (lf 63225878454323) (lf 5704933397) (lf 16376496348)) (node (node (lf 50031738724379) (lf 16242221170) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 51133398212635) (lf 3375425)) (node (lf 18144022470673) (lf 1630279) (lf 6913024071) (lf 3383707)))) (node (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 88521357631633) (lf 5973352521) (lf 136904835915945)) (node (node (lf 927820697673220230) (lf 14362001443) (lf 927820697673220230) (lf 927820697673220230)) (lf 32438747488267) (lf 999913480378728646) (lf 66528306159669)) (node (node (lf 100615582834835) (lf 136352327729216) (lf 100615582834835) (lf 100615582834835)) (lf 7852171315) (lf 1540279456911376406) (lf 3178761)) (node (lf 120409073901723) (lf 1531963) (lf 53332555817037) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 128653061865496) (lf 110511187370119) (lf 110511187370119)) (lf 352291) (lf 1663051) (lf 129207784521898)) (node (node (lf 7674638247921714299016) (lf 12482723886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686285) (lf 14027432081) (lf 16712130743)) (node (node (lf 7895918115861830975622) (lf 133054732320846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146674501828630) (lf 9076798001593970114710) (lf 3473695)) (node (lf 121506572230805) (lf 35738221977629) (lf 14967070879) (lf 3539297))) (node (node (node (lf 11476885643) (lf 126454307012636) (lf 11476885643) (lf 11476885643)) (lf 1482925) (lf 1679437) (lf 647215)) (node (node (lf 10403111059) (lf 113261912113206) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 133604958691475) (lf 136905775554745)) (node (node (lf 119307280507017) (lf 136354072559706) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558569) (lf 136903762043081) (lf 3424567)) (node (lf 122606352326807) (lf 680003) (lf 1089999767986790562) (lf 3539315))) (node (node (node (lf 43431850270727) (lf 15369224222) (lf 43431850270727) (lf 43431850270727)) (lf 3825541159) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 954848893111279762) (lf 12483076154) (lf 954848893111279762) (lf 954848893111279762)) (lf 92487031319405306755432466) (lf 6241820693) (lf 16376496348)) (node (node (lf 50029859659787) (lf 133056342933606) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719513) (lf 1558296054712582170) (lf 3547567)) (node (lf 35736342749209) (lf 127007486189767) (lf 128108608643271) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12924c4c43107e9 0x1ce24c5c4a90852 0x26363bb87398fee 0x74a4c7c7f70eed) (w 0x242410389918302 0x2724c9c95f110e 0x37c1d7499580b6 0x266625b84a4932f)) (q (w 0xf343bec71b0ef9 0xf3438c877a9337 0x5c41d7499d8e82 0x26863f587e8933f) (w 0xf3436a89a38ef2 0x269e0c088fc934b 0x18224d4c4310ae1 0x15841fa49ab8bb2))) (q (q (w 0x26be3f587b8935b 0x1b5c2e987e98fd2 0x26ce10385d29363 0x1f9a4dac7390f69) (w 0x1fdc3da49b78fee 0x1d9e3fb87669373 0x9443c487b30e95 0x26dc3ad49bb87ce)) (q (w 0x26f62288590936f 0x129a4dfc4e10b21 0x11ac4c449c1804e 0xfd24e2c4a71387) (w 0xfd24e3c4b70976 0x1c6c3a149c98896 0x272e18683528e87 0xeb24e6c6870c71)))) (q (q (q (w 0x6140f649cf861a 0x1d443ea873e93a3 0x27561fb84a893a7 0x81c4ebc1191321) (w 0x276e08f835293b3 0x7ba4eec10506a5 0x4ac29e49df8246 0x278e0c081d493c3)) (q (w 0x271425449e5840e 0x81c1018812938b 0x168410e885693cf 0x152c2ac89431066) (w 0x27a60f985d30ba2 0x27ae1248311001d 0xcf23abc7f10ead 0x10c429e49ed86c6))) (q (q (w 0x4240eb49ef8852 0xaf437c49f18402 0x27d63b3877693e7 0x270a4fbc6410cd5) (w 0x158c37849c38a06 0x27ee352869493f3 0x75a4fec6410c71 0x9924ffc3cb131a)) (q (w 0x18843754a018712 0x281636387029407 0x7aa503c12703dd 0x282643588c7024e) (w 0x592505c8a1001d 0x1ef43dd4a0d8706 0x1744508c77b141f 0x285617683d89427))))) (q (q (q (q (w 0xd0438ac7150ebd 0x285e4da85d08ebf 0x28660c78193001d 0x1ed43d3c7f70f4d) (w 0x1da63fa87689437 0x286447d4a1d8e76 0x22940074a199126 0x6540c68191114b)) (q (w 0x284c1e54a199432 0x225e44b800e943f 0x3a454c8a9001d 0x102424f48939126) (w 0x1bf416083d69443 0x28061c78a009447 0x28962d784470b29 0x14d24d6c55d1359))) (q (q (w 0xf2a513c4e10d86 0x1c5c3a84a299422 0x22a404c89348e2f 0xfd4455800e8ea3) (w 0x28ae3fb875a9157 0x1dda516c9a30dad 0x28c61a08a2f9456 0x1d82519c6cb06a5)) (q (w 0x1d041a08a358e32 0x17ac2f686f6946f 0x28ee3f587a09473 0x28fe28f8a3d8e7a) (w 0x1f9c520c7f70f39 0x291638a873c9487 0x3a523c0df028d 0x1c6c3aa488f911e)))) (q (q (q (w 0x23841b189508eab 0x16bc1fa4a49921e 0x23842a588f09497 0x29043da4a4d91ca) (w 0x1d0638c8740949f 0x25aa3cec98f0f39 0x263e472891306c6 0x9443b287f30e8d)) (q (w 0x1c643dd85d08ecb 0x1eee04c81ec8e33 0x22841324a518336 0x1e041f348a19292) (w 0x91c12483ac94a7 0x17ac2f686f894ab 0x295652a8a0114af 0x1d3252cc65d0c29))) (q (q (w 0x1c0a389c2510e26 0x114c2ca474d8d8a 0x297608e81ea94b7 0x1a943774a5f832e) (w 0xf4c15d83ac94c3 0xebc02f83ac94c7 0x243404c889694cb 0x29a62ec863a94cf)) (q (w 0x1ea2535c19903d5 0x29be3cf8a6d8fea 0x13342be4a718afa 0x1ae435286ea94e7) (w 0x29de30b894a94eb 0xf5a53cc61711a1 0x17404e4a7b85ce 0x29fe51f81d694fb)))))) (q (q (q (q (q (w 0x2a06440865b10e9 0x2a0e4bf84cd12b1 0x2a1643a86571105 0x2a1e48183b910bd) (w 0x2a2643183b9120d 0x2304545c65f1219 0x2a3e4ce81d6951b 0x40a548c88b001d)) (q (w 0x2a4e06c8513037e 0x2a56498865b1295 0x40a44ec89d001d 0x5d44a94a978656) (w 0x17b43484a9990b6 0x136429c4a9b8bce 0x91413d4a9d8aba 0x2a7e148867084f7))) (q (q (w 0x19bc33684330c51 0x2a8e18083ac9543 0x2a962f485ed0dd9 0x2a9e08f830b06a5) (w 0x2aa621884370ce1 0x2aae030863d0bbd 0x2ab6463854b11ad 0x232c557c65912cd)) (q (w 0x12e430c843c9563 0x2ad620684a69567 0x2ade12c825f0735 0xf3255cc3af11f9) (w 0x1fac3ed4abb85be 0x1fde3fb87d68fb7 0x49c55ec21d03d5 0x1664236845a957f)))) (q (q (q (w 0xa4c1794ac18b26 0x2b1620580329587 0x2b1e3ec87f50eb9 0x7aa564c40b0951) (w 0xa6421e4acb830a 0x4dc098800e959b 0x1b1c361897e959f 0x252c360894e95a3)) (q (w 0xca41d74ad195a2 0x2b563f8870495a7 0x2b5e12880010e8a 0x1b5a56cc69d0dad) (w 0x1fd43ec4adb8ab2 0x2b763fb87e68fb3 0x1c7638e87d70cf5 0x246a3ebc50f0205))) (q (q (w 0x253a56fc98506c6 0x2542570c6b90d7a 0x2b8657089870d86 0x1c1638387050001) (w 0x7b2383c4290829 0x2b8e380818b0442 0x22a2572c02f094d 0x26dc36c4ae78332)) (q (w 0x1c1c2524ae98682 0xd8c42147078952 0x27d41d34aeb86c2 0x9e6122827893eb) (w 0x9e456284350091 0x22f41b188c0886b 0x2bb625c83f4958b 0x1dba577c2f90751))))) (q (q (q (q (w 0xd9c56d471b8e36 0x92c2f385dc8edf 0x2bc604d81ee95b7 0x2bce02f80610c7d) (w 0x263c1b38225106d 0x12a257ac96b066e 0x10cc2614af788a2 0x18fa57cc66d0cde)) (q (w 0xf3257dc05b00ba 0x190431d4afd86c6 0x1be434d867a95ff 0x2c0e34d86f69603) (w 0x1be437e85110b71 0x2c1e34d86fa960b 0x21c2584c6410ded 0x1afc4b54b0b86c6))) (q (q (w 0x1af44704b0d91ca 0xbe433f4b0f8d7e 0x1aec35c85dc9623 0x1b1436485dc9627) (w 0x292e2d58a4a962b 0x138c2cc4b178b22 0x48429b4b198342 0xcb437d4b1b935a)) (q (w 0x2c7e2cd8b06963b 0xe92590c1a10b25 0x1a6c37c4b2385f2 0x2c9e28384ea964b) (w 0x129a594c37d07a5 0x18643354b2b8972 0x2cbe0cf83b2965b 0x1bf2598c2d90ce1)))) (q (q (q (w 0x1a6c36b4b338a22 0x1e4e3f88792966b 0x231459bc09b1521 0x7ac02c88c90332) (w 0x277a59cc70103de 0x1b624efc7010136 0x1abc37d4b3b8c26 0x2cfe1b3891e967b)) (q (w 0x14fa5a0c4090951 0xfd25a1c02d0062 0x27bc29c8b458a16 0xff424f49ef88e6) (w 0x243404d8a66968f 0x270e4e1853c94cf 0x19ac33782970c51 0x2d2e205853e9693))) (q (q (w 0xe725a6c42b07e9 0x26c2544b4f84b2 0x2d4e28283f496a3 0x3a5aac5530dad) (w 0x2b543c04825904a 0x3a56ac3e70002 0xa4c1cd425384a6 0x7b25abc3d707aa)) (q (w 0xc341ab4b59811e 0x2d7618683b296b7 0x176a5afc50d0ded 0x10ac20845db8bce) (w 0x28a651485ce96c3 0x7ba5b1c0610951 0x26b44f04b658132 0x2d9e288869093c3))))))) (q (q (q (q (q (q (w 0x127a530c6b914c1 0xa643774b6988a2 0x28bc1e64b6b8dd6 0x22f4040880496db) (w 0x2dc64da85ce96df 0x42c0e94b7383a6 0x2dde186869896eb 0x17725bcc7f50e75)) (q (w 0x183a2eec6c30d8e 0xe9a5bdc4330852 0x18422d4a1d943a 0x75a5bec5930b22) (w 0x1ada5bfc33f148a 0xf225c0c32d0d16 0x67c1d74a2d945a 0x166431b83b29707))) (q (q (w 0xbb43364b85833e 0x942178046970f 0x2e2e30b86709713 0x147c5c6ca4f0ba5) (w 0x2e4611583d4971f 0x2b523d4cb790f51 0x1bb25bcc4cf098e 0x184c3384b938d76)) (q (w 0xf3436c8b9585b2 0xcb41d64b9786e2 0x2e6e4da85d29733 0x5cc0e94b9d83aa) (w 0x42c2a68a3e973f 0x135422c4ba196ea 0x102429f4ba387ea 0x1642524ba58b82)))) (q (q (q (w 0x286c2e74ba780c2 0x1ef43ee4ba98afa 0x1e525d5c7ad0cf2 0x422287110eea) (w 0x2eb618688be8f2b 0x7b25d7c6470c71 0x88c0f34bb18316 0x28d43d14bb3811e)) (q (w 0x2ed61d788be946b 0xcfa5dbc65b11a1 0x2ee60e98a45948a 0x173a5ddc65b1189) (w 0x75a3d0c7a1135e 0x2ef628e89af947a 0x74a5cdcb9b03a5 0x2efe08c8a3f947e))) (q (q (w 0x83443581871095 0xaa45ae4bc18402 0x9c430d860a96bb 0x2f1635586909787) (w 0xbac1ec4bc78bb2 0x2f2e10088269793 0x9bc5e6c38306a9 0x2f462cd86fa979f)) (q (w 0x209a3c5c78b07cd 0x4b44134bd382d2 0x2f5e0ae80ba97ab 0xcfc2e789b90eb5) (w 0x26e608482010eb7 0x230456282070eb5 0x198c375475b917a 0x2f6e35c870297b3))))) (q (q (q (q (w 0xf623d1c7bd0f45 0x1dfc3b14a019402 0x14d401785388ec7 0xfdc255849e97bb) (w 0x1294015849e97bf 0x7bc00f816697c3 0xbb41e9401f8246 0x2f1e3608bc697c7)) (q (w 0x2f96401809710d5 0x2f9e24f8be10829 0x2fa62e889b503a9 0x2fae2e084150945) (w 0xd441a9802d04f5 0x2fbe32383f497db 0x74a5f8c3b1117d 0x1fc43c04bf38232))) (q (q (w 0x23023c0c3e70f82 0x2fd60f9820707ae 0x1a843c487b30fc1 0xbc45004bf787ce) (w 0x8044608803104e 0x222c0f98207040a 0x28ec28e4a01919e 0x38c1a94bf98f72)) (q (w 0x1844017835697f7 0x182c14686f097fb 0xc0c3494bff8c3e 0x1e141f34c018d52) (w 0x182c01884108f0b 0x10343084c038c12 0x301e30b86ea980b 0x1bda604c029094d)))) (q (q (q (w 0x2f2c4354c0b8d4a 0x3c56781211797 0xc0c34a4c0d9116 0x6042bf4c0f8d52) (w 0x147c52785ca9823 0x1e263c483e69827 0x172c60ac7e90da5 0x1bf437c859b0d36)) (q (w 0x81c10d8be4982f 0x614049800e97cb 0x200c0c38acf03de 0x86c504886b1096) (w 0x222c0f982070426 0x1a9437c488b8a2e 0x2eea60cc641159f 0x190460c8b49096a))) (q (q (w 0x2eee46783f511a2 0x81446082f11005 0x1ef43d64c1b840e 0x30760d185988f5b) (w 0xcfa60fc6410df1 0x16ac37b4c218232 0x18e403184589847 0xdc45ea4c258c76)) (q (w 0x18e25eac8c1158a 0x1aac60f4c27887e 0x9645504bbb9776 0x28064678a011836) (w 0x2eea614c4090a69 0x11b437e4bc7978e 0x233c5e383f51857 0x2eec32085d90c72)))))) (q (q (q (q (q (w 0x2f1e30b866a9777 0xd42616c08303a9 0x200a617c353005a 0x36c54b4c318106) (w 0x176e12585da952f 0x9da18ac2490629 0x17b435b4277848a 0x177e12585de8d6f)) (q (w 0xaaa189c2490625 0x91c15642ab848e 0xabe12382ae855b 0x18a218bc249062d) (w 0x16f451246298bd2 0x28862e08a20944b 0x2c4a59bc099166d 0x92c58a4b138496))) (q (q (w 0x2dde3628b76962b 0x17725c0c5ed1701 0x1aec60345dd8496 0x2e963638ba4980f) (w 0x18525adc6c516b5 0x179435046158bc6 0x11161ee84448d43 0xbfa351c5e50d45)) (q (w 0x90417e42ff8482 0x134e1ef84d285fb 0xfea136c23d04d9 0x90c2eb43fb87b6) (w 0x175e2f18a588487 0x2aca52cc1211539 0x17045a54a9d87fe 0x2d2e2e28b649567)))) (q (q (q (w 0x26f25b2c129179d 0x170c0f849bd8b7a 0x2ffe35d8bfe979f 0x2aaa3cac3dd0f29) (w 0xf7c5bc4aab8496 0x1c3e387800096f3 0x2388c7110001 0x1c2c00047098e12)) (q (w 0x638680008e17 0x942386c74504a1 0x1d2412847458e8e 0x9463a582508e8f) (w 0xf9a3a4c78307cd 0x1f4433043e78f0e 0x1cd63fa87348cc3 0x1c8a396c7eb0e59))) (q (q (w 0x1ef439747238faa 0x1cde3de87368e5f 0x1cc2392c77f0e49 0x1fc43e047318efe) (w 0x1dfe3f8878c8e97 0x1c223c1c7f30f85 0x1fcc3a247098fe6 0x1d263f987488e8b)) (q (w 0x1e12385c7e50e15 0x1f4c00047858fca 0x1d1e3e987468003 0x1c3a1f3c7d307cd) (w 0x1ecc3c4470f8f66 0x1c463ba87108f0f 0x3a122c245001d 0x92c007425784ae))))) (q (q (q (q (w 0x8ee11d800e8497 0x3a123c247001d 0x95400742498492 0x1dd644c800e84ab) (w 0x3a3c4c869001d 0x22dc007478d915e 0x1ef6424800e8f67 0x3a3e0c8bb001d)) (q (w 0x200400747c39166 0x1e0038264801f 0x992005c00b04c9 0xf84121400d801a) (w 0x179c2ef42438bc2 0x177e2838b8084cb 0x2e822f0c05f1555 0xfdc24f47d18402))) (q (q (w 0x2c00382488fa7 0x1f961dc83c88fab 0xaba3f5c4790cdd 0x1ea40ea47f180be) (w 0x1d6638787588fe7 0x1fd636b8a430a39 0x1b62400c44717cd 0x5d45f948499342)) (q (w 0x2266425886b10d3 0x2d9a457c64d1691 0x141c34c48b38a0a 0x75443548b78d26) (w 0x127c02e845c9177 0x1a9c6034aab894e 0x4d4097824a96cf 0x2e8607184e89703)))) (q (q (q (w 0x1f1a619c0e909d1 0x16c15747c78e22 0xf344d186d8986b 0x19bc33582d90c26) (w 0x340038a909347 0xe241738c378016 0x233c1ea83d7071e 0x30ee26286949873)) (q (w 0xd420d4c0050351 0x2a3a61ec6ed0c02 0x4343fa4c3f8232 0xe2c1c88c368feb) (w 0x1ea42be4c41919e 0xc20a84a69887 0x31165f3845d00ba 0x1bea623cb3703d9))) (q (q (w 0x74c4354c498a0e 0x2f541b88bd29897 0x14725e9c8c106b2 0xbd44ee4bd5821a) (w 0x1fd61b387f493bb 0x1f32626c69b0cf1 0x7f45de4c4f8f0e 0x3092628c5530216)) (q (w 0x2c1c36b4c538c82 0x315e52087e718ab 0x185262cc6c90e05 0x2a423a2c7450f96) (w 0x24c0f74c5b80ba 0x37c0308a9098bb 0x14e45ee85910b26 0x2a42630c4d518bf)))))))) (q (q (q (q (q (q (q (w 0x318e2c78ba717c2 0x1ce44d08777172d 0x4ac5484c658e7a 0x6645484c679636) (w 0x5c42c94c69833a 0x31b635786f698d7 0x19b2637c17117e5 0x2eac2bc4c718c8a)) (q (w 0x31d6015853e98e7 0x268436986130cd5 0x31e62bc8c778f56 0x234a63dc46d0c71) (w 0x31fe4628c7d8cae 0x31e2640c59b0df9 0x2eda63cc43f08d6 0x320463c4c838bb2))) (q (q (w 0x13146418c250c72 0x235c63f86411776 0x31e646a88c9118a 0x2c2463fcc7b1849) (w 0x195c46986411906 0x23544628c790d36 0x30de4678c3698f3 0x166c641c64d0df9)) (q (w 0x321e1098a28990b 0x2c22644c64d0df1 0x17643438b4908e6 0x32363208c7c9917) (w 0x32464628c8f9902 0x1edc28c84830b95 0x324e3d58a6d1476 0x172c64aca4f0a31)))) (q (q (q (w 0x324c2bc8481090e 0x231c2668c911927 0x1c0a64bc8c51196 0x1bf264cc86b0b86) (w 0x195c4698c9b8c82 0x327e1438614993b 0x172c2558b2518ed 0x19e23dbca6d0f6e)) (q (w 0x17543da87f7164a 0x10fc24086390b96 0x328632b88d30af2 0x130c28982f117a5) (w 0x19ac64d847307ea 0x1b4c36b86130cda 0x2c9432088d7119e 0x209a651c7b91342))) (q (q (w 0x170c10c8539024e 0x306c178886b1182 0x12ac256866f1006 0x131465185cb0b9e) (w 0x234c32087b71942 0x232c64b8c910cae 0x324a3dbc8d7118a 0x1b1c4638c93899a)) (q (w 0x1edc648865b11a2 0x232446288cb18f2 0x170c09385388f6f 0x16d42db83f498f3) (w 0x212c64bc6fd1923 0x329646781fb1947 0xf345e983330df1 0xbc41748c371182))))) (q (q (q (q (w 0x19bc40182d905de 0x2f4e2e884ab095a 0x19043638ca51931 0x233c0ba8ca2994f) (w 0x15fc24481d49947 0x195c46986411946 0x1ed43d387bf0e86 0x1b1c64ccc991953)) (q (w 0x21aa655c65b11a2 0x15fc2628ca318f2 0x1ddc24087a70af2 0x329c6558bd30ba2) (w 0x234446986c70c82 0x2314647865b0cae 0x15644138aad1192 0x30ac31c4bd391ae))) (q (q (w 0x329e3208c2b984a 0x195c46888d30bb2 0x1eda656c8c50cb6 0x2f323dbc8cb17a6) (w 0x142c5af4bcd84e2 0x5c40bb8bb496bf 0xcb42408c770afe 0x184c37c8c170d36)) (q (w 0xaec30d8c370cd6 0x212c31e866f0cd6 0x1bf42db846d08e6 0x23444698b5f07ea) (w 0x233c646865b0cae 0x2f4e2a088d71196 0x231263bc2e9186d 0x323c46487b717a6)))) (q (q (q (w 0x8641e447b7918a 0x32360c28a9097a7 0x2e4437c83890d6d 0x170c43582071182) (w 0x14d407184ec995f 0x100c6578cb18a7a 0x1bf456d85dd0b72 0x19041f483eb184a)) (q (w 0x2ab42a088cf0f6e 0x32be46b8559104e 0x222c659cc391181 0x32d630c86089117) (w 0x2d2265bc4030d8e 0xcb41d74cb98d8e 0x1be445f86b71977 0x21ac616818102e2))) (q (q (w 0x13044018cb10b86 0x18643df866b0e86 0x1edc2e883eb0806 0x15042b9847f195e) (w 0x32be3208aad0d8e 0x1be4179825f0d6d 0x16e405c828b0456 0x1bf4336866b0c1e)) (q (w 0xfa41f584030c32 0x32bc0f985d11956 0x2ab436386750ae6 0x1564413865b11a2) (w 0x195c469864111ae 0x5d43f9857e995f 0x8a4111884b10d6 0x19ac40186190f6e)))))) (q (q (q (q (q (w 0x17242408485095a 0x11fc3208caf0956 0x234c32d88d10ae6 0x235c2ac88270cae) (w 0x32be09682768b93 0x2dec29d828b005a 0x19ac60d8cab0806 0x195c46986410cda)) (q (w 0x23443638c7910d6 0x32946554cbd8cb6 0x31e44358cbd0c32 0x1b1c32b88d30c82) (w 0xbca63cc65b11a2 0xa5c15d8223044a 0x19bc335863d10d6 0x7cc239846d1952))) (q (q (w 0x15844d687b70dfa 0x15cc23f88cf18f2 0x1ed43d38ca1098a 0x195c46985c90c82) (w 0x329617883d698f3 0x86410b88c11006 0x30c40eb4ca983e6 0x170c08284c110d6)) (q (w 0x1864658853b0cd6 0x234436383eb0806 0x19042b98c990cb6 0x2344363865711a6) (w 0x30c63df87430cb6 0x2d7c2b889a91659 0x31e44138ca91862 0x1ed43d38ca1098a)))) (q (q (q (w 0x234c32085c90cea 0x15c632d88d10cae 0x7cc33586190f6d 0x19042e585cf0956) (w 0x23442b9847f0ae2 0x231c32b88d30cb6 0x19aa2b8c5c91926 0x323c2b845c98c36)) (q (w 0x1ede1c48c368ae3 0x10a433549a9871e 0x11fc6564c31885a 0x15c62b888d50ae6) (w 0x31e633784330cd9 0xf32649c3cd1181 0x176431c4c9985b2 0x1b6419186a09943))) (q (q (w 0x1aac26b86908647 0xc8c36946a18d86 0x32ae35686928647 0x42c4354cad8606) (w 0xf545c88221104e 0x7cc1098cb29963 0x116a65ecca9104e 0x136c5dd445b88de)) (q (w 0x326a65fc8cf07ea 0x327c36b4cc18b36 0x1d243e58c9f8da6 0x24c0718a909987) (w 0x164c2ca81eb00ba 0xf544604cc583da 0x169a663c1f30426 0xd4a2d3c7850f62))))) (q (q (q (q (w 0xbd419d88bd0d92 0x33261ac81050cfa 0x332e321844d0c71 0x209a238c4710179) (w 0x83466388c11352 0x4ac5e54cc78426 0x30e25e5cc0d026e 0x30363658ac50456)) (q (w 0x16ec27086c318bd 0x3326664851c98bf 0x2ac03f807d0e21 0x1c4c664806709a2) (w 0x327c18c82870f9e 0x1be434d86b70dae 0x29043fb89a1182e 0x1ed43dc82110e4a))) (q (q (w 0x13042e588030f7e 0x212c4fb82d90956 0x16cc20b861918f2 0x234c32085ab1496) (w 0x233c32d865711a2 0x235c44488c3119a 0x323c46385711192 0x32fa033cc9d0cea)) (q (w 0x190430c8ca1089a 0x328203ec6c11356 0xa1e2c4807f8c82 0xa1c5dd86411861) (w 0x2344469807d193a 0x19c46a865b0cae 0x2342033c5711192 0x23242dd865b140a)))) (q (q (q (w 0x173a033c57100ce 0x32ba03ec3c91422 0x278429e860f0516 0x16bc201861918f2) (w 0x233c3638c9b1496 0x14da143c6410b76 0x1bf45258c3118ce 0x1bf218cc5bb119e)) (q (w 0x113422b83190b12 0x19041438adb0c72 0x2ab42a08c7d050f 0x235c0338559104e) (w 0x2eda18cc5711192 0x317c29a8a4b0806 0x233c18c84e10d86 0x232455685bb0a82))) (q (q (w 0x2e42033c0670ae2 0xe0c1a9431994aa 0x13462c683ae8807 0x1c0a2b8c641184d) (w 0x10b430547258d82 0x2fe42e747cf8c22 0x305e1dc8c8697f3 0x273632089cd1611)) (q (w 0x1764650846d1849 0x1b1c207853c984f 0x319e618853498bf 0x27da643ca1703a5) (w 0x319c647c431086e 0xd9c19f4c678c82 0x327617a830d117a 0x32be35683070d25))))))) (q (q (q (q (q (q (w 0x32fe15481910761 0x2a42666c7770799 0x13aa667c12b0242 0x26aa668c59501ce) (w 0xa941d84cd38d82 0x309430c8ada99ab 0xd4266bc64113ee 0x272a66cc6c5061a)) (q (w 0x35c08149cb86b2 0x232a06bc16d02de 0x1aec381406780ce 0x16c42d683f499b7) (w 0x337617883d88b5b 0x230440188270726 0x7cc1098211041a 0x23c10b880299bf))) (q (q (w 0x28240f68bcb104e 0x7cc463886b03d6 0x338666d80669413 0x16fc0c5821f1989) (w 0x18240188276998b 0xca418a4ce38c16 0x174a672c35706aa 0x288c4604ce78a82)) (q (w 0x2c22663ccc70426 0x31dc2614ce98a0e 0x31de336866b0526 0xfd2675c62107e9) (w 0x1822676c55f0ab6 0x10ac6014cef8c3a 0x15941fa4cf18c12 0x31ac5f94cf38ace)))) (q (q (q (w 0x11cc4c44c6b898a 0x33442c849898a16 0x30dc17388c099a3 0x31e416c8293079a) (w 0x63c2c94cf586b2 0x1ac41bd86ec99ef 0x33ee32486fc99f3 0x1c0a67ec6b10df5)) (q (w 0x3941894cff8b76 0x340e1d68d018762 0x3416100810b171d 0xd5428386030a75) (w 0xe1c09686f10dde 0x34261bd86ee9a0f 0x3132685c301075d 0x284467a4c4d8486))) (q (q (w 0x200c460821b0ba2 0x31dc61b84c105ce 0x1ac414984ab08e6 0x19b4335859b0de2) (w 0x190464d8617180e 0x19c35d88cb08fe 0x19b414986f098ef 0x5b267ac6410c46)) (q (w 0x184c4fb4d0d8082 0x34463588c369a1f 0xbca63bcc77176d 0x196c53c4d138576) (w 0x345e32986fc9a2b 0x312a63bcc7718f9 0x33ea625c1050272 0x34540334d198b36))))) (q (q (q (q (w 0x27dc4c48c9a9a37 0x347668d8c77119e 0x18225b0c02f16c1 0x34741328cf10a52) (w 0x11fc35d8d1b19c2 0x2ede5db8c7700ce 0x10ac67885251775 0x34224d5c9ab0bb2)) (q (w 0x338a63bc6b90d52 0x139c34c4ce197fe 0x34265258c0a99e3 0x174a339c2e90ce5) (w 0x4240e94d1b9422 0x11e423785909a3b 0x348623983f49a3f 0xeba691c3870ddd))) (q (q (w 0xc1c34a4d25861a 0x26ac4684d278d52 0x1ae423f865b1a2a 0xec24d5cbb700ce) (w 0x26ac63e4d29833e 0x31f603780ba9357 0x26ac3528d150dd5 0x19e0338bb70d72)) (q (w 0x1a4a4d5c64f0df1 0x1f4a5dbc6911866 0x87c0f647d3887e 0x1f4c2bc4c33812e) (w 0x1f4e52087a70a32 0x29e6469865514f1 0x7ba695c4090c11 0x200c5e080971796)))) (q (q (q (w 0x80410b886b1412 0x25c0f64a0983e6 0x21ac42588030316 0x7cc100820d042e) (w 0x2f2e28189bc9783 0x22ea504c5171411 0x2c22696c079166e 0x234c4fb8d2f9312)) (q (w 0x1b8446888cf0caa 0x1b7638186bb0dba 0xfea370c44907e9 0x1c443ca879107c6) (w 0x15f400d8051019e 0x14628e85190af2 0x16640b88c691175 0xfdc03c8519098a))) (q (q (w 0x33e24f84a517c2 0x14f21f1c2bd0555 0x2a4245dc40b1382 0x11124e0c0950122) (w 0x18e2222ca530f26 0x185c13d479395b6 0x1abc1fa4d318c46 0xd641c98c929a67)) (q (w 0x301c3c18c4c9927 0x1be2330c5ef0cc2 0xba433747838c92 0x141c4de4c4d8c8a) (w 0x15345ea4d358a22 0x1bc41c38ce097ab 0x34e659e83f49a6f 0x31b65258c6d07e9)))))) (q (q (q (q (q (w 0x129a69dc65511a5 0x102451088bb18b6 0x2e44112889898b7 0x5c469648999872) (w 0x27dc36d86f89a7b 0x15c42bc4d3f8c82 0x15c62e887b50f4e 0x5bc1ec82950089)) (q (w 0x209c07d89df0726 0x81410b884b10d6 0x2c4c2b881f319be 0x15c266fc803119e) (w 0xfd466f88c10436 0x12f425a84b91006 0x19c4628d3f0956 0x231c26688cf1626))) (q (q (w 0x1aec4688d3b0d7a 0x337e2d685948ae3 0x19c462845113f9 0x23244678b131a7f) (w 0x235436e87030ae2 0x47459b45719196 0x23442b88d3a8dbb 0xfea2b8c7030d76)) (q (w 0x350628e85190036 0x102462d80e30a79 0x6040ec4c5b9852 0x14626680509a87) (w 0x18fc6a2c05b0949 0x2d7c2b44d4788aa 0x1e4a6a4c641191e 0x2f2a6a5c43f0bde)))) (q (q (q (w 0x292c5844bcb8a16 0x11245d74d4d9a6a 0x16542718d3c975f 0x2a426a7c451137a) (w 0x351c5f082ab1632 0x114431c863f057a 0x16540738c629633 0x2752631c451137a)) (q (w 0x5c407385191a5a 0x11444de8595098a 0x13540998ba493ab 0xa41fa8a9104ee) (w 0x129c21b844708a6 0x10244678c5b1442 0x3d407541338522 0x1b4c5258b0281d7))) (q (q (w 0x2c0e46786130cc6 0x23423f4c7e90b9d 0x1d243c74c5b8caa 0x35461f585b89a8f) (w 0x19045848c0d1972 0x1b6434d8367104e 0x22f446b88cf0da6 0x1ee44d08d0f0d96)) (q (w 0x282444588269aa7 0x2c646a985cf03e6 0x233c2ee8baf1196 0x1bf428886f89117) (w 0x1a6c60f4a098c82 0x12e450483f49633 0x17742b88baf1116 0x19c4628703119e))))) (q (q (q (q (w 0x282611783d49117 0x7ac0b480d9166d 0x32e26a9c22503de 0x2c12246c3fd091a) (w 0x31cc2f886d5181a 0x1eac4d086c711a2 0x131459288c90af2 0x1154667848d0a6e)) (q (w 0x19041438639087e 0x2ebc2ac88270a82 0x23542b888d71116 0x1c0c46785dd1196) (w 0x234469d8067118a 0xf52143c7030d8e 0x19dc19f448d83e6 0x4341b38bd51117))) (q (q (w 0x1ed452087bf0ec6 0x303608c81d6960b 0x343a3e9c4cd0fa5 0x1f9c2e586d30956) (w 0x17c433c4c738f6a 0x353446484cd00a2 0x27dc25a84b907ea 0x1ee44d086d30c26)) (q (w 0x231444488c3119e 0x1fdc3d38a410c56 0x32ca2f8c8d518e6 0x2f04252882717ca) (w 0x7cc46288c908a2 0x173c2e584ab0fa6 0x19c4628c730be2 0x10fc3c945f191aa)))) (q (q (q (w 0x1446a585788f27 0x1e9c520862b099a 0x235c58c85f08fa7 0x15c41438aad118e) (w 0x26a450445f19196 0x5cc0b88bf09353 0x212c435811903a6 0xabc61c8b91044a)) (q (w 0x33c33584530c9e 0x8944ef8c68819f 0x164c0b88bf310d6 0x233c06784b91496) (w 0x1334464848d17e3 0x2b144138cc9098a 0x1b5c3b7861306b2 0x1d0c03388c50da6))) (q (q (w 0x26843fb8a410f7e 0x234436488bd0f72 0x123646987b50caa 0xcec529841d0db1) (w 0x1104221867f0e0a 0x15e400d81130c5a 0x6e26685190a3a 0x1864089ca4b0df5)) (q (w 0x354c435433b919e 0x147428181050232 0x12d425c84c507ea 0x2b1419d80cf17e2) (w 0x1b2445e88cf06b2 0x33c17687b68677 0x193c16c83cd1182 0x19c462866b0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x110625c8112819f 0xcec36c8613019e 0x22f403388c5119e 0x234c32a88d10d92) (w 0xd641ea8ac4819f 0x62c08e8c468677 0x32f4435884b1672 0x1b6430986711836)) (q (w 0x7cc46488c50676 0x6c46480cf0882 0x1a6c34e8b05104e 0x234436488bd091a) (w 0x1e9c3fb89a10caa 0x1ee43be87431482 0x233446787bf0f6a 0x19c46288891186))) (q (q (w 0x184646401b91a6 0x21ac25281ed13be 0x84c1038be51096 0x12ac4138c391182) (w 0x173c2e581f31952 0x19c46285f10036 0x231c38188d711aa 0x232c2b88287155a)) (q (w 0x33e25589f68037 0xf52143c02904ed 0xe041ea433b845a 0x110e2368b448883) (w 0x2d722b8c6130c1d 0x115425245f18346 0x266622489988d3b 0x85c59b811d104d)))) (q (q (q (w 0x2ce6224849e960b 0x2d1a576c4b515d9 0x11245f34b478972 0x2d7c1fa4b5d87d2) (w 0x1efa5f8c641191e 0x1840f64c1b9336 0x6144254c478952 0x32f611083d698e7)) (q (w 0x2e1a664c43f0951 0x2eb445e4b878c36 0xd9c44c8826975b 0x19ac30986d906b2) (w 0x200c58281ea999f 0x31e450082f110d6 0x2c165f288c103e6 0x200c59b821118e5))) (q (q (w 0x280458282f110d6 0x28065f288c118f2 0x18e4582c46d16a5 0x1904341868d0dee) (w 0x2b125f2c8cf1776 0x1d0c4d086d9199e 0x173c46487bf0f72 0x19ac50084510c26)) (q (w 0x30c425c84a7093e 0x22f4360864117ca 0x1b0c55688c70d8a 0x231469d86b911ae) (w 0x280636088d100ce 0x209c0f9821b1965 0x28043814be59952 0x14200dc8cb0036))))) (q (q (q (q (w 0x173c3da8a410f4e 0x280630b8d3680a3 0x17645004c738e02 0xd6444c4cb38e02) (w 0x22f408c833f0eb6 0xbd40c088bf061a 0xbac17287b68eb7 0x209c0f98bf507aa)) (q (w 0x230410288030402 0x1f4c3da47b7840e 0x19843c947d38b9e 0x19c3d387f70af2) (w 0x1bba330c62b11aa 0x2b6c6498baf1a66 0x19bc30b862105b2 0x1ed42e884ab13ee))) (q (q (w 0x231446786610eee 0x209c556864100ce 0x19043e985410a9a 0x133403388891186) (w 0x19fa330c8c711aa 0x15e41d7862d05ea 0x6043d387f7117e 0x173c5d487b502e2)) (q (w 0x1f4e3c387e08f27 0x15344138c7318b5 0x9943c98541155a 0x2354266866111a6) (w 0x21ac2e088c70e02 0x23142de88c90b8a 0x2c94369466180ce 0x190425c89f70c26)))) (q (q (q (w 0x27346458b528f27 0x13142bd843f0c72 0x235c3c98bbb1946 0x1ee43d389a11832) (w 0x21ac46785cf0f6a 0x198432088c90b8a 0x19c46285bd1196 0x3064556457b8036)) (q (w 0x19c46285c10af6 0x15ee465801b0cc2 0x42c4dc89911759 0x30ec28e479385ea) (w 0x33cc413810b0f26 0x1bac5c98c8906b2 0x29e43a18a4111a2 0x173c3df87b50caa))) (q (q (w 0x1e4e35288d3119e 0x1e4c2a08a790dd5 0x264445f47938d4a 0x22fa3f0c10b193a) (w 0x22f4317830d0752 0x209c3ad8bf30afe 0x2ed23adc2f50fc2 0x2cd23f0c1710302)) (q (w 0x13141a9869506b2 0x74c2be88bd020a 0x26843ad87e117e6 0x1d0c3b1871b0f4e) (w 0x173c3df87b50f72 0x234c3c988d7155a 0x1c0446586610af6 0x171443585c1118e)))))) (q (q (q (q (q (w 0x231400d85bd1192 0x171443587b700ce 0x232c03388c50036 0x15ee2a585d28037) (w 0x1ed43a18a4113a9 0x12ac46585d30f7e 0x16f400d859b18c6 0x330a330c067118a)) (q (w 0x1f9c2e986d30842 0x9d4602475b8f6a 0x1f862738cf68f27 0x222613a840d0c1d) (w 0x1c0a44cc50309d9 0x231436388bf8b82 0x38c61449b980ce 0x102436385c10a7a))) (q (q (w 0x26e64dc88c6939b 0x2e924eac28b0c1d 0x34ea53cc0e701be 0x6c4dc88d11982) (w 0x2d4e60a85d29373 0x2eb6529877f1a81 0x6a5dac7a30fb9 0x33e413b4bbb9982)) (q (w 0x19ac14582c1186e 0x1ee42e984ab0ce2 0xfdc20685191476 0x1aec30b86090c16) (w 0x1d6e583875a97eb 0x2aac1fb85191482 0x166c46188cd1906 0x16742f78bf511ae)))) (q (q (q (w 0x2eec132801b0b3e 0x26e446a88c9099a 0x301603388c51196 0x1b2430486630dfd) (w 0xd6434d8cb1158a 0xfdc20e86d90da6 0x268428e8519175a 0x174c3da87b91482)) (q (w 0x17bc46188cd0956 0x10764628bf511ae 0x1bf435a864f186d 0x186c30c8bd107ea) (w 0x30da37fc59b119e 0xb041fa8bd10d6a 0x19ac30583ff0516 0x320c37f86090ce2))) (q (q (w 0x233c20e8c050e02 0x167c2cd8067118a 0x6c2d0884b0b3a 0x23544dc84cd1196) (w 0x316c5dd82651192 0x1bc220ecbbb11a6 0x2b1635d861f072a 0x301668c8d1117a1)) (q (w 0x2b1460282651401 0x34ea500c01b0d76 0x209c50088d11776 0x10742a08aad0a9a) (w 0x107646589b90a2e 0x9c3da8ce718bd 0x1646a78a910e72 0x12ac27185950952))))) (q (q (q (q (w 0x232c63189bd08a2 0x10242de801b0b36 0x9da4dcc067118a 0x2e945a181711896) (w 0x280636385bd0b26 0x111c5128d3d0951 0x280426a84e307ea 0x280620485bd119e)) (q (w 0x289454880590951 0x14f41fa802d088e 0x174c2a08c61139a 0x10cc50087390f6a) (w 0x184409982910956 0x10244dc82651a56 0x166c46588cf0d8e 0x231420e85bd0036))) (q (q (w 0x2cf4556413380ce 0x232c228866119a2 0x23142de801b0b36 0x4cc463841d00ce) (w 0x26e61ff8cee8cc3 0x2314500c5bd0e05 0x21aa5a1c41d00ce 0x5c469681d50332)) (q (w 0x11943ad4c0580f2 0x233439c87b50ba6 0x13242f788cb1186 0x166c46a8133118e) (w 0x2d0c35d88d70036 0x1236583848c982b 0x103425384ab0ba6 0x2fcc602886b18d2)))) (q (q (q (w 0x1b2446b88bd182a 0x231c4658b430d76 0x5c446a86610266 0x6c2cd84c50b26) (w 0x107403388c50b7a 0x16942d18bac982b 0x8741fa884b082e 0x21ac59b81eb09ba)) (q (w 0x164c0828119104e 0x2904602851d17aa 0x230c46688cf0e72 0x2eb646285bd0b36) (w 0x19c460cc28b04ed 0x13741fa86190c1a 0x30344358b370136 0x1e44678c050b26))) (q (q (w 0x16f424f8447094e 0x1f2464f44dd917a 0xfec37d877f0d36 0x147428c811b0832) (w 0x174c26e873d1476 0x22f45d687b50fce 0x2d0c35d86c911ae 0x232c253849f088e)) (q (w 0x10742de801b0b36 0x231c03388c50bde 0x305433082650266 0xfd4278875a8237) (w 0x11945fa88d71906 0x28ec52087b90ba6 0x46c1fb83ff0a32 0x232c46188cd119e))))))) (q (q (q (q (q (q (w 0x23142f7801b0b36 0x99409988c700ce 0x182208dcc150cc2 0x12e446b8b03091a) (w 0x268428c83f717ea 0x174c3da87b91482 0x166c465811b0956 0x231420e85bd0036)) (q (w 0x99409988c700ce 0x46e60a88d50cc2 0x4cc08d8cdb1559 0x231420e85bd1196) (w 0x34fc20e411b80ce 0xfd2099c11b15b6 0x4cc69d441d88ea 0x275208dc11b11a2))) (q (q (w 0x1ab41fa8c3707fe 0x19c43278bd10d56 0x4ce37f88cf0cd6 0xfd4246c6ab0df5) (w 0x166c46781330972 0x231400d811b190a 0x2eec4698c5b00ce 0x4cc3608c5a8267)) (q (w 0x46e08d8bbb11a6 0x1bea099c4ab1735 0x1b740f544dd8d4a 0x21ac381818b15c6) (w 0x7cc10d82051182 0x13c62de8bc1104e 0x21aa330c4cd0a39 0x7a236ec5c50f6e)))) (q (q (q (w 0x288c4d446ff830a 0x1ede03481ca8eb7 0x133428c48cd974e 0x30cc4ef8c8c919f) (w 0x230410388cd10d6 0x1b740f987031872 0x212c25e8ca9104e 0x6c2cd88c90b42)) (q (w 0x232c08d8067118a 0x232c08d8be51006 0x81c3ad88c08dbb 0x1d6e0f98cc510d6) (w 0x209a466c1f3198d 0x23142de8bc10eb6 0x1b74466884b00ce 0x232c00d859b0236))) (q (q (w 0x1d6c27888028eb7 0x231436e88cd1096 0x6c2cd88cb00ce 0x13345de401b8236) (w 0x4bc0f540678216 0x15e453785208237 0x13841fe853489e3 0x10ac6478aaa8dbb)) (q (w 0x1ac4377475b87d2 0x1bdc4c486ea9007 0x23360848b7e9097 0x1be2468c6ad0df5) (w 0x11e433549a98d5a 0x185c30449df87ea 0x2b8e07484ea955b 0x193437b86e30cd5))))) (q (q (q (q (w 0x2d0e19883d49607 0x1c0a5d6c3310df1 0x25c0f74bbb8d7e 0x2f460bb857c9783) (w 0x9125f2c6bf0de1 0x14f25fac02d01c6 0x195c46f4c058816 0x6144474c1591da)) (q (w 0x30ee10988e49873 0x18fa625c37111e1 0x140c4e24c5b8bb2 0x3186559840b0a7a) (w 0x239261cc1871871 0xaa41d94c638422 0x5e40be871098d3 0xb6c16e870c990b))) (q (q (w 0x5ec0bf870e85b7 0x32262d08c1685bb 0xda61da83690791 0x23a4006800b111d) (w 0x32360ca83b09917 0x324e47686591179 0x3276218843713ee 0x2ea260cc0291831)) (q (w 0x1c6454ca38b42 0x32a632f88bc9917 0x330e2de8cb191be 0x33166a485c11961) (w 0x1b8c56d8c7b1611 0x2fc466286e38c2e 0x324c47489f70c82 0x19043718bf098f7)))) (q (q (q (w 0x1b8e64988e913ee 0x1c0a662c6411925 0x1b8c6628d491972 0x31ec6498c9d11d2) (w 0x143428186908dc7 0x23ac32e88bc98f7 0xfd45d78cb09973 0x32e436085d918f6)) (q (w 0x324c64e88e90dc6 0xfd42868d2e8dc7 0x23a464e86e3096a 0x18fa371cca911be) (w 0x176463d4c9d95b6 0x1b8e3718c929973 0x26ca662c50309d1 0x1b0465c4cc78f6a))) (q (q (w 0x233c2668a709973 0x333e52789b294e3 0x339e2ca80e70b21 0x173a53fc10b14fd) (w 0x140c5d04cef8b36 0x176c34b86cc99ef 0x286e50d85789a23 0x34662c08a6f0a31)) (q (w 0x18fc31d846f08b1 0x15b41f5856e9a5b 0xc8e3e983228adb 0x23922b7c8e91915) (w 0xf623e9c86d0402 0x34be1758c8b871e 0xf5a69bc38907a9 0xc441d74d3b85ca)))))) (q (q (q (q (q (w 0x34f60c681c88623 0x15642a68b0f11e1 0x34f607b8d3c961f 0x34fe0e580d9039d) (w 0x352e04a8091111d 0x353e44789eb19e1 0x354e1d880e50759 0x35561c4838f0add)) (q (w 0x21126abc17503a9 0x2542504d598422 0x292c2c944a18816 0x357617c867a9ab7) (w 0xc4a6afc4b9093d 0x2b1c1a04d61865a 0x1bc434d83590cf2 0x2fd429e4d638dd6))) (q (q (w 0x99c5744d658a6a 0x359e30486110c26 0x35a607080270491 0xf2a6b5c46b0985) (w 0x28c41e649f593ea 0x35be44c853c9adb 0x34826b8c0e10491 0x35ce2cc85950a0a)) (q (w 0x270c2534d758852 0x29ae0988a6a9387 0x1a626bbc9a10da9 0xd846b64d7989c2) (w 0x311e04c8c469adb 0x1824308829104ed 0x35f625e88109af7 0x86441a4d7f85be)))) (q (q (q (w 0xee410783ca9b03 0x2acc281853c9b07 0x12f44094d858816 0x6745734d8785be) (w 0x18fc1f1863895cf 0x362609881ea87c7 0x21526c5c4370c1d 0x4c44124d8d8b66)) (q (w 0x10243084d8f9066 0x12a46ba84a49b23 0x364e0ce81ec9aeb 0xd4a6cac4091af5) (w 0x9ec12d828d062a 0x11e42dc4d9799ca 0x366e37d86f91b33 0x25ea6cec2f90cf9))) (q (q (w 0x1f6433e4d9f954a 0xcf617c833c9b43 0x2e926d1c32d0df1 0x270e2048b411386) (w 0x149628185251389 0x183a6d2c2e707a5 0x2c7418a4da78812 0xa401586109b53)) (q (w 0x36b627585989b57 0x36be0c585b30b29 0x36c609a812f1415 0x307427585050b29) (w 0xc00481429b67 0x36de28284ea9b6b 0x25a26dcc26b12c9 0x10045954dbb8d2a))))) (q (q (q (q (w 0x16ac6248d5a9657 0x185c3054dbd87d6 0xa3428686ec9b7f 0x37063058ce319c2) (w 0x9ea6e1c09b1569 0x10b420a4dc58c06 0x3726310866a9b8f 0x1bea6e5c6470df1)) (q (w 0x33b45db87030b06 0x31ec35286911b96 0x17ac5674dcb8d72 0x1e0c3ea4dcb9b96) (w 0x2dac37583290bd2 0x1a440748dcb0dde 0x1e0e35c86a50d26 0x372e31d846f0c7d))) (q (q (w 0x216042808b0ff9 0x21443a80811019 0x36e66dc88e4810b 0x20226e6c1190a39) (w 0x373e4898871040a 0x23dc43a817310a9 0x374e322863a9ba3 0x7cc06289e71b9d)) (q (w 0x375e08c8b7e9bab 0x3766486808b10e1 0x25dc00580070f65 0x2c00388929bb7) (w 0x13345d448939202 0x224e00688929bbb 0x13b2578c5c515e1 0x1e226efc58b0a0a)))) (q (q (q (w 0x3443f80070016 0x144435b4de190fe 0x379637e8de38df2 0x1c005800d112d) (w 0x1fa436b4de7922e 0x65c0cd88968fd3 0x37ae07485989bd3 0x10426f6c40d0065)) (q (w 0x176430844118f9e 0x19246f18cfa9bdf 0x37c61118c5c9bc7 0x1ada6f9c50509d1) (w 0xfc0b34b339666 0x17ac2dc86f6807f 0x1bde2f683f107e6 0x22a26fac3290759))) (q (q (w 0x37de47e819b032e 0x36226fcc6410cd9 0x65c6c44dfb830a 0x12b42e94d898b86) (w 0x37fe0e682389bfb 0x7c2700c313075d 0xec2701cd71013e 0x2b4c70042a38546)) (q (w 0x7b402d83b09c03 0x35a41d74e058336 0x1e843304d6983da 0x30c23b80768f43) (w 0x38146b44e078176 0x5b43eb81649ad3 0x5923ebc123007a 0x4740f34e09852a)))))))) (q (q (q (q (q (q (q (w 0x11ec03a4e0b832e 0x3442706c1c50392 0x17a46014d118d82 0x162c6f94e0f87da) (w 0x384634986970d86 0x6a690c5111a41 0xa4c3364e138cb2 0x2e6402f83ae9c2b)) (q (w 0x2543c44e17865a 0xbbc6f04e198122 0x10c0b34e1b85d2 0x1be469086fc9c3b) (w 0x387e30b866c9a43 0x388643a865f10d5 0x197c43a4e238972 0x21fc7118d209c4b))) (q (q (w 0x1ac437c4e238c9e 0x38a632a88809c4f 0x16e42858e2b980e 0x2b4a716c8830ae6) (w 0x38b443c4e2f8fe2 0x19c43108a4b1922 0x33f423c86b110fe 0x38aa716ce270c82)) (q (w 0x38a2715c87f1312 0x306c2e74e298d76 0xe2c41088710432 0x1bb42a08cf306b2) (w 0x1ac443f8e290dd6 0xb64332887b0b36 0x19044418e2b1c5a 0x1ac467e8e2708f2)))) (q (q (q (w 0x1bc437a8e149837 0x19c270ac62316d6 0x2624714c6230526 0x1bd43354e2b90fe) (w 0x38544c48e2b0dda 0x220a70ac62310fe 0x19744354e2b8caa 0x385435d8e2d9102)) (q (w 0x220c32c886a9c2b 0x1bf4718c64110d7 0x385660d8de11c2a 0x18ec31c80630555) (w 0x2f9271ac6411c67 0x13041fa4e37870a 0x266e16c899a9c73 0x331271dc1950b25))) (q (q (w 0x191c6504e3d99da 0x115403f4e3f8892 0xfd45e284df0f12 0x21fc20683ff1c7e) (w 0x1bf226fc5d90d82 0x137c7104bc5984e 0x1fd62a987f489bf 0xa9c6bd8cad1bc1)) (q (w 0x1b0430882910006 0xa9e26f8cd30bb2 0x1b0434983070555 0xaf46f086938d5a) (w 0x176436086110522 0x38fe15384df19a6 0xa9c2ec825f0d25 0x1a4e711866e854f))))) (q (q (q (q (w 0x38fc1538de10576 0x176436086110522 0x176457f84df19a6 0x137e03081aa854f) (w 0x13c271fc4510949 0x154c4144e41899a 0xe045f24e4391e2 0x152c2a988369c8b)) (q (w 0x210c2a6896a9c8f 0x15644194e479c8e 0x3a418a4e49928a 0x2542345c32d0d16) (w 0x24c2724ce471c92 0x20fa725c8310a9a 0x25a2726c9670a9a 0xc52727c8410a9a))) (q (q (w 0x39461aa835101c2 0x1d2729c54b123d 0x73c37e805508fa 0xb9c6f04e558392) (w 0xa9c4424e5785da 0x19845da867e9cb3 0x1b0c6bc4bb5899a 0x34760fa8d1c9af3)) (q (w 0x110c2b585c1093d 0x15b272dc50b1312 0x2aac38085c10dda 0x19ac1e785b30dea) (w 0x397621b83e91552 0x234c5c9865d12f9 0x19c46e483cf0dea 0x25cc4c48e5b086e)))) (q (q (q (w 0x25c119456d8ada 0x27142b685b30472 0x396c1f48aab0a16 0x25f211cc9731312) (w 0x1baa2b6c6bb0cb6 0x17b41f985e90ad6 0x10bc02248d387da 0x1ff410d887a9cb7)) (q (w 0x1acc1fa49e793ce 0xb94175856e9cbf 0x398e07c816e9cc3 0x287a732c6b507e9) (w 0x398a50fc3b90426 0x223a733ccf3071a 0x5ba734c11d0246 0x39ae31484370876))) (q (q (w 0xfa4736c3ef0ad5 0x2c4e2f38b129cdf 0x177258ac5e71629 0x149c67b45dd8bce) (w 0x377e0738dde99ef 0x34aa513c5bb144d 0x197c68a4d2b8d8e 0x33e635f8cf89a2b)) (q (w 0x36c24dcc6bb1371 0x17045a04db18272 0x35561bf8d549683 0x36ba6e7c9e71b9d) (w 0x8ac69b4daf8b7e 0x34be1178d2e9ce3 0x38626e1c5c51b85 0x4947344e19812e)))))) (q (q (q (q (q (w 0x303e35f8c0e9cd3 0x308a614c5c11851 0x17146194c238d56 0x2ec62df8bb09867) (w 0x29aa5a3c5c1168d 0x17042504a6b8b86 0x1f5600687d48943 0x36126e4c4b91b91)) (q (w 0x48c6f84d858b82 0x17862f385e09be3 0x22ea5c2c5bf1709 0x10c43ad48bb8b82) (w 0x1b762e086dc8eb7 0x378a623c5c5188d 0x15346824de384be 0x11161ee84449a0b))) (q (q (w 0x3752659ccb319b5 0x17044e14dd583a2 0x36f61f98dbc9387 0x399a3ebc25b0fad) (w 0xfa44004e6784c6 0x341e2ad8d069003 0x35d2670c6bb19c1 0x140a24d758b7a)) (q (w 0x1b1c61441418282 0x2da62de8b68828b 0x1b72614c6c71b21 0x1b1c6ca46dd8d86) (w 0x148e29185249b23 0x2002292c0050fad 0x1b2c68347d78b7a 0x335e1f48cd69003)))) (q (q (q (w 0x232630c5c118c1 0x224a046c70b0e42 0x9c63a47219202 0xc00281a49127) (w 0x31d65d683d49203 0x2407b81851c19 0x341e2e18a0481ef 0x6a26cac5c50e05)) (q (w 0x11446ba41a98006 0x1fec25688549ce7 0x39de23584589ceb 0x3092736ce6d0985) (w 0x179c73cc3f10bd6 0xdf41bb8c369cf7 0xc54002827a9cfb 0x17a42f5866c9cff))) (q (q (w 0x3a0e2e9887a9d03 0x46a742c6a50dd9 0x18c3834e87830a 0xfdc21f8d189d13) (w 0x8344284e8b894a 0x3a3e0c381ec9d1b 0x7aa748c8b3176d 0xaec1554e93824a)) (q (w 0x3a565348ca100c6 0xf52076c0ed1375 0xb046404e978442 0x3a6e04d8b2a9d33) (w 0x1bb474ec32d06a5 0x343e04e9f8d7e 0x25ec750c0070016 0x104620886109d47))))) (q (q (q (q (w 0x3a9600184550e0d 0x3a9e4a986611289 0x163431c4ea992d2 0x193c3494eab8c82) (w 0x3ab606f81a68d27 0x2a8c757c7f1075d 0x9ec1a74aa384be 0x2ca21a7c00501be)) (q (w 0x6ec64d4b2985da 0x28ce0968a329d63 0x19b2759c64f0cdd 0x1a6c6bb4eb58c9e) (w 0x3ade32786fc9aef 0x3ae63278b331355 0x92a75dc2bd0759 0x179c003800b001a))) (q (q (w 0x3afe18087d49d7b 0x1dc2760c00d0489 0x1840d347478e8e 0x19823b8cd530762) (w 0x390c4704ec38216 0x6846f583ae9d8b 0x3b1e2de85989bd7 0x3072764c6c50d29)) (q (w 0x15047224c1d88ae 0x3b2e01783549c8b 0xc3466c802d06a5 0x9bc75f83529d9b) (w 0x1643c44ecf805a 0x14fc2158b449da3 0x273c6f14ed38a72 0x16343b84ed5854a)))) (q (q (q (w 0xa401383549daf 0x10cc21886f09db3 0x3b7620084a29db7 0x2082768c0271da1) (w 0x9c475f4edf825a 0x3b86364835306aa 0x22fa67fc6c319fd 0xa9c4414ee38d86)) (q (w 0x4345744ee5910a 0xcfa574c3670aa6 0xb9c75a4ee785f2 0xa341a58ebd072e) (w 0x301c304860f0662 0x1af429585330de2 0xe1475e434b8c2e 0x37045a6452b86f6))) (q (q (w 0x363a299c61719c2 0x20925a6c517026e 0x2092670c12f026a 0x1c41d800b001a) (w 0x150c4dd4d8f9076 0x11a415c8285084a 0xf2c1e689b30ba2 0x1ddc3da80ab015a)) (q (w 0x2ae39f87390e46 0x3400580070f85 0x1c12340ad92e6 0x17044994285801a) (w 0x1c44e44258b76 0x11a649c800d0016 0x25ce32e865912f9 0x278c6e0c17310b1))))))) (q (q (q (q (q (q (w 0x19640564eb583aa 0xc5c07f83351dd3 0x8e632c823881ff 0x2419a80dd1582) (w 0x8e470143178332 0x240068199062e 0x142c00d80ff000a 0x240318dac81ff)) (q (w 0x3fc694819f055e 0xfd421585b90462 0x15b449e40ff8a16 0x3fc72e801b0cb2) (w 0x1bec28583f50856 0x1ae435e86bf19e6 0x199437686f30e02 0x17ac320864d0cce))) (q (q (w 0xbc45f183d50df2 0x338a07fc3d305ce 0x2bfc77442398c2e 0x2c0038c37048e) (w 0x17b43588ebd001a 0xf4c1738be301fe 0x2b432c8c3681ff 0xcd63ed873c862f)) (q (w 0x24ea2b6c6b91d09 0x6046e04ac18cae 0x370632a89029b5b 0x193c05686591881) (w 0x3fc1c8838b0c82 0x3fc36f86f91883 0x380e32e878c8dbf 0x1c72ec65d12dd)))) (q (q (q (w 0x3fc1c8838b1c06 0x3a1472e800a9d0b 0x3a1607f838b0722 0xe447428e5d0019) (w 0xe0411c80ff0716 0xe2c1c88ebd0dbe 0xe441c58c3701fe 0x1b944d546df81fe)) (q (w 0x1b7c17380ff0cda 0x42441946df9882 0x16844524c378232 0x22a2620c7bd1152) (w 0x3976005800d000e 0x3a16108820d0ff1 0x73c0e4805500e9 0x5dc0c088449dd7))) (q (q (w 0x3bbe0ba884e9ddb 0x20ac437810b11f1 0x20a408588e09de3 0x8044094c37986e) (w 0x2c00741fd83fa 0x39764b18e5c9de7 0x2c00680070f19 0x346ed4ef592de)) (q (w 0x23c413589809def 0x3bee25e86709df3 0x3bf62168437144d 0x289e2148431144d) (w 0xf5a77fc1190681 0xa946e94f01844e 0x3c0e15289ce9ba7 0xf22782c02703d5))))) (q (q (q (q (w 0xd52783c36103fe 0x4ac1234f099d9e 0x32446414f0b8242 0x3c3e4b18f0d87ea) (w 0x31e459684c105e5 0x2b6c23685b91922 0x190457f8c9b0c7a 0x15cc12f825b12c6)) (q (w 0x18e2788c6ad0d6a 0xaac33584550c02 0x1ad4788864115da 0x2fb41a8825f12c6) (w 0xcc412d8701065a 0x24d42de89531562 0x25a2788c8cb0cbe 0x265c1224f138d5a))) (q (q (w 0xd441a9802d1c2e 0x3c5619687010662 0x39147544f119e22 0x1112722c6a90c2e) (w 0x15142be858108c6 0x25a475484cd0a9e 0x1ab44a9894512c2 0xb5c14f8e4512d6)) (q (w 0x196417888130102 0x1cec39e8a6d1476 0x16f44a981811322 0x21ec32f89350b82) (w 0xf4c0f981df05b2 0x232c3a98f1107aa 0xd44133825b17da 0x1c041968353020a)))) (q (q (q (w 0x111678a88fd0662 0x166c2be84cd1e25 0x47c4548069039e 0x7fc0fc883710b6) (w 0x2041ea88131226 0x6044c881d903e6 0x16f443d894512a6 0x41419985c50b82)) (q (w 0xcc41a88353005a 0x7222a2c32d0e02 0x5cc0f9885b0b66 0x22c0ec81d702e2) (w 0x153e49a887b0b8e 0x4942df8e491d51 0x41419986ad0a9e 0xcc4380832d06a6))) (q (q (w 0x254c0458d428a9f 0x350e2e185bb10f6 0x24d46a186b10a9d 0x1d043d187ad0a8a) (w 0x41478a88fd088a 0xcc4196870106a6 0x197c46544459196 0x15f42ea8baa8a8b)) (q (w 0x3c3c1fa8a99175e 0x190464d8b2d0b36 0x2ac432e896515da 0x171443d88cb12c6) (w 0x17044a28969099a 0x1ab435a85bd12a6 0x15162a289350d36 0x21c12182fb0f8d)))))) (q (q (q (q (q (w 0x19f432e86590112 0x1d0c3ed81d90cf2 0x1e022a7c7af0f56 0x60455c441b8836) (w 0x254c2e2887b02e2 0xb441a047818b7a 0x1cf43b48715074e 0x197c49a47c78e76)) (q (w 0x106a3c0c7811573 0x3aa4290824309f2 0x1f6451d84630cf2 0x1cf42a7857d0b02) (w 0x4645f984cd0e76 0x17042de894512a6 0x197c32e8659126a 0x249c35689690f02))) (q (q (w 0xcb434d88a712c2 0x7cc22288e51196 0x2ae220dc33107aa 0x13e643d84458b8a) (w 0x2a3a20dc8cb0836 0x2ae22a7c2df0102 0x13346ce47818b82 0x350e57689f69757)) (q (w 0xfd45d785ff1671 0x2bb46a18641165a 0x17b42f486ea9b3b 0x197c32c893c9c8b) (w 0xe341ca84689e1f 0x3b261868ec89e23 0x38fa5a7c25f169d 0xb040604e3f8b7a)))) (q (q (q (w 0x166c0e54f138586 0x3c6604081d49e2f 0x61c5054f1b8302 0x35a40f54f1d83da) (w 0x4a41aa4d698312 0xd743894f1f84ea 0x624619436586ca 0x3c8e0c68a0a9e43)) (q (w 0x2972792c18d075d 0x25455a4a5d830a 0x3ca62288ce69e4f 0x2d62795c28b19c5) (w 0x11445f04f2d830e 0x3cc622984a49e5f 0x185c5c94f338122 0x190c224863c9727))) (q (q (w 0x4740c281e69e6b 0x1a6445b84e89e6f 0x3cee13383429e73 0x1bba79ec6571299) (w 0x2b5279fc6a90716 0x186c6fc441f883e 0x1bf463c8c909e83 0xafc0e24f438c9e)) (q (w 0x3d1e63c8a4a9e8b 0x1a8a7a4c5a117a1 0x19544a546a389ea 0x3d363208e1e9e97) (w 0x19343118cf30de1 0x12ac5cb4f4f872a 0x3d4e2d08a1e9ea3 0x1bea7aac2131289))))) (q (q (q (q (w 0x8946454f578662 0x3d662ec82389917 0x3d6e34d8541180d 0x17646698baf0a65) (w 0x3d763098efa8a67 0x33cc32184bf178d 0x17bc4a48a770de2 0x1a6c6ae4f5f8d76)) (q (w 0x14ce35d85329ec3 0x3bea7b1c2f11df5 0x19744634f6594ee 0x19bc24787249ecf) (w 0x19042ec8e950c72 0x196432f894d1262 0x1abc5764f69918e 0x19045e3884b1ed7))) (q (q (w 0x252432f8a771262 0x19fa53bc94b0d76 0x1f8c121867b0d46 0x1a8e38687130e96) (w 0x1d2e32c8a771299 0x350a3f1c5d90f05 0x1bf42da8c910c32 0x197c4a689310c82)) (q (w 0x252c53bc9490cb2 0x25327b7c65d1edb 0x19743a54f718cb2 0x3dce5bd8b2c8e97) (w 0x3dd604480870e1d 0xaac02d85ff0945 0x3cd45d784490bff 0x2bb412f85bd0b72)))) (q (q (q (w 0x14445998d9d1a86 0x24c432086fd0df2 0x197c7b48a77129a 0x252c46389490cb2) (w 0x1d2c4634a779ece 0x19ba53bca771a87 0x30dc43b4d9d8c82 0x1a5c0738e109ecf)) (q (w 0x2bec02f8d749c23 0x1afc6004f698c7e 0xaec160863c9803 0x19c43288cea9eef) (w 0x12fc71c4ceb8cde 0x2282675cceb1c73 0x3027bcc2ef05d2 0x27741d24f7b80de))) (q (q (w 0x1ddc39c87671322 0x2e827bec1810796 0x1a541a985830a0a 0x32425d0c3030d5a) (w 0x29842b684dd086e 0x3e0632e894a9eff 0x32b27c1c59b1611 0x2cb2656c6c90bb2)) (q (w 0x13043384f858982 0x1b245e14f878c32 0x3e2667786fc9787 0x2cca59ecc911679) (w 0x325a7c5c6f9184e 0x159c5f24f8d9f0a 0x231a7c7c3870c3a 0x278a7c8c9310cbe)))))))))) (q (q (q (q (q (w 0xc3c6784f938116 0x3e561bc8e6299e3 0x23ba7cbc06f039d 0xbfa4f6c91d13da) (w 0x16f44a047598eb2 0xb7c57e4f9992be 0x174c25688749f37 0x1dec39c8a0f181a)) (q (w 0x20461f4f9d8eee 0x19f261fc2df06c6 0x99c16b4f9f899a 0x4141d88355053a) (w 0x1d0c0ea81d702e2 0xec27d0c7010eaa 0x14472c4fa38576 0x2c12283569f4b))) (q (q (w 0x1c0475f800d000e 0x152c25689409f4f 0x3bea7d4c5cf0ba2 0x6c41e44fab8c36) (w 0x283c3bb8bf30b9e 0x6c63b08a2b0e82 0x60e38587330305 0x3034434808b1f31)) (q (w 0x1cce15e83b08e17 0x3e661ed83df0a41 0x1d62165c2cb0035 0x2042068c24101a2) (w 0x1d6604080850b7a 0x1bc27d6c23912e5 0x1e2a7d7c7010c46 0x3ec62a48543095e)))) (q (q (q (w 0xd7c7d9c2e30799 0x3ede32c88829f6b 0x3ee608c8a4517e5 0x324a7ddc65911d9) (w 0xf0a7dec56f054a 0x351c1fd47478e8e 0x12c42ce85fb1a8f 0x2e6c2e7851f08be)) (q (w 0x742ba854119e6 0xd0c6e6851f0b9e 0x1ce438a8a3b0f6a 0x117e2a081190e7a) (w 0x6c152827512e5 0x2d9400383550762 0x27fa7dfc7010252 0x192c31e4fc18102))) (q (q (w 0x2a141538a808c97 0x13142a08bf89f87 0x1c043548d270dde 0x21142df88589f8b) (w 0xfd431386f09f8f 0x3f2e5b88c0c9f93 0x2e4a7e2c38d1f89 0x1f644b2867d0d36)) (q (w 0x2dfc39d83590cba 0x3f3608c8081181a 0x3cea7e0c2df1f81 0x4a44544f3b85ea) (w 0xebc1a981911f9f 0x2ae27e8c701154e 0x316c6b04fd38b7a 0x3f564ad89591726))))) (q (q (w 0x21a460680810ff5 0x173c4da8d569faf 0x29344268b6f11c6 0x173c2a5881c9fb3) (w 0x39d42bd4fdb9f52 0x185c4754fdd90ca 0x152c0ba8ddc9fbf 0x20743fd88111036)) (w 0x1fc3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,46),(15,67103352702715123545047175),(31,65289410570967669760229511),(40,1282437145588709876344517400990511179273355296),(51,284753715345052483775252078606),(62,29319845722916825407619104),(63,133606435250378),(66,927828394320977935),(70,1582191371073917348503010435743750),(85,214768032062890090241803503869556212477074084810858510),(86,1053941280395296874),(103,15772483665),(104,282270278373146871828672757766),(107,534854176828936409132123234440),(117,64383048328715367900954771),(118,136125575894832257351907518491613175422997),(123,54710239738186688332193936),(127,16711688376),(137,134155721203912),(141,8191178615430451511443),(153,63169953139549035506647062),(160,963870386419859607),(162,1040450275608510671),(193,1825580289944514897476308764278790),(212,981886983818403975),(216,51675705947773902220299130318660821021),(254,79167052046361),(284,9187586561224450949288),(285,80273610948643),(289,194620672491619),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(296,14905419600110310195234),(297,92918531571846),(298,95117554827398),(299,99515601338502),(306,16242262243),(310,10847144912192706764806),(315,100066833784966),(316,126456052383911),(317,126455112851590),(322,8412526040113959207050),(323,100066833784975),(337,102815948292235),(339,1094503917570736158),(341,102266125508746),(342,128655344107691),(343,128654404575370),(357,3288653839),(365,117269494144196338226946082),(366,122407096840658888262115334),(382,11289920813158069854226),(383,11289920815357093109778),(392,133603213394067),(393,1089971177462849682),(394,1089973376486105234),(395,128654941454504),(396,869297543963713689),(401,62476170255734852596722090179832643650),(410,3039519),(413,106115221397649),(414,11437499272096421175334),(421,9187519002831255437463),(423,69520023853916902279831699),(434,123617129618052973334986786),(436,11806208973589042167833),(497,1058470170803519626),(499,14794739153262386675778),(509,12027736546106405347334),(513,9076622340864785719446),(520,74357461319992925412966534),(525,1103504517205762144),(526,1067478470241165512),(527,16617155289764583561958757454873444358),(530,122609975640142),(538,313095504809186275352175777794765800718471),(544,136902151168160),(545,1026942225639629000),(546,122606217592879),(557,1067481768373346442),(559,14413752120636199916629617612673743210878004560072611748634641),(564,927840490828922958),(568,62871706699349633019265160),(582,16309256405),(592,7933036814230610911367),(616,995415927796752562),(617,12470512453668838203410),(622,16712098012),(623,8043694749126906568850),(632,27808651550416138681237526),(636,122601989333022),(657,8412692696942356586638),(658,55616823422433217888854151),(661,1121521114201645228),(665,616567590478675642388062003382),(674,134705141162080),(679,19647110815760756311769105),(694,136905507012792),(695,819754099772031030),(696,1108012515215065193),(701,12987052816778589241376),(723,247616118703174372530829410332),(726,1026942225773822109),(740,129757875929257),(747,1621353595046060072),(749,15705358563),(750,16577749207),(751,136355885244595),(752,1090000867430719627),(760,8966176086144348250251),(767,4726373434563204095487767806836907),(778,1621353597059530792),(788,1117020816129196200),(805,1058458625931321514),(816,12618090910408166268950),(825,1062977069368320145),(837,134704335896755),(841,96768634372126),(846,8670969628123867496587),(848,133605831139541),(849,503637843795665278203456558679590902759458),(859,1117027414004367540),(878,8966104026902922125513),(879,2040001),(880,8670996651920655474888),(881,14564114486),(891,15369715868),(895,67101286662874168734933134),(898,14351864145614343323654),(899,69521425946094037854437510),(900,14499438098204019736582),(901,47524931439049976576425475449230188573),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(907,3481903),(908,1932097572630560800),(909,3547451),(910,1860050425496748082),(912,837768498281513018),(913,3481873),(914,16309346526),(918,3449113),(919,3514649),(920,3547417),(921,130304678666394),(922,3416349),(923,3514653),(924,3383583),(928,3514655),(929,3547423),(930,259998239548003133278107533346),(931,247606446115881701997610811420),(932,14499591248083033849922),(933,136903559659567),(934,16309272759),(936,5866722219609308266574),(938,3547439),(939,3186995),(940,67403444263210696227151887),(941,999918978607997129),(943,1896046233139855382),(945,3547447),(946,11548112178695171801122),(947,3383611),(948,3416379),(951,13872496542762679066649),(952,8043694749677467713692),(954,80273610948675),(958,3547457),(959,3187015),(960,122609975689263),(961,136905507037410),(962,14647165200672710262850),(963,14942313105852063088706),(964,711649014735487006),(965,15052993570294320398402),(966,1035908187906162790),(969,9076838540037728952455),(970,262466865186225991416331452422),(974,2810177),(976,284755528881373903497283764246),(977,3514711),(979,3383643),(980,2842911),(982,3514715),(985,1089951383434608754),(987,8117288054694580723851),(989,8191286701821508403339),(990,702641815480746012),(992,1116972981198831736),(993,1053922586415644778),(995,710595718614070529746301829142),(999,1108012517094400166),(1000,3579060201952221806617),(1001,819741997224173593),(1002,1026919683100868776),(1003,8486488679886492393677),(1004,3416435),(1005,3449203),(1008,8966117539901095518355),(1009,136905507037415),(1010,11806208973589243494429),(1012,36574286124867380446691360),(1013,121509995192496),(1016,128654404575387),(1017,1562766664964194318),(1018,4464634531228745654297),(1019,3383667),(1024,9187518998433074962585),(1025,1121531561642492085),(1042,684627416971264024),(1060,1896081970556502072),(1061,75264709168102998246457553),(1076,86441553801710807428620317),(1077,15704768542),(1092,9076843046386135392391),(1093,93696068076206599713513494),(1095,819735405792378934),(1097,9076798001593969664135),(1099,864771402066083904),(1100,1089990971155439762),(1102,927821796849270862),(1104,963869287847886934),(1106,981864992377716826),(1108,80273610948704),(1109,7822338331537795268742),(1111,9150621013832518705352),(1113,1108019114164330709),(1115,1108019114164265138),(1117,9076770979996071747719),(1119,16510542031),(1126,16926990841650492131713038),(1127,12618090910408166268998),(1128,16309256373),(1129,1121531562515153048),(1152,837756402579759239),(1209,15705358383),(1220,125359158403281),(1221,999912930287362190),(1222,2629919),(1223,1116998272918749241),(1224,10551947470165694996502),(1225,5801383230797183359292692140400662),(1226,770202407363797126),(1227,102816283811987),(1228,8670969627573977489550),(1229,1950155949793017888),(1230,1292568830941724704),(1231,12550815771),(1232,3449209),(1233,71334297747781722267123744),(1234,36574286156377732283760672),(1235,837722313356206107),(1236,16309387445),(1237,1999021),(1238,1026940026482163865),(1239,1544752266454679566),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,2892063),(1243,3088695),(1244,1121523315976560841),(1245,2028448957264014187371642338213922),(1246,1058466873409683663),(1247,8966117539901095993546),(1248,932325396946477102),(1249,74357461329000674490499214),(1250,68916963049800271264268430),(1251,1026937277300465809),(1252,8412670174545636294795),(1253,9076892561791169773625),(1254,1040450275608486035),(1255,133603213631658),(1256,8191075032089131901070),(1257,2482463),(1258,9076843046385531363497),(1259,86441553801713007995387935),(1260,708131022280062442320593084447),(1261,9076626847213796139155),(1262,1107986675684237335),(1263,8560316192426536075464),(1264,609135416291447883923727786119),(1265,10551947470165694996494),(1266,86441775180659589822799886),(1267,86871082803233),(1268,871575682010008341325995057232),(1269,1094477525801844870),(1270,767595971453391901467280293926),(1271,609135416291474911569611726998),(1272,10551974489564368805902),(1273,16375980203),(1274,19647258443765338347929626),(1275,15772483792),(1276,9187586561773468582041),(1277,1121531563454644402),(1278,15772434634),(1279,19647258394216945615552526),(1280,16510574799),(1281,1121531563521802441),(1282,15503966423),(1283,8191322730618527359118),(1284,106115221364881),(1285,963850593868234838),(1286,55314591967526261657600136),(1287,3514721),(1288,2892097),(1289,1445708812874547232),(1290,106115221495968),(1291,1292586425543950368),(1292,707150362641645626),(1293,1589821252104241226),(1294,1292566082363932698),(1295,29319845686888028321480733),(1296,1040449725382910154),(1297,120959232483488),(1298,120410416455834),(1299,1094495120404390089),(1300,29319845722916825407553568),(1301,3383607),(1302,36574286084320138514333728),(1303,2629943),(1304,1445686270402805782),(1305,968375087236792473),(1306,2810167),(1307,1292563883072208918),(1308,1876188),(1309,3449175),(1310,2810143),(1311,26599578080260235488083990),(1312,3383639),(1313,3088727),(1314,1292563883072307222),(1315,7896026205551691227270),(1316,9150548936445525671993),(1317,125359158419656),(1318,1117010367546597430),(1319,2892119),(1320,8191286716664982528139),(1321,14315123807345938333762),(1322,869297544836251801),(1323,229),(1324,9076798001594171072659),(1325,8191345281055478464651),(1326,8191075032089131950227),(1327,8191196629828960985235),(1328,136905506881720),(1329,869297544769192109),(1330,12550815883),(1331,7084265876919165763648),(1332,1094504467595583658),(1333,986406526632845459),(1334,3416411),(1335,2842967),(1336,34760011924706101771681818),(1337,12765664863547799822362),(1338,136905507012824),(1339,14362820694),(1340,1040449725315375251),(1341,12953428128),(1342,914317595439652998),(1343,26599578080260235488075790),(1344,126457662914590),(1345,8929260079443331440723),(1346,128656686170142),(1347,8486340029205837258813),(1348,8929061886975671803965),(1349,113262583087151),(1350,13825998912),(1351,19647110820264355939139598),(1352,80273610948654),(1353,121508115734677),(1354,126458200178774),(1355,116560246309013),(1356,981870487116439579),(1357,135256239546578),(1358,1040450275071565960),(1359,114361021833383),(1360,9150648036531136495784),(1361,1053945129424298162),(1362,136905708314808),(1363,9076640358562769608851),(1364,14564270256),(1365,70730351783723615630491846),(1366,1121531562649469126),(1367,15704260655),(1368,1917024),(1369,9076766473647597731975),(1370,8523395675534191083655),(1371,1116994424628682904),(1372,13825212463),(1373,11806208971939372072977),(1374,8191070527389791625366),(1375,8191322730068637335705),(1376,126457662496870),(1377,864792845160382608),(1378,1121523315305160857),(1379,3039543),(1380,8191322756459936202887),(1381,8191075032089131925651),(1382,65289669010057027776749704),(1383,16712098028),(1384,135797337276502),(1385,102816753819802),(1386,2028448957264014187361744988487686),(1387,2028404384168011861222355525255174),(1388,13872496542212319518776),(1389,16242229475),(1390,3088755),(1391,9150639008432972570679),(1392,135797740027990),(1393,1089988771796639923),(1394,8191291231259122057351),(1395,986375739971518560),(1396,4464580488031405129753),(1397,1116976274834137143),(1398,125358554357967),(1399,11585073224686030372890),(1400,932333094467453063),(1401,129207784136843),(1402,9150310227517561577527),(1403,8670969634171181908110),(1404,1062962775448748176),(1405,129207784038539),(1406,11806461178466844147744),(1407,15772434602),(1408,1666461612217483314),(1409,1121517268058636493),(1410,1026942225236975816),(1411,1802357),(1412,16376488156),(1413,7084261359569871495198),(1414,135797739880502),(1415,9113511280876987007001),(1416,13651108582383788974135),(1417,16712130787),(1418,16577749175),(1419,8412715217139449544904),(1420,1925237),(1421,564567761230167837053526679699),(1422,14765433011),(1423,958557),(1424,8191345281055680061587),(1425,11585073225236054728730),(1426,1933429),(1427,1103514963975757970),(1428,12953510057),(1429,999912930219769991),(1430,129757875929289),(1431,986391134678106271),(1432,15570960433),(1433,1117027414004564148),(1434,1693488158186602552),(1435,932332543839166510),(1436,8670969628123868012742),(1437,1693481561116835896),(1438,1121521665836646557),(1439,9150449786876590481433),(1440,1040449725315760270),(1441,134703127896224),(1442,1026942225639637192),(1443,118211393175753),(1444,9150648036531136757960),(1445,932333094467453067),(1446,7932816107608877383704),(1447,1116998273120706712),(1448,8191286724913869873287),(1449,36574286156395326617550880),(1450,13872496542762007986201),(1451,9150454355355659141272),(1452,8191075032088930558091),(1453,1094477526070509718),(1454,71032878404550149388493005),(1455,15839469781),(1456,977398780709626007),(1457,8191286722711960797323),(1458,1107986124989735047),(1459,1121529913381945557),(1460,1058466322915647686),(1461,1121531563521802409),(1462,1400655221998616608),(1463,819734300642762767),(1464,1292586425544015904),(1465,29319845722898681519357974),(1466,10551929440923711389721),(1467,1094498968359362743),(1468,2028466291749516060052333485178886),(1469,1108012515953549478),(1470,70730351792736862400528588),(1471,16926990841650492131688462),(1472,1022417731398590602),(1473,120409074057375),(1474,71032767710572707816292511),(1475,129757875806377),(1476,109412682498185),(1477,136904701509808),(1478,1544788004408262688),(1479,29319698144468883111936022),(1480,106115221397657),(1481,136905574113464),(1482,13959503921),(1483,931027631282565655659077173273),(1484,134702725243050),(1485,29319698112917294823981078),(1486,29319698112917294823981070),(1487,10551803340134145040406),(1488,609139949800191954024935121077),(1489,564565645462391544464620978314),(1490,1040449725517127830),(1491,999913480378343563),(1492,29319845736440270149648410),(1493,111829918476942290041921591),(1494,15839207605),(1495,129207784562893),(1496,986376289995956366),(1497,5866758253904959512715),(1498,34760233285634986286137366),(1499,74357941011906633402073300),(1500,16926990841650492131721238),(1501,16711925943),(1502,26599578134303431016497166),(1503,26599578080272879938953242),(1504,8191286701821508370577),(1505,127008761110697),(1506,8966180598543021719758),(1507,136905037242576),(1508,869295894494970001),(1509,1058466323519676623),(1510,9076838516395678572694),(1511,968361341395058830),(1512,12765561280206010277917),(1513,11806353092076122865689),(1514,12618009843415447429145),(1515,458091013175300982749267083404),(1516,9187586568372015005905),(1517,16712098014),(1518,9076798002144061571207),(1519,999912930286379079),(1520,999913480378728583),(1521,12953518249),(1522,1121523865061097655),(1523,69521425946094587946287304),(1524,29319845686869884500393998),(1525,569519823360496332880223518854),(1526,9076834013346746745000),(1527,1067482319605629128),(1528,129207918862540),(1529,10551929453568162258970),(1530,116009685147786),(1531,289712427268365160154757873716),(1532,29319845722928921511723030),(1533,9076748444953826705555),(1534,74357461319975881103687815),(1535,1121523315976634537),(1536,1121529913046130869),(1537,74357498236005668575887560),(1538,74357129233564152190124167),(1539,136905574113496),(1540,8191291231262276378759),(1541,136905507045596),(1542,10551929453568162258958),(1543,1121529911972389045),(1544,12765561280205473407007),(1545,29319845722928921377816598),(1546,128656686366774),(1547,29319845722916825340444701),(1548,100067437764751),(1549,136901345656862),(1550,8670969634171383144587),(1551,1999083),(1552,11437373169657520209951),(1553,133606502260949),(1554,8707921672962785788108),(1555,73450951463264434129682638),(1556,1040455773166624934),(1557,1062978719844090062),(1558,10551893412126692425745),(1559,1107986675685277831),(1560,15839338695),(1561,932332544577454225),(1562,128654404575375),(1563,963870386016215063),(1564,6715331001493094449206),(1565,819690869933482013),(1566,616568497505077240885111349426),(1567,299607786041963098112555999249),(1568,8043483057952845250653),(1569,1292583676697788442),(1570,4746653366775988887042850318549192),(1571,932353985255563403),(1572,14765695187),(1573,9150404751430072582169),(1574,129206576324753),(1575,13318999627365622546498),(1576,36573216146123571549315086),(1577,1058470171877425356),(1578,1693474414291255352),(1579,1544855626588028984),(1580,15503966391),(1581,1094503917571096746),(1582,8191075032088662122631),(1583,8523395679932774531207),(1584,74357350589985035205591175),(1585,819684821210210321),(1586,86748101947868244244430873),(1587,9076856552237752271049),(1588,1058448728715903115),(1589,5801318858520820594658659476439071),(1590,9187541523578440220872),(1591,10552235715936553009183),(1592,129208186962093),(1593,9187519004481060274329),(1594,129755325571232),(1595,1121529912375042229),(1596,15839338672),(1597,1108019114164297941),(1598,53199119357155448965939336),(1599,8707921672962987213006),(1600,1933405),(1601,1802445),(1602,123615100291544634567647238),(1603,29319845686869884500394006),(1604,29319808829428677921341469),(1605,869291496448450713),(1606,120409073991837),(1607,15772360905),(1608,125359158263965),(1609,15704965174),(1610,1589819052812550214),(1611,129757674537117),(1612,1441249191900151840),(1613,1925340),(1614,1090000317876617386),(1615,113652309244507546731610184),(1616,1094504467595583690),(1617,29319808829438021958082586),(1618,12953321617),(1619,129207784653006),(1620,12214460470),(1621,1108019114164002994),(1622,1094503917570941109),(1623,1108019114164052149),(1624,13825916982),(1625,9187573052624927916185),(1626,1108012517094400198),(1627,127008761372873),(1628,1094503917571219669),(1629,134702725243034),(1630,106114684543133),(1631,129205166907531),(1632,1925213),(1633,122610244829238),(1634,981904030141407378),(1635,15200554014284406333471),(1636,999912930018443339),(1637,129207784661197),(1638,1855518784363036704),(1639,12654903332112488210463),(1640,73148203431966121018425546),(1641,1094503917638443206),(1642,129205167038618),(1643,8929282597448582807753),(1644,1094477526137757862),(1645,16711999710),(1646,106115221422225),(1647,68916963058801972490772634),(1648,6752224486891466080280),(1649,9076843046387410452648),(1650,74357866968201516813566098),(1651,999920078253801619),(1652,129207381958867),(1653,9187505485982442299537),(1654,1121521666105204940),(1655,1585388571379564576),(1656,9076892583234062704787),(1657,1121521666105114777),(1658,1121531562917822633),(1659,119861331779735),(1660,136904768413877),(1661,15772385453),(1662,16711909557),(1663,16309248215),(1664,8929066404873380454570),(1665,1089973926376145066),(1666,3579060207452397232153),(1667,15503909023),(1668,9187573053174482428104),(1669,102816619602074),(1670,65288783422205408773849233),(1671,15772287081),(1672,5030649197838462411066895628681394),(1673,864788446711185552),(1674,16712015951),(1675,14765629613),(1676,27506309415048039130251290),(1677,1445708812606111776),(1678,10551785325185745502233),(1679,1067475172176052429),(1680,129757674610888),(1681,9187586568370605449369),(1682,133603213631642),(1683,9187586567820447015093),(1684,120409073991839),(1685,1044962122311327951),(1686,8670987648019868237962),(1687,106114214731921),(1688,136904835391622),(1689,1121531012692148424),(1690,1103511116020621519),(1691,106115020095641),(1692,1121521666306441416),(1693,106114483224721),(1694,8117409665079062012051),(1695,990879889489027212),(1696,846849518089030855946956030024),(1697,16711860310),(1698,8191291231262544846987),(1699,2069053392970647705593469678927878),(1700,136355214205142),(1701,7637771781922016583734),(1702,8670996655769348858056),(1703,4990074469669792943508653083770934),(1704,995415378108162204),(1705,12550750355),(1706,869296444452053046),(1707,10551947455322220896270),(1708,5829873742162616893457),(1709,8412715217139449528474),(1710,13651113095330338922551),(1711,999912930287362246),(1712,1103514961828012178),(1713,41377211416037469320923458104017076246),(1714,74357129233564151586283658),(1715,4990044759108075033841701747089430),(1716,999901932352168093),(1717,941365585442832528),(1718,19647073926779507122053142),(1719,4990071992580751785762063203352722),(1720,98416425255046),(1721,68916963058805820916039834),(1722,8412701699742960402574),(1723,1896150141418405944),(1724,1094498968963571890),(1725,9076838540037124964486),(1726,981899631624142864),(1727,65894168840314705865482287),(1728,8043465016613079097377),(1729,11806208973588706598929),(1730,9076766475296865173639),(1731,7711671320714378879023),(1732,968376734960574611),(1733,9076838535089524097190),(1734,995415927997186076),(1735,810742502202212376),(1736,8523413693780991590534),(1737,8191340745017036750987),(1738,16510476447),(1739,609139647826833824367904964742),(1740,1067474622353146012),(1741,134155050057884),(1742,15772287152),(1743,135255299653752),(1744,1878064824006098994),(1745,15839174835),(1746,12953518253),(1747,9076843046386672459942),(1748,1089992068586430610),(1749,1108012517093924999),(1750,981870484633411611),(1751,120410080534685),(1752,824246153117778006),(1753,4908892835657731691631724427624587),(1754,963870386017198219),(1755,1089992620221554834),(1756,1035927976296177703),(1757,9076897078034845024352),(1758,122060489269402),(1759,1121531562649469094),(1760,126456320319546),(1761,1040445877024710791),(1762,1049448125859946630),(1763,1049465171377447046),(1764,136905037045961),(1765,129207784546474),(1766,12617969311018801094687),(1767,105563720646689),(1768,7600896314770914394139),(1769,129207784399021),(1770,62871226962395530910769183),(1771,26296202859679909463449614),(1772,7600923336362504347663),(1773,8929034874177625145458),(1774,284755528881373903497283764250),(1775,133055739748507),(1776,810742502202261534),(1777,136355684114605),(1778,136355684122804),(1779,864790096045736000),(1780,7084391984856363483200),(1781,999919527357014163),(1782,69823103782471361639809159),(1783,9076892588182670459046),(1784,999886538719502471),(1785,995415378779332754),(1786,102816753819818),(1787,716157561896435770),(1788,15772483760),(1789,8191322730618527391891),(1790,12986944725439192760337),(1791,544751651665454052805908234380),(1792,8929066406522781909138),(1793,1035908187906162735),(1794,999901932352168075),(1795,435806883542358030672054009992),(1796,55617118610871343442477204),(1797,6899802946929194852494),(1798,51989713908682455394680970),(1799,9076838541688271716558),(1800,9003105606939358675099),(1801,107),(1802,136900741677086),(1803,134702725243019),(1804,932325396946477086),(1805,810745250310135838),(1806,65289410570967669760229521),(1807,136905037242544),(1808,13825720350),(1809,114910576230430),(1810,113260301246494),(1811,16712040629),(1812,136903157817513),(1813,128653464494110),(1814,15436333086),(1815,8633918501343362121899),(1816,15906095134),(1817,1062978719843827884),(1818,129207784390828),(1819,1121523865061089449),(1820,125358554357905),(1821,8191345281055680061597),(1822,75264044968212307621019794),(1823,1058466322915647630),(1824,34760011924705551143452694),(1825,9150404799260976144438),(1826,136905708314840),(1827,136349643120727),(1828,136353804386393),(1829,7896134288640320413774),(1830,1053925882802675799),(1831,1089954680358510679),(1832,74357866968202067710476454),(1833,9150449805020680085568),(1834,8117342099539577962640),(1835,869293696008568862),(1836,1058472916629209118),(1837,896308694488260742),(1838,98967590600800),(1839,9187582055974079889589),(1840,7121262966551994310710),(1841,65288783476248604570755208),(1842,1103507266723184821),(1843,75263159357832243644145800),(1844,716156463526002742),(1845,614088687900872197106937569428),(1846,65592121861922765657014416),(1847,119311374590104),(1848,106115020071065),(1849,8670996655768945770638),(1850,7600761199081552486428),(1851,981899631557959818),(1852,1058471821681836238),(1853,129207985979598),(1854,869296445190406190),(1855,73148498426727470214742183),(1856,1876144),(1857,12987219445016529469470),(1858,684626314707345437),(1859,8191178615430451536019),(1860,569519521350402341061121892486),(1861,36890296136796300583487281444680253466),(1862,7084252339176946802713),(1863,8191075032089131860107),(1864,74357941011906633603432662),(1865,8191178615430451511449),(1866,8966180598543021457585),(1867,106115221414045),(1868,11879686237),(1869,999912930219909255),(1870,9076901567341157326998),(1871,9187523484988258820246),(1872,9150611980242568675448),(1873,1116991675178483832),(1874,71032878404550149320851595),(1875,103371201321300480420937750),(1876,103372086783084842814472214),(1877,1058470172078858395),(1878,8043492070650799120522),(1879,1053945129088680107),(1880,129203422077083),(1881,13960085677),(1882,86446239585456102966550542),(1883,1802413),(1884,136355683664045),(1885,130304678707373),(1886,124806650757288),(1887,8412557571359201657000),(1888,68915413320611904489603206),(1889,103367400738063698075312153),(1890,9150548930945954291766),(1891,986403781008244890),(1892,1099011913835569335),(1893,9076694401758298161287),(1894,9076892561791237152903),(1895,609135415000036175628993880199),(1896,5829869268257387700254),(1897,609135416291474911569611686038),(1898,1117021912755003565),(1899,66800641754068787391594651),(1900,1107986675684991111),(1901,1121531561172869304),(1902,7674777890850203615367),(1903,7932924197298468274200),(1904,69823878640316744065187990),(1905,16309215439),(1906,1040418382992457758),(1907,11437499272096421175318),(1908,1053941280395296815),(1909,66498447125093785481150608),(1910,711654509138894875),(1911,6862891406993494630427),(1912,7896044219949998620695),(1913,564555065922452710034360025104),(1914,1035926881885814886),(1915,8929251051358054056050),(1916,9150620988537844391975),(1917,127557241798801),(1918,1094502817254269129),(1919,11437373169657520111647),(1920,106114684543121),(1921,1094503914618151085),(1922,8191075032088930541703),(1923,11806208974138932191257),(1924,609135415000036175628993740935),(1925,968367938397724810),(1926,125358554284189),(1927,15705161775),(1928,9187406391946964574286),(1929,8744693534779314937998),(1930,1103504516803125429),(1931,720662262377971805),(1932,10551749296938616569873),(1933,86441553675605619815735313),(1934,4503224818710384533219968612876374),(1935,9076838516946373910663),(1936,932347937874485393),(1937,64684431138816591129526358),(1938,102816283861139),(1939,8523395675534191108231),(1940,8670969634721743102099),(1941,74357498236005666428166311),(1942,8191075032089131884683),(1943,8670969634171249090695),(1944,8191340771408537043083),(1945,8191340771408537067659),(1946,129206509478058),(1947,5903674262249740066958),(1948,74357904041852894002430098),(1949,1396214301983170582),(1950,128657222451279),(1951,9187586567820849717429),(1952,129208119853225),(1953,125356138143901),(1954,6530926612800183943316),(1955,1062974871217856688),(1956,12765583798204147130397),(1957,126458199367766),(1958,136904970133680),(1959,9187586564523119943833),(1960,931027628072683564197621268505),(1961,29319808793399880902377501),(1962,963817603619627037),(1963,14765465781),(1964,75264709163598848795787432),(1965,136904700764249),(1966,113811265822825),(1967,616565172479381369903186583638),(1968,13651694059682269716535),(1969,127557241938065),(1970,75263528409816103434109014),(1971,7896026205551489368087),(1972,71032804635591001771688075),(1973,1121531012692189391),(1974,963856638765875247),(1975,117658280968239),(1976,128657222451247),(1977,1108015266209013926),(1978,122406174417886809864421391),(1979,129206173704365),(1980,963869288183242838),(1981,62870636653085369849487502),(1982,40877493286866794838342464823359701023),(1983,1121529913180356765),(1984,126458199195695),(1985,16376488029),(1986,129757875871889),(1987,127007083331729),(1988,1585396817716772896),(1989,614089594779916047139351412916),(1990,1062976520954552465),(1991,1121523314298642585),(1992,14362984534),(1993,86441553765684210439553055),(1994,65288746582760457151651976),(1995,8117346603139205333137),(1996,188022327369750),(1997,96718529974000387191210001),(1998,53339451898466473756697213432303329294),(1999,13651113095329869389874),(2000,71948988712245377975582122729500041230),(2001,102816216883354),(2002,1440718677569096674396300891420515189666193717238954197022),(2003,564568062428483462197262221462),(2004,871584748658219278653379051537),(2005,1040445325188604049),(2006,75264709123061501058678831),(2007,1121518917258772649),(2008,1010189298781429888547734175761),(2009,11806208971938969419793),(2010,11806208971389213605905),(2011,128653464035358),(2012,26296202859679909463449626),(2013,128655074705455),(2014,6899902037667077226550),(2015,4624941567414173429323315526443143),(2016,19647258389713345988182033),(2017,133604488495134),(2018,338961617277067062327714277052818970116118),(2019,1004388484850630684),(2020,616568496914713868287000117417),(2021,240188176162233710180628160526),(2022,338940347053020866077598787249129411305489),(2023,6752197464743610499168),(2024,552177781592572662242922930272),(2025,122610244124719),(2026,338957463013642205451881675859165000286298),(2027,5801155427461321985286155127750687),(2028,337596333789342407222381652622992939941919),(2029,871584748658430950584980529184),(2030,7140022261010309280721860789796892),(2031,1121524412534538294),(2032,337600321554395023874052730658103417364496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c7f1c65d1275 0x300c32d896e9fcb 0x179c1f685e91272 0x2dce0ba8b7287db) (w 0x355c2668da10e75 0x25cc3448b929b43 0x3eb413287011f5a 0xb2c6064fe78e02)) (q (w 0x3fa62578ad48597 0x152c2de87a11221 0x3fae48f890d123a 0x3ea42a585bd12bd) (w 0x6ec1d74fa98b9e 0x142c21b856a9fdb 0x19c27f7c6ef0dda 0x3fc625e862305de))) (q (q (w 0x20a24f4ca1113d1 0x20b2625caeb1896 0x2082575caeb167e 0x2cfe28b8c37021a) (w 0x1d0c1e682cf03ad 0x3fce2e787bf0efa 0x256425e82e91715 0x75a7fac5bd0cba)) (q (w 0xb3c1e64ff78116 0x14ce30b85329ff3 0xa12617c701185d 0x137418942858016) (w 0x3fee0c681bb19fa 0x1a947d6c2651f59 0x9647fec9f3054a 0x3eba7ffc01b0e02)))) (q (q (q (w 0x3ffc3ea9001872a 0xa943528982a007 0xe34377500593e6 0x1f52803c7010d62) (w 0xc4c3528b6b1356 0x401c38080e514ae 0x400e8039002a013 0xabc0e6864700e9)) (q (w 0xc4c15e800901e2 0xec2805c4dd0dfa 0x1504801ca572006 0x2a5c070816aa01b) (w 0x2dac53086af0626 0x401c3808041072a 0xec47fe87d4a01f 0x404600d870114ae))) (q (q (w 0x4032722c7011c89 0x4024808500d9ff6 0x17148068235201e 0x366a806c541200e) (w 0x29c44428d9b8d4a 0x2efc42288790b42 0x12dc25183f70dc6 0x1dc42b2809119e6)) (q (w 0x40240d38a57046a 0x5c41d580e51ff6 0x12de2e285bd03e6 0x402a538c6a5176d) (w 0x324467e4ffb9922 0xec480185671ff6 0x1f527fdc22914ae 0x1f52801d007201e))))) (q (q (q (q (w 0x366471350099fe2 0x3ff48014d9999fa 0x295c00d8701201e 0x9641528faca01f) (w 0x40227d6c01b0e02 0x15946cd8fad1b32 0x16f452b83b1201e 0x3eb672290029b33)) (q (w 0x187c2ed8f3519e5 0x1704352856d176e 0x1c0455285650b7a 0x3fec6cc8234a007) (w 0x12de2e2900d096e 0x2dc643485a116e1 0x3dfc4b484cd1f99 0x204c0408dd706b2))) (q (q (w 0x258c17a81f30452 0x3dd46d04d9991ca 0x1a6c4b480c704a2 0x1bbc53083130562) (w 0xbd438090071f5a 0x216c49388a712c2 0x15946cd8ea8818f 0xd7c51d80c70a82)) (q (w 0x3ee439e835906b6 0x8d442d8a9910d2 0x254c47281191b32 0xbd425b887b1226) (w 0x6c2de85c103e6 0x1c047e440c78b8a 0xa143238cf3072a 0x1bec15e86af055e)))) (q (q (q (w 0x299452b8cfd0dfa 0x5aa25bcfed075a 0xa121cac041072a 0x37c06c83951ffa) (w 0xebc1d68a65034e 0x6c2e285bd0e02 0x15041cace45200e 0x3400581a69b33)) (q (w 0x1b8637086389b43 0xeb27e4c2a51561 0x1444774fcd93e6 0x2fcc44688dd11c6) (w 0x173c2f787bf0e86 0x1bf4370859b15b6 0x3ffc157862b0c8e 0x191e52b85bd08fe))) (q (q (w 0x4645f98a3d0cc1 0x191c4a988e512d2 0x159c2b28cf31b36 0x5c452b83ad072a) (w 0xe562de83af14ca 0xeb41ca8fff1c29 0x171411a8d990b8a 0x31e0f980c7096e)) (q (w 0x325a1cac6231d7d 0x1c04552864f1b92 0x1c045528395096f 0x25ca1cac38717ca) (w 0x3b84148828b1bf2 0x56c1aa84b71d7e 0xe1c552801b072a 0x91a1cac0c70e02)))))) (q (q (q (q (q (w 0xe5461783ad14ca 0x31c3808387154e 0x19243b8863c872b 0x12de2e285bd054a) (w 0x191e25e82e91d65 0x3afa3b8cbef0dc1 0xe1c5528ff10c8e 0x17141ca82350e02)) (q (w 0x19640284395818e 0x30bc53282448c8f 0xe1c553839506a2 0x17046a18701018e) (w 0xe562e08d42818f 0x1d640d8822910b1 0xd8c08c8dd7067e 0x257c47189110a96))) (q (q (w 0x375a5f7c1f310f2 0x205c1b18c978102 0x123c4d14d9b9302 0x152c1b186411942) (w 0x3242759c81d1032 0x190425586fd165a 0x25e445c89850156 0x75c1b1835b125e)) (q (w 0x3acc16f8081151e 0x46432e86591b36 0x152c66087a09b37 0x3ace40e881b1032) (w 0x19042668b250cf9 0x1cec4c289870fb2 0x20454781d706c6 0x19646cd8eb305be)))) (q (q (q (w 0x1f3a33eca570232 0x3ef444786e104e6 0x37941d883110bb2 0x1bf419681bb0b6a) (w 0x23b43208cbf0df2 0x1c0432e865911d6 0x6c0f9867d14ae 0x12c46a3431185ea)) (q (w 0x9a413584c7095e 0xd0c28e851f0ba6 0x1ce438a8a3b0f6a 0x20408c8c0d0e7a) (w 0x247c40488db0a96 0x7cc18889151216 0xc4617a801b08fe 0x351e36b8b1f0b9d))) (q (q (w 0x1de43bd89a1141e 0x152c1b18f9b1ff7 0x21b47fec8870ffa 0x7cc114831110e2) (w 0x6c06382f517de 0x2192188c5bd0b8a 0x1ddc43483cd06c6 0xd0c3b08a2b0e82)) (q (w 0x3ffe08c82cf05aa 0x133421f8ca1130d 0x5d4804c57d0afe 0x260453686410b42) (w 0xd8c39d898510ca 0x19647ff8dd7181a 0x403617a8fff8cba 0x23ac476807f13d9))))) (q (q (q (q (w 0x196416a84cd087e 0x1d8c2be857f0cba 0x173c3da87a70f7e 0xdac1e0825080ff) (w 0x1f524f6c3cb06de 0x355a807c2e905de 0x173c3df874300fe 0x23c442685a102ea)) (q (w 0xbd42e0900d149a 0x40362a58b7080ff 0x1fc48f885111b6 0x1b6416c8f5c80ff) (w 0x1ee43be89a1079a 0xd8c2d085cf0f7e 0x21b444388450a96 0xc4411a807f10e2))) (q (q (w 0x6c2de81f317de 0xc4617a80c70b8a 0x2fbe32c864112b5 0x1df47d083591575) (w 0x2fbc00d4f5d85be 0x404632089849f43 0x190440c50138cb2 0x1d241ef8d40a02b)) (q (w 0x178c3e487cb0efe 0x1bec34d86d3193e 0x166c2cf859d0962 0x1efc3f785cf1366) (w 0x40540408f5d0f4a 0x1d262a5865d0cb2 0x379400d8fa12026 0x1964320891a8f93)))) (q (q (q (w 0x196432088828f97 0x37943e587c9202f 0x1f2600d81f30452 0x19ac30d8de30fa9) (w 0x2fbc4ac895b097a 0x16f44ab865d0cb2 0x406e22a863ca033 0xc3418090190035)) (q (w 0x40762d08050a033 0x260c430892b1162 0x40442a58641203f 0x3a8425e85c8a043) (w 0x37922e4c97b1302 0x11fc32e86592042 0x233a811c301061a 0x408c80c502587ee))) (q (q (w 0x1f2411a801b03e6 0x31c188830d0602 0xc462e2847f0b7a 0x299415e8641055d) (w 0x3fb437e87c9875a 0x408e25e89a2a033 0x2fbc2a5902786c6 0x16f44af88e31222)) (q (w 0x1cec5369008a053 0x261438585a102ea 0x221c43290111302 0x16847f9470b91e2) (w 0x23b4430811906c6 0x405c32090098a96 0x4024441502b8cb2 0x409e81388eaa013))))))) (q (q (q (q (q (q (w 0x3ce424b80051af5 0x170438085d91942 0x4074426502d8b7a 0x40b444688dd11de) (w 0x40244d1902706c6 0x1c2c2a5847f2056 0x6c25e865d0cb2 0x40b47f5470b8b8a)) (q (w 0x246448d81190b42 0x21c442888db0f96 0x197432c90290e16 0x3fae2e2801b08fe) (w 0x1df43a182cb0799 0x1b641fb85708597 0xb2c3d287ef0a3e 0x3bfc133826b12b2))) (q (q (w 0x4642a583630362 0x257c471891110b2 0x8d20d8c70110f2 0x17140f990191fd6) (w 0x1bf2165c311018e 0x18ea2b8cfed1f42 0x30bc30088a50552 0x408c1ac8aa706a2)) (q (w 0x25644ad84bd13ee 0x1c0432e865917de 0xde47d34fa18b7a 0xaa480d50098706) (w 0x15c47d08234a033 0x7cc4af89110a96 0x31c2e2801b0b7a 0x405a2b8c2cb0622)))) (q (q (q (w 0x1f2c80987498e92 0x7cc1148fed0dfa 0x18cc34c4fa18036 0xeb453281a701ce) (w 0x17142de8701075e 0x4076809801aa037 0x2612813cf150df1 0x197432c85c9096e)) (q (w 0x172600d901d204e 0x3c5475e81050805 0x1d0c34a869903a6 0x173c5d487bf098a) (w 0x1c0443085a102ea 0x405c810901b0807 0x171423f865d0cb2 0xd4a78acebb0036))) (q (q (w 0x2dca804c7012012 0x152c78a4b738b42 0x19bc17484029e2b 0x197423f901f097a) (w 0x1ef2201c01b0cb2 0x21748048129023e 0x402454d8976a037 0x2ea408284c5099a)) (q (w 0x406c2d0817516e6 0x1c042019019096e 0x1a6c2cd87e88807 0x100a54dc6f90dfa) (w 0x386c6ce44038a96 0x409c32c8883097a 0x7cc2e48f150806 0x3e8411a801b0b8a))))) (q (q (q (q (w 0x11fc18882cb0ae2 0xf32165c0c70b8a 0x1ddc188ceff059a 0x21a439e87390e2a) (w 0x153c409822910b6 0x7cc472898f0232 0x190455844039226 0xc341808de50ae3)) (q (w 0x3c561bc8e5c8b93 0x3f4437e82bd0706 0x3e862e48fed075a 0x397425e82ef1b39) (w 0x409c7e8cab1096e 0x3e8411a8fed8ae2 0xb2c43d89530806 0x31c2e2801b0b7a))) (q (q (w 0x15542ab8fe88597 0x7542e785d102fe 0x4540878739141e 0x3e6c2a787770ef6) (w 0x155c56a4fa18102 0x1a6c0ea86d702fe 0x43c37d87391342 0x166c2cf859d022a)) (q (w 0x3e842a787770ef2 0x7cc40780811f36 0x251444f89471246 0x1be27f4c877121e) (w 0xb641e687791aee 0x19044fb8d9d0c26 0x35de32c894d097a 0x7cc4708a491fd2)))) (q (q (q (w 0x16f44a18951121e 0x171400d80c70596 0x3dbc11a40c78b82 0x17042e2801b0596) (w 0x36748138f789edf 0x19644a684bd0c82 0x31c7b78fe98b82 0xeba063c01b0596)) (q (w 0x16cc0ca8cfd2016 0x37e2165c235191a 0x185c320866b0172 0x197c787865d1276) (w 0x402e51e8c0c9edf 0x340612f82bd1a01 0xeba757ceaf0759 0x3bda80dc6fd0b0e))) (q (q (w 0xa1431d4ef792ee 0x3dbc165501d9d7a 0x6c28b80c70b8e 0x40ae3208f0e8597) (w 0x3354787502f8036 0x19743f1893aa063 0x142819c65f1e1e 0x33d481ac5a10a82)) (q (w 0x226c4998855127e 0x197432c87d51242 0x1c041f6865f1e1e 0x389c81890330a2e) (w 0x3eba81bc01b205e 0x2154788893f206a 0xa14490889b1266 0xfb432f865d0cb2)))))) (q (q (q (q (q (w 0xeba788c5170e02 0x87406381f3206e 0x2ae416581dd0b7e 0x292a165c01b018e) (w 0x3ebe67e90070ace 0x3f72818d0310035 0x20127edcfdb0b42 0x3e6a7eec81d06c6)) (q (w 0x24cc4068fdb1422 0x300a7edc8df1282 0xfa42398b490c36 0x1adc2dc87d50d12) (w 0x1bf437c8511065a 0x40bc3808a57075e 0x8740ee90310a2e 0x1a2628b80c70b8e))) (q (q (w 0x18d415750318596 0x177c399859700c6 0x65437d83af0dfa 0x19c22efcc8d0b66) (w 0x152c54d50358c4a 0x197c46f894106c6 0x2a3400d902f03e6 0xbd43e4901aa06f)) (q (w 0x263c045811916fe 0x40dc43d893511ca 0x7cc16590310b7e 0x116a165c01b018e) (w 0x2c9c2cb80630c6a 0x65437d84dd0dfa 0xd4222dcc8d0b66 0x1c0058597848a)))) (q (q (q (w 0x2a940948f088f93 0x8d2646c701070e 0xe1c553845b1ede 0x145c2e382cb0e02) (w 0x3c42784c0c70036 0x6c1d88f0f19aa 0x6c55c8301061a 0x16fc0ee81df06a6)) (q (w 0x1c041c38f09043a 0x3c2616580c703e6 0x24ea788d02b1bc9 0xfb432f865d1dc2) (w 0x1ccc6f250318e02 0x295c1d787d5061a 0x1a267848688a06f 0xc043ea8ecf04a5))) (q (q (w 0x40e6380835306aa 0x161c81dd02b0df9 0xc341808f10a07b 0x3c4600d903d075e) (w 0x3d0281ec65f1139 0x1974234893b05de 0x1f0a81fc65f1e1e 0x3c42820c78d0caa)) (q (w 0xb2c3448f09018e 0x1a2612c90368597 0x3e82784c515152d 0xb2c3a54fa186c6) (w 0x335417950438036 0x1bf470f8cf50376 0x3c3c32e902b1276 0x6a822c01b0e02))))) (q (q (q (q (w 0x8d482290478cbe 0x31c82185630b86 0x41162cd903aa087 0x226c49b880d1f42) (w 0x237c48689411242 0x169a824c42510ea 0x197c824504b92aa 0x7cc11a85df0b8e)) (q (w 0x27a47cd504d8036 0x23844078951095a 0x170c2df890f1262 0x31c0f99043209a) (w 0xa124f4c01b0596 0x27a455c504d854a 0x387a4f4c01b018e 0x40ac81f893b05d2))) (q (q (w 0x158c803904f8cba 0x19bc25f85b8a0a3 0x193c17486af097f 0xeca829ceb71356) (w 0x414282ac2851b42 0x1bf2828c74b0cbe 0x168c3c54f479e8e 0x3c2c0b545a58b4a)) (q (w 0x385c5cc8333016e 0x34846f2866f175a 0x1be47c28541184e 0x40ac49d8a9b0dfa) (w 0x16ec0f98f0f0cba 0x24d42dd86f71282 0x24344a083630452 0x144425f4f0b91be)))) (q (q (q (w 0xba44d5864f1d6e 0x3e4432f8f0aa0af 0x31c00d89e920a2 0x197c49849e98596) (w 0xb2c00d80c71e17 0x180c276853a8597 0x5ac01d827b1002 0x1bbc1aa82911e12)) (q (w 0x158c09689f9061a 0x8a416585bb1466 0x1c041c38aa72086 0x3e2c37e460393d2) (w 0x1974815893b204e 0x6c400c5bb1e1e 0xb2c30189e90cbe 0xd52063c01b018e))) (q (q (w 0x1c041c182ef153e 0x180e75f90088597 0x1c044818f591209 0x24a44b6845e93d3) (w 0x2e4c377881711d6 0x1f544f1838d065a 0x196432e870113d2 0x1b8a22fc2f50036)) (q (w 0x3af254fc5411f96 0x131434a86990d52 0x278c39d8a6d0afa 0x1c044f4845f0302) (w 0x117e00d86590cba 0x185c2a783590de1 0x236448188070232 0x310c4f149e98e02)))))))) (q (q (q (q (q (q (q (w 0x197454f89e90302 0x12ac1ad80aa9eb3 0x303416f8bc70a9e 0x1d645f789590232) (w 0x255445189251022 0x19742e285bd11c6 0x206c3b48aee9f17 0x26440c087e30e76)) (q (w 0x46440388171032 0x19745b7808105a6 0x28ec3304aef8cb2 0x1f8c39e8541120e) (w 0x241408c8c0d13d2 0x36724f4c8d91206 0x117c4b98fcb9eee 0x400460384ab087e))) (q (q (w 0x2a7c2e8857f1c8a 0x117e352801b15de 0x19344b98cf3180d 0x166c51c8c0b1612) (w 0x117e00d86a508be 0xd6c4fb84ab0155 0x260c16f8abb0c2e 0x22d4496897512fe)) (q (w 0x1ce43bb881b11de 0xd0c16883a8916b 0x414608c82f92087 0x401c8008cfb0add) (w 0x166c82886e311da 0x117c45a84cd1eb2 0x1da453687150f6a 0x278c39d873d0e72)))) (q (q (q (w 0x3e2c57789e90302 0x11fc00d865d0cb2 0x3724690445f94ee 0x19742b88965178e) (w 0x6c0f9845f12c6 0x388c70a4f59818e 0x197480b8881178e 0x171400d8f591c47)) (q (w 0xe9c16483ca9eb3 0x1cec39c87690eee 0x41663208bc68593 0x240c482905b897a) (w 0x256425e8bc6a0bb 0x417e32e85bd17de 0x414443087e31511 0x1da438a83b9150e))) (q (q (w 0x275c39d873d0592 0x41860c086590cba 0x418e475905b11d9 0x196482e905f20c2) (w 0x417653b801b0cba 0x17147ac82291c46 0x3d66063801b03e6 0x8d481dc5b32075)) (q (w 0x23da832c1d10b8e 0x3d4c49950678cbe 0x16fc16f84ab10aa 0x203449d8bc7043a) (w 0x197c32e902b1c46 0x3d6483290671ea7 0x3d6455c80c70036 0x3dbc00d50698036))))) (q (q (q (q (w 0x153a7accf5920d2 0x30fc4034f6f86c6 0x30fe46c886f1212 0x3dbe4af8f6f1021) (w 0x261c81682f51b35 0x25ec8098981130a 0xc426cdc6590cba 0x6048288d9b06c6)) (q (w 0x1cf438a873b0ed2 0x3dbc4eb87390eee 0x268a188c5bd0232 0xc447fe4d9b8956) (w 0x12c44dd43118b8a 0xedc1b7859f0b3a 0x2aec2e789b3076a 0x1ce43bb87b50796))) (q (q (w 0x23c452682df1e36 0x2374471886d100a 0x16f418888e7111a 0x100c4a94ffd8b8a) (w 0x8d461f8ffd10f6 0x6c0f985bd0b8a 0x8d60638a771eb2 0x21ec2a58f9d1f35)) (q (w 0x100e04288870ffa 0x16fc55c865f1fb5 0x100e0f98403043a 0xb7c4268c8911c5) (w 0x2014526821d0b7e 0x100c47288d910da 0x29dc00d823520ca 0x3faa11acf59018e)))) (q (q (q (w 0x6c0d88fff05ea 0xee43e344038b7a 0x216c4a98a9913ae 0x464201898f11fa) (w 0x752201c5bd0036 0xee43e3c2c9059e 0x213447181811912 0x100c47288d9149a)) (q (w 0x100e2de8a770036 0x16842a5836300f9 0x21b443788790772 0x100c422888710f6) (w 0x2e7a03eca770b7a 0xee442a8dd10592 0x464833865f10aa 0x2a6632f88de8807))) (q (q (w 0x3894201ca770806 0x8d4114822300fa 0x31c00d81f31eb2 0x246c299891c846b) (w 0x197432c90511232 0x1cec39e87690e2a 0x2444438818113ae 0x236c48b85bd0b8a)) (q (w 0x24727acc1f3151a 0x246448d8d9d1d2a 0x19643e584ab20a2 0x2e6c3b487150cba) (w 0x275c08c873b0e7a 0x171448888710302 0x152c479801b0b7a 0x7cc7ac891f151a)))))) (q (q (q (q (q (w 0x29dc47988db0036 0x8d606382351226 0x27da7acc5bd1519 0x185c5c98f9d9ed6) (w 0x197432c8903120a 0xe1c7edc701154a 0x31c11a801b20ce 0x197430b89589fd7)) (q (w 0x185c7b5866a9fff 0x205c80a902d9726 0x25fa834c701154a 0xb5c1d08f9f0c2e) (w 0x1cec39f87d90e2e 0x39444f18f7d04ce 0x29848038fff0d36 0xe1c38086f10dde))) (q (q (w 0x166c67e43a18cba 0x123c7bb82f2a0d7 0x3ffc3358e1f04e2 0x16f45f7895912b6) (w 0x33ca836c6590cba 0x173c255859b1606 0x278c39c87b51366 0x15040ad835520da)) (q (w 0x41a416f80810742 0x6c0f9865d0cb2 0x16f43808387154a 0x1c045528f7e8743) (w 0x31c1d08a76a0db 0x7521d0cfeb046a 0x416c430506f8592 0x41ce1dc8a8720e3)))) (q (q (q (w 0x60483987c71ef9 0x1c0432e865920be 0xe8411487c78036 0x8d41c380c703e6) (w 0x16bc64143a19fd6 0x185c5f28cf30b5f 0x2a9432f865d1276 0xe842e38701070e)) (q (w 0xe8611a801b03a2 0x3d4a839c5c51c45 0x3d4e32f88750446 0x215283acee51101) (w 0x3d4a83bc93302ee 0x6c7f583a120e6 0x15c481689648743 0x3fae00d8f538cba))) (q (q (w 0x1c0411a8387154a 0xe8400d8ab90742 0x3a54247866e8743 0x14274ac6411942) (w 0x3a54483902d9982 0x1964481890520e7 0x11fc00d81f30cba 0x16f447d88f51122)) (q (w 0x31c53b89090a96 0x18046fc50798742 0xcb471982f306a2 0x1be4599825b04be) (w 0x9c472846018e02 0xde475c901ca0f7 0x256c74a86010706 0x16f44ab8bef12b2))))) (q (q (q (q (w 0x180283ec6590cba 0x206440b907f9d2a 0x41fc4c25081a02a 0x196432e90131302) (w 0x22c44b889baa0ff 0x12c437e86411256 0x26cc2cd859f0b3a 0x41fc2a5836f0b9e)) (q (w 0x1ce43bb87b51576 0xed41db90811e36 0x196432e87011efa 0x12ac4d949bb8036) (w 0x207480a854b1346 0x1dec39c8a0f1e36 0x26ec1ac83cd0eee 0x331a4ddc01b0cb2))) (q (q (w 0x152c33787390956 0xb3c40e901513c6 0x41f44dd82d905be 0xe8483c823503e6) (w 0x31c00d865914ee 0x152c6608c16998f 0x19644af885912b6 0x166c0284c178b7a)) (q (w 0x1904544907f8dfa 0x21944308e950a96 0xee45438853108e 0xb4c1d3484788fe) (w 0x1ddc4f290818ece 0x60442383cb0592 0x6c32c865d182e 0x2fbc6bf866e982f)))) (q (q (q (w 0xb226bfc2d90b7a 0x3ad46bf8181108e 0x331c1148c17059e 0x41e40f9865d0cb2) (w 0x6c53b83a10b7a 0xd646664847818e 0x204c78d86010e72 0x331e47e801b03e6)) (q (w 0xa5c1748f151ef9 0x216c33789f70772 0x1c046638229097a 0x23f42de895303e6) (w 0x19744b28e950ae2 0x331e063801b1562 0x331c16c8d871b39 0x8d4423801b1562))) (q (q (w 0x16cc64d48478742 0x211c832801a998f 0xb3c16989f4999b 0x37441dc82c903aa) (w 0x197c666822910aa 0x211c83381d103e6 0x24f2423c0c70036 0x178c3694ccd9b3a)) (q (w 0x41fc44245e58bca 0xa9e4408883054e 0x11fc32e8659202e 0x21cc43385bd10f2) (w 0x361e2e288870a96 0x31c53b801b03e6 0x322278ac8470742 0x2154499880d05be))))))) (q (q (q (q (q (q (w 0x152c10e85bf0446 0x197c4a0887511ee 0x31c53b801b1e2a 0x211c27c88470742) (w 0x34c437843a18036 0xd4c1a88c2f02b6 0x3cd20adc3870e02 0x2f941d48cf3053a)) (q (w 0x24640ad861705ea 0x246c1c389170cba 0x1cec3b481810cb2 0x7cc2de89111e36) (w 0x416c48d415b9012 0x56c32e86591232 0x23cc11a801b151a 0x246a0adc0c70742))) (q (q (w 0x173c32c859b1936 0x202478d87390f6a 0x247211ac91303e6 0x133448c891b1d2a) (w 0x16845d4865d0cb2 0x60411a822910a2 0x6c0f985bd1222 0x56c48f854b11e6)) (q (w 0xe8448980c714ee 0x2a320adc3a1151a 0x56c43882358b8a 0x31e46b5415b8742) (w 0xe86320863d1b3a 0x357227cc5c120cd 0x1cec34d893f0fb2 0x27946038cb30baa)))) (q (q (q (w 0x237c212893b0472 0x197c787865d2002 0x2142b185c10e02 0x3712423c5c30b82) (w 0x1a2c148853b0062 0x28cc4fc86ef06aa 0x158c423812d070e 0x2792345c01b0e02)) (q (w 0x10944068f9b131a 0x170404288df1282 0x263632f88478b86 0x2aec61383590c01) (w 0x1ce481587770dfa 0x1094406893b13ca 0x16ec32f8f0f0cba 0x18062e185c1010a))) (q (q (w 0x7cc27c868b131a 0x2ae40ad80c70036 0x26360ad85c10036 0x413a613c2d91b39) (w 0x197449d8c070d62 0xe9a698c5c10cbe 0x1dec3b683cb058e 0x324233841e858f)) (q (w 0x26442e885cf09f6 0x1d0450781b70372 0xee42d082c70e6e 0x24dc212907710aa) (w 0x22c04389211136 0x3262dd85c10112 0xb220dbc65f0849 0x170442a81b98772))))) (q (q (q (q (w 0x3262dd80c91d6a 0x419c0db81810cbe 0x1704063801b03e6 0x2ae44c6822902b6) (w 0x38940ad85c10036 0x56c2e085c30036 0x31e0ad85c1151a 0x56e00d82071f15)) (q (w 0xb1e2a080cf1365 0xe1c7ae86f10f7e 0x20447ff895b02b6 0x74438089430eb2) (w 0x6c32c85bd040e 0x3bfc1ac906882b7 0x81c5f9873d0e2a 0xd0c17a83ae8593))) (q (q (w 0x119e39e8715083f 0x3e407885330625 0xebc1d882a51c1a 0x5c427dc815197e) (w 0x203c40b88190592 0x19745b7808105aa 0x2b2164c01b0cb2 0x401c75b86fd0c82)) (q (w 0x15f42a0859b2002 0x46445a84cd0cc2 0x196432e874b20da 0x1cf451d873b14da) (w 0x1ce43bb8abb06b2 0x1cde103801b03aa 0x1b8c45ac6170de1 0x2aec1ac873711d6)))) (q (q (q (w 0x1ddc00d865d0e02 0x1cde10381d50e72 0x133433085411ac5 0x183c40d85d504ce) (w 0x3c20685330c12 0x185c65f84fb031a 0x205c40c88050232 0x1c0439b880f102a)) (q (w 0x56c00d86590cba 0xb240ea873d1476 0x12c401c4737840e 0x93c15c80ab0152) (w 0x1c143b9871f0786 0x8f41348f9905ba 0x1cfc2338a3b0e46 0xe7c08c8c0d0e7a))) (q (q (w 0xb7c0bd817f02e2 0x81c55d83211f6a 0x1d2a01cc01b0e96 0xe43bb8739181a) (w 0xe600d82070292 0xe44ff81190e95 0xe600d82df040e 0x1bc41c68fbd0761)) (q (w 0x23ac37186172002 0x2a600d865d0e02 0xe440b84fb1031 0xb2439b81710152) (w 0x6c32c865d035a 0x2994125403982b6 0x1c041868ecd1e72 0x1904640857c8153)))))) (q (q (q (q (q (w 0x8f64be8a8302f7 0x2f1c75b8f4f05e5 0x173c255859b0ce2 0x185c37885411366) (w 0x196432e85bd047a 0x1efc3d78701154a 0xe1c10380811eba 0x16f4054874b0036)) (q (w 0x1c041c38aa702b6 0x32fc3c6423d8036 0x32fc4c1424f92fa 0x3e7c3a542b98f66) (w 0x93c5c9869b0572 0xebc17a83011f7e 0x1f7c11e81710152 0x2a9483480811eba))) (q (q (w 0x56c01c8387154e 0x31c380865d0cb2 0xe62de82070036 0x8f64a1811911c5) (w 0xae610388e31ede 0x23b4164ccc10b9d 0xad416b43c3949a 0x25e445c87470672)) (q (w 0xf0c7cd8fb50cfa 0x1ed455d83cb0642 0x1cfc39c87170eee 0xae432c81ad073e) (w 0x81c16f85bd0102 0xdbc13682d6856b 0x2a6c3aa829d0e9e 0x19043df83b105ba)))) (q (q (q (w 0x23b41e18171022e 0x223446e8a4d11e2 0xad460681d503ae 0xae432c865d040e) (w 0x9b604082df0b7a 0x25444a68cc11f41 0x248c4a3889f11c2 0xae432c820704da)) (q (w 0x405437e426d8b7a 0x152c1b18ff30b36 0x203c402881d0232 0x9b632c820704da) (w 0x3ea415acbef1901 0x32445768b2c85bb 0x1be437e8de50d56 0x295c8088981204e))) (q (q (w 0x152c3a48f888673 0x16f40e882dd0672 0x3d743df86590cba 0x3db4103801b0102) (w 0x6c01c826d0cba 0x2a9c054881a8787 0x2a6c2cd835900a2 0x20742a590150dfa)) (q (w 0x203c408880b0ffe 0x197432c826d0786 0x16f4103801b0e02 0x18cc30540398072) (w 0x12ac5e386171e1e 0xec405589411276 0xc841b1826704d6 0x30347e0854f08ce))))) (q (q (q (q (w 0x81c38088df0232 0x21449b889b1242 0x9b640682df03a2 0x1c041c38aa708b5) (w 0x24c40ca826d0bbe 0x6c0e880390b8e 0x8408181688073 0x35c21d8045000a)) (q (w 0x401c37886ef0d5e 0x218206bc7012002 0x2a7c5b8859b1936 0x355a081c5410dc6) (w 0x4643bb884d0e72 0x204103854f1576 0xd6408180d684db 0x31c32c815b04da))) (q (q (w 0x40e00d8081040e 0x16943c385430b9d 0x1c4c12884af0962 0xefc1e0835f0156) (w 0x40e01c8102877f 0x20642668cb31035 0x197432c857d102e 0x2dc439d854114da)) (q (w 0x1fec7eb81750b42 0x6c0818811100a 0xe542de8039040e 0x153c3da83be8207) (w 0xb7c08c87391f82 0x203442a88df181a 0x248444d8937010a 0xe5610381d11262)))) (q (q (q (w 0xefe42685a11fb1 0x2ac5b887131f61 0x25e445c88650782 0xd7c1ad8fc1125e) (w 0x9b408c8fd706c6 0x2ae04082df040e 0x254442b85a11f41 0x2ac4918947113e)) (q (w 0x40343fd43c1840e 0xf0440783c3903a 0x16f408182b9077e 0xe4103801b072a) (w 0x217c82c88608207 0x173c4d985a10956 0x197432c80d70a82 0xae61c382070036))) (q (q (w 0x2047ae87bf02b6 0xb720adc2070036 0xb2216ec01b040e 0x81c43288610a96) (w 0x17645bb43958cb2 0x152c4c38981130a 0x15f42e784c5099a 0x19641ca81750b42)) (q (w 0x3d743df87af0cba 0x16f416e82070102 0x6c0408f5d0f7e 0x27b455d42dd840e) (w 0x155425787770f0e 0x173c2e887390aae 0x254442b85a11aae 0x248c4a3889f1286))))))))) (q (q (q (q (q (q (q (q (w 0x3d743df815b05ba 0x81c00d82df0102 0x1964834415b8b7a 0xf3216ec3870cba) (w 0x1c041678fe11396 0x20443fd85a1040e 0x4143be87431aae 0x152c2e78b730f7e)) (q (w 0x1fec2d082dd103a 0x16f40ad880f1022 0x1bc20adc2070036 0x197449d8617058e) (w 0x1efc1c387011e1e 0xb1e103801b1eba 0x1efc16390451f51 0x21440685731eba))) (q (q (w 0x40c0ad85c71262 0x6c0e880c70072 0x354c7ea4039840e 0x18cc318838d075a) (w 0x3fc4671866b1d7a 0x3ffc4ac895b097a 0x19742de87011fea 0x133406841038cb2)) (q (w 0x4645f9834307be 0x56e2a086e31b9a 0x15fc120846116f1 0x1c540b883430afa) (w 0x1cec39e846714da 0x1f541528fe68483 0x25c2163c3af0762 0xc4c12083ad209a)))) (q (q (q (w 0xb1c0b8818d17e6 0x29843788fdf0232 0x196432e82070e02 0x6c16a80870112) (w 0x416447642dd94ae 0x1ddc5158eff11d6 0x401c16e8359079a 0x15042a484ab2002)) (q (w 0x197410385cf0ba2 0x6c16a82cf0cb2 0xb1c6378fde85bb 0x1c0480090070de2) (w 0xc840ad8a570cba 0x29041e583cd06b2 0x1ed43be87430ec6 0xe7c10382dd0f7e))) (q (q (w 0xb5416780870112 0x3aec142415b8036 0x34043ea42dd875a 0x3fc4190ca5705ba) (w 0x166c67e84dd0dfa 0xb3438a8efe872b 0xf066068a8f0e7a 0x2f1a22dc2070232)) (q (w 0x23b42b784bd0c8a 0xd641c6845b11d6 0x376a233c6590cba 0xc4c26683ad200a) (w 0xb1c0b8818d0afa 0x1cec536900714c2 0x119c3788fdf181a 0x56c54f8e452002))))) (q (q (q (q (w 0x197432c8103072a 0x40e103801b0e02 0x340a0adca2f1dfd 0xc8480e82c7854a) (w 0xba47bd43218fc6 0x2b148038320872b 0xc1c75744fb94ae 0x252c7af894c8a87)) (q (w 0x33ca2aac65d0cb2 0x7240e286ef08f6 0x3e41c687011976 0x3d941c68f7888f7) (w 0x40c2aac65d0aaa 0x417c00d41038036 0x321c2a482408cfb 0x5d42d0886916e2))) (q (q (w 0x464103885f12da 0x2b42d08fc48483 0x2f1c2ec8f1310c2 0x1c0425e8ff10472) (w 0x19f400d865900f2 0x27dc1324549840e 0x12f47f882390c2e 0xb5433e82410a92)) (q (w 0x21c04487010cba 0x3662120c1190036 0x2e4a2a4c5411f5a 0x31c12047178d62) (w 0x197432c90628483 0x217a120c2410036 0x12dc7f3471fa0e2 0x2a7c6cc85492002)))) (q (q (q (w 0xd6438f85a116e2 0x6c32e865908b6 0x40c120867d040e 0x119c37845498072) (w 0x1c0432e90011fbe 0x1ed42e785410036 0x21342d08d570e72 0x81c120854911c6)) (q (w 0x155401c81030b7a 0xf32081c0390036 0x3e320adc20702b6 0x26044c282418c82) (w 0x56c1ac83631b3e 0x197432c82cf05aa 0x3e32233c01b0e02 0x19742a4c9812026))) (q (q (w 0x116c1ac83631b3e 0x119e00d84670e02 0x1964475824111d9 0x6c23388e90cba) (w 0x35da233c1030072 0xb343af4555840e 0x12f46ce467d8e7a 0x254452485548e3f)) (q (w 0xe400d84670aab 0x1fc38544678206 0x81c00d81d10362 0x40c23385550b7a) (w 0x413a03fc0390036 0x56a081c9391f5e 0x116c167846785aa 0x24c4081894106c6)))))) (q (q (q (q (q (w 0x74403f85c711be 0x165a03fc0390036 0x3fc41ca8ebf191a 0x2a945538191097a) (w 0x2ab22aac701070e 0x3b6424e878d0496 0x3afa385c7010122 0xebc25e8ff1072a)) (q (w 0x6c32e870b0aaa 0x1c041c38aa5154e 0x3b341258f388aab 0x401a391c701061a) (w 0x2f43018da102be 0x15425e90531fe2 0x16f40e880c7034e 0x6c32e870b154a))) (q (q (w 0x57e1c38701154e 0x414c7f88ebf075d 0xe1c55285bd02be 0xe403f85550e02) (w 0x1c0478f415f818e 0x9d478189728aab 0xde4094800706ae 0x1c8c2f3824b0706)) (q (w 0x1c040c8818d1e72 0x15544ac470b861a 0x152c02847379432 0x25fc45689290e7f) (w 0x8ec39f47499302 0x15543e087b30eea 0x9d46f6423b8e92 0x1cfe01d8129012a)))) (q (q (q (w 0x1f0a3a4c1911e45 0x1bf481c86410252 0x1cdc11d859b1d6e 0x6340c88a57073e) (w 0xb7475c8ebe8e6f 0xd641c183791536 0x196432e870b0e6e 0x2f0a16ec54b14ae)) (q (w 0x3794127864104ca 0x40dc186830b16ca 0xce416e8d0b075e 0x1c0432e86591fd2) (w 0x1bc0e5424f8b7a 0x81c127801a85bb 0xc00281a6849f 0x1cde12f8eb88673))) (q (q (w 0x2f23a5cebf14c9 0x1cdc3a58041097a 0x69c02a80910152 0x1cda054c1d10b7a) (w 0xe0c3a58a65061a 0x16f40e881a70152 0x47c82b90088153 0x16f437b80a90616)) (q (w 0xe403f815f049e 0xa9431d40a9818e 0x143c54b47338e66 0x30bc287c16d02ca) (w 0x22923a5c03b0252 0x2a9c3918c410476 0x152c80f423b8e02 0x2fba391c98512b6))))) (q (q (q (q (w 0x349439190192042 0x197432c8fe90476 0x81c00d874b0b7a 0x1f5482a423b849e) (w 0x8ec1c183790d12 0x57c12780a90dee 0xe40e880c70b7a 0x40c2e340a980fe)) (q (w 0x2a40e8801b0072 0x7442e3807f1e22 0xd8c6eb40398152 0xebc65f89ea80ff) (w 0x1c0068ef28153 0xe682380388207 0x1f520afc70113f5 0x8c287423b865a))) (q (q (w 0x1c040948c2f06aa 0xc00281aa849f 0xe5625e83948a1f 0x1a26006800b0355) (w 0x19bc5c5864512e5 0x8e43c6474b85d2 0x1c0068ebd0016 0x397c377474f8e02)) (q (w 0x1d567338cf30086 0x3e438081c500e2 0x1d5638087548ebf 0x23623b9c2e918e1) (w 0x16dc58147ff8302 0x1a241c690070eaa 0x179c11c896e913f 0xe343af49478e02)))) (q (q (q (w 0x251c3a5874f113e 0x16f422f84bd1fe2 0x6c32e820703a2 0x1d2e81d85c688bf) (w 0x6c0e880c708be 0x16dc37d445f8072 0x1d3e1c686b10eaa 0xfd43aac6210de1)) (q (w 0x5ba3afc70119e6 0x71c020807119e6 0x2faa44fc0f1001a 0x143c0d584df00b2) (w 0x3944ed49478b7a 0x1f545f6496f8e02 0xe1c5528f8f0c4e 0x3e40b2498d8e02))) (q (q (w 0x2fb41a6816c9397 0x1abc1fa8f8f0876 0x2a946798be50dde 0x345a21dc701070e) (w 0x10ec72849db8b6e 0x97c12c89db20da 0x34ca21dc3870e02 0x401c5f286ef131a)) (q (w 0x1c041c38aa519e6 0x29841488e50931b 0x4ca4edc70117ca 0x9c41a98beb020a) (w 0x15048018e51062a 0x1c04552868913b6 0x17c26f850f02e2 0xe1c4b781ab00b2))))))) (q (q (q (q (q (q (w 0x3952099c1d10b7a 0x1c12244df81f2 0x29844ed8e510016 0x1f22287c701154a) (w 0x15b2344c7010faa 0xd4c1aa83150522 0x94c03681c702ae 0x2a94287868916ca)) (q (w 0x1b62db8701070e 0x341aa828f02c9 0x55e03680f1023e 0xfa42db84df0266) (w 0x2a94103843b131a 0x1b2147c701070e 0xfa42db8133113e 0xe1c552874f131a))) (q (q (w 0x3e40e4406d8e02 0xa3c21d806c8267 0x744063874b040e 0x1b622f80390036) (w 0x55a147c2490b2d 0x55e3808387154a 0x3f6c06b90610dc5 0x9b440240d7840e)) (q (w 0x35c4f4835920c2 0x197432c8f8b15de 0x81c00d80c720ba 0x35e01c806d14ee) (w 0x237c42a81b917e5 0x81c0e888f71ba2 0x29dc00d80d70cbe 0x216206bc06d0072)))) (q (q (q (w 0x1ddc3da82b91b06 0xb7c0408eb50e72 0x197432c8fdb20d2 0x16f41c382070036) (w 0x6c3e38fda84db 0xb6438f42b9840e 0xe1c15c826c88bf 0x21540dc81d484db)) (q (w 0x74432f88f71ba2 0x6c0e88085040e 0x413c38b893a8573 0x9b415c865f0cba) (w 0x31c03680d7070e 0x408a036c0390036 0xd8c32c89050c82 0x30fc46c89090a96))) (q (q (w 0x152206bc20703a2 0x1c041ac83631b3e 0x3fe422d426d8cba 0x275c39c877704da) (w 0x40b4477426d840e 0x293447588ed1d2a 0x40a4136888d11ba 0x3ff423f865d0cb2)) (q (w 0x81c00d8a7701ae 0x35e00d81d10e96 0x6c41df80ab0785 0x6c0e885bd00fa) (w 0x100c06b8a77040e 0x81c00d81d101ae 0x2ae103906e80fb 0x240c482854b20e5))))) (q (q (q (q (w 0x224447a88fb1212 0x26ea06bc5bd08fe 0x257c4bd82071f1a 0x19744c090130b7a) (w 0x6c61038c170036 0x81c00d89bb20f9 0x2fbc7c6895884db 0xae632e85bd12ae)) (q (w 0xb5a1dfcffb0799 0x3dd414f89e513a6 0x1c3412882670e0a 0xefc1ac836f06aa) (w 0x81c38083b7076a 0x2ac84087768787 0x12ca201c2070796 0x10642cf87850f2e))) (q (q (w 0x147428f85cf09e6 0x28ec3da85e51f32 0x2e6c39e87391342 0x116e0c0854b1322) (w 0x28e4259c23b0df5 0x283c2e7859b09bf 0xb4c1ca83a90eda 0xf0a287c2f500f2)) (q (w 0x1e542c085e507be 0x173c11f829f0b3e 0x29b44d087b50752 0x1cec39e87390ed2) (w 0xb2c17a850f13ca 0x41408b811106a6 0xefc1ac84bd08b6 0x28c15c81810806)))) (q (q (q (w 0x11fc103870104da 0x305c2a5801b0cb2 0x196406380d70362 0x1b403e801b0cba) (w 0x1f6103803914ee 0x260440e8f8d10c9 0x6c632e897b2026 0x1ed40d8854b1a8d)) (q (w 0x1ce41dc83c71342 0x6044f280ab0e7a 0x1f416f82cf1afe 0x6c32e865901ae) (w 0xe40368a77040e 0xee46c686fc80fb 0x81c6608a288157 0x3d1a06bc01b1e1e))) (q (q (w 0x40ac05580d705b2 0xfb447b89410a96 0x29dc00d87010cbe 0xe4036807d0b8e) (w 0xe34190403983a2 0x185c80089f9070e 0x24e478787010ac6 0x6c32f865d1276)) (q (w 0x343c36a406d8b82 0x1be47c2869b1a42 0x17044a089392092 0x7443bc89a12056) (w 0x170432e893b1e1e 0x3484666407d8cbe 0xb644068f872056 0xd8c03e83cd1576)))))) (q (q (q (q (q (w 0x24e432c820711be 0x17044a0865d1276 0x1704400407d8cbe 0x1b403e801b0cbe) (w 0x3432036c0390036 0xc34804407d8706 0x158c698868a8157 0x6c32f88f71282)) (q (w 0x192456740d78b82 0x1b406b80388363 0x24ec8158f8c81af 0x604064865d047f) (w 0x81c47b8939108e 0x197c0db86cf0b82 0x13e400d426d8036 0x197411f8600853f))) (q (q (w 0x3242e08939040e 0x6dc0c086cf040e 0x9b414f865f0036 0x6c01c806d01ae) (w 0xe47e9801a8073 0x13ec37386f880db 0x2ac44b285711ea6 0x25ac4b1801b0cba)) (q (w 0xe403681d10b8e 0xe1c4b18f528193 0x171c064801b0072 0xe44b5806d03a2) (w 0x3263208e2680db 0x35e1c389631fd5 0x1fc19f82cf16d9 0x1ddc64c407f8232)))) (q (q (q (w 0x25401d87390186 0x5c40c6824717e6 0x1fc17a83af075a 0x153c4098ab1197e) (w 0x3eaa03fc01b0232 0x151437c41b785de 0x12f403f8fd10ae2 0x263c08c854f1026)) (q (w 0xe400d80c711ca 0x1c2c6f2407f8d9e 0x15c42e49027075e 0x22a211fc01b0d9e) (w 0x2a9c12785712032 0x1ce43bb8abb06b2 0x2ac411f885b1aae 0x31c38088130102))) (q (q (w 0x171c03f89530036 0xe44a2806d03a2 0x22a41858f24847f 0x2ac44b2873f197e) (w 0x189477d426d8cba 0x9b400d429f85de 0x8fc7f681d10b8e 0x1b40e885c700fe)) (q (w 0x6c7e98039128a 0x258c120406d8072 0x1fe32e89651562 0x216c0e889e70036) (w 0x1b601c806d03f2 0x8fe0c8818d1151 0x41444b28e9512d1 0x254c0c0865d1562))))) (q (q (q (q (w 0x1da438a88fd0b7a 0x2fcc136c73b0e7a 0x16f44a981810036 0x2514472806d11fa) (w 0x1fc4f342b98072 0xe400d81d10572 0x34fc138894680ff 0x11f47288e5d02ae)) (q (w 0x1bec37e854508ea 0x3dfc4c683e90b6e 0x258c38083870876 0x3a542a28b3282af) (w 0x2ac42b889650df2 0x31c0ab82b98cba 0xe4036801b03a2 0x47c79c407f80fe))) (q (q (w 0x2f20abc70106a6 0x9b443442cb80d2 0x16f44a989450036 0x1fc42d81f900da) (w 0x35c15c407f8072 0x1b400d807f11ca 0x6c01c8ab90072 0xa9432282c480db)) (q (w 0xa34305407f80de 0x1b206bc7010532 0xe600d80390f02 0x1b62de85c510f1) (w 0x1b443a85bf1265 0xae6020816484db 0x32fc0f381231139 0xefa0f3ce0b0312)))) (q (q (q (w 0x197c13642c58426 0xf0e01c801b0643 0x22021e3c65d1101 0x100e32e90171f1a) (w 0x10ee10989e7108a 0x221c2a58363077e 0xefe52b88771c46 0x116e109821b0ff5)) (q (w 0x13ea23ac5c51e1d 0x24ec5e386fd1312 0x295c32f865d2056 0x6c1df85c508ea) (w 0x2f1449d447d8072 0x13e632f865d2056 0x152c1b182c510a9 0x1714498894103ce))) (q (q (w 0x1bec3198e9083cf 0x11d2162c7010df2 0xefc2e2857309f2 0xf0e01c801b0786) (w 0x79e23a865f03cd 0x40ac27dcda31bc9 0xf0c0f381e5075e 0x6c1df85c508fa)) (q (w 0x2a620f2c0c70072 0x6c0f2886d0b8a 0x171483341e58072 0x6c0f281e790de) (w 0x92c69641e58072 0xe0c234424f849e 0x4942e2865f2062 0xec418082a5077f)))))))) (q (q (q (q (q (w 0x47c3c443c3875e 0xaa4804812908fb 0x143e4e78f03061a 0x143c80b90271bc9) (w 0x143e52b8fb71c46 0x11d601c801b08ea 0x6240cd83ab049d 0xd4c55385bf0b8a)) (q (w 0xe1c1e18701024a 0x31c01c801b0a1e 0x3c0c055424f88ea 0x180c12d83be8157) (w 0x11d412780ab1bc6 0x6c52b850f024a 0x6c0f281e70072 0x170471240ab8072))) (q (q (w 0x6c05581e58b86 0x130469040ab8072 0x1ff47db8d9d0c82 0x2ac16f82d910fe) (w 0x1b620f3c0390036 0x59a127c3630a96 0x6a1dfc50b0a26 0x11d62e283c39e1e)) (q (w 0x10cc69041e783ce 0x10ce6fc8d9d0c82 0x152616c850f94ae 0x34b2055c1e70156) (w 0x1714142800b1d7a 0xd8c4a041e78b7e 0xd8c751457191be 0x343de45978ade)))) (q (q (q (w 0x6a2e4c00b000e 0x61c5d9460183ca 0x21d46e783108c07 0x21b443f865f0806) (w 0x1bea188c39f14ee 0x1dec34d8a0f19de 0x84c1dc83c9145a 0xd8c2a58311108a)) (q (w 0x6c4368e23110e 0x2ac1cf8a770072 0x100e3218bc68623 0x19fa312c21310a9) (w 0x2aea324c2f9099a 0x20341ac877d0436 0x2eac827875f0fbe 0x1a6c35886af08e6))) (q (q (w 0x24fc37c86fd178e 0x40ac49988df1276 0x197c32e83ed2066 0x19044c1468b8e02) (w 0x29dc345801a8dab 0x16fc2e280ab073e 0x2b745d5468b8622 0x152c34d893f0dae)) (q (w 0x25042b886f909f2 0x40ac787893311be 0x17142df868b0cbe 0xe7c53b801b0622) (w 0x10ec6c343118156 0x21fc32f8e2310ea 0xe7c53b80390036 0x3e3c69040ab8156))))) (q (q (w 0xde474e443b978e 0x1be427c843b1666 0xfb48158f0f1276 0x494380865f0cba) (w 0xc4405585c50b7e 0x32442dc40ab8036 0x1be437e8c790a22 0x6c0f280aa8623)) (q (w 0x111446540ab8072 0x2ac01c81e590f6 0x2ae311856c8073 0xfb649a865b12c9) (w 0x247221dc0390469 0x1a2e2ea85d90c92 0x185c320884b13ed 0x70b8e02))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,46),(15,67103352702715123545047175),(28,122608432652353),(31,65289410570967669760229511),(40,1282437145588709876344517400990511179273355296),(51,284753715345052483775252078606),(54,122609438769182),(62,65288746528717261354746001),(63,8670811984542441906321),(66,927828394320977935),(70,1582191371073917348503010435743750),(84,8966176068550148702342),(85,136905506619561),(86,1053941280395296874),(99,122608432717977),(100,16712032437),(103,15772483665),(104,282270278373146871828672757766),(107,1040455773703315625),(117,64383048328715367900954771),(118,136125575894832257351907518491613175422997),(123,54710239738186688332193936),(127,16711688376),(129,8412526040113757683728),(137,134155721203912),(141,8191178615430451511443),(153,8117382631936224346265),(160,963870386419859607),(162,1040450275608510671),(171,4929185149990771092706637930447001),(173,240186664156269352916145717279),(175,1121529912845025458),(189,1558374669794033690),(193,1825580289944514897476308764278790),(212,981886983818403975),(216,136905507037357),(219,127007485927569),(220,86742825899817444212711450),(242,14966063134),(243,71032804622058760063746207),(254,79167052046361),(282,122608432701504),(284,9187586561224450949288),(285,1103507265045233832),(286,8043744286519219970071),(287,842259452384034912),(288,1058472921327181969),(289,194620672491619),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(295,113643491624268673533354039),(296,14905419600110310195234),(297,92918531571846),(298,95117554827398),(299,99515601338502),(306,16242262243),(310,122601586933790),(315,100066833784966),(316,126456052383911),(317,126455112851590),(322,1026919682631098536),(323,100066833784975),(327,9076626847211648532614),(335,113812943741073),(337,102815948292235),(339,21558911053798175161775762031099157492211694960670),(341,102266125508746),(342,128655344107691),(343,128654404575370),(346,119853009289263),(348,55616823422429918951276689),(354,73753441172580725109211307),(355,8929282580404407533741),(356,1585396267960959008),(357,62870046285209169762017416),(365,117269494144196338226946082),(366,8117346603139205382289),(382,11289920813158069854226),(383,11289920815357093109778),(392,1062974871016407216),(393,1089971177462849682),(394,1089973376486105234),(395,128654941454504),(396,869297543963713689),(400,122601586679838),(401,62476170255734852596722090179832643650),(410,3039519),(412,981871590655615111),(413,106115221397649),(414,11437499272096421175334),(421,9187519002831255437463),(423,69520023853916902279831699),(434,123617129618052973334986786),(436,11806208973589042167833),(458,7637731257222756966542),(464,1058459173942280336),(479,8154420235271450837128),(480,1764730584649793254458840997609486),(481,1917134),(483,126454440779806),(497,1058470170803519626),(499,14794739153262386675778),(502,15436726368),(509,12027736546106405347334),(513,1121525515335368909),(520,74357461319992925412966534),(525,1103504517205762144),(526,1067478470241165512),(527,11437823583496326922262),(530,122609975640142),(537,15772450992),(538,313095504809186275352175777794765800718471),(541,122608432701593),(544,136902151168160),(545,1026942225639629000),(546,122606217592879),(557,702640713217089569),(559,129206508986417),(563,1967609152768158539089066319929359),(564,927840490828922958),(568,62871706699349633019265160),(570,15705301151),(573,5050884559371694410006867454673049),(574,55314186107630342338822174),(582,16309256405),(592,7933036814230610911367),(601,1026941673333424296),(603,8670974131172397129884),(607,71334777800044979741229201),(616,995415927796752562),(617,12470512453668838203410),(622,16712098012),(623,120958292951208),(632,27808651550416138681237526),(636,1094503916698714159),(637,136355684122803),(647,1925296),(657,8412692696942356586638),(658,55616823422433217888854151),(661,1121521114201645228),(665,75264598447103410295136438),(673,1094503364862320812),(674,134705141162080),(676,1925169),(679,19647110815760756311769105),(682,8523400165938068398215),(694,136905507012792),(695,819754099772031030),(696,9150512902143969075257),(701,12987052816778589241376),(715,74960116241692341310070841),(722,123314123386407213708361757),(723,247616118703174372530829410332),(726,1026942225773822109),(727,1794253),(740,8412526040113757782044),(747,1621353595046060072),(749,15705358563),(750,16577749207),(751,136354140217501),(752,1090000867430719627),(754,206716307021912),(760,8966176086144348250251),(767,4726373434563204095487767806836907),(768,14967037982),(769,5866771764703841624203),(778,1621353597059530792),(786,7600761173241754034209),(788,1117020816129196200),(803,1282431700239970229438724498210294457960775712),(804,111829881506892948957519927),(805,1058458625931321514),(816,12618090910408166268950),(825,1062977069368320145),(830,10588683330128273858582),(836,564568062317802997755004911762),(837,61481561743306129038419121054687911991),(841,96768634372126),(846,8670969628123867496587),(848,133605831139541),(849,503637843795665278203456558679590902759458),(859,1117027414004367540),(874,133056812695658),(878,8966104026902922125513),(879,2040001),(880,71335294353922738880110792),(881,14564114486),(891,15369715868),(895,67101286662874168734933134),(898,14351864145614343323654),(899,69521425946094037854437510),(900,14499438098204019736582),(901,9187577556224555385055),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(908,1932097572630560800),(909,3547451),(910,1860050425496748082),(911,129206509240465),(912,837768498281513018),(913,337600321879067085724460389874058748608544),(914,16309346526),(918,3449113),(919,3514649),(920,3547417),(921,1058470169796780186),(922,3416349),(923,16644980909),(924,3383583),(928,3514655),(929,3547423),(930,259998239548003133278107533346),(931,247606446115881701997610811420),(932,7896048723000072126550),(934,16309272759),(936,5866722219609308266574),(938,1121531561642631352),(939,3186995),(940,67403444263210696227151887),(941,999918978607997129),(945,3547447),(946,11548112178695171801122),(947,3383611),(948,3416379),(951,13872496542762679066649),(952,8670996659617572446408),(953,129208186937489),(954,80273610948675),(958,3547457),(959,3187015),(961,136905507037410),(962,14647165200672710262850),(963,14942313105852063088706),(964,711649014735487006),(965,15052993570294320398402),(966,1035908187906162790),(969,9076838540037728952455),(974,2810177),(976,284755528881373903497283764246),(977,3514711),(979,3383643),(980,2842911),(982,3514715),(985,1089951383434608754),(987,8117288054694580723851),(989,8191286701821508403339),(990,702641815480746012),(992,1116972981198831736),(993,1053922586415644778),(997,130305013317679),(999,1108012517094400166),(1000,3579060201952221806617),(1001,819741997224173593),(1002,1026919683100868776),(1003,8486488679886492393677),(1004,3416435),(1005,3449203),(1008,8966117539901095518355),(1009,136905507037415),(1010,11806208973589243494429),(1012,36574286124867380446691360),(1013,121509995192496),(1016,128654404575387),(1017,1562766664964194318),(1018,4464634531228745654297),(1019,3383667),(1023,6863008500583537827867),(1025,1121531561642492085),(1042,684627416971264024),(1060,1896081970556502072),(1076,86441553801710807428620317),(1077,15704768542),(1092,9076843046386135392391),(1093,93696068076206599713513494),(1095,819735405792378934),(1097,9076798001593969664135),(1099,864771402066083904),(1100,1089990971155439762),(1102,927821796849270862),(1104,963869287847886934),(1106,981864992377716826),(1108,80273610948704),(1109,7822338331537795268742),(1111,9150621013832518705352),(1113,1108019114164330709),(1114,1121531562649387192),(1115,1108019114164265138),(1117,9076770979996071747719),(1119,16510542031),(1126,16926990841650492131713038),(1127,12618090910408166268998),(1128,16309256373),(1129,1121531562515153048),(1152,837756402579759239),(1209,15705358383),(1220,125359158403281),(1221,999912930287362190),(1223,1116998272918749241),(1224,10551947470165694996502),(1225,5801383230797183359292692140400662),(1226,770202407363797126),(1227,102816283811987),(1228,8670969627573977489550),(1229,1950155949793017888),(1230,1292568830941724704),(1231,12550815771),(1232,3449209),(1233,71334297747781722267123744),(1234,36574286156377732283760672),(1235,837722313356206107),(1236,16309387445),(1237,1999021),(1238,1026940026482163865),(1239,1544752266454679566),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,2892063),(1243,3088695),(1244,1121523315976560841),(1246,1058466873409683663),(1247,8966117539901095993546),(1248,932325396946477102),(1249,74357461329000674490499214),(1250,68916963049800271264268430),(1251,1026937277300465809),(1252,8412670174545636294795),(1253,55617266144289887205113992),(1254,1040450275608486035),(1255,133603213631658),(1256,8191075032089131901070),(1258,9076843046385531363497),(1259,86441553801713007995387935),(1260,708131022280062442320593084447),(1262,1107986675684237335),(1263,8560316192426536075464),(1264,609135416291447883923727786119),(1265,10551947470165694996494),(1269,1094477525801844870),(1271,609135416291474911569611726998),(1272,10551974489564368805902),(1273,16375980203),(1274,19647258443765338347929626),(1275,15772483792),(1277,1121531563454644402),(1278,15772434634),(1280,16510574799),(1281,1121531563521802441),(1282,15503966423),(1283,8191322730618527359118),(1284,106115221364881),(1285,963850593868234838),(1286,55314591967526261657600136),(1287,3514721),(1288,2892097),(1289,1445708812874547232),(1290,106115221495968),(1291,1292586425543950368),(1293,1589821252104241226),(1294,1292566082363932698),(1295,29319845686888028321480733),(1296,1040449725382910154),(1297,120959232483488),(1298,120410416455834),(1299,1094495120404390089),(1300,29319845722916825407553568),(1301,3383607),(1304,1445686270402805782),(1305,968375087236792473),(1306,2810167),(1307,1292563883072208918),(1309,3449175),(1310,2810143),(1311,26599578080260235488083990),(1312,3383639),(1313,3088727),(1314,1292563883072307222),(1315,7896026205551691227270),(1316,9150548936445525671993),(1317,125359158419656),(1318,1117010367546597430),(1319,2892119),(1320,8191286716664982528139),(1321,14315123807345938333762),(1322,869297544836251801),(1323,229),(1324,9076798001594171072659),(1325,8191345281055478464651),(1326,8191075032089131950227),(1327,8191196629828960985235),(1328,136905506881720),(1329,869297544769192109),(1330,12550815883),(1331,7084265876919165763648),(1332,1094504467595583658),(1333,986406526632845459),(1334,3416411),(1335,2842967),(1336,75264709163593900121309396),(1337,12765664863547799822362),(1338,136905507012824),(1339,14362820694),(1340,1040449725315375251),(1341,12953428128),(1342,914317595439652998),(1343,26599578080260235488075790),(1344,126457662914590),(1346,128656686170142),(1347,8486340029205837258813),(1348,8929061886975671803965),(1349,113262583087151),(1350,13825998912),(1351,19647110820264355939139598),(1352,80273610948654),(1353,121508115734677),(1354,126458200178774),(1356,113261911916591),(1357,8707408191678040178720),(1358,1040450275071565960),(1360,9150648036531136495784),(1361,1053945129424298162),(1362,136905708314808),(1363,9076640358562769608851),(1364,14564270256),(1365,70730351783723615630491846),(1367,15704260655),(1368,1917024),(1369,9076766473647597731975),(1370,8523395675534191083655),(1371,1116994424628682904),(1372,13825212463),(1373,11806208971939372072977),(1374,8191070527389791625366),(1375,8191322730068637335705),(1376,126457662496870),(1377,864792845160382608),(1378,1121523315305160857),(1379,3039543),(1380,8191322756459936202887),(1381,8191075032089131925651),(1382,65289669010057027776749704),(1383,16712098028),(1384,135797337276502),(1385,102816753819802),(1386,2028448957264014187361744988487686),(1387,2028404384168011861222355525255174),(1388,13872496542212319518776),(1389,16242229475),(1391,9150639008432972570679),(1392,135797740027990),(1393,1089988771796639923),(1394,8191291231259122057351),(1395,986375739971518560),(1396,4464580488031405129753),(1397,1116998270905163831),(1398,125358554357967),(1400,932333094467453063),(1401,129207784136843),(1402,9150310227517561577527),(1403,8670969634171181908110),(1404,1062962775448748176),(1405,129207784038539),(1406,11806461178466844147744),(1407,15772434602),(1408,1666461612217483314),(1410,1026942225236975816),(1411,1802357),(1412,16376488156),(1413,7084261359569871495198),(1414,135797739880502),(1415,9113511280876987007001),(1416,13651108582383788974135),(1417,16712130787),(1418,16577749175),(1419,8412715217139449544904),(1420,1925237),(1421,564567761230167837053526679699),(1422,14765433011),(1423,958557),(1424,8191345281055680061587),(1425,11585073225236054728730),(1426,1933429),(1427,1103514963975757970),(1428,12953510057),(1429,999912930219769991),(1430,129757875929289),(1431,986391134678106271),(1432,15570960433),(1433,1117027414004564148),(1434,1693488158186602552),(1435,932332543839166510),(1436,8670969628123868012742),(1437,1693481561116835896),(1438,1121521665836646557),(1439,6715326495140123959319),(1440,1040449725315760270),(1441,134703127896224),(1442,1026942225639637192),(1443,118211393175753),(1444,9150648036531136757960),(1445,932333094467453067),(1446,7932816107608877383704),(1447,1116998273120706712),(1448,8191286724913869873287),(1449,36574286156395326617550880),(1450,13872496542762007986201),(1451,9150454355355659141272),(1452,8191075032088930558091),(1453,1094477526070509718),(1454,71032878404550149388493005),(1455,15839469781),(1456,977398780709626007),(1457,8191286722711960797323),(1459,1121529913381945557),(1460,1058466322915647686),(1461,1121531563521802409),(1463,819734300642762767),(1464,240187873930778806523334483997),(1465,29319808829410534100279318),(1466,10551929440923711389721),(1467,1094498968359362743),(1469,1108012515953549478),(1470,70730351792736862400528588),(1471,16926990841650492131688462),(1472,1022417731398590602),(1473,120409074057375),(1474,71032767710572707816292511),(1475,129757875806377),(1476,109412682498185),(1477,136904701509808),(1478,1544788004408262688),(1479,29319698144468883111936022),(1480,106115221397657),(1481,136905574113464),(1482,13959503921),(1483,931027631282565655659077173273),(1484,134702725243050),(1485,29319698112917294823981078),(1486,29319698112917294823981070),(1487,10551803340134145040406),(1488,609139949800191954024935121077),(1489,564565645462391544464620978314),(1490,1040449725517127830),(1491,999913480378343563),(1492,29319845736440270149648410),(1493,111829918476942290041921591),(1494,15839207605),(1495,129207784562893),(1496,986376289995956366),(1498,34760233285634986286137366),(1499,74357941011906633402073300),(1500,16926990841650492131721238),(1501,16711925943),(1502,26599578134303431016497166),(1503,26599578080272879938953242),(1504,8191286701821508370577),(1505,127008761110697),(1507,136905037242576),(1508,869295894494970001),(1509,1058466323519676623),(1510,9076838516395678572694),(1511,968361341395058830),(1512,12765561280206010277917),(1513,11806353092076122865689),(1514,12618009843415447429145),(1515,458091013175300982749267083404),(1516,9187586568372015005905),(1517,16712098014),(1518,9076798002144061571207),(1519,999912930286379079),(1520,999913480378728583),(1521,12953518249),(1522,1121523865061097655),(1523,69521425946094587946287304),(1524,29319845686869884500393998),(1526,9076834013346746745000),(1527,130306758361135),(1528,129207918862540),(1529,10551929453568162258970),(1530,116009685147786),(1531,289712427268365160154757873716),(1532,29319845722928921511723030),(1533,9076748444953826705555),(1534,74357461319975881103687815),(1535,1121523315976634537),(1536,1121529913046130869),(1537,74357498236005668575887560),(1538,74357129233564152190124167),(1539,136905574113496),(1540,8191291231262276378759),(1541,136905507045596),(1542,10551929453568162258958),(1543,1121529911972389045),(1544,12765561280205473407007),(1545,29319845722928921377816598),(1546,128656686366774),(1548,100067437764751),(1549,136901345656862),(1550,8670969634171383144587),(1551,1999083),(1552,11437373169657520209951),(1553,133606502260949),(1554,8707921672962785788108),(1555,15772287025),(1556,1040455773166624934),(1557,1062978719844090062),(1558,10551893412126692425745),(1559,1004403884255756423),(1560,15839338695),(1561,932332544577454225),(1562,128654404575375),(1563,963870386016215063),(1564,6715331001493094449206),(1565,819690869933482013),(1566,616568497505077240885111349426),(1569,1292583676697788442),(1570,4746653366775988887042850318549192),(1571,932353985255563403),(1572,14765695187),(1573,1116992773347090489),(1574,129206576324753),(1575,13318999627365622546498),(1576,36573216146123571549315086),(1577,1058470171877425356),(1578,1693474414291255352),(1579,1544855626588028984),(1580,15503966391),(1581,1094503917571096746),(1582,8191075032088662122631),(1583,8523395679932774531207),(1584,74357350589985035205591175),(1585,819684821210210321),(1586,86748101947868244244430873),(1587,9076856552237752271049),(1588,1058448728715903115),(1589,5801318858520820594658659476439071),(1590,9187541523578440220872),(1593,9187519004481060274329),(1594,129755325571232),(1595,1121529912375042229),(1596,15839338672),(1597,1108019114164297941),(1598,53199119357155448965939336),(1599,8707921672962987213006),(1600,1933405),(1601,1802445),(1602,123615100291544634567647238),(1603,29319845686869884500394006),(1604,29319808829428677921341469),(1605,869291496448450713),(1607,15772360905),(1608,125359158263965),(1609,15704965174),(1610,1589819052812550214),(1611,215418493826497826570983694353),(1613,1925340),(1614,1090000317876617386),(1615,113652309244507546731610184),(1616,1094504467595583690),(1617,29319808829438021958082586),(1618,12953321617),(1619,129207784653006),(1620,12214460470),(1621,1108019114164002994),(1622,1094503917570941109),(1623,1108019114164052149),(1624,13825916982),(1626,1108012517094400198),(1627,127008761372873),(1628,1094503917571219669),(1629,134702725243034),(1630,106114684543133),(1631,129205166907531),(1632,1925213),(1633,122610244829238),(1634,981904030141407378),(1635,15772377245),(1636,999912930018443339),(1637,129207784661197),(1639,12654903332112488210463),(1640,73148203431966121018425546),(1641,1094503917638443206),(1642,129205167038618),(1643,8929282597448582807753),(1644,1094477526137757862),(1645,16711999710),(1646,106115221422225),(1647,68916963058801972490772634),(1648,6752224486891466080280),(1650,74357866968201516813566098),(1651,999920078253801619),(1652,129207381958867),(1653,9187505485982442299537),(1654,1121521666105204940),(1655,1585388571379564576),(1656,9076892583234062704787),(1657,1121521666105114777),(1658,1121531562917822633),(1659,119861331779735),(1660,136904768413877),(1661,15772385453),(1662,16711909557),(1663,16309248215),(1665,1089973926376145066),(1666,3579060207452397232153),(1667,15503909023),(1668,9187573053174482428104),(1669,102816619602074),(1671,15772287081),(1672,5030649197838462411066895628681394),(1673,864788446711185552),(1674,16712015951),(1676,27506309415048039130251290),(1677,1445708812606111776),(1678,10551785325185745502233),(1679,1067475172176052429),(1680,129757674610888),(1681,9187586568370605449369),(1682,133603213631642),(1683,9187586567820447015093),(1684,120409073991839),(1685,1044962122311327951),(1686,8670987648019868237962),(1687,106114214731921),(1690,1103511116020621519),(1691,106115020095641),(1692,1121521666306441416),(1693,106114483224721),(1694,8117409665079062012051),(1696,846849518089030855946956030024),(1697,16711860310),(1698,8191291231262544846987),(1699,113652014096591921078534176),(1700,136355214205142),(1701,7637771781922016583734),(1702,8670996655769348858056),(1703,4990074469669792943508653083770934),(1704,995415378108162204),(1706,869296444452053046),(1707,10551947455322220896270),(1708,5829873742162616893457),(1709,8412715217139449528474),(1711,999912930287362246),(1712,1103514961828012178),(1713,41377211416037469320923458104017076246),(1714,74357129233564151586283658),(1715,4990044759108075033841701747089430),(1716,999901932352168093),(1718,19647073926779507122053142),(1719,4990071992580751785762063203352722),(1720,98416425255046),(1721,68916963058805820916039834),(1722,8412701699742960402574),(1724,1094498968963571890),(1725,9076838540037124964486),(1726,981899631624142864),(1728,8043465016613079097377),(1729,11806208973588706598929),(1730,9076766475296865173639),(1732,968376734960574611),(1733,9076838535089524097190),(1735,810742502202212376),(1736,8523413693780991590534),(1737,8191340745017036750987),(1738,16510476447),(1739,609139647826833824367904964742),(1741,71331087865690260811218976),(1742,15772287152),(1746,12953518253),(1747,9076843046386672459942),(1748,1089992068586430610),(1749,1108012517093924999),(1750,981870484633411611),(1751,120410080534685),(1752,824246153117778006),(1753,4908892835657731691631724427624587),(1754,963870386017198219),(1755,1089992620221554834),(1756,1035927976296177703),(1757,9076897078034845024352),(1758,122060489269402),(1759,1121531562649469094),(1760,126456320319546),(1761,1040445877024710791),(1763,1049465171377447046),(1764,136905037045961),(1765,129207784546474),(1766,12617969311018801094687),(1767,105563720646689),(1768,7600896314770914394139),(1769,129207784399021),(1770,62871226962395530910769183),(1771,26296202859679909463449614),(1772,7600923336362504347663),(1774,284755528881373903497283764250),(1775,133055739748507),(1776,810742502202261534),(1777,136355684114605),(1778,136355684122804),(1779,864790096045736000),(1780,7084391984856363483200),(1781,999919527357014163),(1783,9076892588182670459046),(1784,999886538719502471),(1785,995415378779332754),(1786,102816753819818),(1787,716157561896435770),(1788,15772483760),(1789,8191322730618527391891),(1790,12986944725439192760337),(1791,544751651665454052805908234380),(1792,8929066406522781909138),(1793,1035908187906162735),(1794,999901932352168075),(1795,435806883542358030672054009992),(1796,55617118610871343442477204),(1799,9076838541688271716558),(1800,9003105606939358675099),(1801,107),(1802,136900741677086),(1803,134702725243019),(1804,932325396946477086),(1805,810745250310135838),(1806,65289410570967669760229521),(1807,136905037242544),(1808,13825720350),(1809,136899801243678),(1810,113260301246494),(1812,136903157817513),(1813,128653464494110),(1814,15436333086),(1815,8633918501343362121899),(1816,15906095134),(1817,1062978719843827884),(1818,129207784390828),(1819,1121523865061089449),(1820,125358554357905),(1821,8191345281055680061597),(1822,75264044968212307621019794),(1823,1058466322915647630),(1824,34760011924705551143452694),(1825,9150404799260976144438),(1826,136904567415000),(1827,136349643120727),(1828,136353804386393),(1829,7896134288640320413774),(1830,1053925882802675799),(1831,1089954680358510679),(1832,74357866968202067710476454),(1833,9150449805020680085568),(1835,869293696008568862),(1836,1058472916629209118),(1837,896308694488260742),(1838,98967590600800),(1840,7121262966551994310710),(1841,65288783476248604570755208),(1842,1103507266723184821),(1843,75263159357832243644145800),(1844,716156463526002742),(1845,614088687900872197106937569428),(1846,65592121861922765657014416),(1847,119311374590104),(1848,106115020071065),(1849,8670996655768945770638),(1850,7600761199081552486428),(1851,981899631557959818),(1852,1058471821681836238),(1853,129207985979598),(1854,869296445190406190),(1855,73148498426727470214742183),(1856,1876144),(1857,12987219445016529469470),(1858,684626314707345437),(1859,8191178615430451536019),(1860,569519521350402341061121892486),(1861,36890296136796300583487281444680253466),(1862,7084252339176946802713),(1863,8191075032089131860107),(1865,8191178615430451511449),(1866,8966176092743834132666),(1867,106115221414045),(1868,11879686237),(1869,999912930219909255),(1871,9187523484988258820246),(1872,9150611980242568675448),(1873,1116991675178483832),(1874,71032878404550149320851595),(1875,103371201321300480420937750),(1876,103372086783084842814472214),(1877,1058470172078858395),(1878,8043492070650799120522),(1879,128655411265708),(1880,129203422077083),(1881,41210976569015247191748146644226588688),(1883,1802413),(1884,136355683664045),(1885,130304678707373),(1886,124806650757288),(1887,8412557571359201657000),(1888,68915413320611904489603206),(1889,103367400738063698075312153),(1890,9150548930945954291766),(1891,986403781008244890),(1892,1099011913835569335),(1893,9076694401758298161287),(1894,9076892561791237152903),(1895,609135415000036175628993880199),(1896,5829869268257387700254),(1897,609135416291474911569611686038),(1898,1117021912755003565),(1899,66800641754068787391594651),(1901,1121531561172869304),(1902,7674777890850203615367),(1903,7932924197298468274200),(1904,69823878640316744065187990),(1905,16309215439),(1906,1040418382992457758),(1907,11437499272096421175318),(1908,1053941280395296815),(1909,66498447125093785481150608),(1910,711654509138894875),(1911,6862891406993494630427),(1912,7896044219949998620695),(1914,1035926881885814886),(1915,1089970077414260850),(1916,9150620988537844391975),(1917,127557241798801),(1918,1094502817254269129),(1919,11437373169657520111647),(1920,106114684543121),(1921,1094503914618151085),(1922,8191075032088930541703),(1923,11806208974138932191257),(1924,134702188167317),(1925,117661569302575),(1926,125358554284189),(1927,15705161775),(1931,720662262377971805),(1932,10551749296938616569873),(1933,86441553675605619815735313),(1934,4503224818710384533219968612876374),(1936,932347937874485393),(1939,8523395675534191108231),(1940,8670969634721743102099),(1941,74357498236005666428166311),(1942,8191075032089131884683),(1943,8670969634171249090695),(1944,8191340771408537043083),(1945,8191340771408537067659),(1946,129206509478058),(1947,5903674262249740066958),(1948,74357904041852894002430098),(1949,1396214301983170582),(1950,128657222451279),(1951,9187586567820849717429),(1952,129208119853225),(1953,125356138143901),(1954,6530926612800183943316),(1955,129757674692784),(1956,12765583798204147130397),(1957,126458199367766),(1958,136904970133680),(1960,931027628072683564197621268505),(1962,963817603619627037),(1963,14765465781),(1964,122610244911168),(1965,136904700764249),(1968,13651694059682269716535),(1969,127557241938065),(1971,7896026205551489368087),(1972,71032804635591001771688075),(1973,1121531012692189391),(1974,963856638765875247),(1976,128657222451247),(1977,1108015266209013926),(1979,129206173704365),(1982,40877493286866794838342464823359701023),(1984,126458199195695),(1985,16376488029),(1986,129757875871889),(1987,127007083331729),(1990,1062976520954552465),(1992,14362984534),(1993,86441553765684210439553055),(1994,65288746582760457151651976),(1995,8117346603139205333137),(1996,188022327369750),(1997,96718529974000387191210001),(1998,9187582059824249864399),(1999,13651113095329869389874),(2001,102816216883354),(2002,1440718677569096674396300891420515189666193717238954197022),(2003,564568062428483462197262221462),(2009,11806208971938969419793),(2011,128653464035358),(2012,26296202859679909463449626),(2013,128655074705455),(2016,19647258389713345988182033),(2017,133604488495134),(2019,1004388484850630684),(2020,102815948431456),(2021,129206576562349),(2022,134152969404589),(2023,6752197464743610499168),(2030,9150404794861318774800),(2033,126457662259247),(2034,15436726319),(2039,75264709168094750700929176),(2040,136903090577553),(2043,10551893420373096783894),(2044,11806208971939372072975),(2048,1121518917258649753),(2053,12654858277971051143182),(2054,299610809315886946104511815709),(2055,1026919683100909713),(2056,136355347628138),(2058,130301792436240),(2059,130302731477022),(2060,1062978718568767627),(2061,1062972122304307378),(2062,8707921674059747000488),(2065,584370265803965312125733634080),(2066,12618469225971206258775),(2067,1062972120156790965),(2069,15906488367),(2070,2620494108330471840941221766493106428675637280),(2071,1941710),(2074,114362699612329),(2078,927821796849270831),(2079,927840490828734511),(2080,1053968766440915078),(2081,777520038599202472565867233302),(2083,79),(2085,539769967974524117407022727196),(2087,9187406389196372951087),(2092,136904970133712),(2101,16711589981),(2106,711631420401696798),(2109,609139647863727313067294752937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230238bc7e31239 0x246239fc9190cba 0xe439f474b8cba 0xdd63b283748e9f) (w 0x1d7e3808ff10471 0x1d963088f3b0d31 0x23043b6c6591235 0x2a323cac0390f03)) (q (w 0x3cac7c347978072 0x1f1e38086190f9e 0x1f2645b83071bcd 0x17543218cf31ac5) (w 0x185c3af84bd0cd6 0x245c38084cd05aa 0x170448788db1182 0x1d7e38b85bd1222))) (q (q (w 0x19e434d87cb0df1 0xbec38787c50486 0x1d8c3ec82d50686 0x133433087a50f3e) (w 0x18ac2f7890b112a 0x16f448885c1121e 0x5a401d81468487 0x3f4184832902de)) (q (w 0xfd46f38cb9116e 0x12f45d787c7189a 0x90c48e85d9036e 0x1c043af891f0a96) (w 0x17044878119122e 0x2024043808911b6 0x3f646088710102 0x245c6398baf19e5)))) (q (q (q (w 0x1f7c3a181d88487 0xc2608c868b0302 0x3fc43b9847b1bcd 0x7ec6e7817110a2) (w 0x244c48b8c0d03b2 0x21c42e0890f0232 0x19e47ad851c88f7 0x1cec39e87d91476)) (q (w 0x185c18488f308f6 0x244426682430baa 0x170448781190b7a 0x1e5c43880fd11b6) (w 0x244c21d874f0f2a 0x1e5438b80c70072 0x2142121c0390e9e 0x30340fd8dcf0482))) (q (q (w 0x245c33087a50e86 0x236c08c85bd1222 0x1d3c3ca887101fa 0x247c2a580c70876) (w 0x1e5c2e0890f0486 0x3a52120c0391226 0x1f241fa4309873e 0x5c43e381b70e66)) (q (w 0x1c0460681d91b9e 0x17044878119122e 0x17645d788db10e2 0x13141fb876488f7) (w 0x1c5451d851d0a3e 0xc24479847b0e7a 0x152c120891d0bb2 0x46407e8243123e))))) (q (q (q (q (w 0x1e543cb85c1121e 0x236c48980c70e02 0x1d3c01c843b10e2 0x18e42c286fc818f) (w 0x9060fd885081fb 0x2dca121c5a110a1 0x3e74385430983f6 0x100a21dc9170c2e)) (q (w 0x2f942b28cf315da 0x1e52201c3870c2e 0x1d3c01c87970876 0x3f607e8c2a8877) (w 0x38ca23dc7011799 0x367444b82bb154e 0x18ec31c848f08aa 0x155446087010f96))) (q (q (w 0x19844ee867e8c77 0x13343808a3b0fb6 0x23cc0c0817a8d17 0x243c26685c510e2) (w 0x16f4488891d0b82 0x2a9c80c88968e2f 0x1a2c3d587cb0e2e 0x1c042aa863b0baa)) (q (w 0x1704487854b1182 0x16f4488891d123e 0xde475c8de68aab 0x225a2aac5550706) (w 0x15543cb463b8322 0x10ec063874f0f2a 0x3a5221dc0391226 0x16f42e08157061a)))) (q (q (q (w 0x374c74a41578bb2 0x32b40ab83831bce 0x1e543cb843b0bb2 0xe601c80c70e9e) (w 0xa5c063c2bb0509 0x295c17687d482af 0x10ee36f89848707 0x20322aac6df130d)) (q (w 0x3af2345c8751e36 0xf541c7838914f6 0x168450b8d568e2f 0x7ec10287fa8e67) (w 0xb9c3ea8eae8e9f 0x150e173854305da 0x39723afc7d51e71 0xf5c17682e71a6e))) (q (q (w 0x1a2600686888ecb 0x11ec30d81590535 0x2e8437d415984e2 0x35643fe429b8d5a) (w 0x22c437447b8e9e 0x8941ea479591ee 0x1c5c07e479786fe 0x1c5e01c83c30c82)) (q (w 0x1be23e2c1fb173d 0x17542ec893f1ec2 0x1f6447b864101fa 0x374449d81d50e76) (w 0x197c32e88df10ea 0x21411581f30786 0x6c38b8225045e 0x8bc65247178072)))))) (q (q (q (q (q (w 0x295415283a08f8f 0x39e21d0c7c707a6 0x16fc69b81e71d7a 0x75471241e7844a) (w 0x1efc2e747c98e86 0x1140b585410f92 0x16e40d383e9132e 0xebc80d81710672)) (q (w 0x1ad4199832d03e6 0x40742cd841b1c2e 0x1bf437c83d514ae 0xb9c0f380850c82) (w 0x2e443e383a105da 0xe41e1801b0e2e 0x34b473c828483cf 0x197c23448019d7a))) (q (q (w 0xbb417381e70712 0xe400d83c30742 0x7dc42d41e78e2e 0x1bdc11d86f88743) (w 0x28cc17387178c82 0x2e441e187970b8e 0xe40f3837f07a6 0x12ac38c8752908f)) (q (w 0xa74596826705ae 0xcb431e8adb06a2 0x1614525841b0d5a 0x1be42f38ebd0b36) (w 0x1c0432080fd0dfa 0xb641ea81f30036 0x8bc04283d305ce 0x79c3cb837f07aa)))) (q (q (q (w 0x211c00d80390786 0x79c1bf83d281fb 0xe407e82ed0072 0x79e25a866e81fb) (w 0x16f4750864f0622 0x2dc443042d79d02 0x19644ad888311da 0x7cc11582d70a96)) (q (w 0x16f41e983d70712 0x3ba216bc6df0b8a 0x2182188c2e71ce2 0x220c476843b201a) (w 0xc4423d865912b6 0x6c2e282d705e2 0x170401c85bd14ee 0x3cd2188cab101fa))) (q (q (w 0x16e456d84490bfe 0x38cc80e8e710d5a 0x2bb46ce89f705ce 0x1bf437c85110bda) (w 0x410a20dc5bd0c82 0x1cec39e87690e2a 0x16160fd8b708877 0xc4407e841b0071)) (q (w 0x2e4453d8a548623 0x150c16b45ff8456 0xe452b801b01fa 0x7ec39142d78622) (w 0x253444182d710c2 0x17142de85c108fe 0xc442ff86df01fa 0xe400d86590cba))))) (q (q (q (q (w 0x5ac1f4804485af 0xccc19c8a470b72 0x295480e83af0d6a 0x352425b87170df2) (w 0x17043e38c9b0c82 0x1b7c52b85c50b7a 0xb5c4b343338bfe 0x6c07e86590666)) (q (w 0x211216bc3110072 0xc462e2806d0b42 0xe416b838f17c5 0xa6e380829a85af) (w 0x2a9c1d78a65034d 0x1714380841b0e2e 0x16f45c883d305ce 0x1c8c4a6433386fe))) (q (q (w 0xa6c32e86590666 0x6c23d82e70d12 0x170423f86df1412 0x2e4437b83d30b8a) (w 0xb5c1bf80fd0b7a 0x12ac399441b8072 0x205c42f8d9d0102 0x19744b9888112b2)) (q (w 0x16f41bf8b9108f6 0x6c1ec81590b8a 0xb5c1bf80fd05da 0x106e01c841b1a5e) (w 0xe416b83331561 0x259207ec41b01fa 0x1d940ac83338cba 0xb5c07e837f05da)))) (q (q (q (w 0xe620d88cb0072 0x3f63588fef0df5 0x56610382011059 0xb5e10382191041) (w 0x3e9220dc18915a5 0x220444188771c92 0x21cc1888e2300da 0x196432e865f10ce)) (q (w 0x12e459643118b82 0x1f2c48c86fd1922 0x15345b988510cba 0x243c48b81590216) (w 0xe44888871105a 0x1d7a25bc5c10b7a 0x412a2a1c00d1d7a 0x173c258846509e6))) (q (q (w 0x75c39c87b50ba6 0x42c3ac881118a2 0x1c45245ff924a 0x363a38bc00d0016) (w 0x81410087f905ca 0x187c2b68e508e33 0x2192391c70104e2 0x207a3a9c95f16e6)) (q (w 0x21123acc20103f6 0x1d663ac8821041a 0x8c23afc641170d 0x1d961ea83d305e2) (w 0x1e5e76a8e951d71 0x1f1e42f88610b92 0x1d4c5b98bef1535 0x170401c8e490b7a))))))) (q (q (q (q (q (q (w 0x20f43cb883e8ea7 0x1e5c4a648479b1e 0x211c08588a11296 0xddc1be87c70ea6) (w 0x19742e0876506b2 0xc442de86f70cb2 0xe0407f43118072 0xe43ac831101ff)) (q (w 0x1d4e3da8cee8623 0x75c4c187391936 0x42c759808100ce 0x17fe2ff895e8f2f) (w 0xe4724829b0f2d 0x1f1e52b86888f2f 0xe472487970bfd 0x20fc81688408bff))) (q (q (w 0x17fc411882f106a 0x3db414d80391c92 0x8b417682e70f8e 0x196432e83d507a6) (w 0x190454d429b835a 0x3d0a2ffcea3015a 0x17fc3cbc26105ce 0xdf42e080391c92)) (q (w 0x11fc14d835906ee 0xc4432c85c10b7a 0x405c43382a68537 0xa6c43c887710e6) (w 0x11fc01c80ff1c92 0x196432e85c10b7a 0xdf438c8e5681ff 0x7cc1ea83d706ee)))) (q (q (q (w 0x3fe01c84b701fe 0x250214dc64f1e8d 0x13e2153c8310ab2 0x11a41738eb91e8e) (w 0x2e1c36f89391e1e 0x40ac32e865f1276 0xc441bb87648623 0xa141d644b78072)) (q (w 0x255c38b45ff8faa 0x211e2ac89088e2f 0x12b440e85590ff1 0x212e2e785d1054e) (w 0x212c49989b51e35 0x166c2d9880d11ee 0x326c36f8f8d204e 0x40ac188893b1272))) (q (q (w 0xe432e865f1e1e 0xdf438c44b7896e 0x7cc1ea83d706ee 0x12de7128039096e) (w 0x2a3244fc37b1005 0x3c0207fc0ff096e 0x14449f44b785ca 0x24c464d8cad0b36)) (q (w 0x226c490826d1c96 0x196478783111276 0x170c2e2865d0cbe 0x203a452c03903a2) (w 0x40a49cc833042e 0xddc1884947902a 0x85c3fd43118b8a 0xf524abce85103e))))) (q (q (q (q (w 0x8d445281f30622 0xaf465040ff81fe 0x211c415423598b6 0x109621289308623) (w 0x211e4188dd116e9 0x229632e83fb0a3d 0x25be10282171041 0x25bc3fe82010ff1)) (q (w 0x25ee1be8a1492df 0x4024c6c54d1079 0x26ee0e281cb0a26 0xf42359c6b30ad5) (w 0x276e11689d385ca 0x32924eec6c91401 0x189c2b549e5845a 0x189e2b68a6118f6))) (q (q (w 0x279e1e280ff0e99 0x27a61e280ff1775 0x19a1fcc3f914fd 0x2b6c71a49ed8102) (w 0x27fe62c89f98e6e 0x28663308a3d1321 0x3fc62c89ff12e5 0x27a44f389ff878a)) (q (w 0x28b60138b5a93cf 0x326c1ea81bb0ec9 0xebc14283771546 0x1b7c39b8ebf075a) (w 0x279c3a6876594ae 0x28be0a483c501fe 0x96c56d8b1520f5 0xebc6de8ae29467)))) (q (q (q (w 0x28e60ca85b31c76 0x3d12517cb29145d 0x8b469d4a83879e 0x20440c08806952f) (w 0x2a6e0eb81d30102 0x1a2e47b868b1265 0x2a7e12d86c920f5 0x14f2551c3011545)) (q (w 0xaa431f4aa78812 0x2c0038ec0955b 0xf1407f8c5895bb 0x1d96594876495c7) (w 0x22c3ca81811265 0xc523cac1d703a6 0x1b2c3814315865a 0x2c0e11681c895df))) (q (q (w 0x2aaa5b2c35907a5 0x1024510866f08de 0x2054738810296db 0xf42081c2050e9e) (w 0xc413d474f8456 0x2fb473f8e5096e3 0x2de632c883e96e7 0x2e1e5cf899110b1)) (q (w 0x18fa5d0c22f1791 0x21742e44bb3848e 0x3fc3a687648b93 0x69a3b2c9e7078a) (w 0x17c5518c9b1d56 0xeb41d78285069e 0x2b6c52b8da51d7e 0xf1407f874d15c6)))))) (q (q (q (q (q (w 0xbb44f387651722 0x3b545bc434f87a6 0xdfc1c0837d1b1e 0x279c517834f06ee) (w 0xdfe22a828e869f 0x1eea3b2ce4d1299 0x18742b547bb830e 0x28be0478d9293cf)) (q (w 0x7c2571c13518b9 0x171474d4bc58132 0x2f8e0f18ed0979b 0x33825a6c1271699) (w 0xcdc59f4be5824a 0xa8e0c882a2967f 0x2bda4e1c6c71385 0x87479b4af78b7a))) (q (q (w 0x2fbe36f873697d7 0x28ba60bc21f1e59 0xdec74f4a2f8b7e 0x30fe07089969857) (w 0x413a07bc25f01ed 0xba403f4c418cbe 0x1c6638c815880ff 0x8e2550ce811541)) (q (w 0x80c7e042398d76 0x31c6101854e98df 0x3c3a391c3850e45 0x98467544f989f2) (w 0x323676b83b098e7 0x229264cc2611e85 0x179419148a58cbe 0x281e2e18a068647)))) (q (q (q (w 0x8845d84ca1844a 0x2f8e06f8be29967 0x349a666c6c51d99 0x88407b4ce18d72) (w 0x1c8e12d872281ef 0x1cca639c2e918e5 0xac6b7473383f6 0xbb475f4ce39126)) (q (w 0x295c1d883af0576 0xabc1c183ac99d7 0xe0e5518de50582 0x1be423686b50b71) (w 0x190464d82850c72 0x316456d8aff05da 0x67c0cd83831daa 0x295c1e280ff19d6))) (q (q (w 0x2eec1e9834f0442 0xa12551c3c501fe 0xd243814ceb857a 0xe046f28ceb075a) (w 0x3fc551837d06ee 0x17fa1a4ca57078a 0xe0c1be83771daa 0x38141ea83d70882)) (q (w 0xf1407f8a570692 0x5dc6514349869e 0xfa42398b488703 0x1bf437c85110b72) (w 0xd244ff438384c6 0x1bec6418e648693 0x27fe1318a4b0883 0xaba1a4c9e90691))))) (q (q (q (q (w 0x1d341a449e98576 0x25921a4c3c501fe 0x2a8e1a4865d18b2 0x22a25cfc10b173d) (w 0x4d45784c83982e 0x33be7cc89229947 0x2c00682450821 0x5dc4ac4411800e)) (q (w 0xc2c1244d0190be 0x23e42a588fc9a1b 0x260c32a897e91f3 0x349e7a5894c9a2f) (w 0x11ec40983a110f5 0x217c5cf88808743 0x11ee4a58903107a 0x21825cfcdc11209))) (q (q (w 0x256a696c85f0caa 0x3a0a698c9590caa 0x1fb43a18a0f03ae 0x20440c4d338fde) (w 0x354e0fa885a9a7f 0x6a54fc37d153d 0x152c72e4aa39546 0x21d26abc8a11d46)) (q (w 0x1e457b4847908e 0x357647c89089ab3 0x21226b1c5a112bd 0x35ae39e88498be6) (w 0x35be0ac82d710e1 0x20aa6bbc2171011 0x297a6bfc8f30432 0x2447524d878446)))) (q (q (q (w 0x36660c98cde9b1b 0x18ea6cfc5a10f41 0x21c40fd8851031a 0xc2c123463b9bd2) (w 0x11f26d0c3b1075e 0x6243de447d824a 0x166c5fc4da3832e 0x2fe62cc8595098a)) (q (w 0x20b234ec0910d39 0x3a4c5ac8dc19aee 0x8a40b24dc583e6 0x11441f14ddb81e2) (w 0x1e2423e81ea87c7 0x8344164de9904a 0x61c0f78851024a 0x21c26f6c05903e6))) (q (q (w 0x49440f42418482 0x11f44124e0b830e 0x135c34a4e0d81be 0x33c63628cf09c2f) (w 0x2112121c2431221 0x9061208213040e 0x388e486820710e9 0x22022c9c5b30b25)) (q (w 0x37a2713c919040e 0x81c3c44de98432 0x90431d818d1c67 0x38ce71988969c77) (w 0x246a726c0430179 0xaa457f4e518caa 0x397e4b9801a9cab 0x39966928adb1caa)))))))) (q (q (q (q (q (q (q (w 0x246273cc65d1191 0x18c6a24e519ca2 0x39fe32e89589a8b 0x2562732ce651b41) (w 0xdbc7d94e799cf2 0x26843bb8f509d07 0x60439e87391736 0x22bc1fa4e859322)) (q (w 0x3a4639b8e34915f 0x1d3472f8e6513f1 0xfc42378b4893f3 0x2aae555849f07d2) (w 0x2fea732c65d0035 0x10bc0b54bfb81d2 0xee41d34e958856 0x2b06560897c9d37))) (q (q (w 0x91a74ecaed093d 0x397c74fcaff15e6 0x349a750cadb13f2 0x16843658ba9099a) (w 0x34c468b8d2d0e06 0x19041c18de49a2f 0x3a840c68d170707 0x349a68bc9f902e2)) (q (w 0x2bbe68b854b15de 0x2b6c74f818d0705 0x41021c1c9f915de 0xe0c0d081a31d3e) (w 0x24f21c1cadb13f2 0x27e656086550cb6 0x2b0648c865b1219 0x1efa577ce2b1101)))) (q (q (q (w 0x3a4472f499b9336 0xe0e3a6838315b6 0x1a6607280e70d31 0x345e10d82190ff1) (w 0x7cc6e2812516b2 0x34b46f488969a5b 0x7cc0e8811b03d6 0x371632e8e269a5b)) (q (w 0xe0c551801b1a5a 0x66c1098da29a5b 0x864705463b8c76 0x1646f681ef0426) (w 0x2f0444e4da383e6 0x86432d800f1c1a 0x7cc44b878d0436 0x21526d1cda303a2))) (q (q (w 0x217c3fd865b012e 0x7bc3a582130436 0x7cc6d180df030a 0x34b400d8aa30706) (w 0x9040c88e3a9a5b 0x34b46e2801a9b47 0x1a721c1c3831546 0x84c3de469d897a)) (q (w 0x214410888089a5b 0x81c48b445b88b6 0x12f42534dc590fe 0x260432e88d69bd3) (w 0x250432d898091af 0x382e25e8f329bdb 0x38362288d7316d1 0x2aca715c2af1be9))))) (q (q (q (q (w 0x38ee0028d8509da 0x2f12671c00519c5 0x1aac70b4e9f833a 0x3a8602e84a69c2f) (w 0x36ce00481a31b65 0xe7252dc19d14b5 0x9241478357024a 0x91612b8253048a)) (q (w 0x3aae2f485eb0cd5 0x3ace2298ba70b29 0x30a275ac6c90489 0x10244e68d650496) (w 0x2c862718b20939b 0x3d9a6b2c4531b65 0x11544e64b3f967e 0xa1245dc8bb1442))) (q (q (w 0x4dc62e4eb985ce 0x3b060918af098bb 0x402688cd110d29 0x26c5e740dd81ba) (w 0x2bac46d4101826e 0xac013853c979f 0x3b460c0857c9d9b 0x21ea76ac9910f52)) (q (w 0x3b5e4b7883703fa 0x246a711ce231269 0x203276cc967040e 0x3ba649a890d0436) (w 0x220a779c21b1031 0x36044884f119db2 0x246c10c883e9b03 0x3c561c58e969e27)))) (q (q (q (w 0x301a779cef312cd 0x8544094f1b8d52 0x246a10acd17106e 0x30b268bc90d0cae) (w 0x1faa50bc4ad142e 0x196c48c47eb88e6 0x11b47bb87ea985b 0x3c4e78989669e3f)) (q (w 0x244c42d81f910f5 0x195c4b341f98482 0x28dc0e94241926a 0x3c40908166946f) (w 0x3c963208c789e47 0x1c326a8c3e91aa1 0x34845a44f2d86d6 0x3cde6a88f338c82))) (q (q (w 0x244a79dcfe50035 0xe5a6e0c2151b82 0xd245574f438072 0x13e400d4f458036) (w 0x1896312890c89f3 0x3b5a7a3cc4b0799 0x295c6484f4b994a 0x17c0c682469e9f)) (q (w 0x2afa7a8c9cf1a4a 0xeb255fc1890b86 0x6444f5818d048e 0x3d6e151800a9ea7) (w 0x3d7647b86571209 0x3cda7afc1550389 0x189449a4f378dee 0x2394103886c8c4b)))))) (q (q (q (q (q (w 0x3ae61768eb89ec3 0x2612799ca571e65 0x2fa27b2c9410cae 0x1742244c4890902) (w 0x1d0c3da81d5090a 0x12242bf87af0f4e 0x2fa63278e1e8913 0x2cfe61b8b3f10d9)) (q (w 0x1482765c0311d95 0x375c43a4f67947a 0x3cfa7b6c93111be 0x1af43814f3f8d72) (w 0x74c4c88eee9edf 0x3dd604181d69ddf 0x338a7bcc08103ad 0x3b344e64ce3804e))) (q (q (w 0x8144b44f7b8b82 0x3e263578c069eff 0x387a7c5c331072d 0xdb43894f8f8c9a) (w 0x3e8604884a69f3b 0x2fe05f806f0465 0x8ce2e0813b1809 0x4fa602c17303a9)) (q (w 0x2b527d2c0030012 0x2b527d4c4f301a6 0x30a56ac4ff0196 0xb045c540bf817e) (w 0x346c55d4fab978e 0x3eb63228e1e9a37 0x74a553c5c1154d 0x32e083814d0196)))) (q (q (q (w 0x41e0f581850f65 0x1eca301c6031be2 0x2f27d7c093011e 0x180c40d4fb19c72) (w 0x210410988630436 0x7cc10388850432 0x54c07d8fb08c07 0x324471c8e4c9f63)) (q (w 0x305c3d94e4d8b6a 0x206c301811d0246 0x86c442884110c6 0x180e10382190426) (w 0x23547d9c65f127d 0x7cc74780991f6b 0x48c08e87b29f7b 0x3f060f98ca49f7f))) (q (q (w 0x85c40d8603123a 0x3ef67de8fbf1082 0x1541788bd71411 0x206c7df808f03da) (w 0x218c10682111082 0x180c48e81f31f7a 0x276c1758ef697af 0x54c0aa80f90176)) (q (w 0x3ef6178891c82a7 0x3ef405d815d0e9d 0x210448e806900b2 0xe2477b415d9036) (w 0xb94175816f0e9f 0x2f405d81cf1312 0xcea05dc97702a6 0x1bc1758ef70712))))) (q (q (q (q (w 0xe3c3a742e590c6 0xb947dec3d10e9f 0x9c01080bb00de 0x247406f815d0f66) (w 0x86431881b1082 0x1bc3a7833b10c5 0x54c0e240bb90c6 0x71205dc8630176)) (q (w 0xbac77b815381f2 0x276a0aecfbd015e 0x2ec0ae806f1ebe 0x210440d88630042) (w 0x2214100820503f6 0x180c48e81f317ae 0x3e45e48ef68043 0x71454b80bb8e9e))) (q (q (w 0x59405983d082bb 0x2a5c3a7815d0176 0x8140fd881b10c6 0x24740f981eb110a) (w 0xcea059c0210c06 0x262406240bb8e9e 0x2a5c05d415d82ce 0xae615c8ef68177)) (q (w 0x7ec40d80bb10c5 0x2ee301891d040a 0x6143d9809b1f69 0x2822172c1ef00b2) (w 0x84440d84b70e9e 0x2ec44282e510c6 0x180c48e81f30166 0x3ebc0f740b38042)))) (q (q (q (w 0x206c43181eb030a 0x80410b820d110a 0x7cc01080b31082 0x2ce0e080bc8043) (w 0x31a205ac0b5039d 0x844b440bb8336 0x70604882ca8043 0x2102165cc6b1b99)) (q (w 0x7aa172c2190072 0x10ac5b44603844a 0xe438149db8862 0xb9617289689413) (w 0x18425e4c6611221 0x1ae44fd4bd78d92 0x1e7c536857893f7 0x31ae07f891298d3))) (q (q (w 0x3d7e09b8131112d 0x2ff2054cf530151 0x7625fec70104ea 0x13346dd4f539ece) (w 0x3ee26ddc701098a 0x221a7dac2f902e6 0x1ea42c04fbd9c2a 0x116623684588f53)) (q (w 0x3a22691c6bf1a45 0x30d61578c350006 0x2bb41fa8bc716b9 0x37d46814b5d9b92) (w 0x1bcc3318d209d13 0x19343108c449f8b 0x36743378b8b0ce2 0x31164f688369717))))))) (q (q (q (q (q (q (w 0x36ce15780631b65 0x1a5c34a8b151a21 0x20b408688da8d2f 0x2f3e6258bce962b) (w 0x74a538c6b914e1 0x13140b8851d147a 0x34462378d1f0b2a 0x300e35d86171805)) (q (w 0x992156cdb30559 0x29d435d8bff19ea 0x1ea44f14bff8c46 0x32042e84d1f8302) (w 0x231455d877b141e 0x12ac40689351dd2 0x11a43278fab18e6 0x1ac45ff8f89121a))) (q (q (w 0x1aec45a8359180e 0x19344dc88aa9b67 0x3af4006800b000e 0x36cc5768fab178e) (w 0x3e245ff85ed0d62 0x1c82048ab980e 0x1ac46d9c00d0016 0x1bc4375864f1c52)) (q (w 0x38a675589f70cd6 0x3aac32786411b65 0x41026d9ce290c46 0x2c003828515fe) (w 0x188c7558ebd001a 0x2bfc72f42859c52 0xaec5678e2995b6 0xa166d982850cde)))) (q (q (q (w 0x2eb46d9c6411cbd 0xa1614286b10dde 0x2e2c36d86650df1 0x2e2e14287010d7a) (w 0x22ac5c589f71cbd 0x3cc604c8f309717 0x1f5c6d98dc918d9 0x2e2c75582850d7a)) (q (w 0x20400d42859156 0x1abc5ec8d208faf 0x12e43808e4515da 0x23f43f2885a9717) (w 0x193c6904c6d9226 0x2bfa6d9c4b904c2 0x19541d380ad053a 0x3af439083b902e6))) (q (q (w 0x17fe52b85fe874f 0x17443df871b074e 0x379c77a8e5d0b92 0x373c2558db31c2a) (w 0x198c56743a7897a 0x2cf4576472194ea 0xe9c52b8b3d8972 0x397a1d3c8ab050a)) (q (w 0x188c37982931bf2 0xe9c12e8aed0d5e 0x23ea12ec8ab050a 0x2b4c1d3cb871dde) (w 0x1efc3a18c8702e2 0x27ba311c4ab0ba2 0x27be0828b3f0d7a 0x259432a80c912cd))))) (q (q (q (q (w 0xe341bd89ef0c46 0x44c37d8fc50a0a 0x1ac470a8aed167a 0x12e412e825f04c6) (w 0x22ac5c584bd1b9e 0x17b47b540c9850a 0x188e5848e5e84bb 0x22ac064825d0b36)) (q (w 0x1c8471440c9850a 0x27be3208d208e43 0x26ac5ec86bd1869 0x1c844f7825d1a42) (w 0x9762e28a570972 0x1c86002813519c9 0x22ac142825d0191 0x18e42358c2484bb))) (q (q (w 0x227e35f889e850b 0x1bf2462cfe51189 0x231259ec64f1e3e 0x35b212ec25d1156) (w 0x2432455c10903fe 0x42c28e48c58ae2 0x7fc5ba4b878aa6 0x2f663a1899f1717)) (q (w 0x309640f810b1ee9 0x1bc261ac1751a39 0x19ba5b0c35516c2 0x2aec00d4db3897a) (w 0x39162288ec69c53 0x37c460b8d871415 0x3d544874ec78072 0x215c20d88769ddf)))) (q (q (q (w 0x20cc4a2820d0402 0x29dc0f983d50712 0x228417583d68837 0x106e0f98d3b0836) (w 0x3b1c43b4eef9dde 0x251410c82071066 0x29dc4878eef10ae 0x2fac78e441b8836)) (q (w 0xe4102887703e6 0x24e4407821110ae 0x29da5f5c41b128a 0x282c02c805b0762) (w 0x21dc01c8a5d17d6 0x203c1088857040a 0x7cc20d89451272 0x180c0c48a7697d7))) (q (q (w 0x21dc01c8beb0246 0x24e4102890f10ae 0x203c4a2821b0422 0x4a4506441b8836) (w 0xcc41cc4939807a 0x9c0b346e78dce 0x2fae30d8670941b 0x10f2763c0f1038d)) (q (w 0x9f43a3443d805e 0xe42b5427d856e 0x1bac7c586f09ddf 0x29846798fee9e3b) (w 0x327633a8c9c9eab 0x37927b5cb990df1 0xa0c3a24f89975a 0x29dc7b58d028507)))))) (q (q (q (q (q (w 0x3c923a2c2650c82 0x3c966908e3905e6 0x19ac16c86131349 0x292479289a58cde) (w 0x106c45086b112a2 0x144434d890f1292 0x3c9632086f90dfa 0x1bf46f2898917fd)) (q (w 0x186c4fb825b0c82 0x25247c5c26515b6 0x29dc3a282a51e4a 0x285c43b474584ca) (w 0x35444a28931170a 0x252420d8d2115da 0x8c250bc59b0c82 0x17f4381803903ba))) (q (q (w 0x377c0dd8a170cd6 0xbc41d7880f02e2 0x379428883d3065a 0x1bf437c8f8907aa) (w 0x29dc32087450dbe 0x27ba3a2cadb04ca 0x25347c884b91292 0xe6a50bc8c70cb2)) (q (w 0x295474482991c5e 0x2fbc36f867107a6 0x38be60c84a6970b 0x231c32c89f71299) (w 0x2c944d24f25942e 0x19047b84b258836 0x2c947e2c8c71f13 0x254450b890f1492)))) (q (q (q (w 0x2e127e8cf250c2e 0x285c53b866f0c82 0x3f4e35a86f8970b 0x2e1417386651142) (w 0x3f46792861b1fa2 0x2e1433286e11ee1 0x3e443a288c71292 0x1b867e88f250c32)) (q (w 0x243c524864d1649 0x25447e883f50dc2 0x285c4a486190c2e 0x171425346e19e4a) (w 0x1b847c04745812e 0x19043f846e1918e 0x2eb46fa8ad30fe3 0x253432c88c6942f))) (q (q (w 0xbb41e982991bf2 0x1c9455048a19142 0xb9c6d28ab70072 0x1b7c37082590c9e) (w 0xebc3f886f8956f 0x228418386ad075a 0x1fc653b86e1156e 0x203c4a28a131f35)) (q (w 0x26942cd84ab1c72 0x3f144a4841b0dfa 0x1a9435589511492 0x243c37088e10d36) (w 0x1be2370c8c70fe2 0x1b843f8c8c71f12 0x162c07384e88dc3 0x17646e9480f8a0a))))) (q (q (q (q (w 0x197432c894b129a 0x3b9c3688baa9143 0x1ebc3b181191b9a 0x13343d587db1476) (w 0x231e73481ea8f5f 0x2f9a470c5bd0e49 0x1c042ed8b490c62 0x25262ee8b130bce)) (q (w 0x284e3bb87e7172d 0xf5c1ea8293018d 0x2ade58785ce9493 0x2c3e36082650c19) (w 0x1982592c54d0ba5 0x2e162a685d3149e 0x2b5a5cbcc3903d5 0xa0400882b7064a))) (q (q (w 0x53c1e680cb029a 0xb8c796428183ae 0xade1e583c905c2 0x31a2140c2810791) (w 0x21e2192c8cf099a 0x8f6467851f047a 0x2b5e484836311e5 0x22d20acc1591225)) (q (w 0xaa41d848b58d76 0x3c9633a873698d3 0x3b9a203c4070c19 0x3cb628f8a35946a) (w 0x18cc1d64f71821a 0x1a0434785db0df2 0x2fc412e468f8d82 0x3e46245851e9f13)))) (q (q (q (w 0x253a5aec64316b9 0x3d9c0e94f9b9386 0x9461da82509f8b 0x25dc08281191f35) (w 0x12e46a68aec876b 0x3e6e02980769a9b 0x11c27b4c4511ed1 0xbb477b447188d6)) (q (w 0xcc477b4fd185ce 0x3f561eb83d50526 0x27da70ec2291c39 0x262a7ebcd9d052e) (w 0x1b1c5534fd988a2 0x3a5c5698a48954f 0x3f6e0c483b10442 0x190437c83491ac1))) (q (q (w 0xf541948a489fbf 0x5a421c8b449fc3 0x6340e2443982ca 0x3f9e5208bd4968b) (w 0x2d2059c1bb0165 0x80c7bc40b58172 0x80e11780c48173 0x3fa608c8f671819)) (q (w 0x21ec4a283f9106d 0x323c4b943f992ca 0x374c72f4feb8036 0x10dc3078fea9fdb) (w 0x343435f802f069a 0x1d561a386bf0eaa 0x21ec0acc1ff02b1 0x44a6b7cd6f106e))))))))) (q (q (q (q (q (q (q (q (w 0x1d5466583f50d5e 0x2b6c1a386bf154a 0x3e22089c973061a 0x1afc55286df175e) (w 0x411c1868adb068e 0x4d408985c712e6 0x44e00d8d0d0276 0x33545258c91034d)) (q (w 0x99475e81a799f6 0x44c5eb860f0c3e 0xc3435f8aa50eaa 0xd341a383010616) (w 0x44e686802f026a 0x2eea3aac54d0ff1 0x2f244874cd58226 0x9946df8e5e9793))) (q (q (w 0x34361a6830d0d7e 0x2b6c2278bf11169 0xaa457f86410c7a 0x2a9466a830d1a1a) (w 0x13b21a3c3470d7e 0x37144b1444f8a0e 0x2d0422a826499ab 0x170409f4d0d9852)) (q (w 0x31bc40b4dc58072 0x234a637c9191102 0x3fae35f8aa5070e 0x1f527f9c30d17dd) (w 0x3fcc1808a571652 0x22a41a48a909fe7 0x1c041a98a65187e 0x39f2532cff3185e)))) (q (q (q (w 0xdf41bb8e5d0692 0xdf47e483ac86fb 0x7741a78a651fe6 0x295c1d783ad1492) (w 0x6c5328ff306ee 0x33fc77184f8869f 0x1a442c18bb686ef 0x2512348c7011166)) (q (w 0x264449a810b0b82 0x1fac26148b39f26 0x193c63c866f0dfa 0x130e17385c51e02) (w 0x3f92532c34910f5 0x25ec0ef835504e2 0x1c0474b86f70d12 0xdf42e285bf0036))) (q (q (w 0x17645e141df8986 0x369472e44c3953e 0x6c32c89670986 0xb9c14d44c3869e) (w 0x258c1fc84c306fa 0x22c2dd80391c92 0x77c53285bd126a 0x3d2a14dc01b0dbe)) (q (w 0xe40ef837d83e6 0x130e5948e5c87f3 0x123c08582351d51 0x17043378e49128a) (w 0x2ac44b289350c8a 0x130c173865d0cbe 0x254c459873d1476 0x1b7c0ef8a650536))))) (q (q (q (q (w 0x20dc1a788fd0036 0x6c1a483f90072 0x307c1a4854483bf 0x77e7a281df0036) (w 0x22d42868aa90ad5 0x43428f42359726 0x25221a4c54d0537 0x112425a8e9d0c0a)) (q (w 0xd3e1f483ef175e 0xec458e81bb1919 0x11ac25341bb875a 0x89c5e043f98952) (w 0x9ec5b88c0888d7 0x77e0ef8aa284f7 0x2d6a1a3c34706a9 0x28b2261c031005e))) (q (q (w 0x68c3d9450d8052 0x152c2e745458342 0x1afc1a383508def 0x22ce04d81f0868f) (w 0x25261f584d51ab5 0x25ee1378385068d 0x7e2516c5eb19d5 0x164c0fc4a658b66)) (q (w 0x2a7e137827a9523 0x382a23ec12908f9 0x16ec4df4aa38b7a 0x8ce3658232937f) (w 0x2c82594c6df04b9 0x5240ac4b218b76 0x1a461bb869082b3 0x296a5b8c5bd1d3d)))) (q (q (q (w 0xb940104a5b8b7a 0xb962e28bc48043 0x29725dbc5bd1e61 0x17144594a5d843a) (w 0x2f162de8eb29167 0x3dea604c5bd1ac9 0xfcc4a44c8d8d8e 0x25267558b4887e7)) (q (w 0x1e525a4ca571a41 0x17044e6479583a2 0x33ae35f8354939b 0x285a141c5e30505) (w 0x1b7c7c44a1784be 0xd3e1f8834e99ff 0x2ada1f8c3df1f51 0x145c11e4ab7842e))) (q (q (w 0x34862f38f8a847b 0x3ec2313c6b90c4d 0x8a47264d5b8452 0x2d8635f8b609acb) (w 0x2db20d3c261034d 0x11e46884b6d8b82 0x382e3618e169a23 0x37121c1c6cf0705)) (q (w 0x16ec1f94dc58b8a 0x273636389cc87e7 0x22ea706c5bd1c19 0x1c041a748bb8b82) (w 0xe3c1c48006869f 0x393630f85da9c2f 0x2af62df818b1579 0x36be6d7805d03d1)))))) (q (q (q (q (q (w 0x1a5262bcc570a39 0x1bec708880f0d1e 0x152c3f44e11875e 0x2c2e585886c9cfb) (w 0x9f22fac5f507f5 0x8ac524427d8636 0xd9c3f4431b9ce2 0x262c20e84a49d3f)) (q (w 0x3ace0bb885a883b 0x20064008e7b0015 0x3c5a4ddc0531375 0x39ee2c0857902e2) (w 0x3b8e02c805d1ae5 0x20da6bfcd7f11f9 0x15f26a9c7591aa6 0x55c33547f38fe6))) (q (q (w 0x372c32182850cde 0x8bc022415798a6 0x23da022c16b02d2 0xa1643a89330302) (w 0x1a226e5c0590355 0x7e2344c1df073a 0x221a78bc1f30396 0x2b5c46c4b0b9616)) (q (w 0x3cc62558faa95af 0x3c8a6edc1211bb5 0x3dd44094f45935a 0x36dc2cc41fd83fa) (w 0x39c41d04db78b2a 0x28b431f4f7b9dae 0x114c6cc4f898c72 0x17cc2fd8ae89b33)))) (q (q (q (w 0x142c4c489de8bf7 0x244c107881293bf 0x59a107c45b10b6 0x27ea22dc03b0446) (w 0x221a574c0e701ca 0x3b7a7c5c82106e2 0x3a845a34edf8272 0x21ea5a3c3fd15da)) (q (w 0x3c45a24ea18eb2 0x1fd626687f4968b 0x26127c9c38907a1 0x2bf648d88ed15fa) (w 0x3ea636186b70df1 0x59a7d8c3631349 0x213a7e4c16d065e 0x36b447d81751dda))) (q (q (w 0x28f651e8b869b5b 0x74a776cf9b0185 0x1a945b54c439886 0x3fce2a98a129f37) (w 0x2eaa7fac2ed17d5 0x2d5a7fdc7d9160e 0xd844884ffd83be 0x195c0564fff906a)) (q (w 0x238a400c4691002 0x9c41a347ff8ffe 0x336414c860ea007 0x154c4104cd984e2) (w 0x1dfc3935005910e 0xc7401b80ef07f6 0x1cb40a6814f09ee 0x75c628873d01aa))))) (q (q (q (q (w 0x1cb40a740378aa6 0x75c01b873d002a 0xd9c2a98109119a 0x147c24189b2802b) (w 0x1ce43da873d1476 0x19845378bd0806f 0xc1c52440d5899a 0x147218ec3af0762)) (q (w 0xfee5208a2b1116 0x1a6227bc3ef16b9 0x16d424646998bb2 0x20dc109882c891b) (w 0x82c42d4a6f903e 0x23947dc887a96bb 0x2f2c4ed83f497a3 0x1fbc68786d898a3))) (q (q (w 0x2b52803c4ab0ab2 0x5c04390098846 0x74c0a7814d0682 0x1d0c398876313e2) (w 0x174c2e78465200e 0x156444a890b122a 0xd02043c10902b2 0x1d0c3b189f105aa)) (q (w 0x42400d80870f7e 0x2f3c46d891f105a 0x15742248e9c810f 0x5665538409135a) (w 0x225a59cc4b51671 0xbca803c1210256 0x3912806cd9d1fae 0x243453384e70332)))) (q (q (q (w 0x16fc3928ac08333 0x37ba0ccc19908fe 0xac39f8a678d82 0x394c489402b8052) (w 0x1a6472280a09bdf 0x176457d889709ce 0xac73289190d82 0x190463f402b8332)) (q (w 0x387c14582388333 0x1ae47aa44e79b7e 0x1ebc76846998d4a 0x27bc4fb47af899a) (w 0x24c09181e895f7 0x16fc7828bb098ff 0x31ac00d4bb18316 0x36a2768c1df1ca7))) (q (q (w 0xd1c1a88da99fde 0x7cc6518d6e9e0b 0x16b44de4f5583be 0xfac73984db1202) (w 0x404e0c085809203 0x339280cc1df18d5 0x77c39f501b8e9a 0x1cfe00d901918b2)) (q (w 0x25cc3c9c6c90f25 0x6c2de874d04ca 0x16f46a68be0a033 0x114456d86390bd6) (w 0x16f43a6901913ba 0x277628181668bd7 0x406613287931cbd 0x77c0f98ca31b9d))))))) (q (q (q (q (q (q (w 0x19bc328845ca03b 0x1462328c00317c2 0x152c816501f8a96 0x22b44bf898112ca) (w 0x408631589591252 0x252a714c77d1c51 0x1d3432e89732042 0x26042bd8964a043)) (q (w 0x11fc81050279296 0x2eec80e8c590bd6 0x2d6c80c50218036 0x2d6c13a8e5e96b7) (w 0xeb44f48c9896b7 0xdec00383af1d5a 0x2d6c0168113068e 0x25ec2f585c50006))) (q (q (w 0x1a22089d0211fd6 0x333466c8b4f1c56 0x22243c985e904ca 0x1c0400181df081a) (w 0x6c4b986898072 0x3afa089c1132042 0x17a41aa83570532 0xa6450b839c86af)) (q (w 0xe4380888903be 0x13ec617439da042 0x40843c98633073a 0x44c13a840d14ce) (w 0x123c331863c873b 0x19bc6f182f289f7 0x21ea331c1df0c36 0x254c4b48945188a)))) (q (q (q (w 0x2d3c1ab4b5b9026 0x198a1abc1df06aa 0xe7427d84a30c62 0x222401c8357004e) (w 0x103453390210e02 0x185c3c9811304ea 0xd5e81087011112 0x1c041a38dd31d9d)) (q (w 0xdec6e98006873b 0xe764bd8adb073a 0x33341bd8f03000d 0xe764bd8feb073a) (w 0x3ce44e786330cd9 0x2b0c0028701061a 0x77c01c839d169e 0x40840898357199a))) (q (q (w 0x27b441e44fb8bd6 0x25644a5897f1102 0x198e724865d102e 0x2a8425c86311db9) (w 0xa645618f390c52 0x333418684fb169e 0xd5c1ce86630a1a 0x4074089801b0072)) (q (w 0x77c81087010b8a 0x273a089c5eb000a 0x130c04a84a30c6e 0xc3479c85db097a) (w 0x44c2f580050d8a 0xe7625e811286af 0x257c4218ec3110d 0x20f2261c951130e))))) (q (q (q (q (w 0x1d141e344fb8cba 0x13344678b8707ee 0x14345208a128a1b 0x18c632e897e8a1b) (w 0x392473f8f810a1a 0x13ec2f581131eaa 0x19744c0450d8e7e 0x6c1ce850d0cc7)) (q (w 0x190422e435786ae 0x2cac5f0894908de 0x2542f580030072 0xd5e08984bd06ae) (w 0x1c75f8df506a1 0x1a2431b81b7189a 0x17a41ce8ab50946 0x9d420688890f26))) (q (q (w 0x44c04a83570d92 0xe76364888886af 0x5ac1148f090ddd 0x3bbc4e2422982da) (w 0x25411485670aca 0x4a41a981130076 0xd5c35f83871d96 0xd5c35f8387154a)) (q (w 0x2fe2e280be8453 0x12f46e9900f0ca2 0xc040118adb012a 0x33341a38bed1d9e) (w 0x1afc08985eb03be 0x1436114835712f6 0x117405f80250945 0x374c80783ef0ca2)))) (q (q (q (w 0xc3456d84bd18e6 0x2542f5800303be 0xdec00381130452 0x961ab897b0a1a) (w 0x941748ebb1b65 0x25ec286837b000e 0x992012c11306ae 0x3f342e2830d034e)) (q (w 0xd1c372852b18b2 0x9d444487930c3a 0x1afc0018005004a 0x3fac1ab402586ae) (w 0x4a46754025804a 0x14541fa40bf870e 0x33cc0b58edb0dde 0x1afc13d83f91fd6))) (q (q (w 0xa401c83870252 0x8c018826f04ea 0x185c4444023817e 0x9c57240bf8d7e) (w 0xc43a687208227 0x1afc2e2809b094e 0x9ec80d4031804a 0x1405f86bf070a)) (q (w 0xd520d3c113004a 0x1afc08981a7153e 0x193c56741a7817e 0x30bc7558303000e) (w 0x8a418a8da88453 0x8c012800504de 0x9ee35f81a7185e 0x9400283151e09)))))) (q (q (q (q (q (w 0xc5635f8c2f0046 0x9ec18a80ab0451 0x1ba433540ab834e 0xe1400380c90c9e) (w 0x3aac0ef847f06f6 0x2262018c0ab0062 0x2c14223846f1816 0x2acc5f08ced0abe)) (q (w 0xc42e082330276 0xc635f80051d56 0x3d542e983591335 0x245c4b18aa51d02) (w 0x8cc2a08ced0ac6 0x12d425586bf03be 0x197440b40ab8062 0x12d467f89728193))) (q (q (w 0x11fc00d86bf11a6 0xc405f80ab0046 0x271c23884a08047 0x25420585c113c2) (w 0x77c5718cd50076 0x1b2c6c285c103e6 0xde44e540318252 0x59c28580b48157)) (q (w 0x1bc05e89c701f6 0x10042b440b598fa 0x24e403e803301f6 0x2ac05a800704de) (w 0xc465181f919aa 0x7cc80e80950076 0xc6094802303be 0x277203ecaed1555)))) (q (q (q (w 0xc47aa40ab8a12 0x2d62de8f2e8063 0x2ddc79c80e71a49 0x18f205fc30d0d8a) (w 0x39120d3c4551a8a 0x7e2114c0e301be 0x3514032426f83be 0x2445d3844b00d6)) (q (w 0xfdc03c8fe880cb 0x4bc09a87bc80d7 0x61c04781e884f7 0xd5e0938602862b) (w 0x4dc5a68217001d 0x3af46df43798262 0x19a4717440195ba 0x111e2048d2b1852))) (q (q (w 0x3644143802d18c1 0x3f2c155402d9852 0xa1e25a8f350892 0xc52155c1091321) (w 0x8847474449843e 0x11be4c689648897 0x37ea238c6bf0f81 0x8840d444a18b86)) (q (w 0x170c09b81ef03e2 0x143611084a08353 0x4340f885c30dc1 0x99c6144515820a) (w 0x1d3c1c482c68abf 0x66c3d942c783be 0x159e0cb87b28acb 0x3eca2f4c1970761))))) (q (q (q (q (w 0x180e46a81f10b8a 0x17a60ef85e90625 0x18de32c8fdf1305 0x23542f4830512d2) (w 0x260c7a0839a8bd3 0x19744bf86590d76 0x38430181e10e06 0x23541e783291c02)) (q (w 0x3f8411283ab03be 0x23521e7c9770bd2 0x3f4418289690c6e 0x2b421e7c3cf07a6) (w 0x3f445b245e98dee 0xed43184603860a 0x7cc7d9860316fe 0x27417a81df11de))) (q (q (w 0x206c04080050012 0xed646a83cf110a 0xd643a788cd1081 0x23bc7e88a7b07b2) (w 0xf667bf808103be 0xf62301c31b0761 0xbd446a881b076a 0xed618283cf110a)) (q (w 0xf661178d3b0e9d 0x8bc1ec89d30571 0x3bdc17583d28573 0xe445ab43d993a6) (w 0xf6469d81df1dee 0x196472289828723 0x1d0449f8c3512ba 0xcfc46687610116)))) (q (q (q (w 0x19644c143d98212 0x25fc5d282348c6f 0x197c49f865d05e2 0xd641b3898711aa) (w 0x7cc116886307b2 0xed415c88410722 0x38418280e901b6 0x77c47788d501ca)) (q (w 0x36e1e7888505ea 0x38632c8c1f1305 0x8b632e8ad10e05 0x36c6b080e111a9) (w 0xd9c52240db83be 0x17a2070c1091a3a 0x1c0c2cd89690cba 0xf5464d81f30072))) (q (q (w 0x23545f78a551d5e 0x261c39c87b501b6 0x34ec3a783d48573 0x7dc78c4391845e) (w 0x7dc1c8881a83ef 0x340a0fbc2b911aa 0x7dc4318e710636 0x36c4cf81df12ee)) (q (w 0x37c42b281ec83ef 0xf5215cca5f1f5e 0x7dc4428225058e 0xeb44f483d6858f) (w 0xebc0cd82c701b6 0x36c0fb8885044a 0x2e0c4ae41f78dbe 0xcbc0e242c78b42)))))))) (q (q (q (q (q (q (q (w 0x36cc32c86d48637 0x744118432f85e2 0xe4646a81f7065e 0x2ec6e18567075d) (w 0x196432e898312fe 0x76c664857e8177 0x304c1fb83af02e2 0x8b43d38e4f021a)) (q (w 0x2ec25585d10f6a 0x22142e28969058e 0x21040ef88ef0722 0x235406d81f712ba) (w 0xeba05dc86303e6 0x2ec32c89831d62 0x307a05dc8d501b6 0x235432c89831faa))) (q (q (w 0x23547d980bb14f6 0x76e32f88d48177 0xeba163c195075d 0x393c2e9439181b6) (w 0x16f405a822d0956 0x18dc4b481db127e 0x7d40e987390f6a 0x67c2a288850212)) (q (w 0xb1c431839102e2 0x77c47788d50176 0x2ee0fb884101b6 0x24fa06dc2f10e3d) (w 0x15520fac8d5065e 0x393c3e88585002a 0xe42e08841129e 0x60449f81df11de)))) (q (q (q (w 0x206c10280810cba 0x241c4ae896903ea 0x7d646a88850176 0x17f433584b91691) (w 0x1c0c74881f78c82 0x25fc0fa822d8dbe 0x2ec46a865d0c6e 0x8b44bf41f5927e)) (q (w 0x235432c865d1306 0x7d42e280bb8176 0x26c0d441f5927e 0x235432f81f4845b) (w 0xcbe7b483e283eb 0x2ea1c8c63711a9 0x7d40ed893f0b7a 0x7d60848ff68177))) (q (q (w 0x2ca21dacd9d0c6d 0x22ea1e7c9870a82 0x393c2ac894f15c2 0x261a1ecc8410a82) (w 0xf341f1c37120b2 0x173c3df877d184e 0x330405d891d0432 0x12f431888d50c6e)) (q (w 0x9744c3454591aa 0x11fc2a285410ab2 0x23547d980bb1082 0x2ec1f1891c84bb) (w 0x19744bf86591306 0x313c2eb43e391aa 0x261c36b86d909fa 0x268450785cf20b2))))) (q (q (q (q (w 0xf8c55d87790ef6 0x12ac25784b107b2 0x210410c8975125a 0x97440d80bb123a) (w 0x19744bf86591306 0x156468d43e391aa 0x33fa2a2c21906e2 0x15144c39059096a)) (q (w 0x19744c1897f07c6 0x210446a89770cb2 0x97440d80bb123a 0x2fdc36b43e3927e) (w 0x173c0a8898709fe 0x12bc25883d920b2 0x9344ba892d0956 0x1de439689a1006a))) (q (q (w 0x2aec31b877b141e 0x206c49f865d12fe 0x76c1f1836d0432 0x247446a884104ba) (w 0xf3c2e940358176 0x1dec50780350a8a 0x76c1f1836d1576 0x235410c825d1036)) (q (w 0x25a442080bb123a 0x197c22f893e806b 0x54646a86591306 0x1bc20acc12102b1) (w 0x33cc77b86eb0662 0x13dc7d586170d76 0x3c9c3d981591fe2 0x197c49f869d097a)))) (q (q (q (w 0x19644c1865d12fe 0x25dc01a803911aa 0x5ac05b816883b7 0x268c77b835901e6) (w 0x3f5c6a4864105d2 0x2ec48e80211b3a 0x253c4b489870a96 0x12f479387b302b2)) (q (w 0x25dc01a80390d3a 0xd8c2338a8e816f 0x2dc082811f11de 0x253c0a881db130e) (w 0x12f479387b302b2 0x260c4bf893f0d3a 0x25dc32c865d0cbe 0x2474010896911aa))) (q (q (w 0x2de01a80390176 0x4164079c7372019 0x2dc32e897f0722 0x27ba05bc0bb11aa) (w 0x197c49f80b70972 0x2de46a89770722 0x25dc4f784b91f65 0x47e46a863711aa)) (q (w 0x88c60b8fbf020d 0x221401a80391be2 0xb641da4107816e 0x23ba0a8c8d5023e) (w 0x2b443098987049e 0x1c0c4fb8cdb18b2 0x19744d0863712fe 0x23540a883cb0ef2)))))) (q (q (q (q (q (w 0x2ec48e802112d2 0x8608f80350072 0x88c08382b91511 0xd401c80bb123a) (w 0x8601080b7110a 0x27dc60f86db01e5 0x47c01083910e06 0x8605d80350072)) (q (w 0xa6a01ac3670681 0x2d2433740b78aa6 0x2efa083cc790177 0xffc6af411f8906) (w 0x56614b89d482a3 0x7b20b4c1df1181 0xfac5a3416b9376 0x20940c28c3283b7))) (q (q (w 0x20fc25e869d1e4e 0x197c32c883d1062 0x20c2126c8270cba 0x9342e2825da08e) (w 0xa6e5338020849b 0xae62ce859f14a5 0xb5c1e2824d14dd 0x2092126c215106e)) (q (w 0xb5e60b8c5d0942 0x271c1fa83fd0e89 0xed63c180208723 0x820e5c5b30395) (w 0xbac38c43cf9af2 0xcec1eb86fb0662 0xb5c41081f30b66 0x934416883703e6)))) (q (q (q (w 0x14c0e5433b8b76 0x29ac659818b104a 0x20b419d8ed71762 0x209219dc1f3049a) (w 0x255c5178c5d14d6 0x7cc2dd833b0eb2 0x195c41f433b906e 0x20fc32c882687b3)) (q (w 0x1c0c2ee8af307c7 0x3174412808f03da 0x119e32f883088bf 0x4c40f7809704b9) (w 0x20dc0f9875908be 0x13fe55c801a88bf 0x1aac2b4801f13d5 0x67c1d686f91aa2))) (q (q (w 0x29241c982c11526 0xf541eb8e05063a 0x295c1128fdb1446 0x7e01c8bef04be) (w 0x39f44788fb9110d 0x166c75b431d97a2 0x39f4558431d863a 0xa9415e86fd0b36)) (q (w 0x1b8418e82f5075a 0xd6453d81f3003e 0x21ea18ec1df0726 0x39f44728813192e) (w 0xaf417a86fd0b36 0xc740b883b1075e 0x7cc00f801b0dc2 0x77c1ac8a7b045e))))) (q (q (q (q (w 0xaf434d89aa857b 0x3bfc3928ef8857b 0x2040eb873d0e2a 0x23c4443881d0232) (w 0x1b841ac8393057a 0x77c00d803917de 0x29ec11781f3003e 0x1be43428702803f)) (q (w 0x7c53183d30582 0xe6a00fcbef0072 0x369412c825f0dbe 0x182a00fc1df003e) (w 0x285c5ab42bd8d76 0xc7636f81df07aa 0xc1e35683071c21 0x39122aacd510df9))) (q (q (w 0x22cc157824901d2 0x67c5c18d2916e2 0x159627d801a81d3 0x4342b3c65d11d5) (w 0x77c370801b0aca 0x17a6199801a8aff 0xf4c14c8a170bfd 0x205a305c2f11ec6)) (q (w 0x3f8c00f860b1cca 0x5453f46318036 0x22044c080158102 0x28c11881ad0cba) (w 0xc7400d81f30c62 0x77c37086df1c92 0xc1c3664631a08e 0xbb42e285ff0e06)))) (q (q (q (w 0xd641b383d31282 0x173231bc01f03be 0x1a1425586fb0b36 0x10cc14c8eaf0ce2) (w 0xc1c2ff82ed07a6 0x77c2e287030d9a 0x25022e6c01f14ae 0x283c3f385cd1a8e)) (q (w 0x18dc1a087611456 0x6c0f9826b0cbe 0x17a42bf86df1c92 0x384231bc31d0c62) (w 0xcfc3b782f50d36 0x1ee436687631342 0x17142e687030f7e 0x26047f2836703be))) (q (q (w 0x6c0f986310c6e 0x15fc36f8e49063a 0x159c00d84fb0bd2 0xab227dc1df0036) (w 0x67c6948bf908a2 0x1c940108d9f11c6 0x295c7ed85c5109a 0x13ec3708e43003e)) (q (w 0x3aba2bfc6df03be 0x12ac64d8ff50966 0x1ed42e785d30b36 0x21b45b781d70e72) (w 0x295c40282170afe 0x1b8472184fb003e 0x1b7c0ef88df1052 0x77c00f88df0c16))))))) (q (q (q (q (q (w 0x11aa2bfc1df11ca 0x1684323446b8b8a 0x11ac402820911ca 0x238c42687250042) (w 0x2cfc0748fdb0b8a 0x295c46f857f020a 0x223427d85ef003e 0x1b8436f8e4311ba)) (q (w 0x3a60ef8829117a 0x15fe0cf8deb1b6d 0x3a607481df1951 0x147c1fb8b0f0c1d) (w 0xbd419f87610f46 0xa3414c8f411d5e 0xbac14cc3d306b2 0x6ee31a81ba85d7))) (q (q (w 0x11b419684d10b71 0x6ec37e86f91fa6 0xbc450b83d28377 0x392459f82eb0bfe) (w 0x1b7c00f86e1044e 0xbae07484fb03be 0x13463fa8b1f0f41 0x20847de887b10f2)) (q (w 0x20480a86f88b9b 0x1fd403386590d36 0x182c00a88108c17 0x20744f6895e802b) (w 0x2044d74015802a 0x182e41a87f90cc2 0x1734305865f0029 0x8c400d81ad0bbe)))) (q (q (q (w 0x17bc0ef801f0dc2 0xbac0f980e909f6 0x5601086df1c92 0x8c643284d110b1) (w 0x1a6c1fd87530df5 0xbac15a87e885d7 0x23246cf895f06ce 0x295c7ed82311b3e)) (q (w 0x207c6cf88348463 0x8c652b8fdb0462 0xebc757817102f5 0x1d8c536833f05ea) (w 0x254c3d2879f099a 0x1b841188af51d52 0x7cc07481df003e 0x5401086df1c92))) (q (q (w 0x18d437c417b860e 0x16fc2bf832d055a 0x540bd8b831a52 0xa6200ac01f060e) (w 0x1b8400a85ff05da 0x13ec07481df003e 0x2de200ac6df1c92 0x20d20bdc2ed1e82)) (q (w 0xebc5c181711bba 0x326c60f859b065a 0x17fc183802107c6 0x43441b882702f6) (w 0x1b847248015167e 0x13ec0ef86df003e 0x3aa200ac1f301d2 0xc72074c837021a))))) (q (q (q (w 0x6ec31c4015802a 0x2cac787817b8c82 0xce438189ff0c0e 0xa2c2ff827904ee) (w 0x77c00d83191832 0xf5401c822507a6 0x8c600a801f14aa 0xa6619c840713fd)) (q (w 0x291c74a89df0089 0x3dac332860d0532 0x3abc1d58b1d0656 0x17fc18386cd02f6) (w 0x295c0ef86df05da 0x8c411283d30632 0x29541ea80390e06 0x2ae20bdc015003e))) (q (q (w 0x1f2425587bf0ba2 0x6ec74e89f7010a 0x1be46f2859b0a22 0x6c18c8a570dfa) (w 0xe4112822f03e6 0x5400f8a5507aa 0x2b6c2fe86050c82 0x5ec34782651626)) (w 0x5c400a80390e06 0x2f7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,117660697714840),(13,46),(15,117660697714861),(16,1982578),(17,136903090692231),(18,963884132261617799),(21,8966176086144683466816),(22,609136323207223069423942680744),(24,113811735502881),(26,11437526291493953937430),(27,710606902247952746125117874198),(28,1826969),(31,65289410570967669760229511),(34,4381495708741934918596408827347078),(40,1282437145588709876344517400990511179273355296),(50,8191291231262745960587),(51,284753715345052483775252078606),(53,60149335686491133622616095),(54,122609438769182),(62,5030617007165647166165338482663622),(63,1058448728380383377),(66,927828394320977935),(67,614089290961820438820022648863),(70,1582191371073917348503010435743750),(84,1094503914617938054),(85,7859263322892843270280),(86,1053941280395296874),(89,66800826086393288456257672),(90,1058466322915647623),(91,12618117929805699014681),(92,10551830369978246414353),(93,15839330480),(95,8966135553199758074039),(99,1026919682966642856),(100,126453501255696),(101,708186330525489717430808944659),(103,15772483665),(104,282270278373146871828672757766),(106,284754017687192385712879280150),(107,1040455773703315625),(109,129206509379729),(110,954879131560116373),(112,36572035410387666330664985),(116,6937183313322238469103774650261559),(117,64383048328715367900954771),(118,136125575894832257351907518491613175422997),(121,9150675060876337741968),(123,7121258451406152687760),(126,9187586551875783532696),(127,1004403328727646255),(128,968387730009702535),(129,477896845173195353846318374943),(131,1933488),(137,999913480378310791),(141,8191178615430451511443),(143,217903744039531901117022855194),(153,8117382631936224346265),(160,963870386419859607),(162,1040450275608510671),(168,1040453573606457545),(169,6678442016945235763340),(171,8670996659617975091380),(172,1108012515215155369),(173,240186664156269352916145717279),(174,37887480728195765903539943364824760456),(175,1121529912845025458),(180,12281446446),(181,4503140638787713127365674190127243),(189,117660697714843),(193,1825580289944514897476308764278790),(204,1058470172078850254),(211,8707921670763091452043),(212,65894390138245978464043143),(216,136905507037357),(219,127007485927569),(220,86742825899817444212711450),(224,62871780292669494613074056),(229,986376289861714060),(237,8412715214940224954507),(239,1581239),(242,14966063134),(243,129756265291952),(250,86441110935733452277014553),(251,1112518316080783567),(252,105563720744993),(254,86443509197128211359801366),(257,62871263855890825760309384),(263,105563586428961),(266,83572547919905),(276,1058466322848080019),(278,65894390201300223350005895),(281,972895730905047175),(282,9187518997881372934296),(284,1121523315976356008),(285,1103507265045233832),(286,846816880043695580120248672326),(287,842259452384034912),(288,15705161824),(289,8043645193034236928064),(290,614092615507828886501460099206),(291,94018043199622),(292,98416089710726),(293,124804368777350),(294,83567246057496),(295,113643491624268673533354039),(296,1000285777286429109445917474850),(297,92918531571846),(298,95117554827398),(299,99515601338502),(302,13825671192),(306,16242262243),(310,122601586933790),(311,100615918420001),(315,100066833784966),(316,126456052383911),(317,6752224489090489335836),(318,247606446115877201146695401500),(320,239478555724302879372056982676053456799775627191435274),(321,31738066224962816346259490),(322,8043708259925788049435),(323,1058459725644382346),(327,9076626847211648532614),(333,1058472919313989746),(335,113812943741073),(337,102815948316811),(339,9150512885652569923662),(341,86441553675610017862246425),(342,73148646162831089302077611),(343,128654404575370),(347,7870367244415686452791706793541649),(348,117269494288334069109948482),(350,1121523866068074662),(354,73753441172580725109211307),(355,120409074057373),(356,1585396267960959008),(357,56830298138663674387236916285111795743),(363,549710363109187390623024554008),(365,117269494144196338226946082),(366,8117346603139205382289),(370,932332544376094859),(382,11289920813158069854226),(383,11289920815357093109778),(387,133605025603765),(388,3579078226246335963158),(392,9150422813660022513722),(393,1089971177462849682),(394,67101286662874168734916747),(395,128654941454504),(396,869297543963713689),(397,6826110546776555733132),(400,122601586679838),(401,7626485626920758319577906935300162),(402,34760011924706101771714630),(407,8670996659618042208442),(409,15435825199),(410,3039519),(413,986406526094942232),(414,11437499272096421175334),(419,1121499123901980838),(420,12618009843414642122777),(421,9187519002831255437463),(423,135805458309325),(427,8191322748760469225625),(434,123617129618052973334986786),(436,11806208973589042167833),(442,2434136759790973803798492227059736),(443,1990871),(444,64985629549024475609833505),(446,106113476526113),(447,609137531358175833121845559430),(448,29319808829438023770046493),(449,8486502173637977514081),(456,68916704772862492212977809),(458,7637731257222756966542),(462,1044962121035997319),(464,86871888756769),(467,86446239720617418101612566),(474,136904970092658),(479,8154420235271450837128),(480,1764730584649793254458840997609486),(481,1917134),(483,126454440779806),(487,1017933926738837618),(492,128653061644312),(497,15704719384),(499,14794739153262386675778),(502,15436726368),(504,2028471242300489109506482273075206),(505,120410953392282),(508,999912930488664206),(509,1022573837773095336522956595222),(512,75264709109551801554010280),(513,75264303281182181755904153),(520,4990044759713571380216788923285672),(525,14362001441),(526,71637267527380069558861966),(527,11437823583496326922262),(530,1004415972641783886),(537,15772450992),(538,313095504809186275352175777794765800718471),(540,564567458592767445992035500180),(541,86742604520875811462660118),(542,70125667467947568205463687),(544,125359091155125),(545,1026942225639629000),(546,122606217592879),(547,69823805010983480225874097),(548,8191070527389523124363),(549,8191223650876835086475),(551,1103514964244193426),(556,995415378242396298),(557,65287861012938631364616327),(559,67103315791208728787951640),(563,113259898593304),(564,927840490828922958),(565,932351236409311377),(567,1035911484024758359),(568,9113515811417938247800),(570,15705301151),(573,5801338663746843266007961497813024),(574,824242854582894622),(580,29319845736435318991872026),(582,16309199005),(592,968361891486474387),(601,1026941673333424296),(603,106114483216529),(607,71334777800044979741229201),(609,6937198175856412664564704217071704),(617,12470512453668838203410),(622,16712098012),(623,120958292951208),(627,9187586563973565923510),(632,27808651550416138681237526),(635,75264303267668084808868045),(636,16309240014),(639,1687648),(646,968380033428332691),(647,1925296),(650,55011991550713478718365719),(657,8412692696942356586638),(658,55616823422433217888854151),(661,1121521114201645228),(665,75264598447103410295136438),(673,609139949984645883962880000168),(674,36573585072016539659739153),(676,1925169),(679,19647110815760756311769105),(682,129757003456668),(687,1040455773166624807),(690,15436283928),(691,126456051449903),(694,136905507012792),(695,819754099772031030),(696,9150512902143969075257),(701,12987052816778589241376),(706,29319808829440772280672285),(713,999919527893639322),(715,74960116241692341310070841),(722,123314123386407213708361757),(723,247616118703174372530829410332),(726,1026942225773822109),(727,1794253),(740,810742502202245148),(747,1621353595046060072),(749,15705358563),(750,16577749207),(752,1090000867430719627),(754,206716307021912),(756,1884256),(757,120410416275591),(760,8966176086144348250251),(762,98531328466168114862940166),(765,4464575984432851640345),(768,14967037982),(769,8412584595154512593049),(778,1621353597059530792),(785,16376447196),(786,927847086824210465),(787,75264598406561664846864536),(788,1117020816129196200),(797,58035339139943329654644769),(804,111829881506892948957519927),(805,1058458625931321514),(816,12618090910408166268950),(817,136354877866031),(825,1062977069368320145),(830,10588683330128273858582),(837,5801308950768048777645503533146144),(840,1099011914909606109),(841,96768634372126),(843,74962403921718345767469234),(844,75264598415572714405855416),(846,1058467972115472523),(848,133605831139541),(849,503637843795665278203456558679590902759458),(857,75264672153005564112576664),(859,1117027414004367540),(878,8966104026902922125513),(879,2040001),(880,14362787926),(881,14564114486),(883,9039881982802352586920),(891,12987052816778924843040),(895,67101286662874168734933134),(898,14351864145614343323654),(899,69521425946094037854437510),(900,14499438098204019736582),(901,9187577556224555385055),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,3449143),(907,981883686357368922),(909,3547451),(910,1860050425496748082),(911,129206509240465),(913,9187519002829309534377),(914,16309346526),(918,3449113),(919,3514649),(920,3547417),(921,3579078221848289452046),(922,3416349),(924,3383583),(927,1499200),(928,3514655),(929,3547423),(930,936862535235395729),(931,247606446115881701997610811420),(932,7896048723000072126550),(933,126456722620463),(934,16309272759),(936,5866722219609308266574),(938,5608458770086332391440),(939,3186995),(940,711654513232846881),(941,999918978607997129),(943,129208119992489),(945,3547447),(946,1053959970750283865),(947,3383611),(948,3416379),(950,128655745876015),(951,13872496542762679066649),(952,8670996659617572446408),(953,129208186937489),(954,80273610948675),(958,3547457),(959,3187015),(960,15705047104),(962,14647165200672710262850),(963,14942313105852063088706),(964,711649014735487006),(965,15052993570294320398402),(966,1035908187906162790),(970,708167596529302768272017711126),(971,12953428125),(974,2810177),(976,284755528881373903497283764246),(977,3514711),(979,3383643),(980,1292583126337929242),(982,3514715),(983,299616249518986732075724759071),(987,8117288054694580723851),(989,8191286701821508427915),(990,702641815480746012),(992,1116972981198831736),(993,1053922586415644778),(994,10551974491763392094230),(995,8228076619823291138216),(997,130305013317679),(999,1108012517094400166),(1000,3579060201952221806617),(1001,819741997224173593),(1002,1026919683100868776),(1003,2080514063),(1004,3416435),(1005,3449203),(1008,8966117539901095518355),(1009,136905507037415),(1010,11806208973589243494429),(1012,36574286124867380446691360),(1013,14832738480),(1016,16376315990),(1017,27808651527870649867649038),(1018,36574286205931623916429337),(1019,3383667),(1023,8043618185727237677083),(1024,981897980545433768),(1025,1121531561642492085),(1031,121510397894811),(1042,684627416971264024),(1059,5801279234161443803774831741747232),(1060,15532703502249109282872),(1061,871584748658467005220858331168),(1076,86441553801710807428620317),(1077,15704768542),(1093,93696068076206599713513494),(1095,819735405792378934),(1097,9076798001593969664135),(1099,864771402066083904),(1100,1089990971155439762),(1102,927821796849270862),(1103,136903694672053),(1104,8966081492959047106607),(1106,846849517572517510034774736902),(1108,80273610948704),(1109,2398324453952576544793),(1111,9150621013832787165384),(1113,932332544376094855),(1114,136904701575352),(1115,1108019114164265138),(1119,16510542031),(1122,9150512907648506642489),(1123,67101286662872519668744246),(1126,16926990841650492131713038),(1127,12618090910408166268998),(1128,16309256373),(1131,16644882552),(1136,133606166716623),(1148,963872582959571002),(1152,40380067302790532244005396149703917703),(1187,810742502202146832),(1188,1117022465396703432),(1195,702645114417979425),(1207,711652313672720417),(1209,15705358383),(1220,125359158403281),(1221,999912930287362190),(1223,1116998272918749241),(1224,10551947470165694996502),(1225,5801383230797183359292692140400662),(1226,770202407363797126),(1227,102816283811987),(1228,8670969627573977489550),(1230,1292568830941724704),(1232,3449209),(1233,71334297747781722267123744),(1234,71334297747797115429912608),(1235,837722313356206107),(1236,16309387445),(1237,1999021),(1238,1026940026482163865),(1239,1544752266454679566),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,2892063),(1243,3088695),(1244,1121523315976560841),(1246,1058466873409683663),(1247,1094495670428688586),(1248,932325396946477102),(1249,8523422700980246069390),(1250,68916963049800271264268430),(1251,1026937277300465809),(1252,8412670174545636294795),(1254,8523368657784717525126),(1255,133603213631658),(1256,8191075032089131901070),(1259,86441553801713007995387935),(1260,708131022280062442320593084447),(1261,1058466323519627465),(1263,1044960472708358344),(1265,10551947470165694996494),(1266,12953297041),(1267,75264229494199840073744536),(1268,128654740119690),(1269,1094477525801844870),(1271,129207918797000),(1272,10551974489564368805902),(1273,16375980203),(1274,19647258443765338347929626),(1275,15772483792),(1276,15705358542),(1277,136905506832562),(1278,15772434634),(1280,16510574799),(1281,1121531563521802441),(1282,15503966423),(1283,968361891486441614),(1284,2015385),(1285,963850593868234838),(1286,65287897906425678936473735),(1287,3514721),(1288,2892097),(1290,106115221495968),(1292,284753715345052498618726211606),(1293,1589821252104241226),(1294,1292566082363932698),(1295,29319845686888028321480733),(1296,1040449725382910154),(1298,120410416455834),(1299,1094495120404390089),(1300,29319845722916825407553568),(1301,3383607),(1302,130304208887976),(1303,986376289995858059),(1304,1445686270402805782),(1305,8929246551057766998185),(1306,12654984380961251581974),(1307,16926990787607296603275286),(1308,8929224051203585302685),(1309,3449175),(1310,10588976081698453446681),(1311,26599578080260235488083990),(1312,3383639),(1313,3088727),(1317,125359158419656),(1318,1117010367546597430),(1319,2892119),(1320,8191286716664982528139),(1321,14315123807345938333762),(1322,869297544836251801),(1323,229),(1324,9076798001594171072659),(1325,990912328437588107),(1326,999886538988003475),(1328,136905506881720),(1330,995415927058317345),(1332,1094504467595583658),(1333,986406526632845459),(1334,3416411),(1336,9187573047676253159636),(1337,12765664863547799822362),(1338,136905507012824),(1339,14362820694),(1340,1040449725315375251),(1341,12953428128),(1342,914317595439652998),(1343,26599578080260235488075790),(1344,126457662914590),(1345,58337496888945382551404692),(1346,128656686170142),(1347,8486340029205837258813),(1349,113262583087151),(1350,13825998912),(1351,19647110820264355939139598),(1352,67103463608377689448333345),(1354,126458200178774),(1355,106114483200145),(1356,113261911916591),(1357,708167595791243854139286085654),(1358,1040450275071565960),(1360,1117022465396441256),(1361,120410415964299),(1363,1040450275608486038),(1364,14564270256),(1366,1058470170803527819),(1367,15704260655),(1368,1917024),(1370,8523395675534191083655),(1371,871584445541320659455812247569),(1372,13825212463),(1373,11806208971939372072977),(1374,986375740105891990),(1375,968376734893449369),(1376,126457663193152),(1378,1121523315305160857),(1379,3039543),(1380,8191322756459936202887),(1381,8191075032089131925651),(1382,65289669010057027776749704),(1383,16712098028),(1384,135797337276502),(1385,102816753819802),(1386,16617236399593237087901235419493253126),(1387,9150449853955188408377),(1388,13872496542212319518776),(1389,16242229475),(1390,1026919682631073959),(1391,9150639008432972570679),(1395,986375739971518560),(1396,136905506381971),(1397,1116998270905163831),(1398,125358554357967),(1399,128658296782878),(1400,932333094467453063),(1403,1058466322848465038),(1404,1062962775448748176),(1405,129208187388104),(1406,792356587177400500631468638240),(1407,15772434602),(1408,1666461612217483314),(1409,8117436673482283974801),(1410,1026942225236975816),(1411,1802357),(1412,16376488156),(1413,9150449851754554531870),(1414,135797739880502),(1416,13651108582383788974135),(1418,7084369463005371957271),(1419,8412715217139449544904),(1420,1925237),(1421,564567761230167837053526679699),(1422,14765433011),(1423,958557),(1424,990912328974688403),(1425,11585073225236054728730),(1426,12986944724889504055321),(1427,1103514963975757970),(1428,16711876686),(1429,999912930219769991),(1430,129757875929289),(1431,986391134678106271),(1432,15570960433),(1433,1117027414004564148),(1434,1693488158186602552),(1435,932332543839166510),(1436,1058467972115964102),(1437,1693481561116835896),(1438,15772262573),(1439,963870386419859479),(1440,1040449725315760270),(1441,134703127896224),(1442,6899802945829683224716),(1443,68916963040793072009552011),(1444,15839404232),(1445,932333094467453067),(1446,968361341193633816),(1448,8191286724913869873287),(1449,36574286156395326617550880),(1450,13872496542762007986201),(1451,9150454355355659141272),(1452,8191075032088930558091),(1453,40213568967673396211968889119995977760),(1454,702614322790277145),(1455,15839469781),(1456,616564265157791339876579729574),(1457,8191286722711960797323),(1459,1121529913381945557),(1460,1058466322915647686),(1461,1121531563521802409),(1462,70730683825120790760251568),(1465,609139647826833824919875649704),(1466,10551929440923711389721),(1469,1108012515953549478),(1470,70730351792736862400528588),(1471,16926990841650492131688462),(1472,1022417731398590602),(1474,284755528844462396549617623062),(1475,12618117929806504124441),(1476,109412682498185),(1477,10551929459065653248025),(1478,1544788004408262688),(1479,29319698144468883111936022),(1480,106115221397657),(1481,136905574113464),(1482,13959503921),(1483,549700389471175569932198920246),(1484,134702725243050),(1485,29319698112917294823981078),(1486,29319698112917294823981070),(1487,128658297012282),(1488,869295894494912657),(1489,564565645462391544464620978314),(1490,1040449725517127830),(1491,999913480378343563),(1492,29319845736440270149648410),(1493,111829918476942290041921591),(1494,15839207605),(1495,129207784562893),(1497,8670987639219748421766),(1498,34760233285634986286137366),(1499,986402681496264843),(1500,16926990841650492131721238),(1501,16711925943),(1502,26599578134303431016497166),(1503,26599578080272879938953242),(1504,8191286701821508370577),(1505,127008761110697),(1506,990912328505090187),(1507,136905037242576),(1508,846816881224440323224990384150),(1509,1058466323519676623),(1510,113812943659143),(1511,1116998272919207993),(1512,450657930411919904025178538010),(1513,11806353092076122865689),(1514,12618009843415447429145),(1515,1040455772025577638),(1516,130873119857255742324334617),(1517,16712098014),(1518,9076798002144061571207),(1519,999912930286379079),(1521,85222285762590),(1522,824246153117777944),(1523,69521425946094587946287304),(1524,136904701247661),(1525,127007553093801),(1527,16241926317),(1528,129207918862540),(1529,10551929453568162258970),(1530,116009685147786),(1531,289712427268365160154757873716),(1532,4503237210804313755287719671758870),(1533,1108001519159402643),(1534,8523413698177427456135),(1535,136904701575337),(1536,1121529913046130869),(1537,9187519004480456212680),(1538,10551803340134145040398),(1539,136905574113496),(1540,8929210537655454359691),(1542,10551929453568162258958),(1543,1121529911972389045),(1544,12765561280205473407007),(1546,128656686366774),(1547,999886538987937931),(1549,136901345656862),(1550,8670969634171383144587),(1551,1999083),(1552,11437373169657520209951),(1553,133606502260949),(1554,5801155429879026014521381324292113),(1556,1040455773166624934),(1557,1121523862846480534),(1558,126456722743360),(1560,15839338695),(1561,932332544577454225),(1563,963870386016215063),(1564,6715331001493094449206),(1565,819690869933482013),(1566,616568497505077240885111349426),(1567,12550594707),(1568,1121509568993697839),(1569,27808651527870649867649046),(1571,932353985255563403),(1572,14765695187),(1573,1116992773347090489),(1576,8670996655769617293516),(1577,1058470171877425356),(1578,1693474414291255352),(1579,66495384587235043788128278),(1580,15503966391),(1581,1094503917571096746),(1582,8191322730618527293575),(1583,8523395679932774531207),(1584,74357350589985035205591175),(1585,819684821210210321),(1586,86748101947868244244430873),(1587,9076856552237752271049),(1588,129205166882955),(1589,1004408282301333551),(1590,96721149956649937485103136),(1591,569510452340436130371662635030),(1592,2398328957001978265617),(1593,136903426154641),(1594,129755325571232),(1595,1121529912375042229),(1596,15839338672),(1597,1108019114164297941),(1598,53199119357155448965939336),(1599,67101286662872519668801671),(1600,1933405),(1601,67101249760372774411485280),(1602,123615100291544634567647238),(1603,29319845686869884500394006),(1604,29319808829428677921341469),(1605,869291496448450713),(1606,8523368657784717566090),(1607,15772360905),(1608,125359158263965),(1609,15704965174),(1610,1589819052812550214),(1613,1925340),(1614,1058472369826644083),(1615,113652309244507546731610184),(1616,968380033428299918),(1617,932345738918355079),(1618,12953321617),(1619,129207784653006),(1621,1108019114164002994),(1622,1094503917570941109),(1623,1108019114164052149),(1624,13825916982),(1626,1108012517094400198),(1627,127008761372873),(1628,1094503917571219669),(1629,134702725243034),(1630,106114684543133),(1631,129205166907531),(1632,1925213),(1633,122610244829238),(1634,981904030141407378),(1635,15772377245),(1637,129207784661197),(1639,12654903332112488210463),(1640,73148203431966121018425546),(1641,1094503917638443206),(1642,125906967576609),(1643,8929282597448582807753),(1645,16711999710),(1646,106115221422225),(1647,68916963058801972490772634),(1648,1121529911972421813),(1649,74357867130350348140667015),(1650,74357866968201516813566098),(1651,999920078253801619),(1652,129207381958867),(1654,1121521666105204940),(1655,188030850195478),(1656,1094498968963309715),(1657,1121521666105114777),(1658,1121531562917822633),(1659,119861331779735),(1660,136904768413877),(1661,15772385453),(1662,16711909557),(1663,1121525515134009422),(1664,8486484144393913065499),(1665,1089973926376145066),(1666,3579060207452397232153),(1667,15503909023),(1668,9187573053174482428104),(1669,102816619602074),(1670,73148535450834849361936523),(1671,15772287081),(1672,4807480787639140784653320109416470),(1673,864788446711185552),(1674,16712015951),(1675,128656686448704),(1676,27506309415048039130251290),(1679,27506087995559712257204238),(1680,16242204841),(1681,1121530462130856089),(1683,128658297241686),(1684,120409073991839),(1685,1044962122311327951),(1686,47153494035810483368894497),(1687,106114214731921),(1688,128658297274458),(1689,113947088066166841755746318),(1690,1103511116020621519),(1691,106115020095641),(1692,1121521666306441416),(1693,106114483224721),(1694,8117409665079062012051),(1695,8633724803119682150415),(1696,846849518089030855946956030024),(1697,16711860310),(1701,7637771781922016583734),(1702,1058471271456186575),(1703,4990074469669792943508653083770934),(1704,121510666248348),(1705,711654513232322591),(1706,869296444452053046),(1707,9150548929847785488473),(1708,1058466322848464911),(1709,564548113897937091571311820940),(1710,1117010367815032890),(1711,999912930287362246),(1713,9150566911255912357917),(1714,68916925886063706448707724),(1715,4990044759108075033841701747089430),(1716,999901932352168093),(1717,10588976090494949449784),(1718,19647073926779507122053142),(1719,105563720712225),(1720,98416425255046),(1721,68916963058805820916039834),(1722,8412701699742960402574),(1723,7084198295981418356761),(1725,9076838540037124964486),(1726,981899631624142864),(1727,864793393237540897),(1728,8043645190835213647905),(1729,11806208973588706598929),(1731,8191196629278802469009),(1732,968376734960574611),(1733,9076838535089524097190),(1734,71032878404550149320876171),(1735,810742502202212376),(1736,8523413693780991590534),(1737,8191340745017036750987),(1738,16510476447),(1739,609139647826833824367904964742),(1740,68916963058804721269842059),(1741,71331087865690260811218976),(1742,15772287152),(1743,284755528844466903997535723542),(1744,842273745968119942),(1745,58035339135439730027274273),(1747,9076843046386672459942),(1749,1108012517093924999),(1750,8043618172539943247899),(1751,549711572035007005252333518987),(1752,824246153117778006),(1753,129756265054353),(1754,963870386017198219),(1755,73148203427459771806204050),(1756,1035927976296177703),(1757,73752703046042770454798419),(1758,122060489269402),(1759,1121531562649469094),(1760,105563317993505),(1761,1040445877024710791),(1762,1004416526491730054),(1763,1049465171377447046),(1764,136905037045961),(1765,8043618172539877081231),(1766,12617969311018801094687),(1767,105563720646689),(1768,7600896314770914394139),(1769,129207784399021),(1770,62871226962395530910769183),(1771,26296202859679909463449614),(1772,7600923336362504347663),(1773,64986551913254707258335368),(1775,133055739748507),(1776,810742502202261534),(1777,136355684114605),(1778,136355684122804),(1779,864790096045736000),(1780,999912930018467982),(1782,136354878570616),(1783,1116998266677551168),(1784,999886538719502471),(1785,995415378779332754),(1786,102816753819818),(1787,716157561896435770),(1788,15772483760),(1790,12986944725439192760337),(1791,544751651665454052805908234380),(1793,1035908187906162735),(1795,435806883542358030672054009992),(1796,55617118610871343442477204),(1797,133605092925618),(1798,71032804604059206840533146),(1799,9076838541688271716558),(1801,107),(1802,136900741677086),(1803,8412584594056007590023),(1804,932325396946477086),(1805,810745250310135838),(1806,65289410557456870878118033),(1807,136905037242544),(1808,13825720350),(1809,927847086958428193),(1810,113260301246494),(1811,8486367051903113371681),(1812,1950094376537686033),(1814,15436333086),(1816,15906095134),(1817,58034269170230913495998497),(1818,129207784390828),(1819,1121523865061089449),(1820,125358554357905),(1821,74357867112334299826929799),(1822,75264044968212307621019794),(1823,1058466322915647630),(1824,34760011924705551143452694),(1826,1058466323049865370),(1827,136349643120727),(1828,136353804386393),(1829,7896134288640320413774),(1830,1121524965713928361),(1832,128658297061440),(1833,122608432898112),(1834,129207784398987),(1835,869293696008568862),(1836,1058472916629209118),(1837,896308694488260742),(1838,98967590600800),(1839,1917158),(1840,7121262966551994310710),(1841,65288783476248604570755208),(1842,103),(1843,75263159357832243644145800),(1844,716156463526002742),(1845,614088687900872197106937569428),(1846,65592121861922765657014416),(1847,119311374590104),(1848,106115020071065),(1849,8670996655768945770638),(1850,7600761199081552486428),(1851,981899631557959818),(1852,15436824666),(1853,104577987061911124087291978),(1854,36574286124867380379582496),(1857,11806461178465904492561),(1858,20106541055310092706014396098122293270),(1859,8191178615430451536019),(1860,1089973926577488042),(1861,36890296136796300583487281444680253466),(1862,7084252339176946802713),(1863,8191075032089131860107),(1864,1117025764267278522),(1865,8191178615430451511449),(1867,106115221414045),(1868,11879686237),(1869,11584848044703789326362),(1870,8412715213290957521094),(1871,299616551934913580619228512281),(1872,711654513232322590),(1873,1116991675178483832),(1874,71032878404550149320851595),(1875,103371201321300480420937750),(1879,128655411265708),(1881,702614324535320603),(1882,614088082036005331642054951046),(1883,1802413),(1884,1026926829993599147),(1886,124806650757288),(1888,932333094467477639),(1890,9150548930945954291766),(1891,66496823744058005826723980),(1892,1099011913835569335),(1894,9076798002144061022343),(1895,609135415000036175628993880199),(1896,14966775872),(1897,609135416291474911569611686038),(1898,27808651527885493341773846),(1899,86871620321313),(1900,1053947873034772511),(1901,1121531561172869304),(1903,968374535332282392),(1904,69823878640316744065187990),(1905,68916963058805820781355147),(1906,1040418382992457758),(1907,11437499272096421175318),(1908,927847086018904097),(1909,66498447125093785481150608),(1910,4219246330294658346999938901188744),(1912,7896044219949998620695),(1913,1053921484755968033),(1914,1035926881885814886),(1916,9150620988537844391975),(1917,127557241798801),(1918,1094502817254269129),(1919,11437373169657520111647),(1920,106114684543121),(1921,1094503914618151085),(1923,11806208974138932191257),(1925,117661569302575),(1926,125358554284189),(1927,15705161775),(1928,1053947876525031457),(1929,1053947876122378273),(1930,1121502422235340957),(1931,8117432170432412352545),(1933,1121529913381945525),(1934,616568497062287809880083726488),(1935,129207449002157),(1936,932347937874485393),(1937,65289927079803932852248712),(1938,16644415603),(1939,8523395675534191108231),(1940,8670969634721743102099),(1941,74357498236005666428166311),(1942,284752808613717738307371589654),(1944,136904701222993),(1945,136355214311624),(1946,129206509478058),(1947,9150643532931039707292),(1949,1884366),(1950,128657222451279),(1951,1121529912375124149),(1953,8228112649719956013224),(1954,564565645203929936007949082760),(1955,96723215973969593341706272),(1956,12765583798204147130397),(1957,869282699617173537),(1958,136904970133680),(1959,14832697501),(1960,1094477526070435974),(1961,26297162157915291007500302),(1963,14765465781),(1964,122610244911168),(1965,8412557569709195894923),(1966,128656686399546),(1967,7932964730244871307328),(1968,819741997962543137),(1970,136355147006072),(1971,1292580927314640918),(1972,8670996659618042208395),(1974,4340945741489597362302450498011150),(1975,16711925975),(1976,284752808613717738307371589657),(1977,1108015266209013926),(1978,10551893412126692392977),(1979,129206173704365),(1980,10551749296938616537105),(1981,869294244489199649),(1982,40877493286866794838342464823359701023),(1985,16376488029),(1986,129757875871889),(1987,127007083331729),(1988,1058470170803470504),(1989,9150296712868308394014),(1990,1062976520954552465),(1991,136904701485232),(1992,12617969311018599497743),(1993,869294245697290393),(1994,65288746582760457151651976),(1995,8117346603139205333137),(1996,188022327369750),(1997,1121531563454693545),(1998,1012665177679264893948108488729),(1999,13651113095329869389874),(2000,8191291231262276198539),(2001,102816216883354),(2002,963857191877664907),(2003,564568062428483462197262221462),(2004,9150697579424700334260),(2005,136904701509805),(2006,1121525515335106733),(2008,71334297747797115429904416),(2010,284752505349182113926925770781),(2011,128653464035358),(2012,26296202859679909463449626),(2013,128655074705455),(2014,94568604172318),(2016,12953198625),(2017,133604488495134),(2018,26297162157915841098891286),(2019,1004388484850630684),(2020,7969808679346279465096),(2023,6752197464743610499168),(2027,15772287145),(2028,8670969634171181932686),(2029,1026926830463213725),(2030,9150404794861318774800),(2034,15436726319),(2035,15237447501882203758617),(2036,26297162157928485549760526),(2038,126459005329581),(2039,75264709168094750700929176),(2040,136903090577553),(2041,124527033810824856198184985),(2042,127007553233065),(2044,11806208971939372072975),(2045,126038633780181514431455287),(2046,1116998822540869784),(2047,8043645190834743615543),(2048,1121518917258649753),(2049,9187518983037966016681),(2050,9150296712869919252510),(2051,7932964726946336424000),(2052,136128400686889749762659555718424179056646),(2053,12654858277971051143182),(2056,136355347628138),(2057,12765556771658043711519),(2059,130302731477022),(2063,12618117935304398225478),(2065,584370265803965312125733634080),(2066,12618469225971206258775),(2067,106394622747093496196890656),(2069,15906488367),(2070,2620494108330471840941221766493106428675637280),(2071,1941710),(2074,114362699612329),(2078,927821796849270831),(2079,927840490828734511),(2080,1053968766440915078),(2083,79),(2092,136904970133712),(2101,16711589981),(2106,711631420401696798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35440a3850b0089 0x27a415680030b72 0xcac37c8c1f0c9a 0x12cc183832d060a) (w 0xec41d782ed1d72 0xf54112803902f6 0x5418c8a5507a6 0x560ef8a57003e)) (q (w 0x8200fca2b0e55 0x17b411d40458e4a 0x6ee356802082f7 0x18a41f5842d00f9) (w 0x8c65f78eae845f 0xaf211dc6751bc9 0xe9214cc6bb1e56 0x3fea156c3bb05ee))) (q (q (w 0x27ec01042b58b36 0x14ec380853685d7 0x1af4676880285ef 0xc763408020860f) (w 0x1002195c3770041 0x20b48008fab1e36 0x152c2a684ab123e 0x4642c28c870a82)) (q (w 0x244412188db02ea 0x394432c85bd02d2 0x1c040fc891b1a2e 0x243c48b885110e2) (w 0x3032121c3771226 0x1ed43a18a411f22 0xb2419cc1190f7e 0x161448885bd121a)))) (q (q (q (w 0xe441643ab90a2 0x243c46d83ab0a9a 0x90c72983771226 0x24c2121c87103f2) (w 0x3d0c34c43ab9e7a 0x3af437d86f90ca6 0xdde1bb86df0bce 0xeee086824d1629)) (q (w 0x20921e9c24d1059 0x40c6f04407842e 0x387c32282648207 0x3ec77544b39806) (w 0x122c2428b8e89a3 0x42c2a6803703ae 0x13ee53480208917 0x7c429dc0391061))) (q (q (w 0x8228ac1050a2a 0x1b1401044e189c2 0x173636180208aff 0x822efc6b90041) (w 0x1aa401043038606 0x17fe34a80208bdb 0x1ada2ecc5d90041 0x27ac01046058cea)) (q (w 0x99633a82648c0f 0x82305c68d0041 0x19d4189460d8d0e 0x13b633a84ec8627) (w 0x82318c6a50041 0x135c01046378d56 0x136e26d802089af 0x13ba275c67509d5))))) (q (q (q (q (w 0x139401044ef8cea 0x18e6360802089cb 0x82323c6750d99 0xc3401046518d06) (w 0x194e3538020861b 0x1782187c30f0041 0x19d459345e18cea 0x1a0633a8ada8cd3)) (q (w 0x82341c74d0041 0x2d9c0104685981e 0x1a2635080208d0f 0x82346ccd30041) (w 0x308c010468f916e 0x1a8633a8cd08d2b 0x335a352cc770041 0x31ec01046a78cea))) (q (q (w 0x1aae36e80208d53 0x82356ccb90041 0x19d46cb46b78fc2 0x1b0633a8ce48d73) (w 0x2cca361cd4f0041 0x19d46ef46c58cea 0x1b5633a8de28d9b 0x8236dc9cf0041)) (q (w 0x32ac01046dd959e 0x1ba676480208dcb 0x822b6c56d0041 0x3424010471999c2) (w 0x1c9678180208e43 0x8239bca270041 0x3bf4010474d995e 0x137626e80208e9f)))) (q (q (q (w 0x823a9ca610041 0x30040104783995a 0x1ece3f180208f27 0x82299c5330041) (w 0x3f0c01047c998b6 0x57e0af80208fc3 0x823f1c6751a05 0x19d45b942c5858a)) (q (w 0x206e33a8bee9007 0x28ca313c6270041 0x19d451c48278cea 0x218e67880209083) (w 0x3a42440ce0b0041 0x19d467148858cea 0x22de33a8e3a9113 0x8245dc6751811))) (q (q (w 0x26fc01044f989f2 0x234e7a880209193 0x820d8c1b10041 0x150c01048d59e36) (w 0x23be33a8e888a87 0x82054c0a90041 0x1a5c010490794e2 0x247653a80208d2f)) (q (w 0x82496cf3f0041 0x238401048a19142 0x24e633a8d2091c3 0x82348c6910041) (w 0x19d444c493f97b6 0x253e33a8d0c9133 0x36da227c675089d 0x2ba4010495d8cea)))))) (q (q (q (q (q (w 0x2346468802092d3 0x824bacf9b0041 0x1a64010448d891a 0xae01580208d33) (w 0x3ca4bbc67516b5 0x19d426140f38cea 0x17c62f880208987 0x8205fc0bf0041)) (q (w 0x19d407449019202 0x25ee4d4802081d3 0x82118c6750461 0xddc01042438486) (w 0xdde33a84b28043 0x35da259cfdd1011 0x170c29e46758432 0x25c0c2820e92ff))) (q (q (w 0x17140f981ef03d6 0x261e6b1896a9307 0x11024c6c61713f1 0x152c4af426384c6) (w 0x293c467444192a6 0x233e2d0854b0dee 0x266e4b58f4910c9 0x320a4cfc2190499)) (q (w 0x7ec44149a998ba 0x39a45cb49bb90c2 0x272e7cb8d54937f 0x273e5ba84cd1479) (w 0xbdc29e86cd0b99 0x274e00a88da85ef 0x23920b1c1630179 0x20124eac84d041a)))) (q (q (q (w 0x86410b88db194a 0x277641488e503e6 0x278625b8d5507a9 0x7cc4f08c631009) (w 0x7ec47249e993ba 0x27ac4f4886c93d7 0x35524f4cc3b11b6 0x21b446d8e9714f6)) (q (w 0x27740f982050436 0x27b64f4884d11ca 0xc5470e80f1111d 0x27ec60b8e6893f7) (w 0x38724fdc8e91922 0x27ec63f8123037e 0x2ca0dfc8e91922 0x39a2059cc7f0126))) (q (q (w 0x27ee0f480bd00d2 0x30e44fd808f118d 0x10c0df89890166 0x2ce01c88e91922) (w 0x236c1ea8a971aa9 0x27b440280b31ec2 0x7cc4ee89e9109a 0x31f46a58f0e8167)) (q (w 0x39840b080f119f6 0x22f41c489cb1aaa 0x7cc7b088db07aa 0x3b1c44741618166) (w 0x2c404780931872 0x37c461c40b183da 0xa4c37340b18162 0x39a422d81650df6))))) (q (q (q (q (w 0x27ec0348c39037a 0x2c44f080c3017a 0x23c04989be8163 0x4cc2b740b18162) (w 0xec0208c3905ba 0x6f401c80b0837b 0x2c605981f302c2 0x27ac46d89e110d9)) (q (w 0x7cc058884d1876 0x2c44ea88288163 0x3c047ab8e6082c3 0x86447241bd9d2e) (w 0x20a405981bd11b6 0x20a43e981610162 0x27b440240b18162 0x3942ff40b18162))) (q (q (w 0x3962ec88ea8167 0x5863a787370cd5 0x2d4c46284ad0965 0x26920dec54b1cfa) (w 0x184c0de8913131e 0x176c5b48ded0cd6 0x25020decc31165a 0x282457541bf8cbe)) (q (w 0x6fc55c820f1cfa 0x58437081bd15da 0x6c37c869b063a 0x31e417482e7041e) (w 0x166c3278695066e 0x6f61308a4b0b66 0x2ac473e83630f01 0xb767098984837f)))) (q (q (q (w 0x2bfc37c869b037e 0xba417380c7041e 0x193c130825904be 0x1b8463c85b30b36) (w 0x984525864f066e 0x9845258161037a 0x1b7432786fd0c9e 0x130433941618c9e)) (q (w 0x6c32f8b28837b 0x18843358989037f 0x1bf432782611496 0x384c482445b8c9e) (w 0x13062dd85348967 0x5860b0845b1e49 0x1d2a22dd0471dd1 0x86c1fa8aed165a))) (q (q (w 0xcca339c6f90c6e 0x1b9e1fa8aed165a 0xfd45768b2d0191 0x411c77486e70ce6) (w 0x193c37c863704c2 0x16dc173801b1e4a 0x193c083864f0dfa 0x19ce0f98a7b041e)) (q (w 0x9842198db313f1 0x3e34339864f05d2 0x98433982e9097e 0x1be431b86fd02c2) (w 0x189225fcf250c9e 0x61c0f546258cbe 0x36cc70f89f88c6f 0x98410782e90866))))))) (q (q (q (q (q (q (w 0x19ce32784bf0dbe 0x3ada0dec6210379 0x193c13081bd1922 0x16dc67981be837b) (w 0x8641e981bf9d6e 0x12fc36f867304c2 0x32446e48a8c8dcf 0x1b7c33986e704c2)) (q (w 0x1e0239bc4bf0c9e 0x1b7c373873719f6 0x6fc10a46e7897e 0x19cc0de86e71226) (w 0x6f625f86df04c2 0x27e20dfc2590471 0x3eac0ccc6810332 0x3adc0b0864f0dba))) (q (q (w 0x1b72339cb2908fe 0x2ca423f864f0332 0x9dc0018e768333 0x32441328f731eee) (w 0x66470f86bb037e 0xcdc594847f0ce6 0x1b740b0826104b2 0x27e20ccceb70c9e)) (q (w 0x3eac6488bf11b92 0x3adc2db81991312 0x32d20ccc64f04c2 0x66479242779862) (w 0x2cb45768f0e8ce7 0x98472f8f0d0036 0x1b9e3278673091a 0x2bb432e8fb11231)))) (q (q (q (w 0x13ec33184fb1fca 0x1b9c21980c70036 0x6f4130825904be 0x1be434d848d0332) (w 0x6663cb864f0ce6 0x193c37e8d510175 0x161443740bb85ce 0x213c47d88fd11f2)) (q (w 0x2ea219c3370dc2 0x3d9205dc19902c2 0x33fa27dc7ef0db2 0x98459e8c5308fe) (w 0x39947f689028b0b 0x2d7c57646738d02 0x18ac32b8b29131a 0x1a8c4c0866d0cde))) (q (q (w 0xd6c1af836305b2 0x1f6c3bb87e50796 0xee4591876b0ece 0x217c48c88ad12da) (w 0xac41308e651a02 0x2ec0cc81bd0c9e 0xd6e33982f902c2 0x185c132855515f5)) (q (w 0x6fe3278261037e 0x3c92130ceb312a5 0x58419b835b037e 0x6c42ed41bf8332) (w 0x2ec7098ade86b7 0x1be428885b91e3e 0x1b740cc86fd02c2 0x261205dc1bf0c9e))))) (q (q (q (q (w 0x1b845588e131cfa 0x2ec2cd83370656 0x1a6c28885b91e3e 0x6fc37e86f90dba) (w 0x193c0b081bd0332 0x58632681e68177 0x373a0ccce1312f9 0x1a9c4fc41e79ef6)) (q (w 0x195c76c435f92f6 0x1904336ce23150a 0x38e42d9835f0cdf 0x373c66a8c910b6a) (w 0x19ce01c875a86bf 0x1c1c11780af0ce1 0x2a7406f81c50072 0x3473386731f92))) (q (q (w 0x14320864f08ba 0x16d471c85b30012 0x16dc0218f4501e2 0x32057cc91053e) (w 0x37241748e6b175a 0x2bc7c28db30cd6 0x38e464881f3053e 0x3c42da8dcf19aa)) (q (w 0x19bc7c640af9ade 0x2bc66a8dcf06be 0xba403780c4815f 0x341779034845f) (w 0x38e402180af045e 0x373c66a8d6f1922 0x32057c5b503e6 0xa7e21c8389071e)))) (q (q (q (w 0x71406f835f94ae 0x329476b807501e2 0x77c36f80b1097e 0x240f985b7015e) (w 0x21fc0fd885c815f 0x10c10140df92c6 0x80e1788e3907ea 0x34bc31c86411541)) (q (w 0x19be3d785ff0d2e 0x38c42b8015109e 0x240028d710242 0x19ce36f886505e2) (w 0x216433980f5053d 0x1dc10185110b56 0x1faa339c0090b36 0x19bc21946a385e2))) (q (q (w 0x35c4090841b002a 0x16ac4a9896b053e 0x7ec07a85050a22 0x166c6a986730406) (w 0x1dc06f82f1000a 0x240f983a10d46 0x77c05886df097e 0x37e2337c0af03f2)) (q (w 0x1a5c72c8d2f0c52 0x54219854b01aa 0x4146b881210836 0x14442d5829f10f2) (w 0x80c1f580f50a0a 0x3ef443d88450eb2 0x37c35180770cde 0x1b7c17880b1097e)))))) (q (q (q (q (q (w 0x2bc0fc83a103be 0x166c0f980050012 0x385c01d816e815f 0xe241c7800a81eb) (w 0x1e24314c3d1053f 0x3d6285851301ea 0xfd410180431dd9 0x21ec3ac80f51c72)) (q (w 0x1a8c17880df015e 0x1b7c25f81f30742 0x3d60fc81df0162 0x144e45481fb0f79) (w 0x80c1df80271c0d 0x18a403b85130076 0x2c425f80f51aa6 0x77c36f82f10d46))) (q (q (w 0x7cc0fc83a101be 0x8140074077815e 0x285400340df9152 0x71407c80df1c2e) (w 0x7cc0d58ca500ea 0xc642db85b3015e 0x2c436f84bf00ee 0xa7c1ea407583be)) (q (w 0x1b7c25f81f300ea 0x1d61be81df0162 0x38cc04a8c2d1c45 0x3e1c6ea80c300d2) (w 0x10c03b80af03e6 0x3d61038dcf1ade 0x6ae647875b1e1d 0x6ac0b787cb1759)))) (q (q (q (w 0x6c01c8de701f2 0x16cc10380f505de 0x373c6b78043045e 0x22a207ac1f300ee) (w 0x70c03481670256 0x4ac11f8dca82df 0x397407c8fc9038a 0x5bc6ea8d6505de)) (q (w 0x35bc021822f0b66 0x373c71c80f503e6 0x16d42db80af07ea 0x10f207cc07500ee) (w 0x398c5d681470cca 0xbbc72e8f951f92 0x1dc021822f015e 0x9c454416f83e6))) (q (q (w 0x30c0e1806902ce 0x7cc07c816f1baa 0x38e407a8d6f0086 0x16dc05783f51b9e) (w 0x3e603a80770b6a 0x3d407c8c8f1561 0x1d46e783f51c72 0x1d603b85b70b6a)) (q (w 0x16dc1fa8c8f10d5 0x3d603a80770b6a 0x1a470c8a0d0141 0x28606280c30386) (w 0x6c73190171759 0x10c07a80a11c36 0x7cc6e78d6f1c72 0x16dc03a83f5015e))))) (q (q (q (q (w 0x395a050c0770b6a 0x385c3c440f59ce2 0x12fc07a862907a2 0x77c36f837d0162) (w 0x2bc0f980750142 0x362a03aca5700ee 0x7446a940778856 0x2be0e880748143)) (q (w 0x363c1988c1f07c5 0x3a5c1eb829314f6 0x3d60f9882107a6 0x384c55882171031) (w 0x2d5c6528331183e 0x7cc03a86df1d2e 0x3e605780f503be 0x17e448c861d0579))) (q (q (w 0x245c5da83f50baa 0x3ffc5e7814b04ce 0xcdc773834306c2 0x864753414b85f2) (w 0x26e449a416f9792 0x17542fb848712ca 0x133432485210af2 0x39244b1895307ea)) (q (w 0x1eb43ec816f0a9a 0x52c3b0875d0f46 0x52e20d83370776 0x1d120d5cc410035) (w 0x6ae4b181ab138e 0x10b437586f51861 0x227c1fa82150356 0x39244b18913161a)))) (q (q (q (w 0x2c42a0854d0aa6 0x2bc20d80f50296 0x166c2da85b30b6e 0x13fa0d5c0f91ade) (w 0x15f40b881c39866 0x254c48984cd042a 0x80e3cf8a6d1ade 0x5c42408c331219)) (q (w 0x172c266857d0af2 0x80c10c86751b02 0x1e7c5208a6d0f6a 0x106c07a81ab02de) (w 0x35bc2cd85b3015e 0x38e4353416f81f2 0x245c48686571236 0x260c18a88968357))) (q (q (w 0xfd40d580310b8a 0x7cc10c8675122e 0x17145e040319ade 0x244c10a84ff0407) (w 0x2c40b781050062 0x3d40f98d7f0296 0x2bc2da85b30b6e 0xc607c8d6f0b36)) (q (w 0x62410a899f0385 0x52e01880f91ade 0x35a433a85c50355 0x52c48b891307ea) (w 0x3d407c8d6f0062 0x16cc2da80af03e6 0x317444b40318b6e 0x2be2e184a1182e)))))))) (q (q (q (q (q (q (q (w 0x35bc1e989130cea 0x25f207ac03103e6 0x6c32c865d110a 0x52e1bc88a881f3) (w 0x170c0f981a903de 0x1af436380f882df 0x224c0a540f98bba 0x3f6c0b780f91da6)) (q (w 0x143427685c30b6e 0xc465285b30b6a 0x85c40a40f983e6 0x5aa0a5c9631076) (w 0x61c74780530636 0x3a5c652814b01f2 0xc40f985c30a1a 0xe4427f40f980ea))) (q (q (w 0x3d410a821912c6 0xc407c8d6f07a6 0x2d72018c5b50b6e 0x3a3448940f58432) (w 0xc407ac3d301ea 0x170c22f40f99f82 0x20dc104885a8297 0xc407c89571026)) (q (w 0x251c10885c88063 0x6a601c83d282df 0x190434a827707e9 0x6ae2ec8ccb0c72) (w 0x1c843188c8f1405 0x223a0e1c6410bbe 0x352104c18f0326 0x23dc46f85150b36)))) (q (q (q (w 0x197c64d88551266 0x17142df801b1e1e 0x1b7c72485c30dc2 0x8842e181df002a) (w 0x3560ee81e1044a 0x2eb20eeca7b1001 0x3a5c2e281e1a05e 0x3a5c65e829303ba)) (q (w 0xf0a0eec5c50b7e 0x39245d442158ebe 0x16840bb8957099a 0x20d44158ca50716) (w 0x34dc1ea881f106e 0x77440d82151002 0x77c37085bf0b8a 0x7762e1801501aa))) (q (q (w 0xe6a0f0c1e107a9 0x7840ef86df042a 0x3540ee81490b8a 0x3b9a06ac0d507aa) (w 0x77647288fd021a 0x78619e8ac70c91 0x8562e290470a75 0x225a117cd2d112d)) (q (w 0x8fe00788a90436 0x383a01ec03d02c9 0x152c7b242778bce 0x38a43d243158482) (w 0xc6e72589348633 0x315a1c5c7551025 0x7721c8c7a10b36 0x1e7455d41dd8ec6))))) (q (q (q (q (w 0x226c490902c8737 0x17bc709865f1e1e 0xc8655c8dc10642 0xeee2e285c31e15) (w 0xeec190865f0635 0xe42e285c303a2 0x3a2190c01b01aa 0xeee3d18a0f0b9e)) (q (w 0xefe30e80771e39 0x3c3c62086b10e15 0x171400d870104ee 0x1e82215c5c30642) (w 0x24d437e82190b36 0x2a3432f902b1266 0x6c3708a99021a 0x170c21582151c92))) (q (q (w 0xe406a85bf0b8a 0xdc45a489a2842b 0x24d44a08f850432 0x10ae724865f2056) (w 0xdda21ec2e90469 0xe4190842b1f0e 0x35410a8e530b86 0xba619082e90b8a)) (q (w 0x185c1778cf90801 0x854729842b04ee 0x171406a80390642 0xbbe17487010b86) (w 0x8d47c3852b1805 0xdec295841086ef 0xdda13bc277070a 0x170c21582e905de)))) (q (q (q (w 0x394c19080390b8a 0x6c23380d5042a 0xf2206ac0390b8a 0x124c381421586c6) (w 0xbbe32e8b3685d3 0x30a4500895d0c71 0x94c12582ef1dea 0x2645fa825504ae)) (q (w 0x162407180270b7a 0xc8671988a885df 0x13ba1bbcdcf0122 0x2f8c7098ee512ba) (w 0x9c071878900ba 0x151466d88868823 0x288425587fd1dbe 0x6c438878900ba))) (q (q (w 0x38b40138dc50822 0x401202ec1df01c6 0x10463c4847d0046 0x10ae34188bb09dd) (w 0x2bba22fcd8d15dd 0x21ec22f805d1d4a 0x2c14584445f88fa 0x2bbc59584a90d36)) (q (w 0x3e2c52087e716aa 0xbc013851d110e 0x4fc41084110046 0x1314082845f1f4a) (w 0x21dc0ef887101c6 0x3e2c62b445f94ae 0x4fc2088023110e 0x21c426281051f4a)))))) (q (q (q (q (q (w 0x16f46f9887703be 0x3b92233c03901c6 0x119c22f84ef1c26 0x290c36c448181c6) (w 0x3e2c30984bf8a3a 0x1044011839d110e 0x13140828fa5027e 0x21dc0ef887101c6)) (q (w 0x2e3a1cec46708be 0x12942a583f70956 0x1746e788870952 0x384c441869d0806) (w 0x117c43b81df020a 0x1204229887b08ce 0xe7652b839d08fa 0x1684201ca1b0ba1))) (q (q (w 0x18425581c7108a 0x12a4253843f00ae 0x1704262805d046e 0x149c11987890a5e) (w 0x77c6b7887b01c6 0x21e42828509025a 0x3e8202ec39d09aa 0x14bc2e0805d097a)) (q (w 0xe7429382330f12 0x272474e405d81c6 0x17452b85c103b6 0x38c29382330f12) (w 0x12a202ec39d0a5e 0x273470141db8b82 0x38c0ed80911382 0x3a720edc5270466)))) (q (q (q (w 0x2ac21ceca570b82 0x384c4ad88610e66 0x8dc0e38b090823 0x170424f84ab03be) (w 0x1e402e81db025a 0x1414283850909aa 0x2740298059073a 0x12a40ed85270466)) (q (w 0x6043d4409d8b82 0x20444038a9b03b7 0x25cc22a878c873b 0x11543b6445f8cba) (w 0x38c0ef845f139a 0x119e04e85270466 0x104223ec94f0655 0x384c4ad82371cf6))) (q (q (w 0x2e4040873b14da 0xecc1ce40b98956 0x119c23e834d0172 0x1154031805700c2) (w 0x131422f89cd08a6 0x129c0ef8dcf087e 0x149c119812d013a 0x170408280e300ba)) (q (w 0x2e60ed899080c7 0x8cc53e80630035 0x2702031c09d0a4e 0x17046f4412d88be) (w 0x38c4e6812d03b7 0x18c04e85270466 0x18c04881da813b 0x2bdc72f4063813a))))) (q (q (q (q (w 0x18c071813f004e 0x4104228863e813b 0x274094824b048e 0x37cc311409d81c6) (w 0x27407184e90a0e 0x6045cd409d80c6 0x2ac4724895b120a 0x117425184ab1c26)) (q (w 0x13a427783ef0536 0x184412580250046 0x136c1fa412d8d92 0x44c1fc826516f6) (w 0x9c30885bd15ee 0x4a409681db94ae 0x1b24308824b004e 0x1740718105013a))) (q (q (w 0x35ba04ecbf500c6 0x1cfc04e82071f9e 0x27602e81df01c6 0x373c25184bb1ae5) (w 0x114c137819306ee 0x295c00181df0b7a 0x1a45b181c68253 0x7cc00183771b9e)) (q (w 0x142401c81df03f2 0x4a60948df309d2 0x18c04e80391f49 0x21641508e9a825b) (w 0x1604488895b11f6 0x36b439d876914da 0x18400d81cd074e 0x41421f845500ae)))) (q (q (q (w 0x3e9409481df098a 0x13a42848df300ba 0x18c04e812d0856 0x2a1c637406181c6) (w 0x26543e4865d1232 0x6c00184a90122 0x24140dc8860839b 0x36b40e68e131236)) (q (w 0x18400d848d074e 0x13a4277812d0856 0x3e9409481df020a 0x38c02e8063013a) (w 0x114c26d8e9c80c3 0x295c04e80610b7a 0x2ac42a58bbc825b 0x384c254898500f2))) (q (q (w 0x13ac33485031a46 0x4a42628105025a 0x29dc229805d1f4a 0x27403085bd0856) (w 0x3b8a031c06301c6 0x18c57b8b690972 0x295c04e80610b7a 0x148403c89ae80c3)) (q (w 0x114c1fb84c51aea 0x18e52b858b14ee 0x10a421781c11b9d 0x18c0f9826f1b32) (w 0x18e52b85bd03be 0x5c40c981f91f89 0x77c26280630b2a 0x29dc22985bd07ee))))))) (q (q (q (q (q (q (w 0x6c7098d3e80c7 0x16f42158062813b 0x14bc071805d020a 0xe4341406380c2) (w 0xbc09f806309de 0x18e030852f01c6 0x94c277857f0a85 0x18c12b82550a5e)) (q (w 0x295c0718061005e 0x4b670987c28253 0x28fc03c81711ce6 0x282c1298d57177a) (w 0x22a4103825704aa 0xa3a0dcca570e7e 0x13140dc86bf070e 0x4fc031812907ee))) (q (q (w 0x174030852f005e 0x34e202ec0e3020a 0x12a42c484eb07d6 0xbc2de802707f2) (w 0x295c02e80e3028e 0x220c7bc881880c3 0x162403084dc80c7 0x51c013802f0952)) (q (w 0x18602e85bd01c6 0x152c094cb8d0a39 0x6e6709898512ce 0x1b8426281051b9e) (w 0x12ac013802f15ee 0x16f407181470226 0x6e20e0c06100ba 0x2bdc37084c5020a)))) (q (q (q (w 0x9c01781130956 0x1742de80e3028e 0x5541ea406180c2 0x1840f983a10392) (w 0x16242c781410382 0x9c01785bd0952 0x12f402e80e3028e 0x17407181470226)) (q (w 0x264c48f40618b7a 0x117401c84a882ab 0x2c24013802f0006 0x37cc02e81470282) (w 0x184274850707de 0x333c28e405d81c6 0x51e29888be80c3 0x3ffc2a7405d80ba))) (q (q (w 0x6e647188111222 0x21c206fc0df0f11 0x80441a41c1810e 0x2e446c41cd90f2) (w 0x2bb4089423391c6 0x1714528423794ae 0x29dc2158db084df 0x17409c85c501c6)) (q (w 0xa8652d84ee851f 0xd641b8847106a1 0x30c10f827a869b 0x53416c800f0366) (w 0x173c1e68bd31576 0x29043be87310f6a 0x2e2424c851b0f4a 0x494262810507ee))))) (q (q (q (q (w 0xa3c2a6801b04a6 0x1cfc6b8834d0432 0x17409a8bf517ca 0x2f5c22f40c381c6) (w 0x2fd400d8b810186 0x30e071805d026a 0xfdc007839b0a35 0x30c252849f012e)) (q (w 0x6c2e284c5020a 0xd3410c828f0a9a 0x2fd45f2873f1ae2 0x30e071805d026a) (w 0x3c3df877d1575 0x30c25584bd0ba6 0x6c2a68219069a 0x2fd45f2873f1ae2))) (q (q (w 0xa3c02e813501c6 0x9ee27786828187 0x14246ff434d976e 0x13a46f981ed00ae) (w 0x17145db8ba7094a 0xa8434140578132 0x28c02b8aed0a0a 0x15e52b85c503be)) (q (w 0x12f46e0838b0251 0x4141a684c50956 0x4940ef85c501c6 0x174061828f0272) (w 0x30c09280568147 0x28c071805d0272 0x28e229827a80af 0x25ac28d83710631)))) (q (q (q (w 0x140c2838c071c8e 0x1c1c25e8aed1026 0xa3c2628105094a 0x77c489847f0ea2) (w 0x4d402b8125106e 0x38c02e81390b8a 0x115455840c394ae 0x4d407180571152)) (q (w 0x12f46e0412980ba 0xfdc09484a50186 0x1d4409281df0b8a 0x174071813500ae) (w 0x28c25440c388fe 0x15c3a888a90186 0x38c23f81350272 0x37ca02bc05d0b8a))) (q (q (w 0x12ac5c640a38b12 0x50c72481130a3a 0x38c26281050dc2 0x30e02b805d0b8a) (w 0x13a2094c45f0035 0x114407180a319d2 0x2ca40618ab08147 0x28c11b850308fe)) (q (w 0x15c2e280e30286 0x117a051c14700ba 0x95c00d85430c72 0x1154277825504a6) (w 0x49c09180e308a2 0x30e52b805d0146 0x4a409ac5c50089 0x28c09384ef0246)))))) (q (q (q (q (q (w 0x4b2094c0e300ba 0x48c061812908a6 0x28e02e80e30146 0x16541778a571aea) (w 0x30e051805d0b8a 0x171425480271af5 0x12a2094c05700ba 0x1740f180a30b8a)) (q (w 0xcbc18b412d8186 0x50e12a825304ae 0x674096802f0496 0x17407180c3033e) (w 0x4d402e40c394ae 0x13a41f5841509de 0xbc29780e30186 0x9c04c824a825b))) (q (q (w 0x38c31c81290952 0x174051812d0b8a 0x6c0718e028253 0x26425441298252) (w 0x174051812d0b8a 0x51c5a88128828f 0x4b4051805d0b8a 0x2646468e028253)) (q (w 0x4a427781370952 0x30c67b812d0036 0x1742e280e30146 0x13a431c868e8147) (w 0x4a659780c389de 0x4a40a1824b0185 0x1e346c882471ae2 0x38c125805d1cca)))) (q (q (q (w 0x13ba061ca5700ae 0x4a631c81ed0b1e 0x184427785d908b9 0x7cc071812903b6) (w 0x12a409b8bf50146 0x30c04d802f07f2 0x3652094c05d0b8a 0x3922096c6810c16)) (q (w 0x1740918137076a 0x20d410b8d7c8287 0x7b40b8858112a6 0x50c28e879f14da) (w 0x7cc2e284c5020a 0x28c37081230136 0x17409b84ef00ae 0x50e21f845d01c6))) (q (q (w 0x4b40a1858f03d9 0x44c25483f90252 0x1714061809b005e 0xbe05181f300ba) (w 0x15c6da852f188d 0x17401780a303e6 0x4a60f98c468187 0xfac09480450829)) (q (w 0x171407184ef09d2 0x30c093802f0006 0x364a061c0a300ba 0x26405181f30b8a) (w 0xbe01780c300ba 0x112a02eca570c05 0x15744e240a38132 0x30e52b85c10a5a))))) (q (q (q (q (w 0xa7a071c38f1429 0x4f41158b9114f6 0x4a652b81df0006 0x4b61f7844d0d41) (w 0x26b209eca5707e9 0x295c525414394ae 0x76e52b8b1a828f 0x320f1ca571745)) (q (w 0x295c005400d94ae 0x1e52b80068017 0x34e211bca5719d9 0x295c5f8425394ae) (w 0x9ee52b898884ab 0x33ca147ca570b59 0x295c63042a194ae 0xc5e52b89c285df))) (q (q (w 0x1f5218cca571ae9 0x295c58b434d94ae 0xdde52b852286a3 0x38f21cdca5715d9) (w 0x295c221439d94ae 0xece52b8ece874f 0x3e321faca571dc1 0x295c29943f994ae)) (q (w 0x105652b8fa68823 0x22ba215ca5719bd 0x295c74e444394ae 0x119e52b8e0c8897) (w 0x3ae2238ca571eb5 0x295c71c447d94ae 0x57652b815c8903 0x27ba24cca570a85)))) (q (q (q (w 0x295c6ad44db94ae 0x13be52b8d6489d3 0x31a283ca571fb5 0x295c21c40c794ae) (w 0x144e52b8d4c8873 0x33fa28aca571ed1 0x295c3b8451b94ae 0x148e52b8adc8a43)) (q (w 0x385a20eca570839 0x295c5a3452794ae 0x14be52b89de8a5b 0x39ca27bca5709ed) (w 0x295c0ab453194ae 0x14ce52b869882af 0x2bea016ca570059 0x295c200453b94ae))) (q (q (w 0x1f652b807c8803 0x2402197ca57065d 0x295c628454394ae 0xc1e52b83068a9f) (w 0xa7a2a9ca571e89 0x295c0d5429f94ae 0x70e52b81c28357 0x17fa01ac10d0069)) (q (w 0x23844b2457d8d36 0x16264b386550482 0x195412081350331 0x28dc472419992ce) (w 0x20dc29582670216 0xd644a289b900ee 0x1d429782a10302 0x2e4c30b89ab0656))))))))) (q (q (q (q (q (q (q (q (w 0x195c0cc8b2910f6 0x137436e84790482 0x259c4a986310bbe 0x40240a7419991fa) (w 0x41d2295c465029a 0x14be00d8e130cba 0x162e5cc8df50de5 0x2a9a2c7ca050029)) (q (w 0x248c0a2c145005e 0x16d62a589268b5b 0x3c1c5c583a31841 0xd847fc43a386c2) (w 0x153416445c98036 0x384c4958039105e 0x4647cc8a410f6a 0x20ba164c5c11246))) (q (q (w 0xb2616482010072 0x177e490865f1185 0xf32164c9270592 0x2c422a4c3630a92) (w 0x112a1f0c3df07c2 0x2ec71a45e79796 0xe7c709892b0bb2 0xf7c1ee90128bef)) (q (w 0x153c08c85ac8bf3 0xa741698f3503b2 0x1c6c3a182f90752 0x230c32f89210fbe) (w 0x1f743d685f9124a 0x384c49585f707c2 0xa3c1ff844a853b 0x39142ca88530a0a)))) (q (q (q (w 0x114414e817102e6 0x197c49085f9124a 0x17dc1f087dd0f5a 0x230c1648e131256) (w 0x214c0fd8926853b 0xffc491828f1fd2 0x14141cd844b1442 0x14c4722859500f2)) (q (w 0xb241ef83db08a2 0x179a2d6ce131256 0x179e22881450812 0x4642068d591ea5) (w 0x179c0d089230eea 0x24842d681710346 0x24ac1ef83db0cbe 0x23d446182c91c26))) (q (q (w 0x12f440545ad853a 0x1e404084a70bef 0x184610289268c07 0x1dd469e8fd70019) (w 0x12f403f8f270c47 0x7cc308880b0d3a 0x384c495860303ae 0xa7447a88c30592)) (q (w 0x1d0c1ed84f10b36 0x16040ba88530f4a 0x464677879f14da 0x24941ef83dd0a2e) (w 0x1fc31146038b5a 0x1844405869d097a 0x107a308c59b03e6 0x10343088fe905aa))))) (q (q (q (q (w 0x5c40ba88530c06 0x1e7c3b18a6d0b02 0x46467784f10f4a 0xf7c1ee83db0a2e) (w 0xa7447a88c30592 0x16b44928e131256 0x51459c8254853b 0x24ac14e89230812)) (q (w 0x248214ec2c91c26 0x230c14e82c98cbe 0xa746838872853b 0x15e42cd88d0883f) (w 0x152c28c879f14da 0xf741ed83b5125e 0x249c492815707be 0x248c02285c50b7e))) (q (q (w 0x384c49585d9083e 0x10020abc29d10e6 0x22d4562838d037e 0x249c2a5892f0d76) (w 0x3e642a0810d105e 0x1e8c1ef83db0a32 0x6fe0ab83e10fba 0x21cc0df8d071245)) (q (w 0x84c49341bf853a 0x1df4420854910a6 0x146419287a5124a 0x24bc1ef83dd07b6) (w 0x54485892319b6 0x21cc0ab80d5140a 0x24ac0df88f5053a 0x2cd2192c59b1c26)))) (q (q (q (w 0xc945208b090fce 0x242c1b185b50a32 0x24bc1ef83db002a 0x354502892319b6) (w 0x23d414e887302ae 0x55e709892b037e 0x24a40dfc65d1185 0xa6a0abc157053b)) (q (w 0xf6c80f429b84e6 0x276c355432587be 0xed6270845106a2 0x28021f0ce131255) (w 0x16fc341441f8afe 0x1bda270c15711ba 0x2372278c325149e 0x177a2c0c1571776))) (q (q (w 0x16062c085ad8b7a 0x3ca405a8bc50ee9 0xf842d6865f1242 0x1ed44d984ab1186) (w 0x13c4192859b1482 0x81c19589230a96 0x77c48584e110e6 0x1386493815711ba)) (q (w 0x13862708581125d 0x100a278c6171239 0x1dd2201c3df07ba 0x3adc00680070016) (w 0x86c201859b11a2 0x242c24089271016 0x24940ab88dd03be 0x1a22201c4ab09c2)))))) (q (q (q (q (q (w 0x234475b84991d7a 0x55c46e857f0b36 0x152c491458189c2 0x1e9c3da85cb0656) (w 0xf7c1ee85810af2 0x249c270c4e1124a 0x12ac278892f0806 0x2f0c2ec83e08807)) (q (w 0x100e0ab88dd0806 0x13c60ab8c5911b9 0x1e0c57f80c71b39 0xf84063c5d91786) (w 0x55c46e84030b03 0x183c17489208807 0x24ac30d82710cae 0x23742bf86ad09c2))) (q (q (w 0x249c255840302ae 0xba4195856885d3 0x13742018431125e 0x2372174c40304f6) (w 0xa7417481570b02 0x100e2e287ba85d3 0x24a417480d509e1 0xe1c45a41bf837e)) (q (w 0x15042a6892f105e 0xf6c4918519064a 0xc960ab88dd07be 0x1eac03c8a3b062e) (w 0x2e42fc8d1f020a 0x21cc10383df07ba 0x23740ef890b037e 0xe1e14e892702ae)))) (q (q (q (w 0x1e404085f71c7d 0x10aa270c1bf10e6 0x754429817102a2 0x1e943a184e1180a) (w 0x11442de85e7064a 0x21cc1038387124a 0x23740ef890b037e 0x23d414e892702ae)) (q (w 0x9ec51042c98592 0x22ec6d04325828a 0xba42ca83250bd6 0x16f4228815711ba) (w 0x1dd42f38024870f 0x16f41c381a30342 0x55c46e865f1242 0x36820d0c2c9053a))) (q (q (w 0x22dc44c800914f2 0x1b241748145174a 0xe1e0ab88dd053a 0x20bc68284ab20b1) (w 0x249c1ed8cdb0072 0x138614e81bf10e6 0x5c4278ccbf1b41 0x233c2a588531a32)) (q (w 0xf741ed84e1125e 0x6fc439820707be 0x249449381df1216 0x248c0ab88dd004a) (w 0x68432f8921070e 0x31620d0c2e90592 0xa740ab88dd0b82 0x248c6608e40837f))))) (q (q (q (q (w 0xba41ee83db037e 0x684082865f1242 0x30742f58774837f 0x6fc49282290b7a) (w 0x68432f892100ae 0xf840ab88dd0592 0x5448940579186 0x23ac0d588ec82af)) (q (w 0x16f446f865b0cae 0x33c5c241a183be 0x246404386170822 0x243c709865d1236) (w 0x7446b789130b82 0x6c63588db0212 0x3d645468911105a 0xc8c318891e810f))) (q (q (w 0x17cc263859f1f06 0x2e6c28e85cf0832 0x243c2a68a3f1792 0x17044d08a3b0f6a) (w 0x3944560873d0e72 0x246448881811322 0xcac2e340cf80ae 0x8a64ce81d4837f)) (q (w 0x1b6436b869f0505 0x78c30c860e8507 0x2f742078c5f17ea 0xecc12341e38d8e) (w 0x4f214ec2a9054a 0x2c7418942c989aa 0x3ae26c80ea85d3 0x23021c3ca1d03a5)))) (q (q (q (w 0x2a321d9c8cb0432 0x35bc2e284450432 0xd5459f43b38766 0x183a1aac701020a) (w 0x1c041c2827116c2 0x6041c342718c3e 0x189c726856c870f 0x15ac285825287b7)) (q (w 0x1c044ba8e6f00ee 0xcac01c83db051a 0x1c04354890680ef 0x1dc2ed42538656) (w 0x1de380897504a6 0xcac01c8e6f04a9 0x1de380897500ee 0x15c2cf859d17ed))) (q (q (w 0x82e10587e484a7 0xc5a1edc4d70a71 0x3bfc1a086e1020a 0xb3c1e687771456) (w 0x2a3a1eec07905aa 0x1bfa1efc1d70cfa 0xf741e0421f843e 0xe9c32543c18232)) (q (w 0x27cc29985db086e 0x1374348856d0ea6 0x17641f643e18c62 0x10de06a83ec8823) (w 0x171482380390635 0x11bc4a544458b86 0x13566128fc688df 0x20c7ba8c051de1))))))) (q (q (q (q (q (q (w 0xb641ac823489c3 0x21c2285cd830fca 0x196c23d850b0dbe 0x15342e987bf0efa) (w 0x21ec4378821095a 0x15cc42384d509c2 0xe842dd8a770b7a 0x2c9223dc5bf0072)) (q (w 0x21ec1368821095a 0xb8c07681b484db 0x360c1b480a705c2 0x1ddc39d87350772) (w 0x2432053c0570e72 0x12bc25880a70dbe 0x226c47b8dd1164a 0x411c49a8831126e))) (q (q (w 0xe842dd8a770b7a 0x1ce43da80390b7e 0x2c9440f40ed88f6 0x1ed4076885b1cea) (w 0x29dc2de847b0e72 0xe42df83a10b76 0x244c1b88c6c81db 0xbe42be8b54836b)) (q (w 0x2394070836705ea 0x1ddc26281b503be 0x5cc39c8bbd1a66 0x216c0fe896b0106) (w 0x1c04592893511fa 0x42c0768e490b7a 0x16fc1d0803904da 0x20e2dd8a770ae6)))) (q (q (q (w 0x5cc070c483147d 0x42c49a88fd10b6 0x742fa41b594ee 0x326c01a836709f6) (w 0x1c543bf81df11be 0x1d0c51f8a53121a 0x166c2d180a70e7a 0x23dc6e888471282)) (q (w 0x12bc25889371136 0x6d4256884b1cea 0x15cc136810b0106 0x16fc1d08a770b7a) (w 0x16ec01c80ed1c92 0x411c423401d80ae 0x29dc2de87bf0e86 0x16ec01c85bf0742))) (q (q (w 0x20dc6fe88308107 0x3b47248083003a 0x16fc1d085bb0b7a 0x38453b401d8072) (w 0x1fec0b9810b1736 0xe2c3fc88070ffa 0xe400e8813101a 0x29dc2df85bd0742)) (q (w 0xa441a3401d8b76 0x282a041c3851c6e 0x181c36183cf10c6 0x386357813c814f) (w 0x1b5a076c9b50ded 0x1ac5b441b5936e 0x402c28f406b8a62 0x12820fec483090a))))) (q (q (q (q (w 0x9ac01a426d83e6 0x9ae3ec8baa806b 0x94a148c10b0611 0x1b642e7831f0842) (w 0x1ce44d087b50dae 0x74c5cd8bb90e7a 0x602b800085c3 0x1c42171c0570e1d)) (q (w 0x15c2d3434780ae 0x11ee02b8784879f 0x1e1a1f3c05707cd 0x15c52944af80ae) (w 0x135602b878a8963 0x1c22270c0570e09 0x15c02844fb80ae 0x142e02b8c8480a3))) (q (q (w 0x1692191c0570645 0x15c0c1451980ae 0x34602b80d08307 0xa02299c05715a9) (w 0x15c046428180ae 0xae602b82b8811b 0x1d4a02bc0570a55 0x9e401943938726)) (q (w 0x9e617a833e8067 0x29da295c39f14ed 0x1aec6df45698e92 0x15f62de8fd88adb) (w 0x4a22bfc6c71b4d 0x28475041298012 0x100635d84008143 0x368a2c0c5c318b9)))) (q (q (q (w 0x228453b45a38c76 0x14b62e0852c8b4b 0x111a273c6bb09cd 0x80424544478b82) (w 0x9160ef82448917 0x3ea22d3c1df156d 0x1afc13b45ad8d7a 0x52e0a580a084ef)) (q (w 0x3ad2162c32b0589 0x3a44a245b583be 0x5ae004816a81d3 0xc621ddc5170775) (w 0xbc35c431988a6 0xc2de85990b97 0x177e20f84530012 0x28941f9852d0279))) (q (q (w 0x107c45d81a307e7 0x1b2c19285de8347 0x242de895d0b2a 0x14b60d1841f08a6) (w 0xff425384310981 0x10c62de86cd028e 0x2d0421885cb0b21 0x2400185bd0d96)) (q (w 0x1640d1841f08a6 0x312435041a38a5a 0x16f420f81a30b22 0x262c0a341a388a6) (w 0x16f429680590346 0x3d9c5f941a388a6 0x72c1d0441f8232 0xc6404c80530122)))))) (q (q (q (q (q (w 0x238472f405383e6 0x16f41f9800912ba 0x325437b409188a6 0x371c37588f1149a) (w 0xe6c225806b07ee 0x11e42a7852f0dc2 0x1f2428a860b0c1a 0x1414048805b0c7a)) (q (w 0x166426285950b36 0x14c1f9800912ba 0x114c0d183190132 0x1aa02dc5bd0006) (w 0x14bc02d88e50736 0x257426285050122 0xfcc37085990b2a 0x16f418c809900a6))) (q (q (w 0x14e0d184530012 0x1a0420e85ab1191 0x16f428a863d1d4a 0x14c02c805f08a6) (w 0xe8202dc01b12e6 0x14c0ce81931546 0x220c80b863c80d7 0x114c02f801b0cb2)) (q (w 0x324a02fc053033a 0x5c41a884c5083e 0x16f425483f71316 0x2d04370805f00d6) (w 0x68c02c845300b6 0x164252851300a6 0x14e2de845300a6 0x16e00d832f12e5)))) (q (q (q (w 0x14c2de8f291765 0x16f467380530496 0x1ae1b3805680bf 0xbec048c4e10961) (w 0x33120d1c33f15b2 0x1a94342837b17f6 0x190c0d382868397 0x222c36b41a7896a)) (q (w 0x357c5f3428786c6 0x4ee09d82ee85f7 0x2e43b4862f0751 0x440c142ef8e76) (w 0xc66026814f0196 0x108c008859f0a65 0x53c0a685cf0ba6 0x1343b0872f141e))) (q (q (w 0x804466833f1772 0x5fc02b43f38212 0x27c42e785d30022 0x1d04507814f03a6) (w 0x4608482010e5e 0x5fc2cf86771751 0x1d5c27083e705fe 0x140407787270e52)) (q (w 0x5342138013019a 0x33618f8201029e 0x167c21081a301a1 0x173c2e9817f002e) (w 0x1ce43df81d313e2 0xc7c066872b0e62 0x1d843b786d90682 0x4241f980110fda))))) (q (q (q (q (w 0x20f200bc5590402 0x2eb2066c817042e 0xf5c36f8ffd0cce 0x25bc4ab81f31d2e) (w 0x101c00740d19b82 0x25041b388308347 0x2d4228805e85ff 0x220c06d8874816b)) (q (w 0x384c0a48d6f1dae 0x225a18fc01b0cbe 0x12f434e8dc313a2 0x3c4c48c85c5012e) (w 0x7cc7e08a8d01ea 0x197470982190292 0x101e100831f0036 0x61400780d11b85))) (q (q (w 0x100c2e2821703da 0x10760f9814912ae 0x3c07b875f128d 0x100c53d841d0136) (w 0x255c40c880d019a 0x197418f84071b82 0x80400d8e130cbe 0x3360f98149042e)) (q (w 0x3dc53d875f0019 0x100c0668825107a 0x38d207bc65d03e6 0x29741258a7b00ba) (w 0x38d202ec5c50806 0x92c53d805d0312 0x100c2e280f714ba 0x1f0a02ec01b03e6)))) (q (q (q (w 0x33402e883f14ba 0x384c0f984030b8a 0x2bc4068811280bb 0x17140f9805d1d82) (w 0x11a41768c8a80bb 0x6c32f8a7b1ce2 0x3340f9805d04ba 0x39c4071810280bb)) (q (w 0x17476b81f314f6 0xe2453d816e80bb 0x7cc02e895701c6 0x260a02ec1f307aa) (w 0x100c760800f023a 0x20341078dcf03e6 0x3341e9801b0cbe 0x260c44b400f80ba))) (q (q (w 0x7cc5468b4b1d82 0x100c54640d19b9e 0x344091811d112e 0x373c107800f0436) (w 0x3340f9805d07a6 0x197c5658854801f 0x34608e801b0072 0x71a07bd0471139)) (q (w 0x1a422484e909de 0x6c32f8855030e 0x3dc0d4808f03e6 0x3461e981f301a2) (w 0x84c06881a91be1 0x3c06683d3151a 0x8bc08e81ee81a3 0x3341e981f30d3a)))))))) (q (q (q (q (q (q (w 0x12f404b85c51b86 0x87a07bc0d1001e 0x92c71a4103823a 0x3dc1ca8f210206) (w 0x25c34e84bd1b86 0x3c0f980d10b8a 0x388a068c0cd07a6 0x81c43740f7a08e)) (q (w 0x18e4372410391e6 0x33f42db83068247 0x3e3c11b8c0682df 0x3e3c11b88b48353) (w 0x27e43408ca6842f 0x17040df8217043f 0x148a10bc5c30b76 0x9942b680d70c9e))) (q (q (w 0x387c0d483311e9a 0x170c0df8217043e 0x2ee206bc5c10b76 0x3d5c0b741a98212) (w 0x5be2cd85c110aa 0x173c31985410b15 0x1ce425587b50cd6 0x237c08481d3190e)) (q (w 0x3c3c4008c2b0472 0x85e00d8fe50c2e 0xa4c0ac85291169 0x178473b43078e02) (w 0x3ddc6e98fab0762 0xc1c10b82bb0582 0x3c3c7f288310696 0x6fc244801b0072)))) (q (q (q (w 0x18042e185bb0b82 0x14a4307421781ae 0xa2c14b8f3b116a 0xa2e2e087010526) (w 0xebc0bd8b931e75 0x1704145880115a6 0x5c406b8fa30b76 0x411c142417b842e)) (q (w 0x85e2e185bb0b82 0x2f1c3a184810d15 0x8dc2e786430f7e 0x170c2e085410ab6) (w 0x6c7878b290b76 0x18042e082170912 0x17040df821f02f6 0x24ca0bdc5c30b76))) (q (q (w 0x16ec2e08217a08e 0x5bc67d8800852f 0x16ec2e0865f1e1e 0x5ec2d0801b0b36) (w 0x13fc06b828b052e 0xd9c0d440d78b82 0x5ee2e084fe82df 0x8a442a83f90109)) (q (w 0x3f941b88c892056 0x6a61cf865f050a 0x237c114c2f902dd 0x250414281a91da2) (w 0x197c41882a7084a 0x145c16c801b0072 0x170c2dd85c1037e 0xe7c0bd80d70c02))))) (q (q (q (q (w 0xb3c2558b9c8517 0x237c07f81a91b3a 0x10944a082850452 0x197c7878831054e) (w 0xe7c0df801b0072 0x6a62558c6481ff 0x13c26585570121 0x3d242e785d108c2)) (q (w 0x1eb450781d51822 0x3fa027c5a10e82 0x16ec2e085170516 0x5ec06b86010b86) (w 0xc4474f882a8123 0x411c47b40ff9212 0xdc458c87e88517 0xe47878831054e))) (q (q (w 0x35c4a0817b0036 0x170482381df121a 0x4241848016852f 0xe441882a705fe) (w 0x226c4a0829711be 0x18042e09047126e 0x85c048817b01ae 0x1bf2048c5c10b76)) (q (w 0x1704048859b205e 0x35e7a782628123 0xa5e39183852005 0xa9e488818111e5) (w 0x3f22160c5611e9d 0x97217fc12b0076 0xe40bd85c10402 0x33441042018122)))) (q (q (q (w 0x2440bd80390402 0x3d5c7fe40918b86 0xc60f980311d2e 0x2440f78e8f06f1) (w 0x1640b5417b83e6 0x17fa0b5c8890346 0x255a100c3310652 0x3c540b5414b8296)) (q (w 0x128419d80310d7a 0x7cc04882d702f6 0xc61be80cd0296 0x28e051809b0345) (w 0x28c19d803109f1 0x52c16b84a102f6 0x3341be81f30122 0x128404889a88063))) (q (q (w 0x197450289648147 0xc6018801b0122 0x36246fb8b591151 0x52e2c08091073e) (w 0x5ae71a875f0d01 0x30e18b80c30289 0x3f041d08e710061 0x149c01e800682f7)) (q (w 0x4a406f403d8256 0x3f041d080310242 0xf415f83d68253 0x59414a83d0807b) (w 0x396c0ed4165871e 0x59400680730aa6 0xf409480df01ce 0x2440e481cf00aa)))))) (q (q (q (q (q (w 0x3f041d0803103e6 0x63c06f403d82f6 0xfa02ac3a10326 0xa7a01fc5610256) (w 0x138c1eb80df1506 0x10e40b3842f0a6e 0x158401f812900aa 0x7cc048828f0b62)) (q (w 0xf47e083a10062 0x13b4161835e80ab 0x14dc0e285cd0b5a 0x158421782f70a7a) (w 0x3d3c04883e907d6 0x3f041d0803103e6 0x4a402a803d02f6 0x154160816680ab))) (q (q (w 0xe8401881f30252 0x3d3a02ac03d1f82 0x7cc01e8055007e 0xf67e083a10062) (w 0x395c4a382051cb9 0x37a01fc2ed05ce 0xf441c780070016 0x77c05881f3037a)) (q (w 0xf4078817b007e 0x2e7e083a10062 0x380a01ec0911409 0x6c0ef824b1b22) (w 0x322c1c78e0880ab 0x152039c0d9001a 0xd5c50380591d82 0x3a5c29240558122)))) (q (q (q (w 0x15404f8527000e 0x281c02c812700e6 0x34dc53d809106ae 0x1560f980310016) (w 0x25c25b903f0035 0x7cc5038d3700aa 0x2ca005c0310016 0x116a018c5cd09ca)) (q (w 0x158c76640558016 0x15202cc0910d7a 0x14fa02ac09b0126 0x1ce048897f1132) (w 0x246440b821b12c9 0x24402a81ee8127 0x3da02ac13703e6 0x50c03880bd012a))) (q (q (w 0x373c01d81f903e6 0x25600580551ade 0x4f400384051599 0xe62003c07100de) (w 0x16476682930d96 0x3ec00380bd018a 0x25417f816702da 0x7e46e7812b0076)) (q (w 0x2c0f980911ade 0x389c4b2400780aa 0x25608188fc80b3 0x373a04fc65d00b1) (w 0x35ba059c0550016 0x15400580b30076 0x59c07d84808167 0x35bc05981f30256))))) (q (w 0x2c02a8dcf03f2 0x157424040b3800e 0x1c6e78d6f0166 0x2a42003c0550016) (w 0x7e404884e3031e 0x14c07b40558016 0x2c00380550642 0xab))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,14429511713),(5,14429986849),(6,98967590600851),(7,9664471073),(8,71281879755114352782148243267682295833),(10,14362878139),(11,164713282907300581937537245383196120678425),(13,46),(14,1004423125910388880),(15,2547993),(16,616567892414942081528100094066),(17,136903090692231),(18,963884132261617799),(21,8670956108524597166144),(22,74357461319993475236020392),(23,14161666199),(24,1098996516981465202),(25,569512266614717380638322786439),(26,93696215596118192817561625),(27,710606902247952746125117874198),(28,1826969),(30,1892567),(31,7121253957702197051425),(34,15503966322),(39,321026965525019457111936381779941646952060755439140870),(40,156547503123621811077211596800599508926496),(41,14698537099),(42,120410952941601),(43,25577393817150391245278141298661327990851740188678),(44,1035933478015516705),(45,1035952173807689914),(46,106112536551457),(47,8670960626971927199878),(48,240186967199498103152007438358),(49,708172430461504676964849680406),(50,8191291231262745960587),(51,284753715345052483775252078606),(53,209531928449054416897175884165599798392596960473333766),(54,122609438769182),(57,609132393718567844382959091827),(58,14832353313),(59,1121518917392867442),(62,614088990132498265041352122566),(63,1058448728380383377),(65,1121515067021910185),(66,927828394320977935),(67,1004408280220958751),(70,193132550029904561722414415878),(72,1827031),(73,1035933477075992609),(74,864793393640194081),(78,128652524380175),(79,1035933478015066145),(80,86871888822305),(81,7932820615057198162016),(83,4990032377591656243930216415281206),(84,1058448727306453106),(85,7859263322892843270280),(86,1053941280395296874),(87,64986847074673984699244608),(88,12214255649),(90,1058466873409667279),(91,12618117929805699014681),(92,27506087995559712257204246),(93,1417271),(95,8338910223695779127410),(97,1040449725315358862),(99,1058472919985217650),(100,126453501255696),(101,708186330525489717430808944659),(102,6509830169),(103,313096834219686582806224145531258703912982),(104,8671010151721199214625),(106,127008559587443),(107,13423255709),(109,129206509379729),(110,954879131560116373),(112,136905641001160),(113,106114214789273),(114,8670992131822111735862),(116,846816881224260179240432631863),(117,64987621918987124745617555),(118,10588976087196683132960),(121,9150643520834465038451),(122,105563586494497),(123,113262583857185),(124,995379090264317985),(126,9187586551875783532696),(127,5030498141343689653481935330533408),(128,968387730009702535),(131,1933488),(137,999913480378310791),(141,8191178615430451511443),(143,217903744039531901117022855194),(145,1040455770884685938),(150,71032583247640519962632307),(153,8117382631936224346265),(154,127007485845618),(157,9076766471996719612039),(158,14228750536),(160,963870386419859607),(161,119311441690777),(162,127008090284239),(163,14832853192),(165,7932942212797027197024),(168,1040453573606457545),(169,6678442016945235763340),(170,5801383230797404846343258486087702),(171,117660294316096),(172,1108012515215155369),(173,240186664156269352916145717279),(174,4482848325663525781442146834940040),(175,1121518916856070258),(176,13893214384),(177,537328847096122236276697055372),(180,12281446446),(181,8670839011637697257587),(183,36572035410388216220696601),(193,222846737750257574251306500102),(204,75264266387688535368810592),(208,1004423126379806774),(211,1058467972115964090),(212,86744892065776782788526105),(213,129208120205426),(216,136904969658482),(218,1400686012351053880),(219,127007485927569),(220,36225357558438977451441559272291557398),(221,16443154546),(223,1004422577496768626),(224,614089290961820442122248790080),(225,136904970035314),(229,75264709050997310018199666),(230,8043492068447883051041),(238,1072112295786884207889086873625),(239,1581239),(240,284755831075917288663650066470),(241,4685786329110905863769227848138887),(242,14966063134),(243,99516406693921),(250,86441110935733452277014553),(251,1112518316080783567),(252,105563720744993),(254,217903744039531901117022855190),(256,1108000969470681202),(257,932333094467453073),(260,8080493645739030790198),(261,11806208973589243469849),(263,105563586428961),(266,11806461178467179749408),(267,14631419994),(271,126458468614259),(276,299616248301339463385859964953),(278,65894390201300223350005895),(279,58034195383254618657792033),(280,1053948428227592307),(281,4422025862299828705672540457263126),(282,9187518997881372934296),(283,136903762043084),(284,1121523315976356008),(285,136355281010803),(286,846816880043695580120248672326),(287,7084207329024163233825),(288,15705161824),(289,8228112634874803667008),(290,74962477438437426713411718),(291,94018043199622),(292,98416089710726),(293,124804368777350),(294,83567246057496),(295,113643491624268673533354039),(296,1000285777286429109445917474850),(297,289712427268423716297037643828),(298,15772360908),(299,99515601338502),(302,13825671192),(304,981870487116668955),(305,14765588661),(306,15705333875),(309,126034796857414182844719159),(310,968361341596360737),(311,932347937941610635),(312,75264155671193098412023977),(315,75264155630656302309892268),(316,1396214294534086678),(317,14832836817),(318,247606446115877201146695401500),(320,29233222134314316329594321042099601097795785900042),(321,62476170258210127769589112657001414690),(322,8043708259925788049435),(323,7626953570371634206016490975977494),(325,13825949754),(327,121510733349021),(328,29319808829440770670043161),(331,1121523315775037609),(332,9187523510829667762353),(333,8671010155020405497970),(334,609137530620220501229982507154),(335,869296444452053131),(336,136903761952921),(337,102815948316811),(339,8043645209524696244251),(341,86441553675610017862246425),(342,11585073224685896048666),(343,128654404575370),(346,126034759864846843623465015),(347,7870367244415686452791706793541649),(348,14315123814493904920648),(350,1121523866068074662),(354,9003069576492870885490),(355,120409074057373),(356,986406530055766216),(357,56830298138663674387236916285111795743),(365,117269494144196338226946082),(366,16644915320),(368,1349350269887736214376938461898709597021224982),(369,1823976541990764550),(370,932332544376094859),(372,990891985593319539),(373,136903291977842),(375,47688224791941319975341748846529298454),(379,67103537422388229118845078),(381,69521425946094587946287302),(382,11289920813158069854226),(385,100617462112370),(388,3579078226246335963158),(390,102816619585650),(391,100617327632498),(393,819754100241612915),(394,1117021364273487959),(396,214036185039945389884543622185169514101459907418177551),(397,963883580156223566),(398,135806129561714),(400,7084261373319203307553),(401,930967483754975380807849967688),(402,1040453024387555530),(405,1761394),(407,1058470171944542394),(409,15435825199),(410,3039519),(412,106690950599804599530684447),(414,11437499272096421175334),(419,1841990940500246534),(420,12618009843414642122777),(422,98968060395688),(423,135805458309325),(424,999919527894008008),(426,67405510478732725683683351),(429,1121522766287577202),(434,123617129618052973334986786),(436,11806208973589042167833),(442,2434136759790973803798492227059736),(443,977399330801049742),(447,609137531358175833121845559430),(448,29319808829438023770046493),(449,8486502173637977514081),(451,27505276271257128777539606),(453,684626314170916880),(456,20106906153539146450547657088990183446),(457,1121515067424317554),(461,14228791503),(462,9187460452737296728210),(464,86871888756769),(465,6491138682434297600114784385359897),(467,121510599155912),(469,128657223434326),(473,1004408280220704793),(474,8670969634171718852722),(477,8701693507767119348545638724198432),(479,5050929127631476881311777307279512),(480,38385657287713872560659185595540832287),(481,1917134),(483,126454440779806),(487,30226576990133590396829724),(489,105563317084184),(492,128653061644312),(493,74357129233564152592777330),(494,38385657287707223136605403809627496463),(495,160949132097927575430135726094),(496,75264118777704949516443762),(497,15704719384),(499,1805998431794724936),(502,15436726368),(504,2028471242300489109506482273075206),(505,16617317566374688207582504735411003417),(506,8523238036351483216022),(508,129757875511441),(509,1022573837773095336522956595222),(512,1121523312889266344),(513,932333094467510411),(520,1058470720827179104),(522,67404514350056843261575318),(525,14362001441),(527,26297162157928485549760538),(530,1004415972641783886),(533,8191340768109532520602),(537,539806541522675632447970295863),(538,313095504809186275352175777794765800718471),(539,1004415977272533088),(541,86742604520875811462660118),(542,75264155630644206876426385),(544,1117012560395837527),(545,1117019165653860552),(546,14966579289),(547,8523413693780991590577),(548,8191070527389523124363),(551,1103501769634365555),(556,995415378242396298),(559,8486434630639488647215),(563,8670956116774760267930),(564,927840490828922958),(565,932351236409311377),(567,1035945572240769113),(568,842272097640358027),(570,15705301151),(573,1787984033285242952),(574,106114953126059),(576,14228791441),(581,3579060206902305873945),(582,14295474290),(588,74356981650585119456821362),(599,1824012830304206920),(601,15704997946),(607,36573843362474465589395478),(609,6937198168602709920719459677266008),(616,544758000112508089140040114320),(617,12470512453668838203410),(618,1837523629186318408),(619,118211795902578),(621,15772295368),(622,16711909490),(623,120958292951208),(624,1751918947952836614),(627,1121526065091330230),(629,963886882650996851),(630,981901281160478835),(632,8670811988389658837126),(635,9187537016679942447309),(636,14631420018),(637,1769933346462318598),(639,1687648),(643,106115422740637),(645,15089702383366206349318),(646,968380033428332691),(647,1925296),(649,129207314817231),(652,15052993577442286829597),(653,136904969912398),(656,1058470171474780360),(657,98967590600871),(661,14362001467),(663,10604134430),(664,1058466322848104590),(669,15772483784),(673,4766908538978287230469930816168050),(674,36573585072016539659739153),(676,11806974619611361108000),(681,64987289796530653948436616),(682,129757003456668),(687,1040455773166624807),(690,15436283928),(691,126456051449903),(692,963856642323038294),(695,819754099772031030),(696,9150512902143969075257),(701,12987052816778589241376),(702,1058466322848489614),(703,1044962121573064870),(704,968361891486376071),(706,1121525514999906477),(708,128657558224992),(711,127008492757179),(713,999919527893639322),(715,74960116241692341310070841),(721,7084391982655930638369),(722,963865435664203823),(723,871584445947149029077422383121),(727,1794253),(730,74961924036115215426863238),(740,11806208971388609568783),(742,16577650802),(747,1621353595046060072),(748,129208120270962),(749,15705358563),(750,16577749207),(754,206716307021912),(756,1884256),(758,136905640812658),(760,8670956105778502656114),(765,4464575984432851640345),(767,1108019662846050418),(770,1117027411990839411),(771,842271545871089778),(774,134705409843314),(778,1621353597059530792),(786,927847086823956513),(792,16712114290),(795,8191075032089131925643),(796,16577781874),(803,9150697576126098096243),(804,111829881506892948957519927),(808,135806129430642),(809,136905641074802),(816,12618090910408166268950),(817,136354877866031),(822,1053955575388553249),(832,15436898419),(833,14899667058),(834,1121511768218574962),(835,1121523315305521266),(836,124259244089458),(838,1058473471284658290),(839,1108009767442727026),(840,1099002568859426930),(841,96768634372126),(843,74962403881174953736159346),(848,67103500542410331765948531),(850,1121515066753458290),(857,75264672153005564112576664),(859,8191345281052122964082),(864,74355800919345115539062899),(866,1117027413601452147),(874,136355213844595),(877,102816619511922),(878,16712040562),(879,2040001),(880,14362787926),(881,14564114486),(884,1098993770350174322),(891,12987052816778924843040),(899,69521425946094037854437510),(902,14315123789751604543522),(905,15089887040847405711394),(906,3449143),(907,981883686357368922),(908,1121511768487010418),(909,3547451),(910,1860050425496748082),(911,129206509240465),(914,1058448729051603058),(918,3449113),(919,3514649),(920,3547417),(924,3383583),(928,3514655),(929,3547423),(931,247606446115881701997610811420),(933,126456722620463),(934,1108009765697921138),(937,136903694680178),(939,3186995),(943,129208119992489),(945,3547447),(946,1053959970750283865),(948,3416379),(951,13872496542762679066649),(953,129208186937489),(958,3547457),(960,15705047104),(969,1121520564311597170),(970,708167596529302768272017711126),(976,284755528881373903497283764246),(977,3514711),(979,3383643),(982,3514715),(983,299616249518986732075724759071),(985,136904970133618),(987,8117288054694580723851),(992,1116972981198831736),(993,1053922586415644778),(994,10551974491763392094230),(995,8228076619823291138216),(999,1108012517094400166),(1000,3579060201952221806617),(1003,2080514063),(1004,3416435),(1008,113260301795358),(1009,842273197957398643),(1010,11806208973589243494429),(1012,36574286124867380446691360),(1016,16376315990),(1017,27808651527870649867649038),(1018,36574286205931623916429337),(1019,3383667),(1023,8043618185727237677083),(1024,981897980545433768),(1025,609136019426052494796699009139),(1031,121510397894811),(1037,12953428083),(1042,684627416971264024),(1043,8375659580162179407987),(1060,15532703502249109282872),(1061,871584748658467005220858331168),(1076,86441553801710807428620317),(1077,15704768542),(1088,118211795632242),(1090,1117021915372273779),(1099,864771402066083904),(1106,846849517572517510034774736902),(1108,80273610948704),(1109,2398324453952576544793),(1113,932332544376094855),(1114,136904701575352),(1122,9150512907648506642489),(1126,16926990841650492131713038),(1128,14765432946),(1129,842273746169413746),(1130,1121523315305259122),(1131,16644882552),(1136,127008291545202),(1143,842274847359058035),(1166,136904768684146),(1174,1121515067424546930),(1180,15235096691),(1183,16711925874),(1188,1117022465396703432),(1204,136899600736370),(1209,15705358383),(1211,36225803712029135902605249849139257376),(1219,1117012562409136157),(1222,136904903041230),(1223,1116998272918749241),(1224,10551947470165694996502),(1227,102816283811987),(1228,8670969627573977489550),(1229,104581233684353502224728123),(1231,83569393803297),(1232,3449209),(1233,71334297747781722267123744),(1234,71334297747797115429912608),(1235,837722313356206107),(1237,1999021),(1240,36574286124865180886564896),(1242,2892063),(1243,3088695),(1245,8633787881006215995425),(1246,1058466873409683663),(1255,299616249482075199291347124249),(1257,963873136808820790),(1259,86441553801713007995387935),(1260,708131022280062442320593084447),(1265,10551947470165694996494),(1266,12953297041),(1267,75264229494199840073744536),(1274,19647258443765338347929626),(1275,15772483792),(1276,15705358542),(1278,15772434634),(1282,15503966423),(1287,3514721),(1288,2892097),(1292,284753715345052498618726211606),(1295,29319845686888028321480733),(1296,1040449725382910154),(1300,29319845722916825407553568),(1301,3383607),(1302,130304208887976),(1303,986376289995858059),(1304,1445686270402805782),(1306,12654984380961251581974),(1309,3449175),(1311,26599578080260235488083990),(1312,3383639),(1318,1117010367546597430),(1324,9076798001594171072659),(1326,999886538988003475),(1330,995415927058317345),(1333,986406526632845459),(1337,12765664863547799822362),(1339,14362820694),(1340,1040449725315375251),(1341,12953428128),(1343,26599578080260235488075790),(1344,126457662914590),(1349,113262583087151),(1350,13825998912),(1354,126458200178774),(1355,106114483200145),(1356,113261911916591),(1357,708167595791243854139286085654),(1364,14564270256),(1366,1058470170803527819),(1367,15704260655),(1368,1917024),(1370,8523395675534191083655),(1372,13825212463),(1374,986375740105891990),(1375,968376734893449369),(1376,126457663193152),(1378,1121523315305160857),(1380,8191322756459936202887),(1384,135797337276502),(1385,102816753819802),(1387,9150449853955188408377),(1391,9150639008432972570679),(1395,986375739971518560),(1399,128658296782878),(1403,1058466322848465038),(1404,1062962775448748176),(1406,792356587177400500631468638240),(1407,15772434602),(1408,1666461612217483314),(1409,8117436673482283974801),(1411,1802357),(1412,16376488156),(1413,9150449851754554531870),(1420,1925237),(1423,958557),(1424,990912328974688403),(1425,11585073225236054728730),(1426,12986944724889504055321),(1428,16711876686),(1429,999912930219769991),(1432,15570960433),(1437,1693481561116835896),(1439,963870386419859479),(1441,134703127896224),(1442,6899802945829683224716),(1446,968361341193633816),(1450,13872496542762007986201),(1460,1058466322915647686),(1461,1121531563521802409),(1462,70730683825120790760251568),(1466,10551929440923711389721),(1470,70730351792736862400528588),(1471,16926990841650492131688462),(1474,284755528844462396549617623062),(1475,12618117929806504124441),(1479,29319698144468883111936022),(1480,106115221397657),(1481,136905574113464),(1482,13959503921),(1485,29319698112917294823981078),(1486,29319698112917294823981070),(1487,128658297012282),(1488,869295894494912657),(1492,29319845736440270149648410),(1495,129207784562893),(1500,16926990841650492131721238),(1501,16711925943),(1502,26599578134303431016497166),(1503,26599578080272879938953242),(1505,127008761110697),(1507,136905037242576),(1508,846816881224440323224990384150),(1510,113812943659143),(1511,1116998272919207993),(1512,450657930411919904025178538010),(1514,12618009843415447429145),(1516,130873119857255742324334617),(1519,999912930286379079),(1524,136904701247661),(1525,127007553093801),(1529,10551929453568162258970),(1532,4503237210804313755287719671758870),(1533,1108001519159402643),(1534,8523413698177427456135),(1535,136904701575337),(1538,10551803340134145040398),(1542,10551929453568162258958),(1546,128656686366774),(1547,999886538987937931),(1549,136901345656862),(1551,1999083),(1552,11437373169657520209951),(1556,1040455773166624934),(1557,1121523862846480534),(1560,15839338695),(1563,963870386016215063),(1566,616568497505077240885111349426),(1567,12550594707),(1568,1121509568993697839),(1569,27808651527870649867649046),(1573,1116992773347090489),(1578,1693474414291255352),(1579,66495384587235043788128278),(1580,15503966391),(1586,86748101947868244244430873),(1587,9076856552237752271049),(1588,129205166882955),(1592,2398328957001978265617),(1593,136903426154641),(1594,129755325571232),(1600,1933405),(1603,29319845686869884500394006),(1607,15772360905),(1609,15704965174),(1613,1925340),(1614,1058472369826644083),(1615,113652309244507546731610184),(1616,968380033428299918),(1617,932345738918355079),(1618,12953321617),(1619,129207784653006),(1624,13825916982),(1627,127008761372873),(1629,134702725243034),(1632,1925213),(1633,122610244829238),(1634,981904030141407378),(1635,15772377245),(1637,129207784661197),(1645,16711999710),(1646,106115221422225),(1658,1121531562917822633),(1660,136904768413877),(1661,15772385453),(1662,16711909557),(1666,3579060207452397232153),(1669,102816619602074),(1671,15772287081),(1672,4807480787639140784653320109416470),(1673,864788446711185552),(1674,16712015951),(1675,128656686448704),(1679,27506087995559712257204238),(1683,128658297241686),(1684,120409073991839),(1685,1044962122311327951),(1687,106114214731921),(1688,128658297274458),(1690,1103511116020621519),(1691,106115020095641),(1693,106114483224721),(1694,8117409665079062012051),(1696,846849518089030855946956030024),(1697,16711860310),(1704,121510666248348),(1710,1117010367815032890),(1715,4990044759108075033841701747089430),(1716,999901932352168093),(1717,10588976090494949449784),(1718,19647073926779507122053142),(1719,105563720712225),(1725,9076838540037124964486),(1731,8191196629278802469009),(1735,810742502202212376),(1736,8523413693780991590534),(1741,71331087865690260811218976),(1742,15772287152),(1743,284755528844466903997535723542),(1744,842273745968119942),(1749,1108012517093924999),(1751,549711572035007005252333518987),(1753,129756265054353),(1754,963870386017198219),(1756,1035927976296177703),(1757,73752703046042770454798419),(1758,122060489269402),(1760,105563317993505),(1762,1004416526491730054),(1764,136905037045961),(1765,8043618172539877081231),(1766,12617969311018801094687),(1767,105563720646689),(1769,129207784399021),(1771,26296202859679909463449614),(1772,7600923336362504347663),(1773,64986551913254707258335368),(1776,810742502202261534),(1779,864790096045736000),(1780,999912930018467982),(1782,136354878570616),(1783,1116998266677551168),(1784,999886538719502471),(1787,716157561896435770),(1801,107),(1802,136900741677086),(1806,65289410557456870878118033),(1808,13825720350),(1809,927847086958428193),(1810,113260301246494),(1814,15436333086),(1816,15906095134),(1818,129207784390828),(1823,1058466322915647630),(1826,1058466323049865370),(1828,136353804386393),(1832,128658297061440),(1834,129207784398987),(1836,1058472916629209118),(1839,1917158),(1842,103),(1846,65592121861922765657014416),(1847,119311374590104),(1848,106115020071065),(1852,15436824666),(1854,36574286124867380379582496),(1857,11806461178465904492561),(1858,20106541055310092706014396098122293270),(1859,8191178615430451536019),(1861,36890296136796300583487281444680253466),(1865,8191178615430451511449),(1868,11879686237),(1873,1116991675178483832),(1874,71032878404550149320851595),(1875,103371201321300480420937750),(1886,124806650757288),(1890,9150548930945954291766),(1891,66496823744058005826723980),(1896,14966775872),(1898,27808651527885493341773846),(1899,86871620321313),(1901,1121531561172869304),(1907,11437499272096421175318),(1913,1053921484755968033),(1916,9150620988537844391975),(1917,127557241798801),(1919,11437373169657520111647),(1927,15705161775),(1928,1053947876525031457),(1929,1053947876122378273),(1931,8117432170432412352545),(1934,616568497062287809880083726488),(1937,65289927079803932852248712),(1938,16644415603),(1939,8523395675534191108231),(1942,284752808613717738307371589654),(1944,136904701222993),(1945,136355214311624),(1947,9150643532931039707292),(1949,1884366),(1955,96723215973969593341706272),(1957,869282699617173537),(1959,14832697501),(1966,128656686399546),(1967,7932964730244871307328),(1970,136355147006072),(1974,4340945741489597362302450498011150),(1975,16711925975),(1976,284752808613717738307371589657),(1979,129206173704365),(1982,40877493286866794838342464823359701023),(1986,129757875871889),(1987,127007083331729),(1988,1058470170803470504),(1993,869294245697290393),(1998,1012665177679264893948108488729),(1999,13651113095329869389874),(2001,102816216883354),(2005,136904701509805),(2006,1121525515335106733),(2010,284752505349182113926925770781),(2011,128653464035358),(2012,26296202859679909463449626),(2013,128655074705455),(2014,94568604172318),(2027,15772287145),(2034,15436726319),(2035,15237447501882203758617),(2039,75264709168094750700929176),(2040,136903090577553),(2041,124527033810824856198184985),(2042,127007553233065),(2046,1116998822540869784),(2047,8043645190834743615543),(2051,7932964726946336424000),(2056,136355347628138),(2065,584370265803965312125733634080),(2066,12618469225971206258775),(2067,106394622747093496196890656),(2071,1941710),(2078,927821796849270831),(2083,79),(2101,16711589981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8641e98b4d1579 0x1c00588a9112e 0x2ce02a81f314d6 0x2440f981271b5d) (w 0x3660668ab8818b 0x3140f98a2f1b81 0x2ce02a800b0166 0x7a4047822f1151)) (q (w 0x2cc07a820f024e 0x29ac003800b0122 0x2b9a059c05503e6 0x2cc0ce818b045e) (w 0x2c0f9805514d6 0x25c3124055800e 0x7bc005820f0036 0x3d4093809103e6))) (q (q (w 0x7cc0f740b38016 0x267c7af40c58122 0x305c06fc00b024e 0x40c04b80c48207) (w 0xa5402340c58122 0x1eda023c0bd0182 0x3e427c40bd830e 0x7cc09380df017a)) (q (w 0x6c003903c817b 0x24422480c504da 0x2cc02a80c5017a 0x2f605981f30146) (w 0x2c003826d047d 0x49c0f980910c6e 0x2cc05e800b1b82 0x11dc76384ec8167)))) (q (q (q (w 0x2c2205ec3ef08e6 0x39c27640c1889e 0xf420940bd817a 0x373a062c429000e) (w 0x2cc6b7855d0902 0x141406040df8016 0x1b1c29a848109ae 0x196c32b80591e22)) (q (w 0x31471180550122 0x2c0598dcf01be 0x136405e813c8183 0x14f429b80430b9a) (w 0x37c06081211e46 0x1540f98091018a 0x2cc6e781f91ade 0x9fc1ba40438016))) (q (q (w 0x2c25e8dce817b 0x162021c0430166 0x2c05980599cca 0x3162b08e1c8183) (w 0x1c40e38a7901ed 0x7cc062813d1e9e 0x296409080b30016 0x3c404880c10d8e)) (q (w 0x7e4059800b1b9e 0x3da062c0b30016 0x30400580b3028a 0x73c6e581628183) (w 0x373c0fc81f31e2e 0x1542b080431e9e 0x1c062832100d2 0x2cc0608dcf03f2))))) (q (q (q (q (w 0x2c0598d6f0016 0x2d1415183208087 0x10c00381f300de 0x2c6e781f91ade) (w 0x6441d8804280ab 0x1be021800b03f2 0xaa400d86591e21 0x1be005804300de)) (q (w 0x1046ed829302b9 0x3c40a981c7001a 0x1bc190818d0242 0x35bc021800703e6) (w 0x1540058dcf03f2 0x3418280ea80df 0x3c470e8041027a 0x50c2a9818d0242))) (q (q (w 0x1bc03480710642 0x35bc0fc8dcf00aa 0x10c003800b03e6 0x52c2d181ea8083) (w 0x24407a820f024e 0x104003800b03e6 0x86405740078086 0x2afc1e98dc10146)) (q (w 0x2c0218041000e 0x2bfc3e1400783e6 0x14f41bb853e8017 0xe460b40418122) (w 0x15601c81ea8087 0x15408e80430f85 0x61c0c287c28087 0xe46f840438086)))) (q (q (q (w 0x84c430804300ab 0x246c7888f131de6 0x7cc66e404383e6 0x2a5c05640698086) (w 0x10c69780690712 0x1a4066883e80d3 0x2e840564069801e 0x20fc69b8d3b053e)) (q (w 0x10c1088819041a 0x1be034886103e6 0x1f0c08e846b0785 0x83441f8df100de) (w 0x26ec02182111032 0x20fc01c806910c2 0x1a60348861041a 0x34dc037c0bb0159))) (q (q (w 0x89407181df11da 0x2be0488f6e8147 0x1c0a059c6c71cbd 0x2b2059c0b30122) (w 0x77c47680bb11a2 0x2cc00a40ad9fea 0x261434d8c9e8183 0x12bc3e684dd0df6)) (q (w 0x173c279859b0b3e 0x28ec3da84190a3a 0x1ce45cd8bbf1342 0x24144eb81810e7a) (w 0x46403489710182 0x77c47680b3129a 0x3164ad80a31106 0x37e2a583931309)))))) (q (q (q (q (q (w 0x25342f780c50a82 0x2182062ce5f0166 0x3ee42d083591722 0x241417c81811daa) (w 0x256c06284cd0182 0x2cc4a6811900d2 0x28c44181df11da 0xd0c168801a8183)) (q (w 0x1cf43b487150752 0x4640348bf30e76 0x28c44180b3129a 0x77c476890505f2) (w 0x3ec36f8604818b 0x8ac09981c90df6 0x3140b8817310c2 0x31648280a31106))) (q (q (w 0xd0c37b83bd0179 0x1c543da8b23055a 0x1cec39e87390ed2 0x21840b987c51f6a) (w 0x22c4062859b0b66 0x5241e2806912e2 0x220c059894d0232 0x241417c80c10146)) (q (w 0xfc205ec1df11da 0x37342e984190032 0x375c02681191e5a 0x1d8450787a31f72) (w 0x2f2062c2f91842 0x2b205ec0b3002a 0x2e6c056c9730956 0x2cc4a6811900d2)))) (q (q (q (w 0x28c44181df11da 0x3ae00d859b017a 0x18344b98dab1655 0x3ac0b885930ca2) (w 0x197c49e80530f86 0xe435b8d11027a 0x23b408c80690036 0x1bf4051888303be)) (q (w 0x152c24680c10df6 0x166c05e84dd130a 0x3aa07cc0b3129a 0x241407c886102e6) (w 0x28c44180b3002a 0x152c26e898481d7 0x2cc4a6859b01d6 0x229400d40eb817a))) (q (q (w 0x1e3c3cc84d307ca 0x6406984fb0002 0x2fcc28e851f009a 0x1ed43a18a41181a) (w 0x1a445885cf0f7e 0x23b4059894d0232 0x15cc051888303be 0x607580c1017a)) (q (w 0x2f405980df1299 0x2c92000c0010a82 0x1a5a051c4ab141e 0x1efc34d876304f2) (w 0x29fa05ec5cf1cfa 0xce45928483090a 0x34e1108ffc8183 0xb8206fc0010dbe))))) (q (q (q (q (w 0x5c1f9818105f2 0x22c406f88830212 0x23b41b3806912e2 0x1b7c4c2855903be) (w 0x37e4308001107e 0x13f42108465079d 0x1ed43b786d90b9e 0x74c39e87391342)) (q (w 0x4242ac83671736 0x173c009805681d7 0x1ed40a783410ba6 0x1cf439c872d0e2a) (w 0x2c0a07cc55906ce 0x164c2d98dbd01ba 0x7d4031893d0b7a 0x3ac0b8817d01f2))) (q (q (w 0x6c03489711162 0x256c43086df130a 0x23b4441810901be 0x18e000883f03be) (w 0x1cbc3a080cb0305 0x23343b0804d0112 0xb1c17a816f067e 0x220c0848063120a)) (q (w 0xd9c00d80691162 0x26142ac81df11da 0x2184000883f0dbe 0x1b7c06980df12b6) (w 0xf3a031c8610002 0x1dbc211846509fa 0x1f9c0a785d30b9e 0x15641b3872b0f6a)))) (q (q (q (w 0x3c3c77388e08113 0x15cc0448a2b12e6 0xd9c00d806912e2 0x441f86df130a) (w 0x220a044c1df11da 0x3b9c4b98f0f026a 0x1a439c8a2b0556 0x1b7c4c283670036)) (q (w 0x77c4768001107e 0x175a065c08912b6 0x167414484af0f9a 0x173c36c842708ca) (w 0x1ed43f3814f0ba6 0x2244ad80cb0e56 0xd9c00d806912e2 0x26142ac81df11da))) (q (q (w 0x226000883f0dbe 0x256c00b85071105 0x23b41b389711162 0x20fc36f898503be) (w 0x32e48288610002 0xec415780531e1d 0x22448280cb032a 0x2184031825f0036)) (q (w 0x2262d988d080c7 0x62c3e1822d1e1d 0x8840f581870312 0x253444180910a1a) (w 0x18c082810d0212 0x77c00d88ed10c2 0x2532031c001107e 0x77c476810d0166))))))) (q (q (q (q (q (q (w 0x26c2059c001107e 0x6c2cd8b1f015a 0x1b7c4c2855906ce 0x77c4768001107e) (w 0xfdc05b40ad80d2 0x184c2bf860f129a 0x26841a086d904ce 0x1ee431c87631482)) (q (w 0x25cc78787bf0f6a 0xd9c00d80ad0b9e 0x1b7c4c280b30ab2 0x77c4768001107e) (w 0x157c4a640ad80d2 0x1ed43b183fb0682 0x1fa44b98f0f0f7e 0x15641b3801b0b9e))) (q (q (w 0x20fc36f89850166 0x1a40ef88ed0002 0x2c8a065c0ad04ca 0x1da40a681af0366) (w 0x3b9c3b0875d0e5e 0x2c84174823081a7 0x256c0698905002a 0x2b4065859b0b42)) (q (w 0xd9c2ac80630166 0x441f86df130a 0x603481df11da 0x2e52031cb071361) (w 0x174c57e86d90956 0x28ac50787770fce 0x1b3c19b8ee70ec2 0x3152056c00100d2)))) (q (q (q (w 0x2ce2cd87791342 0x12ac33886191cbd 0xb64034806304c6 0xcdc0598afd0b36) (w 0x1bc00080690d9e 0xb645f58e5e80df 0x1a4367833715fa 0x12ac03140cb8002)) (q (w 0x2cc2cd806f0196 0xbe41a1406f80d2 0x17547c487648167 0x15e433c843f0c5a) (w 0x2444198835099a 0x17443da87f70f4e 0x3e8c00e40cb906e 0x32c08385870b66))) (q (q (w 0x964358869b0b36 0x18c440d83d30c9e 0x1abc639838b095a 0x2447248b291066) (w 0x193c37e88370a82 0x171c23f8b28803b 0x39242a084450197 0x33d41e140d38122)) (q (w 0x24472485410e02 0x746c780d30b7a 0x760488e490d62 0x354418865b08dd) (w 0x392406580910b8a 0x51a069c0910a82 0x1c0437580d30c42 0x244724801d0df6))))) (q (q (q (q (w 0x28b436d40d38a82 0x203c38c40dd86f6 0x1be406e802115a6 0x3922010c6910122) (w 0x32e2a080910196 0x32c2e28d151061 0x392400e87010dd6 0xd32065c5410122)) (q (w 0xbac100861d06b6 0x1a440658583028e 0x1bbc5b586fb01a6 0x1504380801d0dd6) (w 0x368200ec0911c92 0x29dc370856908e2 0x18c401040cb8122 0x20c010c4dd0ea6))) (q (q (w 0x153404886e114ee 0x2442a08e49003a 0x1a440cc85da8107 0x34e26e86310362) (w 0x39242a680911a85 0x16a206ec01d0122 0x1c4c3d8836d0416 0x1ddc26a847b06d2)) (q (w 0x264476a873908c6 0x10da06fc10b0172 0xacc1e540eb8b8a 0x1ce41db8777070e) (w 0x244c6b7899101be 0x21ec0858961114e 0x2445948e4881bf 0x3ac2e3847f0a82)))) (q (q (q (w 0xc6a06ec0dd0122 0x36ea07cc091208e 0x17b406f86ef0652 0x2444a28701125a) (w 0x37c069849881bf 0x254c04880770e02 0x25142a8854711fa 0x150400e85c50106)) (q (w 0x16f406e80911c92 0x37403b802101f2 0x24472480f90b7a 0x121c20f401d8a82) (w 0x250426681810172 0x32ec377408392be 0x257a05cc70115a6 0x70448940d38cc2))) (q (q (w 0x13c45e18d2681bb 0x15a468580cb1272 0x2a52065c09114ee 0x37e04885c501aa) (w 0x16843f4869b0fe1 0x171c01280cb10ae 0x243c1b88a771286 0x37c048894503be)) (q (w 0x16f482384248197 0x2444a880cb0ae6 0x171406a8dec8197 0xbd434d8f9e81bf) (w 0x5c42cd83af0df6 0x2dd43ec87a102aa 0x1e943cf810b0e86 0x257c06f84c3110e)))))) (q (q (q (q (q (w 0x32c0ef809112d6 0x13341c840f9803a 0x1d0c39882808207 0x1efc0be81078efa) (w 0x256a08ecb251736 0x33c47941219c26 0x35410f40cf90e2 0x344c31e41278b8a)) (q (w 0x124c24784bd02b2 0x1c0428786411346 0x77c00e81210253 0x741b881031cf2) (w 0x3e400e80cb1da2 0x27f2095c0910b8e 0x268c3408133891e 0x21ac094c6410252))) (q (q (w 0x4ac085887106e2 0x32c0ef80910b8e 0x3cea095c0f9003a 0x4ae09585c501aa) (w 0x14740bf81070f49 0x133408589cf06e2 0x254c075887b1226 0x3e409588a712c2)) (q (w 0x3e600e80cb03be 0x247c4a0848b110d 0xdc481789a2820f 0x1a6c60f83c28257) (w 0xdc409584ab1362 0x77c2de85bf020e 0x13fc00e80cb01f2 0x32e07c85bd1da2)))) (q (q (q (w 0x5417a8bcf07e5 0x26440b88909075e 0x4343d2874317e6 0x23c406f84c3110e) (w 0x744af89791172 0x37e04880cb0dc2 0x124c11e8a411fe5 0x9946988d6707ee)) (q (w 0x1c0408188e30252 0x312c1e280910dc2 0x3e60488b3f003a 0x273c0c0801511b1) (w 0xd9c5e7886d11c6 0x224400b412b8dc2 0x15dc0c085e30466 0x1e846cf89cf097e))) (q (q (w 0x11940624135899a 0x1d8450783bb164a 0x255447188fb1dce 0x1982062c1351146) (w 0x21b443c886f146a 0x367c00b40c5818a 0x244444a88db122a 0x3141cf801510e2)) (q (w 0x171c59f80f90256 0x24406586e1003a 0x55a062c12701be 0x1ddc39587430502) (w 0x5fc1fd87a511fa 0x2cfc1b380e90302 0x25ac47289cf0fea 0x25844a980eb10f6))))) (q (q (q (q (w 0x1b8400e80c5114e 0x2502062c0910196 0x37e47888870182 0x37c074c3671961) (w 0x1b8406285bd0b7e 0x3e600e80910196 0x49e46c80c111ed 0x6459280570b9d)) (q (w 0x2dfc0be872f141e 0x8a449b889b0ec2 0x3047b88ee705f2 0x37c59f81271986) (w 0x1b8406285bd0b7e 0x3e400e80910196 0x268c051877a80af 0xf0c051c6410a92))) (q (q (w 0x37c24588df0b7a 0x1b8406285bd0b7e 0x3e400e80910196 0x49e04889d281f3) (w 0x49c06080151219 0x1b8400e805701f2 0x3142de80910196 0x3142df85bd1c42)) (q (w 0x15e06285bd09fe 0x3a9c3d2815703b9 0x32e06c801a818b 0x2c41b380c50b7a) (w 0x35bc0ff810b03be 0x334075887b12d6 0x7404880570836 0xedc7ce814c80af)))) (q (q (q (w 0xbf439483a501de 0x11943ab83e709aa 0x173c15c84c7099e 0x1ed420c851d06d2) (w 0x1da43968a3b0eee 0x1cf439c87d11736 0x24240aa81810e76 0x247c45c8979066e)) (q (w 0x257c085830903be 0x9446940c5910e 0xc2443280c501d7 0x25440df88870216) (w 0x2502062c95f0122 0x3142e280efa08e 0x176409980c6818b 0x26440d4811c81f3))) (q (q (w 0x384c29788b112e2 0x14bc482810b06e2 0x24453b801d1c26 0x31c09040f981f2) (w 0x23ec085811d0956 0x3e4451895510f2 0xdc400e809114ee 0x268c25c84da818f)) (q (w 0x49e1b880f98c82 0x2bbc5cf810b1d09 0x4ae0488a77024e 0x31c09581271a61) (w 0x740628ed1003a 0x1ba2063c057037e 0x2ea4095c69b098a 0x4ce2d081750fd2)))))))) (q (q (q (q (q (q (q (w 0xdc409988d310ad 0x77c487894310ee 0x2e1c0958b548267 0xc345ec87a50fde) (w 0x49c435412b86e2 0x6fc01281330256 0x3140638ed10122 0x3cea062c01d00ae)) (q (w 0xf0c2e28ca70bb2 0x31602b80c50b8a 0x1c042ec8bfd014d 0x29dc2f8830d066e) (w 0x41c4a840a78122 0xeac0538a94818f 0x39f2053c5bd0122 0x1e6c26984f309ea))) (q (q (w 0x2e1c28f8019068e 0x75c520817d02f2 0x12ac6328ff316ea 0x24dc44d88f7023a) (w 0x29c085848b0256 0x3b443f080c706e2 0x3142b985bd0b7e 0x77c02b801d0122)) (q (w 0x268459d868c814f 0x264451f873d07ee 0x794062c10b0302 0xdc40488945018f) (w 0x254c0ef891312d6 0x26446b58a3e820f 0x171443d810b0302 0x2444a283ed12ca)))) (q (q (q (w 0x4740838ab0823b 0xdc402b801d11fa 0x254c0ef891312d6 0x10441204107814e) (w 0x2fc095887b0b8a 0x2444a28057020e 0x77c053891312d6 0x16240d583ec820f)) (q (w 0x15c05381070b7a 0x32e2e280ca814f 0x29e05381df0765 0x329a083c5d91acd) (w 0x17146f6812b8bb2 0x6b400b4133910e 0x23fc219886f002f 0x39209ac8d91122))) (q (q (w 0x39646f8ca70cb6 0x7404886e10146 0x1ed42628fe68147 0x2f604885cf017a) (w 0x173c2cd90110df9 0x18ac4c887390f6a 0x2424086813312be 0x4ce04886e111e2)) (q (w 0xc8c3e685f30c29 0x173c263859f095e 0x28ec3da84190a3a 0x1ce43e88b9b1342) (w 0x21b44c881810e7a 0xdcc47388e311b2 0x2124475414986ce 0x604062873d0fa2))))) (q (q (q (q (w 0x238c46c886d1322 0x26842f240c58292 0x26440c0873d05c2 0x4d609a852f0297) (w 0x54e37080c50292 0xd042e7801300d5 0x1cc43b187b5029e 0x34143d28a4102fa)) (q (w 0x41a009c349177e 0x17ec4ac406b8e02 0x23ec00983f700d6 0x54c451895510f2) (w 0x7459f8149018a 0x3a2062c0910dc2 0x108c12940e9814e 0x173c2f28b55064e))) (q (q (w 0x1ed43f3814d029e 0x2e3c3d28a410e62 0x3cea083c10d0692 0x171408383f700d6) (w 0x85c04886e1021a 0x3142e280e901ca 0x29c02b801d0266 0x52409a8c92818b)) (q (w 0xb7409080910dc2 0x29c02b801d167e 0x31423a80c50122 0xd04166801a818b) (w 0x443bd87611e8e 0x25e445c88f1110e 0x2cfc0938c4b12be 0x24402b801d037e)))) (q (q (q (w 0x312c0514011814e 0x15c00885c501de 0x29c6498011814e 0x268c5f98e308147) (w 0x315c255857518ca 0x244370859b00c6 0x48404886e1017a 0x7459f82dd0146)) (q (w 0x29c625809100ae 0x4600884750022 0x247a031c0151221 0x2f604880a3802a) (w 0x31404880a713a5 0x5c43840e58022 0xd9c44a89150486 0x2441cf8015002f))) (q (q (w 0x3a42e28f3a81d3 0xd9c08383f700d6 0x7405e80e5021a 0x24405386e100ae) (w 0x5a05ec011018a 0x28c00a8d170b8a 0x29c02b80bd13a6 0x44062839f0122)) (q (w 0x244062801100c6 0x23f4063811c8023 0xd9c04886e112a6 0x6a00bcab111ca) (w 0x17a404886e10782 0x55c47281bf10f6 0x5c04884ff0b8a 0x444b588e506ce)))))) (q (q (q (q (q (w 0x460538057003a 0x237c24581a111b5 0x16fc3f080910dc2 0x17ec49d40178b7a) (w 0x18e1b383f700d6 0x53418c81af0b9d 0x29043a187310f6a 0x2efc53f80130f4a)) (q (w 0xf0a009c3670692 0x24dc44d801300c6 0x37c3f080c10ae6 0x16fc59f80170b7a) (w 0x24405386e10022 0x16f427f801d00ae 0x4e06680118022 0x4f419f82f50d1d))) (q (q (w 0x11c3d280710ec6 0xffc24e8493016e 0x176403583f7081a 0x28476b8e6512ca) (w 0x4340f98701037e 0x2c4009896b06ce 0x24405386e10022 0x44065801d00ae)) (q (w 0x2840448ffc802f 0x15c00b85bf1ade 0x4c558801103e6 0x20ac01284f08023) (w 0x1d0c0e9899102e2 0x40c3308c4b0f4a 0x207c04888331086 0x4e008801d0612)))) (q (q (q (w 0x131c2cf8d0f0645 0x1064255851d0b9e 0x2e6c4d08a3b0f6a 0x60439e8739147e) (w 0x1a6c0da40179322 0xec417a82c5067e 0x2f3c1708171075e 0x5c41580eb1052)) (q (w 0x20cc42188390026 0xc2440f882d0122 0x4e008801d106a 0x33ec26f88271c69) (w 0x20ac0c08ba90b36 0x4441984cd003a 0xa7464e40478122 0x9418583f506fe))) (q (q (w 0xd541a980470daa 0x2084082870106b2 0x4a40488b3f0022 0x444168843003a) (w 0x3df416d801a808f 0x20e4380870d076e 0x15e186882b1046 0x12c41282750ac9)) (q (w 0xd4c187805709c2 0xd641b7836b06aa 0x41442188230e02 0x208408b8111167e) (w 0x3e404880111066 0x20b4421801d008e 0x9342e380130022 0x20844168091106e))))) (q (q (q (q (w 0x972009c011106a 0x12e00880478b7a 0xce40eb84850ba5 0xa1c28e4037806e) (w 0x15e4d087151476 0x20f2009c04b0025 0x35441e404b8cb6 0x18e2e288310cb6)) (q (w 0x16fc65385d90095 0x4c03185c51062 0xad439d40138022 0x2cfc4eb80170f5e) (w 0x16f42e288351042 0x20cc00e90471062 0x20dc0ef88291086 0x24400980151056))) (q (q (w 0x17147a540178022 0x5c0f990471062 0x441f180110026 0x161c5698fee8023) (w 0x2443808cfd0d62 0x2fec1ce40138022 0x1a94342837b1cde 0x5e00880910e02)) (q (w 0x1ae00886311355 0x3eac5c986530735 0x57c4b48cc480e3 0x861d780910042) (w 0x17b43c983031879 0x24438082770f8e 0x22d476d8e6c8113 0x2443808fab087a)))) (q (q (q (w 0x1c040e540a18022 0x3f43e340a38122 0x29e00880910e02 0x148c006813f0d81) (w 0x29a05bc0910e02 0x171c01180b706f6 0x29e00881d10122 0xa5c00d8e3512e5)) (q (w 0x440538385104e 0x23ec7988b84814f 0x2f6647853a816f 0x30630b88b512b6) (w 0x2de50c80b711f9 0x4400e8e130182 0x200c0488a770216 0x29c12c825f0e02))) (q (q (w 0x204430b87728183 0x384c63880b712b6 0x4400e8ed10036 0xd640488a770216) (w 0x1a042c28b9e816f 0x31450c8e78818b 0x4400e80c1016e 0x29c0488a770216)) (q (w 0x28c0358498814f 0x4403b80910e02 0x5fc140406b814e 0x1d0c398836116ea) (w 0x23cc44888ff0efa 0x198450c87a511b2 0x1ddc14040a78216 0x28ac0be872f0e82))))))) (q (q (q (q (q (q (w 0xbe47738bb90ec2 0x244447188fb06c2 0x42c05388a312aa 0xf742628bbc814f) (w 0x246c5c983610402 0x1ecc00d8e1311da 0x29c2f6810b0e02 0x4400e8a7700d6)) (q (w 0x2de0e880910b8e 0xcfa060c0cf1225 0x1bbc17a86e306c2 0x147426282010bfe) (w 0x7438087151476 0xa02062c0110bda 0x23ec7ff83a3003e 0x134451895511c6))) (q (q (w 0x7e08581d716ea 0x7c4c885c911b1 0x3143bc873d03ae 0x42c0e880b70182) (w 0x24453b806b014e 0x1c424c401f803a 0x4403b83970e02 0xf840e880910b8e)) (q (w 0x7c1cb87010932 0x29dc03580a700ee 0x7e008801d0122 0xc041fa89971b89) (w 0x136008802306f6 0xa5c006813f0829 0x440118091009a 0x9947bb8fac801b)))) (q (q (q (w 0x136249848f0c12 0x1c040068fab0c2e 0x440e880910b8e 0x1ae5d7851a801b) (w 0x44053c01b12e6 0x74404885c708fe 0x3600f800d0d02 0x2de5c986b31169)) (q (w 0x124c4778633178d 0x2441df860f016e 0x44380861704b6 0x3bec0338810816f) (w 0x22ac16c82cf05be 0x1b8c05b8267010e 0x1c0430b82391e3a 0x1b8400f8011003a))) (q (q (w 0x74404885c7001a 0x8e4132825b0036 0x21e006801104b6 0x19c25589f70139) (w 0x6dc4bb81b9170a 0x6c30b80870802 0x30dc3708011003a 0x74404885c7001a)) (q (w 0x19c34080a680cf 0x2442e3847f0022 0xaec3f1406783a2 0x21e12f801117d2) (w 0x21c4b986811ba5 0x3400f80670036 0x140c4f386ec801b 0x2dd40b880b915a6))))) (q (q (q (q (w 0x131428e87a50e86 0x7438085ed0e32 0x24461b86e10022 0x256c148886080cf) (w 0x126446985a51562 0x2fc05180230bb2 0x171c03b801d0e02 0x6c70981d10122)) (q (w 0xe5c03840238022 0x1c0401180670932 0x440068077003e 0x8e0e880910b8e) (w 0x13143bc85c91779 0x5c38c80c511d6 0x252c0858011003a 0x5e048801b0cba))) (q (q (w 0x126c24b81410065 0x18f439280a90092 0x1914152807f1b92 0xc2442f80170932) (w 0x259448c89590216 0x6c4b9865d1296 0x24438085c70046 0x1dc00f81d1003a)) (q (w 0x3c72006c011001a 0x443808617017a 0x185c7878cf904b6 0x4400685bd0036) (w 0xd64638880c802f 0x4430b80a10ee6 0x31c4620880c803f 0x100413888df06c2)))) (q (q (q (w 0x3c3c00b801f803e 0x42c00d8a8d0cbe 0x16f4008809114ee 0x42c00f4017801a) (w 0x2a3432f8f0f1262 0x24400b80130036 0x4e00685bd0022 0x443408ccb0a35)) (q (w 0x2a541f6848b13f2 0x16f40098ac10122 0x70c0084017801a 0x5c00985bd13f2) (w 0x354710400d801a 0x3a640b0851a8027 0x44709888300a2 0x11fc036887b10ce))) (q (q (w 0x378400e809110ee 0x17bc06a8011052e 0xcfc13e8340802f 0x1d8c1e483cd1dce) (w 0x2f546cf87a50efa 0x5c4368b3f06c2 0x1b443d84cd1836 0x21f443388710026)) (q (w 0x7404880d510ee 0x329a009c00d0022 0x3454089f90b7e 0x38b200bc0130d02) (w 0x3400980170b8a 0x29dc18680208027 0x4403b80910dc2 0x247413d84dc802f)))))) (q (q (q (q (q (w 0x1dc04486171f56 0x7e00887e10b7e 0x15ac1e682d91551 0x80406285030ef2) (w 0x3c74376810d06c2 0x1ecc4c68d17182a 0x5c04887010bda 0x443f085bf00ee)) (q (w 0x5e0068013003e 0x5c40083970141 0x1f842df8077003e 0x3cec009800d0022) (w 0xf3416c8692802f 0x173c1ac87bf0efa 0x18c426e859b1fde 0x4400e80910e02))) (q (q (w 0x3854008401f90f6 0x17144388013003e 0x361d9800d002e 0x4e4368a1911b1) (w 0x3400bc6df0021 0x7e67c8010801b 0x7c59f906b0f41 0x24441980630022)) (q (w 0x185c00e800d106a 0x1f5c5de401f8022 0xa5c0db8b3f0ff2 0x2444198011003a) (w 0x8600680631042 0x846c7804d1f55 0x3400887010c2e 0x20d42e384cd003e)))) (q (q (q (w 0x24441983d3106e 0x2cfa00fc00d00c6 0x4404881051856 0x7c00680468043) (w 0x17fa00fc00d0aca 0x194c3438503068a 0xe5c249839b0c1e 0x1c046c780711f56)) (q (w 0x8e0088617001a 0x1e422e83ff0945 0x2ef4004856b0736 0x8042628cc50a06) (w 0x23540108b931cde 0x6fc01185ed0f66 0x20cc00e87011042 0x1dc00683d30122))) (q (q (w 0x760088617003e 0x7c010c7b307b1 0x171400688310022 0x760068565003a) (w 0x16f441880210021 0x12c006801f003a 0x3400e85bd1062 0x269c4a9400d802e)) (q (w 0x15ec052808c8023 0x640bc817d079a 0x3cb45dc87790f72 0x25044628f6d00ae) (w 0x1b8408c80371136 0x7f42bd401785f2 0x1de42a440198672 0x28ec02b80d2803b))))) (q (q (q (q (w 0x8651d8bc9003f 0x844af801d1221 0x7629581191432 0x184c36c89b70679) (w 0x3601c800c8047 0x2862019c1190165 0x20c48440378232 0x3b44eb40398232)) (q (w 0x1260dd8c1e808f 0xbca025c00d0d05 0x307c1fc86c504b6 0x1363208f250a1e) (w 0x29da031c00d18b1 0x237a033c1190656 0x1b648689410a92 0x326c64783a70649))) (q (q (w 0x32040284071828a 0x224447e8d5d00ef 0x29dc320862b0bde 0x60464087f280ff) (w 0x14444cc85b88107 0x13460f86fd0ff6 0xb4c04089f50772 0x19040418079059e)) (q (w 0x20e00681810036 0x3403c8de90139 0x28ec812849e810f 0x2e7439e843f0956) (w 0x13340c089e31a3e 0x343814089801a 0x3ee401e8a76811b 0xa1446f88c505f2)))) (q (q (q (w 0x24682381d111ee 0x4643bc8d5d003d 0x23cc48488d90a92 0x152c00e401f94ee) (w 0x20c46d8913123e 0x29dc00f84cd00e2 0x7e031809100e2 0x42425a81431055)) (q (w 0x111c2a08d6716da 0x242436381450812 0x2cc41e6408391b2 0x12fc3bc84ab0c26) (w 0x23f46ae805700c2 0x133453b81191212 0x236456b808314ee 0x994031809111e6))) (q (q (w 0x186c0164057803e 0xb613286c71a56 0x276417c811905dd 0x25ac48f88f1130a) (w 0x2f42030c4cd0302 0x29342a582f906c6 0x3474584a68107 0x3a0c1db8250813b)) (q (w 0x1df427082e3056e 0x15ec40287bf00f6 0x1e404e84ab097a 0x223408881170112) (w 0xdc50c88e511ce 0x13340c081d10106 0x244c2a5803680f7 0x29dc030807b11b6))))))))) (q (q (q (q (q (q (q (q (w 0x24400f8057005a 0x34022401f80c6 0x3400f8044805b 0x742208a76803f) (w 0x23ec823893300e2 0x7600f806311c6 0x34ac2a082670045 0xa0a011c1451852)) (q (w 0x1104127857b0842 0x257c1b188a312a6 0x1f9c10a83cd076e 0x1d845158a0f0eee) (w 0x9940118a771842 0x411c49985ef003a 0xbe4488895f06c6 0x7c47d806311c6))) (q (q (w 0x388a00ec00d008a 0x326c558401f83a2 0x7410381d100ea 0x326c32c804280af) (w 0x15c00d80751226 0x357200ec01d03a2 0x2e72021c541028a 0x51453b405780f2)) (q (w 0x15a030c5410a96 0x15e0a280c30a82 0x3ee439d86d104d5 0x215203dc03713ae) (w 0x197c2cd8935143e 0x3cc66384ab1936 0x190457c82d90036 0x20e145801d0b5e)))) (q (q (q (w 0x19047c281471935 0x20e0168083003a 0x2d2048c00d02a1 0x17a050c513028e) (w 0x24405040a3828e 0x20c00e809188a2 0x5c408f8b9a8107 0x29dc2a5811917f2)) (q (w 0x2a2c0b488db007a 0x2434489891f003a 0x225a052c00d0106 0x401c0f1853909c6) (w 0x29e00686c70286 0x29dc2a581190031 0x5a446d80dd014e 0x29422684571516))) (q (q (w 0x244c48f801d03a2 0x15a00cc083121a 0x158423384ab02e2 0x11440a284091442) (w 0x2e6c5ef8bbe80af 0x152c08c8bf902e2 0x236c06e805714ee 0x244c48f81d100c6)) (q (w 0x7400c84510106 0x74407b4019801a 0x12ec24f40578032 0x2aa041c00d07fe) (w 0x17c350802f0076 0x1144041828f137a 0x1c0f9801d00ae 0x646e781f91ade))))) (q (q (q (q (w 0x7200cc00d03a2 0x5a00cc0190356 0x30541208f0f062a 0x51a01dc1d114ee) (w 0x9947ae803b196e 0x2994031801d0032 0x2df201dc01d03a2 0x32dc00685af0592)) (q (w 0x152c00b405784ca 0x305402b81d114ee 0x9047ae8f0f00c6 0xec00c801d1eca) (w 0x345c00c81d10cda 0xd8c01140178032 0xb7200ec1450dc6 0x6425940238032))) (q (q (w 0x18c1b18c928077 0x2b202bc0190046 0x259c476854b0232 0x7453b80571c26) (w 0x5c01180630076 0x146200bc01904ca 0x2c8c37b83bd06ca 0x1ce420c87690f6a)) (q (w 0x1f145df8b9b0e76 0x4642a581731f6a 0x5c00c87808047 0x221200bc00d008a) (w 0xee00b80198d02 0xee01d80171cbd 0x110a02bc6cb0275 0x1a241cd807d07fa)))) (q (q (q (w 0x252203ec00d0bb6 0xf6c09e4083885a 0x1040d383fd04aa 0x10600685cd00fa) (w 0x1f6320808313ed 0x343208c671291 0x29600683b48107 0x15ec2cd84ab0169)) (q (w 0x399448140a78dee 0x1bda055c0170153 0x2ce39c87b51902 0x276205ac03b0655) (w 0x25644b28ad10166 0x1974381864111d6 0x2ac025801b12e6 0x235c00680170076))) (q (q (w 0x5c79d40ab802e 0x144c61882fa8167 0x114405286410142 0x176c02d40a5801a) (w 0x2ac00b80b3014a 0x5c45fc405b8076 0x1b4a055c00d03a6 0x10642f986f704a6)) (q (w 0x2e6c4d087b506ba 0x1cf439c814b177e 0x29dc4eb854b0232 0xec34188db016a) (w 0x246448f88f3122a 0x16c1538911002e 0x2ce02d8913001a 0x34d43838031112d)))))) (q (q (q (q (q (w 0x14c422880530a86 0x38fc1cd800d0056 0xec560802b03a2 0xae059801700b6) (w 0x16c01580171ca1 0x5c0e880588057 0x3466d40178056 0xc65028a768057)) (q (w 0x2eea01dc50b09a9 0xaec2874059801a 0x148a02dcaff1c6a 0x26d405540b384e6) (w 0x2d60ef8c928157 0x1e4420b84c51a81 0x142c426842b1c8a 0x754602811702e2))) (q (q (w 0x1ed43a18a4103ae 0x2d422880a70f7e 0x223453b847f0bde 0x340ef8a4d11e2) (w 0x6940738350816f 0x14c42be840d0412 0x1e405a845115ee 0x14c0e881df016e)) (q (w 0x384c00040b5801a 0x5c42628e44816f 0xb442ea83a90cfe 0x2dc05cc01b065e) (w 0x1da43ec87150066 0x29dc606873b0e7a 0x321a05ec0b505f2 0x12ac0b8805f0b36)))) (q (q (q (w 0x2bdc71f8531081a 0x2f403c80b708a2 0x17e53b80b50232 0x2ac205ac1df11c9) (w 0x2e401940b780be 0x1cf43b487d90e2a 0x2e617c8c0d0e76 0x2bdc2be840d0145)) (q (w 0x2dc22880b900f2 0x17e53b805f016a 0xb2051c00112cd 0x152c055405f80be) (w 0x23f4053c451014e 0x77c46c81190966 0x281402f890914ee 0xec1d4405f801a))) (q (q (w 0xb44134841908ca 0xcc28f85d30dee 0x1da438a8a3b0f6a 0x1cec39e87390992) (w 0xbe408c8c0d177a 0x1e8c16540338a96 0xd0c14787610e82 0x21416a82f11f0e)) (q (w 0xbe42a588550066 0x237c4a080230232 0x77c32f89371136 0x17c00d800d03a2) (w 0x7f42e9402394ee 0x23646ae83390232 0x17c0ef802311ee 0x281402f84ff14ee))))) (q (q (q (q (w 0x1342011c00d005a 0xe6c25a84bd14f6 0x166c426809d0456 0x2cfc5d4838100f2) (w 0x1ffc00984cd0112 0x77c46c8a4d11c6 0x8f2009ca7703a2 0x12f43d184a707ee)) (q (w 0x2041a188110ec2 0x257c019807905aa 0x74401b88a312aa 0xce00682f90232) (w 0x11042668cc11da9 0x6c70980010066 0x8c009811903be 0x326c259400194ee))) (q (q (w 0x23ec02187a10b36 0x29dc00981190002 0x34022803d0046 0x29ec07184688003) (w 0x8a4418822b1ce2 0x237c01181d1050a 0x197c47b894103be 0x1e52009c0010036)) (q (w 0x197c14288f70876 0x1f74580403383a2 0x1904653804f0baa 0x24dc787801310aa) (w 0xa1449989411136 0xcc08a810f03a2 0x237c01188f705f2 0x40ef801b0cbe)))) (q (q (q (w 0x4e16983a88003 0x600680010089 0xbc433d83351535 0x175437c850f0d36) (w 0x6c08c8641110a 0x405a82f91562 0x1c453b40338046 0x23f40008ab10066)) (q (w 0xce00680450002 0x60417c807b0071 0x77c47289530062 0x3401980010046) (w 0x336c016800111fa 0x1a45584001801a 0x404880239c26 0x3ec0f981c88063))) (q (q (w 0x1da400981d88067 0x4e3b0875d0e82 0x4c773835907a1 0x4f401981710027) (w 0x21547c3828f025a 0x20c402e81fb05e2 0x7cc01880d9126a 0xbe4003841b0232)) (q (w 0x6c32f81df0162 0xc600680010046 0x4438b8f930399 0xce0f981d10302) (w 0x106c08c81f30025 0x77c05882f9000e 0x36cc32280330027 0x8c00d81b705e2))))))) (q (q (q (q (q (q (w 0xfa019c0310002 0x3c00880131ce2 0x40e88ed70742 0x4a007c0310036) (w 0x3c1788033050a 0x74400d865f0062 0x1c7c47b400f8002 0x6c17880230cbe)) (q (w 0x3c47e8205100e 0x600680450002 0x16a007ce130145 0x400780118d02) (w 0x14f424a807c8027 0xc600685cd0082 0x2602019c0130655 0x11a01bc0a70dbe))) (q (q (w 0x256436f89811982 0x19740198a77006e 0x400980671fca 0x6c2b3801b001e) (w 0x42f4800103be 0x3f92019c0230027 0xcc00d805d01b6 0x42f480130002)) (q (w 0x4c00080a88027 0x4e18e8c1e8003 0x30c45b4403380b6 0xde28980a10c82) (w 0x1a0201cc6df1109 0x1c0c019803903ee 0xe201dc00f001a 0x2d0c60f40418d02)))) (q (q (q (w 0x2ec3af80391d7a 0x10600780410073 0x10e00680330e05 0x1144fc40478082) (w 0x10401d8047001a 0x5ac63a856e8083 0x77c53d86410086 0xec0208c150082)) (q (w 0x175438e403b83be 0x173c02d869b0f6a 0x326c2a58c1f0b36 0x396450282f914ee) (w 0x21bc05d8fbd1c5a 0x4a020c00d0002 0x34381805b0d02 0x1bf46a8853a8027))) (q (q (w 0x1c0c02d85fd006e 0x884021c00d0c82 0x11e02080130076 0x3fc3da82f90e39) (w 0x307c2cd869b1096 0x1b7c02d85d51936 0x11401d8227044a 0x3402380410026)) (q (w 0x342534041801e 0x11e00684a8808b 0x7aa027c00d03e1 0x340f6405d801a) (w 0x19e006811a80bf 0x3a92034c00d1569 0x34743407b801a 0x2760068f268113))))) (q (q (q (q (w 0xe0a050c00d1331 0x3474940a7801a 0x2ae00685928153 0x297205ac00d1b0d) (w 0x3427b40b7801a 0x19600680648173 0x35a205ec00d0225 0x3417b40bf801a)) (q (w 0x316006858e8183 0x2b22063c00d127d 0x340d340cb801a 0x2ac402184fe801b) (w 0x10443d82210bd2 0x106a020c0010076 0x26403d4043800e 0x234323803280f7))) (q (q (w 0x1b7c020800703be 0x3843774033801e 0x7cc01c40998c3a 0x8c019802d0082) (w 0x19242ec40338082 0xdc54c40398baa 0xcc0ef88ed0036 0xf453986e08083)) (q (w 0x19743d388eb005a 0x2340ef85a70f6a 0x238c2d081770036 0x213447288d90082) (w 0x20a411388050442 0x4436803b044a 0x670981df0066 0xce00080171c59)))) (q (q (q (w 0xee2a58d9b0af5 0x10600d80010e95 0x20c17a88810735 0xc4082802f067e) (w 0x3412a80a50b9a 0x1b8401d8332801b 0x190400c8337001a 0x1ddc51583630036)) (q (w 0x1042a4877b141e 0x6c331801b1fca 0x25c03e8044801b 0x19740494019897a) (w 0x6c01980010032 0x3600d8fe5001a 0x32017c47f00d5 0xea006c011018e))) (q (q (w 0x1904008c5491422 0xce01e86e08063 0x1d464d40318062 0xc619b8030807b) (w 0x2444020ccc100a1 0x22542f7862b006e 0x1b8400680610002 0x244c32f8a8b00e2)) (q (w 0x3448f801b066e 0x1fc47d406b8002 0x1d647b8071006e 0x1ddc3fb8b190cf5) (w 0x266a03ec2f90a92 0x19243ee87ad009a 0xdc370895f099a 0x175403e894100e2)))))) (q (q (q (q (q (w 0x197c03a806b00b6 0xcdc00680010036 0x25406888fc80d7 0x13413040758002) (w 0xbe40f082d10752 0x197c49a803712a6 0xe43ef871b131e 0x34449a803712a6)) (q (w 0x16c2ea865f007a 0x1ac03a80430036 0xe619b800d0002 0x32021c2231b69) (w 0x1bc201cc039005a 0x1ae35d82a10132 0x36006802b0071 0x22d4562838d0801))) (q (q (w 0x3c427540398542 0x16cc05581c90a12 0x1f606b8de680eb 0x1fe000800d0f01) (w 0x34000801710d5 0x8740c580748107 0x434028883f12b6 0x2b4037801d0dc2)) (q (w 0xb4458833704ca 0x173a00ec98515be 0x1f943bd8a0f00de 0x2614030801d10c2) (w 0x2abc32f890515be 0x25cc32c8f0f0cba 0x6c03f800d0002 0x7600680230106)))) (q (q (q (w 0xa3403582370469 0x8e414c864d17fe 0x1ae30b82bd09ce 0x1aa03ac00d1cbd) (w 0x74006833704ca 0x146a006c075005a 0x1b8c594401d8172 0x2604053896480eb)) (q (w 0x6c009897280ff 0x34031886c8027 0x5e00080170026 0x238a041c0910025) (w 0x51453b80830082 0x18ac2f7847f0dc6 0x23c40098061111a 0x176402d4041801a))) (q (q (w 0x3447280130082 0x324a020c01300c6 0x4a020c041001a 0x106020805b80c6) (w 0x83c07a81250405 0x100c2da406183e6 0x7cc65180610112 0x4c00b80410162)) (q (w 0x1d2000c00d0002 0x6006800108fe 0x200bc47f0039 0x3454c400180b6) (w 0x29c45440018002 0x18c000801a801b 0x4e1cf80018026 0x76000832b0029))))) (q (q (q (q (w 0x2020c3050001 0x67c000405b8c0e 0x1d60cd800080c3 0x2041c1890001) (w 0xebc0004089832e 0x24e69e80008123 0x204ac3b10001 0x4c6fb40999a52)) (q (w 0x29e61f8000814b 0x2055c74d0001 0x4c3a340ad875a 0x2c605a80008027) (w 0x205acda10001 0x31a400040b9955a 0x33e6e98000819b 0x2012c0250001))) (q (q (w 0x2fc0004015802a 0x3462d18000817f 0x2069c26f0001 0x395400040c5818a) (w 0x3600687c08003 0x2442052c0d10149 0xaba068c8db10d2 0x11f4189850f0012)) (q (w 0x2604a80911036 0x6c4b986410475 0x6c0178fe481ab 0x1a0400d80d512e6) (w 0x2441968c1e805f 0xbe00d8973005e 0x30405380bd08bd 0x4f41cd86471862)))) (q (q (q (w 0x1164288851b04aa 0x1be4046858d08da 0x190400089fd0dfa 0x197c000c6810036) (w 0xbe72f802f0036 0x2b7c370815b12cd 0x21c48d806b0812 0x196416a82cf1e1e)) (q (w 0x314132802f0036 0xa46c84087805e 0x20fc37080c31852 0x2b7c1ef81090232) (w 0x31432c8f0f1236 0xbc00d808700d6 0x3eec00d8fb704ca 0xec43d40298036))) (q (q (w 0x314438807110ee 0x1dec5078e210c82 0x38547de8b0b0a92 0xa406288710176) (w 0x1ddc0364087805e 0x1b60eb865f0e72 0x31403681190065 0xa4043802f0036)) (q (w 0x136c34d89a48067 0x23147c28641183e 0x22c6ec80851282 0xbc062801b0066) (w 0xac0148641010e 0xac0174033805e 0xbc038802880db 0x1f442840858066)))))))) (q (q (q (q (q (w 0x202406881b71f0a 0x2ef401080810e7a 0xdc48884cd1bde 0x31400d80bb0c82) (w 0x1b4019802f0052 0x21c04286e10232 0x5d44c38c428043 0x257c02684cd10ca)) (q (w 0x303439c87770a92 0x307a03ec119018a 0x3e14751813d0d6a 0x190440e80a1036e) (w 0xd8c51885488117 0x1e404082d50116 0x8405d803700fa 0x1b404286e10232))) (q (q (w 0xa400d80870066 0xce6588021805e 0x22344728a4d00ed 0x190401b88e30dc2) (w 0x1b4014862b0bde 0xbc019814508fe 0x18c010c0210dc6 0xbe02c80208053)) (q (w 0x2e2019c0291e75 0x1b2c046406d88aa 0xa403f40778042 0x9400d865d005e) (w 0x86019802100ee 0xe82014c06312e5 0xfa017c1f3194a 0xbc4f283d703ce)))) (q (q (q (w 0x84546802f83e6 0xf1432f801e8067 0x7e010801b0066 0x19423c809304ad) (w 0x2f1c7d580390802 0xce25e809d1fe2 0x8e019804d0045 0x7c6e781f91ade)) (q (w 0x6c04f802103e6 0x7e010802f0042 0x35bc00d80231c49 0x840f98dcf03f2) (w 0x7c00d83c7003e 0x7e0108007002a 0x1ca010c2470129 0x10c02f4023881e))) (q (q (w 0xaba017c08f009e 0x24404a831304be 0xbc05880208067 0x1c05f820f01ea) (w 0x7cc02e805f004e 0x16d40064007803e 0x860668020801b 0x13c4fe849101e5)) (q (w 0x1c409885dd0032 0x18c03d402f811a 0x16409c812f001a 0x1b1c011400d803e) (w 0x8e09b808900c2 0x103425a845d008d 0x15c4018403980d2 0x3c3c015894111be))))) (q (w 0x18c00d865f1fca 0x197c5458fe5126a 0x2bc01740318036 0xbe018801f0042) (w 0xbc1328d9112e5 0x17c0310036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8671005642623745417294),(3,864791194348970017),(4,869294795721490547),(5,8338694013526981263466),(6,8670902060381803430003),(7,1917121),(8,4787230534853843452322491547443232),(9,30225396227354094496661532),(10,1753281),(11,136904969994447),(12,9150643532930099699857),(13,46),(14,1581170),(15,1294451),(16,129202952224902),(17,8523364123395274891379),(18,117661637206151),(20,15704973359),(21,2040039),(22,1892466),(23,64986847173750426178576416),(24,13825998880),(25,8633895966300445950067),(26,93696215596118192817561625),(27,15772377295),(28,70730683825116388283990151),(29,871581118744813939484975890464),(30,15771877409),(32,12148170899),(34,114363102445710),(36,15772065906),(37,1499250),(38,9150643533478848864371),(40,156547503123621811077211596800599508926496),(41,14698537099),(42,87421443252359),(43,968387731620216967),(45,98415552807026),(46,87971601793174),(47,87971601793166),(48,14698143899),(51,824246703410593939),(52,1040445877024571527),(53,136904701657270),(54,129207784562827),(55,579392512302747955108801609783),(58,10671579275),(65,10671595675),(68,10671579283),(70,246),(72,1458330),(76,14698234015),(81,15705055338),(82,864778550032515105),(84,824246703410593945),(85,135255098302578),(86,1458346),(87,2040023),(89,1040430481513177223),(90,100615649837190),(91,87421711753363),(93,1417271),(94,114363102060679),(95,10738720925),(98,1892545),(99,2039922),(100,126453501255696),(101,968387732895285383),(103,15772434605),(105,113810192195723),(122,105563586494497),(128,968387730009702535),(145,1040455770884685938),(149,1058472920656494706),(213,129208120205426),(239,1581239),(263,105563586428961),(285,136355281010803),(287,7084207329024163233825),(290,74962477438437426713411718),(291,94018043199622),(292,98416089710726),(293,124804368777350),(306,15705333875),(333,8671010155020405497970),(343,128654404575370),(370,932332544376094859),(393,819754100241612915),(405,1761394),(422,98968060395688),(423,135805458309325),(461,14228791503),(538,313095504809186275352175777794765800718471),(582,14295474290),(621,15772295368),(656,1058470171474780360),(674,36573585072016539659739153),(676,11806974619611361108000),(682,129757003456668),(704,968361891486376071),(715,74960116241692341310070841),(748,129208120270962),(786,927847086823956513),(796,16577781874),(803,9150697576126098096243),(817,136354877866031),(839,1108009767442727026),(878,16712040562),(880,14362787926),(933,126456722620463),(999,1108012517094400166),(1109,2398324453952576544793),(1113,932332544376094855),(1209,15705358383),(1233,71334297747781722267123744),(1287,3514721),(1300,29319845722916825407553568),(1301,3383607),(1318,1117010367546597430),(1367,15704260655),(1391,9150639008432972570679),(1413,9150449851754554531870),(1439,963870386419859479),(1510,113812943659143),(1511,1116998272919207993),(1551,1999083),(1592,2398328957001978265617),(1613,1925340),(1616,968380033428299918),(1718,19647073926779507122053142),(1719,105563720712225),(1725,9076838540037124964486),(1742,15772287152),(1753,129756265054353),(1756,1035927976296177703),(1760,105563317993505),(1828,136353804386393),(1839,1917158),(1890,9150548930945954291766),(1916,9150620988537844391975),(1919,11437373169657520111647),(1927,15705161775),(1945,136355214311624),(1947,9150643532931039707292),(1949,1884366),(2027,15772287145),(2034,15436726319),(2065,584370265803965312125733634080),(2067,106394622747093496196890656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568399 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x326c2dc8511183d 0x134018808d069e 0x5c323403f8056 0xdc01f8043811a) (w 0xaba01fc02f0062 0x256c04c80530176 0x26142a5806f00a2 0x23b4458806b15be)) (q (w 0xfc1328973155e 0x197400f802f0dc2 0xc400d865f0cb2 0x3417280b4805f) (w 0xa40178031003e 0xca006c01b005e 0x40401280bd09b6 0xc0028bcd1166))) (q (q (w 0xe018801f001a 0x1d412582470015 0x136a002c01f0112 0x1404d8069179a) (w 0xc00d86590062 0x15c000400b803e 0x10a000c01f0136 0x140058001004a)) (q (w 0x6c32c865f0006 0xe44b940018062 0x184002809b0002 0x1964018800300ea) (w 0x1c000c01f0036 0x9140478dc08007 0xc36480670152 0x17402f80270056)))) (q (q (q (w 0x3f9400f800103e6 0x20c31240038036 0x400f801b0006 0x370405b823e8007) (w 0x17c0138097041e 0x160f980d300ba 0x83c07a80550149 0x400180050106)) (q (w 0x3cec0628001803e 0x92412380ac8007 0x1e1138580800b 0x77c04880410011) (w 0xc08080010042 0x19640514009803e 0x2400780008017 0x22403a80048013))) (q (q (w 0x18d411d4005803e 0x10d412d8313015a 0x1c65080cb008a 0x26c01181370816) (w 0x40ef80af000a 0x7c00480890006 0x54000801b0016 0xe19580018002)) (q (w 0x3f9400081ab0255 0x401640058036 0x6c0028f0e800f 0x2600080c6800b) (w 0x35ea005c0bf01e9 0x14841ff87cf0166 0x1764091868f019e 0x36000804b0c72))))) (q (q (q (q (w 0x16c1a6840d0535 0x34055806d019e 0x3600086390bb2 0xb644788ef91155) (w 0x3e3208d9d1346 0x21b443d8011110d 0x12f406440158c82 0x408c3fc400f801e)) (q (w 0x54638800f1086 0x1b843208e490e96 0xc00b8bcf167e 0x14025801b001a) (w 0x35bc0038e5f0002 0x6c003874a801f 0x207416f8d6c802f 0xd4813401f9df2))) (q (q (w 0x1dec2558a2b141e 0x7c2a489a30eee 0x7e3708641021a 0x7c4218011106d) (w 0x6432086e11c92 0x2f3c007801b0656 0x402580070012 0x2392008c005002e)) (q (w 0x20144d184ab0a8a 0xcac76280190c82 0x6c008882911e2 0x1c0048bcf001e) (w 0x5c00080050096 0x26003801b12e6 0x240f9800b001d 0x2e000801c8013)))) (q (q (q (w 0xdc00240098012 0x190400086dc801f 0x4006812a8023 0x6c007874b001b) (w 0x660068f3a802f 0x283c77f803b1b71 0x15243bb877b1456 0x4a00ec64106c6)) (q (w 0xdbc1b585970562 0x166c4d18fd71452 0x12424686fd0736 0x443208001109a) (w 0x3cca009c8e7111a 0x190400981ad0aaa 0xc52688e5001a 0x36cc40240138022))) (q (q (w 0x7400982d905be 0x6400186e10cc6 0x34320801b002e 0x1b82006c011001e) (w 0x21c458580150006 0x40258011001a 0xe0038e5f007a 0x26004821d017d)) (q (w 0x2401b8f371935 0x140008007018e 0x1c00d89730006 0x16) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h87 h94 h95 h97 h112 h120 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z784,Z1779,Z2624⟩,⟨⟨Z308,Z3975,Z308,Z308⟩,(R u18 Z982 18),(R u55 Z1961 55),Z2940⟩,⟨⟨(R Z509 u66 66),Z4058,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1262,(R u34 Z2137 34),(R u127 Z3258 127)⟩,⟨⟨Z634,Z4156,Z634,Z634⟩,Z1427,(R (R Z2302 u47 47) u61 61),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,Z806,(R u34 Z1811 34),(R u120 Z2690 120)⟩,⟨⟨(R Z352 u87 87),Z3996,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1038,Z2006,(R Z2990 u62 62)⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨Z663,Z1452,Z2333,Z3719⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,(R u18 (R u1 Z838 1) 18),Z1860,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z403,(R Z4019 u87 87),Z403,Z403⟩,(R u82 Z1115 82),(R u120 Z2056 120),(R u127 Z3055 127)⟩,⟨⟨Z561,Z4112,Z561,Z561⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3465⟩,⟨Z706,Z1514,(R u127 Z2425 127),Z3765⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3956,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z912 82),(R u34 Z1906 34),(R (R u55 Z2829 55) u56 56)⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,Z2102,Z3105⟩,⟨⟨Z605,(R Z4133 u112 112),Z605,Z605⟩,Z1400,Z2258,Z3578⟩,⟨Z759,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,Z788,Z1789,(R Z2641 u119 119)⟩,⟨⟨Z317,(R Z3981 u87 87),Z317,Z317⟩,(R u18 Z986 18),(R u55 Z1974 55),Z2947⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,Z1271,(R u98 Z2152 98),Z3319⟩,⟨Z647,Z1432,Z2307,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,(R u98 Z1826 98),Z2697⟩,⟨⟨Z374,(R Z4000 u112 112),Z374,Z374⟩,Z1069,(R Z2010 u119 119),Z2995⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R u82 Z1316 82),Z2201,Z3417⟩,⟨Z669,(R (R Z1473 u31 31) u61 61),(R Z2355 u62 62),Z3735⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3942,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 (R u65 Z864 65) 82),Z1881,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z408 1),(R Z4024 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1133 55),Z2067,(R u127 Z3062 127)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1371,Z2228,Z3493⟩,⟨(R Z720 u94 94),(R (R Z1629 u31 31) u64 64),Z2453,Z3793⟩⟩,⟨⟨⟨Z275,Z3962,Z275,Z275⟩,Z934,(R u34 Z1923 34),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u120 Z1224 120),(R Z2112 u97 97),Z3117⟩,⟨⟨Z614,(R Z4138 u112 112),Z614,Z614⟩,Z1406,(R Z2270 u112 112),Z3591⟩,⟨Z772,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3908,(R u1 Z89 1),(R u1 Z89 1)⟩,Z792,(R Z1794 u97 97),(R Z2646 u119 119)⟩,⟨⟨Z330,Z3985,Z330,Z330⟩,(R u82 Z1000 82),Z1988,(R Z2959 u125 125)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,Z1280,(R u98 Z2160 98),Z3327⟩,⟨Z652,Z1438,(R Z2323 u125 125),Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z825 u112 112),(R u98 Z1836 98),Z2732⟩,⟨⟨Z383,Z4007,Z383,Z383⟩,Z1076,Z2029,(R u126 Z3004 126)⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,(R u82 Z1329 82),Z2212,Z3439⟩,⟨Z681,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2364,Z3745⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R Z900 u2 2) 18),Z1892,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z423 1),(R Z4028 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1142 55),Z2080,Z3087⟩,⟨⟨Z591,Z4122,Z591,Z591⟩,(R Z1389 u95 95),Z2232,Z3540⟩,⟨Z724,(R (R Z1653 u94 94) u95 95),(R (R Z2459 u47 47) u64 64),Z3820⟩⟩,⟨⟨⟨Z288,Z3966,Z288,Z288⟩,Z952,(R u98 Z1938 98),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,(R u120 Z1228 120),Z2117,(R Z3122 u128 128)⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1413,(R Z2275 u112 112),Z3602⟩,⟨(R Z776 u95 95),(R u98 Z1740 98),(R u55 Z2595 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3913,(R u1 Z101 1),(R u1 Z101 1)⟩,Z796,(R u34 Z1800 34),(R u120 Z2679 120)⟩,⟨⟨Z341,Z3991,Z341,Z341⟩,(R u82 Z1011 82),Z1997,(R Z2964 u125 125)⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨Z657,Z1442,(R Z2328 u125 125),Z3703⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3932,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z829 u112 112),(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z399,Z4013,Z399,Z399⟩,(R u18 Z1093 18),(R u120 Z2043 120),(R u127 Z3045 127)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,Z1343,Z2219,Z3460⟩,⟨Z695,Z1503,(R Z2377 u112 112),Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3951,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z906 82),(R Z1900 u97 97),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2094,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,Z1394,Z2242,Z3560⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),Z2525,Z3835⟩⟩,⟨⟨⟨Z300,Z3971,Z300,Z300⟩,(R Z965 u87 87),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,Z1248,(R u34 Z2128 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z630,Z4149,Z630,Z630⟩,Z1423,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z780,Z1763,(R u55 Z2607 55),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3900 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,Z785,Z1780,Z2630⟩,⟨⟨Z309,Z3976,Z309,Z309⟩,(R u18 Z983 18),(R u55 Z1964 55),Z2941⟩,⟨⟨(R Z510 u66 66),Z4059,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1265,(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z643,Z4159,Z643,Z643⟩,Z1428,Z2303,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3920,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,(R u34 Z1812 34),(R u120 Z2691 120)⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,Z1057,(R Z2007 u119 119),(R Z2991 u62 62)⟩,⟨⟨Z543,Z4081,Z543,Z543⟩,(R u18 Z1303 18),Z2197,Z3395⟩,⟨Z664,Z1453,Z2342,Z3722⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,(R u18 (R u1 Z840 1) 18),Z1872,(R u120 Z2782 120)⟩,⟨⟨Z404,(R Z4020 u87 87),Z404,Z404⟩,(R u82 Z1121 82),(R Z2059 u112 112),(R u127 Z3056 127)⟩,⟨⟨Z562,Z4114,Z562,Z562⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3467⟩,⟨Z715,(R Z1525 u62 62),(R u127 Z2427 127),Z3767⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3958,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z914 82),(R u34 Z1910 34),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,Z2103,Z3111⟩,⟨⟨Z606,(R Z4134 u112 112),Z606,Z606⟩,Z1401,Z2259,Z3579⟩,⟨Z761,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,Z789,Z1790,(R Z2642 u119 119)⟩,⟨⟨Z320,(R Z3982 u87 87),Z320,Z320⟩,(R u82 Z997 82),(R u55 Z1977 55),Z2948⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,Z1273,(R u98 Z2154 98),Z3321⟩,⟨Z648,Z1433,Z2309,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,Z815,(R u98 Z1827 98),Z2700⟩,⟨⟨Z377,Z4004,Z377,Z377⟩,(R Z1070 u87 87),Z2011,(R u126 Z2997 126)⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,(R u82 Z1322 82),Z2203,Z3432⟩,⟨Z670,Z1490,(R u126 Z2361 126),Z3737⟩⟩,⟨⟨⟨Z194,(R Z3943 u87 87),Z194,Z194⟩,(R u82 (R u65 Z866 65) 82),Z1882,Z2789⟩,⟨⟨(R u1 Z411 1),(R (R Z4025 u87 87) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1135,Z2070,(R u127 Z3063 127)⟩,⟨⟨Z584,Z4118,Z584,Z584⟩,Z1375,Z2229,Z3495⟩,⟨(R Z721 u94 94),(R (R Z1630 u31 31) u64 64),(R (R Z2456 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨Z277,(R Z3963 u87 87),Z277,Z277⟩,Z935,(R u98 Z1932 98),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,Z1225,(R Z2114 u97 97),(R Z3118 u128 128)⟩,⟨⟨Z615,(R Z4139 u112 112),Z615,Z615⟩,Z1407,(R Z2271 u112 112),Z3593⟩,⟨(R Z773 u95 95),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3909 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z793,(R Z1795 u97 97),Z2647⟩,⟨⟨Z331,Z3986,Z331,Z331⟩,(R u82 Z1007 82),Z1989,(R Z2960 u125 125)⟩,⟨⟨Z528,(R Z4070 u112 112),Z528,Z528⟩,Z1285,(R u98 Z2161 98),Z3328⟩,⟨Z653,Z1439,(R Z2325 u125 125),Z3661⟩⟩,⟨⟨⟨Z139,Z3929,Z139,Z139⟩,(R Z826 u112 112),(R u98 Z1837 98),Z2733⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,(R u18 Z1077 18),(R Z2034 u56 56),Z3007⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,(R u82 Z1334 82),Z2214,Z3445⟩,⟨Z690,(R (R Z1499 u95 95) u125 125),(R u126 Z2365 126),Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3947,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z901 82),Z1893,(R u126 Z2799 126)⟩,⟨⟨(R u1 Z424 1),(R Z4029 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u55 Z1145 55),Z2089,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z593,(R Z4124 u112 112),Z593,Z593⟩,(R Z1390 u95 95),Z2233,Z3542⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2460 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨Z293,Z3967,Z293,Z293⟩,Z953,(R u98 Z1942 98),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,(R Z1229 u87 87),(R u34 Z2122 34),(R Z3123 u128 128)⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,Z1414,Z2276,Z3603⟩,⟨Z777,(R u98 Z1742 98),(R u55 Z2600 55),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,Z797,(R u34 Z1801 34),(R u120 Z2680 120)⟩,⟨⟨Z344,Z3993,Z344,Z344⟩,Z1021,Z1999,Z2965⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,(R u18 Z1293 18),(R Z2192 u47 47),Z3339⟩,⟨Z658,Z1444,Z2329,Z3706⟩⟩,⟨⟨⟨Z172,Z3933,Z172,Z172⟩,Z830,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,(R u82 Z1103 82),Z2044,(R u127 Z3049 127)⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,Z1344,Z2220,Z3462⟩,⟨Z701,Z1506,(R u127 Z2420 127),Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3952 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z907 82),(R Z1901 u97 97),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1184,Z2096,Z3099⟩,⟨⟨Z598,Z4128,Z598,Z598⟩,Z1395,Z2252,Z3572⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R Z2537 u97 97),Z3837⟩⟩,⟨⟨⟨Z302,(R Z3972 u112 112),Z302,Z302⟩,(R Z966 u87 87),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z498,Z4055,Z498,Z498⟩,Z1251,(R u34 Z2132 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z631,Z4150,Z631,Z631⟩,Z1424,(R Z2298 u47 47),Z3618⟩,⟨Z781,Z1769,(R u55 Z2613 55),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z786,Z1781,Z2634⟩,⟨⟨Z310,Z3978,Z310,Z310⟩,(R u18 Z984 18),(R u55 Z1968 55),Z2942⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1267,(R u98 Z2148 98),Z3317⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1429,Z2304,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,Z809,(R u34 Z1814 34),(R u120 Z2692 120)⟩,⟨⟨Z363,Z3998,Z363,Z363⟩,Z1058,(R Z2008 u119 119),(R u126 Z2992 126)⟩,⟨⟨Z544,Z4083,Z544,Z544⟩,(R u18 Z1305 18),Z2198,Z3399⟩,⟨Z665,(R (R Z1470 u31 31) u61 61),Z2344,Z3724⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3940,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z859 65) 82),Z1875,(R u120 Z2783 120)⟩,⟨⟨Z405,(R Z4022 u87 87),Z405,Z405⟩,(R Z1126 u94 94),Z2064,(R u127 Z3057 127)⟩,⟨⟨Z563,(R Z4115 u112 112),Z563,Z563⟩,Z1369,Z2226,Z3488⟩,⟨(R Z718 u94 94),Z1606,(R u127 Z2428 127),Z3773⟩⟩,⟨⟨⟨Z244,Z3959,Z244,Z244⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z449 65),(R Z4041 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2106,Z3112⟩,⟨⟨Z612,(R Z4135 u112 112),Z612,Z612⟩,Z1403,Z2265,Z3582⟩,⟨Z765,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z790,Z1791,(R Z2643 u119 119)⟩,⟨⟨Z323,Z3983,Z323,Z323⟩,(R u82 Z998 82),Z1985,Z2952⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1274,(R u98 Z2157 98),Z3323⟩,⟨Z650,Z1436,Z2311,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,Z817,(R u98 Z1828 98),(R u55 Z2712 55)⟩,⟨⟨Z378,Z4005,Z378,Z378⟩,(R Z1071 u87 87),Z2020,(R u126 Z2998 126)⟩,⟨⟨Z548,Z4097,Z548,Z548⟩,(R u82 Z1323 82),Z2205,Z3434⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2362,Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3944,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z891 18),Z1886,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u1 Z414 1),(R Z4026 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1136 55),Z2076,Z3068⟩,⟨⟨Z588,Z4119,Z588,Z588⟩,Z1381,Z2230,Z3496⟩,⟨(R Z722 u94 94),(R (R Z1631 u31 31) u64 64),(R Z2457 u47 47),Z3799⟩⟩,⟨⟨⟨Z282,Z3964,Z282,Z282⟩,Z941,(R u98 Z1936 98),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,(R u120 Z1226 120),(R Z2115 u97 97),(R Z3119 u128 128)⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,Z1411,(R Z2272 u112 112),Z3595⟩,⟨(R Z774 u95 95),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z794,(R Z1796 u97 97),(R Z2670 u56 56)⟩,⟨⟨Z333,Z3987,Z333,Z333⟩,(R u82 Z1008 82),Z1991,(R Z2961 u125 125)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1286,(R u98 Z2163 98),Z3333⟩,⟨Z654,Z1440,(R Z2326 u125 125),Z3670⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,(R Z827 u112 112),(R u98 Z1838 98),Z2736⟩,⟨⟨Z395,Z4011,Z395,Z395⟩,(R u18 Z1081 18),(R u120 Z2040 120),(R u126 Z3010 126)⟩,⟨⟨Z555,(R Z4105 u112 112),Z555,Z555⟩,(R Z1337 u94 94),Z2217,Z3452⟩,⟨Z692,Z1501,(R u126 Z2374 126),Z3758⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3949,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z902 82),Z1894,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u1 Z426 1),(R Z4031 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u55 Z1148 55),Z2091,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,(R Z1392 u95 95),Z2235,Z3543⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2488,Z3830⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3969,(R Z296 u66 66),(R Z296 u66 66)⟩,Z963,(R u98 Z1943 98),Z2912⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,Z1235,(R u34 Z2125 34),(R u126 Z3220 126)⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,Z1420,Z2283,Z3613⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2604,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,Z804,(R u34 Z1802 34),Z2681⟩,⟨⟨(R Z347 u87 87),Z3994,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1023,Z2002,Z2968⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,(R u18 Z1296 18),(R (R Z2193 u47 47) u59 59),Z3341⟩,⟨Z659,Z1446,Z2330,Z3716⟩⟩,⟨⟨⟨Z175,Z3934,Z175,Z175⟩,(R u18 (R u1 Z833 1) 18),Z1850,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z401,(R Z4017 u87 87),Z401,Z401⟩,(R u82 Z1109 82),(R u120 Z2047 120),(R u127 Z3050 127)⟩,⟨⟨Z559,Z4109,Z559,Z559⟩,(R (R Z1363 u31 31) u59 59),Z2221,Z3463⟩,⟨Z702,Z1508,(R u127 Z2422 127),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3954,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z909 82),(R Z1903 u97 97),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1187,Z2097,Z3100⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1398,Z2253,Z3574⟩,⟨Z754,(R u34 (R u1 Z1666 1) 34),(R Z2538 u97 97),Z3840⟩⟩,⟨⟨⟨Z304,Z3973,Z304,Z304⟩,(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z501,(R Z4056 u112 112),Z501,Z501⟩,Z1259,(R u34 Z2134 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z632,Z4153,Z632,Z632⟩,Z1425,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z782,Z1777,Z2622,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z787,Z1782,Z2635⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,(R u18 Z985 18),(R u55 Z1970 55),Z2946⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1268,(R u98 Z2151 98),Z3318⟩,⟨⟨Z646,Z4165,Z646,Z646⟩,Z1430,Z2306,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3922 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,Z811,(R u34 Z1815 34),Z2693⟩,⟨⟨Z369,(R Z3999 u112 112),Z369,Z369⟩,Z1059,(R Z2009 u119 119),Z2994⟩,⟨⟨Z545,(R Z4085 u112 112),Z545,Z545⟩,(R u18 Z1308 18),Z2200,Z3412⟩,⟨Z666,(R (R Z1471 u31 31) u61 61),(R Z2354 u62 62),Z3733⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3941,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z862 65) 82),Z1880,(R u126 Z2787 126)⟩,⟨⟨Z406,(R Z4023 u87 87),Z406,Z406⟩,Z1132,Z2065,(R u127 Z3061 127)⟩,⟨⟨Z564,Z4116,Z564,Z564⟩,Z1370,Z2227,Z3489⟩,⟨Z719,Z1617,(R Z2430 u112 112),Z3774⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,Z917,(R u34 Z1918 34),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1223 120),Z2109,Z3113⟩,⟨⟨Z613,(R Z4136 u112 112),Z613,Z613⟩,Z1404,Z2269,Z3589⟩,⟨(R Z771 u95 95),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3907,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z791,Z1792,(R Z2645 u119 119)⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,(R u82 Z999 82),Z1986,Z2953⟩,⟨⟨Z524,Z4068,Z524,Z524⟩,Z1277,(R u98 Z2158 98),Z3325⟩,⟨Z651,Z1437,Z2320,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,Z820,(R u98 Z1829 98),(R u55 Z2716 55)⟩,⟨⟨Z382,Z4006,Z382,Z382⟩,(R Z1072 u87 87),Z2026,(R u126 Z3003 126)⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,(R u82 Z1328 82),Z2211,Z3437⟩,⟨Z678,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u126 Z2363 126),Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z896 18),Z1888,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u1 Z417 1),(R Z4027 u87 87),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1139 55),Z2077,Z3071⟩,⟨⟨Z590,Z4121,Z590,Z590⟩,(R Z1388 u95 95),Z2231,Z3505⟩,⟨(R Z723 u94 94),Z1649,(R (R Z2458 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,Z951,(R u98 Z1937 98),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4047,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u120 Z1227 120),(R Z2116 u97 97),(R Z3120 u128 128)⟩,⟨⟨Z617,Z4142,Z617,Z617⟩,Z1412,(R Z2274 u112 112),Z3596⟩,⟨(R Z775 u95 95),(R u98 Z1739 98),Z2594,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3912,(R u1 Z100 1),(R u1 Z100 1)⟩,Z795,Z1799,(R u120 Z2678 120)⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,(R u82 Z1009 82),Z1995,(R Z2963 u125 125)⟩,⟨⟨Z530,Z4072,Z530,Z530⟩,Z1287,Z2170,Z3335⟩,⟨Z656,Z1441,(R Z2327 u125 125),Z3691⟩⟩,⟨⟨⟨Z159,(R Z3931 u112 112),Z159,Z159⟩,(R Z828 u112 112),(R u98 Z1839 98),Z2745⟩,⟨⟨Z396,Z4012,Z396,Z396⟩,(R u18 Z1087 18),Z2041,Z3015⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,Z1341,Z2218,Z3456⟩,⟨Z694,Z1502,(R u126 Z2375 126),Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3950,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z903 82),Z1898,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4032 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1150 u31 31),Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z595,Z4126,Z595,Z595⟩,(R Z1393 u95 95),Z2240,Z3553⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2511,Z3833⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3970,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z964 u87 87),(R u98 Z1944 98),Z2922⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,Z1242,(R u34 Z2126 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1421,Z2285,Z3614⟩,⟨Z779,Z1746,(R u55 Z2606 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z805,(R u34 Z1810 34),Z2682⟩,⟨⟨(R Z349 u87 87),Z3995,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1037,(R Z2005 u119 119),Z2969⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3351⟩,⟨Z660,Z1447,Z2331,Z3718⟩⟩,⟨⟨⟨Z176,Z3935,Z176,Z176⟩,(R u18 (R u1 Z836 1) 18),Z1852,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z402,(R Z4018 u87 87),Z402,Z402⟩,(R u82 Z1114 82),(R u120 Z2053 120),(R u127 Z3051 127)⟩,⟨⟨Z560,Z4111,Z560,Z560⟩,(R (R Z1364 u31 31) u59 59),Z2222,Z3464⟩,⟨Z704,Z1512,(R u127 Z2424 127),Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3955,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z910 82),Z1905,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,Z2100,Z3101⟩,⟨⟨Z600,Z4131,Z600,Z600⟩,Z1399,Z2257,Z3575⟩,⟨Z757,(R u34 (R u1 Z1668 1) 34),(R Z2539 u97 97),Z3841⟩⟩,⟨⟨⟨Z307,Z3974,Z307,Z307⟩,(R u18 Z972 18),Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z507 u66 66),Z4057,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1260,(R u34 Z2135 34),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1426,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z783,Z1778,Z2623,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
