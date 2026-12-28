import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2733668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 88521357631641) (lf 5839118407) (lf 958563)) (node (node (lf 112709673787525) (lf 16912769148) (lf 112709673787525) (lf 112709673787525)) (lf 1532067) (lf 5839151123) (lf 8121139304)) (node (node (lf 1237015) (lf 16644735096) (lf 1237015) (lf 1237015)) (lf 103915996995749) (lf 68725987057741) (lf 3383707)) (node (lf 102815008792731) (lf 68723839311917) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 2483134469) (lf 16107372568) (lf 2483134469) (lf 2483134469)) (lf 303139) (lf 1477237857751433224) (lf 2007251)) (node (node (lf 113811198828687) (lf 14228570166) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 9003002018649834406036) (lf 2072701)) (node (node (lf 47832446984199) (lf 876644) (lf 47832446984199) (lf 47832446984199)) (lf 11437512784544503578662) (lf 1826911) (lf 3326235)) (node (lf 121506840682651) (lf 9298023808194401697948) (lf 66527500755045) (lf 3408225))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 94569074278532) (lf 6241755205) (lf 8121131061)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 8191327264458147414166) (lf 17114833121)) (node (node (lf 118209782210711) (lf 2081003) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 140202699612319) (lf 3522857)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 1941739) (lf 3309933))) (node (node (node (lf 1677795333) (lf 17046945822) (lf 1677795333) (lf 1677795333)) (lf 3288653861) (lf 13893165199) (lf 13798705064517816729654)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 1117015867454570648) (lf 1135043461647171776)) (node (lf 101715631349909) (lf 94905178124558541550665754) (lf 15101305049) (lf 3359035)) (node (lf 1318945) (lf 1597507) (lf 132507192058063) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 10939990040) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 127008023109831) (lf 974931)) (node (node (lf 95118293049477) (lf 14228553780) (lf 95118293049477) (lf 95118293049477)) (lf 4094042157) (lf 14698602707) (lf 16712114361)) (node (node (lf 17044108140551) (lf 126458199326806) (lf 17044108140551) (lf 17044108140551)) (lf 134702859493557) (lf 123709890977949) (lf 3178773)) (node (lf 120407194820755) (lf 68723570810909) (lf 128108608643271) (lf 3293515))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 1368227) (lf 1679555) (lf 2023635)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 1761367) (lf 14020088513050675216444)) (node (node (lf 118207768879251) (lf 2080868) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 53332690001951) (lf 3522845)) (node (lf 121508719730843) (lf 35738356244535) (lf 860263) (lf 3539297))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 6912598055) (lf 14832771277) (lf 16980582645)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 123709622509781) (lf 17114800321)) (node (node (lf 7896026202252887867526) (lf 138555109113976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297241) (lf 140202699514015) (lf 3260715)) (node (lf 105014166282391) (lf 140200551833759) (lf 1941613) (lf 3482023))) (node (node (node (lf 139273) (lf 1335363) (lf 139273) (lf 139273)) (lf 1333122667527847972) (lf 6510223439) (lf 16712130743)) (node (node (lf 86321931657349) (lf 1966275) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 6376087579) (lf 3227907)) (node (lf 7969714099905612644488) (lf 16845889723) (lf 1859683) (lf 3408193)) (node (lf 35736342749209) (lf 811075) (lf 140203773452463) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 963883583311200390) (lf 1007667)) (node (node (lf 1171471) (lf 15772057652) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 121510330785989) (lf 9187586568371679461560)) (node (node (lf 47830433718279) (lf 15033204832) (lf 47830433718279) (lf 47830433718279)) (lf 9002857885867424759972) (lf 139103322218709) (lf 3293463)) (node (lf 1286173) (lf 139100906021045) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 3557138469) (lf 1925327) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 138550679928886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 12617996332616565440534) (lf 9335178535360133824700)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 135802102669463) (lf 123710025195679) (lf 3227943)) (node (lf 8117288054694580748428) (lf 35738356146207) (lf 991337) (lf 3506533))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 15906480269) (lf 16980549813)) (node (node (lf 15944596496389) (lf 1736899) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607889) (lf 136903762043033) (lf 16980582641)) (node (lf 1261025489527685140) (lf 136902151184537) (lf 1843297) (lf 3391797)) (node (lf 122606218076311) (lf 35738356260913) (lf 13429720636300764741676) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 819235) (lf 79174032212100) (lf 79174032212100)) (lf 876589) (lf 132505178595473) (lf 16577781975)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 6863008549520194945170) (lf 14832853147) (lf 3318163)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 107598678076773038304280644) (lf 3522881)) (node (lf 35736342732825) (lf 1859779) (lf 9372022478413690945710) (lf 105562780467216)))) (node (node (node (node (lf 873787397950718084) (lf 10201366552) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 7047094343) (lf 111830139851395718072385586)) (node (node (lf 113810124972175) (lf 17047126068) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 119311307415701) (lf 17114833147)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424645268) (lf 121510330736797) (lf 3473689)) (node (lf 85835946946058649289785356) (lf 103915996946589) (lf 9076843046387410583718) (lf 3211615))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 6778298373) (lf 5436448837) (lf 9224480056518695862450)) (node (node (lf 10134659219) (lf 14228652096) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 119311441649815) (lf 17114587327)) (node (node (lf 118208171532435) (lf 16643981419) (lf 118208171532435) (lf 118208171532435)) (lf 9076626847213796245654) (lf 123710025097375) (lf 3408169)) (node (lf 8117414157133615890572) (lf 106115691372719) (lf 893035) (lf 3457383))) (node (node (node (lf 1122313) (lf 10604019742) (lf 1122313) (lf 1122313)) (lf 127005338427527) (lf 14027448519) (lf 8121147447)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1466419) (lf 136904298930329) (lf 16712081633)) (node (lf 101715094462613) (lf 1116998273120764056) (lf 12986944728738600452128) (lf 3522869)) (node (lf 8191210140627843104918) (lf 1441187618913386528) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 1155085) (lf 1966115) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 1080987069898670284) (lf 66528373276776)) (node (node (lf 117110136348821) (lf 15034122336) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950764785684) (lf 9224371956933029675162) (lf 3449251)) (node (lf 10404224882845128286226) (lf 35738221977645) (lf 1892455) (lf 3375433)) (node (lf 35736342700049) (lf 11953940561512599404548) (lf 16175145137) (lf 117657408552976))))) (node (node (node (node (node (lf 155653) (lf 17046831120) (lf 155653) (lf 155653)) (lf 88521357631633) (lf 6912925767) (lf 958547)) (node (node (lf 95118293082253) (lf 2080803) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 14430150867) (lf 8121122920)) (node (node (lf 17044108140563) (lf 16913170556) (lf 17044108140563) (lf 17044108140563)) (lf 99517816152213) (lf 53332555702301) (lf 3178765)) (node (lf 120407194837147) (lf 68723839311901) (lf 108203214782563847118798886) (lf 3539273))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 745549) (lf 2007219)) (node (node (lf 927837191354310790) (lf 117659958689846) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488437388) (lf 9002984002601856041108) (lf 68726792364093)) (node (node (lf 84023517546408279781031942) (lf 1966180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512784544503578646) (lf 53332690034775) (lf 3391773)) (node (lf 86322065875085) (lf 9298023808194401632412) (lf 7047274597) (lf 3440993))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 98967120789636) (lf 7315497029) (lf 8389566565)) (node (node (lf 14161207443) (lf 12885778496) (lf 14161207443) (lf 14161207443)) (lf 4362477615) (lf 9076798002144061571222) (lf 17114833089)) (node (node (lf 118209782145159) (lf 16644964472) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297269) (lf 140202699579599) (lf 3162411)) (node (lf 86441664369572614550765582) (lf 140200551866527) (lf 1958123) (lf 3211631))) (node (node (node (lf 1677795333) (lf 12080930868) (lf 1677795333) (lf 1677795333)) (lf 3288637449) (lf 16040714383) (lf 17114800375)) (node (node (lf 99516339626131) (lf 1925187) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 1794139) (lf 3162371)) (node (lf 101715094446217) (lf 12819341499) (lf 15101304993) (lf 3277119)) (node (lf 35736342749213) (lf 565315) (lf 132507192058031) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 118211393151111) (lf 974899)) (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 14430134419) (lf 16712016089)) (node (node (lf 30238650343447) (lf 16107880534) (lf 30238650343447) (lf 30238650343447)) (lf 101716973625493) (lf 139103053766869) (lf 3277077)) (node (lf 120409073901723) (lf 68723570745373) (lf 128108608643239) (lf 3342667))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 1466531) (lf 1794253) (lf 2023603)) (node (node (lf 7674566190327676371080) (lf 12214689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 65427317907527) (lf 14020088513050138345532)) (node (node (lf 87421443301511) (lf 15435915366) (lf 87421443301511) (lf 87421443301511)) (lf 105015777091751) (lf 53332689936415) (lf 3359007)) (node (lf 121508719763613) (lf 35738356244511) (lf 8121032805) (lf 3375461))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 3691307015) (lf 14832738501) (lf 16712114389)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 136903762043093) (lf 17114734817)) (node (node (lf 7896026205551422750854) (lf 17047683192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703129) (lf 9371954918371161194702) (lf 3309867)) (node (lf 122606352326807) (lf 140200551768223) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 204809) (lf 1736867) (lf 204809) (lf 204809)) (lf 1333122666856742920) (lf 6510223437) (lf 17114783975)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 104576584825608357357961242) (lf 3252619)) (node (lf 7969822190145161576596) (lf 9224227824150620029082) (lf 6913040483) (lf 3440961)) (node (lf 53328528793625) (lf 1614019) (lf 140203773255855) (lf 86871082516496)))) (node (node (node (node (lf 1597575) (lf 14228324376) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 1035941177349128326) (lf 811091)) (node (node (lf 9961593105863934074886) (lf 16107601972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 117112149942421) (lf 2056315)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 123709890928797) (lf 3375385)) (node (lf 51131384569883) (lf 106115557138605) (lf 9076870068535266394310) (lf 3490135))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 6778363941) (lf 1794243) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 17047142454) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 12618104422856248672278) (lf 17114816751)) (node (node (lf 118207768879239) (lf 17047535718) (lf 118207768879239) (lf 118207768879239)) (lf 7010591510958326464662) (lf 123710025162959) (lf 3309863)) (node (lf 8117414157133615939732) (lf 11732417495893935505438) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 11208417415) (lf 14228373534) (lf 11208417415) (lf 11208417415)) (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 16443416757)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564880044) (lf 136904298930389) (lf 16980582625)) (node (lf 1261021641035644936) (lf 864792845495992472) (lf 53332690051153) (lf 3424565)) (node (lf 105014031999119) (lf 1441187619047702576) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 83572078723204) (lf 1335396) (lf 83572078723204) (lf 83572078723204)) (lf 10994736881380318609442) (lf 123709085556881) (lf 16577781943)) (node (node (lf 117110136316053) (lf 2080835) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 16846151899) (lf 3326211)) (node (lf 1269787) (lf 68723839311931) (lf 107598678076773038304280612) (lf 3547567)) (node (lf 53328528777241) (lf 1613893) (lf 16175194321) (lf 9664225296)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 1477237857751449668) (lf 2023669)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 121510330671253) (lf 17114816731)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 139103053717661) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 139100905971885) (lf 9076870068535266164902) (lf 3293535))) (node (node (node (lf 7231862348606289805445) (lf 10469802012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275589) (lf 6241787981) (lf 2007157)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 122609976631495) (lf 9408965512754617893054)) (node (node (lf 118209782145171) (lf 16644923512) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 140202833862815) (lf 3424553)) (node (lf 1302559) (lf 106115691372703) (lf 909419) (lf 3506535))) (node (node (node (lf 1677795335) (lf 126454441230366) (lf 1677795335) (lf 1677795335)) (lf 127005875298439) (lf 16040730831) (lf 7986798679)) (node (node (lf 10182836931262867980292) (lf 819267) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3691421747) (lf 1117015867454570708) (lf 16712081601)) (node (lf 88520954929289) (lf 4228358203) (lf 1585320401457250336) (lf 3359031)) (node (lf 8191210140627843104910) (lf 12953575585) (lf 1957999) (lf 3416479))) (node (node (node (lf 9887797121270329483268) (lf 1966243) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433763) (lf 1080978823360118928) (lf 66528373276776)) (node (node (lf 117110136283269) (lf 15436775526) (lf 117110136283269) (lf 117110136283269)) (lf 11363716796102272647188) (lf 1810525) (lf 3482023)) (node (lf 10404368998033204142098) (lf 35738221977629) (lf 61029808365607) (lf 3408201)) (node (lf 53328528744465) (lf 117111747289221) (lf 8892402629997261095088) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 5839052807) (lf 958515)) (node (node (lf 112710479126669) (lf 2080931) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 14698586323) (lf 16712130777)) (node (node (lf 30238247673875) (lf 2080980) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 68725987057693) (lf 3293455)) (node (lf 102814874558611) (lf 33538661785629) (lf 108203214755541699262988326) (lf 3195211))) (node (node (node (lf 4630683653) (lf 17046896664) (lf 4630683653) (lf 4630683653)) (lf 417827) (lf 12175328519692063703106) (lf 2056439)) (node (node (lf 82209907429036952849072136) (lf 123157516910646) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433647) (lf 9003002017000365523092) (lf 14020088513050675347548)) (node (node (lf 87421443301523) (lf 16643981412) (lf 87421443301523) (lf 87421443301523)) (lf 11437512780695877238806) (lf 53332690034719) (lf 3440925)) (node (lf 103914386186381) (lf 9298023808193998979228) (lf 7047274597) (lf 3490145))) (node (node (node (lf 4764917767) (lf 17046929436) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 7315628109) (lf 8389566517)) (node (node (lf 12013756563) (lf 15772155968) (lf 12013756563) (lf 12013756563)) (lf 4362477613) (lf 9076770979996205891734) (lf 17114800369)) (node (node (lf 6715326495144419672198) (lf 16913399932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 122609976598687) (lf 3195179)) (node (lf 105014166282395) (lf 105015642808479) (lf 1925347) (lf 3285391))) (node (node (node (lf 73733) (lf 12215148598) (lf 73733) (lf 73733)) (lf 7046832165) (lf 8781650092566125265038) (lf 16712130791)) (node (node (lf 117108525670547) (lf 1597547) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 6376104027) (lf 3187075)) (node (lf 119309428007049) (lf 12685107355) (lf 15101272273) (lf 3350935)) (node (lf 53328528793629) (lf 581699) (lf 140203907735727) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 106113677910161) (lf 127007486173319) (lf 1007715)) (node (node (lf 112711552966797) (lf 12080414772) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 119311307530437) (lf 16712016057)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 121510733455517) (lf 3293461)) (node (lf 981886983818403986) (lf 106115557187765) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 1859747) (lf 1695939) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 16107618358) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 52232641372183) (lf 14020088509751603462204)) (node (node (lf 100615985504407) (lf 16108011622) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 12913148743045081579550) (lf 3490079)) (node (lf 103914386137229) (lf 35738356211759) (lf 8121032805) (lf 3391845))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (lf 6912663591) (lf 13758931085) (lf 16712114357)) (node (node (lf 29138736029715) (lf 17047224384) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 119311441764505) (lf 17114734785)) (node (node (lf 1253401) (lf 17047715964) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 8265145767599913156766) (lf 3227955)) (node (lf 122608365609119) (lf 9371810785588751483038) (lf 68726792429613) (lf 3162487))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 1333122667527847944) (lf 6510223377) (lf 17114783959)) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 14967087323) (lf 3260675)) (node (lf 7969822186296669536392) (lf 1548349) (lf 1053968771877191842) (lf 3473729)) (node (lf 35736342749201) (lf 1630403) (lf 8855513644349823500462) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 1035945575395639430) (lf 811059)) (node (node (lf 87420906365063) (lf 136351522422836) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 121510599237829) (lf 8389615707)) (node (node (lf 30238650327059) (lf 15772418144) (lf 30238650327059) (lf 30238650327059)) (lf 9002839869819446395028) (lf 123709890863261) (lf 3408153)) (node (lf 51129505521685) (lf 106115557138589) (lf 9076870068535266394278) (lf 3539287))) (node (node (node (lf 11074183301) (lf 14228357148) (lf 11074183301) (lf 11074183301)) (lf 3557072901) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 12618104419007622332438) (lf 17114816735)) (node (node (lf 118209782161559) (lf 1966187) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925158) (lf 140202833862871) (lf 3326247)) (node (lf 8117414157133615939724) (lf 11732412989545260630046) (lf 16108036326) (lf 3359079))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 1695823) (lf 8121147495)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 1080969475564880016) (lf 123709622493337) (lf 16980582593)) (node (lf 1261025489527685128) (lf 1116998273120780468) (lf 1585320401457348688) (lf 3473717)) (node (lf 7010483411371519295630) (lf 1441187619047702560) (lf 1135039063399415980) (lf 3219847))) (node (node (node (lf 83572548509830) (lf 15436374118) (lf 83572548509830) (lf 83572548509830)) (lf 1433773) (lf 132505178579089) (lf 16577650871)) (node (node (lf 99516339626117) (lf 2080963) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 14967070875) (lf 3350935)) (node (lf 32437673631771) (lf 68723570860085) (lf 107598678058756990325784612) (lf 3227973)) (node (lf 35736342732817) (lf 6778626117) (lf 16175194289) (lf 13087408144)))) (node (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 1477237857080344584) (lf 2056437)) (node (node (lf 96217938911367) (lf 12214362166) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 9003002018649834406084) (lf 17114816699)) (node (node (lf 47830836371463) (lf 17047486560) (lf 47830836371463) (lf 47830836371463)) (lf 34638307581975) (lf 9298167940976811344076) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 7315529805) (lf 8389599349)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 122609976533143) (lf 17114833145)) (node (node (lf 100615985488007) (lf 16912449643) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 140202699612375) (lf 3457321)) (node (lf 52231030431771) (lf 140200686117047) (lf 876643) (lf 3539303))) (node (node (node (lf 1677795335) (lf 16107421726) (lf 1677795335) (lf 1677795335)) (lf 819750800901554310) (lf 14966972615) (lf 7986798647)) (node (node (lf 86321931657363) (lf 1597540) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 1008925627905638552) (lf 16711950529)) (node (lf 101715094462601) (lf 4228341811) (lf 1585320401323032608) (lf 3506487)) (node (lf 8191210140627843072142) (lf 12953559201) (lf 1648378493627121710) (lf 3441021))) (node (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 1532079) (lf 1728595) (lf 8121139316)) (node (node (lf 6641530511650192507012) (lf 1925332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025196665124454420) (lf 68725987057755) (lf 3514795)) (node (lf 10404369013426501148690) (lf 68723839311925) (lf 65428391780391) (lf 3424585)) (node (lf 53330676293657) (lf 112163408068740) (lf 974965) (lf 9664495632))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 56630687948871) (lf 1007735)) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (lf 3288703013) (lf 14295916691) (lf 16712114393)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 123709890978005) (lf 3457297)) (node (lf 102815008776339) (lf 68723570810925) (lf 108203214782563847118569510) (lf 3244363))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (lf 1351843) (lf 1695949) (lf 2023651)) (node (node (lf 114910844559501) (lf 12214632502) (lf 114910844559501) (lf 114910844559501)) (lf 3288719399) (lf 9003002018649834291348) (lf 14020088513050675347516)) (node (node (lf 100615582834835) (lf 16912449636) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503480342) (lf 53332690001999) (lf 3490077)) (node (lf 121506572230797) (lf 1564735) (lf 8121032807) (lf 3514795))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 3691372583) (lf 14027432133) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 16107700288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477585) (lf 9076798001593970114710) (lf 17114800353)) (node (node (lf 7895918115861830975622) (lf 2081008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184567) (lf 140202699579551) (lf 3244331)) (node (lf 88521357582479) (lf 140200551833775) (lf 2056427) (lf 3342703))) (node (node (node (lf 1677860873) (lf 12886237248) (lf 1677860873) (lf 1677860873)) (lf 1333091880531165192) (lf 1712209) (lf 16712130775)) (node (node (lf 117110136283283) (lf 1966147) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 6376087635) (lf 3195139)) (node (lf 6789122479188201341064) (lf 16845873339) (lf 8302034753247350751392) (lf 3375425)) (node (lf 18144022437905) (lf 680003) (lf 140203773452495) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 127008023044231) (lf 1007699)) (node (node (lf 918828892453707908) (lf 12080472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 119311307530389) (lf 16711884985)) (node (node (lf 30238247673863) (lf 17047404630) (lf 30238247673863) (lf 30238247673863)) (lf 6936804533563976614036) (lf 123709890928845) (lf 3277079)) (node (lf 981886983952621714) (lf 103916399665309) (lf 127008828350631) (lf 3408215))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 1794255) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 136351656640566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 12618104422856248672326) (lf 16980353213)) (node (node (lf 118208171548823) (lf 136354877866086) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 140202833862875) (lf 3211559)) (node (lf 6936696433977169445004) (lf 35738356211743) (lf 860261) (lf 3457381))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (lf 6912532487) (lf 14832738445) (lf 16980549845)) (node (node (lf 29139004465171) (lf 1736771) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833297) (lf 123709622509721) (lf 17114603713)) (node (lf 10330320810210796666888) (lf 136901614280857) (lf 9371954918371161129118) (lf 3375413)) (node (lf 87421577519247) (lf 1581121) (lf 68726792233005) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 15033720928) (lf 84122371432581) (lf 84122371432581)) (lf 1333122667527831560) (lf 123709085573265) (lf 17114783927)) (node (node (lf 99516071190661) (lf 16912449603) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 16846135515) (lf 3293443)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 55531981545509) (lf 3506497)) (node (lf 53330676293663) (lf 1728707) (lf 9372026984762365821102) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 4765294601) (lf 679987)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 121510599237781) (lf 8389615675)) (node (node (lf 47830836371475) (lf 16107962464) (lf 47830836371475) (lf 47830836371475)) (lf 9002857884217955877012) (lf 139103053717709) (lf 3424537)) (node (lf 51131384569877) (lf 139101174472885) (lf 8781695141208057757862) (lf 3391835))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 6778429477) (lf 1679437) (lf 1728691)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 12618104422856248573974) (lf 17114816703)) (node (node (lf 100615985488019) (lf 1966315) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 140202833862863) (lf 3375401)) (node (lf 8117414155484147122316) (lf 106115691405495) (lf 16644964585) (lf 3408231))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 6376005711) (lf 8121147479)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (lf 1080969475564863632) (lf 136903762026649) (lf 16980517089)) (node (lf 1261025489527668744) (lf 1116998273120780440) (lf 1585320401457348640) (lf 3506485)) (node (lf 8191075032088930599054) (lf 1441187619047604256) (lf 1080994218401956012) (lf 3375485))) (node (node (node (lf 83572548509828) (lf 1335403) (lf 83572548509828) (lf 83572548509828)) (lf 1417379) (lf 132506252353681) (lf 2039929)) (node (node (lf 117108525670533) (lf 14363033686) (lf 117108525670533) (lf 117108525670533)) (lf 11363716799950764785700) (lf 16846119067) (lf 3416479)) (node (lf 50029859676187) (lf 68723570860061) (lf 107598678076773038304034852) (lf 3342661)) (node (lf 53330676293661) (lf 6778560517) (lf 16175145169) (lf 14228258832)))) (node (node (node (node (lf 4630585349) (lf 15771828248) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773776) (lf 1477237857751449608) (lf 2007267)) (node (node (lf 113810124955783) (lf 13087719478) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 8117540287063797563540) (lf 9372081034554964132026)) (node (node (lf 47832447049751) (lf 15435874404) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3293467)) (node (lf 85837127663781805736230924) (lf 9298023808194401697964) (lf 1908841) (lf 3375457))) (node (node (node (lf 1006706695) (lf 16107405340) (lf 1006706695) (lf 1006706695)) (lf 98967590576290) (lf 5436448781) (lf 8121131109)) (node (node (lf 10403111059) (lf 12885721152) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 17114833137)) (node (node (lf 118208171532423) (lf 2080875) (lf 118208171532423) (lf 118208171532423)) (lf 106115288719541) (lf 122610245099679) (lf 3506473)) (node (lf 52231030431767) (lf 105015911309471) (lf 1007723) (lf 3178861))) (node (node (node (lf 73735) (lf 136350046027806) (lf 73735) (lf 73735)) (lf 1035923583015338118) (lf 16040714439) (lf 7986667575)) (node (node (lf 99516071190675) (lf 15435874371) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 1117012018962530456) (lf 1144052859925168320)) (node (lf 119307280507017) (lf 4228341787) (lf 15101321437) (lf 3522871)) (node (lf 8191210140077751713934) (lf 7121298999747529801888) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 95117487743109) (lf 16644333688) (lf 95117487743109) (lf 95117487743109)) (lf 1925295) (lf 6107619411) (lf 66528373276776)) (node (node (lf 7822122132367603810436) (lf 1966292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363716799950764670996) (lf 53332555816989) (lf 3547567)) (node (lf 87421711769747) (lf 35738221912093) (lf 61029808136231) (lf 3457353)) (node (lf 53330676293649) (lf 1630279) (lf 1007733) (lf 16107307024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x253e0f183af07a9 0x12ba4a8c403095d 0xcea4a9c4070a4e 0x1e8a199c3330c56) (w 0x255638b833b8fa2 0x188c18c49578aae 0x8f41cc830f861e 0xb9c19b431981ea)) (q (w 0xa6414d81ae92b3 0x25763ed87ac92b7 0x12c625b86090961 0x55438987010f1a) (w 0x12c2304c529096f 0x150c25f495f8a52 0x1f943c649618cda 0x1d6a4b2c77912c7))) (q (q (w 0x25a638989678fca 0x1e844b5c7db0fb1 0x16c030800492db 0x6e41b2818e92df) (w 0x258c38949718362 0x182c30b84b292e7 0xdc072801892eb 0x127a4bbc49d0942)) (q (w 0x130a24fc4a70c42 0x25e609784a78cda 0x130426186710825 0x5fc07181ae8983) (w 0x25f606982f892f7 0x16024bfc10d12bd 0x1f6c39149818ad6 0x260e07984a08e47)))) (q (q (q (w 0x1c963a987d10e49 0x232a4c2c7db0ed1 0x23324c3c6c90d7a 0x1b564c3894d0daa) (w 0x1e7a4c3c7d50f09 0x1f443a949898fca 0x252c36188c89317 0x1e4236ac6d51292)) (q (w 0xcca4c6c7b90f92 0x184c2ba498f8792 0x19bc1e483369323 0x26264c4878c9327) (w 0x1c960cf872505f9 0x1e924cac989095d 0x26663b789978f4e 0x260a4cdc9850ea1))) (q (q (w 0x259c3b349838ca6 0x20ac0798834933b 0x268610081d6933f 0xbd24d1c75b0641) (w 0x243a17ac2ff0c0a 0x1c4217fc6630cce 0x1bf439346058de2 0x226407989048de3)) (q (w 0x224c07988fe8dfb 0x1d2c3ce87888e23 0xa0a393c273084a 0xc4a2f2c5c30bca) (w 0x624d2c0e705d6 0x18fc33e49a781ce 0x26ae24184a09353 0x19f24d6c66f066d))))) (q (q (q (q (w 0x18542ba49af8cb2 0x25e62a389789363 0x22224d9c641135d 0x267c4dac0eb01da) (w 0x146c32784a0933f 0x143428c8434936f 0x194c17383129373 0x26f614982829377)) (q (w 0x624dfc7db0ea1 0xc4a476c87f11da 0xf0414149c1873a 0x27164cd83d89387) (w 0x1eac4e3c7e50f69 0x18a431b83389393 0x273633783389397 0x10d23a5c74b04e5))) (q (q (w 0x624e7c4ed0896 0x624e8c1330252 0xce2428c84710a2 0x8a411588650cea) (w 0xb9c32889c093a7 0x97413e82f09383 0xf524eac229069a 0x262c3ee49d7933a)) (q (w 0xe2435482f913b3 0x276e32280d30a0a 0x1aa24dcc9b912ed 0x3ec4d349dd93b2) (w 0x17642fd86de934f 0x3c4070801893bf 0x278e2fd890a93c3 0x26e41fd84ef0a3d)))) (q (q (q (w 0x12824f2c4a30942 0x27844e7c4a3139e 0x13cc35a869e93c3 0x23fa4f3c27f04fa) (w 0x27ae48289e98d8a 0x128c35d83fb13bd 0x4e400c80fb13ca 0x12f624183ed097a)) (q (w 0x27b624189e10985 0x120c0ac89e513a1 0x2094362882093a3 0x27be362890493cb) (w 0x13024f8c76707a9 0x1b2441249f3939e 0x26164c287d893eb 0x3240b649f787aa))) (q (q (w 0x1cec3e8876a93f3 0x117427a854a93f7 0xbda27ac1dd03aa 0x19141c4850513ba) (w 0xdc05c801893bb 0x13cc24e84a10986 0x27ca4fec48309de 0xd4c4ea80c1017a)) (q (w 0x2f6241864b0652 0x974364827d0d3d 0x201a060c22906a6 0x120c4dc435383de) (w 0x15c11483ed0822 0x1df63e8877c93ab 0x27fe20f89f38f46 0x1a43f34a018ab6)))))) (q (q (q (q (q (w 0x28163e786e89407 0x18e2503c0050e8e 0xe6c1414a098d3e 0x28363e8873a9417) (w 0x282a507c4fb0949 0x28143c343918722 0x1aa2502c425000a 0x28462ae8a0b92da)) (q (w 0x15ca509c2db05ed 0xb9c18a4a158c1a 0x286616d8320942f 0x1bca50dc2370ae9) (w 0xbac06346f38dea 0xefc14c82828deb 0xb9c4ac83150626 0x287e0718018943b))) (q (q (w 0x1e4a510c7a10aad 0x9a23c9c75d0f4e 0xbb41414a23846e 0x8dc2d78574944b) (w 0x28a63eb86a8944f 0x28ae2ab899907a9 0x1aa24cac9950aad 0x266c1ea49f793ee)) (q (w 0x155a517c2f9145b 0x25fc4854a0b9416 0x26242ab4a3190ba 0x972519c1eb12fe) (w 0x11742084a35855a 0x28e634e8282946f 0x18223c9c7930649 0x25ac38a4609821a)))) (q (q (q (w 0x1e0251dc1570d5a 0x1cfe39f87818f4e 0x1c7251ec26d083e 0x28fe0ab871d8dfe) (w 0x552520c64b1209 0x1ba40024a438202 0x1c044d14a458dd6 0x255e4ab81569347)) (q (w 0x762523c5af0839 0x1ac5234a498302 0x14843d185569497 0x17242fd4a4d8df2) (w 0x29460808150949f 0x8a412b8a25066d 0x294e1738310944b 0x18e219dc33b0e75))) (q (q (w 0xa0c51282ed06d2 0x1d021b4c2570452 0x1bfc3af47418dfe 0x1bfe37f87588ebf) (w 0x285a503ca0704e5 0x27cc2ae4a178686 0x1d1e3a38272944b 0x15c252ac3a70d75)) (q (w 0x1ac20e4a578c1a 0x296e2d7892294b3 0x109252ec06b083a 0xe3414147878f0e) (w 0xe641c7828294bf 0x1af43628944871f 0x2534368894694c3 0x60c27c4a6394c2))))) (q (q (q (q (w 0x1c52532c69b0a82 0x55c533c7510fb6 0x29ae01a831294d3 0xc4a536c02d00e5) (w 0x1f243bf4a6f8532 0xbc2539c71914e3 0x29cc0ab40c5818a 0x29de16c831694eb)) (q (w 0x25ba53cc34314a5 0x2562374c6eb0dd2 0x7cc41746eb8686 0x1b8c002496f83fa) (w 0x1da41ec46e38dca 0xc4c01a8a1e8dcb 0xb9c1a1838f14f2 0x1cf63e4873c943f))) (q (q (w 0x7cc2ab4a7b8e32 0x1e4e3c984b494fb 0x29fe32f811305b6 0x28e2519c5291465) (w 0x150435d4a398b8e 0x14845104a818d36 0x95c50f4a218dee 0x293435d4a1f8452)) (q (w 0xb1c133890f0e76 0x243a526c06703f6 0x1fe452688bb0d92 0x8bc00c8031015a) (w 0xc4c187863105d6 0xacc15a82450452 0x43c0aa47f9855a 0x29360f586089177)))) (q (q (q (w 0x1dac541c7d10e2d 0x197c1d78326950b 0x28d61148a34950f 0x2a26487897f10c1) (w 0xc7e193860b063d 0x1042193c10d1095 0x1af4482484b87da 0x32427d84a09517)) (q (w 0x2a3e3508a62951b 0x2a4625a86170649 0x6a451981db10b9 0x242c25084fb0356) (w 0x18bc34f868f0d8a 0x10bc54789e507fe 0x15c1f6841108ba 0x277e35d89de9527))) (q (q (w 0x19941a683a31526 0x269c32685910b1a 0x9d42a88a8f0452 0xab415982b504fa) (w 0x104422e8459084e 0x2a4e02b827f07da 0x1de4380878d1511 0x12941f983ff14ba)) (q (w 0xf7428f818d03b6 0x17642fd86df072a 0x18c431b82eb0d76 0x109c4d38551062a) (w 0x104422e8459085e 0x182254ac64d07da 0x243c422886103e6 0x6340ed83ff00d6))))))) (q (q (q (q (q (q (w 0x17ec36f839507ba 0x18e435d84870bb2 0x117422c842f084e 0xc0432683ed0822) (w 0xacc1568a93152a 0x9d413e827f056a 0x163c4f28a8f0aa2 0x8a402b858d0b22)) (q (w 0x185c25a4a938cca 0x1d6c3c68a90952b 0x1ac0aa4a918cbe 0x2a443808713152f) (w 0x231c48581fd0226 0x2a4c34f86c90d8a 0x2a3c4f2824507fe 0xfb4208842f04fa))) (q (q (w 0x22ca549c05704fe 0x2a6e4568a998d8a 0xe8a549c2571526 0x120c4dc8691069a) (w 0xfb454984090996 0x163402b82290cca 0x9f413a864d151e 0x119c25e4a9384fe)) (q (w 0xbac3d181450aba 0x13bc38b86390df2 0x4044b7843502aa 0xd3403584fb0896) (w 0x1a4425084a30986 0x132c24189b9139e 0x16342a886650812 0x2a3c4f2858f0b22)))) (q (q (q (w 0x8a402b89a70c9a 0xab4159827507da 0x277a25ec27f04ae 0x193418984ef8c62) (w 0x17ec35d86de9373 0xe425185d90c5e 0x1a3c27783170482 0x16442c686651372)) (q (w 0x2a3c11489a70c9a 0xab415982750aa2 0x117422c84271526 0x9fc1f684bd0822) (w 0x28cc43044ef80ae 0x147c10287f907fe 0x6401c84a509f6 0x1b2431b82eb14da))) (q (q (w 0xd341ef8313061e 0x109c217845909de 0xab454984bd0822 0x27942c886650566) (w 0x8a402b89a70c9a 0x8162a88a8f07da 0x12f61ec8a8502a9 0xf6403589fb04cd)) (q (w 0x17642fd82c1119a 0xd8c4b786bb0dbe 0x287c141838d06ce 0x109c218845908ba) (w 0xa64265836d0822 0x285c3488313045e 0x81412e834305ce 0x154433283ed134e))))) (q (q (q (q (w 0x163402b82450452 0x193454789e50b22 0xf2435d420593d6 0xe3606a815684cf) (w 0x10c611b85af04d5 0x302277c9d71431 0x2f605e863913fa 0x155c08085210985)) (q (w 0x1fe602b884a8183 0x1aa24d3c083015d 0x275e17c89b98c22 0x277e37b87510fb2) (w 0x1bdc1d3876907a9 0xbe434987510d76 0xdf40fe864513b6 0x28843a84a1f81a6))) (q (q (w 0x7f432282f9143e 0x287e28280d306fa 0x192c3fc84cb13a9 0x275413f825c93ab) (w 0x242a510c0570452 0x1c043ad8a190cbe 0x28ce1be83d50ece 0x55417b826307b1)) (q (w 0x1c04389874f0ece 0x7f416d81131522 0x1b14485837d0c8a 0x10244f2824507fe) (w 0x1a9c1608a4e9527 0x1c043b387d707b2 0x29fc089860f1522 0x1024549890f0dbe)))) (q (q (q (w 0x15441ff8a2108b2 0x2a3c2c8858d048a 0x27940fe8a9b13d6 0x20fa510c37d0c8a) (w 0x288651088450d8a 0x132c24180c10649 0x1bdc487875b0f42 0x1d3c3a88a7f0e02)) (q (w 0x276c17c86070c1e 0x28840698505143e 0x19941ff864506fa 0xb6c4f58591048a) (w 0x298c4f281fd1536 0x1d6e36288c68183 0x30606089db919a 0x1b2450fc6db128d))) (q (q (w 0x156a060c0c11443 0x552527c4b11312 0xb3c0574a7394e6 0x2a4e51088cc94ff) (w 0x10c24edca2113b5 0x1ac41d815714f6 0x273c0648a0b0a0a 0x14842e3869313aa)) (q (w 0xcbc19484c30c72 0x102426584830d22 0x1634122866507da 0x3044f5864b0b1e) (w 0xdf432289e503fa 0x152a194c9db14c6 0x152e22e86b509e6 0x182405d81df104d)))))) (q (q (q (q (q (w 0x20dc01b806b0032 0xffc1f689770942 0xbd205dc0570452 0x1d4c0ab83d904c6) (w 0x1bdc37c87150ed2 0x13ec35487d90fba 0x18261be864503fa 0xcac30480bb0939)) (q (w 0x7f43258691065e 0x9e435b869e8177 0x18bc2e38369066e 0x12d44f143698c62) (w 0x182c30b85c90582 0x1dac17c86a707b2 0x1be43c687510fb2 0x1c5438b87010dee))) (q (q (w 0xda408081510e26 0x19941ff80bb0d1e 0x19140fe864b0b1e 0x152c349862f06fa) (w 0x1164230842f0aa2 0x276c53183290ff2 0x279454789eb0182 0x297205dc58d0b22)) (q (w 0x1dfc1ec82c10bf6 0x1c6437c86fb0ed6 0xfcc0fe83ff0e2e 0x2a5c31784fb094a) (w 0x192c35486a70b92 0x1826080869303fa 0x17ec34f82790bb1 0x2a5a2ecc5c70d8a)))) (q (q (q (w 0x1ad63ec86f70e2a 0x19140fe81010c12 0xffc518460986fa 0x77c0d081dc8df3) (w 0xf6416085d90df2 0x1c0437b878d0ed2 0x147c35487d70fb2 0x1a3c19584a109f6)) (q (w 0x2ec064860906d2 0x109c217846108b2 0x18bc349854b0ff2 0x16442c685510cca) (w 0x27ac3258a8f0b1e 0x19144f281fd0182 0xca44ed8a6306fa 0x1c043c68a308177))) (q (q (w 0xe9c1e483d50ece 0xf3c2a886df0d76 0x8dc49441a183fa 0x1a9c30882f70657) (w 0xf6416085fb0b92 0x19143a787670fae 0x80c401454b86fa 0xf641d382c703ba)) (q (w 0x10c4494460987aa 0x1ac3b587d10e76 0x2c401480188def 0x18241018137015e) (w 0xf6416388030582 0x34c2828a3a8c13 0x17ec2e48609108a 0x1ac37b83d90582))))) (q (q (q (q (w 0xdf411482451512 0x152c3f2878d0c8a 0x1ac218454b83fa 0xffc2a586de8c13) (w 0x16442c6805707da 0x116422e8a8f0aa2 0x27941e7840908c2 0x29422a5ca630182)) (q (w 0x1a3c3ed83690e2a 0x147c354849d0fb2 0x2ec0c880d30a0a 0x1b140d0862f0d26) (w 0x163c1ff86650a96 0x192c54785510b22 0x1174217842713d6 0x3044f281fd0812))) (q (q (w 0xda6531864506fa 0x2ec069806b02ad 0x11742c886650d76 0x1ff22a5c9e503fa) (w 0x640178033015a 0xbdc16c8639090e 0x292c20e82650bb2 0x1dcc3ac82c700d6)) (q (w 0x17ec2e486ad0fc6 0xe9c160854b0dbe 0x1c543bd83d507b2 0xffc33282290ed2) (w 0x163c2c6805707da 0x192c54785510b22 0x1164217842713d6 0x27940fe83cf08c2)))) (q (q (q (w 0xfcc531864506fa 0x289c494426586d2 0x1a4c30681a10d8a 0x1f6c3d687d90d52) (w 0x16441ff866504ca 0x102422e8a8f13ca 0x298c322837d0182 0x10c2132c36907e6)) (q (w 0x24a40358a4b0e7e 0x141405d81a10d8a 0xdf41b483f304ca 0x199412280c114c6) (w 0x1174547859107fe 0x31a05dc9e50812 0x68607280c182fe 0x224c132c6c51131))) (q (q (w 0x276c10280bb06d3 0x152e1e186ba8177 0x155c0648a3f0f51 0x1ac29089cf0bb3) (w 0x120c325832f0982 0x15c1f684110996 0x7cc28280bd1122 0x225c44889d51056)) (q (w 0x120c26586910652 0x163c1f682290822 0x192c1028a8f13ca 0x15c2c689eb0176) (w 0x1d5c4eb40bb8cca 0x157205ec6450fc2 0x2aa102c3d71332 0x6141e6432980de)))))))) (q (q (q (q (q (q (q (w 0x192c348418582fe 0x1f9439b44c189ae 0x1be628d84a08def 0x286237dc65f0f25) (w 0x28b417b4701875e 0x19141be81ef0e2f 0x1cfe24184c28e77 0x1d461f6840913d9)) (q (w 0x1cea178c2f11411 0xcae16d83af0656 0x1e9c23687a50ab9 0x1cee16383d90ede) (w 0x82442288030a0a 0x1d4e466837d0402 0x243c27a81010df5 0x279c31c475987fe))) (q (q (w 0x7540ee80c50976 0x1042062c27d025e 0x49423e82f1085e 0x91406284f50eb2) (w 0x163c02b83ed0452 0xb6c4a082f30aa2 0xacc15a827d1166 0x3140f08752818b)) (q (w 0x974466832b10c2 0x8a41a483511166 0x1a8405d80570cca 0x2412062ca4114c6) (w 0x163433280c50982 0x261c3cc40c58176 0x2a2178c52d084a 0x1f4194432b856a)))) (q (q (q (w 0xd461b2839e8653 0xf621b2c69d0a95 0x147c250439f858e 0x314364875a8977) (w 0x314362885c89eb 0x163e26088fe8a97 0x58610081610975 0x12843f284fb1451)) (q (w 0x56608081591522 0x28ca0b0c16103b9 0x58225dc3af03de 0x23fc0ac8411084e) (w 0x1a4c34d84bb0a96 0xad415986bb0c5e 0x914347868904ba 0xfb41ff86650452))) (q (q (w 0x2ec2a8859100ae 0x31436286450d42 0x13d418d8a6306fa 0x2ec2c686650b1e) (w 0x163a0acc0c50d8a 0x58605d858d0cca 0x5640b083491159 0x242c06286c50176)) (q (w 0xfb451b80c50d8a 0x274435d415980ae 0x9fc159875113c2 0x1304241834904ba) (w 0xfb433282290c96 0x15442c8858d00ae 0x2ec2688a630d42 0x3140ac89e90812))))) (q (q (q (q (w 0xd3c3268690818b 0x5861a7836882b3 0x297a062c0c50176 0xa641d1427f8726) (w 0x31426089ea86d3 0x2ee05d86650b1a 0x3161d082790749 0x251a12ec22904b9)) (q (w 0xe9648e83a18db2 0xfcc24f44118176 0x13d624184a28977 0x152e1c181f107b1) (w 0x1b142c7c6c7122d 0x104605d84110d13 0x1d461a4812d066d 0x1d4e32584cb0d21))) (q (q (w 0x22223acc2b50145 0x51a3bfc64b0c9a 0x16023c6c0150022 0x76a3c9c4b50c26) (w 0x25c05847998142 0x5d40bb87268f4b 0x5de329890082eb 0x1eb613a82790799)) (q (w 0x1f660048007028d 0xe8a3f0c0830371 0x14cc25f47f986c6 0xb9c5358a788a67) (w 0xba412083108ffb 0x15c19c482b84f2 0x184c2c2483780aa 0x22464b2841c9113)))) (q (q (q (w 0x5ba44bc2b304bd 0x20dc44b49658092 0x4d42628339066e 0x5c40168314912f) (w 0x1e9c3d8497781de 0x1ee63e487b8930f 0x225e44b813513a5 0x97a37bc6f70f69)) (q (w 0xcdc11482ad0262 0xffc2ce47b5866a 0x13142c68338939f 0x1eba4eac13513a3) (w 0xd8c1b447af8f92 0xafa1b4c3150626 0xffc2cc49d7812e 0x95c19a49db848a))) (q (q (w 0xdae0c0836a93c3 0x278e33783bd0669 0xae015802d061d 0x24124f2c4031215) (w 0xabc4de49e789aa 0x27a60258598937b 0x120c4f6c0f30945 0x1bcc0024a098ca6)) (q (w 0x28a633585948de7 0x2172516c25b0671 0x772518c8ad023e 0xd8c1e64a33812e) (w 0x270e1e389c2946f 0xcd251dc27d0745 0xacc19c4a3f856e 0x160a159c2e712b2)))))) (q (q (q (q (q (w 0x19cc4f045838ad6 0x294633989589483 0x28de4ac82b3146d 0x129a52eca6f0629) (w 0xb1c3ff4a5f8a6a 0x29be363894694d7 0x1dcc3b84a898db2 0x2a4615a81dc8ee3)) (q (w 0x6e254dc9c312b1 0x15ac2c24a9d8062 0xa4c1694a9f8806 0xacc50e8a369543) (w 0x2a6a50ec2e70626 0x196c54f4a9b8cde 0xef43378958953f 0x261e4c3871a9547))) (q (q (w 0x2a96024804f0151 0x128a553c0530669 0x4b40b54aa9805e 0x2ab632b894a9557) (w 0x2abe173812d1325 0x2ac6018829b0481 0x2ac23acc04f0eb1 0x171c34f4ab1844e)) (q (w 0x17c62e185f08d3f 0x104a2f6c5c30bd9 0xfc42b6441387da 0xff61f583fc8adb) (w 0x105212fc22904bd 0x170c2f7441587da 0x175e2e085d68b87 0x9022e0c5c10ba9)))) (q (q (q (w 0x89c1214241844e 0x8fe113823e8487 0x1baa2eac64d14f1 0x193450b45ef8cd2) (w 0x1d4e33387528dd7 0x2aba50bc33f1545 0x13345044a798682 0x26f611389bc9413)) (q (w 0x94a2e8c5b90ba1 0x89417242538446 0xb961f183f8844b 0x1ff21fcc5bb0bb9) (w 0x19a43a845dd8686 0xca610883288ea3 0x2a7a3fec65313d9 0x196c4a849ed8b46))) (q (q (w 0x254e32d895292a3 0x2a1a513c647144d 0xa044154a87823e 0x27f621989fc9057) (w 0x225a4eac67113a9 0x1bbc00248978636 0x1b9e37380048ddf 0x9ca002c6ed0009)) (q (w 0x1d1413946ed8e86 0x9ce3a482728e87 0xd82112c74d0449 0x1e1421243618ec2) (w 0x1d263c484248e8b 0x13aa212c78b0849 0x1f2c30c44eb8f2e 0x19863e686608c33))))) (q (q (q (q (w 0xd82395c7e50e55 0x1f6c27543618fca 0x1c1e3e4870689d7 0x1c6a30cc7d10c31) (w 0x1e9c396471b8f4e 0x1ca63b987288e5b 0x1982376c7d30dd9 0x1f5437346618fa6)) (q (w 0x1d0e3ea87428dcf 0x1cc23a2c7d50e89 0x1f3c3ba47318f9e 0x8963e782248e9b) (w 0x9ca002c7c50009 0x1e7438242738f8a 0x1c363ce870c8e0b 0x1e6a38fc79d0e3d))) (q (q (w 0x1e7437747618f3a 0x1d263ce87488ddf 0x1cd2390c7650e41 0x10b400c47358eca) (w 0xfbe1f78018885b 0x621f5c3eb0031 0xf8400c476591ca 0xfb61f6801887c3)) (q (w 0x621f8c3f10031 0x10cc00c44298852 0x1dce46e80188867 0x623bac8d10031) (w 0x23c400c4785916e 0x1e2e47a80188f13 0x623cbc8e90031 0x227c00c479b91aa)))) (q (q (q (w 0x1e9e47080188f3b 0x623e2c8110031 0x1fd400c47c991b2 0x6641980188f97) (w 0x10d200bc0170869 0x4c21a400d801a 0x10d6116856c8027 0xf822b6c8770ec9)) (q (w 0x8b41f843e190d2 0x177632685dc87e3 0x1dd23b2c8730ee5 0x219c3c2477390d6) (w 0x1e2644087888f0b 0x1e5a3c5c8850f15 0x21b43cd479790f6 0x1e76432879c8f37))) (q (q (w 0x1f123d3c8750f4d 0x21bc3e447c59012 0x1f2e3f687ca8f93 0x27f200cc8290031) (w 0x19d444b47cd8c4a 0x8dc4d882f68f9f 0xdec1be88428fa3 0xb7c16e8a068fa7)) (q (w 0x1f5617a82f9046a 0x29743edc02d0481 0x25743e847e5862a 0x23b23e8c647137e) (w 0x24ec0068013002e 0x4c409383ea8fdb 0xebc08f83228feb 0x14bc29b80129023))))))) (q (q (q (q (q (q (w 0x20ce4e189ac9053 0x16e414584430e4d 0x2912421c5730aea 0x12cc2588481080a) (w 0x21b61d788b290d7 0x223243bc5ab1251 0x16ac493488d8b56 0x227e4e282f6912f)) (q (w 0xba445bc0350621 0x2ac40dc482b9056 0x1a9246ac30f11a3 0x25744b585730c1a) (w 0x289421048d98c86 0x9241278a0691bb 0x239614e824091c3 0x20ae174882b0625))) (q (q (w 0xb2616682c90505 0x160a166c0e30ee5 0x14942ab4583849a 0xdae174836a91d3) (w 0x23c60aa831d04d9 0x886111822104d1 0x4e62458139018d 0x122e071817f05d6)) (q (w 0x23c63a0871d11e1 0x1c3e09180050e1d 0x23d608282e30645 0x1fb24d8c33f14a5) (w 0x185c19149c58a7a 0x324117831693fb 0x2a0c0ab826f144b 0x143854a9f941a)))) (q (q (q (w 0x1c2e1498240800b 0x17f634085fd0d05 0x542340c03907f9 0x1d1a551c1050196) (w 0xea41d688f10dd2 0x1dc41ec837f07ae 0x1c7455187410442 0x2abe12685848dd3)) (q (w 0x1282478c06b11e1 0x32c3774ab381f6 0x4c00b8784956b 0x92c1924785801a) (w 0x34009878a956f 0x4240aa4ab99282 0x8f41514abb80b6 0xecc1398762957b))) (q (q (w 0x15ac12943b386b6 0x113401983fc957f 0x194c07c81b9094a 0x2b0e2df86a49583) (w 0xddc562c6970d51 0x2b1e28687ec86ef 0x2812564c5190fd9 0xb9c1ab4a058212)) (q (w 0x9aa565c30f062e 0x1c7402d81550086 0x942bb4acd8e82 0xb9c19f8312959f) (w 0x275e1e289d695a3 0x292a012c02502ad 0x15ca569c3e507c6 0x8943a345bd8b7a))))) (q (q (q (q (w 0x18542c2422586ba 0x281650282f086bb 0x2b0a56ac23904d5 0xa243564ac38b72) (w 0x2b161b98ac495af 0x172c21c8a570d49 0x1600280da8d4b 0x295e47f86cd1209)) (q (w 0x2afe1358abf0ae9 0x2b6642685471199 0x161256dc22f1595 0x1840124add808a) (w 0x55405a86f2804b 0x98e131823902ae 0x2b7e328839715a1 0x2b72570c71d152d))) (q (q (w 0x8e45674add8086 0x19441cb8a52959f 0x2aec1314ae3867e 0x2b9624184a484c7) (w 0x23bc47386bf11e5 0x16f62dc85bc95cf 0x12574c469083d 0xe41f54aeb816a)) (q (w 0x18141d5812295db 0xf5439787330e86 0x15dc2b586a304a6 0x184012826b0aea) (w 0xf52001c5bd0006 0xf522bbc3730756 0x24a2399c31d0d46 0x28940ab4aef8d7e)))) (q (q (q (w 0x289638e805b159a 0x2a5a45dc05b1175 0xa2c56b4acd8202 0x2bc6234855a95af) (w 0x2bce35d85df0dc1 0x2bd611c806104dd 0x2baa57bc06b04dd 0x9b40aa81570086)) (q (w 0x2be603582218442 0x2bee0ab8a7b04dd 0x55c13780c915b5 0x120c07c84a495b7) (w 0x23464688aca95fb 0x882576c22715d9 0x1d0456d4aff95ea 0x1e1256dc14d0e3a))) (q (q (w 0xec41eb4785918a 0x2c060858324918b 0x2c0e251844b0a3d 0xb3c165882b0505) (w 0x75c0d380ae960b 0x254009854508e2 0x11c405741a7827e 0x91419e4b078132)) (q (w 0x25540aa4b098202 0x16c42fe4b0b8aae 0x2c3e2d685fc961b 0x2c4616182c50e95) (w 0x2c4e2f182570b29 0x2c5648786cd1215 0xb14002822f0005 0x2b6c5128acb0586)))))) (q (q (q (q (q (w 0x1dc432182f3029a 0x2d43bd895d0e82 0x1e0c38e815502ae 0x95c22a84128007) (w 0x6fc19e82f104aa 0xdb41c783d5078e 0x55408084c70006 0x10843c187710e3a)) (q (w 0xb9c33a85210aa6 0x1ac27e85010a0a 0x1cc05180ac95b7 0x2004101818f001e) (w 0x9e414984270856 0xff4233846d04ea 0xe421081b70482 0x234456580031562))) (q (q (w 0x2494475887d029a 0xfcc45782e71192 0x3e4329806b15fa 0x243427d85051082) (w 0x1082001cb0d1202 0x9aa4f9c55b13e6 0x28340aa82631612 0x98e2bb876b1506)) (q (w 0x151c0a082031465 0x2004393826310be 0x19d443e82c7058a 0x24e421283c7054a) (w 0x283457f426391d6 0xa961ec876b1506 0x2b6c131846913e5 0x24e443e887f1296)))) (q (q (q (w 0xb9c46488eb1276 0xfcc27e8501115e 0x194c241806b15fa 0x13ec282884101f2) (w 0xe3c1528901121a 0x2104035800306da 0x24ec43f82f30a0a 0x2c34464892511d6)) (q (w 0x9405a80da8007 0x1ac46e815502ae 0x1ea438e82f30322 0x25ac5628b110e1a) (w 0x24e4321855d0f42 0x14ac393426390fa 0xf542e58695076a 0x21041c186ad0d52))) (q (q (w 0x2b14139876304c6 0x1ea43d0877112d6 0x23ac49c887d0aba 0x2b6e16282c30c86) (w 0xbc456289850aed 0x2a9453649858e4e 0xa8a57fcab10166 0xa0c3f680830ba6)) (q (w 0x60404b809915fe 0x80c0ec833d03ba 0x149442f81410792 0x534235898509c6) (w 0x24ec49c887d10fe 0x2494321894311d6 0x252c173890d0cea 0xb1416182c10a42))))) (q (q (q (q (w 0x119c58682c71002 0x1d845884aff88ae 0x6740de835f0a5a 0x1f8c3b8872907aa) (w 0x108c2e5843f0d5a 0x6f61c184570c86 0x240438786531449 0x5540ab80b501a2)) (q (w 0x1aa403587e30e3a 0x6f44c286950a4a 0x115c57f88410706 0x21f416182c515b6) (w 0x249432188eb1272 0x6f658688af05ce 0xf6457a838315f1 0x1dc438e87410847))) (q (q (w 0x23ac179855d0f52 0xed63b183b4887f 0x1f42e982cf1579 0x60447687ed0506) (w 0x76404a80970132 0xf2410184e303ba 0x217c178848b0282 0x23ac49d893910fe)) (q (w 0x14b6290894b121a 0x2a7c393876b1189 0xa9432983730702 0x24e443e82f31202) (w 0x644296852511d6 0x22bc21f845705ce 0x1dac0bb8a9e8a5b 0x14b4420838307b2)))) (q (q (q (w 0x1ac235846d1002 0x250c49281bd087e 0x5de58688af05ce 0x2a420decadb087d) (w 0x198221fc38f0406 0x1ec20987030af2 0x210428f819d084e 0x120c57284c7087e)) (q (w 0xfcc2b789010c32 0x1c3c01e8045083a 0x2d413582250472 0xf540aa8157048a) (w 0x1df419e83070612 0x1dc438e87410e52 0x1f740a083c91326 0x13a4354885f0fc6))) (q (q (w 0x138c27386950a4a 0x2004035846b130a 0x154416382c3058a 0x24e443e887f05e6) (w 0x190c35088eb1276 0x22bc173890d0cea 0x115c1b685211296 0x2d45024045837a)) (q (w 0x5540ab8af50d2a 0x25ac5418a0d0d52 0x1ac23587690ed6 0x6f422b804507b2) (w 0x24e443e817706da 0x2c34492864311d6 0x162c566833c808b 0x14f43f684750bf6))))))))) (q (q (q (q (q (q (q (q (w 0x18e421a85df0d76 0x240422a86530906 0xe9c2e485cb0e4e 0xf5435686930d2a) (w 0x19d4475893b1416 0x1dc44a588af05ce 0x200416087a90e3a 0x25ac56282c3058e)) (q (w 0x249432185570f42 0x1ee162887d1272 0x2d4091800101b5 0x8e40128abe8247) (w 0x2d40918abb01b6 0xe0c035815502ae 0x1c34302872f00f6 0xb0c1628b110e86))) (q (q (w 0x243449c887d05e6 0x1ea43a0871d1286 0x1e844b58ac512ba 0x249432180450aae) (w 0x1c743a08423161a 0x1142ab87a90ee2 0x2c3449288eb05e6 0xf5c4fd826c808b)) (q (w 0x2324001804480f7 0x1ccc1354003961a 0x55c5758239159e 0x1d044ae88bb02aa) (w 0x1e0c3bd87710e3a 0x2bf41f9806b0842 0x154c48088410ca6 0x21f417984fb0a0a)))) (q (q (q (w 0x66a022c64311d6 0x1c7c377817d01a2 0x2b143548b110d2a 0x25ac4a788bb1546) (w 0x1e843b8871d0e52 0x210406dc3830f52 0x24e443e855d04c6 0x2912091c64311d6)) (q (w 0x41418e874715aa 0xf5445d81550752 0x1f8c3b8871d0e82 0x2ca0bbc6430d52) (w 0x14640d38ab114da 0x194c07c88d11596 0x2104480817d8406 0x217c0bb836d0706))) (q (q (w 0x261427186950a4a 0x48c233845708d6 0xb0c162880100d6 0x24e443e82c1058e) (w 0x190c4a188eb1276 0x23240018045029a 0x5de5868925121a 0x261417882471601)) (q (w 0x184430386950b9a 0x25ac35286a90d5a 0x1d9c3b4896712ba 0x67622b864307b2) (w 0x1c743a086e90441 0x157446e87a907ee 0xeb403d41bd80d6 0x2c140be4221848e))))) (q (q (q (q (w 0x149442f89010ca6 0x2104110898509c6 0x20041b683830702 0x115c235846d033a) (w 0x5dc03581bd08ce 0x21f443f82f3008a 0x2434475893b1272 0x232449286431286)) (q (w 0x534001831b06ae 0x4140bd4045961a 0xd8454181550216 0xb841ea87670ed6) (w 0x5de1b986970752 0x88415283810e95 0x109439081771622 0x1ac4f984690e92))) (q (q (w 0x194c07c8ae507e6 0x140427e89011082 0x21f417984fb0a0a 0x13aa0bbc8eb1272) (w 0x5e411c80251322 0x42c0828695148a 0x1ac23481550e92 0x36c3a386a50e3e)) (q (w 0xb0c16281231622 0x2574475893910fa 0x2b143d4871d1176 0x190c2ab87a112d6) (w 0x23c41eb402582ee 0x155c3d48771004a 0x2434492804502ee 0xe0018b0d1192)))) (q (q (q (w 0xa012c62d0d75 0xe58689250b5e 0x2522022c9ff0ab9 0x91413540db8d7e) (w 0x2a0c3b583d4820b 0x5de0648a748247 0x252a0bcca8502ad 0x250c001817b81b6)) (q (w 0x19742c14003961a 0x1c64538842082fb 0x85428c8ac0833b 0x1b344a541bd872a) (w 0x2c34110c943042b 0x3e456840038006 0x2b2112c653072a 0x2b1a0e3c0b3038e))) (q (q (w 0xe542418ac1037a 0x10b403e80ae84c7 0x14340d3809908e2 0x120c5608263037a) (w 0x122c1ca893b10fe 0x217c400890105a2 0x7ac0fd88411192 0xc0f081f303fa)) (q (w 0xe586890d1286 0xfb434f83670bb9 0x18e40a1813b0f9a 0x1b4436284c3097e) (w 0x199c32684830996 0xd9c41541a785ce 0x10d431c84f30d3e 0x1d4c36886c50b66)))))) (q (q (q (q (q (w 0x6f6333864d0906 0x1284251844b07f9 0xa9600480e704c7 0x11c428f82030155) (w 0x69a168c42f0132 0x1d4c0de85b3086a 0xcd2178c2e70686 0x8a413d8281079a)) (q (w 0xbc42e281a684f7 0x9ee13d8905034f 0x9ea178c98702ad 0xd0c17386670d8a) (w 0x294c2ee824084f7 0xf5a183c3430c9a 0x264c482436182f2 0x9aa211c2e70686))) (q (q (w 0x69c211443f94f6 0x9ec0a089d30282 0x1540a241a78686 0x132c15284c3097e) (w 0x9ee333864d0906 0xc0d3814d1142 0x128c1f9841c8847 0xfb438c80fb14e2)) (q (w 0x40409f83ff02aa 0x132c15284c3097e 0x119e333864d0906 0x21942d784231142) (w 0xc03581a7114e 0x171c2e28638834f 0x199c3268483037a 0xc1a0dec34305ce)))) (q (q (q (w 0x108e2f78a370f5a 0xff20dec1bd13dd 0x112c340448b801a 0x128c225848a89c7) (w 0x6f454c44eb8942 0x119a0d3c003034e 0xc6c13d88850b5e 0x6f63628929029a)) (q (w 0x27da279c75f0f79 0xc7a296c5050706 0x27ba2b7c15512d2 0x69c0358003037a) (w 0x250400b8ab8837b 0x162e085856e8b07 0x127425184fb0bb1 0x214a2e3c4830996))) (q (q (w 0x171c2e4c9050a8e 0x181629083af0bb3 0x18142b7810b0bb1 0x17661f985210c9a) (w 0x131453883ff148d 0x10a40ab813f0e32 0x13ac24580c901f6 0x2504430853f0a8a)) (q (w 0x171c15286c5110a 0xebc2e484830996 0x181629086670c9a 0x14fc525817709d5) (w 0x250443083ff08ba 0x120c26586c5098a 0x5de333864d0b92 0x186624184cb0941))))) (q (q (q (q (w 0x15bc080810b02ed 0x176600185d90c0a 0x1986494854710b1 0x42c33046a5875e) (w 0x17662ec86a50ade 0x19342e383f30c09 0xebc2e486a50a42 0x1e2c07d84ea8b93)) (q (w 0x218409f853f0a8a 0x120c26582a502ee 0x193429085c707e6 0x1c1458841779282) (w 0x70c1eb85770126 0x1c4c541872b0ed6 0x298c0bb810b02aa 0x11b423486c5127e))) (q (q (w 0xfcc2e485af13e6 0x24e32685210b8e 0x27bc04986c51251 0x176412582470446) (w 0x1b1446640938006 0x1ac001809302ef 0x162a049c1bd034e 0x26642ab41a7875e)) (q (w 0x14fc2a28784837b 0x162e0a089928447 0x119e43d846710b9 0x18e419a86b7128d) (w 0x1d4c2da85890b1a 0x9ec25f82e70686 0x19340a684830996 0x29ec0aa427b8cce)))) (q (q (q (w 0x119c0dd827a8b13 0x24c0358a5b11fe 0x3ec375427b8006 0x27440a1879715da) (w 0xd0c3a985b50b8e 0x132c15288ad05ce 0x199c32688ff0906 0xc13d852100d6)) (q (w 0x64c2ab44678126 0x1dac3d181c107aa 0x20fc3898a830e56 0xebc08580f902aa) (w 0x14f42a1885d09d6 0x120c49b85210a8e 0x193447f84cb128e 0x119c03588c70006))) (q (q (w 0x11e2049c27b0126 0x724055419388b2 0x14142ab41c983a6 0x8ac113831083a7) (w 0xc36d809284f7 0x119e31883148623 0x24c2c6c6c9128d 0x156a049c3110006)) (q (w 0x2aa188c15712aa 0x1f4017809908b2 0x88c1fe8785097e 0x128c30c844b0a1a) (w 0x193424184cb01f2 0x21343f888b90cce 0x7ac0fe81e112de 0x3ec00c422383f6))))))) (q (q (q (q (q (q (w 0x288411145c781f2 0x2aba049c0930006 0x2ac40d742238cba 0xb2c05745c9862e) (w 0x5c00987968bb3 0x259c1914605926e 0x39c2e346618ece 0x164c15b825c8b8f)) (q (w 0x171421a46a58b32 0xcee19d826c886b 0x6e22e2c8b70625 0x1b1400146b7810a) (w 0x2ba001c0931216 0x2782374c2cb012e 0xe3c1894703878a 0xc487470581f2))) (q (q (w 0x116c2e140038126 0xfd42e585708127 0xebc191470d8c86 0xfe42c0470f8216) (w 0x42c1d781c28e3f 0x1c863e183f88387 0xa60588029015d 0x12fa394c52b0ab5)) (q (w 0x181c33c472b8a7a 0x10442ca46799416 0x1a9a208c6630b26 0x192c251473386fa) (w 0x1d863398a2c8e87 0x27a23b1c04b0825 0x262425947858092 0x17dc0c947cd8aae)))) (q (q (q (w 0x10ac04782af015a 0x153c3d6821f079a 0xbb419986b9039a 0x20dc205805700a2) (w 0x64e24184c50986 0x190428283890cf1 0xbb63078a0a855f 0x1a421e6c06f02e1)) (q (w 0x272c262440b8b66 0x1174209482b826a 0x5ba45bc4c31143 0x231603682090256) (w 0x5c2468c0390481 0xc3a478c16b008e 0xbc01c817107ba 0x25a630787cc92ab))) (q (q (w 0x297412049859416 0x2ca4c4c315130f 0x121425249918106 0x274e32983129397) (w 0x1652444c88912a1 0x156a05dc5930176 0x59a4f0c1ef0a52 0x2a24f4c0e900de)) (q (w 0x28fa4f7c097055a 0x120c26249f38576 0x19a455385ee93ef 0x100c25849ff85ce) (w 0x2896029825e940b 0x2342516c98d0b09 0xb241ef4a3794ba 0x13244d5420d841a))))) (q (q (q (q (w 0x258c4e387928593 0x1e4e156825e87bf 0x2a251fc14313ed 0x7440d84a47852a) (w 0x11fc3e641cb8396 0x294e27e852303a3 0x29d61c08ad707b1 0x19f253dc1130969)) (q (w 0x1b644734a918cae 0x127401b84a0953f 0x542553c64b1547 0xbac5764aaf8e3a) (w 0x2ae6252830f0626 0x233a54fca9f11ad 0x18f44d74abb89aa 0x2af631e867c935f))) (q (q (w 0x239a55fc65915ce 0x2afc44e4ac78d7e 0x2afe56388ee913b 0x25e624184cd12f1) (w 0x2b1e00b800d07c1 0x1312567c5ad0cfd 0x146c3584ad18ce2 0xf8c50d4ad58c9e)) (q (w 0x1bfc3d94a1b87d2 0x130c22e84c495af 0x199c26584c295b7 0x2b9e1a7831295cb) (w 0x2bae47986c511cd 0x2bd632485170c31 0x2be6250844b0945 0x23aa57ecb030941)))) (q (q (q (w 0x23ca44ec89d15d6 0x10244b04aeb8d8a 0x2c062a18ae495ff 0x2b9a581c66107a9) (w 0x120c4674ae78c9a 0x12fc02a84c2960b 0x199c24184cb1613 0x1cb6396875c962f)) (q (w 0x42c38783af0382 0x1c3e31684108383 0x1d7616d864505f1 0x133432780ed0df1) (w 0x18f433f46f98906 0x2c6e24384a09633 0x238e4718013158d 0x13e2563c10102d1))) (q (q (w 0x159a58ec52f0d36 0x2c2258fc515040e 0x3841f04b098912 0x2c8e3238a1a9643) (w 0x1862590c0f11641 0x2ca592c64b01da 0xf52593c475010a 0x14a42ab4b2983ee)) (q (w 0x2cb620984be9657 0x26aa597c5b111d5 0xcf24d5c0f3099a 0x12242614b31874e) (w 0x235c294884e9667 0xccc1ed8192966b 0x12c02b855f02de 0x4c43348a3f162e)))))) (q (q (q (q (q (w 0x86c1048b348327 0xf6e33a833c8437 0x28fe31f8657159d 0x239c51f8aeb11d5) (w 0x19045484acf91b6 0x19042d686829523 0xd2444388eb0d07 0x2cd644e8aeb8682)) (q (w 0x238c15785191061 0x193c27681e111de 0x2cd4251849f02d6 0x11742908a09110e) (w 0x4d424184c3098a 0x234c266889d0cea 0xabe46d85ab159e 0x22d4477837d0cf1))) (q (q (w 0x153c47183bd0a2e 0x7340f084fb09da 0x188c199816f093a 0x2c8441b80570096) (w 0x148422e85ab055e 0x282426184c5110e 0x19d42a884cd0906 0x234c59a889d026a)) (q (w 0x233c46d863f159e 0x3b40c98b20855f 0x120c251849d01e2 0x227433a864b0982) (w 0x23ac26888db166a 0x233c56788d3055e 0x236a157ca9f0327 0x2cba1dec59f1646)))) (q (q (q (w 0x18fc33d445d855e 0x23ac22e88db0b57 0x2c1452f445d855e 0x195c46988f3026a) (w 0x64c46b889d08ba 0x235a157c2af11d6 0x64e15781931576 0xabe288864f0939)) (q (w 0x117607986530629 0x1446017803702d9 0x19d4024804b1055 0x20ae215854e8c7f) (w 0x20c633483490981 0x1bfc02c89f905e9 0x1f443d9877b083a 0x135c260859f077a))) (q (q (w 0x8dc34188eb0cd2 0x2cd444e83e307ca 0x194c51b845c877b 0xef444382e701e6) (w 0xef659a8193113a 0x234a39fc6750e7d 0x235e2668837947e 0x5ac31f821900e1)) (q (w 0x221a10cc51102da 0x64c10c80f30d06 0x86659a88d7113a 0xe0c443899f1375) (w 0x18fe1b6889d06fa 0x23ac51f821911a5 0xef431f88b50db6 0x2afc46d8b3511ce))))) (q (q (q (q (w 0x2bac46d421991e6 0x4d441b43bd913a 0x18fe44e821911b6 0x107410d80690fe5) (w 0x1ec44b187810962 0x167c3238a1b0f56 0x1bac2608171110e 0x18fc475866909ae)) (q (w 0x2c8401788db077a 0x49c3fa88d315da 0x86408081350262 0x22741f1886907ca) (w 0x84c0b341938326 0x64e0c988ce8433 0xcf210dc66f04cd 0xf52133c66f0792))) (q (q (w 0x25d419243bd86fa 0x3400b87728c7f 0xdaa341c8fd0026 0x28e41c7836b8786) (w 0x1e0616782cb0506 0x1fce06f80ef0ee5 0x20de28a80850361 0x1faa434c6730669)) (q (w 0xd4a443c1ff03de 0x5c3e2435383fa 0x207e40f800d0026 0x1bd624380e70de9) (w 0x44c32f89750645 0xa0a45ac96312ce 0x34302436386c6 0x14642868605926e)))) (q (q (q (w 0x19b4244872a919f 0x1cae1c386a88913 0x5aa469c0ef14b9 0x48455b44db89b6) (w 0x238e3a586ef11af 0x17b2147c28f0d59 0xbda15ec2bd08c6 0x25ac4df8387051e)) (q (w 0x220c3628878851f 0x27b44c684b08bdb 0xe0c50548798806 0x48c0a848838a0a) (w 0x21c62d788708247 0x23be03584031499 0x19e03382c706c1 0x13121b0c4d70ff9))) (q (q (w 0x27543e748fd826a 0x26ee0f183d48f9f 0x21c42f685fd10f9 0x21c631b83148bdb) (w 0x21f6260862b08b9 0x212a4eac46d0ab9 0x286e2ca89f988be 0x130251bc1eb1655)) (q (w 0x175a52fc6650b66 0x1292150c4510542 0x32425d44518c5e 0x64e0c9880e8977) (w 0x27fa2ebc64b0c31 0x120c57246198686 0x1fce07987f2901f 0x64a4d5c6531355)))))))) (q (q (q (q (q (q (q (w 0x199405d49ff95a6 0x1c0e33987028177 0x2aca54fc4831601 0x85c41b4ab38ca6) (w 0x21f61a7887c906f 0xa92408c65f1021 0x7a40e142a58ca6 0x29ee32f8a7a8387)) (q (w 0x1c12296c1f70a59 0xdc4aa47058ca6 0x2ade3298ab892ab 0x7021efc65b07bd) (w 0x7e403341c183d2 0x274633989d080cf 0x18fa168c42705a1 0x19ac579463f8cbe))) (q (q (w 0x19e631e86789573 0x1da211c3430845 0xb5a03ac075000e 0x166a03bc2d504ea) (w 0x5f216ac5970c4e 0x121c152417d8b4a 0xb5e1a58954854b 0x247a211c6690845)) (q (w 0x15d22cbc5a70b5a 0x166e2b582370c8e 0x169e2f680d11569 0x6e24aac06b1405) (w 0x2b7450342a18542 0xbdc154835b016a 0x2864192826905f6 0xb6c3af87410dfe)))) (q (q (q (w 0xd6e2f6824d0cba 0xd6c134828905ed 0x93416d87410dfe 0x9a400e82fa84d3) (w 0xc6c44e82db0dfe 0x1ecc20b857484d3 0x5f42dd864704d2 0x9342d2858504d6)) (q (w 0xbea0bec56b0cba 0x16c135423b8476 0x258c31f4269849e 0x25cc53d435b92ce) (w 0xbec56b8574882f 0x2be4340463f8c8e 0x195c32d892e92e7 0x15ac20185809407))) (q (q (w 0x54e0898152940f 0x1e2a55ac1070965 0x12d2094c1330252 0xf3255dc65b0806) (w 0x261c22e43cd81de 0x5c24c3c0f30ca6 0x243a55fc4d5043a 0x228a567c8610a52)) (q (w 0x1aea451c6570cb2 0x197c4864ad38bd2 0xaba451c8a3115e 0xf2c3cc42af8992) (w 0x198633083d28993 0x6cc15c829f06c5 0xa7e0ec89a10362 0xae6239846f0019))))) (q (q (q (q (w 0xd8e30f86330949 0x43430fc1e902a9 0x156c21d85568f33 0x5d62f681748877) (w 0x23823eac5ed0fa9 0x17b442148e18bda 0x1b8e2f686e29087 0x1bca373c5ed0dcd)) (q (w 0x17b452246f38bda 0x1bbe2f686ee9343 0x1d1a3a5c5ed0e95 0x17b437647478bda) (w 0x9ce2f682728ddb 0x1c9a435c5ed10d5 0x17b458847278bda 0x162f68004948b))) (q (q (w 0x238a1d9c5ed0765 0x13b42a645ed8bda 0x238e23487268a9b 0x2b7641184cd1219) (w 0x2b7426584d71029 0x1c9c1fa857095bb 0x23dc268881287eb 0x23de26b88fe8ae3)) (q (w 0x13b42a74ae59042 0x2bae377874a8a9f 0x15c633b8add0ae1 0x24ca2f8c5f10bf5) (w 0x1f222fdc6630cca 0x245400b800d0026 0xf641d48a44922b 0x100420d4aed87aa)))) (q (q (q (w 0x7dc0e94af388d2 0x2c0611b82fa83a7 0x1cfa582c3410565 0x148c3c3473f826a) (w 0x270c35d4b118a4e 0xc8c4ce894e9643 0x3ec2524b23875e 0x9144e74b2f8ca6)) (q (w 0x2cde025884a966b 0x2cb259cc24d1431 0x2cb63338b170906 0x289619a8a25066d) (w 0x25921adc11306b5 0x27f453d496580a6 0xabe24182ae93fb 0xa3614682910ae5))) (q (q (w 0x2382148c6230669 0x1ea2b9c2dd05be 0xbda470c1fd00d6 0xe043934b3b846a) (w 0x22262018888967b 0x127a59fc1fd07ad 0xd741904b4181f2 0x13143b181688643)) (q (w 0x258c4e3888886bb 0x222602b84128ec7 0x188c4d686b9094d 0x1b1449b44a78c42) (w 0xff424e49379282 0x6f60de83d89283 0x26b611b864705ed 0xf645a1c9fb04dd)))))) (q (q (q (q (q (w 0x1460288412968b 0x19f25a3c2dd05ed 0x2d2631e867d8caa 0x24de49b8b0d1275) (w 0x2912376c6ed0f7d 0x29141ec47bf8dde 0x8cc162826e9277 0xbbc09b81a08467)) (q (w 0x11042ae41a1890e 0x2682210c46b0842 0x1bca220c7470496 0xef25a5c1070222) (w 0x141453e43bd83fa 0x2d3620289a094fb 0x1572471c4fd11c5 0x20425a7c50108d6))) (q (q (w 0x25d6294811f12ea 0xbda5a8c1211341 0x1bfc1e98a1904c2 0x3021e9c7710ebe) (w 0xad412f4a1985de 0x99c1e481dd009e 0x99c4134b53840e 0x2d4a5aac82d108a)) (q (w 0xa9c1294b538a76 0x24ca129c26b04de 0x2d5e19c86730cde 0x2a6a5acca7910ad) (w 0xd041738b570452 0xe6446a4b57926e 0x3ac1a089c096b7 0x2d665ac88a49383)))) (q (q (q (w 0x21724e6c3411399 0xa0a5aec8ad14f2 0xce41db83b90452 0x27325afc937066e) (w 0x1cbc12949cd85ce 0xdd61ba8b468e5f 0x1d1e1d583b10e8d 0x97a5a3c34b061d)) (q (w 0x118c35d4b61809e 0x614063446383ba 0x8ac1148334818f 0x8c41c282f4830b) (w 0x101402f841c870b 0xd161a289e296c7 0xf525accb59102d 0xa0a0cac197032a))) (q (q (w 0x24dc1c74197926e 0x9fe49b827e8507 0x270a1c7c9371379 0x24dc1c849bd926e) (w 0x270e49b8a1c8723 0x20ca50ec9371535 0x24dc0064833926e 0x4e49b8012801b)) (q (w 0x20a200bc937002d 0x24dc2754829926e 0x122e49b848a89d7 0x832382c9370e09) (w 0x24dc3c0420d926e 0xae649b82b88f03 0x2c8214fc937053d 0x2d6448e4937926e))))) (q (q (q (q (w 0x4f4199488b9116 0x209c53c88449537 0xeb43a54b21905a 0x2d961ca884496b3) (w 0x1aea5b3c3cb032d 0x179631882e90bca 0x1d2a5b4c61105ed 0x1aa21b7c36f06f2)) (q (w 0x7e43f44b6996d2 0x2db620284b496d7 0x2dbe11582270629 0x2b4e33583cb15a5) (w 0x1e36114878d0671 0x2db25b8c1ed0fcd 0xefc0cb4b6d823a 0x5fc14f4b73878a))) (q (q (w 0x38c07a87c4853f 0xedc0cb4b75900a 0x2dde1d381dc876f 0xeda14fc125053d) (w 0x19cc58243b78772 0x4dc09e87c896f3 0xa7e00a829e96f7 0x2df65b98a49032d)) (q (w 0x82e096820b02d5 0x89c43186eb10fd 0x4f409b88ec96ff 0x2aec4c689ec9703) (w 0x286e50d8598931b 0x84e10984d902d5 0xb9c52e8b5f1385 0x2e0e306884296bf)))) (q (q (q (w 0x2e4003813101fd 0xc4c1c8836881ff 0xaf615e81da8723 0x2e16092812b11d9) (w 0x1fb22f1c5e30b29 0xdaa5c3c46f08e6 0x27521b5c1971472 0x28b453d49d583fe)) (q (w 0x2e260898150945b 0x2aea5c5c5410fd9 0xa0c187478f8f1e 0x26845884b8d81d6) (w 0x23043648932971f 0x2e4e0f587cc9723 0x2e562848515002d 0x1aea5c9c5291725))) (q (q (w 0x224453d4b978bd6 0x6760ce81549123 0x404086899310b9 0x2e2e2a48b8a9733) (w 0x10925cdc1250f2d 0x4943c54b9d9696 0x181c5054b9f8256 0x2e8e53381509743)) (q (w 0x17425d2c2450649 0xf0c52446ed8dda 0x2e9e4d087469493 0xf525d4c3c50679) (w 0x7a40a8417982f2 0x196c32f88a89757 0x2ebe0c181b0975b 0x2baa3a8c3c90ea1))))))) (q (q (q (q (q (q (w 0x2d625d8c3a9075a 0x4345d54b598752 0x92c20286fa9757 0x9141ff86fa9767) (w 0x1a925dac5950b26 0xadc19949f993f2 0xe161c287d4856f 0x21ca04ec09d032d)) (q (w 0x16b440c47d58b5a 0x2ede04c80aa8b5b 0x6125dcc0350485 0x299c17a41858776) (w 0x2d0e1638b429777 0x2ef62ef85e10b05 0x20e23d2c2cb0f49 0x9142184bbf83e2))) (q (q (w 0xf0c5b3405980b2 0x170c0418bb68787 0x24e1018093032e 0x170e1a4812d02dd) (w 0x552555c3491555 0x1ac1884b6780b6 0xb74393431183fa 0x85e10b80b0976f)) (q (w 0x1c4a5d4c2571751 0x8c417b4bc1916a 0x2ea63398ba89787 0x2eca5e2c06d11d9) (w 0x133439f4bb38242 0x166e2d2859a8e7f 0x2c4a264c5490991 0x19143954b138ce6)))) (q (q (q (w 0x8ee323823a8e57 0x24da503c65b140d 0x132c59649378cde 0x2ce632e8b38965b) (w 0xdaa3c6c22b0f19 0x1914399436b8506 0xa3e322828e8e67 0x17923b1c65b0ec5)) (q (w 0x2dbc4e145e58c56 0xe465b783909387 0x17b20bec23702f9 0x1c47245ed8cbe) (w 0x18c43588637156e 0xc3c328851b0626 0x2af2328c39d01f2 0x168c50346b18cae))) (q (q (w 0x179611585e491cb 0x2e4a06ec0dd053d 0x1ac0a9429f821a 0x281e2d4892c82a7) (w 0x2ade33483490d21 0x5f64e3873d02f9 0x2e4e31286310679 0x28ce5b98a3316f9)) (q (w 0x7625e3c4f30b09 0x7f44024bc98306 0x185437d4bcb83ee 0x28b6089865f145a) (w 0x2e5a5e6c24d1035 0x5a25cbc5490796 0x4f43c54bcf80de 0x2f4e00b885097a3))))) (q (q (q (q (w 0x8b444285df1451 0x341f84a298452 0xbea5eac013002e 0xbee16f81071746) (w 0x1c9a060c4870181 0x11bc2b34ba38586 0x39424389b697af 0xd601a849e936f)) (q (w 0x2f6611582290671 0x94a5edc6d711fd 0x3dc0dc4bdd846a 0xae40554bdf80fa) (w 0x7725f0c183039e 0x2f9629c8be38132 0x2f82139c2730769 0x1d2a103c07d040e))) (q (q (w 0x1e321b8c37106fe 0xa1c1ec4185830a 0x2c02143c37905ea 0x1afc4a143798c8e) (w 0x1afc44943b59296 0x101425b474b9132 0x1b9c397440580ba 0x1cbe0888b668dcf)) (q (w 0x123c6c1110809 0x8c42f64b018496 0xbdc18d889d05b6 0x2d9e54889428bdb) (w 0x252a193c113064d 0x2d9c5488be18d7e 0x2b843d44a91951e 0x169c5ac4ae18ab6)))) (q (q (q (w 0x1d2e548874a96cf 0x2f9e019802f0155 0x362259c47f0965 0x3660c986e30e12) (w 0x4764d0811d10d5 0x4a371c0950155 0xbd222dc44708b6 0x1bba25dc7d10976)) (q (w 0x1b4c48e470981ae 0x2fa616d89ac8da7 0xcd25f5c0e10f2d 0x24a25f6c6290c6e) (w 0x9343b14bef935a 0x259c4b1897497e3 0xb8c05b81c092eb 0x1c4c4b1897e816f))) (q (q (w 0x55453383788383 0x2fce03580d303e6 0xcdc122810110f1 0x23bc4124337866a) (w 0x1bdc2184bf590c2 0x2eec0ab46f793da 0x34e1bd80d31777 0x2f1a539ca73083d)) (q (w 0x184e37d83250c26 0x184a37dcba50b31 0xbd2516ca2d0c2e 0x1ac3cc4ad795ae) (w 0x2f1e12689ec974b 0x16bc11c83f70ae9 0x15d60898a2c8473 0x100c2ba4a2d849a)))))) (q (q (q (q (q (w 0x244a2bac65f049a 0x8dc0694bf7849a 0x196c5164bf983e2 0xebc5e08baa945b) (w 0x258c1ff89fc9757 0x91438982d512ce 0x44c32f856f02aa 0x2f062d4857493fb)) (q (w 0x2fee2ab846b1621 0x29125fec46b0e89 0xdc45764bff8e92 0x11ac281855c86e3) (w 0xeb416183d68a07 0x2caa1b8c3711803 0x2cae4ba879f03de 0x2e22601c2cb032d))) (q (q (w 0xf9c2574b8983e6 0xa5416943e587ca 0x9ee13d8862852b 0x47643581170239) (w 0x2b521f3c06d02cd 0x2d2a150c51b0542 0x1841c6486b80c2 0x2d765ae889295ab)) (q (w 0xdfe1bf82c507b1 0x28fc4918a3f15dd 0x2bbe0788bea947f 0x2d425f5c02301b1) (w 0x23944954b518232 0xaac3904c058b76 0x301447289ed0e8a 0x106c00f82e48557)))) (q (q (q (w 0x1d34588401f883e 0x12b437d401f803e 0x33437944ad87fe 0x39c3c546fb81aa) (w 0x1d1609b8bd08e43 0x29923a6c40314b1 0x1bf441248e5890a 0x296609e833c93db)) (q (w 0x1bba4ddc37b1375 0x120455a4a6581aa 0xf7c18e85868903 0x96c52c431d938e) (w 0x161e05a80d887bf 0x28fc3508a630769 0x7dc0ff87e894b3 0xf644cd89ac956b))) (q (q (w 0x1ff24cdc1f706f6 0xc3c573863712e6 0x11725e8c0f309ae 0x260c24f863711a2) (w 0x3cc5e8839b0d5e 0x1b921cdc4d70c9e 0xd3c1cd46af8fa2 0x5ac0378b9a8737)) (q (w 0x8244628aef02e2 0x260e1228b308dcb 0x2be42868aff0915 0xcca598c4a30942) (w 0x1ccc46148899112 0x4045af488f911e 0x26044e485bc9187 0x16ec32385a5046e))))) (q (q (q (q (w 0x110612384408b77 0x16f648d86d91289 0x245c4c0c6c51239 0x1bfc2f649c99512) (w 0x2f5a2f6c2db0ebe 0x4d419e475f8a72 0x2e6e0ff855a9513 0x130c26285450825)) (q (w 0x8ac11686388987 0x7e40f487ea8a8b 0x21340f387f097a3 0x15c19e41e797a2) (w 0xa4630d82908fe3 0x1ac21882a704dd 0x19d447e42a7846e 0x1676319859c91fb))) (q (q (w 0xeca0a2c0070289 0x1ab21c5c3830716 0x23921d9c6ab0bfe 0x12e420a45ff8a1a) (w 0x55400e8150882b 0xb141c08b44803b 0x1cb454344b983fa 0xfe01f80410386)) (q (w 0x2dc00e8155000a 0x14a44ba8bab0e26 0x1982020c1130cbe 0xe1c5e141c396b2) (w 0x188c31b8af8870f 0x1aae27e84248cc3 0xb2632980f90591 0xfac396c7d50bf9)))) (q (q (q (w 0x239636c88fe8fab 0x78c29485051455 0x2aec27382aa950f 0x25744b189c70e1a) (w 0x29cc38a871308ae 0x15ac2bc84b702aa 0x51a273c4030b46 0x4042734b458172)) (q (w 0x2f5e0fc839e9787 0x17c621384470be1 0x13ce59c84f3178d 0x21ec43f86c51109) (w 0x120c32785449673 0x28a6514887a980b 0x4450d487590ea 0x2c62116c22d0452))) (q (q (w 0x1a646024a1b8cae 0x21d42cf85fc8d33 0x28fc5a4888090eb 0x131258ccb3910ea) (w 0x19d409a873f1142 0xff2262c4cd0906 0x195433f48a195f2 0x168643a85a10c82)) (q (w 0x21ca320c66d0d31 0x1f543fe45a18b42 0x120c26685a110c6 0x2c00a879b0ee6) (w 0x11ac39345a18022 0x2ce458c85a08cab 0x116420945a19012 0x1556295855488b3)))))))))) (q (q (q (q (w 0x4411585c70629 0x171c18b4699844e 0xe9c1de45c790c6 0x1d3c0be87548fab) (w 0xc8c4ce8b3e82fb 0x2026289849e8ffb 0x9ec18a80f90745 0xa04113822b04ee)) (q (w 0xe0c2e3427790c6 0x44115836d06fa 0xd2c22e427b844e 0xb22115c2270456) (w 0x50451942818a26 0xb6c1be8b028593 0x21ce26587428b8f 0x6ba519c6530939))) (q (q (w 0x149c3934b198106 0x2022602c50109fa 0x10043554c0789aa 0x14a44bf8a370876) (w 0x181c30784b48d57 0x272e32989ca92ff 0x1ff2604ca591299 0xc4c5228b5905b2)) (q (w 0x2bb41b683730702 0x44c0aa871b0ede 0x14c4f147fd8cbe 0x14e173833f142e) (w 0x8624e9c0f313a5 0x2d0444c40eb81d6 0x25ac1d94219920a 0x15d445949e38ed2)))) (q (q (q (w 0xbfe33482ff0bf6 0xc3c57c86810e85 0x26e44d646818c9a 0xe7a4dcc9bf12d6) (w 0x25ac5b4439f83fe 0x1ac44a64b41937e 0xaa41d48c0496d3 0xf641ea855d0ab6)) (q (w 0x33411b82fa980b 0x303631b86809817 0x303e26b834f13a6 0x2894459824d1319) (w 0x243c52f827d1266 0xda41d1862908fa 0x128c50481010dbe 0x5b41ee85630356))) (q (w 0x26243f289770072 0x135c1a7864b1252 0x303c18082990736 0x6ac468849e8357) (w 0x6ae26b8c0f0532 0x135c32588a106c1 0x241437e81aa84fb 0x1ab9132)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,99512312578073),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1261025489527685125),(15,446468079780833630306850659425438015209538),(18,9408947493957323702462),(20,7674638256168252850309),(21,846777897163235461),(26,8117540287062857785477),(31,232759023920552554471440326663),(32,16118654181955354913900530910475026457),(34,31435650392705809076453384),(40,126457663250575),(41,1148524020133961863),(44,1333157308117327925),(51,292768062317428753),(58,10201727113),(59,131954281685136),(61,31434469665959508510507016),(73,42207857236267515614818081374884470920),(78,6862963503626974257287),(91,292182261426435133267654123539),(93,9187550532977523703905),(94,15790975927630359339028),(96,64381867651527906635710611),(98,1135012671898681500),(99,42207248647614553676782130088520089747),(105,19647000085756718019190792),(108,1033125766064871882756),(109,1148554260595572856),(110,67103500276667713489936531),(117,68008866570379870677942408),(127,7822243731756700311687),(130,1333157305902202888),(142,983027758704023976657954267140),(145,19647332235236435579551764),(148,1144032513120985220),(156,7932901679850289528979),(162,6715326495144419672197),(169,1261055728110739476),(172,9187586561773535666329),(176,136901614051380),(186,2150128559605231334346751075393563),(187,136905372467264),(188,19647332235236435579535368),(189,136355616096376),(190,1391668916484759605),(194,74356833982059137367040152),(201,548888),(202,11806335077677747380245),(203,102266259734690),(206,31435023095294520595759112),(208,959367336615452819),(211,19647073881740212246355976),(213,1144051205623980084),(222,29319919527907518755242016),(224,10367507066422076629017),(225,67128407373934418065678652638176313366),(227,62870636590030026458628232),(228,62871189992352237745176712),(229,67405731727066671241920652),(232,292183169190877666690411528214),(233,12987070831177568362525),(243,864777999537676313),(258,29319845686888028522807328),(259,557121078272726585324201902213),(261,68010047175525681025196180),(262,477902286077402023408285507729),(265,75263934134592488791523476),(266,136355616661624),(267,68009751991577410062631048),(268,9371936900122884153396),(269,9408965508355497320607),(272,16644579448),(273,13208337187768711561271),(274,959372835784401053),(277,959372835650035865),(278,1108013067185864867),(281,10920940921527000735752),(284,1603345245797105669),(285,11363649242107861958661),(287,12081004709),(288,11544076420),(289,12080947332),(297,732949363142068962167430905862),(302,100067236438150),(303,126455515504774),(305,9002984002601855647876),(306,136905372368948),(307,9408663734191356371094),(308,10920940922624566042631),(313,32038858770779428822024222),(315,76171329606201894363226164),(317,9002970464309477908541),(318,75263491529841504213434500),(319,869298644079460514),(320,1013428127954018461),(321,851279847053607069),(323,96725429056282854917668884),(326,107598678058756990325727277),(327,15385147558008279416877),(328,1103486374659940518),(330,1080969476370210990),(335,35666890761360860283920409),(336,626473226597524858888422400148),(338,118761551470739),(339,10920940921526195445785),(341,7261672121658935789450960589914178),(343,1139534415213011140),(345,9076626847213997645974),(347,8818399452329718177942),(348,1013429776952729733),(350,594283460661206683532781674650),(356,4503227301542266204636248473313425),(358,7822234725107067043972),(360,5111763974927156791759565879345288),(362,1071984270166769830),(363,7969880755084138324101),(370,1459221259950268420),(374,309520072249205632218578780192),(376,1607802660835196936),(378,1387141674136010772),(381,287228385206301860954808418323),(383,1144051211126505497),(387,1121499673590669484),(391,846777897163456660),(392,3579091732649453232148),(396,828761848849604741),(398,8376927353406708660923319938703415),(399,1396149973036613654),(400,7261870196598804012851694345314342),(403,819741999438700567),(404,7674552683927042113669),(405,53199193175658590463164552),(409,855785096552431766),(411,4989943235330579381096770515484759),(413,1589827846287966216),(418,9408708772937214509209),(424,9298023808193998979227),(425,711652310518341665),(429,15237433991081509568537),(430,40878426359450087458638480498427609236),(432,9187437930889862357145),(433,1022438075987951764),(434,9408947493956987871391),(437,77075699505508196780597405),(439,14905446628856040955950),(440,122113314174702019078783005),(442,11363757363134139375652),(443,14020088509750529450013),(444,1387164214124494868),(447,1441187617906622493),(450,51177630859696522518938014278050021382),(451,11363757363133736697901),(453,37782842856461102850752541),(454,10330415389651463372805),(455,105015844151461),(456,4949383369999090273135759551856788),(463,1441205211435073553),(464,17047691489),(466,17047691360),(473,1711436585126035516),(474,16980574328),(475,869299743725289634),(478,96718677692073663508422681),(481,1148522919883980959),(486,65288783476248604302254213),(489,8782575547291691768124030245576754),(493,7932955736241568268438),(495,74357461157846294518292615),(496,80273342496835),(498,1540295950055694403),(499,55616491349509745386070151),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(506,32519705020853701596584455240803633361169395597356),(508,201218077605934),(510,13691822212),(514,3468379716618840883207),(517,75264709168105746958319800),(520,9408961004756541432034),(521,126457663250566),(522,1035947224662728838),(523,10367462027677024051225),(528,106397573658627413568126984),(529,76775976888869405867622550),(530,15053020595190753755202),(532,923326993851793540),(534,932334193106534532),(536,1333121018595950600),(537,986377388634980484),(538,1884387),(541,1585320401457225760),(543,1265568672446185480),(544,262463237744594294381683556356),(552,9261364524271848161428),(556,126457864577158),(557,1076480171736342663),(558,7859141737249454194841),(561,5172633493307947841262007134445718),(563,9261364504478491115668),(576,12618104422856248205331),(580,1148538315999994054),(581,119860593524933),(591,990910679573102740),(595,77078060877924456929353878),(598,421991013448925105511676357043003842814002),(600,1540282755446259734),(601,12618104422856517148694),(603,28412966809682178847457288),(604,309516445471616158100183261192),(605,69292256807205571728209434992437534756),(606,19647258394216945212899336),(608,9187586561773334364313),(609,609136020532996765649718132870),(610,8486470664936548933766),(612,9408771818932743168154),(621,5030592243528567713122289458528404),(625,14832672933),(627,2535556246633138567323417024053256),(629,73752518749803148616515732),(631,292173496603584993958035767328),(633,3800484190579449061429),(634,9002984003701568995476),(641,1585320400316006429),(648,7969880750134456926341),(662,37783433390982034291671069),(665,74357239914028594649227462),(674,1126035163149123747),(677,11806479192864883712025),(678,8265145769249180598430),(679,9371954918371362455710),(682,12986944727638283509791),(694,80273342496875),(695,18740379517029239962648584),(696,136903760986136),(697,262474420603564631530274086916),(698,468430991934283801),(699,11806479192865621934111),(705,139652608147660),(707,1033125767164584837124),(708,1337586683192983560),(709,9408807852679108116639),(710,16712073409),(711,140204444614752),(715,15436030057),(717,1603338098971279413),(718,9076870067984168173734),(720,1335320),(723,14942159953224739758086),(725,66528373178469),(726,83571004743704),(733,4353913543187210223669),(734,138555176222816),(736,138554573168812),(737,75263602088697212062343304),(738,9002857885867424759941),(739,309520675531379683284700364822),(740,604171565363310545109981020308),(744,1639370194458083372),(746,1121499673590669476),(747,1121517267924459668),(748,72845455265533976401526924),(750,1121499673590669445),(753,74357830281905344559308966),(754,77077913330979720920457388),(758,589388335463155137688662010639545270419460),(759,1121500773102297238),(760,5152328797761643523429053203087534),(765,16712130662),(766,991336),(767,1148538315798208669),(770,131956026753228),(772,1333121018595950617),(777,2393581855892118372950695221706774),(780,1121500773102297223),(783,10330469432297236119560),(799,257522057164172478927826354196),(800,1148557007630540963),(808,1139527816062607517),(810,2150175605558518093897895155974188),(816,972894631259168916),(828,309521583664748079435978604576),(830,8121122919),(832,616559429417637401563657314452),(833,119860996194508),(836,17114800224),(844,9002970475858108899356),(847,1144052860663316666),(850,74357498236005667501949062),(853,555399315783679710169441036885409172545561),(855,257522056057354327554863267872),(856,8389599319),(858,209459112779798),(859,66498484090639526938181777),(873,139654957310048),(874,8322482240),(881,62870046294216368882516103),(882,72543519129685479379902609),(883,49183545467200384353816668648668971012),(884,72845455265533977341075596),(885,1121496924677243028),(886,32947139744644019507281964),(887,1823994134176776196),(888,3514653),(889,1842008532686258180),(890,959366236768223379),(891,3800484190578844942344),(892,1139528917520195737),(893,15089733919008555704326),(894,139648245604404),(895,3547445),(896,93696104744499372399837215),(897,8523224525002509770911),(898,64382089111547529435299997),(899,3481873),(900,122406174444905658178486278),(901,11879620740),(902,13134644787616005505101),(903,9408970018003512787175),(904,131951664209972),(907,287221736446443471758726299680),(909,3514649),(910,3547417),(911,7424248315671788772765056908181550),(912,9371905355680884768900),(913,3416349),(914,19275672069133640936976286897315938316),(915,262470492037476332793191841836),(916,12986944721041146249247),(917,14020088513049064284205),(918,1335417),(919,1261055726567235591),(920,3252519),(921,14020088513050138124341),(922,3350823),(925,3579082717203525795857),(926,3481897),(927,999917329071923353),(928,3547433),(929,9187451443338951557268),(930,1144014921337593988),(931,14610298723676822274079),(932,14942340130748496445506),(933,16980017239),(934,12101532543345400250393),(936,9408960974516347199641),(937,1121523864994226360),(940,113260906135695),(941,140204444221504),(942,11363757332347545362452),(943,68010194893606652984156305),(944,8523224525002509566087),(945,15237479035876493942822),(946,80273342496868),(952,3547457),(953,116558031536260),(954,954852191243387012),(958,3449161),(959,16712114228),(960,631422264494694302494345109649),(962,9076843046387410083975),(963,14610298737421724516418),(964,1134987379439861884),(965,139647775719556),(966,423386195876323335),(967,1873554075674099734),(969,126455716831366),(971,131951194325124),(972,10330568530181138620424),(973,963850593599782998),(974,819735405523927094),(978,72845455265533977341075592),(979,1035908187637710950),(982,1144019871287582878),(983,3481957),(986,609136019573626447386241278105),(988,3481959),(991,262463238002862224959869075460),(994,684627416702812184),(996,1008886589873487968),(997,657604719426961424),(998,292183169190877664491052728342),(999,576945348234292206862633156761),(1000,15385052987364913676341),(1001,1134992872366907445),(1002,96721112788409775122980889),(1004,963857191877664901),(1005,11544076425),(1008,66497856833787026402869393),(1010,9002839869819446263945),(1014,1117012568181407864),(1016,74356280566225577106915463),(1017,99516071190662),(1018,7268841412844082880644),(1020,9298023809294114586780),(1022,302330980630506850385819980634238294841200044012675080),(1028,8302007727799953236116),(1031,1121518367436087446),(1032,11437373174605322534943),(1039,981897982155882520),(1044,1148541615004549255),(1045,9371954918370355814558),(1048,1121523864859762841),(1049,77075810226508334890238102),(1051,8301958157414907936913),(1057,3969690553638714945877731433676775144420655140),(1061,117661570228358),(1064,711649014467035166),(1076,8523251547150365376678),(1077,15089828501747556081673),(1078,1144014365272825887),(1080,9002961468658854166676),(1081,9187446939739324186772),(1082,10939736166),(1083,17046642793),(1084,3800484194429417340950),(1086,9187523500931043066009),(1089,309521886338924840860489351197),(1091,711647912471830561),(1092,69520835582720337681768598),(1093,8264573720276410548248),(1094,98964167532596),(1095,114855037223830736656498795),(1096,257517825333517032812936634376),(1099,138546787590249),(1102,1491011),(1103,287221736372624968617094840352),(1105,136353804632183),(1114,15237433991081979469849),(1115,609136020532996765652402487430),(1117,1261038134381191175),(1121,5152341179578116917347605451800599),(1122,7969822189595405721735),(1127,1080985420899664029),(1128,13221855397),(1129,73751264213560905472090245),(1130,66497856883338167377436820),(1131,11437512798288398925831),(1132,126035128867289459990429732),(1134,31435650392705808942235656),(1136,31435650271098722056454169),(1137,20771337609745775726571586984662646828),(1138,16711950548),(1140,12986944727639021322271),(1142,1116972980930379896),(1143,463924093771833369),(1144,7969822190145161560199),(1146,11437512784544503373843),(1147,136905305563289),(1150,7969961829224420925593),(1162,1008926177124515936),(1179,77078245444448234050519202),(1181,122113314174702019414540320),(1184,73752592536779443454705796),(1191,11806208974138932191261),(1192,1540287703718486098),(1193,12618036870511105556559),(1194,10201726985),(1195,29319919527889374464344072),(1196,9076653869361651949718),(1197,6383316631413488566420),(1198,3416421),(1199,12618009843414641926166),(1200,9408812373322977894598),(1201,3383639),(1202,7969822193993922060423),(1203,3383607),(1204,304568916554973918433837842454),(1205,3416445),(1206,3121505),(1207,864776896871931929),(1208,544759509646406076895413289100),(1209,73752444949314404756005012),(1210,15237447501881062907935),(1211,604180027954741832651149353093),(1212,1148536116774953113),(1213,56826191963905616159858828),(1214,93091568025196665124397081),(1215,1540298698364862486),(1216,136905372729440),(1217,9076622340863509913639),(1218,20771581045703950444968154482511970326),(1219,7859141737249454104708),(1220,9002839869819446263940),(1221,3449141),(1222,3800484190580791099414),(1223,9408668240539762811030),(1224,62870636653085369849487496),(1225,9408668240540568117398),(1226,292183169190877664491053039648),(1227,3514721),(1228,2892097),(1229,30528955906382802507399197),(1230,2629943),(1231,84122639171612),(1232,1787965337157812228),(1233,15237542063728671211558),(1234,9002970478057333629075),(1235,62870636653085369849487502),(1236,8121139301),(1237,990910129817165977),(1238,1387164214594281522),(1239,8389599287),(1240,9002880406064719110308),(1241,8120623157),(1242,86321931657268),(1243,1139529467276009619),(1244,126035128903316607137710133),(1245,11806208975238309601309),(1246,1148522920622260386),(1247,3416373),(1248,1139511323186667673),(1249,5152341179578412069757485218709652),(1250,77078171589914098054824056),(1251,3383655),(1252,2039904),(1253,8117553797861740028052),(1254,9408663735840623763606),(1255,9076870067985174544455),(1256,4726373431238916359465472586301590),(1257,7859159753297432559769),(1258,1585320401322909713),(1259,71937838568131166416920721),(1260,3121461),(1261,9076843046387409543207),(1262,37783433305389451108974621),(1263,126035128903311657187844116),(1264,12986944724889504325663),(1265,1445724207111176252),(1266,131955757473863),(1267,139653077999769),(1268,55616491367525793297211525),(1269,2040020),(1270,139647976374296),(1271,52896666541324006669254792),(1272,1855518784765788192),(1273,9076874545743393079471),(1274,136902150914072),(1275,9076770979996407218326),(1276,609138741206458775317889073286),(1277,2629929),(1278,4827787959666002072814074915397640),(1279,22012534851),(1280,31435650401713008331194376),(1281,136354877857879),(1282,1540287703718486038),(1283,16108011625),(1284,968391031027835033),(1285,309521886338924840862301519904),(1286,3449129),(1287,9002970490152766570589),(1288,309521886338924839761984585760),(1289,11363716799950899028004),(1290,107598936367221066481573924),(1291,1148524020133961878),(1292,63475357754257671850197139),(1293,68727597760599),(1294,77075810226509984157679766),(1295,17047691457),(1296,2040001),(1297,10920940921526195453990),(1298,74357424264358697190703278),(1299,1603336999258325045),(1300,15571148963),(1301,29319919527907518889558048),(1302,3837386685926659776537),(1303,287221736446443471758726266900),(1304,1080963976730959895),(1305,8117540287063797563573),(1306,100067437764742),(1307,12986944727638752878617),(1308,1148555905367113890),(1309,9298023808193663434908),(1310,3837283093787904884744),(1311,16979533911),(1312,8523251547150365376687),(1313,1261090910939324424),(1314,1819512527936503857),(1315,57128128270896396512624776),(1316,77077212197062438848536726),(1317,1477236207812902937),(1318,3579060201952221798408),(1319,29319919505397767626555414),(1320,8523251547150365401238),(1321,37783285731457754636484630),(1322,9408965512754617892927),(1323,1736897),(1324,2072663),(1325,1966185),(1326,9002839869819446468756),(1327,9187564043225441697945),(1328,17114800252),(1329,2039932),(1330,122406174444903459155230726),(1331,2531609),(1332,1391629878721413128),(1333,131951059542065),(1334,90719910961286),(1335,16712073441),(1336,3481929),(1337,31435023104301719850500104),(1338,940931148534666665823371108384),(1339,9002857884217016221747),(1340,1148518522441425049),(1341,12617964804669589348377),(1342,12987070831177568067609),(1343,72845455256526777146785932),(1344,9408947493956786569375),(1345,3449113),(1346,2629913),(1347,309514329482496960372395991069),(1348,74356870862035935812698265),(1349,16980582612),(1350,9002984002601855197205),(1351,2072825),(1352,16979255349),(1353,17047691328),(1354,12618104419006816870422),(1355,153933775577110),(1356,136905372385334),(1357,7010591510957521100935),(1358,66497856797758229383905413),(1359,9408960992110882447510),(1360,1080969475564880037),(1361,9003002018649834406021),(1362,6494006103054195196039),(1363,9187469459386929922181),(1364,73752444949314401467441285),(1365,75263602088697212062343316),(1366,139654620700759),(1367,1950076232515371028),(1368,1351821),(1369,8117540287063797440645),(1370,702640713217089569),(1371,9187577554574280941721),(1372,5172638446277990141194655717916862),(1373,1540287703248683030),(1374,8389599350),(1375,68009936535594184767340680),(1376,66498779337639292866658461),(1377,1711436585663029340),(1378,14020088509750529499195),(1379,7969714099905478328343),(1380,74961555258889419034435704),(1381,614092011044941609280845578388),(1382,153941761589273),(1383,1144031963700273247),(1384,8523368657784919343254),(1385,9408965504507206557855),(1386,1261037034869563397),(1387,1607818055877165076),(1388,1004420927289032734),(1389,9076770979996205965462),(1390,977398225181523992),(1391,1139516820879220884),(1392,3579091732647238639638),(1393,1139516820879220900),(1394,136905305563160),(1395,9187325324955051303060),(1396,12101532540046328512520),(1397,262463237744553761983627837444),(1398,122113314174702019414515744),(1399,1080981018826154118),(1400,1585320401457242144),(1401,12101532540046865457220),(1402,9335174015816044224660),(1403,1333122667527831577),(1404,9002984002601856114836),(1405,31433842359558615108583432),(1406,5111771402567281864138860839272596),(1407,9408879927867479834831),(1408,163424709834326936883669647364),(1409,292173496603584993957834391574),(1410,9076622342514455814294),(1411,72845418376549429549342860),(1412,9076798003793396162695),(1413,29319919527889374464360456),(1414,121),(1415,991333),(1416,119687567288493311217205314),(1417,8892375605650314944687),(1418,14362878038),(1419,1121518367436087431),(1420,56825896815999337094086801),(1421,9003002018649833898131),(1422,9408852908469007302810),(1423,68010268680583500598075549),(1424,6678424000340991131676),(1425,292173496529775496914805170198),(1426,9187469458837173674137),(1427,72845344589573134576918664),(1428,11806353092076257116189),(1429,3579082729298489434143),(1430,9187514498681872752846),(1431,8117526774614708363397),(1432,5172618633493783268256409183297684),(1433,9076798003793396162710),(1434,9076870067985173766183),(1435,117661570228361),(1436,1335416),(1437,11363716799950764785669),(1438,20771337592410081520240230993746149422),(1439,11806353092076257017881),(1440,126035128903311657187844132),(1441,11843278105419322630152),(1442,7895918115861831000198),(1443,7121289988698641997972),(1444,8389599335),(1445,15089828501747556081668),(1446,14647106646730057334788),(1447,1585335794821341216),(1448,14647106643980540108804),(1449,631418941572030871144412455062),(1450,53803323994527478711566364),(1451,77075773324009688406343782),(1452,14905446628856175190060),(1453,66497709295870380772401300),(1454,9408920425618704072734),(1455,5152341179578116917347605451817108),(1456,126455515504783),(1457,1477237858221195271),(1458,1144020420909244444),(1459,17613609744135224044321812649938690054),(1460,139654889152599),(1461,5756032705080064180249),(1462,12618104419007622012935),(1463,1098979476296196244),(1464,5608458752490387791896),(1465,860288145685758111),(1466,6678405983748827086872),(1467,8191075032088662097983),(1468,8523220020303169265814),(1469,8264965591174996852832),(1470,4503148070659668846165739286274198),(1471,824248351939559476),(1472,9150409306713055330424),(1473,3969700083538891580488533408245047315499696164),(1474,9150301217023463555192),(1475,9150598490336890331256),(1476,84628386433217747979804692),(1477,9408956492908697215096),(1478,55617266207344130883035289),(1479,2150175607069896720337864199553028),(1480,136904633532480),(1481,1130507972356915350),(1482,1013431426018943123),(1483,9408965512752537133215),(1484,631421962373946893668333068311),(1485,12986944728737795022865),(1486,2150158273491163044391430960373764),(1487,1144001726795407492),(1488,309520979644560129890420490272),(1489,2150158270771006118245676664365100),(1490,1261055728781877273),(1491,2150098845719631791801134055735300),(1492,8523220018653901873302),(1493,28412966787176825497002004),(1494,126456051982423),(1495,66499000473372251483439244),(1496,2150098845719631841347876782391300),(1497,391858251249369095),(1498,40878588658345834222172338505426288662),(1499,2150158270771006118239079124811820),(1500,12080947349),(1501,18135842811238431282331656),(1502,1085498917339742412),(1503,8264843959344669401113),(1504,56630687752217),(1505,3062953366294790068313803915993096),(1506,74959046177398833338679416),(1507,1612345298226176055),(1508,67103463518288104782012566),(1509,702645111263600673),(1510,1035911480870232088),(1511,65287897906426778783719557),(1512,711647910324084761),(1513,65894058146376852752597022),(1514,124809201172684),(1515,1441187618913198097),(1516,1107986675685154966),(1517,16980386004),(1518,6004321182859828938084939829657605),(1519,66498779238544706290983045),(1520,139104865886328),(1521,67103020796430335752716433),(1522,68009715161141307633746065),(1523,7674732831760427630725),(1524,1387164214594297909),(1525,1365185175439622160390),(1526,950363987329343654),(1527,1387248327233806386),(1528,15237479035876493942839),(1529,30528955852337956302037014),(1530,9371657641755373477975),(1531,1035951066040426535),(1532,3726535066004113006600),(1533,8032705744873831698113613185695776),(1534,118780872923779590154469442),(1535,262470492037476332793661702193),(1536,1441187618577834016),(1537,8892168410377017901201),(1538,32156604310670426799206251203684471897698089664544),(1539,8301994207652605010068),(1540,17046667351),(1541,35062575402969442182963219),(1542,616559429417538320172630565012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733668,get4 s2733668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c29189c70555 0x55425b846908d6 0x100c2d1857914e6 0xe6e282884486d3) (w 0xe6a1d1ca931295 0x158e46686d5072a 0x12f41628c0514c5 0x23cc49f855d0ac6)) (q (w 0x1c6c3b7836d1296 0x44c0aa871d0f52 0x11ac3a487fc8ac7 0x24fc529806b08d2) (w 0x197c089864b11e6 0x29644a683a30ac6 0x252c035830d0006 0xe8e4a583a5060a))) (q (q (w 0x2dcc39e810510d1 0x55425481470e32 0x9040018009000e 0xa6411788850b5e) (w 0x4040358301060a 0x22145af8929104a 0xc1418686650c96 0x252c41283a31166)) (q (w 0x2112082c94b074a 0x23340f888d11012 0x23320a3c6dd09a6 0xc060fe81f316ca) (w 0x51e18081471239 0xa64412894b020a 0xa640a34105861a 0x230c4594147861a)))) (q (q (q (w 0x24a4035857506d2 0x24742cf88f3110a 0x18a42418691121e 0x2344412864b0946) (w 0xc3441281470742 0x24a2180c299060a 0x22cc5af810106d2 0x1ac2d48403145a)) (q (w 0xc042658685121e 0x247432588f3110a 0x24cc41281470742 0x252c182830d020a) (w 0x53c0e08860820b 0x53a0a3c1010e8a 0x2b3c08687630e26 0x14b20a7c90f10c2))) (q (q (w 0x253431c86430d26 0x23344948a59086a 0xce4122814f0776 0x18640f983a7028e) (w 0x3e4247878b108a 0x177418989a50192 0x28b445982e70686 0x15e42d4840305fe)) (q (w 0x243c269891d0c96 0x2e220a3c06b0996 0x96c459814f887e 0x1d1419c41c1848a) (w 0x30241c586a884b7 0x185c30185530646 0x29ec53984b712fe 0x197c089806b127e))))) (q (q (q (q (w 0x294c1bb884285ff 0x251c2d985990ad2 0x29644a686430a0a 0xbfc1ff84011252) (w 0x25744b5896712c6 0x2bec38a8713048e 0x2e24089865f029e 0x23cc0e0825b1166)) (q (w 0x53e0dd806b123a 0x1e2c0a785af1251 0x3ec1858303108a 0x8bc06480f901ce) (w 0x53e265890f09a6 0x7062938401096d 0x29c43d485af0841 0x1c6438e87491252))) (q (q (w 0x1ff40aa81c114a6 0x22cc46681130cbe 0x1b44173894d0db6 0x53c4a3868f0626) (w 0x247432588f3127e 0x1ac265890f09a6 0x20940a385fb1266 0x24c3c28a6c829f)) (q (w 0xba405d820d0576 0xc4c34586db0c6a 0x2114401834d01f2 0x7f40f981fb119a) (w 0x24743258885029e 0x51c2fd893309a6 0x10641294093904a 0x1ea4355855b0e6a)))) (q (q (q (w 0x1c744b189750e7a 0x293420287130e32 0x253436d88cd0f32 0x23cc49f89470da2) (w 0x43448e81eb00d6 0x51c0498861159e 0x134c265891d121e 0xdc2049c825045e)) (q (w 0x22ec00e80050dde 0x2eac3b38713016e 0x24fc32f8529116a 0x21b4001810b11e6) (w 0xd3446681ab104a 0x51e44c83431166 0x1e1440180950159 0x67422385f108da))) (q (q (w 0x24a403585af07fa 0x9d4149829d07e6 0x121c01c878b0482 0x192c250849f0c66) (w 0x2e8c137414f9562 0x236439e8ac50b96 0x12e438a871912d6 0x149c03585af02aa)) (q (w 0x138c251847d0f9a 0x24a4321814f09f6 0x23cc49f868d0dbe 0x294c2a8864b045e) (w 0xd34466894d0226 0xc1a188b30cbe 0x2f042fd414f8616 0xd0c4598003029e)))))) (q (q (q (q (q (w 0x51c430800314b2 0x22640d58093104a 0x30341894147920a 0x24cc2fd840a829f) (w 0x192c4a38bc1033b 0x141410c884483f7 0x7ec482420d89f6 0x13c05641fb9296)) (q (w 0x19c12d88030092 0x17e44668bf51562 0x251c36d819d0bee 0x1e2c0648619074e) (w 0xb9c2ee86910626 0xc0fd88b30cd2 0x51c4d28093104a 0x192c44c81ab020a))) (q (q (w 0x53a033c9051296 0x2334422834d01f2 0x192c03381fd03e6 0x6ac0828093104a) (w 0x19e482894b1132 0xe92049c9730945 0x2ee2033c94b00ce 0x7c4069410585e6)) (q (w 0x192c5dc809281a7 0x2d02049c94b05e6 0x146c4a6864506fa 0x24a0a3c0d3108a) (w 0x13ec0a340938906 0x1ac1178a93028f 0x15720a7c94b104a 0x33408889a117f6)))) (q (q (q (w 0x7f40ab8155071a 0x1c543d08a1f119a 0x24fc049890f029e 0x209403584fb11e6) (w 0x24e4a583a1123a 0x2eea01ac0390069 0xd4121414f86fa 0x2f5a049c2f30126)) (q (w 0x11c405541ab9686 0xb4443041fb8132 0x1214101818e8433 0x94e25281b9036e) (w 0x1c5400687990431 0x94c0a3850d0a32 0xdf44a381ab1006 0xa64004802d0072))) (q (q (w 0x90c2d7894d04f2 0x24a45588a59047e 0x8bc46680d3108a 0x243c1d082f30c96) (w 0x414412806b0996 0x299c0aa40d3943e 0x24a082c1131426 0x90a049c94b01a6)) (q (w 0x2d043c740d385e6 0x298c0ce864506fa 0x120c080890f128e 0x128c0b684fb08fa) (w 0x3c40168039006a 0x233426b864b045e 0x51e50f82f30486 0x1c5a0b6c53f1665))))) (q (q (q (q (w 0x1cea0cec64506fa 0x824422880306f6 0x24ca0d5c1e10402 0x258c25a8abb095a) (w 0x284a10cc65f12ce 0x298a11fca630c8a 0x8643a7823f06fa 0x86632f82db0f9a)) (q (w 0x146436f82d10019 0x7fc42288030a36 0x8fe2a888cd03ee 0x8fc10c81ab158d) (w 0xd2445988cd0d1a 0x18cc23e862909f6 0x128c241890f090a 0x6ae07884d70c96))) (q (q (w 0x197c12684030c25 0x146c4dd88448433 0x6744b3894d0ece 0x21840f7886d1022) (w 0x128c241890f0356 0xb401c8031006a 0x22cc16d80d301e2 0x192c11781470692)) (q (w 0x272450f88cd09ae 0x293a049c94b0126 0x21ca0a3c52708d2 0x24c03341ab8906) (w 0x10c0aa4067920a 0x1624218404380ba 0x1434006409380d6 0x21dc2fe422f8a32)))) (q (q (q (w 0x19c42048532847f 0x19e11f80668487 0x6ba129cacf0cf1 0x63a12dc0b9017e) (w 0x28fc5b4418f89e2 0x37610080dc84df 0xa760d883510371 0x26b2172c43905c9)) (q (w 0x1434250417d82fa 0x5f616d817c85d3 0x128217fc0ed180d 0xc06329848701ce) (w 0xc0e213842f0a3d 0x258c1ad89db0961 0x267c250430b8226 0x28da186c4fb0a0a))) (q (q (w 0x1ec21a8c8b50f3e 0xb84220435b932e 0x165402b8a3486d3 0x2c24209438b8b26) (w 0x19d426343a38912 0x1744d043a58282 0xaf435d405d80c6 0x13440978b32857b)) (q (w 0x120c25f44058cce 0x1c9a204c6670996 0x2954191440b92a6 0x10d6213882a8827) (w 0xb2221cc06d0dc5 0x17dc05942c98406 0x12262078ad0887f 0x1c9a258c0f11551))))))) (q (q (q (q (q (q (w 0x22342fe44b58a4a 0x12fc1328894897f 0x2e41f642659126 0x10262048b17101e) (w 0x2c0225fc50d175d 0x2ba18fc31f11ea 0x29c452544e3812a 0xec459e451f8e32)) (q (w 0x7f42bb8b3f07b2 0x2a9c20485d68a4b 0x1ca2299c4830996 0x49c3b9456388d2) (w 0x2ab448745698262 0xaae2bc82aa8aeb 0x2e9a2c4c1f71105 0x26822cfc1030212))) (q (q (w 0x85a2f8c1030212 0x2e94485421788e6 0xf7e33983de8bf7 0x1d82309c1e9104d) (w 0x7a40ab46738262 0x504410885d00d6 0x20cc4e14679826a 0x1e5a342c2e714ba)) (q (w 0x231a355c0e301ea 0x1b564aa826d14d6 0x1c5e3fd81ed10ad 0x1c9a10fc0ad043d) (w 0xf5435682a9087a 0x10f653a8ac507b2 0x12921f3c12b07cd 0x22643298b2f0e42)))) (q (q (q (w 0x194c43146ad920a 0x212213dc27b06fa 0x156a140c8530502 0x1c8621d855711c6) (w 0x2ce2394c4a90005 0x19dc2ba473590ea 0x19de32986988aeb 0x269220ac0550829)) (q (w 0x14fc20246998ca6 0x83e1078be4880b 0x235a29fc6751511 0x19141c347458cbe) (w 0x1d362d4874c870f 0x9f23b1cb6f16bd 0x10040a3427d81e6 0x1e3e3228b40828f))) (q (q (w 0xbea342cb6f0d09 0xf9408e42fb819a 0xc7632e831c823b 0xd423d8c383150d) (w 0x190c4dc43518a52 0x8662d482188ffb 0x1cea1aecadb06b9 0x12ac256473b83fe)) (q (w 0x10f6561843c8957 0x26f2256c5b9111d 0x343cb472d8e5a 0x20460c1817f1013) (w 0x1e72415c2751475 0x1e761f683ef11fa 0x139634a84e50d51 0x2126322838912f9))))) (q (q (q (q (w 0x1762431c0e51635 0x50c1ed45d988ee 0x107c172841c87b7 0x15041008bc885cb) (w 0x21b616d8a2e90d3 0x13e60c1850909f1 0xaf634d81830579 0x1a4203dc2c700f5)) (q (w 0x18dc4bb48738686 0x225c2fe48758962 0x9f431b898690ef 0x298c43b89489107) (w 0x12c4016887090ef 0xf9a446c65301e6 0x187423343e78412 0x223e310887088cf))) (q (q (w 0x55a449c06b12ad 0xf62435c15110d6 0xb141c085cd13c6 0x225e2008ae8912b) (w 0xb861b982e11605 0x259c4b18a950645 0xfec24f43738cbe 0x22864f98a249133)) (q (w 0x98a45ac2cf1805 0x1472204c4830812 0x1a9245dc427085e 0x1b7a461cb370f0a) (w 0x100450048d194be 0x11fc4ca48d788d2 0x1ee4155447f8a46 0x154c53947918f22)))) (q (q (q (w 0x2d2c379805d0f1a 0x23660418a7e8f73 0x1aea471cb930d75 0x2f3a263c4c70b22) (w 0x10f42ae40e981d2 0x238a2c8c5050706 0x16042c285db048a 0x5fc0d845db8cde)) (q (w 0x23f60fb859091c7 0x992028c46100a1 0xe5c132427f84fe 0x7ac2948ae0872f) (w 0x76c0d286e888c3 0x1a12374c0970406 0x188631086290682 0x8c08a811b01b1))) (q (q (w 0xff425246299606 0x150c4e249538c96 0x255624487968a87 0x21d24abc1330911) (w 0x56e329815f02b6 0x11720afc2e306d1 0x1e5a171c2e70682 0x1caa1b4c98901be)) (q (w 0x13e222ec38713b2 0x1ac44a244f98a62 0xcfc132472b947e 0x50c09d8796867f) (w 0x12402383328277 0x89611282648287 0x241a199c5051069 0x1e3c3d04875947e)))))) (q (q (q (q (q (w 0x15045e4478f8aae 0x3345a687b892e7 0x3843ce47b981aa 0x6aa4bbc48304c6) (w 0x12244bb851101e2 0x25de24184d70c96 0xc1a09fc13f0911 0x1d8409e87ad0ff2)) (q (w 0xc1e17383430c32 0x12ee11b89bf0975 0x12ee25d84fb0ff9 0x25a23b0ca1d0ec5) (w 0x20fc28285890c0e 0x231c52081ef0506 0x21dc36489bd0c86 0x217429489470d7a))) (q (q (w 0x40409a812d1216 0x177407788d30ec2 0x1994410867306d2 0x193448b892310f6) (w 0x2c2a1b4c2e70686 0x122eec8c703fa 0x740a8860f0b12 0x12043d4871d0f9a)) (q (w 0x7f42ab879f12c6 0x251447385dd00b6 0xf1c520405b918e 0xe0c382883e8903) (w 0x2974064812311fe 0x7f443d83a7137a 0x16422eec2e71732 0x16464b5876f0f52)))) (q (q (q (w 0x2a5c38a871b0e3a 0x239c282805b0a4e 0x251446381fd14a6 0xa0c189405b922e) (w 0x186402d883f0d56 0x251432682f30bba 0x1b2446389170902 0xd0c1738b9910f6)) (q (w 0x21ec38288fe80b7 0xe0c35a86a88bbb 0x181c2ee883f0a0a 0x231c0fe8b9900b6) (w 0x12044a289170d92 0x190c001834305ce 0x245c49186bd128a 0xee4520405b86d2))) (q (q (w 0x16e02d894686d3 0x9143b787d50669 0x2e6454b80930e36 0x248c33281fd128e) (w 0x163446345dd928a 0x99448b85dd0d6b 0x29644568a6f00b6 0x1d463a889468bbb)) (q (w 0xf6416282c30e41 0x1da43d087618aee 0x27ac5728a5b0976 0x1d4442e852903de) (w 0x20842c688c706fa 0x239c48b89230bba 0x29bc02d8265126a 0x177652c8945115a))))) (q (q (q (q (w 0x1d4629481ef0ec1 0x21aa372c4d70dc9 0x11a43c384250f72 0x155c2ad843b09fa) (w 0x1cbc210838d171e 0x1ac0fe82fb0ab7 0x1d4442e86e51042 0x265c3b4839f0ffe)) (q (w 0x1d5c4df8a710e36 0x231c1be82f70eaa 0x1b964a2893511ce 0x8dc3238a5b0b1a) (w 0x23fc16c8a591246 0x16c13289170bba 0x224a2eec8ad14de 0x203c410852103fa))) (q (q (w 0x6ac064867912ee 0x1aa43068a2707e6 0x1774485864710f6 0x1c6c3aa87af06fa) (w 0x23fc37f87e30eae 0x245c456805b04ca 0x255233cc92314de 0x4d44bb413b8276)) (q (w 0x2a9c27d86788ec3 0x26b447f84cb0276 0x242c16c863705de 0x16c132837d0bba) (w 0xbbe49188ad14de 0x20840808353152d 0x1f3c4e887150b16 0x1d4c24184bb0dbe)))) (q (q (q (w 0x25141be89170996 0xbbc47f85af118e 0x25142ee890b1246 0x22b4537805b04ca) (w 0x21ec3b042ef918e 0x2a9c09d4679915a 0x2fe441f851b136e 0x120c33c882100d6)) (q (w 0x231c17788ff0996 0x29bc02d82651246 0x16342ee890b115a 0x2b6c38a8acc85df) (w 0x8bc4a2837d0976 0x1ac5fc883f0a36 0x248c3328aa714b6 0x120c26588c703fa))) (q (q (w 0x3945fc883e8bbb 0x177409d826300d6 0x231c49184cb0906 0x1e842ad413b8c96) (w 0x1ac25d87150ef6 0x191c11b82fb0b5e 0x2bdc30a88428ab7 0x26b427e8897054e)) (q (w 0x1ff43be8a0d06ea 0x1da43b589bf12ba 0x177603582370c8e 0x262c2fd837504e5) (w 0x2e722fdc9351506 0x1c6c44b8a97071a 0x1d5c27e850114e2 0x9cc1ba8ac50eaa)))))))) (q (q (q (q (q (q (q (w 0x17ec3ee87a30ea2 0x17741ec83bd0586 0xdf452d806b0972 0x4ec4858a91128a) (w 0x208446381fd11fe 0x8dc1778349068e 0x24d402d82650c8e 0x22b4491891711ce)) (q (w 0x29a41bc405b94de 0xbbe00182648277 0x2a6a086c10d08c1 0x63c0d743478776) (w 0x11864c0805a8777 0x17ee28a85090019 0x118230ac2830371 0x16a230c05b0db2))) (q (q (w 0x14ac13946799532 0xa9c1de87270e42 0x1ea41ba850109fa 0x26fc3fe873d0ede) (w 0x1c5438c871b0e3a 0x12e40fe837d0c8a 0x1b9a153c5af00d6 0x1ac2d784310086)) (q (w 0x1d864df83748087 0x1f623bec22f1545 0x1c1434289890e06 0x10a3d1c2e701f2) (w 0x1c5439c877b13fe 0x3d41664043846e 0x1e143c542cd906a 0x1ac11b814e8f73)))) (q (q (q (w 0xd0c13182650192 0x241432587530906 0x24a453186790b66 0x1b6c36288cd03fa) (w 0x156a0a7c46100b6 0x1a441a1826506fa 0x19e42d986650c96 0x24fc479892914c6)) (q (w 0x118436d88cd03fa 0x16c362814f121e 0x1d4e3268872829f 0x2eec25d80b50085) (w 0x1ac2d782a702aa 0x24140a7801b046e 0x24a4230857903fa 0x9941be893f11e6))) (q (q (w 0x19942d986790ea6 0x1b6c36288cd14c6 0x297c4f540b580b6 0x2d44128349029f) (w 0x2d602d86c50cf2 0x2d4347814f00b5 0x125c24786ac829f 0x1e8c37583070932)) (q (w 0x1b4433c866505e6 0x1a3c2d98a290db6 0x132c033814f0d0e 0x2d402d86c5120a) (w 0x10c3b08272860f 0xf641c687990586 0x177415384b9077a 0x9941be82371816))))) (q (q (q (q (w 0x243c03585af060e 0x23cc2bc89050996 0x24a45318643127e 0x53c41281fd016a) (w 0x16c36d86c5119a 0xde4494404388c2 0x23f202dc04305b6 0x8dc31f40b58a4e)) (q (w 0xd7c393414f85b6 0xb0c2ae845709d2 0x141453e819b1652 0x140c53183830a96) (w 0x1c8c3b787a906fe 0x55c38a871b0e3a 0x27b4422896f00d6 0xc6c44e82f301f2))) (q (q (w 0x32448e8905127e 0x24a2183c043119a 0x233403581fd0276 0xd7e021826505b6) (w 0x53c30689dd14c5 0x10c16d85af046e 0x209407688451252 0x2414183826506be)) (q (w 0x53e1f980c9123a 0xc92183c02f0f71 0x41425e896704c2 0x554322837d0e26) (w 0x1ac0fe8113129a 0xb6c32f88250e96 0x2ef45da410584ca 0x251c39385b3086e)))) (q (q (q (w 0xc6c44e8665058a 0x2fba130c043127e 0x9841ec8769137e 0x2c0c52983ad0752) (w 0x10c16d865f028e 0x2c440e9426186fa 0x8c06c89a10a06 0x26fc4cb805b05ee)) (q (w 0xc6c44e87690ede 0x191402182db127e 0xc1c0b4405b86fa 0x200c4a382090b66) (w 0x464430805b073e 0x19941308101023e 0x2ecc48284d7029a 0x16e1be804305b6))) (q (q (w 0x5a4074806d07dd 0xa7404c8a4681b3 0x2f7c1fd80330b06 0x200c06c8b9f02ba) (w 0x7bc0ff884510c2 0x234402d81e103ee 0x11f41328885129a 0x128424284870c66)) (q (w 0x175c487810509ae 0x53c02188cd123a 0x243c52c89050c96 0x16e482814f0bae) (w 0x135c1a7888f0941 0x10dc3a4415d8c96 0x294c1b68bbd15da 0x121453183170176)))))) (q (q (q (q (q (w 0x227425086370c66 0x197c325893f0636 0x55438d876f0382 0x209408981fd00d6) (w 0x175c487806702ba 0x9862d98043120a 0x2bb4255836d14ed 0x10dc49487491496)) (q (w 0x24fc18d889d177a 0x1c64538896707e6 0x1c4c185871b0ede 0xc1e089806b02aa) (w 0x1c183842b12a5 0xc6c33280bb13f2 0x7f403581c10c96 0x19c0ae88250226))) (q (q (w 0x16cc2eb890f0086 0x9864828261091a 0x16bc57684210e91 0x18d418b892906da) (w 0x24fc18d889d04c2 0x1c6453881c10c96 0x1c743d4871b0ede 0x44c0fe806b02aa)) (q (w 0x243c033815d104a 0x98602189050bae 0x984183c5230965 0x5543898963128e) (w 0x209403581fd0226 0x243c32f805b02ba 0x10c48e814f0bae 0xe844668067120a)))) (q (q (q (w 0xb5c132405b943e 0x18345138928829f 0x1bfc3d787e30d52 0xdf432282f90eaa) (w 0xeb447a415d85b6 0x2b145b187271342 0x6c32f85231622 0xc32185af0466)) (q (w 0xc6c44e892904c6 0x11a4235806b127e 0x1cf453887a90aba 0x1c6438e896b12ce) (w 0x224c0ab87150e26 0xd3c412806b03fa 0x298c466815d04ca 0x1b6436d8691123a))) (q (q (w 0x10c33289470b66 0x125427d83f30c96 0x241402d849b0922 0xdc45ac831e82bb) (w 0x1c6c3a489670ede 0x2a5c529846b0e26 0x197c08981c111ba 0x1ac0fe8003112a)) (q (w 0x2274132834f104a 0x24a42d7893f0636 0xb5e30686a884c3 0x1bfc3d787e3144e) (w 0xb6c1be89ad0eaa 0x986494864304c2 0x982185cb591605 0x298c46682630036))))) (q (q (q (q (w 0x1b6436d8691123a 0x192c02186650b66 0x124424a84fb07e6 0x574482805b0936) (w 0x132c24e401b928e 0x238202dc64b0906 0x1c9c5ac8a45048e 0x294c56284210e92)) (q (w 0x29c43d48643112a 0x1c6438e894d12d6 0x1ac54b8a590e2a 0x24fc18d889d0b5e) (w 0x7f40a3865f1252 0x12243c5415d8226 0x120c07080f10252 0x155c55787a88253))) (q (q (w 0x4fc080886103d6 0x13ec06484830912 0x16c2af891d0a42 0x6c0d58129104a) (w 0x212209fc9050996 0x155c4a687a90dfe 0xb6c2c181f30a2e 0x3941328adb108a)) (q (w 0x4fc3c582a50172 0x1484276855f123a 0x221402186650812 0x16c27d84830c96) (w 0x6c0d58129104a 0x2f2072c9050996 0x25342ab8389132e 0x160c48e851703e6)))) (q (q (q (w 0x203c29084ed0abe 0x13ec265848315b6 0x24a416d8bf2827f 0x2114021813f0202) (w 0x39407d826501ee 0x3242658129104a 0x241400d805b0356 0x143c2c140e58cca)) (q (w 0x39448e82430a0e 0x241424184cb00b6 0xbcc10640e58036 0x2964082815d129a) (w 0xe8448e801b0086 0x2a4c0a680e5121e 0x230c22786e28253 0x17845de85f313f2))) (q (q (w 0x127c31984850176 0x16cc18d86650e86 0x25d443082090dbe 0x190c11b82f70e9e) (w 0x1da41cf880305b6 0x9941be85af0976 0x25341e788d1069e 0x24144878a591526)) (q (w 0x24a407283a1123a 0x4a441280430036 0x148c1618b82827f 0x266c4ee83770a4e) (w 0x3b4422850503a6 0x1e843d787e3027e 0xbdc25d87550dfe 0x99416d823706fa))))))) (q (q (q (q (q (q (w 0x2a4c1e788d1069e 0x29642d7894d0c86 0xe8448e8129104a 0x2414021831b113a) (w 0x4a6072890f1252 0x4140ae80f90735 0x2a4c52c894d104a 0x135c02184d3123a)) (q (w 0x39448789050252 0x5744478a0e827f 0x4fc50f88cd020a 0x19c00d864b0086) (w 0x247434780e5121e 0x4a426b882509a6 0x1c3c35d401b920a 0x4163be826281cb))) (q (q (w 0x4a6006822f1131 0x19942f3854901c9 0x6e40e281b681cb 0xf62046c519011a) (w 0x25ac3b783b30516 0x4fe1c087150e36 0x173c1d9896d0a05 0x4fc0aa805d0f0e)) (q (w 0x9c40fe85050196 0xea417040cb8702 0x25d43cf89e0827f 0x6ae0808b0282bb) (w 0x6a0dbc6c5122d 0xb6c1e941c58d12 0x90e0db801a841b 0x6a130c28d07e9)))) (q (q (q (w 0x1d6c00d42718d8e 0xa36362801a8517 0x2a9c070895707d5 0xb8624185d700b6) (w 0x28c23c821f02e1 0x20ac14a80070066 0x112c57f81050962 0x3cc340888312f2)) (q (w 0x7142a882e10906 0x1672051c64d0b42 0x1b24145421f8092 0x1214174428b8036) (w 0x10442f3810485d3 0x208218fc6350c6e 0x82421c4325851a 0xdde2fa80b286bf))) (q (q (w 0x9921bcc28d1245 0xf34441439b95ce 0x6721d0c4d7069e 0x242a1e9c2db046e) (w 0x80441f43f5851a 0x141439d87fe8813 0x102610484090706 0x18dc3cb84b111fd)) (q (w 0x5ac47887e5024a 0x1026132840902e2 0xb6c11b86e511fd 0x71402184090857) (w 0x190c350828b079e 0xde41928a5b07ea 0x1c42204c32511ee 0x10c2048a5b0856))))) (q (q (q (q (w 0x1a8414583cf038a 0xfd41bc8643064a 0x102432588fe8813 0x190c50a87328813) (w 0x179c2a484128857 0x82406c88cf0202 0x2d40e94413890e 0x128c24f8413107e)) (q (w 0x183434a8a2707e6 0x190c18d889d0d26 0x1d3c4b382db0cbe 0x1d5c4cb87550f5e) (w 0xe7c3ff86ff0fc6 0xdf45f489bf0ed2 0x1d245ac8322816b 0xfcc06c8af30202))) (q (q (w 0x13f4250849f10c6 0x2774354883f09f6 0x10ac2e585cd016a 0x190c18d889d14b6) (w 0x8dc49a82db0cbe 0x1ebc538874f12ce 0x82437f87e30eaa 0x26fc3b4839f0ffe)) (q (w 0x2d647f837d17d2 0x1c9416080790151 0x2540fb85051336 0x58c0768aef107e) (w 0x23fc32580b50192 0x190c2d0866515ca 0xfd400d823705b6 0x1da41cf87ff0412)))) (q (q (q (w 0x10c1bc8be9137e 0xd3c132837d038a 0x2d6192828b0812 0x28c41d781ef0b8d) (w 0x36632f831b10ba 0x1ffc47f82110741 0x5743d8846d107e 0x36442e8265075e)) (q (w 0xc9414581c5016a 0x2d6146804307ea 0x6c06cc97911fd 0x28c504415d816a) (w 0x20840ae885c8147 0x1b7c1a780a282bb 0x1a8414583cf016a 0x99447f81c50aa2))) (q (q (w 0x2084268892307a6 0x10c0ae83af03de 0xa3405a828b038a 0x28c14689448147) (w 0x6a0aeca8b016b 0x142c245816395fe 0x120c27a82e115ea 0x2d432485a102ba)) (q (w 0x120c4ab8aee82bb 0x57405a86d111fe 0x1b4452c890a82bb 0x240a05ac15d016a) (w 0x28c05a84d714b2 0x28e19280b50ae2 0x2d604b83cb03b5 0x2b4c1b582831631)))))) (q (q (q (q (q (w 0xdaa0aec69b0306 0x71605a81af0106 0x164a145c383107d 0x127c319848508b6) (w 0x1ca411642c18942 0x1f243cb83ed0b66 0x2242116c0a30cca 0x241c488806b0b5e)) (q (w 0xb8434680ba85c3 0x223c42583f308be 0x11f43198483093e 0x8b455980fb006a) (w 0xc04051804307fe 0x223c34686a48177 0x2acc07d80350c66 0x2ec021831b0cca))) (q (q (w 0x1e5c2d986a4845b 0x199405d822d07e2 0x2ee18080430636 0x1ac0e086430b21) (w 0x20fc38a871b0e3a 0x197c52981511246 0x25bc18d889d0006 0x57c2b74151928a)) (q (w 0x20fc581806b01a2 0x25bc18d889d0516 0x34600181130cbe 0x546001811302a1) (w 0x22740688b67107d 0x51c06540d18636 0x251452980d1107e 0x24d40a8865f0226)))) (q (q (q (w 0xc6c44e88c70006 0x296400140cb92de 0x1b2400d40cb8196 0x28c02180cb01a3) (w 0x18dc4c441518b66 0x54448b415f84c6 0x54605d85b3007a 0x1a340af822d81f2)) (q (w 0xa2e05d80070c9a 0x10c00d86c50195 0x19943268691069a 0x1cf436a40cb8146) (w 0x554362871914b6 0xa4c056806b0036 0x6e418b81e10482 0x91412c804f0506))) (q (q (w 0xff422685990f0a 0x127c16086370c66 0x44c06580f904c6 0x53402182430006) (w 0xf400380110146 0x1994348834d0176 0x2a5a056c64d0516 0x96608981b903c2)) (q (w 0xa0c2f185e90dbd 0x19942ca80cb04b2 0x18cc02b803d0022 0x26241a68013089a) (w 0x193400386370926 0x29ec3ca871d14b2 0x12141f982e10006 0xffc05d840f081a))))) (q (q (q (q (w 0x28c021847d015a 0x193424989890d1a 0x96605d8637000e 0x8b612c822d093d) (w 0x32c483841702a5 0x127c06480f9045a 0x28c021847d04b2 0x2b420783ff007a)) (q (w 0x147c0a9422d8176 0x32a0a9c9071222 0x28c021815302a2 0x2b420783ff007a) (w 0x32451983f30176 0x193411684a101f2 0x1b64463403d8d8e 0x99401e801a815b))) (q (q (w 0x3ec01a8870807b 0x126c34040359566 0xa5c04740bb8922 0x2022047c0b10156) (w 0xc48340cb8026 0xdc4529874882a3 0x1ea44a2883f0842 0x1c7449a8a710ede)) (q (w 0x231c0a387190e36 0x25bc32f811302aa 0x296c18d889d0006 0x28c021891700d6) (w 0x32c241816282a7 0x2964285851702a2 0x34413882a502a6 0x99401e828d0146)))) (q (q (q (w 0x231c595885c82a7 0xa0c0b1cb97122e 0x2bfc01c8151062e 0x18b431982630e86) (w 0x1b7c18f85e70822 0x193405180430cca 0x542116c87b01f2 0x2bfc233828302c6)) (q (w 0x199424880390176 0x57c43d80a30086 0xa94065822d0d1a 0x34436f864d09f6) (w 0x3e42868519051a 0x217201cc2710a36 0x1c145cb8917053e 0x18bc31b847d0cbe))) (q (q (w 0xe427a84a302a2 0x28c332868d0dbe 0x32c116887b0086 0x1464146864d054a) (w 0x34428d80f90a1a 0xf40a984fb04e2 0x32a01cc8ff04ca 0xf628a8b950a12)) (q (w 0x20440d8807d08f5 0x42c30f40bb800e 0xe614680388197 0x90a085c8e511f1) (w 0x42e01c810b09a6 0x2cfa0a8c0d1118d 0x2bb4522838116b2 0x18143b784370e92))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c07285ff0e36 0x10409f893510ba 0xc6c44e8a5302a2 0x44c0a3865f0322) (w 0x1374021801b0d8a 0x42c2a880a3029a 0x251425480390d16 0x1a3c328801b0d8a)) (q (w 0x53425484dd04ca 0x42c2a880390146 0x3940fe88c681cb 0xa3408580a301a2) (w 0x394177810a81cb 0x1ca426e40e58146 0x154401c8265029a 0x27f20a8c0a30216))) (q (q (w 0xc46381fd00d6 0x3941d3810b04ca 0x54e02180d10146 0xf0c2ff808d0c09) (w 0x10442e408d90f6 0x7f400d85e7011a 0x54407c8003118e 0x28c0c8810b113a)) (q (w 0xa0c021831b01a2 0x21ec13280e50576 0x1b1401c868b02a6 0xc1c3a440398036) (w 0x24d441f83710a06 0x1dbc3d4828d118e 0x1c4c38d871d12c6 0x22740358a970382)))) (q (q (q (w 0x34401c896f0636 0x28c089865f0216 0x13fc0e840398086 0xe400140418a46) (w 0xe08582650146 0x18c1c68a670475 0x18e035813a8073 0x24a01cc0d50071)) (q (w 0x2ec2046c10f0496 0xf4c04680cd0972 0x1ac2d78063046e 0x7f401c831b113a) (w 0x33402e403985b6 0x1b3447f408d82aa 0x3461d785c68127 0x6a072c05d02a9))) (q (q (w 0x1b24463410b94c2 0x6c49a8039021f 0x42c05180430006 0xe00d86c51246) (w 0x6c001828d0b1d 0x6e0f88b6a8007 0x26414a803d0371 0xbc5f380b3012e)) (q (w 0xde03e8203006e 0x992021c8b50051 0xd9c34f40a3872a 0x4ee2e282648217) (w 0x2f8a0a8c54908c5 0x187422841538a92 0x2c4014807282ab 0x746272843c82c7))))) (q (q (q (q (w 0x277a101c0f904c9 0x13f423f422d8c8a 0x90e02e838c8477 0x102a125c52715e1) (w 0xf6430b82dd0552 0xbe414384fd077a 0x26fc11689630ede 0xdf438a87130e36)) (q (w 0x99212cc1fd0c8a 0x14f41d142718bde 0xbac132428b885e 0xa4e1768994851b) (w 0x128431b80351311 0x9640ab42958c96 0x2edc17c425983fa 0xf541ec82a9050e))) (q (q (w 0x1a5427e8a0a850f 0x3e607c8614852f 0x14b40fb8611145d 0x99214fc64506f6) (w 0xe6413242bb8696 0x8f611e82648583 0x992170c31504c9 0x256413242eb8632)) (q (w 0xc06189826485db 0x992183c34304c9 0x3cc13243138726 0xc5618b826481e7) (w 0x992187c30f04c9 0xbcc07e431792f6 0x3d607a826481fb 0x992071c0e304c9)))) (q (q (q (w 0x39c13240df81be 0x3be077826481cf 0x99207dc0fb04c9 0xc2413243198ca6) (w 0xc7e1a082648613 0xd62173c2e704c9 0xbcc1aa432385e6 0x31617980c4864b)) (q (w 0x992182c30504c9 0x17541324341873a 0xa0e14182648687 0x9921a5c6eb04c9) (w 0x285c132415982b2 0xae0158264869b 0x9921a7ca7904c9 0x297413243559412))) (q (q (w 0xd9e50e826486b3 0x992159c2b304c9 0x2b7c13243798fca 0xe3657182648703) (w 0x9921c9c9b104c9 0x2b0413243959596 0xa9615282648733 0x9921cec70504c9)) (q (w 0x108c13243a18c32 0xf2e46a82648747 0x9921e9c5c904c9 0x1bd413243ed8fe6) (w 0xfd64d5826487e3 0x992204c78104c9 0xf34132440b90fa 0x10365828264879b)))))) (q (q (q (q (q (w 0x992207c9c104c9 0x2734132441196ae 0x105e3b182648827 0x992211ca5104c9) (w 0x2dd4132442b8bca 0x10e65bc8264885f 0x9921b5c36b04c9 0x2d6c13243918722)) (q (w 0x112e5908264887b 0x992228cb8d04c9 0x19dc132422b8456 0x117e5a3826488b7) (w 0x992075c0eb04c9 0x9f4132446193a6 0xa76179829c84fb 0x9921b0c36104c9))) (q (q (w 0x14c13244638d32 0x119e4e5826480a7 0x992179c2f30959 0x1aac13244798d0a) (w 0x11f6447826488f7 0x99223fc88d04c9 0x188413242e385c6 0x56e0ad8264890b)) (q (w 0x992166c2cd04c9 0x714132415d82ba 0x57e0af8264838b 0x99201ac03504c9) (w 0x3e41324295852a 0x34608f80d081f3 0x9961368b35083d 0x9b6009800d17a5)))) (q (q (q (w 0x107e14187e106d5 0x2d60e280b50505 0x716301860f0b11 0x21e2190c9c70641) (w 0xb82244c11f0a52 0x6e2245c61b0c56 0x11dc0b143bb8776 0xa84317839882c7)) (q (w 0xa861a082030a36 0xd0616d837b1605 0x1aa439984450ba1 0x1c02222c37d0c8a) (w 0x98a246c94f133a 0xdf4277448f890e 0x242c362890c8923 0xa340604493921e))) (q (q (w 0xe24282822c8183 0x125602a87f08713 0xbd2012c6270049 0x1c8c4df81990042) (w 0x66611e83148043 0x11b45cd44978582 0x102403e8b068933 0x128e28c86b68937)) (q (w 0x12ae03e80f50371 0x74622b837d03a1 0x24320a2c0090289 0x158c25a4457940a) (w 0x1a403d44ad8e42 0x12ce2d685fc80f7 0x2eea09cc17f0271 0x2f8a030c0d500c2))))) (q (q (q (q (w 0x126c37044b58412 0xc640a782628973 0xd5424184cd01e6 0x23fc36689ec829f) (w 0x295a25ec0f3029a 0x250a0a7cb15029e 0x2402269c6c90d9a 0x26441b544dd899a)) (q (w 0x117a272c7a50812 0x18c4180445f80ce 0x118404944e98c3a 0x26bc45640938576) (w 0x1b0c43b82e709db 0x24e26980930d9a 0x117a269c4ed10ed 0xb43cb40938126))) (q (q (w 0x1c222fc8f102e2 0x2afc26a847f11e2 0x1b3c482821d0576 0x1354037815e80e3) (w 0x1c44828319157e 0x134a038c2bb0d9e 0x250c04986cd072e 0x252a0afc6cd0d92)) (q (w 0x8760af89470db6 0x57c10e89af1165 0x57e049839710ee 0x13ec19984d70529) (w 0xa564f58900843b 0xe5c43b8a1b029d 0x8ac13f83690b2e 0xb9c15d809314ae)))) (q (q (q (w 0x257c42f433382be 0x1b241a6834f0202 0x874420447f829e 0x2634492421d8a0a) (w 0xd341a28101048a 0xb9c0a7860f1296 0x11fc033434582be 0xd1435487d712c6)) (q (w 0x8740af82e306da 0xe5c43b8a570666 0x100c15d80930146 0x49c22f40a3829e) (w 0x9c436d84d707ba 0x8ac1db82e30576 0x57c049831314ae 0x21dc3218924829f))) (q (q (w 0xccc049814f072e 0xda40a7892f0146 0x24c52b822b04fe 0xccc0af82e70576) (w 0x1c4199814f1232 0x93451e4071897a 0x1aa454682fc8127 0xc7c1b340a38c8a)) (q (w 0x8c2c3414f826a 0xf645428a968047 0xc484415f83fa 0x87618d865d1146) (w 0x8ae40d834f10b5 0x214403e806f0151 0xcd40988127056a 0x1cb41b382bb8f6a))))))) (q (q (q (q (q (q (w 0x19bc17382c10506 0x214a17ec31f069e 0xc7c17382fd08c2 0xaea17ec34f0fd6) (w 0xd6423c8283137a 0xbf442f877f0736 0xc7c22587eb136a 0x19bc173831b069e)) (q (w 0xb44f742bb8b42 0xd643e2836b00fa 0xcd421781370696 0x1dfc18383a104e2) (w 0xbf61e4866f05ce 0x77413a809504bd 0xb261e485470592 0xab405784750dc1))) (q (q (w 0x2be28c80f9012e 0xb2440a8813147e 0x25cc0a9881f010a 0x168433782e7067a) (w 0x4a2189c8230792 0x275c2f5833389c2 0x8bc0e5433d8bfe 0x12e4199422f8a92)) (q (w 0x1f144098a3f0bfe 0x4f409b8815085e 0xbf441183130282 0xaec1a987e71796) (w 0x15440fb81ef03fe 0xaee1e785a103c2 0xaec40b86cb1041 0x4c2b282e885fb)))) (q (q (q (w 0x85e10b80b108de 0x9d415884f7126d 0x3e40d889711052 0x144c00780a708e6) (w 0x1a6c009400f8406 0xb4c1588465126e 0x20c04288290d96 0x80c10b800f0156)) (q (w 0x96c1dd400f8632 0x29e13c82c10106 0x85e0fa81e30fd5 0x2594158c4d510a5) (w 0x19bc206841304be 0xf32169c31f069e 0x49c42882b18562 0x215c3f582d30262))) (q (q (w 0xaec0f081f503c6 0xc4e17e831f069e 0x190c363867f10bd 0x215432d88590b4a) (w 0xb4c207813510ee 0xd3c42b822b104e 0x1fd417f85688457 0xb4e09381310032)) (q (w 0xb4c1e6815b0fed 0xbfe18f899f02e2 0x240426a8b4911f5 0x136441a840f10ee) (w 0x7b42d082ff09aa 0x78415d83130456 0xcac512434585fa 0x1bc4de87b5066a))))) (q (q (q (q (w 0x1f244da807d014e 0x49c1a288390ff6 0x168433782e70262 0x8ac0f6831f069e) (w 0x78415d82fd0626 0x1244cf8166814f 0x29c206841304be 0x78417e831f0626)) (q (w 0x25c5b040a78cde 0x2d5429d83c903ba 0xb9c18d801b104e 0x29c0f881e903c2) (w 0x2d4c365885c8037 0x144c429413185ce 0x7a4098801a8457 0x3c429401b814e))) (q (q (w 0x21405788f8801f 0xb2448c891510ea 0x99c4b9827102a6 0x21bc3fd88570792) (w 0xf3c173801b1072 0x7a40fe81f903c2 0xcda00dc0a703e2 0xde430e89370a42)) (q (w 0x228404b89110152 0xcbc3c9825f05d6 0x244c437866f05ce 0x1f407a813d0792) (w 0x2be0a0890716f6 0x3d419e84090dc1 0x19bc1738335060e 0xa0c0cc41318792)))) (q (q (q (w 0x23e418c813106d6 0xcd4183891910ea 0x21bc33782e7015e 0x5045bd80f50792) (w 0x2be41c87fb10ae 0x1da098c6cb0f2d 0xf4c05082bf040e 0xc5411e802d06d6)) (q (w 0x11920ccc0f50016 0xae43af82bb882a 0xafc26480770352 0x1acc0cc82830142) (w 0x1de005853b0c3a 0x18ec480867d11f5 0x8f40dc83950a26 0x2e5c1b582830112))) (q (q (w 0xf3c07a800b00ee 0x53429d86cb057a 0x1704229407783c2 0x22c58f84df07f6) (w 0x111c03a803a8333 0x22c07a819908e6 0x22c0dc82c1060a 0xcbc03b800d0bf6)) (q (w 0x3d436082e7060e 0x4dc09886cb057a 0x14ec3378141027a 0x7a40f8801b015e) (w 0x29c0a681f903fa 0x1d61e483cf03c2 0x76c1bc82070ffd 0x289410d82b50c3a)))))) (q (q (q (q (q (w 0x1b2c03a83351142 0x4f409b813101ea 0x19bc173853b0792 0x7a40f8801b015e) (w 0x29c0a681f903fa 0x159a03ac3cf03c2 0x11bc04d85eb0576 0x2c7413682830a6e)) (q (w 0x2fc06188370366 0x1f644238851168a 0x154023800e80ef 0x8ac4238077009a) (w 0x1d45e88281079e 0x7a40f8801b015e 0x29c0a681f903fa 0x20fa007c3cf03c2))) (q (q (w 0x6c057800f0d96 0x7e40fe81e903e2 0x7841e780a7029a 0x1b2c0f8883e801f) (w 0x2b4a00dc6cb1042 0x23fc28980f902aa 0x57403e82b9006e 0x11ec43d853b0ffe)) (q (w 0x1b2c1e482e707be 0x6c41081f9079e 0xf7c09b86cb0f2e 0x784173812d0792) (w 0x7a442e4037801e 0xf2a023c821006e 0x1144141845f0ac2 0x11c18f89b50902)))) (q (q (q (w 0x3c0f082e710f6 0x256c18740478d96 0xcb41e389bd0506 0x96c558830e809b) (w 0x2e417384810506 0x14dc35d4055802a 0x6cc30e8b950bce 0x1b2c2db407587a6)) (q (w 0x1de00180250b2a 0x20dc0f38b71100d 0x1dc2978537002e 0xcbc03a82830bd2) (w 0x49c05f804d00aa 0xb9c02380150172 0x3c33781e1079e 0x78c4034047806e))) (q (q (w 0x184c402404d83e2 0x135417f404d809a 0x7840f181ed106a 0x15601b8047009a) (w 0x21440fa82b10fd5 0x1d602681e10896 0x49c03a873500a9 0x11c026831f0ce6)) (q (w 0x3c2bc82e70636 0x7a440b4037806e 0x504023c35310ae 0x11d448a404d826a) (w 0x1a740e7849b0086 0x8bc55c80b5122e 0x21d407a88f90bfe 0x21bc48c8b7b00fa))))) (q (q (q (q (w 0xf3c0fc81fd0ff6 0xf24026800303c2 0x1560078037008e 0x17fc410849b0665) (w 0x222c0ff87e71026 0x1542d087c5085e 0x6ec1e483df026e 0x784173831b008e)) (q (w 0xdc026800f0006 0xf040c740558322 0x2ac42a681af1572 0x114427483cb1176) (w 0x26d42408283073a 0xc7c39a8127081e 0xf3c1738055069e 0x3c2bc800303c2))) (q (q (w 0x209a026c037009a 0x20e202ac1f703de 0x1d602a888b03c6 0xdc18d814d069e) (w 0x2efc40b4077809a 0x13403b809b9796 0x6c04d4037806e 0x17ec30e81508037)) (q (w 0x22411e81b9062a 0xa0c23d817f0f2e 0x8a436581d916fa 0xf7c5d482670a76) (w 0x217433782e70792 0x3c0f481e1006e 0x12cc411404d8d96 0x6c0078003009a)))) (q (q (q (w 0x207c28c8812809b 0x7fc3f38153083e 0x25cc0c88817085e 0x23e203bc04703c2) (w 0xc5c3e480f50946 0x1fec0a98083122a 0xa0c03b81f903fa 0x99c4b9822906d6)) (q (w 0x11c1e483df1752 0x784173801b009a 0x222a00dc00f006e 0x269c44387fb03da) (w 0x13c43ac851d0892 0x10f41c7895b1176 0x103c4da839d08a2 0x784173831b00ea))) (q (q (w 0x1cd421c834f029a 0x9e418f84230826 0x15e401b801b0822 0x15840b5404d801e) (w 0x104418f89b5087a 0x78c42840758af2 0x1de07780df0032 0x20d436581e316b9)) (q (w 0x1d403b84790632 0xd3c18f8673009a 0x19bc00780370036 0x7841e782e70636) (w 0x20d40f18852801f 0x1bc3f5401b89aa 0xde413885103ea 0x7b400c806f0fd1)))))))) (q (q (q (q (q (q (w 0x5c4093803703c6 0x660f0816b11e2 0x5bc03682171069 0x64079807701fe) (w 0x6618f81e10036 0x3cc41a81f50fed 0xf1419c861b0722 0xb9c03681430092)) (q (w 0xc7c00c83cf025a 0x6c37e81668037 0x4b418f800f03c2 0x279c105401b8032) (w 0x3c00c801b07da 0x2af443b4019863e 0x133c0078575081e 0x644da831f0416))) (q (q (w 0xce430d83588037 0xb9c0a1804916e6 0x2dcc24582ec806f 0xdc47682eb005a) (w 0x3ac2428a190036 0x168418f812d0426 0x644da83cf029a 0x11443d687da8037)) (q (w 0x168418f840d05da 0x186c1bc404d829a 0x3c1e782e7009a 0x6c00c89b5063e) (w 0x1fdc0f68852809b 0x134169806f02b6 0x6440a685a1063e 0x241200dc01b0032)))) (q (q (q (w 0x5c426a804d801e 0x644da81e10036 0x7bc48e4019863e 0x1c5a00dc019001e) (w 0x6c4304075910e 0x20e200dc00f025a 0x114455a87fb03ea 0x1bc016848b081a)) (q (w 0xc7c0f080ef02ce 0x6c00c814d0b42 0x1dfc334841680ef 0x29e007891c8113) (w 0x7dc4cf40af8032 0x2bc0fb8844816b 0x19c17140b9801e 0x31c3c540bf801e))) (q (q (w 0x136c33a840d05da 0x12140b382e700da 0x1f2a061c31f0112 0x30c03a80371432) (w 0x59c24280b9017e 0x78405781ff016a 0x5342d0831f001e 0x1dc00d8019079e)) (q (w 0x6400788248033 0x218201bc1e90037 0xb3201bc037001e 0x81c0d74077827a) (w 0x1b8a015c07d0056 0x165c2fe40af8092 0x13422d839d0e06 0xde01b819105ce))))) (q (q (q (q (w 0x1363f381fd0ff5 0x2d60fc81ff102d 0x1f241a1838f1549 0x3d407182830106) (w 0xce41598b73077e 0x246433482710112 0xd0a05cc2e710de 0xa0c0418aa50e16)) (q (w 0xacc5b980f5085e 0x19a413880890672 0x2e40fe85a11046 0x64400781e105ce) (w 0x2d40268047006e 0x27bc19a40b98032 0x1f45b98283005a 0x2fe1ac830105c2))) (q (q (w 0x10bc3e2877f0cd2 0x64417385a11046 0x19a407a80be8187 0x21bc48c8b7b0efe) (w 0x4f409b80c303fa 0x11c05a804d0172 0xdc00c81e105ce 0x11cc01e80ba809b)) (q (w 0x1f401485d908de 0x1e5a014c09701ea 0x4f4156802902c6 0x2aa01ec097026e) (w 0x2e1c07a807d06f2 0x189433484f91702 0xf419a829117da 0xf617383c5012e)))) (q (q (q (w 0xa0c3ba80f50055 0x4dc09e82e7073a 0x289403981c88057 0xc3348343035a) (w 0x21ec43f8b7f08ee 0xf4015800b044e 0x2182015c2e7027a 0x134015803d83d2)) (q (w 0x6401b81e1001e 0xae00c800f104a 0x6c039c1f91005 0x1ca015c00f0056) (w 0x80c4f54073801e 0x3c03988230112 0x1ce01580370032 0x13c5508ab10151))) (q (q (w 0x7841e787970092 0xa0c1a180e301ea 0xe8c55880ae8093 0xd0c024847704be) (w 0x2f6419c82b30506 0xb9c00186690112 0x13400781e1079e 0xdc4a580730056)) (q (w 0x7c4422402b801e 0x2094015800f006f 0x2092015c019001e 0x6600c800f006e) (w 0x78436b82a117b5 0x38c0d940378032 0x2540ea404982fe 0x6cc10182cd00ee)))))) (q (q (q (w 0x68c271404d8322 0x13e0c88203059a 0x1ce09e820f0025 0xfbc3b983190949) (w 0x6e4042807307d6 0x60c0c088b5009e 0x1242558477009a 0x6e402781b48093)) (q (w 0x1245b98083059e 0xcc431c404988ee 0x42c0ea801707de 0x694042801317aa) (w 0x176401485390a62 0x2dcc16586e9012e 0xb9c18482c10506 0x144c482402988ee))) (q (w 0x6401b80290092 0x200c00781e10056 0x221400d81f9001e 0x3c4a34019801e) (w 0x6c0fe80a70032 0x6401e801a8033 0xf801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,19949194611137382822494212),(6,119860593524869),(7,100609676443681),(9,119860593524871),(11,119860593524883),(14,1261025489527685125),(15,446468079780833630306850659425438015209538),(16,1032460128606800371649442119685),(17,1365185175439756402694),(18,1148548762098712766),(26,73752592536779441709293620),(28,309517050082244044188914458649),(31,232759023920552554471440326663),(32,35666890756857257301090326),(33,596749969941091719748711989381),(34,31435650392705809076453384),(35,1008893188150665249),(40,15436669071),(41,1148524020133584948),(42,711654509541597217),(44,1333157308117327925),(45,1121517267924459716),(46,1787965337627672585),(48,2213847999418753818629),(49,3726481021159518445588),(51,2080933),(56,12953264180),(58,1008893187613794337),(61,3837215535394776678417),(70,983009018435173888415909462037),(71,515044717463179285298995593348),(73,31435871699585999497986056),(77,1008892088639037473),(78,6862963503626974257287),(81,4237560856142700392419026187034488278933192740),(86,136904298725440),(91,292182261426435133267654123539),(94,15790975927630359339028),(96,64381166666242057993084980),(98,1135012671898484789),(101,10330469445491778330632),(104,309520676343049933326802747423),(105,11074043957),(108,1148549860804518041),(109,1148554260595572856),(110,8191345248066774179987),(114,119996218070688392208891922),(115,117107988783156),(116,65287897924442826694860933),(121,117108257234996),(122,86321663090740),(125,117107988668468),(126,5756068780064155664437),(130,73752444949314405359919252),(134,436896997979709465),(135,140204444614720),(142,119998505701174801837842436),(145,19647332235236435579551764),(148,65894427121817113412665477),(152,1148541609836593284),(156,7932901679850490855571),(157,9002857885867223064628),(159,37783285587324972227100694),(162,819742003801809029),(163,436896997912608790),(167,77076953924637605676392500),(169,77076658808251026444042385),(170,1130524467044843668),(172,9187586561773535436852),(175,3578961117264002359318),(176,136901614051380),(182,9076784491345179041942),(186,2150128559605231334346751075393563),(187,136905372467264),(188,19647332235236435579535368),(189,136355616096376),(190,463926290983346229),(194,74356833982059137367040152),(201,548888),(202,11806335077677747380245),(203,102266259734690),(206,37781330218939061262123040),(208,959367336615452819),(211,19647073881740212246355976),(213,373893557574219460328368259104),(219,140204444483680),(222,29319919527907518755242016),(224,29319661214925547374821384),(225,67128407373934418065678652638176313366),(226,4612122919273859915805),(227,62870636590030026458628232),(229,67405731727066671241920652),(232,517282369375246292360201348380745422774304),(233,12987070831177568362525),(253,72845418304491284816035976),(257,117108525670452),(258,29319845686888028522807328),(262,1072091741612755342788577910837),(266,136355616661624),(268,463918594066366486),(269,9408965508355497320607),(270,117655730831415),(271,74357719596926305678991495),(272,16644579448),(273,13208337187768711561271),(274,959372835784204340),(278,15385147558008749203476),(281,10920940921527000735752),(284,1603345245797105669),(285,37783285731457754636795936),(287,2080889),(288,11544076420),(289,983009018435173888415909429253),(293,1585320400987480096),(297,42207329693053096232790216436955447328),(300,1393940871747516479141375800033539079272562696),(302,100067236438150),(303,126455515504774),(304,32519705020853701596584455240803633361169597022254),(305,9002984002601855647876),(306,54504352029562670621589376293711249416),(307,9408663734191356371094),(308,10920940922624566042631),(311,17046642775),(313,32038858770779428822024222),(315,76171329606201894363226164),(317,959356339216719933),(318,9187437930886976274484),(319,869298643609600052),(321,851275997957562420),(323,29233467219287264427907096284066134673465280823316),(325,9408947489558740271319),(326,12013690932),(327,15385147558008279416877),(329,20771581045703950444968154483183288352),(330,1736824),(331,37783211944483109334384672),(334,5111711971772292256281481385705525),(335,37782510824075525559132180),(338,118761551192116),(339,382498151756754483437246281128715907006489),(341,886396201694835028218805321794),(343,1139534415213011140),(347,8818399452329718177942),(352,103915459944500),(360,5111763974927156791759565879345288),(362,1071984270166769830),(363,14020088509750999482428),(368,9002839868169239298100),(369,959367336950964276),(370,99143871166988697640960004),(371,12282388532),(372,9002997515050206601364),(373,828757449729155124),(375,53332085735449),(376,1607802660835196936),(377,14020390255875379257397),(378,1387141674136010772),(381,35062058741003645136085011),(384,9002857885867223187508),(385,1135030266232430748),(387,136901614297140),(389,67128407373934418065678652637907779606),(390,4949442797771027083831316274978868),(392,3579091732649453232148),(394,9002857882567748780084),(396,16443416628),(398,1022571721747150195295640870967),(399,101717107744820),(400,8377402724799645886168793166045222),(401,1116998273120534581),(402,1116998273120780341),(403,819741999438700567),(404,7674552683927042113669),(411,4989943235330579381096770515484759),(413,1589827846287966216),(415,106115288719412),(416,292173496603562474858977927190),(417,1121499673590530100),(419,7121271975399778410631),(421,1121496923536261172),(422,1148524020133707828),(423,1148518520964980788),(424,29319845718411576177057817),(426,968391031027605556),(428,9002839868169843277876),(429,2924897),(430,4990042280206309504203040901742740),(431,7674561691126296838279),(432,9187437930889862127668),(433,1022438075987951764),(434,9408947493956987871391),(436,8523265057949247488175),(437,77075441242078467832651828),(439,14905446628856040955950),(440,122113314174702019078783005),(441,15237402456538739040278),(442,11363757363134139375652),(443,72846599112285334096937096),(447,1441187617906622493),(448,1139516820878950452),(450,51177630859696522518938014278050021382),(451,1387177408264028205),(452,15385147560757058314260),(453,74357719601440902302056625),(454,1139516820879081524),(457,9002880406064718970932),(460,66498779337639291457347636),(463,1441205211435073553),(464,1121500773101920308),(466,8191322758108935544991),(473,1711436585126035516),(474,16980574328),(478,96718677692073663508422681),(481,1148522919883980959),(486,65288783381669163299807284),(493,7932955736241568268423),(495,8523251546600273862791),(496,80273342496835),(498,1540295950055694403),(499,6789117975588439728263),(501,887298196832829572),(503,950348591616016516),(504,959351393092788276),(506,990910129816936500),(508,201218077605934),(510,13691822212),(514,1121516718168203417),(516,631422264347052794260856381492),(517,9187523500929902125108),(528,106397573658627413568126984),(530,15053020595190753755202),(532,923326993851793540),(533,77077913330979720786182196),(534,932334193106534532),(536,1333121018595950600),(537,986377388634980484),(538,1144037465621373086),(541,1585320401457225760),(543,72846377607241261506461832),(544,262463237744594294381683556356),(546,940944446718709452740103675948),(555,103372308125947652242915350),(556,126457864577158),(558,4612235508163019161645),(560,7859159753297231028276),(561,959370087072161844),(563,8117553797861739757620),(572,609140250887782074881311670324),(574,950360687451996212),(576,9408879910273146044591),(580,31133566534276586880155679),(582,292173496529775498564542390301),(583,9002984002597694890116),(584,309520675531379683284700413984),(585,14362280022),(586,9076694405056833142919),(587,73751042816591677388529716),(588,1585320401457127441),(589,42374030938914817164897109873012023348),(591,990910679573102740),(595,77078060877924456929353878),(598,479138343962291097193669802090739676741663),(600,73752444949314401802985605),(602,67103020796429785594249361),(603,28412966809682178847457288),(605,1032507282617142321776377167925),(607,66196547657539709675143308),(608,9187586561773334364313),(609,609136020532996765649718132870),(610,8486470664936548933766),(611,42374213577181429352227435052864430230),(622,1117012019029155960),(626,42374030941390697243467870422810296372),(627,2535556246633138567323417024053256),(629,73752518749803148616515732),(633,3800484190579449061429),(648,7969880750134456926341),(658,3568289390562598732611920067987327424508715033),(662,37783433390982034291671069),(665,9187478468785342161058),(671,7932955736241568268441),(673,9408956492909435781240),(674,1126035163149123747),(679,9371954918371362455710),(682,12986944727638283509791),(685,2408770422789261558507233556601688311562764313),(689,1585320400450224159),(694,80273342496875),(697,262474420603564631530274086916),(699,11806479192865621934111),(708,37783433390982036237852701),(709,9408807852679108116639),(710,16712073409),(717,1603338098971279413),(719,2150098845719631791801134525636612),(720,1335320),(723,14942159953224739758086),(725,66528373178469),(733,4353913543187210223669),(734,138555176222816),(737,75263602088697212062343304),(747,1121517267924459668),(749,487326723076314928412491327386425123160134),(750,53337808889592262986432818020983676953),(758,589388335463155137688662010639545270419460),(760,14647012049144898576388),(767,1148538315798208669),(772,1333121018595950617),(788,1315832450431440257448942230054333931317297173),(800,1148557007630540963),(810,2150175605558518093897895155974188),(816,972894631259168916),(833,119860996194508),(855,257522056057354327554863267872),(856,8389599319),(858,16712073280),(873,139654957310048),(883,49183545467200384353816668648668971012),(886,32947139744644019507281964),(887,1823994134176776196),(888,3514653),(889,1842008532686258180),(891,3800484190578844942344),(892,1139528917520195737),(893,15089733919008555704326),(895,3547445),(899,3481873),(900,122406174444905658178486278),(902,13134644787616005505101),(909,3514649),(910,3547417),(911,7424248315671788772765056908181550),(915,262470492037476332793191841836),(917,16107118679),(919,1261055726567235591),(920,3252519),(925,436899745752383505),(926,3481897),(927,999917329071923353),(928,3547433),(929,9187451443338951557268),(930,1396163716932059143),(931,14610298723676822274079),(932,14942340130748496445506),(934,1477237308465381401),(936,58492522495126516876928229926137987103),(942,11363757332347545362452),(946,80273342496868),(952,3547457),(953,116558031536260),(963,14610298737421724516418),(964,1134987379439861884),(965,139647775719556),(966,423386195876323335),(967,309514329740872973494287368224),(968,849258000516273619971831595074),(971,131951194325124),(972,10330568530181138620424),(973,963850593599782998),(974,534855082711522775972787028022),(978,72845455265533977341075592),(979,1035908187637710950),(983,3481957),(984,37782510923156367232720925),(991,262463238002862224959869075460),(994,684627416702812184),(996,1008886589873487968),(1000,15385052987364913676341),(1001,1134992872366907445),(1014,1117012568181407864),(1022,15385147562958699069493),(1031,1121518367436087446),(1048,1121523864859762841),(1049,77075810226508334890238102),(1061,117661570228358),(1076,77077101530108245583274134),(1078,287221736446443472858439221268),(1082,1139533865389334624),(1083,2064508),(1092,69520835582720337681768598),(1097,3579091739244308406292),(1099,12101532540046865457160),(1102,1491011),(1103,287221736372624968617094840352),(1105,136353804632183),(1114,1085469776657268881),(1115,609136020532996765652402487430),(1122,7969822189595405721735),(1131,31435650401716857225871368),(1132,72845455256526777952116878),(1134,31435650392705808942235656),(1137,66496823753066854013362316),(1140,12986944727639021322271),(1142,1116972980930379896),(1143,463924093771833369),(1144,7969822190145161560199),(1150,517287690242321594003520894080182775193629),(1179,77078245444448234050519202),(1181,122113314174702019414540320),(1184,73752592536779443454705796),(1191,11806208974138932191261),(1192,1540287703718486098),(1195,8523368657784918974599),(1198,3416421),(1200,9408812373322977894598),(1201,3383639),(1203,3383607),(1205,3416445),(1210,15237447501881062907935),(1212,1148536116774953113),(1217,9076622340863509913639),(1218,20771581045703950444968154482511970326),(1223,9408668240539762811030),(1225,9408668240540568117398),(1226,292183169190877664491053039648),(1227,3514721),(1228,2892097),(1232,1787965337157812228),(1233,15237542063728671211558),(1236,8121139301),(1238,1387164214594281522),(1241,8120623157),(1242,86321931657268),(1246,1148522920622260386),(1247,3416373),(1251,3383655),(1255,9076870067985174544455),(1258,1585320401322909713),(1264,12986944724889504325663),(1266,131955757473863),(1268,55616491367525793297211525),(1269,2040020),(1270,139647976374296),(1272,1855518784765788192),(1274,136902150914072),(1275,9076770979996407218326),(1277,2629929),(1281,136354877857879),(1283,16108011625),(1285,309521886338924840862301519904),(1286,3449129),(1288,309521886338924839761984585760),(1289,11363716799950899028004),(1296,2040001),(1297,10920940921526195453990),(1301,29319919527907518889558048),(1308,1148555905367113890),(1311,16979533911),(1313,1261090910939324424),(1314,1819512527936503857),(1316,77077212197062438848536726),(1321,37783285731457754636484630),(1324,2072663),(1329,2039932),(1330,122406174444903459155230726),(1335,16712073441),(1336,3481929),(1337,31435023104301719850500104),(1344,9408947493956786569375),(1345,3449113),(1351,2072825),(1353,17047691328),(1355,153933775577110),(1356,136905372385334),(1358,66497856797758229383905413),(1359,9408960992110882447510),(1365,75263602088697212062343316),(1371,9187577554574280941721),(1372,5172638446277990141194655717916862),(1380,74961555258889419034435704),(1385,9408965504507206557855),(1386,1261037034869563397),(1387,1607818055877165076),(1388,1004420927289032734),(1389,9076770979996205965462),(1390,977398225181523992),(1392,3579091732647238639638),(1394,136905305563160),(1397,262463237744553761983627837444),(1398,122113314174702019414515744),(1404,9002984002601856114836),(1405,31433842359558615108583432),(1406,5111771402567281864138860839272596),(1407,9408879927867479834831),(1411,72845418376549429549342860),(1414,121),(1415,991333),(1416,119687567288493311217205314),(1417,8892375605650314944687),(1425,292173496529775496914805170198),(1426,9187469458837173674137),(1427,72845344589573134576918664),(1428,11806353092076257116189),(1429,3579082729298489434143),(1430,9187514498681872752846),(1432,5172618633493783268256409183297684),(1433,9076798003793396162710),(1437,11363716799950764785669),(1445,15089828501747556081668),(1447,1585335794821341216),(1448,14647106643980540108804),(1452,14905446628856175190060),(1454,9408920425618704072734),(1462,12618104419007622012935),(1467,8191075032088662097983),(1474,9150301217023463555192),(1477,9408956492908697215096),(1480,136904633532480),(1486,2150158273491163044391430960373764),(1488,309520979644560129890420490272),(1491,2150098845719631791801134055735300),(1493,28412966787176825497002004),(1494,126456051982423),(1501,18135842811238431282331656),(1504,56630687752217),(1505,3062953366294790068313803915993096),(1506,74959046177398833338679416),(1507,1612345298226176055),(1510,1035911480870232088),(1518,6004321182859828938084939829657605),(1520,139104865886328),(1524,1387164214594297909),(1525,1365185175439622160390),(1528,15237479035876493942839),(1531,1035951066040426535),(1532,3726535066004113006600),(1534,118780872923779590154469442),(1535,262470492037476332793661702193),(1536,1441187618577834016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x661f581311109 0x291200dc6410f15 0x1abc17a82df14ca 0xdd40fe827b0146) (w 0x1bfc3ef886704d2 0x1ecc3d786db0e82 0x190c177859b046e 0xfcc1f0856d0f2e)) (q (w 0x132c3b280190f92 0x151434980030f4e 0x199c3b984830c96 0xfac3cd8b0d10fe) (w 0x6436888808033 0xfac586887f0f2e 0x21fc00187a70b4a 0x16843b283eb161a))) (q (q (w 0x16841f5401987d6 0xc1c0c282768053 0x21944ae86690b36 0x1e9c3a68bc10ef6) (w 0xfac1f980030c96 0x6425487730eca 0x23b2014c029029a 0x29643c480290d62)) (q (w 0x29643cd40198032 0x1e243b9801b0053 0x1b444d988ec8037 0x6c3cb84cd0f3a) (w 0xa63c480290f12 0xd843cd8a3f11d9 0x1e2400c802906aa 0x1e22014c01b07de)))) (q (q (q (w 0x146c07e402b94b2 0xbbc3278743093a 0x2c3447640378996 0x1e6c15787c9006e) (w 0xfbc01487c50056 0x1a0c00c87890036 0x6c21684290866 0x6e32f821c8033)) (q (w 0x2cb2014c0031721 0x16fc179402b8006 0xf610880e8806f 0x4a2024c21113d1) (w 0x19141ba404d81ee 0x1ce336828a809f 0x10a01ac3190069 0x16e437640438016))) (q (q (w 0x2260018ab880ef 0x2fc2051c3190619 0x149c46b40a78b52 0x8606b80208153) (w 0x342057c66b098d 0x2c24d40b58cbe 0x2ee16d81c28173 0x6205fc4fd11d1)) (q (w 0x1e743cd40c38d62 0x168433d86570cb2 0x18f40a6879b099a 0x6606185b10032) (w 0x118202fc05f0f7d 0x1dca061c2e7063e 0x1b143c540198032 0x64063c8ed0f2e))))) (q (q (q (q (w 0x31c58787648033 0x37e18c831481a3 0x18c430e80f5092d 0x24e4001892a81c7) (w 0x10c402f8a2281d3 0xdf43ae405f8b5e 0x40328bdc81d7 0x2222000c731023a)) (q (w 0x19d424189f715b6 0x4ac09280d081df 0x3e61d7886c81ef 0x176a07ec1b71231) (w 0x3fe2be857b0afe 0x2ea085c6c50b69 0x3ba05dc74916a2 0x1cc57e40ef826a))) (q (q (w 0xb5c11141258906 0x1d3c37f89c70fc6 0x120c45b89f6824f 0x130c02589f68253) (w 0x4ae33380030906 0x5fc0c0809d018d 0x288a04ec1d903ba 0x5f41e887bd0e82)) (q (w 0x16a412684f3178e 0xc0858830818f 0x22f406388a511f2 0x4c600189131442) (w 0x58447c810b0981 0x244433180030262 0x1ac448d410b923a 0x12a4085891910ea)))) (q (q (q (w 0xe9c01289ce8217 0x24c45e088b08263 0x4c00680d0826f 0x42c483400d802e) (w 0x42e593800c802f 0x202a01bc0371279 0x155209ec1fd001e 0x54c006414388d2)) (q (w 0x205a0a8c20910d2 0x2db45d3415b802e 0xf1c15b893682bb 0x18dc057416384ea) (w 0x162c0a08631131e 0x2b640f5880c815f 0x3d454e831482d7 0x5be5a784ac81eb))) (q (q (w 0xe1a0b8c1cb15a5 0x4b40a8417d85b6 0x2e4037810a82a3 0x42e1d584ac8173) (w 0x3420c0c37d0419 0x2e00a800b0022 0x15c0b180af04bd 0xe942c5898f0c62)) (q (w 0x62008c3c90282 0x844593401581e2 0x13340798af88033 0x5aa02bc3190906) (w 0x79442640af83fa 0x3202ac055105e 0xf0c04e40f188e2 0x20e005807d0106)))))) (q (q (q (q (q (w 0x672010c0210ed1 0x3e41d7865d0c52 0x506322837d05b6 0x17c2046c08d0245) (w 0x1e1c04681030486 0x1dbc54189970ac6 0x7f41be83bd0ed6 0x128430d835c811b)) (q (w 0x2b74076812f0402 0x40e24184a91046 0x134311813901a1 0x255c2508adb02da) (w 0x208c56e80ed025e 0x48e33884830952 0x1c745708ad50b3d 0x1c9c3d484690a56))) (q (q (w 0xeac1d881fd0216 0xb64419410b811a 0x8c40af889f0202 0x22bc0858285058a) (w 0x19141be808d075e 0xc8c0fe88eb1272 0x42e00583cf029a 0x4600585470021)) (q (w 0x4445780391249 0x120c085885f0023 0x24e41e7814d0646 0x1640b4410b9296) (w 0xebc45781350a7e 0xdf40f783d5074e 0x217c091810280b3 0xe7c400821100b2)))) (q (q (q (w 0x16bc3e887690e72 0x127c31183f3124a 0x208c56e80ed0942 0x120c1be84a90216) (w 0x166a081c9011082 0xa1a085c23715ae 0x26fc3b7892111b6 0x11a438a871b046e)) (q (w 0x1ac18881571776 0x175c29080c903fa 0x2c322837d0a66 0x13ec28084fd13d6) (w 0x141428084fd0206 0x3b440d413989f6 0x3b441d415f907a 0x3240af810b1032))) (q (q (w 0xdf402d85d707e6 0x7bc0a0415f8006 0x4e40af82948283 0x141428084fd0206) (w 0xed44a4410389f6 0x40c53181030273 0x40c35e86d28207 0x244429a892882bf)) (q (w 0x42c36c891282c7 0x175c1f980c902c6 0xdf4001853300b6 0x1b2c48241638016) (w 0x24420b1c16311f2 0xfcc1be89130216 0x24cc085892882d7 0xdf4001816b0a6a))))) (q (q (q (q (w 0x32402d83f30a66 0x23fc2de800b0bae 0x13ec0af85bd02c6 0x1b2c4a1410b8206) (w 0x58e48c815f9296 0x252a081c1030216 0x1164055410b8d96 0x1ac178405180a2)) (q (w 0x32445f80ab8b36 0x16c2eb80af07e6 0x13ec46088b90a66 0x16e510800b0006) (w 0x40c02d89f51019 0x16c07e891c80b7 0x2be11088c880b7 0x99202dc10300b6))) (q (q (w 0x16a0b5c73d14e2 0x16c36e818382be 0x60c3638103119a 0x40c057405b80b6) (w 0x232c35e88cc8307 0x40c45e882f0a0a 0x22e20c2c1831442 0x288427d8185164a)) (q (w 0x2b4081805b0306 0x16e08181831442 0x2b628c850d0019 0x1572081cb070fd9) (w 0x1dbc3d4855703a2 0x1c5438d871d12d6 0x6fc07241838c8a 0x50c05f808d0f0e)))) (q (q (q (w 0x7f40c18557169e 0x55c0c1817a811b 0x7f4475805b00d6 0x250c48c8823015e) (w 0x50e10a88c881cb 0x2f844a480111295 0x24ea008c4831272 0x4243b886ef0aee)) (q (w 0xdf40468a970f52 0x252c35f89490306 0x24e402d801110be 0xf3c19181fd11d6) (w 0x39406a80cd0286 0x24044a189191046 0x23600581968023 0xa0a066c00b1471))) (q (q (w 0x2c13f40e58016 0x61600589bc8213 0xdaa0c7c00b0811 0x2c1e141978016) (w 0x68e00585328333 0x13920d2c00b1169 0x2c0a741ad8016 0x2e005809c829f)) (q (w 0x2baa008c15f0021 0x1da406b8697051e 0x14b408d811504a2 0x2c8c246894f01f2) (w 0x252c4bc885f075e 0x23ac49c805b0c8a 0x197416d837b0022 0x21044a1817b03ee))))))) (q (q (q (q (q (q (w 0x24bc0b180af1202 0xdfc2348174813b 0x1da41d8819b0ab2 0xe2414f86f1132e) (w 0x3e60fb837b017a 0x32433086b90929 0x150c42f843701f2 0xed44a4894b12f2)) (q (w 0x131439f89f70a42 0x24e402d84a915ba 0x2bc420814d11d6 0x27445781350cea) (w 0x27648089190022 0x24044bc894f10bd 0x2fa44df87691296 0x21041bd8011124a))) (q (q (w 0x260c02f4115815e 0x35c1ea85770cc2 0x1da439c80c9019e 0x249421b87fd01f2) (w 0x1cfc42f85210a86 0x23ac02d8979099a 0x21040fb837b1272 0x22bc09a809d0ce2)) (q (w 0xed44a48011022a 0x24044a58919015e 0x4202fc9430216 0x124476409d89ba) (w 0xfcc357404987ce 0x200424f8925058e 0xd742a182110a32 0x7bc45781350e7e)))) (q (q (q (w 0x252442f837d0282 0x1afc076848312f2 0x644008814d1202 0x252c336814300be) (w 0x250c49785a9013a 0xebc248409d9232 0x272067c65d049a 0x2b6c564409d82be)) (q (w 0x19c40b684830246 0x2404097814d099a 0x35e04e805f0022 0x84402c86230209) (w 0x20043b4873915fe 0x16bc39d84bb1296 0x120c4a4892506fa 0x16c37c80ed099a))) (q (q (w 0x246404e805f0022 0x240405780d710be 0xfcc46e401182be 0x4426588fe80b3) (w 0x55c0c1810e80bf 0x43a04ec8e700d6 0x2744a240d783fa 0x290c54f409d81ae)) (q (w 0x32446384eb0306 0x1cc06b809d0d92 0xc241864b128e 0x23fc4a288e700d6) (w 0x4402d8821151e 0x251c363891700be 0x7bc067405f8022 0x27406c885c813b))))) (q (q (q (q (w 0x129c55b40cf925a 0xc09a83490b6a 0x33c4a240d789a2 0x231c00189170d7a) (w 0x1b1c06b88ad1442 0x17e008805f128e 0x1822067c0110db6 0xa2438c85730e7a)) (q (w 0x2bec0ab806307ee 0x1ac11b80ab1776 0x2ae06788cc80c7 0x98c2758145153d) (w 0x132c039864b0906 0x1b1405540738006 0x2a5a055c05f0022 0x2b6c4a681010306))) (q (q (w 0x32442281050da2 0x16a4035806317f2 0x24cc479893f1252 0xc24184cb0c96) (w 0x16c008805f0cce 0x2ae48280ab03fa 0x2472067c6d91149 0x4402f80d78db2)) (q (w 0x17c36288250156 0x73407740ab8022 0x250206cc3490b86 0x2b6c00384350a9e) (w 0x120c32584c50e7e 0x4d426886670006 0x11d403c835e81df 0x20b43f781f7033e)))) (q (q (q (w 0x24cc2d4812680f3 0x1bc41cf807901d6 0x191411680bd0ed2 0x1b4406c87d3129a) (w 0x4c57c80c901da 0x4a40958adb07fe 0x120c325880f13ee 0x2a4c26886670006)) (q (w 0x4e4828405025e 0x2534459809d10c1 0xc36880ef1266 0x24140098a930aa2) (w 0x17c05586c501ae 0x962008c05b0022 0x2c44212805d0df6 0x7f432d823b0a4e))) (q (q (w 0x154c0c140138806 0x1ac0fe8a9714e6 0x24042ad892480b7 0x13841be893903fa) (w 0x4448c8139121a 0x57c4758823015e 0x17e0d080d080bb 0x261203cc099011d)) (q (w 0x2e14005408f9742 0x5607080148017 0x27624c8999073d 0x2b2055c06f1789) (w 0x2c9c08140bd85a2 0x3b425f829d059e 0xf3c2a880bd00ba 0x21c05940bd815e)))))) (q (q (q (q (q (w 0x25c0c5808c81b3 0x12d40ee81d90fda 0x117432a40e18412 0xeb404486931422) (w 0xd0409f892f074e 0xf3c49c88eb0432 0x1544008890d1296 0x2bc16d837b03ee)) (q (w 0x3be4a485050c8a 0x1d245a8802106e1 0x6243f684371622 0x5cc00a81670156) (w 0x12d40ee81d9012a 0xdec0fb893911d6 0x149c2918521015e 0x1741048011121a))) (q (q (w 0x8d422040218202 0x67424882850d2e 0x841d381990a5a 0x1cec40080ef0232) (w 0x1afc4a486450a0a 0x148429185271286 0x7dc4a5893911d6 0x240416d88a306f6)) (q (w 0xc94008890d115e 0x17b2010c0af079e 0x1ea408c83ad046a 0x23c515878f0d2e) (w 0x1914282858903a6 0x844a186bf1292 0x24344a58939115e 0x2bc1bd81f70022)))) (q (q (q (w 0x11d41bb821a8043 0x25c07080cd0102 0xf24096820903ba 0x17cc54040e180de) (w 0xb3c03f818d0166 0x2403780e104f2 0x4b410481d90cde 0x34c15140098792)) (q (w 0x6943f680870ba6 0x3440c38189011a 0x76404b80950012 0x2004104815303ba) (w 0x252406285050e76 0x6441e789430d7e 0xdec010812d0792 0x26057805d1296))) (q (q (w 0x1a5c15482c504e5 0x14142c48a2b037a 0x250c35f89490c8a 0x8418d80090a42) (w 0x7dc4a589390376 0x2652004c0af06f6 0x860fb8505038a 0xb1411a896302b9)) (q (w 0x1e3c303879f022e 0x74c3d8808f037a 0x191428281c50b12 0x36c294837b03ee) (w 0x23ac004885f1286 0x2434057894b1272 0x2ec58840098022 0x227c2808231046a))))) (q (q (q (q (w 0x191416d82c70e76 0x21e293852306fa 0x3ac50980230615 0x259c4df874502fa) (w 0xb6c57687670ed2 0x2a046c37d0c8a 0x60419488d9074e 0x1fb43d484710132)) (q (w 0x20043a48437169e 0x14842918527010e 0x17fc100864511d6 0x252404680b510be) (w 0x252c42089430d7e 0x2bc00488af1146 0x44486805d029a 0x238c024400b9272))) (q (q (w 0x1fb40568101010a 0x3b41008455028e 0x484011822c810f 0x2d3c047878f0f42) (w 0x200404387490a02 0x234005809d052e 0x53449c88eb0bfe 0x217c1be864500ba)) (q (w 0x1afc4a48325016a 0x2442089431146 0x22bc008894b121a 0x2e48080af079e) (w 0x3740d28b070159 0x3b404180491492 0x1bc03e80bc8047 0x7fc40081e100ba)))) (q (q (q (w 0x2bc0f7885f0d7e 0x252c00488411286 0x21428c81b08093 0x23b4011817f1716) (w 0x3b41f38049170a 0x24420894b00ba 0x7fc40081e11286 0xc9400581ef10be)) (q (w 0x2e48080af079e 0x77438380910149 0x2741cf85210eda 0x8e034846d058e) (w 0x54405580850179 0x4b40d080231002 0xdf402e82010792 0x250c00586bf1292))) (q (q (w 0x2bc4a580091082 0x1d1c11a811c80fb 0x258c1ea82f7070e 0x1ea43cf87710dfe) (w 0x472041c37d0c8a 0x1e1c4b189bf1676 0x2d3c12587670ed2 0x14a414b80830ea2)) (q (w 0x1da041c37d0c8a 0x26b41c386a70586 0x1bfc4b5857707b2 0x19143d487a10ee2) (w 0xe1c222407786fa 0x26fc4b587c1135a 0x1d4412587690e92 0x181c505850100ee)))))))) (q (q (q (q (q (q (q (w 0x191429482970106 0x1064000407786fa 0x258c50684af12a2 0x92c3b3876b0f0e) (w 0x14a414b875113c2 0x1c9a000c37d0c8a 0x12bc16182c50802 0x1e7c3b8896307b2)) (q (w 0x282c28080010f52 0x182c308861705ba 0x217c294829700ee 0x2524322837d00fa) (w 0x252c49c88eb0d7e 0x250c008890d015e 0x6480800b0636 0x2141af804900bd))) (q (q (w 0x252c1e4815108ea 0x210400581ef10be 0x7fc40089430012 0x240402e80af0002) (w 0x2d6434b852c8003 0x24a004c7490e4e 0x42c48c400b8806 0x2a000c9430002)) (q (w 0x8d4030400b8b52 0xc2da8ab68093 0x17e531800080bb 0x186280846b0089) (w 0x16c08381110026 0x251c36488c703fa 0x24b4035893511ce 0x14045ce40138006)))) (q (q (q (w 0x12414980a9096e 0x231c1be81fd052e 0x281c03580130b1a 0x239c02f864513ca) (w 0xc496865b126a 0x245c008890b0002 0x1de06389228027 0x24b403b805d1159)) (q (w 0x4435a84930006 0x4572864b1042 0x2f0449940138026 0x4537801280bb) (w 0x1de362801391fe 0x1f6008890f0002 0xc49886bf1265 0x2041c0130002))) (q (q (w 0x1b6c44d40298052 0x4c00080291782 0xe448f402980fa 0xc49588a90106) (w 0x2a62014c0290002 0x400980291782 0x1b14499402980fa 0xe600980010006)) (q (w 0xa401c8bc1019d 0xa603e80130002 0x5dc00986db0001 0x247a01cc0010026) (w 0x13a041c0010006 0x1bbc39c8a45137e 0x177439786e707b2 0x24c41be82a70092))))) (q (q (q (q (w 0x8dc2d782fb0d7e 0x24ac49980830c8e 0x4c000800311be 0x1ac014831b00fa) (w 0x12da027c03903fa 0x16e0fe806b00b6 0x20e00986bf124d 0x1844b580370849)) (q (w 0x2d2c3bb82e50ef6 0x8ec02d80490152 0x1ac1e786a106fa 0x16a4201808303fa) (w 0x1f401c804f0cb6 0x15cc4d640379252 0x1263a086ff0466 0x1e0c3de88970e3d))) (q (q (w 0x1bbc3e3836f0092 0x92412780d50de6 0x1bdc2dd806305f6 0xdc32382370ad6) (w 0x196c01c81fd00d6 0x1f402784030b52 0x40429080fe806f 0x2a5c1f285810b0a)) (q (w 0x1de438e8963138e 0x213c3a683c90f06 0xdc1f183e911e6 0x196c2d4840311de) (w 0xa403e81fd009e 0x1b1406b40298072 0xa601480130002 0xb6c17c8beb1425)))) (q (q (q (w 0xe65498000806f 0x82446280151555 0xe143848b58802b 0x124409383ad02fa) (w 0xdf432281f70a0a 0x154c00f4049849a 0x49c5388501014e 0x12401b874f0eaa)) (q (w 0x31c10c81190242 0x196c49f819305b6 0xc49984030b52 0x4401484930002) (w 0xe402f837d0c8a 0xd2426b8014803f 0x543a88860802b 0x1da43d0839f1006))) (q (q (w 0x7c45989290976 0x135c2d4805f06fa 0x2094499893f120a 0x64c00080030072) (w 0x1dc00880290926 0x123c06840158002 0x56c36c8012803f 0x40088029002a)) (q (w 0x110c1d94001961a 0x4623585010836 0x342009c09501a1 0x4060401580da) (w 0x6b400c80f08053 0x3dc01480d100da 0x804079818f0172 0xf5a00cc0010bfe)))))) (q (q (q (q (q (w 0x10ec2bb824b17fe 0x7bc52987670f3e 0x227400b89750a52 0x47c32f84a90636) (w 0xb1c0054017875e 0xc82005c46d00d2 0x934594876712ce 0x1f0c5fe8a10806f)) (q (w 0x88c1fc86010c1a 0xc6c44e89c7063a 0x197c201823b0b52 0xdfc00887268073) (w 0xe43b387d70ef2 0x149c01b83ad0752 0x7dc28280210476 0x200400c88410706))) (q (q (w 0x22742d484030016 0x197c4a589390636 0x4600080711192 0x414680e705c1) (w 0xe61b989f0806f 0x19413580270839 0x2172013c7790e6e 0x2752024c92d11de)) (q (w 0x13e03482c70676 0xf543b386111345 0x16e0fb83830a5a 0x84447883cd01a1) (w 0xb0202fc001136a 0x417040618002 0x19600082ea80c7 0xcfa03bc0010601)))) (q (q (q (w 0x4101407d8002 0x21600080e68107 0xa32043c00101f5 0x418c408d8002) (w 0x24e00082e68123 0x39204bc0010685 0x41a5409d8002 0x29e0008108814b)) (q (w 0xd32055c00102b1 0x41a740af8002 0x2e60008354816b 0xe0205dc00106b1) (w 0x41c640bd8002 0x31600083928183 0xa92063c0010731 0x400240cf8002))) (q (q (w 0x34e00082ee800b 0x4ea06ac0010741 0x41f840d78002 0x38600083f481bb) (w 0x2d72072c0010815 0x421540e78002 0x3b6000819681d7 0x9f2077c00113d9)) (q (w 0x405140f18002 0x3e600083608147 0x14a07dc00108c5 0x423340538002) (w 0x40e000847881ff 0xb8a084c00108f9 0x4112410b8002 0x456000831e821f))))) (q (q (q (q (w 0x58208bc001060d 0x44da41198002 0x3ce00080f28237 0x1c201ac0010069) (w 0x400740718002 0x476000814e801f 0x37a061c0010185 0x407140df8002)) (q (w 0x486000813c81c7 0x15a07ac00101e9 0xf400a40018002 0x1ea00ac11b02d2) (w 0x11c0d3403d83da 0x34202bc14d10ae 0x2c34480407b811a 0x46e5868918811b))) (q (q (w 0x98a091c3a701a9 0x2e4266812f0a22 0x49e241809101e6 0x24407d80d701a1) (w 0x21404380d081af 0x1c341ad8b4e810b 0x68c181802a810f 0x384181854e8057)) (q (w 0x38608c802b024e 0x98a07dc0bb0481 0xa6c12041278c6e 0x2440dc80f501be) (w 0x31e06386370106 0xdfa06fc0fb00c5 0x65207ac23313f6 0xd444ba8bab0ece)))) (q (q (q (w 0x1207dc3af0a52 0x2eac38980b7003a 0x44c29480fb12ea 0x101c010400583fa) (w 0x944130401d8a4e 0xe40a387ab0d46 0x2cac2448a53027e 0x47c1d781ef12ea)) (q (w 0x100c2d186430ad6 0x25ac4cb88fc8073 0x1ef43db87bb0ee2 0x7429180870556) (w 0x190c2b5802103ee 0x115a00ec4030b46 0x294c0a380870f22 0x15ac08f81ef0a52))) (q (q (w 0x168c2bc8a030952 0xebc3d880da8043 0xfc06540b79296 0x14a400289750e26) (w 0x19c07240058cbe 0xeb4123805a807f 0x17c070814a8197 0x1c2888803038e)) (q (w 0x17e4027802f0066 0x3e407880a30bee 0x42401b8877049a 0xfc36884d71266) (w 0x8fc4a580030232 0x19c048882501de 0x22cc49485af123a 0xc4d4894a805f))))))) (q (q (q (q (q (q (w 0xbc069865f00ba 0xbe459891d1252 0x17400185ab1295 0x1c441280d30cbe) (w 0x2474459802f119a 0x34a017c9290b5e 0xfe085882504de 0x324042812302f1)) (q (w 0x252c04b80a506da 0x2094035800f007e 0x94c4a5403f8216 0x95406a83db068e) (w 0x2140f985050772 0x21144a6836d014e 0x43c06080c500c6 0x209401f88cd00fa))) (q (q (w 0x16bc01780930216 0x2444948067123a 0x1b401b80d0805f 0xde048816500de) (w 0x1bc036807b01bd 0x12c10f403f82ca 0x12e048801f04c6 0x2c41b185f90715)) (q (w 0x3cc1af8095089a 0x17623a85df0cd6 0x12940d2844d0165 0x34424380dd030e) (w 0x3cc07b809100ba 0x61c06e405d88ea 0xd7c05980d1034a 0x3423a805d089e)))) (q (q (q (w 0x3dc2ef866b1502 0xb3c23a80d880bb 0x37400981d680bf 0x342a080ff09e2) (w 0x1740cc805f07fa 0x1e2009c0f701e6 0x4e009842708e2 0x3cc00980370095)) (q (w 0xea01bc5df0cd6 0xb5201dc3fb0102 0x69412e807f087e 0x2a041b28ad30332) (w 0x212c00685410d36 0x17600385df0cd6 0x152404c83650085 0x1bc01d805d08e2))) (q (q (w 0x177c33580f3006e 0x4c01f804a806f 0x177c33580f30122 0x9742fc82d48027) (w 0x17423a87a50166 0x7ec00385df1096 0xdc009802d0062 0x2e405180588027)) (q (w 0x1a42498add0906 0x64c497802108da 0x200442f88af00ea 0x16bc35f88770236) (w 0x2cc2010c6c5124a 0x5c2498add0906 0x24e4457885f0042 0x21dc04180910d8a))))) (q (q (q (q (w 0xc5e640218d7e 0x1f9c2d783af007a 0x206440588071046 0x2bfc02840218042) (w 0x12c4019813312c2 0x33c00a8263020a 0x124c56e84830172 0x24e4457885f002e)) (q (w 0x20c04886c50422 0x5601086bf10ee 0x124c00d80391035 0x201c41180730006) (w 0x206440e88171016 0x20c35f8877002a 0x2b7409240158326 0x9342448493076a))) (q (q (w 0x249408d8091125e 0x184430381aa802f 0x190c1c1852d1666 0x443b8afd0a86) (w 0x124c1da8add0906 0xebc00b866b016e 0x22bc42f884100aa 0x3cc362811b124a)) (q (w 0x600a83cf0122 0x1afc43b864300b5 0xc40d824d0cba 0x20144038823075e) (w 0x440c88171016 0x6640114001802a 0x560ff836d00c2 0x8145c5809f16ed)))) (q (q (q (w 0x31c27d8519015a 0x2e1401480d1002a 0xb1c23682010106 0x5540b8401783fe) (w 0xfec045809d002a 0x20c056800d018e 0x914098400d8bfe 0x1a40278045040a)) (q (w 0x19ac0ff82c708da 0x1db4012816a802b 0xdb4030839f0332 0x152400a84fb018e) (w 0x19ac2ef8017001a 0xb1c2d7800b125e 0x22bc249806908da 0x25e4400811b124a))) (q (q (w 0x2e00c82010d8a 0x2c006c6c51045 0x200410480128017 0xe0c008873b125e) (w 0x22bc42084930a0a 0x21dc36289790236 0x151c01540118d7e 0x4c00e84928027)) (q (w 0x208c001881b0cba 0x206440b880b100a 0x1afc43b800b0022 0x64c0178b0d0002) (w 0x120404e88408003 0xcdc047892f0a0a 0x21dc32184930a52 0x24940c2811d0202)))))) (q (q (q (q (q (w 0x217c1b686bf0236 0x30c36282990206 0x3cc0858115016a 0x19bc04983cf0122) (w 0x4586800d001e 0x49c06f4001805e 0x6a40ef400b8122 0x3ac07680770142)) (q (w 0x1940a485490332 0x2c0038035009a 0x33c048808305d2 0x22bc002885e800f) (w 0x216a005c0d3113a 0x1606980051782 0x1445384e71151 0xc9c0058003026e))) (q (q (w 0x1644e806b01a6 0x246402b800317ed 0x5340238005114a 0xd5c003400580d6) (w 0x3004393400789c2 0x1dbc3d482330842 0x1c742d7873d14e2 0x3a448f87190e36)) (q (w 0x2a5c0e0813f14a6 0x34c03581131782 0x257411c400b83fa 0x1e1c15589a10f6e) (w 0x21c11d81070222 0x15ac20184e70152 0x229c45485af0c86 0x4dc5d6800b1156)))) (q (q (q (w 0x7f425480070006 0x1ac0a683cf01a6 0x3f435f8b0d113a 0x458686bf000a) (w 0x1afc0024007805e 0x16000802f161a 0x2438e87a9169d 0x32c02080a9152e)) (q (w 0x16bc321811301ea 0x22bc4a488a31082 0x22740358939124a 0x22a2004c0d30952) (w 0x2c453882d003a 0x240018137175a 0x241a004c89d01a6 0xc00989131782))) (q (q (w 0x1afc00488a51232 0x2c34003809b000a 0x16000814d005e 0x2fc0b782c30a49) (w 0x1dbc3d482330aee 0x1c6c38e846b0e7a 0x1e6408680a90e32 0x23ac42f89490b5e)) (q (w 0x34c0358939124a 0x2462003c00f0d8a 0x1afc00380098d8a 0x26841228026800f) (w 0xaac3c38267138e 0x8ec08081070222 0x15ac20184e7010e 0x24e4049892f1406))))) (q (q (q (q (w 0x24942d780a911d6 0x17e415f400b80d6 0x33458980a104ae 0x152410d802501c6) (w 0x20c2ff801f009a 0x24c1ef85df0122 0x1a5c522400d8792 0x162444981bd0b4e)) (q (w 0x18bc04485210f1a 0x210457e85050706 0xf7c0068a81010a 0x2524321800b0bbe) (w 0x24e449284e111d6 0x24c0a683cf0122 0xf2435f800f0cde 0x1b1406984a9000e))) (q (q (w 0x40028b0d0012 0x1b344644001805e 0x40178b0d0d8a 0x165e080d28003) (w 0x600089eb0119 0x250c05580030b69 0x242c5868add0cda 0x1cac003c821128e)) (q (w 0x1302004c00111fe 0xc33181190b6a 0x251c41080091286 0x250a004c00111fe) (w 0x1449680030e56 0x448b800901a6 0x265868942800b 0x61419b892d0006)))) (q (q (q (w 0x45407380bb0a52 0x248c410800701e6 0x22b433780930122 0x2f0c4c94007928e) (w 0x1af44968049128a 0x2c344a18003022e 0x239c4a3812101a6 0x53445680931246)) (q (w 0x23fc002800700d6 0x34a001c001122e 0x25141b4892d09ce 0x35c0f980bd014e) (w 0x14c41f8101010a 0x231c03e810f015e 0x24c003806b0006 0x239c4918005115a))) (q (w 0x44a3891711fe 0x8fc36c894a8003 0xe00086cb0002 0xc4a386c70011) (w 0x2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,Z804,(R u36 Z1770 36),(R u57 Z2916 57)⟩,⟨⟨Z286,Z4014,Z286,Z286⟩,(R u85 Z1069 85),(R u57 Z2080 57),(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨Z512,(R Z4121 u42 42),Z512,Z512⟩,Z1319,Z2343,Z3341⟩,⟨Z647,Z1515,Z2615,Z3658⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3936 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R u36 Z1844 36) u44 44),(R u121 Z2933 121)⟩,⟨⟨Z346,(R Z4054 u42 42),Z346,Z346⟩,(R u85 Z1112 85),Z2166,Z3158⟩,⟨⟨Z532,(R Z4142 u114 114),Z532,Z532⟩,(R Z1363 u28 28),Z2382,Z3449⟩,⟨Z701,Z1549,Z2649,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1910 37),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2218,(R u128 Z3293 128)⟩,⟨⟨Z557,(R Z4161 u63 63),Z557,Z557⟩,Z1423,Z2424,Z3515⟩,⟨Z747,Z1592,(R u101 (R u85 Z2736 85) 101),Z3816⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z3980 u63 63),(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z990 20),(R u101 Z1997 101),(R Z3024 u63 63)⟩,⟨⟨Z489,Z4090,Z489,Z489⟩,(R u57 Z1248 57),(R Z2274 u100 100),(R u128 Z3316 128)⟩,⟨Z603,Z1470,(R u128 Z2473 128),Z3589⟩,⟨Z777,Z1659,Z2838,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1808,(R u57 Z2921 57)⟩,⟨⟨Z290,(R Z4039 u42 42),Z290,Z290⟩,(R u21 Z1078 21),(R u121 Z2102 121),(R u128 Z3091 128)⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,Z1327,Z2359,Z3412⟩,⟨Z657,Z1519,Z2623,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u121 Z2937 121)⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,(R u21 Z1131 21),Z2170,(R Z3181 u64 64)⟩,⟨⟨Z542,(R (R Z4147 u63 63) u114 114),Z542,Z542⟩,Z1369,Z2389,Z3458⟩,⟨Z707,Z1554,(R u36 (R u20 Z2657 20) 36),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z943 20),(R u101 Z1933 101),(R u121 Z2973 121)⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,Z1216,Z2250,(R u128 Z3297 128)⟩,⟨⟨Z562,Z4165,Z562,Z562⟩,Z1430,Z2428,Z3522⟩,⟨Z756,Z1598,Z2753,Z3830⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3991,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R (R u20 Z1011 20) u28 28),(R u36 Z2016 36),(R u121 Z3029 121)⟩,⟨⟨Z496,(R Z4096 u56 56),Z496,Z496⟩,(R u121 Z1268 121),(R u37 Z2291 37),Z3321⟩,⟨Z613,(R u85 Z1488 85),Z2488,Z3615⟩,⟨Z783,(R u37 (R u1 Z1678 1) 37),Z2850,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R Z1813 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z300,Z4045,Z300,Z300⟩,(R u21 Z1085 21),Z2148,Z3102⟩,⟨⟨Z521,(R Z4133 u114 114),Z521,Z521⟩,Z1336,Z2367,Z3428⟩,⟨Z671,Z1533,Z2639,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z894 20),(R u101 Z1896 101),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,(R u85 Z1159 85),(R Z2192 u44 44),Z3209⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,Z1377,Z2412,Z3501⟩,⟨Z719,Z1561,(R u36 (R u20 Z2667 20) 36),Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3968,(R u65 Z127 65),(R u65 Z127 65)⟩,Z954,(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨⟨Z470,(R Z4082 u42 42),Z470,Z470⟩,Z1228,Z2259,(R u128 Z3301 128)⟩,⟨(R (R Z588 u28 28) u44 44),Z1439,Z2435,Z3564⟩,⟨Z763,Z1608,(R Z2776 u56 56),Z3861⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4001 u114 114),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 Z1048 21),Z2047,(R u121 Z3039 121)⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,Z1282,(R u101 Z2311 101),Z3326⟩,⟨Z617,Z1503,Z2562,Z3619⟩,⟨Z789,(R u101 (R u65 Z1704 65) 101),Z2858,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3932 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z820,(R u36 Z1824 36),(R u57 Z2929 57)⟩,⟨⟨Z335,(R Z4049 u63 63),Z335,Z335⟩,(R u85 Z1107 85),Z2158,(R u121 Z3132 121)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,Z1340,Z2373,Z3436⟩,⟨Z692,Z1543,Z2644,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z899 20),(R u37 Z1906 37),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z434 65),(R Z4068 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),Z2205,(R u128 Z3247 128)⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,Z1391,Z2417,Z3509⟩,⟨Z723,Z1584,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨Z141,(R Z3973 u114 114),Z141,Z141⟩,Z981,(R u101 Z1985 101),(R u57 Z3003 57)⟩,⟨⟨(R Z481 u42 42),Z4086,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1235,Z2268,(R u128 Z3307 128)⟩,⟨Z594,(R Z1446 u84 84),(R Z2459 u64 64),Z3570⟩,⟨Z773,(R (R Z1632 u28 28) u64 64),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨Z247,(R Z4009 u56 56),Z247,Z247⟩,(R u85 Z1062 85),(R Z2058 u100 100),(R (R (R Z3073 u44 44) u64 64) u188 188)⟩,⟨⟨Z504,(R Z4115 u42 42),Z504,Z504⟩,(R Z1311 u28 28),Z2325,Z3333⟩,⟨(R Z639 u5 5),Z1511,Z2594,Z3652⟩,⟨Z794,(R Z1737 u42 42),(R u128 Z2903 128),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3917 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,Z805,(R u36 Z1773 36),(R u57 Z2917 57)⟩,⟨⟨Z287,(R Z4015 u63 63),Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),(R (R (R (R Z3078 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨Z513,(R Z4122 u42 42),Z513,Z513⟩,Z1322,Z2344,Z3372⟩,⟨Z648,Z1516,Z2616,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R u121 Z2934 121)⟩,⟨⟨(R Z352 u69 69),Z4055,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1128,Z2167,Z3178⟩,⟨⟨Z538,(R (R Z4144 u56 56) u114 114),Z538,Z538⟩,(R Z1364 u28 28),Z2383,Z3452⟩,⟨Z702,Z1550,(R u36 Z2650 36),Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z933 u84 84) u114 114),(R u37 Z1911 37),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u20 Z1187 20),Z2219,(R u128 Z3294 128)⟩,⟨⟨Z558,(R Z4162 u56 56),Z558,Z558⟩,Z1424,Z2425,Z3517⟩,⟨Z749,Z1595,(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3984,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u20 Z1001 20),(R u101 Z2000 101),(R u121 Z3026 121)⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R u57 Z1251 57),Z2276,Z3317⟩,⟨Z605,(R u85 Z1475 85),(R u128 Z2477 128),Z3610⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2839,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,Z1809,(R u57 Z2922 57)⟩,⟨⟨Z291,Z4041,Z291,Z291⟩,(R u21 Z1080 21),(R u121 Z2106 121),(R u128 Z3095 128)⟩,⟨⟨Z518,(R Z4129 u56 56),Z518,Z518⟩,Z1328,Z2361,Z3417⟩,⟨Z660,Z1520,Z2624,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨Z401,Z4059,Z401,Z401⟩,(R u21 Z1142 21),Z2187,(R Z3182 u64 64)⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,Z1372,Z2391,Z3460⟩,⟨Z713,Z1556,(R u36 Z2661 36),Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3965,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z944 20),(R u101 Z1936 101),(R u121 Z2975 121)⟩,⟨⟨Z460,Z4077,Z460,Z460⟩,Z1218,Z2252,(R u128 Z3298 128)⟩,⟨⟨Z564,(R Z4166 u63 63),Z564,Z564⟩,Z1432,Z2429,Z3524⟩,⟨Z757,Z1599,Z2770,Z3837⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z3996 u42 42),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R (R u20 Z1013 20) u28 28),(R u36 Z2022 36),(R u121 Z3036 121)⟩,⟨⟨Z497,Z4097,Z497,Z497⟩,(R u121 Z1271 121),Z2299,Z3322⟩,⟨Z614,Z1496,(R u57 Z2490 57),Z3616⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),Z2852,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3929 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,(R Z1814 u100 100),(R u57 Z2926 57)⟩,⟨⟨(R Z323 u5 5),(R Z4046 u56 56),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),Z2152,Z3105⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1337,Z2368,Z3432⟩,⟨Z681,Z1537,Z2641,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z896 20),(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨Z405,(R Z4064 u63 63),Z405,Z405⟩,(R u85 Z1166 85),(R Z2193 u44 44),(R u128 Z3239 128)⟩,⟨⟨Z547,(R Z4153 u63 63),Z547,Z547⟩,Z1388,Z2413,Z3505⟩,⟨Z720,(R Z1577 u63 63),Z2678,Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3970 u42 42),(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,Z1957,(R u121 Z2982 121)⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,(R Z1230 u84 84),Z2261,(R u128 Z3302 128)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1441 u84 84),Z2437,Z3566⟩,⟨Z767,(R (R Z1628 u28 28) u64 64),Z2795,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4002 u114 114),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,(R u121 Z3040 121)⟩,⟨⟨Z501,(R Z4101 u63 63),Z501,Z501⟩,Z1288,(R u101 Z2316 101),Z3327⟩,⟨Z618,Z1504,Z2563,Z3620⟩,⟨Z790,Z1712,(R u128 Z2893 128),Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z821,(R (R u36 Z1839 36) u44 44),(R u121 Z2930 121)⟩,⟨⟨Z336,Z4050,Z336,Z336⟩,(R u85 Z1108 85),Z2161,(R u121 Z3143 121)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1341,Z2374,Z3437⟩,⟨Z694,Z1544,Z2645,Z3755⟩⟩,⟨⟨⟨Z87,(R Z3953 u114 114),Z87,Z87⟩,Z903,(R u37 Z1907 37),Z2946⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),Z2207,Z3263⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,Z1392,Z2418,Z3510⟩,⟨Z724,Z1585,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3974,(R u20 Z149 20),(R u20 Z149 20)⟩,Z982,(R u101 Z1987 101),(R u57 Z3013 57)⟩,⟨⟨(R Z484 u42 42),(R Z4087 u114 114),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u57 Z1239 57),(R Z2270 u100 100),(R u128 Z3308 128)⟩,⟨Z596,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨Z774,(R u128 Z1642 128),Z2806,Z3875⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4010 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1065 85),(R Z2060 u100 100),(R (R (R Z3074 u28 28) u64 64) u188 188)⟩,⟨⟨Z505,(R Z4117 u42 42),Z505,Z505⟩,(R Z1312 u28 28),Z2329,Z3335⟩,⟨(R Z640 u5 5),Z1512,Z2607,Z3653⟩,⟨Z795,Z1756,Z2908,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,(R u36 Z1774 36),(R u57 Z2918 57)⟩,⟨⟨Z288,(R Z4016 u63 63),Z288,Z288⟩,Z1076,(R u121 Z2096 121),(R u128 Z3084 128)⟩,⟨⟨Z515,(R (R Z4123 u42 42) u63 63),Z515,Z515⟩,Z1325,Z2345,Z3388⟩,⟨Z650,Z1517,Z2618,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121)⟩,⟨⟨Z378,Z4056,Z378,Z378⟩,Z1129,Z2168,(R Z3179 u64 64)⟩,⟨⟨Z539,(R Z4145 u114 114),Z539,Z539⟩,(R Z1365 u28 28),Z2386,Z3454⟩,⟨Z705,Z1552,(R u20 Z2651 20),Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3960 u63 63),(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R u37 Z1913 37),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u20 Z1193 20),Z2220,(R u128 Z3295 128)⟩,⟨⟨Z559,(R Z4163 u56 56),Z559,Z559⟩,Z1426,Z2426,Z3519⟩,⟨Z753,Z1596,(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3986,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u20 Z1002 20),Z2009,(R u121 Z3027 121)⟩,⟨⟨Z492,Z4093,Z492,Z492⟩,Z1256,(R u37 Z2278 37),Z3318⟩,⟨Z611,(R u85 Z1481 85),(R u128 Z2478 128),Z3613⟩,⟨Z781,(R u37 (R u1 Z1672 1) 37),Z2841,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,Z1810,(R u57 Z2923 57)⟩,⟨⟨Z293,(R Z4042 u114 114),Z293,Z293⟩,(R u21 Z1081 21),Z2145,(R u128 Z3096 128)⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,Z1331,Z2362,Z3418⟩,⟨(R Z669 u69 69),Z1527,Z2630,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R u121 Z2939 121)⟩,⟨⟨Z402,(R Z4061 u56 56),Z402,Z402⟩,(R u85 Z1156 85),Z2188,(R Z3184 u64 64)⟩,⟨⟨Z544,(R Z4150 u56 56),Z544,Z544⟩,Z1373,(R Z2408 u63 63),Z3465⟩,⟨Z714,Z1558,(R u20 Z2662 20),Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3966,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u20 Z945 20),(R u101 Z1938 101),(R u121 Z2976 121)⟩,⟨⟨Z462,(R Z4078 u63 63),Z462,Z462⟩,Z1222,Z2253,(R u128 Z3299 128)⟩,⟨⟨Z565,(R Z4167 u63 63),Z565,Z565⟩,Z1433,Z2430,Z3557⟩,⟨Z760,Z1603,Z2771,Z3850⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,(R (R u20 Z1014 20) u28 28),(R u36 Z2029 36),(R u121 Z3037 121)⟩,⟨⟨Z498,Z4098,Z498,Z498⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3323⟩,⟨Z615,Z1500,(R Z2537 u114 114),Z3617⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2855,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,(R Z1815 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,(R u85 Z1104 85),Z2154,(R u57 Z3111 57)⟩,⟨⟨Z524,Z4136,Z524,Z524⟩,Z1338,Z2370,Z3433⟩,⟨Z684,Z1538,Z2642,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3950 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z897 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),(R Z2194 u44 44),(R u128 Z3240 128)⟩,⟨⟨Z548,(R Z4154 u56 56),Z548,Z548⟩,Z1389,Z2414,Z3506⟩,⟨Z721,(R Z1579 u63 63),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z979,Z1958,(R u57 Z3001 57)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R Z1233 u84 84),Z2262,(R u128 Z3303 128)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1442 u84 84),(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z771,(R (R Z1629 u28 28) u64 64),(R Z2801 u114 114),Z3868⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4004,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u85 Z1060 85),Z2053,(R u121 Z3041 121)⟩,⟨⟨Z502,(R Z4102 u63 63),Z502,Z502⟩,(R Z1309 u28 28),(R u101 Z2317 101),Z3328⟩,⟨Z621,Z1507,Z2565,Z3635⟩,⟨Z791,(R u36 Z1724 36),(R u128 Z2894 128),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,(R (R u36 Z1842 36) u44 44),(R u121 Z2931 121)⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,(R u85 Z1109 85),Z2164,(R u121 Z3144 121)⟩,⟨⟨Z530,(R Z4140 u63 63),Z530,Z530⟩,Z1358,Z2376,Z3439⟩,⟨Z695,Z1545,Z2646,Z3756⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z926,(R u37 Z1908 37),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),Z2214,(R u128 Z3291 128)⟩,⟨⟨Z555,Z4158,Z555,Z555⟩,Z1393,Z2420,Z3512⟩,⟨Z740,Z1586,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3977 u56 56),(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z983 u84 84),(R u101 Z1995 101),(R u57 Z3014 57)⟩,⟨⟨Z486,(R Z4088 u114 114),Z486,Z486⟩,(R u57 Z1242 57),(R Z2271 u100 100),(R u128 Z3309 128)⟩,⟨Z599,(R u21 Z1458 21),(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨Z775,(R u128 Z1648 128),(R (R Z2830 u56 56) u63 63),Z3876⟩⟩,⟨⟨⟨Z284,Z4011,Z284,Z284⟩,(R u85 Z1066 85),Z2064,(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨Z506,(R Z4119 u42 42),Z506,Z506⟩,Z1313,Z2332,Z3337⟩,⟨(R Z644 u5 5),Z1513,Z2612,Z3654⟩,⟨Z796,(R (R Z1761 u100 100) u114 114),(R u57 Z2914 57),(R Z3910 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1782,(R u57 Z2919 57)⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R u21 Z1077 21),(R u121 Z2100 121),(R u128 Z3090 128)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,Z1326,Z2356,Z3395⟩,⟨Z656,Z1518,Z2619,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u121 Z2936 121)⟩,⟨⟨Z395,(R Z4057 u114 114),Z395,Z395⟩,(R u21 Z1130 21),Z2169,(R Z3180 u64 64)⟩,⟨⟨Z541,(R Z4146 u114 114),Z541,Z541⟩,(R Z1366 u28 28),Z2387,Z3456⟩,⟨Z706,Z1553,(R u20 Z2656 20),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z941 20),(R u101 Z1932 101),(R u57 Z2955 57)⟩,⟨⟨Z455,(R Z4075 u56 56),Z455,Z455⟩,(R u20 Z1199 20),Z2222,(R u128 Z3296 128)⟩,⟨⟨Z560,(R (R Z4164 u56 56) u63 63),Z560,Z560⟩,Z1427,Z2427,Z3521⟩,⟨Z755,Z1597,(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3988,(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R u20 Z1010 20) u28 28),Z2011,(R u121 Z3028 121)⟩,⟨⟨Z495,(R Z4095 u56 56),Z495,Z495⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3319⟩,⟨Z612,(R u85 Z1482 85),Z2483,Z3614⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),Z2849,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,Z1811,(R u57 Z2924 57)⟩,⟨⟨(R Z298 u69 69),Z4044,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),Z2147,(R u128 Z3097 128)⟩,⟨⟨Z520,(R Z4132 u63 63),Z520,Z520⟩,Z1335,Z2366,Z3427⟩,⟨(R Z670 u69 69),Z1532,Z2636,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R u101 Z1895 101),(R u121 Z2940 121)⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,(R u85 Z1157 85),(R Z2191 u44 44),(R u128 Z3200 128)⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,Z1375,Z2411,Z3500⟩,⟨Z718,Z1559,(R u36 (R u20 Z2663 20) 36),Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z946 20),(R u101 Z1940 101),(R u121 Z2978 121)⟩,⟨⟨Z465,(R Z4081 u42 42),Z465,Z465⟩,Z1224,Z2256,(R u128 Z3300 128)⟩,⟨(R Z587 u44 44),Z1436,Z2432,Z3563⟩,⟨Z761,Z1606,Z2773,Z3854⟩⟩,⟨⟨⟨Z178,Z4000,Z178,Z178⟩,(R (R u20 Z1015 20) u28 28),Z2046,(R u121 Z3038 121)⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3325⟩,⟨Z616,Z1501,Z2551,Z3618⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),Z2856,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,(R u36 Z1822 36),(R u57 Z2928 57)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u85 Z1105 85),Z2156,(R u57 Z3112 57)⟩,⟨⟨Z525,(R Z4137 u56 56),Z525,Z525⟩,Z1339,Z2372,Z3434⟩,⟨Z690,Z1539,Z2643,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z898 20),Z1905,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z411 1),Z4066,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R Z2195 u44 44),(R u128 Z3241 128)⟩,⟨⟨Z550,(R Z4155 u56 56),Z550,Z550⟩,Z1390,Z2416,Z3508⟩,⟨Z722,Z1580,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,Z980,(R u37 Z1960 37),(R u57 Z3002 57)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R Z1234 u84 84),Z2265,(R u128 Z3304 128)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1445 u84 84),(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z772,(R (R Z1631 u28 28) u64 64),(R Z2802 u114 114),Z3873⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4007,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u85 Z1061 85),Z2057,Z3052⟩,⟨⟨Z503,(R Z4114 u42 42),Z503,Z503⟩,(R Z1310 u28 28),(R u101 Z2322 101),Z3331⟩,⟨Z622,Z1510,Z2567,Z3641⟩,⟨Z793,(R u36 Z1728 36),(R u128 Z2902 128),(R Z3907 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z827,(R (R u36 Z1843 36) u44 44),(R u121 Z2932 121)⟩,⟨⟨Z344,Z4052,Z344,Z344⟩,(R u85 Z1110 85),Z2165,Z3155⟩,⟨⟨Z531,(R Z4141 u114 114),Z531,Z531⟩,(R Z1362 u28 28),Z2379,Z3447⟩,⟨Z697,Z1548,Z2647,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3957 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z931 u84 84) u114 114),(R u37 Z1909 37),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z443 65),(R Z4071 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,Z2217,(R u128 Z3292 128)⟩,⟨⟨Z556,(R Z4160 u63 63),Z556,Z556⟩,Z1421,Z2421,Z3514⟩,⟨Z743,Z1591,(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3978,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R Z985 u84 84),(R u101 Z1996 101),(R u57 Z3015 57)⟩,⟨⟨Z488,Z4089,Z488,Z488⟩,(R u57 Z1245 57),(R Z2273 u100 100),(R u128 Z3314 128)⟩,⟨Z600,(R u21 Z1461 21),(R u128 Z2464 128),Z3579⟩,⟨Z776,Z1653,Z2837,Z3877⟩⟩,⟨⟨⟨Z285,Z4012,Z285,Z285⟩,(R u85 Z1068 85),(R u57 Z2076 57),(R (R (R Z3076 u28 28) u44 44) u188 188)⟩,⟨⟨Z507,(R (R Z4120 u42 42) u56 56),Z507,Z507⟩,(R Z1314 u28 28),Z2333,Z3339⟩,⟨Z645,Z1514,Z2613,Z3656⟩,⟨Z797,Z1765,(R u57 Z2915 57),(R Z3914 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
