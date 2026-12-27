import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2743002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 131952670539816) (lf 88521357598865) (lf 88521357598865)) (lf 69823350956063) (lf 53332555735073)) (node (node (lf 112161730035853) (lf 3162443) (lf 112161730035853) (lf 112161730035853)) (node (lf 10920940892388331929636) (lf 16913031292) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127008023109831) (lf 132506789404901)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 11745419407) (lf 7449747535) (lf 1080995317913796782)) (node (node (lf 85837127537679366701088780) (lf 10470015004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 105015642742935) (lf 6376104027) (lf 69826438225983))) (node (node (node (lf 78582687194285503361908741) (lf 3506473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8264866511433774596240) (lf 136351522422836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864796144299262110) (lf 1153045214430625952)) (node (node (lf 97316511015053) (lf 3277149) (lf 97316511015053) (lf 97316511015053)) (node (lf 1044928033423917192) (lf 14362173526) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 118209782210711) (lf 123154966773776) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446929) (lf 14966972559) (lf 9445818464107210014928)) (node (node (lf 8117288054694580748428) (lf 131951999451166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845856923) (lf 53332555702301) (lf 1157561459784024256))) (node (node (node (lf 13355901063) (lf 3506485) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 12214845494) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153027620231151792) (lf 1062977070778040484)) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 15772450916) (lf 1417261) (lf 1417261)) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 88520954929301) (lf 10201096216) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607913) (lf 114912858284177) (lf 1040439)) (node (node (lf 105014031999119) (lf 13423108168) (lf 105014031999119) (lf 105014031999119)) (lf 68723570810925) (lf 14832738461) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 14362001475) (lf 100617059377319) (lf 100617059377319)) (lf 13758963909) (lf 66527500755045)) (node (node (lf 10537312403) (lf 3539313) (lf 10537312403) (lf 10537312403)) (node (lf 15906349229) (lf 16913358972) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 8855504637150434525356)) (node (node (lf 102814874558611) (lf 92369446043676) (lf 102814874558611) (lf 102814874558611)) (lf 169328817643540) (lf 8855446076609906966672) (lf 68726792364093)) (node (node (lf 53328528793617) (lf 16912449571) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472861) (lf 123710025195735) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 123705863954577) (lf 100067638165556) (lf 123705863954577) (lf 123705863954577)) (lf 69823216607263) (lf 1585320401457250336)) (node (node (lf 9961593105863934074886) (lf 3293515) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 10920940892388331913224) (lf 123158724870216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (lf 16040452239) (lf 5302181903) (lf 62129722499121)) (node (node (lf 88521223397525) (lf 98966650126366) (lf 88521223397525) (lf 88521223397525)) (lf 104465886920854) (lf 14967087323) (lf 141304224751809))) (node (node (node (lf 4764803079) (lf 3244331) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (lf 11806208975238779502624) (lf 59930162274341)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 483373) (lf 138552827412566) (lf 483373) (lf 483373)) (lf 936859236700815496) (lf 9150666052579048063144)) (node (node (lf 7896026205551489900690) (lf 131951059927056) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 97318524493969) (lf 62127843434569) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 11274616867) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 15101305051) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3178813) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620096835744) (lf 1892455)) (node (node (lf 29138736029715) (lf 3244397) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 15301853284) (lf 4094009381) (lf 4094009381)) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 84122707067016) (lf 123155503644696) (lf 84122707067016) (lf 84122707067016)) (lf 8855234388183685070992) (lf 123709085556937) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 15033720928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 1826911) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3178821) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875314855) (lf 15301640259) (lf 127005875314855) (lf 127005875314855)) (lf 1026932878649893058) (lf 66527500755017)) (node (node (lf 12147957909) (lf 3449251) (lf 12147957909) (lf 12147957909)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 14027432133) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 10469531676) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995749) (lf 1605780) (lf 1711436585126035516)) (node (node (lf 53328528777241) (lf 98967321215016) (lf 53328528777241) (lf 53328528777241)) (lf 139100905906333) (lf 123710025097375) (lf 3293463)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 96114251522628260181950494) (lf 123710025113761)) (node (node (lf 96217938927759) (lf 3244369) (lf 96217938927759) (lf 96217938927759)) (node (lf 128104447402121) (lf 15772221512) (lf 128104447402121) (lf 128104447402121)) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 100615582834823) (lf 9663963152) (lf 100615582834823) (lf 100615582834823)) (lf 62125695688745) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 103914386186381) (lf 13087522846) (lf 103914386186381) (lf 103914386186381)) (lf 4094124059) (lf 14967070875) (lf 141303956250849))) (node (node (node (lf 4765048839) (lf 3440943) (lf 4765048839) (lf 4765048839)) (node (lf 1859747) (lf 123157516910646) (lf 1859747) (lf 1859747)) (lf 1441187618913386528) (lf 1603338648727093284)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 1433773) (lf 15033262176) (lf 1433773) (lf 1433773)) (lf 1044949476249731208) (lf 893035)) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849681) (lf 62128917192781) (lf 1859763)) (node (node (lf 86440483642843358226989070) (lf 12214255651) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723570860061) (lf 14832853149) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 3162431) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682631049378) (lf 12885778496) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1614019) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 3211631) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 1794243) (lf 132507057823949)) (node (node (lf 17044376608787) (lf 15771828248) (lf 17044376608787) (lf 17044376608787)) (lf 12148170899) (lf 123709085556881) (lf 2097401)) (node (node (lf 1318945) (lf 15436374118) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 53332690001999) (lf 3260687))) (node (node (node (lf 900812294652502150) (lf 3342661) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 127005875298439) (lf 1925187) (lf 127005875298439) (lf 127005875298439)) (lf 47833655336967) (lf 62129454227497)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228243495) (lf 16912466044) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 69826438094895)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (lf 103366241173652) (lf 52232641372183) (lf 141304224768189)) (node (node (lf 35736342700049) (lf 13087604776) (lf 35736342700049) (lf 35736342700049)) (lf 35738356244535) (lf 1008928926708973726) (lf 3473689)))) (node (node (node (node (lf 1409392645) (lf 3375401) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 126455917625396) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372703) (lf 1153045214564942032)) (node (node (lf 113810124955783) (lf 3359063) (lf 113810124955783) (lf 113810124955783)) (node (lf 128104984289417) (lf 13422805064) (lf 128104984289417) (lf 128104984289417)) (lf 128106595147973) (lf 132506789388457)) (node (node (lf 118208171532435) (lf 105562780467216) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446957) (lf 14966972615) (lf 132507192107185)) (node (node (lf 121508719763613) (lf 125354929586206) (lf 121508719763613) (lf 121508719763613)) (lf 16845873339) (lf 68725987057755) (lf 1157563659344281824))) (node (node (node (lf 10134610055) (lf 3309873) (lf 10134610055) (lf 10134610055)) (node (lf 55528894308389) (lf 15772074038) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 1433763) (lf 138553498501216) (lf 1433763) (lf 1433763)) (lf 876621) (lf 1925347)) (node (node (lf 1261025489527685140) (lf 92369177608216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106114751766673) (lf 62128917192721) (lf 991319)) (node (node (lf 86441664369572614550765582) (lf 1597475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221912093) (lf 15101304989) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239321546759) (lf 138551351017536) (lf 30239321546759) (lf 30239321546759)) (lf 55530505183301) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 3408241) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 16108052592) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 132507057627309)) (node (node (lf 10404369013426501148690) (lf 10201579544) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6863008549520194945170) (lf 132505178546321) (lf 16980598971)) (node (node (lf 53328528793629) (lf 16107044899) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138589) (lf 53332689936415) (lf 3178773))) (node (node (node (lf 9887797121271134789636) (lf 3424585) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1384489) (lf 16107724912) (lf 1384489) (lf 1384489)) (lf 113812943986823) (lf 66528037642313)) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 15906480269) (lf 132507192058063)) (node (node (lf 51129237020685) (lf 15771861020) (lf 51129237020685) (lf 51129237020685)) (lf 1499191) (lf 14430027926) (lf 1153060609606779068)) (node (node (lf 88521357631641) (lf 125355600674856) (lf 88521357631641) (lf 88521357631641)) (lf 35738356211743) (lf 1843297) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 136350717116456) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 1585320401457348688)) (node (node (lf 17043571204103) (lf 3195211) (lf 17043571204103) (lf 17043571204103)) (node (lf 89464347790445215167578120) (lf 1032259) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 5436465167) (lf 1080995317913600174)) (node (node (lf 85837127663781805736280084) (lf 10603487262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465887019174) (lf 6241869851) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 138550545711156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 860289795624386718) (lf 15504023779)) (node (node (lf 6493974569610265067656) (lf 3293533) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1044931881915957384) (lf 15772336214) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128106595131529) (lf 136905372803241)) (node (node (lf 118209782145159) (lf 125353990062096) (lf 118209782145159) (lf 118209782145159)) (lf 91882494582086001678942224) (lf 8781650092566125265038) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 136350046027806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 68725987057693) (lf 9482761497348356702400))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 12885450816) (lf 99517413531813) (lf 99517413531813)) (lf 1153027620231151776) (lf 1044961022799544484)) (node (node (lf 801725406134829203) (lf 3539301) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703013) (lf 131956697071716) (lf 3288703013) (lf 3288703013)) (lf 1695949) (lf 68727060930605)) (node (node (lf 84122774184073) (lf 13087473688) (lf 84122774184073) (lf 84122774184073)) (lf 132503030800529) (lf 132506252353743) (lf 843863)) (node (node (lf 122608365592727) (lf 14362001443) (lf 122608365592727) (lf 122608365592727)) (lf 68723570810909) (lf 16980353181) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 3506497) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 14362894422) (lf 96218610196615) (lf 96218610196615)) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 12147925139) (lf 3252619) (lf 12147925139) (lf 12147925139)) (node (lf 15906218125) (lf 1032299) (lf 15906218125) (lf 15906218125)) (lf 7315497029) (lf 9298240007368015970476)) (node (node (lf 120407060603027) (lf 98966515908636) (lf 120407060603027) (lf 120407060603027)) (lf 169328347742228) (lf 14832672917) (lf 208915598770268)) (node (node (lf 53330676293663) (lf 16912769148) (lf 53330676293663) (lf 53330676293663)) (lf 103915996946589) (lf 123710025195679) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 96114251527134608856891438) (lf 1585320401323032608)) (node (node (lf 87420906365063) (lf 3342667) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121824421) (lf 125357748158536) (lf 97318121824421) (lf 97318121824421)) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 87421443301511) (lf 83572547584016) (lf 87421443301511) (lf 87421443301511)) (lf 8781505959783715618958) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 121506840682651) (lf 100066161770526) (lf 121506840682651) (lf 121506840682651)) (lf 855784546461073558) (lf 16846135515) (lf 141304224686305))) (node (node (node (lf 1543626759) (lf 3260715) (lf 1543626759) (lf 1543626759)) (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (lf 1441187619047702576) (lf 1603340847951945796)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 385059) (lf 14362329174) (lf 385059) (lf 385059)) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 7896026205551422750854) (lf 136349106503696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849705) (lf 62128917192783) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 11275624488) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 40133852209159) (lf 3195197) (lf 40133852209159) (lf 40133852209159)) (node (lf 810742502202319010) (lf 123158187999296) (lf 810742502202319010) (lf 810742502202319010)) (lf 1597507) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 3309933) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020201997) (lf 15435915366) (lf 3020201997) (lf 3020201997)) (lf 1695939) (lf 110016824881924623630434348)) (node (node (lf 87971199107208) (lf 125354526933016) (lf 87971199107208) (lf 87971199107208)) (lf 8855301943827497320592) (lf 132505178579145) (lf 25233924200)) (node (node (lf 8191210140627843104910) (lf 15301640227) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557187765) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774343) (lf 15302418532) (lf 127004935774343) (lf 127004935774343)) (lf 1630279) (lf 66527500754985)) (node (node (lf 12147990677) (lf 3473785) (lf 12147990677) (lf 12147990677)) (node (lf 4228259887) (lf 16107159664) (lf 4228259887) (lf 4228259887)) (lf 14832771277) (lf 62129856897103)) (node (node (lf 981886983952629915) (lf 13087506460) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517816152213) (lf 14765555860) (lf 1711436585126035516)) (node (node (lf 35736342732817) (lf 100066832859176) (lf 35736342732817) (lf 35736342732817)) (lf 7084401006900703232156) (lf 122610245099679) (lf 3375385)))) (node (node (node (node (lf 106663500726406) (lf 3260711) (lf 106663500726406) (lf 106663500726406)) (node (lf 106113677893777) (lf 117659824472116) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405495) (lf 141302345490593)) (node (node (lf 113810124972175) (lf 3260753) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318121808009) (lf 131954818023496) (lf 97318121808009) (lf 97318121808009)) (lf 12101532526851584983048) (lf 128108608430249)) (node (node (lf 118207768879239) (lf 92368640737296) (lf 118207768879239) (lf 118207768879239)) (lf 62126769446959) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 121506572230797) (lf 109961766567966) (lf 121506572230797) (lf 121506572230797)) (lf 4228341787) (lf 16846119067) (lf 141303956250817))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 106115691421857) (lf 13134568226422339960868)) (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (node (lf 1417379) (lf 15772418144) (lf 1417379) (lf 1417379)) (lf 647245) (lf 909419)) (node (node (lf 18143619751945) (lf 86871619387416) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 62128917192777) (lf 16779067570)) (node (node (lf 86441664234464075638292494) (lf 12215148598) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738221977645) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 40133852274697) (lf 3211583) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 15772155968) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 1071984270166999238)) (node (node (lf 29139004465157) (lf 3285391) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 1925339) (lf 132507057823917)) (node (node (lf 32437673631771) (lf 131951596797976) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 132505178579089) (lf 2040040)) (node (node (lf 18144022470681) (lf 1925155) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 69825498701911) (lf 3293455))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 6715398561535624495238) (lf 1597547) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217821735768159698950) (lf 66527500738633)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 13758931085) (lf 110621361578709332567834702)) (node (node (lf 33537051025429) (lf 125354795368476) (lf 33537051025429) (lf 33537051025429)) (lf 99517749035156) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 53328528744465) (lf 109962437656616) (lf 53328528744465) (lf 53328528744465)) (lf 35738356244511) (lf 1008928926708908190) (lf 3490073)))) (node (node (node (node (lf 2483200005) (lf 3408169) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 12080472116) (lf 123705863905425) (lf 123705863905425)) (lf 106115691307167) (lf 1013431976714698912)) (node (node (lf 927837191354310790) (lf 3359067) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 792726454291169416) (lf 123159664394326) (lf 792726454291169416) (lf 792726454291169416)) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 118209782145171) (lf 9664225296) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 16040714439) (lf 141303419347153)) (node (node (lf 103914386137229) (lf 126454441230366) (lf 103914386137229) (lf 103914386137229)) (lf 12819325083) (lf 53332555816989) (lf 1157563659344281792))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 55528088969221) (lf 131953610063926) (lf 55528088969221) (lf 55528088969221)) (lf 141300197728433) (lf 128108474179749)) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (node (lf 1532079) (lf 15033417824) (lf 1532079) (lf 1532079)) (lf 745551) (lf 2056427)) (node (node (lf 1261021641035644936) (lf 98966247473176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 991287)) (node (node (lf 105014166282391) (lf 1335363) (lf 105014166282391) (lf 105014166282391)) (lf 68723839311917) (lf 139103322218701) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 56628540153895) (lf 12885934144) (lf 56628540153895) (lf 56628540153895)) (lf 55530236715013) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611185293) (lf 16643981419) (lf 11611185293) (lf 11611185293)) (lf 6241787981) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 86871887822876) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 132506252353681) (lf 16846119099)) (node (node (lf 35736342749209) (lf 16107462768) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 69825498701855) (lf 3195157))) (node (node (node (lf 95118293082253) (lf 3457353) (lf 95118293082253) (lf 95118293082253)) (node (lf 22542605918217) (lf 16643981379) (lf 22542605918217) (lf 22542605918217)) (lf 127008023060679) (lf 66528037642281)) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (lf 11879702671) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 51131384569877) (lf 131951865233436) (lf 51131384569877) (lf 51131384569877)) (lf 34638307581975) (lf 122060220711062) (lf 1139548160517701820)) (node (node (lf 88521357631633) (lf 126455112319016) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956087) (lf 53332690051153) (lf 3440925))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (lf 34638307647519) (lf 1585320401457348640)) (node (node (lf 25840603766799) (lf 3244363) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940888539839889416) (lf 1597566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 12819226767) (lf 6375989319) (lf 1076488969238724782)) (node (node (lf 85837127663781805736280076) (lf 10940039198) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 104465887019158) (lf 6376087579) (lf 141304224751857))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 1335331) (lf 12080627764) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 8634112179769926238370)) (node (node (lf 7674566190327676371080) (lf 3342685) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1044931881915941000) (lf 131955757547606) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 128107132035209) (lf 132506789159081)) (node (node (lf 6715326495144419672198) (lf 126453501706256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 91882494649641645491191824) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 138549069316126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 68725718491165) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595480224) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 1679555) (lf 68726792429645)) (node (node (lf 720660063086346376) (lf 109961363914776) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607889) (lf 123709085573265) (lf 843831)) (node (node (lf 7010483411371519295630) (lf 14362632278) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570745373) (lf 139103053652125) (lf 3195149))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (lf 15369576645) (lf 62129454243913)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488437388) (lf 1925246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 102815008776339) (lf 100066027552796) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136010772) (lf 1802436) (lf 208915598770236)) (node (node (lf 18143888220177) (lf 1032227) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971885) (lf 123710025162959) (lf 3227927)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 12080144436) (lf 88521223381137) (lf 88521223381137)) (lf 96114251527134608856891422) (lf 141302345490653)) (node (node (lf 96216999387271) (lf 3178833) (lf 96216999387271) (lf 96216999387271)) (node (lf 92919941079177) (lf 126457259802696) (lf 92919941079177) (lf 92919941079177)) (lf 1646665) (lf 132506789404841)) (node (node (lf 100615985504407) (lf 85771570872336) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 6375989263) (lf 13577312605488510992432)) (node (node (lf 103914386186389) (lf 105563719991326) (lf 103914386186389) (lf 103914386186389)) (lf 1531963) (lf 14832853147) (lf 141304224686273))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (lf 1441187619047702560) (lf 1603340847951945764)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 483375) (lf 125359358771296) (lf 483375) (lf 483375)) (lf 1044945627757707400) (lf 9150634525732254580904)) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (lf 106114751783057) (lf 53331750395977) (lf 2056419)) (node (node (lf 34636696870935) (lf 12080021539) (lf 34636696870935) (lf 34636696870935)) (lf 33539064504349) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 3277117) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026915284316102818) (lf 125357211287616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 565315) (lf 131407277777063)) (node (node (lf 15944596496389) (lf 3342701) (lf 15944596496389) (lf 15944596496389)) (node (lf 7315234853) (lf 15772467302) (lf 7315234853) (lf 7315234853)) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 87971199090824) (lf 126454038577176) (lf 87971199090824) (lf 87971199090824)) (lf 12282405043) (lf 114912724066449) (lf 17181909224)) (node (node (lf 8191210140627843072142) (lf 15302156388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187741) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 756688309946753158) (lf 3227973) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 100617059360903) (lf 15435874371) (lf 100617059360903) (lf 100617059360903)) (lf 47834058006599) (lf 57731273269289)) (node (node (lf 810733705035423890) (lf 3506553) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719375) (lf 138555109113976) (lf 3288719375) (lf 3288719375)) (lf 15906513101) (lf 69826572574799)) (node (node (lf 981886983818403986) (lf 109961632350236) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 14765555860) (lf 141304224768237)) (node (node (lf 53328528777233) (lf 105564391079976) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401632412) (lf 122609976598687) (lf 3408153)))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 123157382692916) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 141302345474257)) (node (node (lf 113811198713999) (lf 3293521) (lf 113811198713999) (lf 113811198713999)) (node (lf 128104984289445) (lf 136352864600136) (lf 128104984289445) (lf 128104984289445)) (lf 12101532530700077023240) (lf 136905372803301)) (node (node (lf 118209782161559) (lf 98965710602256) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 16040730831) (lf 141303419363565)) (node (node (lf 103914654638229) (lf 117658348077086) (lf 103914654638229) (lf 103914654638229)) (lf 12819341499) (lf 1126021967399051418) (lf 141303956119745))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 128108474425541)) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (node (lf 1532077) (lf 131956428636256) (lf 1532077) (lf 1532077)) (lf 630851) (lf 1941739)) (node (node (lf 10330320810210796666888) (lf 10200834072) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318390276241) (lf 53331750363153) (lf 1040505)) (node (node (lf 86441664369572614550798358) (lf 12885426211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 15101305037) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3244351) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 131954281152576) (lf 30239724216359) (lf 30239724216359)) (lf 1859779) (lf 1071984270166999206)) (node (node (lf 10182728842672787832836) (lf 3342703) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686285) (lf 15436071014) (lf 11879686285) (lf 11879686285)) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 50029859676187) (lf 136349643374616) (lf 50029859676187) (lf 50029859676187)) (lf 12282388627) (lf 132506252353737) (lf 17181909224)) (node (node (lf 18144022470673) (lf 1335403) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021021) (lf 53332690001951) (lf 3457297))) (node (node (node (lf 15944059559941) (lf 3342663) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486322024707362447522) (lf 1925315) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 118211393167559) (lf 66527500738601)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 91277957943850287122137102) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 51129237069845) (lf 126454307012636) (lf 51129237069845) (lf 51129237069845)) (lf 846776247694688404) (lf 14899929286) (lf 1153060609606910172)) (node (node (lf 53330676293657) (lf 117659019165736) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 1008928926440472734) (lf 3522841)))) (node (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 15772057652) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 1153045214564941984)) (node (node (lf 82209907356971112272592904) (lf 3178845) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1044931881915957412) (lf 125358687682646) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 114912455614601) (lf 136904835899561)) (node (node (lf 100615985488007) (lf 109960827043856) (lf 100615985488007) (lf 100615985488007)) (lf 62126769446953) (lf 13893165199) (lf 141303419314385)) (node (node (lf 121506572181645) (lf 10604077086) (lf 121506572181645) (lf 121506572181645)) (lf 16845889723) (lf 68725718605853) (lf 1157563659344150720))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 55528894275589) (lf 136351656640566) (lf 55528894275589) (lf 55528894275589)) (lf 141300197728417) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 1532067) (lf 126459138850916) (lf 1532067) (lf 1532067)) (lf 876623) (lf 1941613)) (node (node (lf 1261025489527685128) (lf 100065759117336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 132503030833297) (lf 123709085573321) (lf 1040487)) (node (node (lf 122608365609119) (lf 1597603) (lf 122608365609119) (lf 122608365609119)) (lf 68723839311901) (lf 139103322218653) (lf 3457285))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 110510650499207) (lf 110510650499207)) (node (lf 56627600613383) (lf 13422362691) (lf 56627600613383) (lf 56627600613383)) (lf 11953832472922519257092) (lf 1908841)) (node (node (lf 10268876947) (lf 3457393) (lf 10268876947) (lf 10268876947)) (node (lf 15906218149) (lf 16644923512) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 10469269532) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 8855446076609906966728) (lf 1135045110511911098)) (node (node (lf 53328528793625) (lf 16643981347) (lf 53328528793625) (lf 53328528793625)) (lf 106115557073053) (lf 69825364418591) (lf 3277077))) (node (node (node (lf 112710479126669) (lf 3490121) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 16644595832) (lf 26940786663433) (lf 26940786663433)) (lf 118210990497927) (lf 62129453998121)) (node (node (lf 30238247673863) (lf 3506557) (lf 30238247673863) (lf 30238247673863)) (lf 16040468655) (lf 1695823) (lf 132507191861423)) (node (node (lf 51131384569869) (lf 136349911810076) (lf 51131384569869) (lf 51131384569869)) (lf 1396149973036613654) (lf 122060220711062) (lf 1153060608667254972)) (node (node (lf 106113677910173) (lf 11275165736) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 53332690051105) (lf 3490077))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910161) (lf 11275321384) (lf 106113677910161) (lf 106113677910161)) (lf 69823216672815) (lf 12986944728738600452128)) (node (node (lf 9961593097067841052678) (lf 3260747) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 10920940892388331929608) (lf 117661166649416) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 7449731143) (lf 1974385)) (node (node (lf 85837127663781805736230924) (lf 92369580261406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100617260679318) (lf 1558297154291458074) (lf 141304224751841))) (node (node (node (lf 2617319431) (lf 3195179) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (lf 35738356260913) (lf 1876069)) (node (node (lf 7674638247921714299016) (lf 3162463) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 385069) (lf 136353804124246) (lf 385069) (lf 385069)) (lf 1044949476249747652) (lf 136904835670185)) (node (node (lf 7895918115861830975622) (lf 15771762704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783081) (lf 53331750412361) (lf 9445818464107209818288)) (node (node (lf 8117414155484147122316) (lf 10604232734) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 12839492372788972978204) (lf 3187075))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 109964048269376) (lf 125906229469349) (lf 125906229469349)) (lf 1153027620231053472) (lf 1062977070777794724)) (node (node (lf 15944596496403) (lf 3195245) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 1794253) (lf 68726792429613)) (node (node (lf 87971199107220) (lf 117657945423896) (lf 87971199107220) (lf 87971199107220)) (lf 8855301943827497320616) (lf 132505178595473) (lf 712759)) (node (node (lf 8191075032088930599054) (lf 15033172003) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 95507501207548606221221916) (lf 9298167940976811278492) (lf 3244301))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 110511187435657) (lf 110511187435657)) (node (lf 100616656707719) (lf 15033983072) (lf 100616656707719) (lf 100616656707719)) (lf 15369609413) (lf 62129454243881)) (node (node (lf 10537345173) (lf 3424633) (lf 10537345173) (lf 10537345173)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (lf 7315496973) (lf 1957999)) (node (node (lf 837756402579759250) (lf 105563585773596) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387141674136010772) (lf 1802388) (lf 208915598639164)) (node (node (lf 35736342732825) (lf 1335422) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 123710025162911) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 13087703092) (lf 106113677893785) (lf 106113677893785)) (lf 96114251527134608588390430) (lf 123710025212065)) (node (node (lf 113809185431687) (lf 3211601) (lf 113809185431687) (lf 113809185431687)) (node (lf 128104447402149) (lf 13422649416) (lf 128104447402149) (lf 128104447402149)) (lf 12101532530700077023300) (lf 136904835915977)) (node (node (lf 118208171548823) (lf 86871082516496) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 7449731087) (lf 13577312605488510795824)) (node (node (lf 121506572230805) (lf 10603749406) (lf 121506572230805) (lf 121506572230805)) (lf 4228358203) (lf 16846151899) (lf 141304224555201))) (node (node (node (lf 4764917767) (lf 3326251) (lf 4764917767) (lf 4764917767)) (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (lf 1441187619047604256) (lf 13134568226422339960868)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609442) (lf 126458870415456) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1044949476249747592) (lf 9150666052578913616040)) (node (node (lf 18143619768341) (lf 9664708624) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 62127843418185) (lf 2056371)) (node (node (lf 52231030431767) (lf 12080930868) (lf 52231030431767) (lf 52231030431767)) (lf 68723570860085) (lf 16980353243) (lf 3260675))) (node (node (node (lf 40133852209157) (lf 3309885) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026919682362613922) (lf 126456722931776) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 581699) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 131956831289446) (lf 7315365933) (lf 7315365933)) (lf 1925327) (lf 139104396091621)) (node (node (lf 1269787) (lf 10201423896) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 132506252353741) (lf 17181909224)) (node (node (lf 8191210140077751713934) (lf 15435874339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472891) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 900812294115631238) (lf 3293509) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 127005875364007) (lf 15436636262) (lf 127005875364007) (lf 127005875364007)) (lf 56630687899719) (lf 62129454227529)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 16644030584) (lf 7449485359) (lf 7449485359)) (lf 14832738501) (lf 69826572574767)) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366241173668) (lf 1761367) (lf 141304224768221)) (node (node (lf 53330676293661) (lf 11274838056) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 1008928926708973774) (lf 3424537)))) (node (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454621) (lf 125356405981236) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 141302345474209)) (node (node (lf 96217938911367) (lf 3342673) (lf 96217938911367) (lf 96217938911367)) (node (lf 128104447385737) (lf 138551887888456) (lf 128104447385737) (lf 128104447385737)) (lf 12101532530700077006856) (lf 132506789388489)) (node (node (lf 100615985488019) (lf 100065222246416) (lf 100615985488019) (lf 100615985488019)) (lf 62125695672361) (lf 14027448463) (lf 132507192107217)) (node (node (lf 121506840682645) (lf 123155906297886) (lf 121506840682645) (lf 121506840682645)) (lf 12685107355) (lf 1810525) (lf 141303419248833))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 55528357437477) (lf 12214689846) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744801) (lf 130307497681093)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 1925293) (lf 136354475212896) (lf 1925293) (lf 1925293)) (lf 745549) (lf 1958123)) (node (node (lf 10330320810210796666888) (lf 10939990040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132503030833321) (lf 62127843385361) (lf 991335)) (node (node (lf 86441664369572614550798350) (lf 12886237248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311925) (lf 16980386013) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 136352327729216) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 1044962122311188646)) (node (node (lf 10182836931262867980292) (lf 3375473) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15906250925) (lf 16107044971) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 139104396091565)) (node (node (lf 10404369013426366930962) (lf 138548666662936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824083) (lf 123709085524113) (lf 16980599003)) (node (node (lf 35736342749213) (lf 1925283) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138605) (lf 69825498701903) (lf 3522833))) (node (node (node (lf 9887797121270329483268) (lf 3408201) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8486285992611741450374) (lf 16107044931) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486189767) (lf 57731139051561)) (node (node (lf 17044108140551) (lf 3416479) (lf 17044108140551) (lf 17044108140551)) (lf 11879702695) (lf 14832738445) (lf 110621361574202983892762670)) (node (node (lf 33537050976269) (lf 10469859356) (lf 33537050976269) (lf 33537050976269)) (lf 103366241058964) (lf 14899929238) (lf 1153060609606910140)) (node (node (lf 53330676293649) (lf 123156577386536) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211759) (lf 1004422578034032798) (lf 3277083)))) (node (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 131953475846196) (lf 123708011454609) (lf 123708011454609)) (lf 105015642808479) (lf 1153045214564843680)) (node (node (lf 82209907429036952849055752) (lf 3244381) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8560081976655523119240) (lf 126458199326806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 118208171532423) (lf 117657408552976) (lf 118208171532423) (lf 118208171532423)) (lf 62125695639569) (lf 16040845519) (lf 141303419314353)) (node (node (lf 6936696433977169445004) (lf 15771877406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824091) (lf 68725987057741) (lf 1157563658807279808))) (node (node (node (lf 11208417415) (lf 3473717) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 138550679928886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 869299194305052832) (lf 1062977070778040516)) (node (node (lf 12013723795) (lf 3457381) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064430754) (lf 15301697636) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 745539) (lf 68727060930661)) (node (node (lf 1261025489527668744) (lf 105563317338136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106114751733905) (lf 132505178595529) (lf 1040471)) (node (node (lf 122608365592731) (lf 13422362659) (lf 122608365592731) (lf 122608365592731)) (lf 33538661785629) (lf 16980353229) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11953940561512599404548) (lf 62129454243941)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992653) (lf 16912449643) (lf 12684992653) (lf 12684992653)) (lf 5436448781) (lf 139104127393965)) (node (node (lf 120407194837147) (lf 10940022812) (lf 120407194837147) (lf 120407194837147)) (lf 169328817643556) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 35736342749201) (lf 16644333688) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472877) (lf 105785658223678075989245982) (lf 3293461))) (node (node (node (lf 112161729937549) (lf 3539273) (lf 112161729937549) (lf 112161729937549)) (node (lf 26940786647049) (lf 16912449603) (lf 26940786647049) (lf 26940786647049)) (lf 127007083520135) (lf 66527500509225)) (node (node (lf 47830433718279) (lf 3539325) (lf 47830433718279) (lf 47830433718279)) (lf 12819226791) (lf 6376005711) (lf 131407143362735)) (node (node (lf 85835946946058649289785356) (lf 138548935098396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642841255) (lf 1794139) (lf 8523735135)) (node (node (lf 123705863954589) (lf 15771959336) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956079) (lf 53332689952801) (lf 3522845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bce0eb83f90859 0xed43bd85c312f9 0x23a44584af5874a 0x2be63028af78fde) (w 0x67a57dc34d0709 0x22ea0cfc2d905b6 0x2bf646c88bb91ee 0x1fac3e188990ae5)) (q (w 0x2bfe2ea87c3827a 0xdc203fc4f300fd 0x240c4224b0187b2 0x23d2582c7eb1607) (w 0x2c264578b0791ee 0x2c363028b0b8ec6 0x1952587c6c50b3e 0x23c0534b118e62))) (q (q (w 0x11a2589c4d50102 0x1d5c3ba85650d9e 0x62405c8166962b 0x2c5e481890082cf) (w 0x2c66082810b0025 0x2c6e2f284750af5 0xd8258ecb0711b1 0x234c4094b1f819e)) (q (w 0x1e243c38a4a9027 0x2ae43ca8a589643 0x8140a54b219642 0x105420d82be9647) (w 0x2c9e101814a964b 0x159a3fcc8f70ff1 0x82c52b4b2981d2 0x1fea595cab71346)))) (q (q (q (w 0x21723fdc83d11d2 0x1e2452d4b2d91ee 0x23cc4414b2f95e2 0x2cce48188ac9663) (w 0x20f259ac6091202 0x2cbc577483d91d2 0x2ce6367863e966f 0x195a44ccb331131)) (q (w 0x22dc45a4b3384d2 0x182459dc863116b 0x2cfe596883a967b 0x241c5a0c8b50c0d) (w 0x2d0e4578606920f 0x2d163dd883b06c5 0x15da5a3c47b0af1 0x11842b24b498bce))) (q (q (w 0x2d3623e857a9697 0x216a3d8c7b10fa1 0x2c0c42d47d19206 0x2d3e35087549607) (w 0x258a5a8c243057d 0xccc15f4b5381d2 0x2d5e230856c96ab 0x1dea5acc5550c41)) (q (w 0x235a5adc5970d7a 0x3a45044b5d9206 0x2d86353875296bf 0x1fa25b1c6cf0ef9) (w 0x1cbc3bb47b58f6a 0x1efe3df87fc8fd3 0x22223fec0e91449 0xabc260882d1156))))) (q (q (q (q (w 0x2d9e133838696cb 0x38c5b4c35106e1 0x2db6071801296d7 0x4a5b7c3410881) (w 0xf6c3bc4b7188fa 0xabc3dc882e96e7 0x10641338388905f 0x2dde1aa838496eb)) (q (w 0x2bba5bcc3e70ef1 0x1d6415f4b7b8e7e 0x1f9647187e496fb 0x159a5a9c0e716a5) (w 0xd341b84b7f8b86 0x182459d842e9703 0x12b427484ae9707 0x2e1e16882be970b))) (q (q (w 0x4a5c4c8f71075 0x1df253ec9df14fa 0x21025c5c5c50daa 0x11f42bc4b8d916e) (w 0x2e46070856c971f 0x17ca5c9c4610b82 0xd540094b958b22 0xd341f38370972f)) (q (w 0x1f463e889009733 0x2dc25cdcb3f0861 0x8b41504b7188a6 0x1af43be4b9d8456) (w 0x239e47488e6973f 0x179c2bd4ba190be 0x2e962dd86189747 0x2402416c82d055d)))) (q (q (q (w 0x16f45bc490196ba 0x2de628d870496bb 0xe1a5d3c0eb06e1 0x2e5e134847f172e) (w 0x2ea619982430549 0xafc01f83270545 0x2e7405f834f0256 0x3940a64ba99752)) (q (w 0x26440094bab841e 0x44c0848991930a 0x2c644ca4bad821e 0x2c665d689c514c6) (w 0x8b411783871365 0x4440838012975b 0x1a941a082a2975f 0x2a145d78a409763))) (q (q (w 0x2ece3a08a98975f 0xd8441ec83d11f1 0xf0c5dbc767176b 0x33c5ddc5a31773) (w 0x2efe47488f8977b 0xd9c5e0c83d0ecd 0x2f165cd83669787 0x1d4a5e3c239063a)) (q (w 0x168c3b34bc98c9e 0x2d5e2e08b569797 0x5125e6cb3f06c1 0x19c0a54bcf80ce) (w 0x2f4e46c871297a3 0x23d2581cb0306f9 0x2f562168b2d965a 0x2f5e41d88f71035)))))) (q (q (q (q (q (w 0xd7a5ecc0c50291 0x23a442f4bdb907a 0x16442f74bdd903a 0x17be0e681c50a32) (w 0x1dbe399876f0acd 0x190a5efcbcd0861 0x1d6c3994be188ca 0x168c5e0835e97c7)) (q (w 0x1cfc4ac4bc18786 0x2f9e0f1893297cb 0x10ba5f4c5970ac9 0x21e25f5c1e30802) (w 0x2fbe4588bed91d2 0x2fce3048bf1892a 0x1eaa5fac0551215 0x1c4148bf791c6))) (q (q (w 0x190c16e86e297f3 0xb741524bfb8c7e 0xafa5fec6e305ae 0x23a440e4bff87ca) (w 0x15aa600c8db103b 0xf4c5ff4c038b2e 0x251a5ffc37107a7 0x2fdc4424c058e7e)) (q (w 0x18225fbc4c1000e 0x2c2c3014c07916a 0x1eec47a87669813 0x302e584876691eb) (w 0x2d441b94c0d8c16 0x303e1db835e96a3 0x1652608c34d06e5 0x18fa609c15f0b66)))) (q (q (q (w 0xfec2174c158db6 0x30661d28370982f 0xf561ea83e9057d 0x1eda60dc2390c61) (w 0xd4406147b78f72 0x107416c82be8f73 0xd3457d837306e2 0x307e1a98732983b)) (q (w 0x37c5b4475b8eb6 0x2e6606f8b9896d3 0x19c4610c2390501 0x30961a982be9847) (w 0x182a613c7570e65 0x19dc3184c299612 0x104c2214c2b8472 0x2f565ea8766985b))) (q (q (w 0xd84617cb3f0859 0x30ce299860a9863 0x1d9261acc0b0c09 0x1d045174c37965a) (w 0x30ee3a38a409873 0x28ea61ec73f15d5 0x3ec57f4c3f8e82 0x21f645b887c95ff)) (q (w 0xa1c24a8c419042 0x310e18e867d0a66 0x4fc3fac7c10fe9 0x111c1ee8b24988b) (w 0x4f2623c1fd0892 0x14e43044c4981de 0x1eb43d580069897 0xbfc17b84408f57))))) (q (q (q (q (w 0x2be657c813e8f5b 0x1c8c39484ed0dc9 0x313633b84928dcb 0x4f2627c15d0391) (w 0x15c6264c5180a2 0x3156077813898a7 0x306262bc4e30ec5 0x30941c24c19818a)) (q (w 0xdba62cc22d04de 0xd3450e4c5b869a 0x208e3e0882298bb 0x1252423c7c1108d) (w 0x15c62fc5330cfa 0x318e0ae81a498c3 0x210a632c15d057d 0x2fe415747c18f82))) (q (q (w 0x319e1248c5a97f3 0x123a634cbef0c15 0x20a41574c6b8a66 0x31b633b8ac29053) (w 0xafa442c8850981 0x1d045164c6f8796 0xf8c1e882be98e3 0x31ce596876a87a3)) (q (w 0x1aec397839916a1 0x237646f88dc96a3 0x182c3898c759166 0x31e65f7848e98ef) (w 0x31ee578878515d5 0x23de41d88f70fd9 0x308a63ec8bb10ed 0x22ec40d4c7f863a)))) (q (q (q (w 0x320e16c83709903 0x1fc443dc8df10f5 0x3060608358990b 0x1822643cc85027d) (w 0x14e448e4c8997de 0x321c62f4c8b8a66 0x2bdc3054c8d80ae 0x1b743204c8f827e)) (q (w 0x7d40f489669923 0x2c16582813c9927 0x1e963d387a5000d 0x207a3d3c81b0501) (w 0x32563f8881f91be 0x217264bc1e90c09 0x181264cc43111ea 0x3f409e4c9b8b92))) (q (q (w 0x2bfe0ee8afe993b 0x217c3f7c8e90fdd 0xd8a650c139193f 0x329609f8ca391ee) (w 0x317a653c04f027d 0x269a644c5331912 0x1cfc5034ca98e7e 0x32b62cb85669957)) (q (w 0x1d0451c4caf818a 0x32ce39f8a489963 0x1eee3dd883b06c1 0x1d1c555483b915e) (w 0x9cc1a68bfe996b 0x1d1c4f54273845a 0x32de64f813c97ff 0x15c09e4cb98862))))))) (q (q (q (q (q (q (w 0x32f6068813e9977 0x32fe11c86770509 0x30c2660c15b0345 0x2e341b04cc387de) (w 0x3bc09c8b8d8fe6 0x331e3a38aa8998b 0x15ce2b988990c11 0x31a244ccc850279)) (q (w 0xcf40544c858b46 0x332e45786089993 0x33364c98057130d 0x32fa667c23306bd) (w 0x174c5034cd180ae 0xd543994cd393ea 0x335e39f8a9899ab 0x30a66cccab13e9))) (q (q (w 0x289266dc0e102b6 0x337e5098cdd8e7e 0x22e2670c73f15e1 0x18140628c45988a) (w 0x33963a08a2499c7 0x289264cc31d1931 0x21041b04ce78ba6 0x33ae39f8ae499d3)) (q (w 0x206642289031031 0xd7a422c0b9038d 0x76461a4c2f985e 0x1afc3b14ced8786) (w 0x33c62bb8aa299df 0xe861d0839f0e65 0x33ce36183c10ec9 0x177c2608b311151)))) (q (q (q (w 0x2cc6035814c9153 0x31ba67ac31b0861 0xb641f64c6f87ae 0x33e62d18c0899ef) (w 0x186a581cb03085d 0x32842184cfb8bce 0xef40f384309943 0x33fe086838499fb)) (q (w 0x210e433884306c5 0xc0404d4d0191fe 0xa1c64a813e8137 0xa1a180c0570cfa) (w 0x341633e8d0380ae 0x341e007800b024d 0x111c221832d18dd 0x1cbc168836e9a13))) (q (q (w 0x1252685c2d70eee 0x5545b24d0d8a6e 0x2404388415382a6 0x12b42aa86a882ab) (w 0x1e543a846a98952 0x343e3c8874e9203 0xad42104d118d12 0x188c32b4d138562)) (q (w 0xd340944d158d06 0x93416c837106a2 0x22f2094cd07049e 0xe541f64bbf977e) (w 0x345e2f285749a0f 0x15e268cc5e10ae9 0x46c53e4d1b8236 0x1c9c326872a9a3b))))) (q (q (q (q (w 0x347e07781368c9b 0x348602b80511239 0x348e1ed8ae118dd 0x34961e683dd057d) (w 0x223c435c8f310d5 0x34a634d87529a4f 0xad41a7824d06dd 0x10402183869a57)) (q (w 0xdc405b8a7c9a5b 0x146c3814d2f869a 0x2db62298b6c9a63 0x1d4a699c6230ca9) (w 0x23a446d4d358d1e 0x34e617f82769a6f 0x34e269dc0350295 0x15e41c383851a5a))) (q (q (w 0x105c6924d39822a 0x30b269ec4470892 0xcec19782bf1a4a 0x3a41b94c2d9a7a) (w 0x16ec2a486209a7f 0x22f647488bc9a83 0x1882474cbbf0c59 0xcec5924d438b6e)) (q (w 0x187a6a2c4430892 0x4545d64d478bce 0x187a69ccd391a93 0x18726a5c5430bca) (w 0x1d922d6c5e10b5a 0x11ac32d4d4d8d7e 0x15e432783869a9f 0x94c07783869aa3)))) (q (q (q (w 0x22fe46f88be9aa7 0x33da6aac6830ea5 0x33de1b98371072a 0x111a43ccd3710f1) (w 0xce45924d3785ee 0xc2a6abc4430892 0xcec15f430b8122 0x110c2248413082e)) (q (w 0x356e13783829ab3 0xe8a6aec413057d 0x16dc3be43a382ba 0x34ee01f8d3a9abf) (w 0x195a5c3c2f9170d 0x3a42b44d61806e 0x1d8c58e87129ac7 0x359e211843e9acb))) (q (q (w 0x125a6b4c73106dd 0x14dc24b4d6b88ae 0x35be39883729adb 0x1a6b8c4ed0c41) (w 0x1a0432b47b78f6e 0xcbc6374d738c46 0x105c69b83829aeb 0x19ec33a8ac29a6f)) (q (w 0x35e613883869aef 0x1124223841718dd 0x2bac18f892e9af7 0x35fe18f891e9afb) (w 0x2aa6c0c0910399 0xe542104d838116 0x361e15d83ec9b0b 0xe1a6c4c3030705)))))) (q (q (q (q (q (w 0x362e1a68afb05fe 0x1ba438888790929 0x362c6c24d8d8a6e 0x320c1b94d8595f6) (w 0x363e309814a9907 0x364618e831b1251 0x5326c9c6bf186d 0x219c4324d958c2e)) (q (w 0x365e1f7838290cb 0x1c4a6ccc2f70711 0x30746c245378a6e 0x366e1a683711b16) (w 0xdcc2b484650499 0xd401d80a29b3b 0x82c59284469b3f 0x368e01f83829b43))) (q (q (w 0x34fa6d2c3791a91 0x159a6d3c22b045e 0x172430e4da98b6e 0xf7c1e782be9b57) (w 0x36be31186529b5b 0x366620b8d99088d 0x2dea401c8671005 0xef44b24db18e72)) (q (w 0x21942174db3947e 0x19fc33d8a929b6b 0x35ec6ba8d589b6f 0xf5c19d84489aeb) (w 0x1dd439686449af7 0xd341a8812a9b73 0x36f616d824c9b77 0x36f204dc03b0135)))) (q (q (q (w 0x8b413a4dbd8456 0xd66117835884eb 0x1c123aec6bb0eb9 0x114c24547058d6e) (w 0x1c0635b87008917 0x1892244c4530911 0x114c243462588aa 0x11a62288468890f)) (q (w 0x1c0a13bc22d04ed 0x1ad437047038d6e 0x1b8e35a86e28dc3 0x92a126c22b0499) (w 0x8ac127424b8456 0x9461158250849f 0x3025bcc6b716f1 0x8ac5c340c1873e))) (q (q (w 0x1ade35b8d30873f 0x2c025c3c791169d 0x1ac43664b0181ca 0x1b2e35886ca8d9b) (w 0x97a364c6b10d91 0x113422f425f8452 0x11ce227847288bf 0x1bda22ec44d08b9)) (q (w 0x1acc37946f78d66 0x1bd635986f48de7 0x90211fc227047d 0x4745ba4241844e) (w 0x2ebe4f38bae96eb 0x2ff2685c3e51a15 0xaf46954bfd8d6a 0x34c61038d569a57))))) (q (q (q (q (w 0x2e5a58ac4d11629 0x168c6764b9788a6 0x30766c58c1c99db 0x34e26abc6651b19) (w 0x345894d3986f2 0x1ece3d980069627 0x1a3d4c7a9000d 0x1ef401040078f5e)) (q (w 0x1ebe41282ae8043 0xaba3dec827055d 0x20c417a42af9056 0x209644084c085eb) (w 0x1302413c8830981 0x2224260482b910e 0x130644584c09063 0x20022c3c89b0b0d))) (q (q (w 0x240c2c348019206 0x1f5646f87d48b0f 0x1fca010c8df0041 0x219c3ff47f3916e) (w 0x1f5e43387d68fff 0x1f2a428c8f110a1 0x23c43f147cb91e2 0x2036478880c8fc7)) (q (w 0x233a433c8f1114d 0x23c43d7488191e2 0x209647888248f5f 0x1f6a3e2c8f30f89) (w 0x23cc42547db91e6 0x220e47988c69097 0x1ef23d4c8f30f51 0x23cc41347bd91e6)))) (q (q (q (w 0x201e4718806904f 0x21b2408c8e31021 0x234c449486d91c6 0x1e4698006910f) (w 0x20aa157c8d3055d 0x22ac3e9482b91a6 0x1f7e45587de8fa7 0x21ca437c8ab10dd)) (q (w 0x22ac44a48739156 0x222e45588a29113 0x20c23d9c8ab0f65 0x216440548319156) (w 0x205e42c88169017 0x1f223f0c8590fc1 0x29d400947c990b2 0x132e265801290b3))) (q (q (w 0x4a228c4510025 0x29cc00948939372 0x112e2258012912b 0x4a229c4530025) (w 0x1314009445588aa 0x13462688012898b 0x4a44dc9f10025 0x297c00948a394d6)) (q (w 0x22ae5228012914f 0x4a45bca810025 0x29e400948c7950a 0x234e5318012919f) (w 0x4a46fca2b0025 0x250c00948e394de 0x23ce533801291e3 0x4a481ca0f0025)))))))) (q (q (q (q (q (q (q (w 0x4426a401392d6 0x250e4de84d48023 0x250a006c00d09a9 0x275c42c44d593ae) (w 0x1896118862490b3 0x224a060c22f0181 0x275444a4893844a 0x112e4dd844a912b)) (q (w 0x226a22ac23108a9 0x2734451489b9356 0x229e4e088a69147 0x22da455c9b71155) (w 0x279c46348b793c6 0x233e4ed88ce918f 0x237a469c9c511a5 0x274447148df9366))) (q (q (w 0x23c649b88f091c7 0x240a479c9c911e5 0x257c0094903935e 0x250e62c83888027) (w 0x2ea24b5c4c71629 0x8e41b149b9869a 0x275e11c835e937b 0x27c61da83b712fd)) (q (w 0x283e33f86751515 0xdcc515cc830499 0x297e5c489d6948b 0x2b74006801114f9) (w 0x299e45d862c94c7 0x29ae088810708a1 0x29be088810714f9 0x8e435f8bdb0ec9)))) (q (q (q (w 0x1b84170877894e7 0xd2e17c834a94eb 0x29e6123835106e5 0x10b2540c4570ad1) (w 0x1afc29b4a859742 0x1a9425745378642 0x138c5b24b158aaa 0x18b431886b1058e)) (q (w 0x287c3748a189753 0x10041fc8a4097b7 0x2a643398ac898b3 0xedc1de89629b1b) (w 0x29d653a87749b7f 0x18aa2a1c5430c31 0x2c1c6a64dc188ae 0x444083889a9b87))) (q (q (w 0x44408389029b8b 0xa2460087129b8f 0x300618f80510a72 0xd7a6e4c5c30ef9) (w 0xce46ae4b9b9736 0x35762248443065a 0xcb46e5c417088d 0x15aa6e6cd5d1b5a)) (q (w 0x7d46194dcf88ae 0x374e07785789ba3 0x11ac23d8c611529 0x375e1d284309bab) (w 0x342c17c8d2b057d 0x10c2685c4490886 0x2bba6c9c31d1b26 0x14cc24b4dd98e82))))) (q (q (q (q (w 0x377663484969bb7 0x2df26efc1f51b25 0x2df63be877905ae 0x95e12b825d17f1) (w 0x9325fcc3db1a15 0x1de4397836f05ba 0x94c1404d0b8efa 0xd3462d83830466)) (q (w 0xce419682be9bc3 0xa2402380ac9bc7 0x379613c82331b7a 0x13026f3c0f30f55) (w 0x1dea6f4c52b0a62 0x37b63708deb8e5e 0x36f403d807d06ea 0x33409f4def8352))) (q (q (w 0x182c5ad87129be3 0x37ce2e7860496b7 0x378c3ac834f0745 0xdec1434df5888a) (w 0x1e04304437b827a 0xc742184df78e22 0x1ac4359870c9bf3 0x8a411382809bf7)) (q (w 0x1d5c2f58c129bfb 0x37fe3fa88e09827 0xd44700c1190185 0x24aa701c0df02b6) (w 0x38164ef8add1bc6 0x245c51c89b31bc5 0x208c3fa837a9c0f 0x38266958de286f7)))) (q (q (q (w 0x37de45c88e11bed 0x40c3f3c0070fcd 0x2592706c02d1c17 0x34ba707c9170426) (w 0x232c3664d2f8246 0x10641c246cd9062 0xd34709c1211c23 0x385e51e89a31c2b)) (q (w 0x38663a5881f11d5 0x2b1270dc2551051 0x181270ec67b0ce2 0x354c09c4e1f8b9a) (w 0x165c5cf4d538502 0x103a5cfc60b0e26 0x269a206c40d055a 0x24ba207ca410832))) (q (q (w 0x4e2710c9810426 0x8cc1ba4e2381e2 0x24c0544e25818a 0xf24157884c9c4f) (w 0x37bc171807e9c53 0x3ac3bd81a90ad6 0x22c228407f8b86 0x6a46de83749c57)) (q (w 0x37ba716c5c301d6 0x243c6f7c5c301d6 0x37bc4974e2f92b6 0x7a40f987351302) (w 0x38c613c870703a2 0x38ce48b8def12c9 0x7446498def1231 0x1fa6f7c1f303ea)))))) (q (q (q (q (q (w 0x1f7203fce2d0e5e 0x166c70f47dd800e 0x15dc08f84509c3f 0xb441264e2d86a2) (w 0x38b41ba8de51c6b 0x15a42cb86050b92 0x23bc41182790ace 0x2026f2c8ed116a)) (q (w 0x38c2284e2d89e6 0x3347064e3788fa 0x4fc09e8287018e 0x2e3a706c8230fea) (w 0x8ec22e4e3981de 0x354a71dc62b0c5a 0x316c1b88233018a 0x1cd45204d53869a))) (q (q (w 0x354c71fc73b1c7b 0x1d2c47787f51046 0x602718ce1d1c62 0x3ac2b34e41818e) (w 0x2602722c5c31c87 0x31c09c4e478e6a 0xb3c7144e4981e6 0x393639d8a289c97)) (q (w 0x12a2727c7351555 0x1fc4be4e5188f2 0x298a03fc1d103d2 0x16fc5a54e5389de) (w 0x1fd44118d529cab 0x15e409184549caf 0x2b743128dd51a36 0x15e40918a7c9bab)))) (q (q (q (w 0x298c23a8e599a36 0x21fc6ea87330eae 0x14cc54a8e551cae 0x9e4383807f1c3a) (w 0x37566ec8a3d069a 0x396e2f685eb14c5 0x22e272ec1210aee 0x397e2ed86091cae)) (q (w 0x2e7a72ece551cb9 0x15c70688b911c2 0x385c3d08e5d152a 0x39144be8e5f1346) (w 0x38742fc8aef1baa 0x1c1c03f8a7b13ba 0x2a9c6ec8a3d04f2 0x31c3d9407f9c62))) (q (q (w 0x375639e8ad0973f 0x444554e3188f6 0x18a43894e5f801a 0x15c29984970512) (w 0x398e39a8a5a9cc3 0x1d2c47788650862 0xf9c64983a51c3a 0x28f2732c07f07b6)) (q (w 0x38c472cc7411cb2 0x38747308a9515de 0x20745f688dd158a 0x295c218885f10c2) (w 0xf9c6498e65154e 0x1fe03f83a507b6 0x3996572800d118d 0x28a6c1c05d1b05))))) (q (q (q (q (w 0x39a60458e6780f6 0x7a46498e1512c9 0x293470a8a329cd7 0x39be20c843e9cdb) (w 0x39c602480f70279 0x39ce1038e15122d 0x39d6113862d1395 0x2b273bc50b0e15)) (q (w 0x3f46f34e799b7a 0x39ee06b813a9bcf 0x38bc737873b1c65 0x7440f481dd1bde) (w 0xc7c186870704f2 0x8cc62d4def80fe 0x11345348a290c62 0x38ce090898c9c5f))) (q (q (w 0x182c22b80c51805 0x15c2998497027e 0x11440778b4c9807 0x159406280e30272) (w 0x17244f38a990ace 0x39f630586090b2e 0x231a73fc31d1cc5 0x15dc0718e818246)) (q (w 0x3a0e520834d06e2 0x159411984570c65 0x2b24520834d06de 0x3a0c2e486050b2e) (w 0x239445d8e7d0e12 0x23b443e88b51806 0x38743a588ef0fea 0x38ea73ec73b0e6a)))) (q (q (q (w 0x393a741c88510da 0x37be03f8def1cfa 0x1fc6f783db1cfd 0x48c69685789bdf) (w 0xd341b880e314fa 0x47c5a64e7d87b6 0x159c0718a7d169b 0x3a162ed89a29cff)) (q (w 0x39f4743c7411479 0x1fc18e8a57154e 0x1fe6f78aef1bde 0x29a453f86bf0c55) (w 0x39ac4ad4def889a 0x2b7a735c1e903ba 0x182273ec6b10eca 0x37a426087110a16))) (q (q (w 0x1cec51f4e899bf6 0x774745c9a51c2a 0x2b4a746c31d14b2 0x3a4623d8e8f8e6e) (w 0x4e2749c0c50acd 0x17240778605195e 0x2a5c74885750af2 0x23bc3fa8e8d1806)) (q (w 0x1d2c47688b510fa 0x37042b54e8d9c3a 0x1afc7358dc181d6 0x15ac27984689d2b) (w 0x3a5274bc0eb0352 0x2c1c3b185970e76 0x239445d8e8d0d7e 0x38ea74ace1d0e96))))))) (q (q (q (q (q (q (w 0x142c7414e9990d2 0x22ec304870b0d66 0x1afc47588dd11ca 0x23bc3fa887d1806) (w 0x3a6e3a588ed116a 0x3a7629586bf1d05 0x37bc74e8e4312ed 0x3a7e72189669d3b)) (q (w 0x16642cf8e9d1d35 0x1afc3b185970b46 0x2c1c45d8def1d1a 0x21f474a8c0311ca) (w 0x23b445a88ef0fea 0x39b274ace1d0e96 0x7744cc8e9b8e76 0x182a750c31d1d3b))) (q (q (w 0x25ca751c7630e12 0x3a962d1856701d6 0x3a847518ea78b2e 0x22d45838e8d1d2a) (w 0x1fc3a588e511da 0x47c5c74e8d9c3a 0x269470188b7171f 0x3a560f481dd12fe)) (q (w 0x22da748ce910ae9 0x31407181391c72 0x172430285970ace 0x398454b8e951d22) (w 0x23bc41187f5158e 0x237447688b510fa 0x117271cc74b11d6 0x3a461448633009a)))) (q (q (q (w 0x14c43b185991d05 0x1afc73087130a56 0x21f44728b071176 0x37ec477882311da) (w 0x3a0e3a588eb11ba 0x28ca74ac1f51d39 0xf646a98ea18e76 0x1d2c47787f51046)) (q (w 0x7ec6f24ea392e6 0x3a242e78ea99332 0x10c41d583a5105e 0x37f44328ea3149a) (w 0x23ac46e8dfb1046 0x149430288ef139a 0x182c29c89230a62 0x3ac3a588ed116a))) (q (q (w 0x10141be4ea392e6 0x28cc4cc80f904aa 0x211c1098d531bca 0x3ac47788230fea) (w 0x273456082e707a2 0x10bc1fe8ea8880b 0xb9c1e88405149a 0x21944b980eb1d46)) (q (w 0x14944778ac1139a 0x22d430585391246 0x1d9a173c74b11da 0xef474d44058762) (w 0x3a242e787671332 0x23bc4118dfd105e 0x181447588dd1bf6 0x22d430586c30a62))))) (q (q (q (q (w 0x2394583840511da 0x1ecc4044e898e96 0xa1c02680490482 0x37f472482550502) (w 0x46c09188a29013 0x3a241734e9b8aee 0x3a544728b070ec6 0x1d8a744ce830e96)) (q (w 0x202474446c38d86 0x3a6c51986c305ce 0x3a5458386050b92 0x22d447787f51046) (w 0x3a3471c8e8311da 0x1d2c47288bb1bde 0x3a9c1ad8e1d00fe 0x37bc7468e391d06))) (q (q (w 0x1fc3a588e51176 0x390c4b742e79c3a 0x1afc3b185970b46 0x2c1c1738aa9153a) (w 0x1fc70e874b11ca 0x1b0e119862c85cf 0x298a404cd8314f9 0x15042a68e398b62)) (q (w 0x39fe70188091cfe 0x142e285877f1151 0x116428585cd15dd 0x39fc54a8057092e) (w 0x3874301870b0b92 0x24ac1868a7b15b6 0x7744d181d1063e 0x23e45f6897d154e)))) (q (q (q (w 0x23f445a88fb11ba 0x2b140f486bf0ec6 0x142e03f82e715da 0x149429988091529) (w 0x390c2cb850a8eff 0x25f44d18e030efe 0x2a9c0e881e903ba 0xb9c18f892b061a)) (q (w 0x39fc7428aee8a17 0x300c3028a950b92 0x23f43fa8bed116a 0x1d8c10988ff11f2) (w 0x2b1435f8e1d12fa 0x295c18f892b061a 0x376470b477f863a 0x300e553831d14ae))) (q (q (w 0x6140c1801900ed 0x37a43e4882f0762 0x1ffc60185cf02a6 0x182c47f852b0a62) (w 0x2b6c4ee87630c0a 0xc4418f86bf14f6 0x2a9c3bf8b0b062e 0x1fc5768ac50d7e)) (q (w 0x25f20a9c50b05ce 0xec62cb85a31c86 0x2bbc285ce310ae9 0x2a04315452b954e) (w 0x1dfe23e8a7d01c6 0xb9c57683b102a5 0x33bc562415380fe 0x159c2e08e5a9617)))))) (q (q (q (q (q (w 0x3ac4d18aa70a56 0x14ac2998a948a57 0x2c2c47d88dd0e26 0x1afc0f481dd12fa) (w 0x1fc562815315da 0x298a295c2e71c3a 0x14cc63b4b0b8b82 0x46408f8a7c9807)) (q (w 0x34760918d1c98ef 0x22f43bf8e5915dd 0x300c54a8cef11f2 0x1afc5538e1d0a56) (w 0x1fc1738aed158a 0xb9c57683b102a6 0x3dc5fb407f80fe 0xb9e062813e82a7))) (q (q (w 0x12409e802d0509 0x20d2295c8230fea 0x1dfe19286cb1106 0x1b2a5fbc1210af1) (w 0x1374601c825118a 0xa12718c6b1058e 0x1ac46014e59809a 0x39fe39d8e6a9807)) (q (w 0xb1c6014e839c8a 0xc943d788329d0b 0x3a3600e86329d13 0x7747418e8b14b1) (w 0x21ac71d4e8383ea 0x15d2745c53b111e 0xb1c3654e9588f6 0x223c4418e8b1d47)))) (q (q (q (w 0x123427f8ea78a76 0x18aa754c8e51176 0x3aa426c84dd89ba 0x3aa63a588e51176) (w 0x7422e87b710e1 0x107c1854eab889a 0x3ab609085768617 0x15da757c01d027d)) (q (w 0x3ace09e8eb181de 0x1fc7548eb580a2 0x172430588ef0fea 0x23b445a8e830c0a) (w 0x33341734ea98e96 0x3a9a666ce151702 0x38c4319805709b2 0x3142e78233027e))) (q (q (w 0x29045c08ccd18b6 0x23bc3fa82791c5e 0xf6c27f88e51176 0x113c2268c52999b) (w 0x333639d8ccc9c5f 0x1cd466685351531 0x23b445a86050c16 0x9bc1e94ccd8e96)) (q (w 0xbc3148c529c63 0x173c3f181030a56 0xb1c3658c03118a 0x2c4476887d1c5e) (w 0x1fd402b813d027e 0x2b8c4544ea791de 0xe9436183769d6f 0x1b0e75b81af085a))))) (q (q (q (q (w 0x18cc081845b0fcd 0x38bc47288bb0a56 0x4fc05888ed10fa 0x23bc3fa8057027a) (w 0x2b947188ad48fcf 0xd341c58737045a 0xe9421683ef1482 0x173c3f3823306ee)) (q (w 0x3a9c73a8a5b0d86 0x4fc09e80c501de 0x2a6402b852d1c5e 0x23bc3fa886500fe) (w 0x23b443e88e51176 0x1cec39a84ff0e96 0x181403f8ea9199a 0x23b445a8e830c16))) (q (q (w 0x46c45b46c38e96 0x22a23f3c5770246 0x1cd4578415382a6 0x10fa361c6c3199b) (w 0x296c718c40f07b2 0x7740fa81d11cd6 0x3aa6090857c9d4f 0x3a9a75bc6b10ec5)) (q (w 0xc3475cc7350e76 0x8a411382849d77 0x1b1c162876a9d7b 0x3b061d587669d7f) (w 0x3b0e000873b0205 0x209c05880d70b9e 0x15c717813f027a 0x22243b186c50a76)))) (q (q (q (w 0x20e420287db0fc6 0xc9474488351066 0x3adc43e88ef0fea 0x13fc4728b071d7e) (w 0x1d2c47688b50c16 0x23bc3fa8eb28fb7 0x1dc72083c68fc7 0x223c3e2884b0f52)) (q (w 0x15c02680490a76 0x1d9c2c287e30f8b 0x23bc3ff835b1152 0x1d2c4728b071d6e) (w 0x390654184ff0b92 0x3c407b823b0f55 0x14ec02b813d050a 0x173c4128885111a))) (q (q (w 0x23bc41187f51c82 0x13fc4728b071d6e 0x23b445a860b1506 0x1b143b14e418e96) (w 0xab41748e408d8b 0x1b1475f835b0fb6 0x1d2c4728b071d76 0x117443788388fb7)) (q (w 0x3af4318832500ae 0x1f6c00182270556 0x1b1475f88ef1046 0x1d2c47288bb160e) (w 0xef476180d68557 0x2d9405885cf0ece 0x15c717813f027a 0x1f7c3da88890a76))))))))) (q (q (q (q (q (q (q (q (w 0x21f447787f5105a 0x182c36284ff1d6e 0x2c1c76088ed116a 0x14ea3dac74b11ca) (w 0x15c22e87db9a4e 0xc1138ebd0c62 0xd6c155830f0f6a 0x13fc75f88ef1046)) (q (w 0x22d475d860b0d8a 0x239445d8b0711da 0x1f7406b40038e96 0xaae2e4857681af) (w 0x3ad400147dd81de 0x1fc2e48ebb0e6a 0x1d2c36188ef0fea 0x1b0e11983768007))) (q (q (w 0x22d40018eb90c09 0xe186874b11da 0x290452d8e15134d 0x20e60268eae8fbf) (w 0x4fc09e80b10f6d 0x25fa444c27f0476 0x2e02693c3db07b2 0x1fd44774e4187b6)) (q (w 0x7447188e6a9d5f 0x3ae626c845c9d6b 0x6da75fc7ab1191 0x15c142415782ae) (w 0x3a3611d8e8c9d87 0x23343d288891cb1 0x149c4424889918a 0x3b161ed8c5a9cb3)))) (q (q (q (w 0x140c0444ec795e2 0xc94154840b0372 0x1f3e42a87cf106e 0x215c19282a90815) (w 0x2243e587b11066 0x2cc0da81b30a06 0x4e402687cf0f56 0x14ea3d8ce71027a)) (q (w 0x296a25bc4bb096e 0xd341c347cf9d8e 0xabc42b840a906f 0x6ce0dc81b30726) (w 0x28fc513878d1475 0xaa42728c02855f 0x18ca154cba90c5a 0x169a205c4e109ca))) (q (q (w 0x1eac4508855818e 0x1dfa5d4c8851056 0xd341c1477f858e 0x3b260bc80789807) (w 0x3a12765c6d71649 0x20bc4664ecd89ca 0x3b463588ea31d9f 0x14343e48ec90139)) (q (w 0x3a8c742877f119a 0x2baa742c58109ca 0x2902764ca5b0f1a 0x8cc39d87cf8f9e) (w 0x3b3474681529da7 0x272746c0b10b02 0xb1c742877f0032 0x143424a8eab0c66))))) (q (q (q (q (w 0x4fc0588e8d0a0a 0x1eda286c40b027a 0x22a42608ba91c46 0x3b2457848a98b02) (w 0x1443bf862c9d0b 0x1fd42fd8ae30a1a 0x14ac476887d0fae 0x3b4c20588ef0bfa)) (q (w 0x14363a588e51176 0x22a42ec873b0fbd 0x14341748285009a 0x2b8c769852b0816) (w 0x23bc41187f50bfa 0x2a0c3a588e51176 0xbb40dc450d93ca 0x139431545fd85d6))) (q (q (w 0x3a36757874a9153 0xa12757c0ef027a 0x2034028808304be 0x17f446281b30efe) (w 0x18b43ef82c71d46 0x200440f840b0e6e 0x1fb43f587f11176 0x227c2d3408395c6)) (q (w 0x3aac22e80c710da 0x17f674981388367 0xa12041c5970106 0x103c1c2477f9c32) (w 0x11223efc34d14b6 0x227e74f8d271c42 0x227a462c5970b36 0x1edc46284c10b42)))) (q (q (q (w 0x2b8c3bf804d00a2 0x1f7c73880f10b2e 0x3afc751477f81de 0x22ec318862d1072) (w 0x1564053489f9036 0x1445758a99125e 0x227c142804700ae 0x1dfc27e84b30136)) (q (w 0x20dc129830d1ce2 0x3bc3ef80f10356 0x3a8a04dce851482 0x1343d5862d1192) (w 0x22ec40f840b050a 0x26c07b87ed0fe2 0x20dc12987df01e2 0x20c07787cf1b7a))) (q (q (w 0x143476982791482 0xc39a8e830e76 0x1cd44f28a8300fe 0x10b41c881b68107) (w 0x39c43d5882907e6 0x4fc65780028137 0x1d2c47787f504fe 0xaa21c8c08303ea)) (q (w 0x3a8c31942a98b02 0x223c435888308ba 0xaa430484fd8a76 0x22ec20588ed116a) (w 0x4f4026805711ca 0x14363a588ef0fea 0x232c444888b10a9 0x12ec0d986331d46)))))) (q (q (q (q (q (w 0x15c026827d0a1a 0x208c3fa813d0272 0x22ec20588ef0a56 0x13f20d9c74b11ca) (w 0x1cdc12f427d8816 0x2c43d4880f09fb 0x1822286c285027e 0x12aa13ec2a904fa)) (q (w 0x24bc345847b0ab2 0xaa65758a9915aa 0x1dc2d383a902fd 0x233446587c91116) (w 0xaa2255cea31da2 0x102c255863308ae 0x382c05a87370553 0x22ec47787ff0bb2))) (q (q (w 0x12ae25d874b11ca 0xaa23bfc09b1c15 0x140c39b877f016a 0x12ec25e84ab0c12) (w 0x11c02b813104fa 0x1fd443283150a1a 0x22d43ff88031046 0x22ec477852b11da)) (q (w 0xc3c0d9874b11ca 0x18c2098c1f50636 0xe4409881b39072 0x7d439a800300fe) (w 0x239445d88ef0fea 0x2a0c39d80830e96 0x1252041c73513ca 0x1b1c319413180ae)))) (q (q (q (w 0x20cc434832508ba 0xaa6358862c84fb 0xb1636382c50ec9 0x25a2192c3f50859) (w 0x3ac6e743919c86 0x89c4ae86310957 0x103c57d8a40897b 0x1252286c5971d3e)) (q (w 0x3dc28647cf8a4e 0x3bc05880d701fa 0xd6c75d813d027e 0x12f439a88ef0fea) (w 0x1d2c1c888e51176 0x8ec13f85970b46 0x7d4657813e8a1b 0x23bc3fa827f0a1a))) (q (q (w 0x2c406b427f8e96 0x26c28186088a1b 0x1edc70584c10bb2 0x1d84319409b83ea) (w 0x21a4208845d085a 0xaa43de87af10a6 0x140e721895a88bb 0x1e74292864d0715)) (q (w 0x18241a68aeb15aa 0x17e42bb85c91482 0x10b41f784250ebe 0x1d9435e87370756) (w 0x26c078845d0756 0x21942cc859f00fe 0x22d458388030fea 0x168c25e88ed0722))))) (q (q (q (q (w 0x239445d82a90b2e 0x1d2c47781f50a56 0x15c09f445d81de 0x6cc286845d0c9b) (w 0x12f41c887f506b6 0x165c2d188e51176 0x1d2c47781f50a56 0xeac1f9842c88bb)) (q (w 0x1fd422e85fc8fbf 0x1d2c47781f50b2e 0xc3418783150e76 0xc041827f0e6a) (w 0x39cc718896488bb 0x55a41cc5031c2a 0x176415682eb05da 0x1e943fb84c104fa))) (q (q (w 0x20e407880070f6e 0x143409f80571d3e 0xaa425e830d06b6 0x6cc06b41578366) (w 0x55c028813f0162 0x18220abc4bd06b6 0x9f441285d90f62 0x14402680570552)) (q (w 0xbb40d841b3827a 0x20e405981b305d6 0x1340288e9f01ae 0x14ac0ab813d0272) (w 0x1fd4186835b1d4e 0x117439d84bd1006 0x22d41c8873504fe 0x23bc47288ed1176)))) (q (q (q (w 0x167c2cc85a30e96 0x1fc00185970106 0x20e2cb8ea50007 0x228a059c7351591) (w 0x15e42b3847d01c6 0x2c4066809a82af 0x55c5458057027e 0x29a44e58abf01de)) (q (w 0x201429388248137 0x14ac5458241092a 0x55c0008049005e 0x16842fe80ef0136) (w 0x22d472289730b36 0x21943fa880310fa 0xc543a588ef11da 0x29a455f835b061e))) (q (q (w 0x1b5c12640018b2e 0xf6c762878d0efa 0x9e45198001149a 0x4fa000c73b0b2e) (w 0x1fd4024852b1c4a 0x6c60248c9c8137 0x37d2000c001158d 0xf9c3c6877d1d96)) (q (w 0x25cc52689991246 0x7a40fa81dd03e6 0x20c563800103a2 0x2b0c56089cd0b2e) (w 0x3a82000c07f0006 0x22d430285c91d36 0x20e0fa874b11da 0x22d430285db1591))))))) (q (q (q (q (q (q (w 0x39b44cc874b11da 0x228a0d9c0830e76 0x6ca13ec011001a 0xc00080831d3a) (w 0x175c0d784108003 0x18242938e3a8007 0x1ef443488530006 0x239445d8b650f5e)) (q (w 0x208c6fe88ed116a 0x2194218842f071e 0xdda001c74b11de 0xa04119898101d6) (w 0x208c00183ff05e2 0x21942178431074a 0x3a62001c74b11de 0x1d2c47288bb0f5e))) (q (q (w 0xbc436182808107 0x4e402b80c50106 0x37f43fa8003027a 0x10bc1c783a51046) (w 0x23bc43284310776 0x37044bb40038e96 0x16642d187610006 0x239445d85970b3e)) (q (w 0x1d2c47788650862 0xa0429584fc8007 0x215c3de8813046e 0x20e4118dfd10a6) (w 0xe3c04187350821 0x23bc432842f0862 0x205c43840838e96 0xa220d9ce9104be)))) (q (q (q (w 0xa13fc23b009a 0xe2cb85a30722 0x1ecc1e480c71c45 0xab63d7882d1092) (w 0x102c39b80570365 0x8dc16782810512 0x1fd40418e71055a 0xe3c6fe88e51176)) (q (w 0x9fc4328431085e 0x20e3a588ef1046 0x18ac0d9c4570ac9 0x12dc30442ad8d62) (w 0x177c30442ed8b02 0xbb42d384b309b6 0x213c43388871116 0xbb61e48849109a))) (q (q (w 0x315456a8b471531 0x144176873702f6 0xff4178828700ae 0x1fd41ad82a707fe) (w 0xe3c47688b51046 0x23bc4328431085e 0x3b3c36542ed8e96 0x12d41c8862b0772)) (q (w 0xab41768083089a 0x22ec2cb835b0006 0xe3c4118dfd11ca 0x23bc4328431085e) (w 0x403f873b0e96 0x4fc016850c8007 0x20e6fe8287027a 0x168c39a8e431301))))) (q (q (q (q (w 0x38dc2bc42ad8b2e 0x26dc52385670aca 0x1b5c3ab8b1285db 0x39543be877911be) (w 0xd142ac83db01c6 0x245c51f8a2d0ace 0x2bec51c8a3b055e 0x3a3409c42af85da)) (q (w 0x3bc2b380c50723 0x11c02b8051055e 0x48c08d88aa855f 0xa1a176ca2705da) (w 0xd341c582531c32 0x395c477440b9d5e 0x3a7c69384118e96 0x4fc64a828888bb))) (q (q (w 0x316c0628233097b 0x391451f44fd9702 0x23b222ec45d12ca 0x1d2c24b852b90fa) (w 0x2ea42b5852708ae 0x4f409f802d018a 0x9fc1438e8d0b2e 0x15c52889b51486)) (q (w 0xab42cb82ed1c32 0xf6c4f18d2285db 0xabc20b84110f63 0x105c3d884fc855f) (w 0x165c17682af0816 0x166c2d08e3d055a 0x1fc156845d02e2 0xe00185970002)))) (q (q (q (w 0xa156c0c51b9d 0x31436140038e76 0x18c2157c13f0512 0x12ac24b42ed9176) (w 0x7d40f48e9e8817 0x2ac0718e2a8823 0x15641a285670aca 0x25ec4b6895f121a)) (q (w 0x15c281845d9c86 0x38c00944ab808e 0x25b4486805d0ace 0x1176281845d1c86) (w 0x117227ec0eb0ad5 0x1d2c476887d0816 0x180420884ab1cfe 0x7440f481dd03e6))) (q (q (w 0xe001807f0b2e 0x1d2a205c22b08a1 0x20a255c4311742 0x4841c5450384fe) (w 0x31475881388c03 0x22d430285c90ace 0x1d2c47788ed0fea 0x3bc2e4857a8d87)) (q (w 0xdec0d78e0c8f63 0x4f46fe8e2f0c0a 0x208c43e88b5085e 0x23bc47688650fea) (w 0xaba402c0570e96 0x612157c7f51046 0x13043e3858500ee 0x149c29a87ab0f6e)))))) (q (q (q (q (q (w 0xb405882370a5a 0xa24143860b0c0a 0x22d409e813f04fe 0x23b43fa88230ffe) (w 0x61602b874b11de 0x1b0a409ca531cbd 0xf1470d46c38006 0x14ec0288767050e)) (q (w 0x6c472487ab1122 0x13fc47788230fea 0x23b445a860b0c0a 0x1d2c4728b07080a) (w 0x20e6235857c8363 0x245a22ec45d1d3d 0x300c427ca3b068a 0x1cec7358e31081e))) (q (q (w 0x94c0f981dd03a2 0x1d2c4778823050e 0x7cc22e873500ae 0x7440f481f503ba) (w 0x1fc00086c30822 0x4e406283768823 0xa04119857701de 0xe941dd87bd05e2)) (q (w 0x2194255842f1d82 0x23bc4118dfd0fea 0x23b445a86050b92 0x1d2c4728b071d6e) (w 0x3ac1d28de488bb 0x26344b3876703f6 0x422e89b71232 0x1b1429d888f0a4a)))) (q (q (q (w 0x181427f88e5160e 0x1d2c47688b50c16 0x12aa22ec07f0006 0x16143e246c3877a) (w 0x290c3b38827078a 0xd6c22e84050d86 0x23bc4118dfd0ffe 0x14ec4478eb70002)) (q (w 0x239458386c500a2 0x22d4305860509fe 0x1fc001874b11da 0x1ed41fe842e88bb) (w 0x3a2c41286c71486 0x14ec446845d0b9e 0x219403f835b00a2 0x447788231bfa))) (q (q (w 0x1b1475b860509fe 0x2c1c47688b50c16 0xc3a588e51176 0x20a43f2810288bb) (w 0x10bc760837b05e2 0xb475b8dfd10ca 0x4fc0588823050e 0xaba081c7f5027a)) (q (w 0x2c1c4778767074a 0x11721bdc74b11ca 0xc000837b00ae 0x3ae426c87da86f7) (w 0x18cc1788e4a88bb 0x239445d82810552 0xe3c47788231bfa 0x12e41ff8e288d87))))) (q (q (q (q (w 0x221c25b853b0bbe 0xf24424884d10ce 0x208c6fe86c3046e 0xf261c784ff11de) (w 0x1dc29d87c9112d 0x12d429d407789be 0x5643fb8887000e 0x1dc0c080b50b0a)) (q (w 0x8cc1bb80c50272 0x11741e483b90c62 0xe3c157804900a2 0xd6c255842f074a) (w 0x22ec3ff87f510ca 0x208c13f8dfd11ca 0x182c30284ff11de 0x1e3a588ed116a))) (q (q (w 0x15ec08c811f0995 0x16fc2d7881308ea 0x26dc523898d14b2 0x22d430285c9000e) (w 0x18c2003c74b11da 0x31422e83770466 0x6bc157813900a2 0x2194255842f074a)) (q (w 0x208c13f88e51176 0x1d2c47787f509fe 0x1fc00385db14b6 0x181430584110002) (w 0xc3a588ed116a 0x29440c2400786f6 0xabc04183a5100a 0xd6c00380571c5e)))) (q (q (q (w 0x23b443e87f50006 0x23bc411827f1bfa 0x38c2003c0010e96 0xdf44b28e071c1e) (w 0x393441387dd0b9a 0x9ec1e3838d071e 0x211c1ad82ed046e 0x2c1c75b842511de)) (q (w 0x212c028874b11ca 0x101c25f85de80ef 0x23bc4118dfd0362 0x22d4305860509fe) (w 0x23945838eb711da 0x387c41341598e96 0x1ef40ac840d1452 0x23bc4118dfd080a))) (q (q (w 0x13fc3b383c51d6e 0x23b445a86050c16 0x5663a588e5160e 0x387c41287411451) (w 0x1cdc0ac82f50de6 0xf143de82ed04f6 0xe946a98077080a 0x219c44080870ece)) (q (w 0x223c44688510f96 0x124028845d0a76 0x9fc6fe87f511ce 0x181427f88ef1046) (w 0x182c3628eb7084a 0x239458388ed116a 0x23bc3fa8eb30e96 0x23b445a86050b92)))))))) (q (q (q (q (q (q (q (w 0x2a0c41340778e96 0x21e028853b111e 0x4f40788a8302a5 0x1dc2ed85cf010e) (w 0x2c1c3fa8eb70d8a 0x208c13f8dfd11ca 0x182c30284ff11de 0x1de3a588ed116a)) (q (w 0x1734043c73b1481 0x13fc29d888f104e 0x117445d815389ba 0x208c13f84ff00a2) (w 0x606358862a82b3 0x13fc028845d02a6 0x354c47288bb04fe 0x1d2c47787f51046))) (q (q (w 0x223c44186ca82a7 0x18ac318853b046e 0x1f9c0ac4185896a 0x6040c2815307b6) (w 0x239445d805108ba 0x1d2c477882304fe 0x1d2a0a9c4ff0b92 0x1dc2e481530fc6)) (q (w 0x23b445a860b0c0a 0x95470640778e96 0x1014260882d0b9e 0x208c1438dfd1d6e) (w 0x38bc39d8e0c82a7 0x15c4768dfd10fa 0x5663a588ef1046 0x3e47638a370981)))) (q (q (q (w 0x54c0ac85db0b9e 0x8cc11b87b70f66 0xa1c041802d0162 0x14b409e813f0512) (w 0x1c03b80571c5e 0x9fc305860509fe 0x2c1c43e88b51bfa 0x239447687f51046)) (q (w 0x1fc1ad874b11de 0x171a001c0030002 0x296a003c56909de 0x1de001873503ea) (w 0x103c1ec8de1109d 0x7cc0ee8e6b1d6a 0x1d2c47788230e76 0x403b800300fe))) (q (q (w 0x71c0c980a88003 0x22c00685ed0a8e 0x12042914003823e 0x17b404985470df2) (w 0x639a800080ef 0x54e2fe80ef02ad 0x1b220acc01108a5 0x1bd20c0c8311196)) (q (w 0x360c451418591aa 0x405941938ab2 0x182429284ae8003 0x114445885c90066) (w 0x1fbc2b38575016e 0x27340a981570aca 0x19ac55e847b0cba 0x2ce0008675141e))))) (q (q (q (q (w 0x18140a9caf70279 0x15d42bc85c901de 0x12bc2ac892282af 0x165c0ab804700a2) (w 0x11ec6bb865d0166 0x283c33a866b157a 0xd140c940b38002 0x29344cc89231c06)) (q (w 0x7d40ee81f312e6 0x19d405981d103d2 0x60008d77141e 0x14343db8e1f0981) (w 0x1cdc54f40b38162 0x64e1d5832482af 0x6be18783151059 0x6c637d826f0ca9))) (q (q (w 0x393a13dc73b145d 0x3446940018002 0x1102176caa30022 0x2fbc24b42f5882e) (w 0x1bd21bdc609064b 0x2c5c1c6c7830e7a 0x41d8438f90b6 0xf1e0fd8808878b)) (q (w 0x72419e833118c9 0x24ac2ac81fb1012 0x40c701812100a2 0x2a9c56e89df1346) (w 0xfbc1dd88af160e 0x10c41de897d085e 0x2bba19ec8b910ca 0x2cb40c943c98002)))) (q (q (q (w 0x2f7414344059d82 0x4841554407885e 0x2a9c51e85db1346 0x208c7068082881b) (w 0x377445c845b0fea 0x2a52041c0570c16 0x140428385590262 0x1cf437386f50e4e)) (q (w 0x24ac417878311aa 0xc3418d830f084e 0xeec5738adb13ba 0x2940458a7c8823) (w 0x15640fd8e5b00fa 0x14454a892b067a 0x40c701804700ae 0x104421784011346))) (q (q (w 0x2fb44be87630d7a 0xeec4328b07162e 0x22bc45688b1077a 0x10343028c351172) (w 0xf141e4879d080a 0x2b9c55385f9147a 0x452b875f00fe 0x40c3a083c88207)) (q (w 0xcf61388a7c8207 0x176c1e2cea91345 0x101623d85c915de 0xc6c39585591255) (w 0xcf41c5440d861a 0x10044d181211c06 0x25f4206842f07de 0x1e743b183bd0d7a)))))) (q (q (q (q (q (w 0x21945838aef0ece 0x101430288b9115e 0x1d7c2fc8a3d069a 0x198c568865d14ae) (w 0x2b1433b8a950762 0x2b9c55381031bb2 0x15da081c00100fe 0x320c6ce433d9a3a)) (q (w 0x15e21d8c35101c6 0x103623e84058246 0x15a42c884751ca5 0x38c0618d1b0ace) (w 0xcf42068a7d0236 0x21942164411869a 0x2d9443f83f50752 0x25f423585a1092a))) (q (q (w 0x2b6c4ee8e450afa 0x295c187831514f6 0x2a5402b8ac50cee 0x21946eb82ae884f) (w 0x21fc41c8494855f 0x19dc2fd8427055e 0x172454a8057158a 0x109e2e685d714ae)) (q (w 0x375222ecbf10c15 0x16fc2d78a630902 0x124c06284570ad6 0x217c3f78bed027e) (w 0x39144be83a9085a 0x11742968b6507ea 0x2b6c4ee857d08d6 0x15c562867714f6)))) (q (q (q (w 0x20b2255c315061e 0x10c41fa83ff0772 0xb405944b5885e 0x207409e813f050e) (w 0x25f425a885f0fde 0x20c42498e4508b6 0x11ac296887f1172 0x12ac2be8083055e)) (q (w 0x176c4d18121084e 0x172457785d70b9a 0x29ec56d89dd06b6 0x19dc0818aed14ae) (w 0x28f454a8057158a 0x10b2041c001154e 0xfd42d383a9071e 0x20945b288d1113a))) (q (q (w 0x94c14240b3904e 0x166c722897c871f 0x136c29380b3084f 0x1fd4173856a8167) (w 0x18241bd88b908ae 0x2b6c4ee80b305cf 0x2b1433b8aed14f6 0x2bbc18783150b2e)) (q (w 0x2ce52b8a9500ae 0x9fc143802d1751 0x1fbc40e813d027e 0x22742d384b510be) (w 0x15c33b88251062 0x29ec56d89dd084e 0x136c2938ac515da 0x2cc15788b90c12))))) (q (q (q (q (w 0x2a5402b8ac50cee 0x222059ca5715de 0x1ea43bf87cd0a12 0x377422e845b005e) (w 0x2c440188650cee 0x22e43fa813d027e 0xe32213c0570c0a 0x209c5b288d107ea)) (q (w 0x69c0a78586871b 0xf9c2e183751b7a 0xf4c1378dd4834f 0x10041c58e0b0136) (w 0x2b744ee89df07de 0x28f41a6867714f6 0x4f409f80b101de 0x161a04dc0570fea))) (q (q (w 0x33404d842d02e6 0x15c3fa813f10ca 0x26c0d3897c8137 0x109c293852d071a) (w 0xc6c1878315018a 0x1fd41578b17027e 0x2cc30288b9115a 0x28f41a6808315de)) (q (w 0x29ec56d89dd04f2 0x40c5768a5700fe 0x2a5402b8ac50cee 0x217c21640838002) (w 0x314643409b8fde 0x46ec80828167 0x40e64f813e8107 0x1e0a0b9cb170f05)))) (q (q (q (w 0x1dea0d3c42f0fa2 0x104451e42af8eb2 0x20c0008aa7071b 0x20e0008aef0e82) (w 0xf9e63b8e5b0af5 0x125a208c74515a1 0x3a5a213c7f110f6 0x11761ec82130b82)) (q (w 0x385a255c4810cb5 0x20c55385db0e82 0x2e0225ac3c90002 0x25f425bc3d901d6) (w 0x8cc1c744b98b46 0x3140778377070e 0x1fd4411813f027a 0x181461a88b9074a))) (q (q (w 0x12d4743834d0972 0x15c56286770106 0xe3e1e48001152a 0xe1a25ac5bf14c5) (w 0x207c14282531a5e 0x314119813f0fe2 0xf6c1a68e411d8a 0xf241c78aed1d0e)) (q (w 0x2b1454a867700ae 0x20e0418001154e 0xdf21c7c4d714c5 0x2efc31544b9960a) (w 0xe363a0838c897f 0x2a9a26ec4750ae9 0x20c00083c9071a 0x1a2c23d84ae8107))))))) (q (q (q (q (q (q (w 0x14fc2a58a62871b 0x3a5c22e8e388793 0xc26544df87b2 0x3a5c26f845d0b62) (w 0x380c1ec8add13be 0x15644044003868a 0x24ac70183450006 0x7cc4be8a571346)) (q (w 0x7440f481f503ba 0x45538ae70106 0x1a243a9400180fe 0x48c08d84528007) (w 0x270403fc5770aea 0xe64695408380ae 0x1894399858f0eba 0x1d443a987850d12))) (q (q (w 0x9e41a6808308bb 0x11a2041c0571522 0x159c2b484df89de 0x2f52283c0e30a03) (w 0x1d643bb450987f6 0x161e02b8bb28a77 0x40418057145a 0xaf421083828107)) (q (w 0x1fc2efc22d0572 0x93462d45fb869a 0x1b0e081842e8bfb 0x1fa362cc950509) (w 0x17ee2fd8121175a 0x15dc2ba80410249 0x17ec09686cb8a0e 0x1bd622b84928de7)))) (q (q (q (w 0x15dc2ba811f08a5 0x26cc379877f8a0e 0x176c61a45fb8bf6 0x1aec35c87328de7) (w 0x17f222ec34d08ba 0x1aee57d8d851a26 0x69222ec27908b9 0x165c67147b58b2e)) (q (w 0x102a3e2c5650ad2 0x168c61a47c9801a 0x1f364b28db30f97 0x165c0758db31869) (w 0x1f4651f85650ad2 0x159a3e6c7cd147d 0x1f3407584df89be 0x28d23e6c5c90fa2))) (q (q (w 0x1d3434487d18e7a 0x289c52087cd0f0a 0x1f6e3c287508f9b 0x42fd845d0f99) (w 0x1d044f3877e88bb 0x17ee09683790d96 0x1f362d183bd17a9 0x20c23eecc370859)) (q (w 0x22123f1c5d70b9a 0x11723f2c5d70b9a 0x4473245fb8bf6 0x5cc45647e795ca) (w 0x115c2e487c482e7 0x21ec2358c4c8fef 0x4fc08f87f10af2 0x140423480c5098a))))) (q (q (q (q (w 0x141c54c89e7134e 0x17241fd83f90f8a 0x314c0598500900b 0x2ce2bc8a9908d6) (w 0x201425c80ef0e82 0x11ac6e944b98fee 0x2026629813d0fef 0x2b22412c3fb1591)) (q (w 0x201225cc4b90e82 0x20942e487c508ae 0x2096344874c900b 0x269c423c11f118d) (w 0x1f1422b85070166 0x1f4c0d740b38b92 0x6e421787df0112 0x1fac3f7880110be))) (q (q (w 0x31ec05980f9027a 0x2b8c56a86890e9a 0x19dc1bd85350a4e 0x1f1422b88050e0e) (w 0x1d045648a990b92 0x96c12c82550452 0x296a059c0010972 0x20c05981b98e82)) (q (w 0x1812041c5fb08ba 0x48c45340b39676 0x28b4283857708bb 0x26822fdc0570973) (w 0x21ec63089db0efe 0x11ac077813d0fe2 0x31b23bfc5750aee 0x318457547df8cfa)))) (q (q (q (w 0x3bc09e87f110f6 0x20162ba857708d6 0xa1c424cc950279 0xe0c57d825301de) (w 0x21ec37a484b869a 0x4f42ed87f10f8a 0x15dc23580ef100a 0x12e43ef877f0aea)) (q (w 0x1fbc62483868973 0x10bc203885f04a6 0xd3442583ef109b 0x2a4c516831d0ce2) (w 0x17ec25c484b9516 0x176c5f944b98106 0x1dfc2ba880508d6 0x1aac22e8d508bf7))) (q (q (w 0x11761a687530a0e 0x201613c8057145a 0xdea425c84b148d 0x21463e2884f88ae) (w 0x48c46748538a66 0xd343a986ab1aa2 0x9e428388531476 0x1724402884b0fbe)) (q (w 0x12e604180010972 0x4b436581ab0efd 0x201635f87128d97 0x20745f688dd1cc1) (w 0x1b2a425c85f10c2 0x12e45d9858706f2 0x1d0457548538106 0x215e04184b910ab)))))) (q (q (q (w 0x215c29985c910a1 0x161c5d987df10a6 0x1572041c0830972 0x6ec05244b98a22) (w 0xcbc15f41bb8382 0x14d41bd41c18676 0x8bc115836e8677 0x214e3c987508b0f)) (q (w 0x17ea42bc0010106 0x2a6433e853300ae 0x3bc41c45fb95d6 0x17ee42b85fa9073) (w 0x1142433c507114d 0x176c21a87c50b0e 0x1b2c3bf834d0706 0x12145e4886700ae))) (w 0x1d4c28385750d56 0x43584f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961813346609485027024921),(1,16712081639),(3,9298167940976810885268),(6,1053962173398220935),(8,1053962173398220947),(9,85771705958428),(16,128450877253388956818538501),(59,8892371093253319286929),(63,122060220588194),(65,37887359093168938318551513165516242969),(67,12214845561),(77,1265547233580253216),(89,1445708813008863264),(96,100067639189659),(107,163423802475829895813851561988),(129,1445673074249859080),(148,564565341644331977591393280148),(152,99135754491495030974652441),(169,1589788262325731336),(170,14130714927699528908848),(171,126458199482454),(172,70730204155725630865162374),(179,837758051981418645),(185,1589840494832894014),(192,2271899778577775274351287710793772),(194,15053047628335000698926),(201,11806488233050628382752),(207,6383316631413488566420),(211,38387453479834795660148768),(215,122105418783587037975224354),(216,8892375605650314944687),(217,1802309),(220,12885426231),(221,62871189992352237745176712),(224,8892384591956164354210),(287,10773348923201055662084),(288,10773348927599370608644),(293,98967590600869),(294,125355869667493),(295,125356406538405),(296,125356406571173),(299,17614360195764927671581866039235985412),(303,10847144912193109417990),(313,626468388717354948293882445958),(314,1035927981531660455),(315,1035923583082487942),(317,117659958976598),(318,8634103167071704154212),(319,89464348029139843910148101),(340,1603340298196131876),(341,14429634655),(342,14764515349),(343,1139540462862303419),(354,1711436584655921197),(371,4462387633651458326234293694832648),(374,981902380337037398),(378,9445602263833748308143),(384,279796513545776008663348224020),(389,71937838568131166416920721),(402,13023869734385554587656),(413,257520848090801437952241180680),(414,1117014767808471160),(421,8855301951524280041616),(428,837769598330101906),(445,257520848090832965900827885576),(454,8892371093253386739848),(455,1117012568180719693),(456,4464580457792821968916),(463,1053947328648847525),(464,15168135323),(465,75564874335441879278280861),(472,905323042179399827),(482,74961592138858519690412062),(483,5030552625516973389041000359534712),(484,9150670547930928717944),(488,8633927506343123763357),(489,9335106447525834768546),(490,9335106447525364908189),(499,9150553446643297149048),(514,118210789040263),(515,257511175503540295367743766536),(517,108312969494662),(518,118210990366855),(519,869299739899117598),(520,136354877866039),(531,10367538587771379154952),(538,192332978742180289998322979066866967836356340246380569),(549,9798991939),(552,108312768168070),(553,109412279795846),(554,15234908294),(558,5050914271444827636900918151413832),(559,1459221259950268420),(564,125358017413317),(569,12027736550504854511622),(579,963883583378350214),(580,1035941177416278150),(581,1035945575865442438),(597,8781690634858913194150),(602,9335169515515287289976),(603,106115154485405),(604,8855446076609772716231),(606,257506036793989633953746812936),(607,1715930838636208196),(608,15053020595190753755202),(610,112710814679174),(613,113810326306950),(616,120407396073606),(618,119860593524899),(622,122060220784841),(623,125357748953236),(638,120959433875613),(640,15302459540),(641,3300891422915496308024043442771874260166320136),(643,125357748822163),(644,38388006873149807557795872),(645,9150584977888203759736),(646,163423802475829896913564516356),(661,3088713),(667,911161652015335430037306875921),(669,1153060608666992827),(673,9445818456959444811983),(697,29319919505397767626555414),(707,12617949347),(726,9445746396066401747101),(751,864791745715789982),(759,554661822473859659052858130574),(765,310374409069992205603436369847304633712665),(766,8412562074958963245224),(768,7932955736241568268447),(786,128658297356515),(806,10330505466592283009044),(852,5030607103040759198264794079887496),(859,131957435981998),(861,68915856092016416312770710),(865,19647332181193240051089416),(866,10367538566328553340936),(868,13429734148748914294828),(870,2515288693821595319438654726225964),(880,1080994217999302828),(881,1135039063399170220),(882,5192920853161189796119410466226348),(889,38388006895682649101434911),(890,12101951378659562012680),(891,13503584176538181550126),(896,131957436235950),(897,131957436039342),(898,131407076245678),(941,124259512311991),(942,138555311210682),(951,1157564207623192724),(978,14351864145614343290884),(979,15348159470078624317476),(980,14499438098204019703812),(981,14647012050793696116740),(982,1153027620096827559),(983,14352044302795457003554),(984,118210788319255),(985,14942159955973048942596),(986,6936696433977169379421),(987,15089733908562725355524),(988,815236205016940691),(989,229252201357332),(990,14499618255385133416482),(991,3514653),(992,3547445),(993,28412966809682178847457288),(994,7231560577737193365512),(996,70730204155725630730969234),(997,4612122919272316141597),(998,4612122903329531756573),(999,99135754568059523376398344),(1000,126456052047926),(1001,3318031),(1002,3481873),(1003,3547409),(1005,16980582641),(1006,4612172442925433061408),(1007,1080989261941514281),(1008,3350805),(1009,122408425186410819356295234),(1010,119688342092277903713206338),(1011,119860593524862),(1012,1153060608666992819),(1015,3449113),(1017,3514649),(1018,3547417),(1019,14428987415),(1020,3416349),(1021,2531613),(1022,84122639777844),(1023,3547421),(1024,3383583),(1025,3547423),(1026,111225787599528250737033264),(1027,3252517),(1028,54504027434215318219964484373530746888),(1029,3350821),(1030,3186983),(1032,3252519),(1033,981897982156210240),(1035,3350823),(1036,2548009),(1038,3449129),(1039,3481897),(1041,3547433),(1042,140754200436967),(1043,14499618272979467206722),(1044,14610298719827390726178),(1045,14794766178158820032578),(1046,14905446625006743552034),(1047,15089914065743839068194),(1048,14942340130748496445506),(1051,100617462005910),(1052,122060219670551),(1053,194067829268500),(1054,3121461),(1057,238047824478228),(1058,67101286662870320377127054),(1059,968361341193699454),(1060,1337586683192983560),(1061,6510933288656862691201741987586073),(1062,30409700930000576093550344481982849032),(1063,487779811128841541318787465224),(1064,257520848090832965898411909128),(1065,16712081601),(1066,16107044919),(1067,40047618294784893113936348458061660185),(1068,15771779206),(1074,3547457),(1078,3252549),(1079,3318085),(1081,3318087),(1084,3023177),(1085,3481929),(1086,3514697),(1088,3187055),(1090,14610298737421724516418),(1093,3318109),(1097,9798991907),(1098,9798991979),(1100,1481701871268839432),(1101,92368775725096),(1105,125354124558436),(1107,109960961769544),(1108,13134550210374026240068),(1109,105562915258432),(1114,3514721),(1115,138548264091772),(1117,3416421),(1118,3449189),(1119,3481957),(1123,9798991998),(1127,131951194325104),(1129,117657543163990),(1134,3481969),(1135,100065357119542),(1137,126453636186214),(1140,1715930838636208164),(1144,83572682702872),(1145,123155101302880),(1146,229256563753020),(1147,2531609),(1152,16711950529),(1153,98965845491764),(1155,14130642861308592652320),(1185,8634116662475879710870),(1205,9445872508950932054216),(1224,86871217586206),(1244,38884624925633510633441467725497163912),(1246,1387164214124421140),(1259,1387164214594281513),(1272,1134992872366907445),(1301,8412530547011920109716),(1314,1026920232789541012),(1327,1878056573977665577),(1329,1117012568181407864),(1331,1878060425221546020),(1333,887309742778818711),(1335,1116993323170717816),(1337,4612194980714644938793),(1338,77380587633869427754893516),(1340,1031423831812767891),(1342,136349240836216),(1344,1212485),(1346,1697892797807820832),(1401,11806208974138932191261),(1402,626473226892776309469433274421),(1403,2892057),(1404,29319919527889374464344072),(1405,104465887043734),(1406,3023205),(1407,3579060201952221798408),(1408,869294245831483545),(1409,19647332212727234408218646),(1411,3416445),(1412,3121505),(1413,9150580475938179620984),(1414,4612172460519766851616),(1415,4612140935322375135264),(1416,1071984270166614182),(1418,8892344063958369771656),(1419,3383679),(1420,84122773667870),(1421,1013428127551529110),(1422,3121521),(1423,1387141674135953433),(1424,1157562001754161216),(1425,1013397337601654920),(1426,8633945526239057166495),(1427,869282149525799048),(1428,14765432985),(1429,9150310206077084893214),(1430,3121473),(1431,1157562001888608320),(1432,905316444572688532),(1433,8560329705973257527465),(1434,1724931989905735712),(1435,1157494381789249600),(1436,9335137996365948010692),(1438,1445708813008764960),(1439,2629941),(1440,15827743316089871400992),(1441,15348127970173423058976),(1442,229251731456020),(1443,127008023060630),(1444,123709487833238),(1445,14765629641),(1446,999917328266420359),(1447,140754200436937),(1448,75867068865325044331724948),(1449,84122639171612),(1450,70729281728435107755532450),(1451,112713432014996),(1452,9445818456959310438560),(1453,500954135271504611083693451522241779335200),(1454,9445872513899069612189),(1455,819739254820618292),(1456,16711753897),(1457,9445872508951536042172),(1458,2150158270771006118241827568320546),(1459,824256599686299783),(1460,103366241001619),(1461,12617949331),(1462,896315842521899142),(1463,9445818439365111021737),(1464,968384434159239314),(1465,9445872513898734166197),(1466,869295344739147911),(1467,104465886789779),(1468,131407076188334),(1469,16643981399),(1470,633901773306272447823716139170),(1471,16979828884),(1472,103366375415956),(1473,29319919473864323361013792),(1474,1044947826982305928),(1475,136905372737737),(1476,3416373),(1477,9445872508949925167261),(1478,154485410668564),(1479,118210990170247),(1480,120959433678995),(1481,112713432014995),(1482,1008928925903208603),(1483,69822882570179408582426774),(1484,1139511323186667667),(1485,2398346974700163596320),(1486,127554691555464),(1487,1002751380351690879196421210116),(1489,1013428126947205270),(1490,9445872500154973159629),(1491,103366241173661),(1492,1382790497486574173689316830798016512346079236),(1493,869294244422164616),(1494,10939973686),(1495,84122773995574),(1496,8892235973167320187016),(1498,209460992057364),(1499,563000534983155732),(1500,563000534513197076),(1501,563003283292266516),(1502,563003283292266521),(1503,3121509),(1504,563003283292323869),(1505,4612100382582011887636),(1506,19647258416743740181053460),(1507,279804976653788186213557207060),(1508,136904701436071),(1509,1711436584387575837),(1510,176475643224084),(1511,7416311777694326096017),(1512,905311496300576913),(1513,15348200035464847687728),(1514,4612100385331395133472),(1515,2531625),(1516,84122706968597),(1517,8855473082259450224692),(1518,2629929),(1519,2398346974700163563540),(1520,1044961022799585444),(1521,124259512311986),(1522,10201260056),(1523,5829855727766254919704),(1524,1605725),(1525,11806488217657465503775),(1526,3449161),(1527,2892105),(1529,257520848090832965900962103304),(1530,5608458756888971116553),(1531,118210789040287),(1532,5192923326925279062997258722361504),(1533,623994323983129723818510745796),(1534,76171182140357687318487176),(1535,100066833129512),(1536,279807093712985176152765308945),(1538,117657945759768),(1539,1932097572764778528),(1540,4612172460519766851664),(1541,194072191664188),(1542,4612122918174146920480),(1543,1387177409069359140),(1544,100617461989524),(1545,1139531116677685405),(1546,9335097462319832735940),(1547,11806488200064608370720),(1548,99517748191253),(1549,13134550210372348321833),(1550,70728912771027388083650708),(1551,137454121607351),(1552,89464348029142593159110694),(1553,89464680070535919931039782),(1554,8633900483645847994530),(1555,139103389311154),(1556,1715924790516776992),(1557,13134536684180303421481),(1558,633898146528692003996467200157),(1559,2398355985748044578848),(1560,2398355985748044546068),(1561,12987016787981905764384),(1562,4612122919274463854624),(1563,176480005750844),(1564,117659959025750),(1565,12214845527),(1566,16107044951),(1567,131953610186864),(1568,2695465),(1569,279803768023161519357078847496),(1570,1589788262325714952),(1571,77379886400854259230040221),(1572,1261090910939324424),(1573,12987016787982039646225),(1575,67102393593621030745907350),(1576,10330361346455935041553),(1579,1711436584052170821),(1580,100059920719903),(1581,103366375415972),(1582,129204898652212),(1583,99136086609449551411879944),(1584,99136086609449551411879961),(1585,66497856896837421320347788),(1587,1031427681043259565),(1588,1481737609893511200),(1589,99136086640987943144570948),(1591,8633945525140149616802),(1592,109963377631304),(1593,1445724207111176252),(1594,3023201),(1595,1117010915759415416),(1596,13023869734385554604100),(1597,1157562001888608368),(1598,2924873),(1599,89464680070542517336350758),(1600,2924841),(1601,99517749108884),(1602,12138520603785989193757),(1604,279803768797938284000541147144),(1605,900799097895395409),(1606,279803768023161506162335227924),(1607,29319845686869884097691656),(1608,9335097462319832473764),(1609,864776896871931929),(1611,12986944728738600034329),(1612,37783101241484723941089312),(1613,1585389670891225120),(1616,19647258394216945212899348),(1617,154484940767252),(1618,1955517018993661739016),(1619,10330505461644010881029),(1620,10603913246),(1621,11275001896),(1622,1212509),(1623,761877),(1624,15772074111),(1625,117660630114368),(1626,14362329143),(1627,1445673074249875464),(1628,19647258394216945212899336),(1629,10330505466592283009046),(1630,10330415389651463372805),(1631,89464237222577360865640456),(1632,66497856775239681491239059),(1633,7046949003121733664788),(1634,5571186955377132642324),(1635,138552827412535),(1636,72845455256526777146785932),(1637,1873550777608962080),(1638,16912449657),(1639,169335864131637),(1640,89464237222577360865640473),(1641,963862685744357416),(1642,137454121574547),(1643,13422485576),(1644,14362673192),(1645,801728155383677075),(1646,12080308276),(1647,14362771508),(1648,16912449623),(1650,12080046132),(1651,810701265616691252),(1652,235299515310100),(1653,1925207),(1654,4612122919271846371357),(1655,1711436585461653596),(1656,129207515660374),(1657,1711436585461260333),(1658,11806208974137992675345),(1659,76169411045732989051043988),(1660,4612172460519766753309),(1661,8302025743298779676831),(1662,11806479192864883712025),(1663,855784546461016217),(1664,209460522156052),(1665,89464347903039054343880729),(1666,89464679944432381115809817),(1667,9298023809294114586780),(1668,633896029395861152452834492561),(1669,77380587534779238151790760),(1670,99136086640974748803276808),(1671,136905372795105),(1672,136905372786913),(1673,105565935476894),(1674,1121523316177813670),(1675,123709488226502),(1676,123709756727494),(1677,118210789040275),(1678,1117010917370028152),(1679,10330856742414945779720),(1680,900799093062967305),(1682,8633945525139679756445),(1684,16711983305),(1686,109413689344135),(1688,77379886400860856299806865),(1689,1071984270167023782),(1690,16711999689),(1691,9445602261084633686176),(1692,8486470648443539095705),(1693,91819959591047),(1694,633896029395829624506663829661),(1695,99517749035161),(1696,9445872500153832251552),(1697,1153060607928959136),(1698,633898146528692006745246269599),(1699,9445746393866908729503),(1700,968374536138596406),(1701,9445818456958974943392),(1702,1711436585461653564),(1703,1071983720075149383),(1704,8597223188072356003990),(1706,16711999717),(1707,314470925933248783541657018376),(1708,633898146528692006746655572128),(1709,1040435979809603759),(1710,633896029395852146353091379345),(1711,1153060608667295932),(1712,8560329705971109666951),(1713,13154820249),(1714,37783101313563760603562032),(1715,477901681540687221003109269662),(1716,124807187701924),(1717,12101951378660031799304),(1718,99136086640974748669059080),(1719,124806717800596),(1720,9445800442560800989344),(1721,1085494519158849702),(1722,633898146528692003997742284960),(1724,1040432131183132807),(1725,9445818439364506919072),(1726,1080943083862237225),(1727,7895855044022208176169),(1728,67102393539577835217404049),(1731,9298023808193663434908),(1732,1076464776828567727),(1733,100617462079638),(1734,1026930674659958889),(1735,9482639886408683274376),(1736,1080943079768596521),(1737,37783101282017120587423776),(1738,9482639885309171630216),(1739,100617260679231),(1740,9445602261084432236694),(1741,70729244821438359672111252),(1743,6494006103054195196039),(1744,633896030576466281221019943071),(1745,855784546460950663),(1746,118209782243481),(1747,12148039833),(1748,16980385940),(1749,1153045214430232671),(1750,9335106449725394895010),(1751,1071984270167023814),(1752,2031703),(1753,9297978754048064987190),(1754,1950094376940470304),(1755,1080973869852729385),(1756,77380587570812985120686244),(1757,7896021713497137275014),(1758,125355601207437),(1759,810733703222796349),(1761,1878069771674361916),(1762,824251101054427176),(1763,824257698124193844),(1764,1153060608666992797),(1765,9445602261084499468448),(1766,633901773306150847883991318673),(1767,14765162565),(1768,106389641527147772022104089),(1770,136354877923448),(1772,16643981367),(1773,99136086640987943144554504),(1774,257520848017045989605989679112),(1775,309519165702428369790305640473),(1777,8633945523490613641361),(1779,119988322814686348131360772),(1780,123314603042287727034376258),(1781,1139540462862303411),(1782,626470203840285498541820240044),(1783,13135216812939207835715),(1784,10330320812410021150725),(1785,12986944727639021322271),(1787,8762315419703491873508791253598240),(1788,11806425149670160670752),(1789,1657386792460812336),(1790,1333122667527872547),(1791,3023129),(1792,7932901679850289528979),(1793,968373436358566035),(1794,9150454357554480742416),(1796,4746648406250012600035433881288849),(1797,1744450650320982405170890815881220),(1798,39553047816085985263427610863792681477198435262472),(1800,869295345343127702),(1801,968380035039117471),(1802,968380035039142047),(1806,1117018059497611305),(1807,12987079838376621506589),(1811,62871780364728738858016908),(1814,108313439338637),(1817,7932964743439010234398),(1818,125356205211813),(1822,12214804534),(1823,1491065),(1824,1139516820879220884),(1825,14765432989),(1826,16980025501),(1827,10469974044),(1831,14362288214),(1832,7674777890300112208007),(1834,16980222153),(1836,980480551227314684194674253890),(1837,9150589481488032718968),(1838,76473708644070288323240056),(1841,12885893184),(1843,53199119357155448965939336),(1844,435807185773826451725500874887),(1847,7121289989798958989471),(1850,1603406818918072355),(1851,111225344855152483168288847),(1852,564563528550763975474693677192),(1853,5679758047641222033877368202919940),(1854,208924121587772),(1856,968374535333232766),(1859,136351656697976),(1860,2271892338242268744948661323317264),(1862,18858582120),(1863,138553901154425),(1865,1802261),(1866,127008492937417),(1867,68916889186249586876088477),(1876,999917328065290399),(1878,122060220588191),(1884,1459210814321369092),(1886,1333122667058061320),(1889,89464347903035205851840537),(1890,1139516820879220900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743002,get4 s2743002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc365caf70c11 0x421a80828eff 0x43a885fb10ae 0x14cc02b8850886b) (w 0x17245758a990cfa 0x219e24285788bf7 0x1174638486b823e 0x3ac4bd445d84f2)) (q (w 0x220e2cb85a30ace 0x22c43fa8bed1011 0x2ba444186051172 0x1f1429984571586) (w 0x197422e805710a2 0x1e242fd85c90ea6 0x20c42b84350ea2 0x3ac28040838002))) (q (q (w 0xc961928602886b 0x4a21ac4351925 0x1214280845d81d6 0x47c4ad45fb8a0e) (w 0x14043e2c0eb08ba 0x141c35585fb0af2 0x9e421a87930ea6 0x20c0ee81e90002)) (q (w 0x562041c0010ea2 0x15d20acc47508fa 0xfec3e644358be6 0x4400688ce8bf7) (w 0x31d4303480995b2 0x1e9e53387a690a3 0x15d242bcc730861 0x562441c4750bda)))) (q (q (q (w 0x15dc2bc859108c2 0x38c08c80c30ad2 0x2e3c46f488786a2 0x22264d98a39110e) (w 0x1142446c05d095d 0x1f142b4846109aa 0x15d42bc85eb0232 0x11723e2c8830356)) (q (w 0x16c426a445d81c6 0x221a447c01308a6 0x22460078e0312f2 0x15a42b38461111d) (w 0x224444187c508ba 0x4643a088c68f8b 0x17ec45b488f8af2 0x171a2fdc8ab118e))) (q (q (w 0x159c2bb85910992 0x38c08c80c3110e 0x17e42fd800f06a2 0x17ee5c787c502e2) (w 0x114c1178c2709a9 0x1ae43b7489188aa 0x3c1a880e3110e 0x223c2fd8e551122)) (q (w 0x15822fdc883171e 0x18923b7c4af170a 0x17ec44446258d72 0x114c26584348bf7) (w 0x10342ef83b109a2 0x176c0d34435869a 0x290418e86e918b2 0x289c51d8a351316))))) (q (q (q (q (w 0x1a8413c85f9086a 0x20c00087530d1e 0x2eb41d88452886b 0x17ec5c781210af2) (w 0x10d60418279086a 0x2b541fc825b1605 0x215418e8741134e 0x6e62bc80ef0372)) (q (w 0x22442efc0e30ad1 0x6e423a847d0932 0x1a842fc879f1caa 0xde42fd87530d1e) (w 0x17ee12d84068373 0x20c00081b90869 0x12642ef84528373 0x1cf4520443588fa))) (q (q (w 0x1d42444ca35110f 0x231a0dcc0010372 0x29044f3840d0762 0x22462c5875c911f) (w 0x126421a8565057a 0x1d7415e84ca912f 0x346c2ba858f0be6 0x38542068733112e)) (q (w 0x17e444787d1069a 0x1d443c4862504f2 0x40dc87530d1e 0x1d1456a41b98106) (w 0x1a3c44bc741111f 0x404181b90ea6 0x227639e8a4e8373 0x269c44fc73d1335)))) (q (q (q (w 0x23145c787c4918b 0x7a40ee87530d1e 0x20e00080830372 0x2a20dcc07d0351) (w 0x30423e2c3310122 0x1f344b780eb0252 0x29244ca86bb0802 0xf441b841299556)) (q (w 0x1fd462448cb81d6 0x1d9c1f788ff15f6 0x7d41de85a30f9a 0x4f412986c48f9b) (w 0x107c07782330706 0x3ac4658d9b1822 0x4b409487cd12de 0x7d44e28aa304f2))) (q (q (w 0x2a1c33b80571492 0x20c517834d153a 0x4a43ed8aa88253 0x2aac3a080830002) (w 0x383428141298106 0x10046fb87f51046 0xc74425842f07f6 0x2aac0948aa50a66)) (q (w 0xd6c54380570cee 0x7d454e8a611386 0x2e9a094c0831492 0x22c0514503874a) (w 0x176c20081a68d8b 0x212e39e8a9e8f9b 0x2aac09488cd8d1e 0x43a980830002)))))) (q (q (q (q (q (w 0x23562b183748253 0x239e00088530251 0x247c1ec8e091cdd 0x7740f9896f132a) (w 0x271455181d103d2 0x168c25b896e92bf 0x30cc4668a869367 0x1d4c3b188fd116a)) (q (w 0x1afc13c8aab12be 0x26cc54e88e7154a 0x233600080830252 0x2aa4473c7890ea1) (w 0x20c0008129119a 0x1c0a000c0831872 0x455541298a2a 0x10d42ba40018106))) (q (q (w 0x10d627884688107 0x113c226848f14b9 0x17662ec8608919b 0x1d924afcbc90ca9) (w 0x2dc22949b3876e 0x2c0e0208569141f 0x2c32582c8b511d9 0x14d43044b138b46)) (q (w 0x2040544b3b83e6 0x2e9e29e861e9743 0x5325d9c7870ea1 0x674040406780ce) (w 0x29405582d509ee 0x13de3c58774833b 0x372a5f8c6cf0ee9 0x35641e78dad0382)))) (q (q (q (w 0x309e46e87109807 0x355a61cc115028d 0xdc2444c4988de 0x15dc2bc85e5189b) (w 0x31560878b4898a7 0x181a632c0351ac1 0x12fc3b54c6d9612 0x12e2639c3b70d7e)) (q (w 0x20417c80a70e3a 0x344c1118421098e 0xd4c1c481bd0be6 0x34b42418043007a) (w 0x321e2bc8577081a 0x30d264ac1150aed 0x182264ec5a30786 0x176c6764c9f960a))) (q (q (w 0x300e3c68c0299c7 0x1c4a691c1150af1 0x14642444d278a72 0x34be2bc85771a57) (w 0x8046a9c10b0295 0x1ba43c14d5780b2 0x1c4463a860a9ab3 0x35de089814a9ac3)) (q (w 0x5326c1c63b0499 0x1daa6c2c1470066 0x9243204c299852 0x257c3294d9d8da6) (w 0x3706311864092bf 0x36226e9c6950e9d 0x9c468a4d89860e 0xd346d18afa9baf))))) (q (q (q (q (w 0x37863c28dd29b47 0x311a6f2c03f04ed 0x226a1e6c3cd1bc6 0xe141c180b7007e) (w 0x1a0c311895e9beb 0xf361e68d309c07 0x3122703c4650ac9 0x14c6b64c4980a6)) (q (w 0x373610f8dcc9adb 0x1aea1f1c3e318cd 0x34b4091857b0bce 0x197c3164e09869a) (w 0x383e31187329c1b 0x182a70ac3b714e5 0xd442054e1783d2 0x4e270cc37706e2))) (q (q (w 0x1ce45304e1b819e 0x113c33c8c6a9c43 0x19d43184e23889a 0x38a629584929c4b) (w 0x5a2715c0110895 0x124a0b4c20f0406 0x38be226844f0cfe 0x389622682391c49)) (q (w 0x1df2718c2dd0495 0x80c0a34e3787c2 0x53405e81689c73 0x1ac0a440bd8292) (w 0x2f603580bc82d3 0xdda71dc3e10ef1 0x14ac3a54e49848e 0x15c33f8e2f0a57)))) (q (q (q (w 0x392e23285689c5f 0x2972726c73714d9 0x1dea729ca6d168e 0x1d045414e578b86) (w 0x39862268c1a9cbf 0x2d72514ce5f1451 0x151430f4b5d8f0e 0x39963e088c29cbf)) (q (w 0x39ae2bb85190af1 0x60a736c73f1505 0x1d323fdc3610ff6 0x13bc2b44e718d1e) (w 0x1c2b34e738ace 0x39fe732835e800f 0x1d52741c31b085d 0x1e443a84e858f2a))) (q (q (w 0x3a4643288c29d17 0x15b274cc6830e99 0x16e42b34e9b8b6a 0x15d402085769d3b) (w 0x120e241857a9d3f 0x78c2174ea1823e 0x47c2be4ea387f2 0x3a9e36786409d4b)) (q (w 0x2fca755c03f0af1 0x31f46f74eaf80ae 0x113c534866f091e 0x1b542344c7d889a) (w 0x14c09e4eb18d9e 0x3ad602f82a29d67 0x2dfa75bc3b506c1 0x16342b34ebb81ce))))))) (q (q (q (q (q (q (w 0x77430240bd817a 0x3b0623f84ac9d7f 0x2d326b8cd710ef9 0xf0c4b44ec78bce) (w 0x76c2164ec981ce 0x3b361a0872a9d97 0x3b3e08480db0f71 0x111a715c00d1c55)) (q (w 0x14ea768c29d05fe 0x29c4715453b8d9e 0x3b4e2f4861a9c57 0x38aa5b9c78f16e5) (w 0x159276ac5e10bca 0x3742254ed789d2 0x3b6e3518a769db3 0x3b5a76ec6910ea5))) (q (q (w 0x2fb442f4edf89d6 0x3b8e18e87109dc3 0x2d3a59acb350f05 0x39c2b34ee58f0a) (w 0x1a5c23284a69dcf 0x1ab2774c4750a7e 0x7bc21646ad84f2 0x18428984a89dd7)) (q (w 0x112a776c1130af6 0x17543024eef80be 0x3bce24485749de3 0xe1c1c48353073d) (w 0x27bc13482a10546 0x29c4334867f14da 0x1cd45414ef59452 0x124a77cca7b1def)))) (q (q (q (w 0x14ae226844f0a56 0x9a47778355070d 0x19a433f8a6d13de 0x9a46294efb9452) (w 0x4547778355070e 0x38c431f4c539452 0x3747254e318c86 0x3bf6030814a9ddf)) (q (w 0x31a44664eff8222 0xe2421b8c8698d3 0xdc021860d0296 0x3c0608884051d3e) (w 0x298277acefb1de9 0x1e2c5b14efb8e7e 0x3c161348e4c9e07 0x1d2a783c7850e9d))) (q (q (w 0x19d471288bb11ca 0x3c262c485f29c4b 0x394e33986611ca5 0x19d4536826913dd) (w 0x3b62785ca290cc2 0x15a42b280e71e02 0x3c0651487510ea6 0x39b67808e6d14c1)) (q (w 0x39846f78edb13dd 0x3b6276dc65d14d2 0x39b477c4f018086 0x3be62db85649cdb) (w 0x1ba786c269070d 0x51c24d821b18a6 0x4542258d1b0292 0x348a629ca291cda))))) (q (q (q (q (w 0x131c2f94f0f806e 0x1c6298efa9e23 0x159c061858d0316 0x112c76c8355028e) (w 0xfbc6da4c539452 0x27bc1c4887f063a 0x17c01a81d10926 0x113c0a48147008e)) (q (w 0x1f2a6daca29089a 0x3b540a58a6503a2 0x29842bb8f0f0b92 0x39c6df89690e7e) (w 0x28a46298db501d2 0x119452e84670ebe 0x1d4c53d47cb9cda 0x2a0a629c65d0cf2))) (q (q (w 0x119452e8c530f96 0x3c3c71047cb9cda 0x28a40a3814b1db2 0x14cc6428e2298a7) (w 0x8741078a6512d2 0x119452e8c5303a2 0x1f2e3e58a431cda 0x3554536873d1505)) (q (w 0x32143e58a7a990b 0x159c7648a0c8f97 0x35343b185971652 0x37bc45f88fb0d7e) (w 0x3bdc53d87530cba 0x1f2e3e58a690ebe 0x1f040238bd906cd 0x297446188770926)))) (q (q (q (w 0x19743508edb14be 0x8e47128a7b0ea6 0x29dc3af844d089e 0x1d4a5ecc6270f96) (w 0x1a347264c858d46 0x37be7828a289b6b 0xa741f7830d0855 0x18c41198def0712)) (q (w 0x23bc47288651176 0x37be514844d0e96 0x2e5c5998731070d 0x3c2c3308a5d14da) (w 0x29ec6da8def0ce6 0x26ec5ec89ef190a 0x2e5e3e58a771452 0x2e5c50680e91b35))) (q (q (w 0x28a453889bb1486 0x52c02f8ed894e3 0x263a5cbc21d028e 0x28345ba896919da) (w 0x28a40748ed901ce 0x297419d891a931f 0x11c035806503a2 0x17244c78149028e)) (q (w 0x1ce453085771ca6 0x321453d8b9714ca 0xcee3e58a77089a 0x1ce461a82ab14c1) (w 0x83c4b485a303a2 0x314c538821d14ca 0x1f2c53b885314f6 0x86403742ab94e2)))))) (q (q (q (q (q (w 0x5240a38f0f0936 0x3a47128a0c889b 0x39b419d89ef089a 0x2e0219dca290af2) (w 0xedc1de8a0d16a6 0x2982226c3a51452 0x214c53d87390676 0x29dc155844d1486)) (q (w 0x1a543a942ab8f96 0x29ec3408e4c8677 0x29dc1558a690676 0xd84506449b8f96) (w 0x1f040a480c501d2 0x1d2c29588ef008e 0x3bd4736846514ba 0x29ec736846514ba))) (q (q (w 0xaac534844d0676 0x113624d87cb14ee 0x246c2d1853518d1 0x83c10c8a6512d2) (w 0x297462981d1043a 0xcec53d8e6d08ca 0x113452182ab14d2 0x3bd2226c7cb14ee)) (q (w 0xcec53d844d0cba 0x119452e87cb14ee 0xaae73682ab14d2 0xd82226c5c90c35) (w 0x14ae1db849b818a 0x39cc28c85af1c55 0x29fc2bb85790ace 0x29842bc8f010556)))) (q (q (q (w 0x52a3e5ca830e7e 0x112c77d8f0f190e 0x1f2c1c38ebb06aa 0x2ecc47387511506) (w 0x28a477b8a7b0ea6 0x26ec53582ab14fe 0x3c1a155ce6d1452 0x36c1b9444b8d12)) (q (w 0x1ac0a547cb848e 0x58e0b180c29237 0x25024c7c2471821 0x1c0a4f7c2ab1c5e) (w 0xd3c1b74a0d85fa 0xc9c5aa4a61848e 0x190416c824a94d3 0x1b3c5b187750e5a))) (q (q (w 0x188c5994a718f0a 0xd34075837294ef 0x2e5e0fa8be696ab 0xabe15f83d5055d) (w 0x23c25ecc6790e95 0x2f9e4a8800d0022 0x2112629c0e30f71 0xe6c0b64845816e)) (q (w 0x14f42a4800c82db 0xb841ca82be98d3 0x386a643c7790eea 0x5b40e34ced83a6) (w 0x2f2e1e18bca82db 0x36d629a81e10c11 0x29da6f7c1150af5 0x16d45a54a778d0e))))) (q (q (q (q (w 0xd7c166876a9c37 0xb365838b890782 0x303a710c74113c9 0x1d044d84c0f844e) (w 0x270a712c1151c47 0x38967128e2b8e7e 0x388a717c20f028e 0x38940a3843715f6)) (q (w 0x38bc4ae8bc1135a 0x1e244f289c713c2 0x366a711c2270f2a 0x125a712c9d3044a) (w 0x139c03c4e2f9882 0x139e6aa89ce80f3 0x26c2726c1151c55 0x2f746fe4e219c42))) (q (q (w 0x27925eec31d085e 0xef44ae4e538e7e 0x3b2639e89e49cdb 0x4f406280ef1c49) (w 0x2dc4494e25827e 0xf4c76cc3711dab 0x2bec6d1838304c2 0x3b6e1a689d3044a)) (q (w 0x270c3488743139d 0x3bd601981230546 0x3bd4449811b1c55 0x44408388929deb) (w 0x199c69989ce9def 0x217c40e8dfd0cba 0x3bdc49a81db085e 0x3bde6f089d9063a)))) (q (q (q (w 0x24d277dc73f0001 0x2ecc4e38efb1c9a 0x279477a89a91dee 0xbfc17c89b51306) (w 0x105c6c58d89083e 0x38aa6c4c3ef069a 0xdc405b88930246 0x36241e9834d1c57)) (q (w 0x1cca726c22513a6 0xafc3128ef5873a 0x274c112824304d2 0x2ecc4e34ef7869a) (w 0x26a407489351df6 0x279472683871dee 0x36241e9837106de 0x39361a6822513a6))) (q (q (w 0x375c3e686e9139d 0x224c4e381db1a5a 0x3945cc8b5d126a 0x10744c1839d06e2) (w 0x104c4da831d13ca 0x91c4d48249057e 0x274c6c483d306de 0x37844ec834d044a)) (q (w 0x19743a940e59c9a 0x217c40e8dfd16bb 0x75c5ccc31d085e 0x260c4da80e512ba) (w 0xafc4d4841d0826 0x3784124824713b2 0x36241e9836f1c9a 0xd344e9822507de)))))))) (q (q (q (q (q (q (q (w 0x2bec6d18ed481cb 0x3b244e74d8981ca 0x9cc726c26f1baf 0xe0c6d189d31b12) (w 0x3960728edb069a 0x76c4c1811d1125 0x26c09c4d89816e 0xef46c480c501de)) (q (w 0x3944f080eb12ba 0x2dc4498da307de 0x139e76484e68137 0x1afc6a68bbf1ce9) (w 0x26fc27389cb0cde 0x276476489cf1a6a 0xe9407289e10f22 0x139e3a8834d06e2))) (q (q (w 0x272c4d48ddf13b1 0x362634d86a70d42 0x3af26efc6a30f3d 0x377c4d480571092) (w 0x271c0fa84250cba 0xafc1cc8c1e9bbf 0x273c1c1862304de 0x19dc33683ef1396)) (q (w 0x207c4318285085a 0x15c09e87f10fe6 0x89c4e982250452 0x139c4e381f51906) (w 0x26c1a68371074a 0x11c7124c1f81de 0xe7c42f82a30fde 0xe0c1f78395085a)))) (q (q (q (w 0xe94212834d13a6 0x2d4431287329c4b 0x263c712826104d2 0x7d41128c1f1352) (w 0x139c3a88ddf138e 0x3bc04d8c1106e2 0x1d4a5a8c34d01ca 0x271c5a889bf1b12)) (q (w 0x26c1b883a509ce 0x26e07289e1069a 0x139e02b846f15fd 0x26d44e98e4d18dd) (w 0xfc76c82250136 0x31bc7154aff869a 0x2bfc1c1841713ca 0x26d41a689d3044a))) (q (q (w 0x9c46eb409b8136 0xf4467b80e31126 0x3944e9822518de 0x2bec1a683871b16) (w 0x39b42164aff8136 0x3af440f886101d6 0x2f744ec4b5180ae 0x19745a889bf0d42)) (q (w 0x224c16d8d9e96a3 0x107406f82bf073e 0x7c44c1895d1222 0x8940e881db03ce) (w 0x2d444d4491193a6 0x91c77b4b51851e 0x14418d86c297bb 0x307e39e89ce8d87))))) (q (q (q (q (w 0xe1c06f889304e2 0x27941a68aff06e2 0x176c3024cf78136 0x218c4e388b50b46) (w 0xef44ec842d0f22 0x260c67b895d1732 0x92415f89e5083a 0x2d443a789d3044a)) (q (w 0x3944f083ef1222 0xdbc1c38bdd1352 0x362c1a68aff06e2 0x39d24c1c09b15f6) (w 0x1afc338842f1d22 0x27925ccc9cb063a 0x27643c889c71df6 0x2d443a789831732))) (q (q (w 0xfbc07289e11222 0xdbc1c38bdd1352 0x362c1a68aff06e2 0x1172488c09b15f6) (w 0x1d8c4e785a304e2 0x39d445f88fb0e7a 0x27644e386bf0ce2 0x2f744d487930f2a)) (q (w 0x272c4f28371070e 0x26d420982bf0492 0x362c1128afb1222 0x2bfc1b789d30136) (w 0x1d4407289e1069a 0x89635f862c8137 0x1afc6fe8c811ce9 0x1a0c4d489cb063a)))) (q (q (q (w 0x276460f865d0d22 0x24043a889b50f22 0x3944f089e50ea6 0x25742d187629223) (w 0x1e7c45f8b0111f6 0x272c35f87511cea 0x1974344868313b2 0x24444e38dd70ea6)) (q (w 0x3944f0809b126a 0x2efc3b1409b869a 0x3964e586bf1cea 0x8a611382291d85) (w 0x2772488c12316cd 0x26e4f2809b0e6a 0x260e4ee873513c9 0x34ca4e9c1d70859))) (q (q (w 0x14409f49dd84de 0x2c06787814a95ff 0x38825a8c31d1bf9 0x2d444d4409b8136) (w 0x2d9e2cb8b2896a3 0x182a5ccc793169d 0x3bc2be4bbf8a6a 0x272c35f8e7497bb)) (q (w 0x33de1e58a609903 0x39c1b283c312b9 0x26c4d68227018a 0x195428d84869a67) (w 0x39d435f89d89b13 0x197434e86a31396 0x26c60789ac9397 0x38860ee8ef09bbf)))))) (q (q (q (q (q (w 0x1b82712cb891bbd 0x206a27cc4f905c6 0x144c3104b45968a 0xe8e1a983a29c57) (w 0x26fc4e7866d0451 0x224c202840d090a 0x159c07380e1126a 0x23fc4ae87670b2e)) (q (w 0x1f0440d8bc11362 0xedc6078e250e82 0x1e444f089c713ca 0x394c4e182270f0a) (w 0x224e3a8809b135a 0x224e4498c851351 0x1e4c4d8c6a30e99 0x224c42989b49387))) (q (q (w 0x15c71782289127 0x1a6c07249cf8a66 0x27844e389cf137e 0x115c2cb85c30b72) (w 0x33c2b4856712ba 0x276404d89ad018a 0x3961b1865d1126 0x1d4a4e3cdf7085d)) (q (w 0x26c4d6822701ca 0xc7447389b481cb 0x32024e7c89313b2 0x26fc4e789e11a52) (w 0x224c4ec8dfd0452 0x39441f88bf103e 0x1a446eb40e596ba 0x3944d487530453)))) (q (q (q (w 0x207c41f835e81cb 0xc741da8dfd137f 0x8a44d488e7136a 0x26b41138ebb12ba) (w 0x24d444989d90136 0x278204dc65d01ca 0x2d42113c09b1bbe 0x89c41f88bf1396)) (q (w 0x224c4ec8e251036 0x89e04d89e10cba 0x22fc6408683183d 0x197444989d9107e) (w 0x8a46998e228453 0x89c4da875113ca 0x39449a809b13c2 0x105c1c4409b8ea6))) (q (q (w 0x89e0848b4681cb 0x1c1204dc09b1305 0x8a6391872b0a2a 0x187a28ac5bb1ae1) (w 0x3146d4461f8ab6 0x224e1f08b8a8e47 0x1cca49acf0f0989 0xe84060815f0eba)) (q (w 0x52c21b83888183 0xaae155894092bb 0x25aa449c78d1125 0x19bc29b49418b5e) (w 0xec600783b08a6f 0x1d324b5c0091a5d 0x1ac436649838f0e 0x1f360f187cc8d9b))))) (q (q (q (q (w 0x37324d4c3271da1 0x7c436149ad8f1e 0x26d64808e088d87 0x17c62f884cd0be9) (w 0x29c22fac3510f95 0x1a449547cb8d2a 0x18c53e40699406 0x2dc2bc49cb9406)) (q (w 0x27661218ec4939f 0x278604d80cd173d 0x25123e4c0110f91 0x289a4f2cd2117ea) (w 0x13e40d44a719c66 0x8f41b14b518efa 0x9740248284847b 0x2e2e3518f0684bb))) (q (q (w 0x18825cfc4f10ef9 0x39943184bf58aae 0x18ec2344c0f86c6 0x14cc35f8c28983f) (w 0x1ce43a18ad09903 0x34ce080813a9a43 0x22ba13ecac104f9 0x1afc6198d7194ce)) (q (w 0x44c08488c69b9b 0xb4421184409baf 0x17c12682b1056a 0x14645ca4ddf9e1e) (w 0x231c76785790aee 0x8746eb81491bbe 0x36c25cac3770406 0x2e545558ddf8ea2)))) (q (q (q (w 0x37f65b68566972b 0x382608480db028d 0x28ae0748a2b1a7d 0x28ca711c21d0299) (w 0x223c5204e258e82 0x2b7439a8ae49c5f 0x11442e3856a9c67 0x2aaa726c4c509a2)) (q (w 0x269a729c5db0baa 0x394e72989950ba6 0x39b6577873f154d 0x28f273ac735134d) (w 0x3a47264e919bb2 0x1ce413d4ebd8456 0x28f43a38aa684f7 0x1cd455d4ec384f6))) (q (q (w 0x98e131829a9d93 0x2aea768c7391535 0x3b6654d8ed58e7e 0x17d428380bd1d9e) (w 0x1d1c51840bd81d2 0x44c54d81110beb 0x23cc074805f0292 0x10f43a840bd817a)) (q (w 0x1d0435f8b369537 0x181c45788bb0c5e 0x2e52317c1d1084a 0x2b9c29c862f0e82) (w 0x2a9c5d8865d0baa 0xfc4dc892b1346 0x28f410c82030226 0x2cc40a48add158a))))))) (q (q (q (q (q (q (w 0x11442cb806b16c2 0x15a4594846908ae 0xddc1a882331ce6 0x39241b885871702) (w 0x29bc748462f81d2 0xa5c0a681491536 0x26e605e862f01d2 0xf641ed8eb51d79)) (q (w 0x10e4149814c94df 0x29bc03585068873 0x3a421c82470546 0x1dbe245876e94df) (w 0x99400386e5099a 0xafc28381090606 0xfc3aa8add14fa 0x5340a48219087a))) (q (q (w 0x26e421c8a6f051a 0xf5c074822b048e 0x18bc1ec83cb07b6 0x98c15f4439817a) (w 0x3934269805f14d2 0x98e1178351000e 0xf2c1ec843906e6 0x3a431783d707b6)) (q (w 0xf6413140bd817a 0xdcc1eb83db0796 0x1dba131c0e906ee 0xafc18182650dca) (w 0x42400384d3099a 0xf2c21e8e4d0a0e 0x90c123822b07b6 0x8645d5828f0516)))) (q (q (q (w 0xa340a4803f029a 0x358a145c0e904c6 0xfc14584399c32 0x98c074828d0292) (w 0xa2e0898ec2807f 0x15a4228805f0292 0x3a41b88b8106a2 0x98c11580bd0e92)) (q (w 0x1d24088828a8c5f 0x29bc14b8149017a 0x3a4131803f0c5e 0x424083827a8517) (w 0xa5c0a4828b1c9a 0x18bc1ed83d914de 0x2f4131822b007e 0x7b44ad403f81d2))) (q (q (w 0x78448640bd921e 0x2a4a05ec0bd03b2 0x1872131c5390a6a 0x1e7c3a8427b9c56) (w 0x38c53c85068517 0xcc01b857a8c5f 0x179c08c85768dcb 0x5560aa87828eab)) (q (w 0x10aa3b7c47b1a31 0x1dd2487c8ff10ca 0x4f24dcca750dba 0x1812537c0fb03b6) (w 0x95a53cc60909b6 0x26c3d242578136 0x1ea604d87a88f4b 0x1eaa3dbc09b0f6d))))) (q (q (q (q (w 0x26c3d947ab8136 0x20b604d882c8f67 0x20a2417c09b105d 0x26c3d748298136) (w 0x1ef604d87bc8f5f 0x2d9254dc09b1c15 0x26c0d74add8136 0x2d9604d8e88835f)) (q (w 0x35a5cac09b1751 0x26c28640d78136 0x26e04d8de68a1b 0x3b2a5d4c52715b9) (w 0x1a743a94bab8802 0x1a4434e8abc9763 0x379e68982509a33 0x2282705cebb12e9))) (q (q (w 0xac0db482b9056 0x1ecc416402b836a 0x22604481b69143 0x218c45a8cad0c09) (w 0x10040f180c5085a 0x2c441c34cad8bb6 0x78c6568c309623 0x8e44fa4cad8802)) (q (w 0x14cc0aa4e2b953a 0x3926299871082ab 0x2acc008800d11e5 0x3a263db84c09c9b) (w 0x2e7a75ac11b0aed 0x1cdc56a4b9f89de 0x8743104ebd8e6a 0xac415d83ea9d97)))) (q (q (q (w 0x9ac24286568577 0x17442e588849db7 0xe141308c248ba3 0x94c6a74c258712) (w 0x3bc606283629a9f 0x10e277bc2390511 0x3a9221cc0e91b0a 0x2dc0a64ea5890a)) (q (w 0x44c42c4efb8296 0x2b92780cefb0296 0x3a7c7794f058e7a 0xe0c6f283849de7) (w 0x21043f98cec9bcb 0x8e462e83829e0f 0x3176143828904a6 0xa22785c21f0c41))) (q (q (w 0x11a42b649bf937e 0x168c4bc80e71e27 0x9f435f8c090b2e 0x133e26784c909a6) (w 0x134e4cf810f19e1 0x522678c24b0c81 0x52a78ac10901ba 0x2e42294f17822a)) (q (w 0x3c6e1a68d3e9e33 0x10ba515c34d1455 0x20ba78ec40103b6 0x10aa78fc3a70766) (w 0x1cf45664b3f967e 0x2e6e11c8b9a9e43 0x101e0fa8057080d 0x10ba791c1f51705)))))) (q (q (q (q (q (w 0x36442c4f2583ea 0x3c167828acc9e4f 0xa22794c10f0af5 0x10c2024f2b80ae) (w 0x3aaa13ac27704ea 0x10c2444eab8086 0x3cbe1ae84309e5b 0x2052798c73f1545)) (q (w 0x8cc1b348158f66 0x189c2e984ce9e67 0x3c02267ca910a66 0x864704885900b2) (w 0xc7c5b38d6490b3 0x15a242cc859124e 0xf0c4bc80e708d2 0x2a8c42c8a1d14e6))) (q (q (w 0x1d4c32e84c9099e 0x239c57086bf0c4e 0x3182267ca910a66 0x21dc42cc57508d6) (w 0x1afc6048a670b92 0x11a42b24b678a66 0x8e45b385971acb 0x1cfc5518001143a)) (q (w 0x2b6457284cf12a2 0x1a3c34489ff1522 0x1d4c32e84c90d22 0x3c1431388e715c2) (w 0x13244808ab28993 0x133e3418f048993 0x13263a984c91582 0x171a5b3c5d30c05)))) (q (q (q (w 0x38262b2856901ce 0x1d4c4ff86911e09 0xedc2fe8a1c93ff 0x132452982b7074a) (w 0x51a15bc9ff04f2 0x1a247824f0181ce 0x10c256cc75315b2 0x1afc58640b38166)) (q (w 0x1d4c3478f049e6b 0x37dc4118c5c9e6f 0x174c51c8f2307de 0x15c299831d0e82) (w 0x21844e34f2383ea 0x24e3c81f1046 0x189c11c8a1d1e46 0x14cc0fa89c70512))) (q (q (w 0xc7454880570cba 0x125c43c8e489e47 0x191456684570dd2 0x8cc7918ac10d06) (w 0x7d457289c70512 0x197435c86b500ae 0x294c4ff831d0ea6 0x3cdc54885330992)) (q (w 0x31fc50e46b595b2 0x4341c48afb04a6 0xfec2008a39133e 0x27fc2648a5307de) (w 0x2b9435a895115b2 0x176c2698aa28d73 0x1ae45c185c90ba6 0x271c35a89511582))))) (q (q (q (q (w 0x3cdc548853315ca 0x294c56c89ff063a 0x1a0c3a9865d0992 0x51a269c7531e0a) (w 0x25440878d571e4e 0x7dc49381d10d6a 0x7bc4bc81e3133e 0x3cc42648a5309a6)) (q (w 0x40c21844d395ca 0x10ac1f78c5c8d6b 0x353447f88651046 0xc743a9865d056e) (w 0x27fc2648a5315b2 0x15c65882b79582 0x1cf4566868f1522 0x2ecc57089ff0ea6))) (q (q (w 0x133c2698ab315ca 0x2c8c35d44cf8ea6 0x254415b8115008e 0x2b0470a8a1d099e) (w 0x2b6413c84d31566 0xade2648a5313fe 0x32c2264c10f0aed 0x33ac5518ae5056e)) (q (w 0x134c5598bb315c2 0x133e02c814a856f 0x2b9415b86831e41 0x1afc53342b78ea6) (w 0xfec2fd44d38472 0x1ae66228c328bf7 0x122235dc90f1a99 0x8e41124879807a)))) (q (q (q (w 0x249e027809a921f 0x143215bc2b71c65 0xb144504951803a 0x8dc18a82889143) (w 0xd5408b8cda846f 0x125c270860a92f3 0x22a4305499f8a5a 0x20d2454c52d08b2)) (q (w 0xc8c027804b0f52 0x271e02b8496906b 0x96641482590f55 0x2d223b2c3af0ec9) (w 0x168c64b49ff8242 0x28e63de880e943b 0x294e1ff83f51059 0x3563d287d901a9))) (q (q (w 0x12a23d2ca850e95 0x14cc30147d98a4a 0x2a461078f00950b 0x4ea551c1f71d05) (w 0x2e52559c04901fe 0xba412f4ac18b02 0xa22566c2850512 0x1e3c6854ad980a2)) (q (w 0x1c2c56b4ae187b6 0x2c8e0ae81c495cb 0x2d263458555094d 0x195a5c1c061116d) (w 0x8b415f4b9584e2 0xe141c38413082e 0x6c1444c45856e 0x203c5664c5d802a))))))))) (q (q (q (q (q (q (q (q (w 0x325e20c844298ff 0x20a2658c08b0089 0x25b218bc3170622 0xd7a66dca890b7a) (w 0xff44144ceb875e 0x205c12f4d0b87e6 0x205e236846f0982 0x2d8c1d28f331b71)) (q (w 0x8b41c14db98d9e 0xefc1b34e33845e 0x44445b4e83846a 0x3c16340863e9e03) (w 0x3c12790c6dd0495 0xadc15f4f058c46 0x2c9615b8b24857f 0x30724a1c2b71285))) (q (q (w 0xadc6234c1d856e 0xf5615b83d4988f 0x2fea1e8c2b707a1 0xadc6374bfb856e) (w 0x349615b8d2498df 0x34f2139c2b704e5 0xadc6a24d3d856e 0x35d615b8d749a8b)) (q (w 0x34c21cfc2b7073d 0xadc6d04d31856e 0x36b615b8dac9b43 0x366a1e9c2b707a5) (w 0xadc6844d9b856e 0x2fe615b8bf89a13 0x2df26aec2b71ab9 0xadc6f14b7d856e)))) (q (q (q (w 0x3615b800c9bc7 0x232a008c2b70021 0xadc0e048cb856e 0x300e15b8c028383) (w 0x562616c2b71859 0xadc1e64159856e 0x26b615b89ac879b 0x29a2643c2b7190d)) (q (w 0xadc6344a69856e 0xabe15b82ae98d3 0x30923e4c2b70f91 0xc4438942b7856e) (w 0x22da612c70b0dee 0x1e5c6ba4f23820a 0x3c9e186843e9aeb 0x1c4a798c11d0711))) (q (q (w 0xfdc4164f33863a 0x3cde00888de87ef 0x9bc19886fb0615 0x31a400888b68617) (w 0x1f9a198c5490a7a 0x238a79cc5490a7a 0x25ea79dc011001a 0x187a79eca5503fa)) (q (w 0x34481461f843e 0x104c5344f3f8022 0x372a7a0c4490886 0x3d041e78dad14d2) (w 0x1dae1db876a9b97 0x3d0e1d383b31059 0xdca58ac06b1629 0x5327a2c22f0456))))) (q (q (q (q (w 0xeac3d24f4780ca 0x18ce35f86329e93 0xafa7a5c0fb19d9 0x6a40d1807b02ba) (w 0x8444b34f4d87aa 0x107415f4f4f843a 0x11c3ec4f51883e 0x4a3ecc13f0c12)) (q (w 0x23c27a9c011001a 0x28fa7aac93101be 0x86c4864f019e02 0x3479b4f578422) (w 0x3d6620982be9e6f 0x240a7adc34d1e19 0x3b144f14f5d816e 0x29a41524f5f8456))) (q (q (w 0x33de1238cf70d3e 0x23ca7acc4171eb1 0x3cfa7b0c117023a 0x30b27b1c5e30bd2) (w 0x313c15f4c2d8f2e 0xf8464b4c4f9ea2 0x136e26d848e992f 0x34927b2c1c10889)) (q (w 0x3d067a08d3d064e 0x3d9e0868205028d 0x3da61158c11135d 0x3dae08e811714f9) (w 0x1a446c4cd890cad 0x3dbe35b86549edb 0x1c42108c211028d 0x2ecc45b4f7198ea)))) (q (q (q (w 0x366a7b9c111020e 0x3dd61a68c83188a 0x29f27bbc7911361 0x19527bcc1050216) (w 0x7dc5df4f7b8df6 0x3df62f48a62977f 0x39a27bfc6fd0e4d 0x30cc54a4e6980b6)) (q (w 0x1b3c34c86409f03 0x3e1636e82be9f07 0x29846b48c91057d 0xa8415282f707a6) (w 0x2986109843e854b 0x231a648c10511bd 0x17c45b4f8780be 0x190427886e29f13))) (q (q (w 0x3e2e43288e08dc7 0xa961238b9d0549 0x1d3a5cec3351cd1 0x37c4b24e698f12) (w 0x3e2c2174f8d91be 0x109e213813c9f1f 0x191a7a0c2171e81 0x4ea7c8c6d108c6)) (q (w 0x42c7914f938096 0x12c4288848a9e47 0x11c47444f95895a 0xade7a882b69d13) (w 0x231a648c10b1921 0x4e2085c10b020a 0x34b42294f9791ee 0x7cc29c860a9f33)))))) (q (q (q (q (q (w 0x3e763d58d0a9f37 0x18827cfc41f0715 0x40c2164fa18a9e 0x3e8e0ed81388207) (w 0x28d27d2c107070d 0x1d3a7d3c7430e8e 0x8b414e4fa98d3a 0x16ec5314fab8456)) (q (w 0xfc41fb45bb8b56 0xfde2008d5887e3 0x1cc41a98f7b057d 0x2bba7d6cf510716) (w 0x17745774faf8ba6 0x1b5c7ac84408bbb 0x2ecc5574fb18682 0x3e8e07d8fa29f67))) (q (q (w 0x3ed63858c750c11 0x110c7dbc2f916f9 0x2514738894c9f73 0xc242f78d149f77) (w 0x3ee67dc8d3c8bdf 0x1c0c24383031a29 0x3ef646e8e488607 0x2bfa628c1f318a1)) (q (w 0x312c57b8fbf83e6 0x3cf464b4c4b83e6 0x25ca64bc9a112f6 0x27344918999079a) (w 0x11ac1298d149247 0xa244088316939b 0xf3c6f14811959a 0x10641038d5d088e)))) (q (q (q (w 0xe0c3d68de49e7b 0x3f0e3e083609f83 0x1d320cfc15b033d 0x147c6274fc58d36) (w 0x17be13785ee9f8f 0x3d442f78fc70e05 0x18fc79086428bdf 0x2b143378ae69e43)) (q (w 0xc3412982829f8f 0x3662141c43f0712 0x195a7e4c203021a 0x24c0524fcb9ede) (w 0x3f3e7ac83829f9b 0x3d924ecc9d91eb1 0x344534f65964a 0x23dc1b34fd18022))) (q (q (w 0x3f5629d81c09fa7 0x1de260ac4631829 0x1be43f34fd78b66 0x3f6e36b82be9fb3) (w 0x3f76344868b1529 0x18b21d1c3a3057d 0x3f7e45f862d8cc6 0x19027f0c1e712e1)) (q (w 0x1dea7f1ccf105a2 0xafa2d9c7570b66 0x3f9639687590362 0x37027f3cf510399) (w 0x24c3f34dc18d02 0xb5c0d280a302be 0xb5e0fd86e100f6 0x2b405282fb068d))))) (q (q (q (q (w 0xb5c2a6807d0dbe 0x1ec7e642d783f6 0x7ec09482bf0e06 0x2ac2a687e685f7) (w 0xbec18482fd0dfe 0x1dec396875912be 0x279c0fd82d70b66 0x3d444a142d78d1e)) (q (w 0xbf6086814a85f7 0xc2602881f10979 0xe8a1a3c7591f09 0xe8e3bd86dd1ea2) (w 0x1dfa7c2c0490279 0x32327e6c1f500ae 0x13b453a4c8d83ea 0x1de41a3877c9fd3))) (q (q (w 0xe541f5434787aa 0x3fa67f4877487d7 0x1ad602b81e70d69 0x19543298271090d) (w 0x1e043884feb8e06 0x3fbe1898f429fdb 0x3174620cc411bb5 0x1f427d4015802a)) (q (w 0x1b6c23185c50a9a 0x153659e843089f7 0x79c5e345c583ee 0x3fc62c8816e98bb) (w 0x10aa7f9c8dd1e65 0x4346484ff5979a 0x3e4634b8f909923 0x243a60dc6631835)))) (q (q (q (w 0x85c616490f8cbe 0x30767a28c1c985b 0x366a7d8c78d1f61 0x19bc6e64d9b9e8a) (w 0x11c623888169b9b 0x11c240bc1fb1739 0xf541d1444f889e 0x11c63c38e708747)) (q (w 0xa025cec0571a65 0x19b45674d33903a 0x1d647ed4ff78cfa 0xf547edc7790efa) (w 0x3fee5b08a989ff3 0x4fa7c1c2471f05 0x20fa7fec1f100a6 0x1a6c5644fdf9fbe))) (q (q (w 0x1cbc1c54fff9532 0x3df62f18f7ca003 0x280a59cc6971671 0x3604627464d8c9a) (w 0x199c1404c4f9ea2 0x400e0f381389b03 0x24c2802c2391689 0xa22803c1ef03ea)) (q (w 0x1bbc0d350099882 0x16ac2f1861ca017 0x403e08e88c6a01b 0x4046006801108a9) (w 0x1d32809c72d0ef1 0x1a2c39f8aef18f6 0x26f280ac7070ebe 0x40663f690179712))))))) (q (q (q (q (q (q (w 0x407602b901b827e 0x2a645038ac9144a 0x19dc50b501f83ea 0x1cfc80f502193d2) (w 0x2bbc3c5874ca03f 0x1d3454a50239576 0x408e39f9022a04b 0xc2e2e1830b1ff1)) (q (w 0x27dc556901d1429 0x407e80f9022a04f 0x8e402b81f51949 0xbec1588ff8994b) (w 0x79c4d180ef12fa 0x1fb43268fa30276 0x2adc3c585b7202e 0x280c5628057194a))) (q (q (w 0x407c3448fdd1442 0x112c4ef464da02a 0x28f2326cbe50c9a 0x3e8a326c64d0896) (w 0x170c16b89a71946 0xed4023892f1302 0x8e425e8309074a 0x2b24338831d178e)) (q (w 0xb5e0fa842515d6 0x329607a8f9706c5 0x3e5e529900b1059 0xb5a7eec3a70766) (w 0x3fbc7ee42d78e7e 0xb5e16b8caa9fbb 0x206c21782f11845 0x1ecc7a1901710ba)))) (q (q (q (w 0x329425e8049009a 0x387418e8bc705e3 0x280c5628ae70472 0x7d416b8adb14f6) (w 0x12f216bc64d19ba 0x19c418e80570472 0x402e5758a991592 0x32ac0fa90158e7e)) (q (w 0x1fc43738c26a03f 0x11ac09f82530cb2 0x323402b85330602 0x27a45089021063a) (w 0x7d416b901f143e 0x405c42e42d78c9a 0x2aec3d98a53085e 0xecc18e8ab114ca))) (q (q (w 0x11347ee4a65978e 0x1ecc2db8557042a 0x29ec577892b12fa 0x134532847115b6) (w 0xc2425e83b50092 0x8e43388bc7194a 0x11c476a444d863a 0x260c55a447196f6)) (q (w 0x1e1c8124a6595ce 0x2d141444b7b9512 0x19c411c8b7b00ae 0x2ab25a2cdb1063a) (w 0x2d125bdcac51306 0x11c65bd8a6508e2 0x2996501898313ed 0x11c451089831429))))) (q (q (q (q (w 0xb5e32682d714ca 0x11c60fa868f2029 0x2f1c11c831d05e1 0x2b6c53d8ac515ce) (w 0x32ac0fa865d08e2 0x14cc6738fcc85e3 0x287c4f4868f1422 0x2022178c2f11442)) (q (w 0x4034310827b1dbe 0x3e8c09f89a103a2 0x1e1c2db90170fda 0x2b0c5498ab500ae) (w 0x1e1c6d58fdc88e3 0x2a2454787b3042a 0x27944b68cdb14ba 0xed402b8049009a))) (q (q (w 0x2f1c65284bd2016 0x12611c8471063a 0xa243ab80571fa1 0x405c76f881b14ea) (w 0x1e1c2db862104f6 0xc7402481d11daa 0x9f2024c23908e2 0x7fc806827b0a2a)) (q (w 0xe941da899912e6 0x218c21784310802 0x9f2532c13f0fe6 0x9ec4cc8edf201a) (w 0x16dc0e881db0c42 0x9f4532900a84fb 0x2a2c3c385b700ae 0x11c418e8049155a)))) (q (q (q (w 0x3df2024c65d0d1e 0x76c30d89a31caa 0x11342ab85b703a2 0x8e418e83091256) (w 0x2b143578ae7156e 0x32ac178865d0092 0x47408b89028093 0xe944c487792002)) (q (w 0x10bc21883ef0802 0x4fc12987f310c6 0x9f602b831d0602 0x18744c48edf1ec5) (w 0x16dc0e881db0c42 0xc2413e8a248613 0x1a3c3c385b71422 0x288450f89e9142a))) (q (q (w 0x193416b82f10092 0x9e013825e8093 0x2f9213ec75714e9 0x1cfc52040498092) (w 0x3c82024c04905af 0x1a0c31182f188ca 0x32344e683008613 0x30f466b831d03ea)) (q (w 0x1bd2184c3090896 0x260c76a444d88d6 0x12602486830612 0x36c2184c5450c35) (w 0x2562024ccab0092 0x1245f244718ba6 0x186e7b886088093 0x2cba326d0171995)))))) (q (q (q (q (q (w 0x1d3437ac75f0e7e 0x3845bf49cd8d1e 0x273602489cc94cb 0x2d16523901d1499) (w 0x1e141854b7b9cd2 0x289c649898d1232 0x7cc0ee8a55136e 0x2052185cb7b1cd2)) (q (w 0x376c56680f508b6 0x206c43b8ab30276 0x405c40ac0570fda 0x29343ef8b7b8472) (w 0x1c1c3248a43148e 0x282a185c30b1cd2 0x325a185c30b1cd2 0x1e2480e81dd03d2))) (q (q (w 0x2a4c51d8ac314aa 0x3ec79e8992984f 0x1fb47df8139123a 0x325e80e89c1202e) (w 0x22e430485d31591 0x15c299813f0fea 0x325e3c48c971516 0x28a45198b7b1459)) (q (w 0x2d165a28c97194b 0x290c5238b7b1499 0x3cf448e4b7b8cba 0x205248ec9c11326) (w 0x14cc80b8877119a 0x1e244918239123a 0x7cc0f48b7b194a 0x19746138b4503ba)))) (q (q (q (w 0x262479e8914902b 0x339c3bf81dd03e6 0x287c3c480570a66 0x26bc5048a0b1422) (w 0x27341858689102a 0x1d32185c0490c92 0x271a40ac75f1642 0x18843d4852508b6)) (q (w 0x2b340e880f5101e 0x21dc559813f0276 0x8e480b87ed1036 0x291c52685b700ae) (w 0x1d7c5908a431496 0x2ecc8138a88919b 0x248479e8996922b 0x24764e481e503a6))) (q (q (w 0x25c42e183e11f71 0x7445d989c9123a 0x3b7c13e8f36923b 0x28c42db862104f6) (w 0x233448a81d1123a 0x2852466c75f1642 0x1a2446689159766 0x2c8473888150cba)) (q (w 0x124324875f0616 0x1a2657b81388617 0x23362ea80fb0c12 0x14c48ecf3d1225) (w 0x26ac466877f130e 0x261a491c56f19a6 0x248c0ee81f3123a 0x1a3c4fb89f30a66))))) (q (q (q (q (w 0x112c3a78bb31402 0x26ac4f589ed0f12 0x4a47f18e26923b 0xac436e807b1fd6) (w 0x1bfc18141298c46 0x17bc3b6811d0746 0x26342e1812919e2 0x24640e881dd1926)) (q (w 0x2cbc2e98c4b0efe 0x289c02b85331d32 0x15bc5238a55136e 0xbc44c1891d0ebe) (w 0x1a0c40a8e030c46 0xc2c341844b1cd2 0x24c2094c049123a 0x110c48583e103da))) (q (q (w 0x74449b84191e7a 0x242c1f08d5c85e3 0x24cc0ec81e11262 0x78649b81d105e2) (w 0x1932178c5c31c6d 0x1a0c4a5847103c2 0x1d3c4a989490a66 0x1e242258bb31f76)) (q (w 0x24ec49c893d127e 0x12602486490252 0x4a602b85330efd 0x36c20f0c73f166d) (w 0xcb45be40498092 0x3a3409f4303888a 0xe8e02b867f0617 0xf847fc832f0889)))) (q (q (q (w 0x8bc116838688e3 0x10b47f7842e8bdf 0xbea3b6ca530c9b 0x24c0e642fb8bde) (w 0x188c3428be0902b 0x248e28980aa923b 0x19124d5c093039a 0x11224e6c6db08ce)) (q (w 0x1224fbc4431f6e 0x3b746d840498e72 0x16bc25a40498092 0xbe617c82be896b) (w 0x2ace3ab8e5514c5 0x30c25a2c7f51979 0x16fc7a94b7b8802 0x294a613c5c30b5e))) (q (q (w 0x114c5994c4b8632 0xee44164b3388aa 0x312c21843a98752 0xefc4164c4b885a) (w 0x13a423443ad875a 0x312c1538f42877f 0x16dc70342a78eda 0x1263a380488edb)) (q (w 0x29f2416c0e11981 0xb0c2184c9781c2 0x196a161c3b306ce 0xc6c1444ca58dfe) (w 0x3400884509983 0x3fe2665c46709aa 0x1e9266dc22d04de 0x11647444ce783ea)))))))) (q (q (q (q (q (q (q (w 0x27da678c497092a 0x1ea463f4dab842e 0x27c3eb88b88f53 0x340e1298d0298ff) (w 0x327e5ec8533193d 0x36aa713c0ff1f09 0xa226d5c3e10f1e 0x207c4318e379e5e)) (q (w 0xc7409e87f10fe6 0x2a4c3388a8a9cd3 0x7c47594e898fbe 0x10b41fa81ae9d1b) (w 0x19f47344f2f8862 0x208c71b4e6980ae 0x15c43044e3790ca 0x38dc43f88b918c2))) (q (q (w 0x14cc0fa831d1cd2 0x2602734c67d00ae 0x3140678f3796fe 0x3d4e76e8a069e7b) (w 0x12639f8f3d0091 0x374279ec6cb0279 0x3cfa7b1cbd9160a 0x28927b8c5af0b7e)) (q (w 0x3527c2c73f0092 0x7ec7a640d58556 0x182470f8e589e9b 0x3e145f24e5994f2) (w 0x19f400e80149f0b 0x14cc18e854c802b 0xd2e689834a803b 0x28a2a6c08b0149)))) (q (q (q (w 0x114477c408d811a 0x347d1c01109aa 0x9ec4a0854f1f6f 0x1e2c2db8b590c42) (w 0x616417818496b3 0x3d927dccf591285 0x1de43be87590dae 0xa245eb83669ecb)) (q (w 0x52c0a38047018a 0x36c45d98ed497af 0x2cfe59f89d69dab 0x15927ddc3a513ad) (w 0x2e3409f4fe38b5e 0x7f47b24b8d80ae 0x90c1b74f658b86 0x235646a86448487))) (q (q (w 0x3fae49580531529 0x1f0a7f7c74311c5 0x399470647c388de 0x44076856a9ff3) (w 0xd62805c6db1996 0xd66399856b0176 0x2a625b2c2e916c9 0x40364d3895909ce)) (q (w 0x33c7e9cfd3027d 0x170c71d5015876a 0x226644c84949c77 0x2d6280fc5bf0fcd) (w 0x39941b35021843a 0x409628f8726a047 0xf3c6d681c11efd 0x8ec22d8630879f))))) (q (q (q (q (w 0x36b47ed423b8cee 0x23602c808c9eff 0x3b27edc21d04f5 0x1b846af5027816e) (w 0x29d439783db0486 0x23422842438b6e 0x36b471680dd065a 0x1de44dc8e3b0ace)) (q (w 0x157c53187571fc6 0x8747ed86211dbe 0x4052046c9df0b6e 0x10a2370c1e70472) (w 0x279414449b990ba 0x18e477c49e59b22 0x332c77c4a759abe 0x260e53a89829b23))) (q (q (w 0x3fdc54986671519 0x38b610e8c0294eb 0x36b27edc03d0399 0xf847b24ff7865e) (w 0x181429685d09ecb 0x25d40f4894ca053 0x40b62d0860aa057 0xc3c217502f8a5a)) (q (w 0x330602a8cc0a063 0x2e82818c3ff2061 0x24ba16fc0a905be 0x349e5758d7d1a4e) (w 0x2aba2c3c587135d 0x4347ba4d7d8e7a 0x14c4816503381d2 0x20ae41585a6a05b)))) (q (q (q (w 0x32f26f8c04d1be1 0xc54218404d809a 0x1cd454c43b98772 0x26040ec89a6a06b) (w 0x18142cd8de8a06f 0x34c11e4de98c12 0x3b363c68ecca073 0x2b9281dc7431335)) (q (w 0x117a572c6b10d66 0x5e24a848f002e 0x20aa582cb050e95 0x1eda81ec70b09ca) (w 0x182a81fc0d10192 0x237447688b5207a 0x1cf44a6503d91d6 0xa9634f82a4a083))) (q (q (w 0xf6c4ec878d16dd 0x403e08b900e96df 0x2a62821c2471d89 0x19e451650458cf2) (w 0x1cfc56a50479476 0x41168228aeaa093 0x2a6275bc0cf1d6d 0xea2334cad50cd2)) (q (w 0xdc253504b8f66 0x1ff44ac504d8962 0x414608e838aa09f 0x25624e9c3b513a5) (w 0x3747c350538e7a 0x2b6618f8ad89f0f 0x27864f08ca70f65 0x28b2653c27120a1)))))) (q (q (q (q (q (w 0x1e3452b50518e8e 0x7bc61750558f0a 0x1cf45034c2f876a 0x416639e8a5aa0af) (w 0x412282dce691919 0x1cf455d505d8e86 0x2a32830caaf20bf 0x1cf457750638e86)) (q (w 0x419e1fa8adca0cb 0x3b0a834c73d1531 0xecc51c506b8ade 0x308421883f5004e) (w 0x208c11c842f0512 0x36c2013c8652062 0xa2251cd05d0896 0xc746ed8f330c52))) (q (q (w 0x2b2457586298a66 0x237443d881f0fbe 0x21ec40f86288fbf 0xed45cd462991ba) (w 0x358a837c1ef20db 0x231a26fc0e909be 0x9cc07190718e7e 0xd346d1838304de)) (q (w 0x1fc409e42739f0a 0x1cfc52087df0202 0x281c1fd89ea8fbf 0x256402b87dea0e7) (w 0x9cc839873f1532 0x9ce803905d07de 0x1f7e80387df1955 0x2f943ef805717fd)))) (q (q (q (w 0x15c42647df99ae 0x1cfc63d8959063a 0x335c65590071d12 0x391413987df069a) (w 0x9ce82e875f1f0a 0xc740f7906d1449 0x1cfc63d8ac91302 0x137c655875f1d76)) (q (w 0x377c51c8ed504e6 0x1bd46d842739b62 0x9ce6d8875104e6 0x1bd656b853315c9) (w 0xe223efc3b70fb9 0xd5444a484d9e5a 0x3b9c4bb4a39870a 0x29425ffc5970b46))) (q (q (w 0x2252655ca1b1366 0x51c0a580d91e1e 0x26cc1e189771e9e 0x27f276ac1150d62) (w 0x1bd418e8a8f0d4e 0x37ee32e8ad71bf6 0x1a447a7c73d1595 0xfbc2e48782a0db)) (q (w 0x15ea839c3890aee 0x1cf42e48acb0c9e 0x3cb283ac6b30f06 0x2afc2f68bc91a52) (w 0x286c61185770af2 0xfbc2008afb133a 0xc74839825320ea 0x208c58b906d13fa))))) (q (q (q (q (w 0x2b5c6fd88e111ae 0x1f6c558875314a2 0x4543598bb311ce 0x4547558a3891af) (w 0x1cf46a88aca9473 0x28e41bf81150ea6 0x3b545ff8ab086ff 0x24145838e7d0ec6)) (q (w 0xe1c1a68a1b20e6 0x1ac446b8adf06fe 0x2b6a1bfc1150d66 0x28dc1bf88d78e6a) (w 0x28e637c8dae86ff 0x2a8475a8e9f1129 0x2ecc56d4bc9946e 0x10043ef4bff8e6a))) (q (q (w 0x244444a47df83b6 0x286c4bb834d16d2 0x2eac4d983a5077a 0x24144fe8865160e) (w 0x69c3c1831d1212 0x2b5c52881db0802 0x1acc35887910f2a 0x253c5ff8adf0ea2)) (q (w 0x17242f3899d11ae 0x2a84571837f1792 0x48c44a4905946e 0x1a7413a4b698236) (w 0x1d4c6c583871aaa 0x9d65b488d7069a 0x27f45b48f0d1e9d 0x2ac41a682750002)))) (q (q (q (w 0x2b8a13ac94f1542 0x101444a48d78e6a 0x3ab44ce4b699a36 0x2b5a5e4c5c90bb6) (w 0x27f43e580571912 0x31842258ad68f97 0x1cf44588acb17da 0x27f43e585970c0a)) (q (w 0x3d3a3e5c46b1762 0x15940708451090a 0x168c2cb89770ace 0x1f2c56f8977961a) (w 0x25da3e5c9d50d62 0x1bd24bbc9d50d62 0x14cc337860918ea 0x1cf4565844b15ae))) (q (q (w 0x1f2c55f897715be 0x22523e5ca8f1792 0x38441c483550086 0x267452881210832) (w 0x2da43e581dd03ea 0x34d4565404395b6 0x235c56d80430e7a 0x253c4828ab104ea)) (q (w 0x28dc5508ae306fe 0xdfe347865284eb 0x2bc212cc25504b1 0x167406a47cb8e82) (w 0x35615587ab110a 0x167655c879115d1 0x41ba184c5e90611 0x138c3644895863a))))))) (q (q (q (q (q (q (w 0x15e42f6848889c7 0x168c64048d78aee 0x1afc338870c920b 0x25de1e581c0929f) (w 0x26766bd8d451b42 0x131c26689410abd 0x15547038fe89283 0x18642d587571282)) (q (w 0x18662d5861d0412 0x2922387cf8b0e1d 0xe5c0b349418e72 0x16ac3ab8da90b2a) (w 0x16ac30e87570ef2 0x20e424a41678c32 0x23b43fa887d027a 0x3dc3db45ab91de))) (q (q (w 0x5fa30cc4c101e2 0x1cca0bfc3670596 0x1df2165c22f0462 0x27f636b883987be) (w 0x1e3c0b3c5e102cd 0x2ac65d98aa6946f 0x28dc5588a371c9d 0x2ac68328ad0946f)) (q (w 0x28de3c78ddf146d 0x1e3c4aa90210119 0x2afe6e58bf8811b 0x2afe55f8f8520b9) (w 0x3d642214ad78f1e 0x2da676283db0492 0x38ec3ba827b2015 0x28dc56b8b690b6e)))) (q (q (q (w 0x34dc6d647758f1e 0x312256bc78f0e5e 0xc0c222892b061a 0x2bbc54a8ae71eb2) (w 0x3c0c36e895515a2 0x381c56b877d1306 0x2da47c287390b6e 0x1e3c55f87750f1e)) (q (w 0x1ce45d989de8607 0x357c31e85648eeb 0x16dc3c78ec507b6 0x2a5402987c28c7b) (w 0x18f47c28ad10eda 0x18f639c8bb312aa 0x1db65d98f851a41 0x27643ac8a690881))) (q (q (w 0x1db45b98ae107b6 0x24ac07d85dd0c7a 0x16dc5d98b2b12aa 0x1e3c21285f90e72) (w 0x1dd4181821f03a2 0xd243d683828607 0x9247ac84411faa 0x3b141a683db0f1e)) (q (w 0xd263af8f5f135a 0xd261a485b715c1 0x3be46af8b470869 0xe1c15883df04ee) (w 0x243c7811b188a 0x3947bf45dd86aa 0xa140778aa504a6 0x1fb440d813515b2))))) (q (q (q (q (w 0x19d406781e5202e 0x1446d58aa712de 0x2a7471585b71766 0x284c4a389f5123e) (w 0xd24181878f0bba 0x3b46d440e5935a 0x3942db8dab0bbb 0x9ec26a40e58692)) (q (w 0x16dc1f08217173e 0x1e3c0078ef90bba 0x19d67278aa68c7b 0x15c65f82e90511) (w 0x18f4072476d8472 0x3642072ca370692 0x1dd6553833d0bca 0x1fe6c885e500fd))) (q (q (w 0x1fc5d98e4f0ee9 0xd2431e80e5146e 0x393a072c303146e 0x410c3ba863d00fe) (w 0x2ecc0728303146e 0xc0c5d9867480ff 0x2dbc5cf82428607 0x1e3c3af8f5f07b6)) (q (w 0x10cc5cf80108487 0x46c75a83850bca 0x3d046e585dd06aa 0xc0c77c82430c7a) (w 0x39451b878f00fe 0x39628d872680ff 0x5be0d280b902dd 0x2e9a121c5e509b9)))) (q (q (q (w 0x5645a443038bca 0x444048f3b08a2 0x36944e24349801a 0x16dc13d8fa28867) (w 0x28dc3c78eff1a82 0x17da26ec07f043a 0x36b47e48d99022a 0x9ec310855f0a2a)) (q (w 0x87451b878f0c3a 0x1fc4d68e2d09ba 0x145439c84328a2b 0x1fc5d9812d011a) (w 0x122203fc5b709ba 0x3eda046c511001a 0x3b7c2af44338aa2 0x9ec2f0843316b2))) (q (q (w 0x1e3c2db8ecb0c3a 0x179472f44dd843a 0x59c6a08fb68a2b 0x1e3c10e84dd0606) (w 0x119434f86468607 0x48c08d845089bb 0x17de1e18b1e8abf 0x18f631186830ca5)) (q (w 0x15923bac3df1649 0x32723d6cccb0b6a 0x46c06147c383da 0x114c2ba498386aa) (w 0x14542198d42935b 0x14561da8cac8867 0x32b24ecc6830c85 0xd4c0e04a37876e)))))) (q (q (q (q (q (w 0x2afe29a8bf294d3 0x110a56bc30d17a5 0x2dc0934ae19a4a 0x3bc0628c1c963f) (w 0xd82595c13d027e 0x8c432b4b59876e 0x271423d8b69845a 0x2dce34a8e3096df)) (q (w 0x238a5d3c3411f55 0x8b432d4bc98dd2 0x1d0446f4bd38462 0x2ffe3a089e697f3) (w 0x2c0078d4911bd 0x17bc64884209847 0x2c00788df1c66 0x279c3a082bd0572))) (q (q (w 0x31263a288de988b 0x226a215c3b70855 0x14cc2b94c75863a 0x1a3c7e54c8188de) (w 0x1a0c7b78d149913 0x311662289369923 0x279a69bc6cf1b81 0x1cd44634d418e6a)) (q (w 0x8b40058d889a87 0x138426d4d498462 0x35ee0f187a489b7 0x3626118822b0c81) (w 0x45464a8d2b0af1 0x36461fc8c309a57 0x12226d5c52d15b9 0x1a5c5f04489893e)))) (q (q (q (w 0x2f2a6d7c2310456 0x17242ba483d907a 0x27126e5c46b0c06 0x163c7794ddf8e7e) (w 0x279a6fdc75d099a 0x369c4d74e2d8e7a 0xe941db85869b4f 0x397e7c78e489c63)) (q (w 0xc746308ee1085d 0x1e044f34e7d83ea 0x3ab63f18a528f03 0x13944f389d51376) (w 0x1e04724870b0632 0x3d8c0fa8c9f0a66 0x31143a588eb11ba 0x3c53e8679084a))) (q (q (w 0x39dc56e44e58016 0x26ec7a4859f0ec2 0x16040fa87a513aa 0xc4c18c88eb11ba) (w 0x1d2c47788651e4a 0x4fa18cc425188a 0x3147c68139124e 0xea44d7837518b6)) (q (w 0x8bc41888851e86 0x27544dd822b0016 0x1d861d28425188a 0x279a3c0c5d713cd) (w 0x11ac3738bd31792 0x1d842d084db207a 0x3c9418983190f02 0x160443287f510fa))))) (q (q (q (w 0x327c7b188ef11da 0x3c33c87a50e96 0x14cc4ea89bb0016 0xc662128c4503ea) (w 0x17ba26dcc751cbd 0x3c3a288df0242 0x174c4f345ef8016 0x176c2f789848ec3)) (q (w 0x1d8446988e313ce 0x226a2f7c00b001e 0x196c348846b1cfa 0x8b4005800f0caa) (w 0x1d862128c450462 0x3c32e869109b5 0x109462281f50016 0x1e0635b8b6889b7))) (q (q (w 0x17bc3b086e709b6 0xc644ef82b90e0e 0x1b9c3c189e689b7 0x35644f345ef8ec2) (w 0x22b458b85ef11c6 0x2c00784db0c12 0x109462281f50a66 0xfb218cc31913be)) (w 0xfb62c3837301d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,16712081639),(3,1135030266030686356),(6,119860593524871),(8,119860593524883),(9,85771705958428),(10,34155733401252737667211269),(11,812186592599971416576866459718),(14,279803768797938281253037219872),(16,128450877253388956818538501),(19,4828284216538656314201133279511278235626577952),(21,86441664369572614550798343),(31,1008912431551160473),(33,4361213296115820940517569412735001),(36,76473081297118850762317849),(38,10330415394599735599109),(51,905311496300560529),(52,9150490359409638965264),(59,8892371093253319286929),(60,9887945740058838016004),(63,139103321989303),(65,8597182655676917653666),(67,12214845561),(68,389327891109150983242244042177918917541894),(70,8486484173537817460935),(77,14647012062339038109700),(89,29319919527907518755242016),(94,711654512695975969),(96,76170665383797053623345307),(106,20771337599837721755763337266649415684),(107,19949194611137382822494212),(114,77380144848943670346965168),(129,19647332235236435579535368),(133,87421443301502),(148,279803768797938268057018507284),(152,99135754491495030974652441),(169,1589788262325731336),(170,2576145827361938038853907807453232),(171,126458199482454),(172,8043748802220925706402),(177,8080475631340185878675),(179,1153060607929049303),(180,905316444102901908),(182,4503234731599910820776388678795406),(183,4462669911486872350414054800662668),(185,1589840494832894014),(191,6247685326002871438342724295802900),(192,2271899778577775274351287710793772),(194,277332120402588641210264829996),(201,11806488233050628382752),(206,66800826099900788803485832),(207,52292129844540398049067155),(211,38387453479834795660148768),(215,14905446628855839596585),(216,8892375605650314944687),(217,1802309),(220,66498484090639526938181777),(221,62871189992352237745176712),(224,1085473625552068770),(240,1157493282008916032),(264,1013396238090027156),(274,13134644792564009181220),(275,1040449724912705683),(276,77380144848956866029813934),(283,89464348029149190027550728),(285,1603336997580382213),(286,1387164214124249093),(287,10773348923201055662084),(288,10773348927599370608644),(289,123709488226505),(293,98967590600869),(294,125355869667493),(295,125356406538405),(296,125356406571173),(299,2150190453584585897409895756611588),(300,2150098843603716459575852614696964),(302,89464348038143194538647559),(303,10847144912193109417990),(305,1080973868241920017),(313,1139536063473451095),(314,7181353014),(315,1035923583082487942),(317,1153045214430617760),(318,77380587588826833874542796),(319,89464348029139843910148101),(321,402926393913912797298917904147875902029832),(325,1135044011402985664),(338,9335083936124767641736),(339,1000352270494138392211066626080),(340,1603340298196131876),(341,548888),(342,14764515349),(343,76473265944715673285705885),(347,6752283043033209102486),(349,864795044384989340),(351,102266259734690),(353,96725429056282854917668884),(354,1711436584655921197),(357,2048163),(358,1878069770264682541),(363,12214526006),(367,515044718533180521813973803150),(371,4462387633651458326234293694832648),(374,981902380337037398),(376,1153060608667033757),(378,9445602263833748308143),(380,860289795288826018),(381,1040432130780553366),(382,824246703410585736),(384,279796513545776008663348224020),(385,1139534415212847257),(388,8302025738897511932049),(389,4464580457792821952520),(395,14610330271413866733609),(396,6014147528118420119614),(402,257520848090887012944982867976),(408,9298172442926567202940),(413,16712081637),(414,1117014767808471160),(419,77380587539282836839481501),(420,4564081967666118052877509807964262),(421,8855301951524279926928),(428,75566202645135322781237428),(445,257520848090832965900827885576),(447,9187550532427432140998),(454,8892371093253386739848),(455,1117012568180719693),(456,4464580457792821968916),(463,105015844151461),(464,15168135323),(465,4464440851152645595156),(468,14905446628856040898589),(470,14905446626656480772125),(472,110513066672275),(476,11806208965891655467037),(479,125358352957637),(482,74961592138858519690412062),(483,5030552625516973389041000359534712),(484,9150670547930928717944),(486,9445602249538486378641),(487,5192923329041194462796328870584482),(488,851279847053607069),(489,1139514621721690274),(490,1139514621251829917),(497,1031424932129906845),(499,9150553446643297149048),(501,7084410015749225414812),(502,5111642645317035668030510748426292),(504,14905446628856175190060),(507,115457101755155197461012511),(514,118210789040263),(515,2109610781212689651809977171755033),(517,108312969494662),(518,118210990366855),(519,869299739899117598),(520,136354877866039),(531,257515709381282286892631638024),(533,11806479192865823432752),(537,77380587521267341569818769),(538,130307430351045),(540,103366241026201),(549,139104932995303),(550,12101960436988187844616),(551,2150158273491089243907087965470759),(552,108312768168070),(553,109412279795846),(554,15234908294),(558,99515802632220),(559,1459221259950268420),(564,125358017413317),(568,5192923329040604099422627824926877),(569,12027736550504854511622),(577,999917328668999815),(579,963883583378350214),(580,8597218679525999714438),(581,1035945575865442438),(589,169334790389813),(597,8781690634858913194150),(602,1139547059999326328),(603,106115154485405),(604,8855446076609772716231),(606,257506036793989633953746812936),(607,1715930838636208196),(608,15053020595190753755202),(610,112710814679174),(612,122060220391577),(613,113810326306950),(615,720660063086321799),(616,120407396073606),(617,126035128889807458126962729),(618,119860593524899),(622,1062975419631083684),(623,125357748822169),(625,13429734148748914237484),(626,74959414963635127251902527),(627,31133418915280303409061913),(635,9335178533710866424028),(636,131957302001805),(637,9335083938325132976273),(638,120959433875613),(640,15302459540),(641,99517748977725),(643,125357748822163),(644,38388006873149807557795872),(645,9150584977888203759736),(646,19949194611138482535448580),(650,4685909879623765975069),(661,1387190607235522613),(667,111225787599526599590420497),(669,9445872508951535780027),(673,9445818456959444811983),(678,62870046294216368882516103),(687,968382234062241943),(697,29319919505397767626555414),(718,9482761497890326970464),(725,7647018130937722546051923184918536),(726,9445746396066401747101),(729,1139540462795194525),(733,9335169517714511872120),(738,29319919473864323226796049),(744,119687567288493311217205314),(748,12986944721041146249247),(750,9335065910179708207250),(751,13154820243),(760,123160269340830),(762,123157516910679),(763,1387177408263856153),(765,2576123542324171682469133957726216),(766,8412562074958963245224),(768,7932955736241568268447),(780,2150158270771006118226982751887364),(781,279807698175895012607363776544),(783,9445818456959444590737),(786,15436906723),(788,8620303887436636415292257262182408),(790,13134568225872583925796),(791,109963310866579),(793,107599010140684363212816420),(798,1121527164602982598),(806,1000352269977598010409617891360),(820,1035937873914699881),(826,16644751446),(836,1589788262325731348),(852,5030607103040759198264794079887496),(854,9150634525732254580777),(858,180758892994059742028555821076),(859,131957435981998),(860,279803768724151286813908172808),(861,37783101282017120721797168),(865,2398355975300804935697),(866,53198639737299335484866695),(868,13429734148748914294828),(869,1265564827913945120),(870,307042076661112988414421516332),(880,30527775260712291088408584),(881,623994323909329235073576566948),(882,122060220211335),(889,38388006895682649101434911),(890,13577884560991651110985),(891,13503584176538181550126),(896,131957436235950),(897,131957436039342),(898,131407076245678),(903,11843318662559812943920),(913,16980385813),(938,123709487833235),(941,124259512311991),(942,138555311210682),(946,1711436585125765173),(949,14020088505352482988085),(950,732891939054826197901163962393),(951,1040455223679312073),(954,9334921801041160978591),(959,29319919473846178935898120),(960,8855513643250378719395),(978,4464580475937247166496),(979,32644834507252272699064356),(980,402911604467305548626650698080924291088388),(981,1787965337157812228),(982,1031448024357388493),(983,1751958533056086060),(984,118210788319255),(985,1823994134176776196),(986,6936696433977169379421),(987,1842008532686258180),(988,815236205016940691),(989,229252201357332),(990,1769972931565568044),(991,3514653),(992,3547445),(993,4612122919271846354961),(994,72845455265533977341075596),(996,981897982156251301),(997,16912449591),(998,4685968444011913281567),(999,99135754568059523376398344),(1000,126456052047926),(1001,3318031),(1002,3481873),(1003,3547409),(1004,58491711386937065727840588273484505108),(1005,16980582641),(1006,4612172442925433061408),(1007,38388006945207401125765145),(1008,3350805),(1009,122408425186410819356295234),(1010,119688342092277903713206338),(1011,119860593524862),(1012,1153060608666992819),(1015,3449113),(1017,3514649),(1018,3547417),(1019,14428987415),(1020,3416349),(1021,27807507699133690547486740),(1022,84122639777844),(1023,3547421),(1024,3383583),(1025,3547423),(1026,111225787599528250737033264),(1027,3252517),(1028,1080983771162443888),(1029,3350821),(1030,3186983),(1032,402913099930024543022337191212044221743110),(1033,981897982156210240),(1034,67103020796430335752716433),(1035,6383334645262242160775),(1036,2548009),(1038,3449129),(1039,3481897),(1041,3547433),(1042,140754200436967),(1043,14499618272979467206722),(1044,1783483730447679532),(1045,307041169708493860410606764060),(1046,8117414157133750182035),(1047,1842030525603495980),(1048,14942340130748496445506),(1050,152458630924802334858062705820768063848457),(1051,100617462005910),(1052,9445872506202152771757),(1053,194067829268500),(1054,1391681010844213277),(1057,238047824478228),(1058,8191075032088595030158),(1059,968361341193699454),(1060,1337586683192983560),(1061,126458199531606),(1062,69520835587228885514117270),(1063,487779811128841541318787465224),(1064,13614134027244725207072),(1065,16712081601),(1066,16107044919),(1067,37782916774043986845630496),(1068,812155769086806984037234974745),(1074,3547457),(1075,127008022642823),(1077,127008022716551),(1078,3252549),(1079,3318085),(1081,3318087),(1084,1035941177416278159),(1085,3481929),(1086,3514697),(1088,3187055),(1089,118211393167519),(1090,14610298737421724516418),(1091,12214657078),(1092,15436529718),(1093,3318109),(1094,8560226109437932347527),(1095,15436070967),(1096,138555311235258),(1097,1139543210634780829),(1098,34155881083301065054822429),(1099,1884215),(1100,257515709381291294091886379016),(1101,92368775725096),(1102,126456723136576),(1103,126454441435166),(1104,517249969057446105599272303691146228449284),(1105,125354124558436),(1107,109960961769544),(1108,881519697280694527320983674912),(1109,105562915258432),(1114,3514721),(1115,138548264091772),(1117,3416421),(1118,3449189),(1119,3481957),(1122,15436333086),(1123,9798991998),(1125,815249400767201437),(1126,29319661219429147404869652),(1127,131951194325104),(1129,117657543163990),(1130,584376917884796147473245946020),(1131,8486470657788112715910),(1134,3481969),(1135,100065357119542),(1137,126453636186214),(1139,16980582593),(1140,1715930838636208164),(1144,83572682702872),(1145,123155101302880),(1146,229256563753020),(1147,2531609),(1152,16711950529),(1153,98965845491764),(1154,309519165702428374188352077853),(1155,14130642861308592652320),(1159,107599010140683813456879657),(1160,968374537145360519),(1162,1139547607002775604),(1165,905316444572688534),(1166,127008962584740),(1169,67405252188283597323616392),(1178,64987326793604341576122505),(1184,117660630065216),(1185,1040435979809554582),(1191,111225787599531549271654441),(1192,20856405592772658254225414),(1198,77680605177702377904586888),(1199,1121527164670107874),(1205,1035946125218201747),(1211,8892199942172083364002),(1212,100615985537171),(1217,968374535534575763),(1223,1031424932129874068),(1224,86871217586206),(1230,633898146196650609570183643295),(1231,871608923411475771952847912968),(1236,77379812613877415105822880),(1237,512564606734553706001419346056),(1238,999917325649068166),(1240,140754200436905),(1241,1711436585125814325),(1242,616563056637840618469367021703),(1244,15347983837391013412896),(1246,1387164214124421140),(1247,31434285157986374970015752),(1249,136905372475561),(1251,99135754491495030840434713),(1253,9150490364358582796328),(1254,1139536614974398628),(1255,118210788761747),(1257,11806208975238309601309),(1259,1387164214594281513),(1260,9187519006130528878756),(1262,8781695141208258961583),(1264,8215069157966257656968425051930630),(1266,6004187514351650867525729707696164),(1271,66525352976425),(1272,1134992872366907445),(1275,77380587498735597725696160),(1278,9445872508950931841197),(1279,123709488029855),(1286,131957436039345),(1287,896305396423237766),(1294,12987070831177568067609),(1300,1491011),(1301,1026921332502495385),(1307,4686035998006323879967),(1308,8892375605650516467910),(1314,1026920232789541012),(1321,14905541226988472623148),(1327,1878056573977665577),(1328,7121298999746992775313),(1329,1117012568181407864),(1330,16979828883),(1331,1878060425221546020),(1332,8892199938873414262946),(1333,887309742778818711),(1335,10330568530181138620424),(1336,7932964725840985636894),(1337,4612194980714644938793),(1338,1080990367828746281),(1339,1040457421293019305),(1340,1585320401457225760),(1342,136349240836216),(1344,1212485),(1346,12987016787982040137801),(1352,106113409425558),(1357,212945636025492529259076435972),(1361,11806353092076256960529),(1368,16644882552),(1369,9335183041156771029112),(1375,257520848090801439051752808456),(1376,168797668190788820784223236571619326476292),(1382,6004321182859828938078344638955526),(1387,15348488268590047101008),(1388,89464680084040120937947153),(1390,262470492037476332793191841836),(1392,77378373754328316653076637),(1394,1657456611449176144),(1401,11806208974138932191261),(1402,626473226892776309469433274421),(1403,2892057),(1404,29319919527889374464344072),(1405,104465887043734),(1406,3023205),(1407,10330361346455935025169),(1408,7932924198398115102855),(1409,109414561628311),(1410,23690420328),(1411,3416445),(1412,3121505),(1413,9150580475938179620984),(1414,4612172460519766851616),(1415,4612140935322375135264),(1416,8781695141205171814550),(1417,4612172460519766360093),(1418,8892344063958369771673),(1419,3383679),(1420,84122773667870),(1421,1013428127551529110),(1422,3121521),(1423,7895918115861831000198),(1424,1157562001754161216),(1425,57430876234641815261855886),(1426,869299742987010207),(1427,869282149525799048),(1428,14765432985),(1429,84631559696593965801480200),(1430,3121473),(1431,1157562001888608320),(1432,905316444572688532),(1433,70126220757662197359984774),(1434,38387453493361538668937248),(1435,1157494381789249600),(1436,9335137994716479037636),(1437,12986944728737324933137),(1438,1445708813008764960),(1439,30527775301255134706008105),(1440,15827743316089871400992),(1441,15348127970173423058976),(1442,15975119076206586167301),(1443,127008023060630),(1444,8892371098750475092164),(1445,14765629641),(1446,999917328266420359),(1447,140754200436937),(1448,5192923328738667914020240177209492),(1449,84122639171612),(1450,100617461989533),(1451,112713432014996),(1452,1387177409069359124),(1453,500954135271504611083693451522241779335200),(1454,2039913),(1455,819739254820618292),(1456,16711753897),(1457,9445872508951536042172),(1458,277330607695589446404731625488),(1459,12987079838376689066064),(1460,127558852591779),(1461,12617949331),(1462,896315842521899142),(1463,1044962120633180246),(1464,968384434159239314),(1465,75264524633102766765932712),(1466,869295344739147911),(1467,104465886789779),(1468,131407076188334),(1469,38385793119739175386734612),(1470,77380587498732848208527522),(1471,16979828884),(1472,103366375415956),(1473,9298064320797154025596),(1474,1044947826982305928),(1475,136905372737737),(1476,3416373),(1477,139104932995241),(1478,22065110055969149971275796),(1479,118210990170247),(1480,120959433678995),(1481,112713432014995),(1482,8560329705973257527431),(1483,711652310518341665),(1484,136905372541121),(1485,30527775292244086824968224),(1486,84628017435285879810891796),(1487,1153060606586691772),(1488,515044718053547161499015979150),(1489,1013428126947205270),(1490,9445872500154973159629),(1491,1085495066498506915),(1492,17614238560735380151456110419145769004),(1493,11806488200064943775769),(1494,10939973686),(1495,84122773995574),(1496,16711983273),(1497,16980582625),(1498,209460992057364),(1499,563000534983155732),(1500,563000534513197076),(1501,563003283292266516),(1502,563003283292266521),(1503,12986944727637813633041),(1504,563003283292323869),(1505,4612100382582011887636),(1506,19647258416743740181053460),(1507,279804976653788186213557207060),(1509,1711436584387518493),(1510,176475643224084),(1511,7416311777694326096017),(1512,905311496300576913),(1513,130857387475107),(1514,4612100385331395133472),(1515,3245564391574844022756722897920036),(1516,206716307120201),(1517,8855473082259450224692),(1518,122060220710935),(1519,2398346974700163563540),(1520,1044961022799585444),(1521,124259512311986),(1522,10201260056),(1523,981897982155882520),(1524,1605725),(1525,11806488217657465503775),(1526,3449161),(1527,2892105),(1528,9445872513900143747292),(1529,257520848090832965900962103304),(1530,9445746396615218036881),(1531,118210789040287),(1532,100065357119615),(1533,76171182117838041390874820),(1534,76171182140357687318487176),(1535,1335351),(1536,279807093712985176152765308945),(1537,9335137974922383736992),(1538,117657945759768),(1539,1932097572764778528),(1540,4612172460519766851664),(1541,194072191664188),(1542,4612122918174146920480),(1543,3837377668280903565332),(1544,100617461989524),(1545,1139531116677685405),(1546,9335097462319832735945),(1547,11806488200064608370720),(1548,99517748191253),(1549,13134545706772720951337),(1550,824258248282652820),(1551,1049450876786745509),(1552,89464348029142593159110694),(1553,118208439984182),(1554,61151911480016112704235382378603331625),(1555,139103053660188),(1556,37782916796576829731733536),(1557,13134536684180303421481),(1558,8892344059559316570269),(1559,3578961118363849621533),(1560,2398355985748044546068),(1561,12987016787981905764384),(1562,4612122919274463854624),(1563,176480005750844),(1564,968374535937269908),(1565,12214845527),(1566,16107044951),(1567,131953610186864),(1568,89766911538974567040581640),(1569,279803768023161519357078847496),(1570,12886237208),(1571,9445602257235269116061),(1572,100065357119591),(1573,1000352270494138392211066683424),(1574,1035941177416278153),(1575,4503148070054836992469201363058833),(1576,10330613552982870114321),(1577,99516138307731),(1578,123709487833241),(1579,1711436584052170821),(1580,100059920719903),(1581,103366375415972),(1582,2292162368747832821461460438949908),(1583,99136086609449551411879944),(1584,99136086609449551411879961),(1585,66497856896837421320347788),(1586,1044962122310688903),(1587,1031427681043259565),(1588,1013429776953188487),(1589,99136086640987943144570948),(1590,14056855885013754445856),(1591,869298644079460514),(1592,109963377631304),(1593,309519165813126863475016474677),(1595,1117010915759415416),(1596,13023869734385554604100),(1597,1157562001888608368),(1598,9298185895992430764099),(1599,106690655276233193636855816),(1600,279805582297442755326731616278),(1601,99517749108884),(1602,16712081577),(1603,77380587633858430155210914),(1604,75264487748621818937065638),(1605,900799097895395409),(1606,279803768023161519357078741012),(1607,29319845686869884097691656),(1608,75264487748623469882228902),(1609,864776896871931929),(1610,122060220588185),(1611,1116979029250982008),(1612,37783101241484723941089312),(1613,1585389670891225120),(1614,4612122919271846379549),(1615,4464621025928227135520),(1616,19647258394216945212899348),(1617,154484940767252),(1618,8523413689382341042342),(1619,8523251546600273862791),(1620,10603913246),(1621,14020390286112150356075),(1622,4685909879624235917343),(1623,761877),(1624,59847953106111429574983815),(1625,117660630114368),(1626,14362329143),(1627,1445673074249875464),(1628,19647258394216945212899336),(1629,10330505466592283009046),(1630,10330415389651463372805),(1631,89464237222577360865640456),(1632,89464347903048400192700433),(1633,7046949003121733664788),(1634,5571186955377132642324),(1635,138552827412535),(1636,72845455256526777146785932),(1637,125908712800453),(1638,16912449657),(1639,169335864131637),(1640,89464237222577360865640473),(1641,963862685744357416),(1642,137454121574547),(1643,13422485576),(1644,14362673192),(1645,633901773564576422044139577501),(1646,12080308276),(1647,14362771508),(1648,16912449623),(1649,4686035998005518393373),(1650,12080046132),(1651,36573843402994766265679897),(1652,235299515310100),(1653,1387177408666705956),(1654,10330415389101976133654),(1655,1711436585461653596),(1656,29961965646353279914391515904291907012083186728964),(1657,1711436585461260333),(1658,11806208974137992675345),(1659,69218419633349396719222920),(1660,4612172460519766753309),(1661,8302025743298779676831),(1662,11806479192864883712025),(1663,855784546461016217),(1664,209460522156052),(1665,89466672332417674561003545),(1666,89464679944432381115809817),(1667,9298023809294114586780),(1668,77378373754332164943773841),(1669,14610298723676822274079),(1670,99136086640974748803276808),(1671,136905372795105),(1672,136905372786913),(1673,105565935476894),(1674,1121523316177813670),(1675,123709488226502),(1676,1121524411662123108),(1677,118210789040275),(1678,1117010917370028152),(1679,10330856742414945779720),(1680,16644882519),(1681,118210789040281),(1682,869298643609600157),(1683,911196409776446566238245363753),(1684,16711983305),(1685,8486470657789723353222),(1686,109413689344135),(1687,1035946125218201734),(1688,9445602263832338882705),(1689,15532626910815719833636),(1690,16711999689),(1691,1139543212379906212),(1692,8486470648443539095705),(1693,91819959591047),(1694,77378373722804218773110941),(1695,99517749035161),(1696,1335417),(1697,9798991993),(1698,77380144655277888233537695),(1699,9445746393866908729503),(1700,1044962121505898659),(1701,9445818456958974943392),(1702,1711436585461653564),(1703,1071983720074371111),(1704,8597223188072356003990),(1705,720663361822457991),(1706,16711999717),(1707,87421443252359),(1708,14093884491596093440062),(1709,1040435979809603759),(1710,77378373745326065200660625),(1711,1153060608667295932),(1712,279807698175895011507852148768),(1713,13154820249),(1714,125359091187912),(1715,477901681540687221003109269662),(1716,124807187701924),(1717,12101951378660031799304),(1718,99136086640974748669124625),(1719,124806717800596),(1720,1589830049069834276),(1721,1085494519158849702),(1722,72846082535909922618753184),(1723,968361891083649159),(1724,1040432131183132807),(1725,36573843402994766265679903),(1726,126458870620256),(1727,7895855044022208176169),(1728,89464680079540369936924708),(1729,1049447026616762533),(1730,87971199090823),(1731,9298023808193663434908),(1732,129757943210147),(1733,100617462079638),(1734,1026930674659958889),(1735,9482639886408683274376),(1736,19647258425753687946420244),(1737,37783101282017120587423776),(1738,9482639885309171630216),(1739,100617260679231),(1740,9445602261084432236694),(1741,864791745917010068),(1742,8892375604550803300525),(1743,6494006103054195196039),(1744,77379554359460933129224351),(1745,104465887043719),(1746,118209782243481),(1747,10939998260),(1748,16980385940),(1749,17614238560735380225243086713983975468),(1750,1139516821281816738),(1751,132506520723619),(1752,2031703),(1753,9297978754048064987190),(1754,12986944728737324982289),(1755,1080973869852729385),(1756,6247616059698279057990599152410644),(1757,7896021713497137275014),(1758,125355601207437),(1759,810733703222796349),(1760,1085497268072390820),(1761,1878069771674361916),(1762,824251101054427176),(1763,824257698124193844),(1764,1153060608666992797),(1765,12987476155143897612359),(1766,309519165702428384634584989728),(1767,14765162565),(1768,106389641527147772022104089),(1769,140754200436965),(1770,136354877923448),(1771,118207768879230),(1772,16643981367),(1773,99136086640987943144554504),(1774,257520848017045989605989679112),(1775,14362632319),(1776,139104932995301),(1777,869296994543485073),(1778,8486358058452854882472),(1779,8412580093755452072094),(1780,8276094662233603991441753449431069),(1781,1139540462862303411),(1782,626470203840285498541820240044),(1783,999917328065290393),(1784,10330361346456203501573),(1785,12986944727639021322271),(1786,7010587004609248796712),(1787,8762315419703491873508791253598240),(1788,11806425149670160670752),(1789,9298289543114351247546),(1790,990901331576504454),(1791,3023129),(1792,7932901679850289528979),(1793,136905171460325),(1794,9150454357554480742416),(1795,15369732297),(1796,9298167939326604247193),(1797,1139537159830421532),(1798,13134590746619634556964),(1799,137454457495730),(1800,869295345343127702),(1801,968380035039117471),(1802,4612194980714980483113),(1803,12986944727638283100185),(1804,887312492832915590),(1805,15101173961),(1806,1117018059497611305),(1807,12987079838376621506589),(1808,12986944727638752878617),(1809,1013416029299310728),(1810,125356540420196),(1811,10330568516987066195975),(1812,13909313446075121041416),(1813,8412679160296561352741),(1814,1335399),(1815,15436529790),(1816,89618586804285),(1817,12752183459),(1818,125356205211813),(1819,8782540869556344792471200375939080),(1820,869282149525799060),(1821,1153060609606557853),(1822,12214804534),(1823,1491065),(1824,1139516820879220884),(1825,14765432989),(1826,16980025501),(1827,10469974044),(1829,15369576596),(1830,1008926177124515936),(1831,14362288214),(1832,7674777890300112208007),(1833,117658348167263),(1834,16980222153),(1835,1139548160517439645),(1836,65803925514002631188525785215066701853),(1837,9150589481488032718968),(1838,76473708644070288323240056),(1839,2292184663456931848695686485114912),(1840,13134550210372281212969),(1841,12885893184),(1842,2924853),(1843,53199119357155448965939336),(1844,2292152471877090215695431558701077),(1845,14430101654),(1846,16644751480),(1847,7121289989798958989471),(1848,140754200355017),(1849,1679508),(1850,10604191774),(1852,564563528550763975474693677192),(1853,5679758047641222033877368202919940),(1855,196266852524068),(1856,968374535333232766),(1857,11363433064927097757716),(1858,136904768757953),(1859,136351656697976),(1860,1080989268317118505),(1861,16712081633),(1862,10330505479785952755729),(1863,138553901154425),(1864,16644489336),(1865,1802261),(1866,127008492937417),(1867,68916889186249586876088477),(1868,140754200355045),(1869,123708817047700),(1870,15100780692),(1871,14899929223),(1872,999917328669073543),(1873,11806353092075787255839),(1874,1040453574142976135),(1875,9335137996365948010660),(1876,999917328065290399),(1877,14429773959),(1878,2576128492272046993798201755557932),(1879,2109610787560103656660682154442777),(1880,1139543212782321861),(1881,10330505461644010897425),(1882,122060220588179),(1883,1387144422915022873),(1884,1459210814321369092),(1885,16979828889),(1886,1884281),(1887,12986944728738600050713),(1888,8560329692229227577479),(1889,16644751542),(1890,1139516820879220900),(1891,1013428127148531847),(1892,15033376864),(1894,76473450484245892672528553),(1895,968373436022988947),(1896,123159664599136),(1897,8302025739450421870751),(1899,14765662413),(1900,15034138720),(1901,8560329705974398263431),(1902,16711999657),(1903,1712333),(1905,111225344864159681416273961),(1906,139104932995273),(1907,14765236377),(1908,1085493418707771593),(1909,11806353092076257116189),(1910,64987400661665223802036359),(1911,125907571515539),(1912,169334790332452),(1913,1035949974515990728),(1914,124257633263794),(1915,89464348029142593159110664),(1916,16980385988),(1917,87971199082632),(1918,905311496300576903),(1919,905324141154082951),(1920,9297848146915528507446),(1922,1085497268072390852),(1923,11400326545377130127382),(1924,1008928926910234782),(1925,9445746396615688069265),(1926,1040432131183288470),(1927,968374535467376775),(1928,1008928925903593630),(1929,1026941675011375252),(1930,118207768846472),(1931,968374535937269896),(1932,896305396691673222),(1933,100617461989529),(1934,11806488200064138469401),(1935,15089914069593136472110),(1936,76473118411324069168709800),(1937,1134994527540666492),(1938,11806353092076257017881),(1939,869299194304921649),(1940,999917328065093785),(1941,89464347903039054343864345),(1943,1000352270494106844473351020576),(1944,855784545655709831),(1945,111225344855152482161532969),(1946,37783101282034715055587360),(1947,139098154057756),(1948,1013429776953188478),(1949,1035947774888738918),(1950,29319919473846178935914504),(1951,981897982156111924),(1953,14905446628856040955950),(1954,12148039828),(1955,761196308224704657),(1957,10330568523584068886553),(1958,626464157218677831915835392145),(1960,860288145685758111),(1961,136904700837928),(1962,6678405983748827086872),(1963,1013398437112283152),(1964,869299743725289634),(1965,1040432131384615062),(1966,810730956054904884),(1968,1008906932516479072),(1969,36574175444402937182822425),(1970,77380587593311188155621533),(1971,1013410532143866004),(1972,100616253898804),(1973,1116993323573371000),(1974,616563963369094323334083297414),(1976,1139532215585505332),(1977,9187491959239097901180),(1978,824258248483979412),(1979,136905372737705),(1980,1116980129031184504),(1981,8892375605650314879142),(1982,9150598493085333971064),(1983,77380587593326033643094178),(1984,871584748436961944105837625376),(1985,9335137994716478873769),(1986,1139537711398584407),(1987,761192459665481854),(1988,9297920205609078169724),(1992,1085493418036633764),(1993,10330505457795518857223),(1994,70126184003803232857030790),(1995,67128589932964404224782479367636090912),(1996,896316943107375250),(1997,12987016787981905371153),(1998,2150098845719631791801134055735300),(1999,6752310067929776644246),(2000,9445818456959310471328),(2002,824256599484997779),(2003,15436529751),(2004,140754200338601),(2006,4888635188480499354405059534512278),(2007,1116958684795887703),(2008,626470506403660189539518193826),(2009,1139547610358268000),(2010,279807698323500492044639010848),(2012,8523265057398753345686),(2013,1387212595857367081),(2014,128452537793668148296753200),(2015,10330613552982870097937),(2016,633894820470041541673359917224),(2017,238048294379540),(2018,140754200338633),(2019,9150666049822886010953),(2021,8855482117502895767718),(2022,240188780329932567419241570324),(2023,7121267469051774681250),(2024,981897982156275784),(2025,18135842811238431282331656),(2026,633901773564567400001813487778),(2027,9445872513898667016349),(2028,8892407130847169839230),(2029,67102725648525156399890567),(2030,8194407950801318875095517702299680),(2031,11400574282943886073892),(2032,8264843959344669401113),(2033,16980336836),(2034,626473528865958842727098843298),(2035,549700692145365843807275499662),(2037,9150485859658302169097),(2038,911162256478245234053829091376),(2039,126453636186199),(2040,1004404982089474194),(2041,128452537784660947901095977),(2042,2398355985748044677140),(2043,9335137974922786513058),(2044,11400596803690936705060),(2045,136900540088392),(2046,10330505479785952739345),(2047,1121524408776425544),(2048,1130507972356915350),(2049,10330469431197724491796),(2050,1337624618223345684),(2051,702645111263600673),(2052,2292169806059954773563903186337800),(2054,495223773892404596404162060329),(2055,100615985487998),(2056,124809201172684),(2057,1153060608063275196),(2058,19647000085756718019190792),(2060,1265567024185417748),(2061,30527332484806378459922440),(2062,30528070408617470642561044),(2063,1139532216391024766),(2065,1607818055877165076),(2066,77380144848951916751347888),(2067,810733705035440277),(2068,65803925462006429270946719217689837600),(2069,8486204919017993150497),(2070,12987016787980898795549),(2071,12986944719391476154397),(2072,11806488200064071442464),(2073,824258248484053145),(2074,13422764104),(2075,711654511488016417),(2076,1387164214124322821),(2077,126454441107486),(2079,15089733919008555704326),(2080,126454038781976),(2082,1080973870188404841),(2083,8855337975369738035254),(2084,15435874391),(2085,2150098845719558013830938960642052),(2086,1044949476249731207),(2087,81922072412184),(2088,109963377303624),(2089,10201391128),(2090,1157564208629350464),(2091,11275132968),(2092,12885745728),(2093,2292152471877090238220027570757657),(2094,1884247),(2095,15033229408),(2096,15436873824),(2097,126457259679816),(2098,16643981415),(2099,21103644591356310488466182758950354988),(2100,13422616648),(2101,16644489303),(2103,30528955906382802373124125),(2104,9798991959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae4118878112bd 0xfec0138df689b7 0xc74000890313ce 0x1a44341889b1146) (w 0x3c38384db0cba 0x31140fa89d50016 0x9e2b789d1084a 0x100446f86011309)) (q (w 0x2c117800f07f6 0x9a26dc3ef045a 0x9e18c84e50a66 0x5405880ff01ad) (w 0x4f4619817b1cd2 0x1fc44598431027e 0x15c18e862910c2 0x1974341889b1146))) (q (q (w 0x9c4e28d491eda 0x8b4005800f13a2 0x7d424689bb0462 0xc642728425188a) (w 0x136c4f340158e86 0x2c007801511a6 0x318444d40158632 0x19545e9869108d6)) (q (w 0x1e0c6ac86e713a2 0x22b44588b1717da 0x308c47881dd0c12 0xfbc2998231045a) (w 0x10644c889e70bb6 0x277c00a89b71c66 0x3c00588df1a82 0x29ca00ac9e71bbe)))) (q (q (q (w 0x35ac2b540278786 0x238a058c0c50266 0x1cf447141339c5a 0x139639d8a7c8633) (w 0x1d7222ec45d06e9 0xaf477982cb099a 0x565ff80148b0f 0x8b47168c8913a1)) (q (w 0x1f322f7c2b90462 0x350453e47618dd2 0x22b6005800f0f03 0x238a493c23914cd) (w 0x2e2411e495f8e6e 0x7d418e84bc847b 0x27042f788ac930b 0x272200ac707002a))) (q (q (w 0x15b22f7c0151202 0x17843ae48ad8b72 0x161e16582bd0b0e 0x8c411687071f95) (w 0x13ac30e49bb8572 0xe941de845c93ab 0x3c455822b045e 0x279c26d86bb0016)) (q (w 0x22ac18e8e15135e 0x1176005800f0bde 0x1aee5cf81950c41 0x226c22e8bb313c5) (w 0x324445189bb0d22 0x8c415c80151392 0x2c0078707045a 0x353458e894e88bb))))) (q (q (q (q (w 0x1a4444d8e31063a 0x1e1c35b89e316d2 0x544e482b90e0e 0x2c00785ef1156) (w 0x324445187510dce 0x1c1c11682310572 0xfb200ac00b001e 0xaf4115822f0566)) (q (w 0x226c4f18e15135e 0x1a3c34888a304e6 0x271400a86550d06 0x22ac118822d08ba) (w 0x4cc2f7800b001e 0x187200ac00b001e 0x8c62f081338b52 0x10c2159c73914f9))) (q (q (w 0x2bfa1f6c32103e2 0x16e4721445d83e2 0x48420c838a8bdf 0x2c00a87809377) (w 0x4846274015801e 0x27160878ba28f03 0x2fe257fc0151359 0x2f9c58ec579022a)) (q (w 0x179c463899103b6 0x132c22984d115fe 0x15e257fc015098a 0x2f9c58c801508a6) (w 0x2bfc72681f503c6 0x5426284cb09a2 0x17cc4d64aff8ade 0x229c7448d029633)))) (q (q (q (w 0x20741bf863d0cb6 0x69c42f88e30dce 0x1c1c18e842f0e7a 0xdfe00a845308aa) (w 0x226c18c86911665 0x10042ba85c906fe 0x2bfc00a84531322 0x542298bf7118e)) (q (w 0x29f218cc8c717f2 0xc6618c837f9a86 0x2f9c46384531639 0x134426584c50632) (w 0x48458c4319802a 0x17e400a84cb09a2 0x18f600a84530af2 0x204c31e89011c99))) (q (q (w 0x131426884cb0632 0x29f218ccbf9002a 0x231c18c863d8e6a 0xc6483882ec8633) (w 0x5426884c50996 0x2bfe2dc85649027 0x2c6611c8d0119dd 0x1aba58ec73d118d)) (q (w 0x2cce32d865304d2 0x3a7a5cfc5e51d3d 0x164c0084ba38bc2 0x2f2631184810e66) (w 0x254609e8951027d 0x3c2a5e9c3a118a5 0x231a5f3c7970ab6 0x260474f856701c2)))))) (q (q (q (q (q (w 0x234a5fcc5970b46 0xdc25ffc1070222 0x38545754c2381d2 0x313e24686a11ffe) (w 0x2b5463ac7431555 0x16d43f3847708ea 0x2cb46fc4c898b52 0x32461de81e70ed2)) (q (w 0x2e64693821900cd 0x39cc60f856880cf 0x33d260fc3771733 0x77c2184cf583ee) (w 0x15443f34d038636 0x1d0c56a45518a8a 0x1cbc3b883709a4f 0x91c5b084de8ee3))) (q (q (w 0xe42f885229ab3 0x1c040a48dd70216 0x126425185af001a 0x38647398d350942) (w 0xf9416e84df0ef6 0x358c6c1863b0562 0x1d443b887850ea6 0x19a1f2cbb31ab2)) (q (w 0x2b2435f863315fa 0x18ec5758abb0f3e 0x1974350861708ae 0x1d4c5948d63183e) (w 0xf9457882330872 0x1d4a033c751140e 0xb646b183e59b06 0x28943fe8d5900ce)))) (q (q (q (w 0x1d4c353850080cf 0x29044888c748873 0x231c76e8ad50e8a 0x91c21c80e306d6) (w 0x279c80782b68873 0x2bbc21c8a24856f 0xdb41f285688873 0xe1a1f2caef05b2)) (q (w 0x21241444499a01e 0x14b42cf860a8be3 0x212602b8f3c8ee3 0x8a2488c4811471) (w 0x8a615882d105ba 0x4a251cc00315a9 0x2bac0628e9f0b92 0x1a5460f8fff118e))) (q (q (w 0x43a986271a52 0x296a63acb6b1556 0x14cc4c288cd081e 0x35c47104d5980ae) (w 0x2cdc20786bf0b46 0x94c6994d6b94b6 0x344c792849910be 0x17f46b58425063a)) (q (w 0x356454c8fff0d36 0x2bbc520834d140e 0x29a699c3ef0cba 0x126449780350076) (w 0x296c8068dbd0d86 0x1a5438e871f0d42 0x34cc57588531472 0x3ac6d1898107de))))) (q (q (q (q (w 0x1d4c1b888c7018a 0x1d1c520834d0ea2 0x281c4ac823318ea 0x19c21c83e516d6) (w 0x39e201dcaef144a 0x392c6f184a10946 0x1d4c1a78c1f0ad2 0x260449780eb06e2)) (q (w 0x7d40f481f314b6 0x25644f3803b03a2 0x2894033843907ca 0x18ec6de403b95de) (w 0x16e4075856d0352 0x240452d81e71302 0x154476940a783a2 0x68c6de815f1996))) (q (q (w 0x16e4075856d0352 0x7c44c089a7125e 0x57e0e881e703b6 0x29c0af8e8514b5) (w 0x57e12d87a6814f 0x2b520d1c0570be1 0x3ffc69a86bf02be 0x197408081a31532)) (q (w 0x344c34d85fc82bf 0x94c02b84991532 0x217c40e82810512 0x231c6d183ef085e) (w 0x197452d8a07069a 0x386c2f087e68347 0x20e4f382430106 0x207c1de88611bf1)))) (q (q (q (w 0x15c07582891302 0x2aac0418a99183e 0xc740d18a4102be 0x2bc43a8879115d6) (w 0x296c5038b6b1766 0x240405382330cba 0xf9401d8abb0ea6 0x289403389590872)) (q (w 0xedc4df403b95de 0x2bac578831d0cfa 0x1e543c8878714b6 0x18ec127406780ae) (w 0x29e0f390148107 0x281c11980670ea1 0x57e703824e80cf 0x32242538465049d))) (q (q (w 0x16a479c8a07189e 0x2a640af85b715e2 0x19e1ad895900ce 0x19c0afc90114b5) (w 0x68e1e18bc280cf 0x1a6c1274281819e 0x1f9a1f2c35b0ea6 0x17042bc85770a32)) (q (w 0x4f44c080ef0b62 0x317a21cc1f5014e 0x2bac29984999b96 0x22bc21c8a5b10a6) (w 0x15c2cb87ed10ee 0x1d4c7788b988943 0x23d231dcaef0466 0x26042e18af1076e))))))) (q (q (q (q (q (q (w 0x2e2431d46c3814e 0x281c11984a10c77 0x2aec4ac83e51532 0x1b0a250caef00ce) (w 0xf9431d46c38b2e 0x1164564463b95de 0x172c56a844f1aaa 0x376c301846f05d2)) (q (w 0x14cc62f82850512 0x214c3a98aeb0cba 0x182a174c37915c6 0x32407f87ab2052) (w 0x7d409f813d197a 0x21dc45782e914b6 0x2aac31d87ed1036 0x8cc5418ae30942))) (q (q (w 0x2a6450380570b2e 0x19c55d895907ca 0x40455540ff95de 0x1b0c3f68439027a) (w 0x310414242e983ea 0x3442b4825908ae 0xd8c1d780c50192 0x15c5c488f5059a)) (q (w 0x22bc24c42598cfa 0x15c299825910ee 0x1d3434a824e84b3 0x7a464742cd8f26) (w 0x2bc42e18981019e 0x165c5418ae304b2 0xb34575853300ae 0xba452d87471556)))) (q (q (q (w 0x2a6402b80ff1482 0x281c1ad823307ca 0x2bbc0338abb12b2 0x1d4c041856480cf) (w 0x19e0338aef06b6 0x3fe0fa83b71fa5 0x8a212cc33b15d5 0x145c05142298d2a)) (q (w 0x1e4c6e942cd815a 0xf966058c3285d3 0x4041af88f70279 0x113e1968d248873) (w 0x39c4c085a30345 0x1d4a0d1c233018a 0x68c72584599732 0x2aec12788e715e2))) (q (q (w 0x2a620d1c35b1202 0x1d1c5d744999c96 0x123422c44a19556 0x11661ad824f0932) (w 0x2e2442e8df904b1 0x39c4c083b506ce 0x74452d8a07018a 0x68c127823308b2)) (q (w 0x162480f425986b6 0x1a5428c85650f3e 0x1d4c2bc85770106 0x2f5a24cc24f1bae) (w 0x39c18e8981076a 0x1a5422c8aeb0942 0x96412782330cba 0x17e45038a5b0932))))) (q (q (q (q (w 0x1d443a9835b0346 0x2bc46e4898084b3 0xb6466783b7076a 0x296c1ad824b05ba) (w 0xc746c044598346 0x20fc40f822915d6 0x3a6456a825b08b2 0x68c52d8a070466)) (q (w 0x8a61ad824b049e 0x397a22cc5eb0aed 0x2bc224cc31d0cfa 0x1e1c11444a19c2a) (w 0x1592114c2591576 0xc745d78bd70c2e 0x197404183b715d6 0x1d443a98af10f22))) (q (q (w 0x281c1ad82331766 0x96455d81a314b6 0x10ae18e842a8107 0x1d1456a8d1115d6) (w 0x269c5c48c5910ba 0x2aac1db8c5506be 0xde4114874715e2 0x296c12c8abb0106)) (q (w 0x8cc50380670346 0x3e1c0a3406795de 0x2eba041c10b0296 0x38320d1c1490e8a) (w 0x68c35f80c52046 0x1d4c34e82971592 0x2bac578815f076e 0x2b541198f771766)))) (q (q (q (w 0x1094145415f9dba 0x29020d1cc850ebe 0x3b7471742298e8a 0x145e2ea8c8084b3) (w 0x18ee07781151556 0xa3c31d8de70711 0x9643a98ffb0d3a 0x68c5788b8b15d6)) (q (w 0x2b541ad842503c6 0x269c0af8abb1dba 0xa3c5d7895c82bf 0x68e1bc87510ea6) (w 0x39c1b283c31301 0xb646b34259818a 0x50412882b1056a 0x1a9c34e82951732))) (q (q (w 0x2bba147c7530346 0x1afc7fc463b8ea6 0x108c2208b3704b2 0x94415882b505b2) (w 0x18ec34e82951592 0x8cc0d1828f0292 0x296c76e8ad506b6 0x2bac577806702be)) (q (w 0x2bbc0af8a5b1386 0xa5c3a9415f80ce 0x2bbc033815f0347 0xc841da8bc482bf) (w 0x2c9c0e8892f14b6 0x42c04189811aae 0x31406e80e7118e 0x1a8c3538aeb1732)))))) (q (q (q (q (q (w 0x57c0d182330ea6 0x1d4a041c06715de 0x1ed46e6410b852a 0x1a9c3128a990182) (w 0xb6c56487531dba 0x10fc20c8b25048a 0x1e241ad823313ce 0x1e4c57587951576)) (q (w 0x32d2060c1fd0ea2 0x30cc30485c917f2 0xd7c42088b50a66 0xadc520415f9ff6) (w 0x3041d282d902be 0x1e5455d82330216 0x1d4452d879315d6 0x42e1e1815e8183))) (q (q (w 0x403c46383551c21 0x26040858a4116ea 0x1e5455d82330182 0x1d4452d879315d6) (w 0x231c070819e8183 0x2ec4128410b902e 0x7cc4c0892f0216 0x2aec06081d103d2)) (q (w 0xd6c52d8b370f2a 0x19c041875112b2 0x33ec65a40c195de 0x32d20afcabb0b72) (w 0x159c07088c71746 0xadc520815f0aa2 0x260449785b90216 0x7d40f381f11576)))) (q (q (q (w 0x39fc706410b83a2 0x2ec4564415f8d7e 0xedc76e8ad502be 0x1e1c5758af102bf) (w 0x1d441198abb0f22 0x2aac7c28d26833f 0x115c5f4860a8347 0x197c70686310e12)) (q (w 0x210445a883f117e 0x96476e8ad484b3 0x256408582330862 0x3040cf8b8910ba) (w 0x2bbc01d80670106 0x2a647fe892e8217 0x9444638b8f102e 0x170c2b38a65018a))) (q (q (w 0x42c1da89810346 0x10941ad87070f3e 0x67c2fc89590ea2 0x2bbc03380830182) (w 0x21043f9803b1592 0x67e08c88468217 0x42c0d1cc8515d5 0x42e577803b00ce)) (q (w 0xed40628f3715e1 0x8cc1af8363076e 0x2ec401d80c10216 0x306577803b00ce) (w 0x3e1456a85171ff5 0x25640ed835b01f6 0x1e1c55d875f18f6 0x2b2432f8c0e8217))))) (q (q (q (q (w 0x115c2b380c51c0e 0x1fdc24742598aca 0x22c43fa8bed0272 0xa3e29986091172) (w 0x31412c8a990cca 0x9662b284570ace 0x94428f82b10e05 0x1a442428d150cb2)) (q (w 0x3aac2e4825915aa 0x2aac53288c71d3e 0x1e1463d8abb0216 0x1d7c1ad82330f0e) (w 0x1d444ac81db0b86 0xb747d482508217 0x42c52d8b3705e2 0x19c1ad8aef0ebe))) (q (q (w 0x892085c9a70106 0x30ec53b8ac90cde 0x15cc457846b1176 0x175428b8ad50c12) (w 0x14cc4ac81dd01f6 0x172460388c0844b 0x231c35f8e9f1c1a 0x1a7456a80e11592)) (q (w 0x2aac3a98edd1732 0x2d8454c8533044a 0x1e4c55d8aeb03ba 0x256411987510f2a) (w 0x1c1c1454225934e 0x68c57882250bf2 0x3ddc0af8aea8347 0x296c0d1815f9576)))) (q (q (q (w 0x8cc0858af1044a 0x42e041806715de 0x57c0d1cbb315e1 0x8cc55d890114b6) (w 0x32146f48aea82bf 0x2aac2bb87b70b92 0x3bc07880f7009e 0x2a6467680a71e96)) (q (w 0x21043f988b516c2 0x2a0c57183b506ce 0x269c0e980cf0466 0x168c1f28aea814f) (w 0x296c59787930786 0x74c5b08a990ea2 0x25640af80a7134e 0x20c060810b1302))) (q (q (w 0xee577803b00ce 0x33c1b180f91e0d 0x20e39c8aaa80cf 0x1f9a053ccaf06cd) (w 0x30670d85a90486 0x10345a380b7118d 0x42e7258e3f1d7a 0x19fc3118edb140d)) (q (w 0x57e54c865d0cd2 0x231a112c8671d79 0xe741c5415f82be 0xd5466a8269057e) (w 0x914043811b0362 0x57c33f8623140e 0x279c54c8669208a 0xec3a5810b0cba)))))))) (q (q (q (q (q (q (q (w 0x1f643d881388217 0xd8c827425983d2 0xa5672580c50466 0x2604463847d04b1) (w 0x3bc451280eb01c6 0x22d414a80c11576 0x23bc47687f50f82 0x381c23282330216)) (q (w 0x3c9a060ce4b018a 0x269c52d8289164a 0x7440e981e71046 0x279c08583a311de) (w 0x2a6402b803b0466 0xc3422442598182 0x208c09f828903a2 0x57c12c42958fea))) (q (q (w 0x38c1b68a071302 0x314123824901d6 0x23ba060c03b0182 0x2894085c10b1086) (w 0x31411989590182 0x30408587fc8183 0x332a060c233018a 0x15dc2bc85890a32)) (q (w 0x194c28f85748217 0x96664f8aea82bf 0x279c15bc55f1c7d 0x42c01d80c10ad2) (w 0x30606085690ace 0xb66025802d0279 0x345a1b6c11b1d01 0xdb471f44238902)))) (q (q (q (w 0x25645158e3e8893 0x281c2b7824f0002 0x120a28bc03b0182 0x38c3f388c70bca) (w 0x15942b485b50b52 0x8944634483849e 0x112412780e30aa3 0x1f22127c0c10076)) (q (w 0x39cc28085a91636 0x2aec241824f0ace 0x30401d84490a2e 0x11262f08576849f) (w 0xadc2808b471d79 0x3c34520448393ce 0x28944ac898100ce 0x2db406e80e10176))) (q (q (w 0x279c2bc8485118e 0x3af44d384830466 0x19e01d80c1049e 0x120c4ac80dd0aa1) (w 0x2bc228bc03b0182 0x96464e868d1d9a 0x172455d84e903d2 0x15dc3aa8a9908d2)) (q (w 0x339a12ccebd168e 0xe2c52d83ef076a 0x29044c0826904b2 0x289439d80e10176) (w 0x12145b68abb118e 0x15e46c684350bce 0x145c75e8b470aee 0x93c24189e700ce))))) (q (q (q (q (w 0x279c15b803b0182 0x2f0457840678076 0x16d42df89811576 0x162446387e701c2) (w 0x15dc1128a250902 0x38fc1b68f5b0af2 0x3af411985690aca 0x9662da8fa08183)) (q (w 0xec12780670181 0x3067298c3480cf 0x93e06783c306cd 0xee01d80670105) (w 0x10c2033c4d908bd 0x303a0f5c3bd03d6 0x188c4ec42b78472 0x13663e08b588907))) (q (q (w 0x3aba28bc5eb1995 0x39c4c0455183d2 0x260475d8af08ae7 0x22b2318c3b7076a) (w 0x38c2b3463b81ce 0x1a4605d84528cd3 0x1cfc361c1a31575 0x15dc7878d8e8e3b)) (q (w 0x2aa42fc871c8e3f 0x22dc3a88f730e3e 0x1d4238fcbb301ba 0x1d0436147559642) (w 0x185c2b346c38bf2 0x2aa23d3c751028e 0x17e43d381150e3a 0x2ecc3618a3f0e3e)))) (q (q (q (w 0x2fc5cc8d3e8d87 0x36140a684510946 0x159c6b18617028e 0x1c7e08485788e3b) (w 0x1e9e26184cd0b8d 0x28923d8c7411411 0x119c74d47b58e7a 0x1f663da8a188f93)) (q (w 0x2f523fec5a91e7d 0x1cf450c48438802 0xd546a88488908f 0x371c78789031a36) (w 0x52c30987508913 0x12262f28dc70912 0x1224456c73f1425 0x33945128a090ea6))) (q (q (w 0x44c08489028913 0x36410848c18aee 0x289446088ac8423 0x43c4c444898912) (w 0x17ac0ac85789183 0x23de0908e550aee 0x26fe5088d35108d 0xc740aa49c3944a)) (q (w 0x176c460857682ab 0x154c3e248c18b92 0x109e077842693b3 0x1ed63da8edd1431) (w 0x15dc08f81191359 0x3bc2358898935b 0x2fca44cc5770aea 0x22642e488490fee)))))) (q (q (q (q (q (w 0x287c33e85331473 0x1ed44f489c300ae 0x1f6253bccdd1426 0x258c0f48a770896) (w 0x4543d84b219446 0x33745098b211276 0x2f6c0aa47b1944a 0x131c2348de1143e)) (q (w 0x12344c485f30802 0x288c4738a0b0bf2 0x27a450c866d144a 0x1d4a0aac9c30f6a) (w 0x17ac66587db0d56 0x374481848502aa 0x39ac7b885670aca 0x23043d885770af2))) (q (q (w 0x28943da89c3091a 0x284c5118b211276 0x3aec49d415599ba 0x5545118a770f63) (w 0x23040fa87b09183 0x288c22581551446 0x159421a82f08897 0x55424687890b86)) (q (w 0x270c511844b1416 0x112c50587891d32 0x288c48a87d91446 0x36fc61b8cfc82ab) (w 0x90c79f444b92c6 0x1ec6508876f1c36 0x1f66390832f0e09 0x18aa460c4850809)))) (q (q (q (w 0x1b2a481c6bf0cbe 0x1b2e0f98c510a72 0x226248aca690881 0x19f402b88490b92) (w 0x1f663ec872a9133 0x7744df85331131 0x454090893b1312 0x22665128a2101de)) (q (w 0x258e51289bf1441 0x159450c8d5508d1 0x17cc26385890e7a 0x28942fc85771cd6) (w 0x22640d58963091a 0x258e6728a091442 0x1d4c2bc864f108d 0x258c4c484190712))) (q (q (w 0x33945048a251132 0x226651288ad1442 0x288444c8853143d 0x27a43da8a209133) (w 0x113c6ae47b59132 0x240450a444f9a7a 0x1d723daca210f6a 0xe861d087330b26)) (q (w 0xcbe1978dad1fa9 0x2d4a44cc3570185 0x1eb479f48ad82e2 0x15dc2c7873292c7) (w 0x1cca4dfc0b70176 0x15a42c5810b017e 0x2fe31189bf0ace 0x332c085c6d11e09))))) (q (q (q (q (w 0x270e344860a8da3 0x159a504c7351449 0x16a42248ba31eba 0xe8a4b1c42312c6) (w 0x176c64f4a1183d2 0x13c02587aa942b 0x29a6582860a9433 0x271a53bc08b038d)) (q (w 0x254602b8e2712a2 0x271e26685e11de5 0x2c162ed84010f05 0x129a197c78d065d) (w 0x2c8672a846502b2 0x2cbe2ed81dd0c11 0x3c4259bc7351441 0x1a044884b538986))) (q (q (w 0x2d6602c854c9223 0x123c24b802908e5 0x123e0fd87808053 0x1e062eb85270c05) (w 0x2dd61aa811b070d 0x2e425d7c78d1efd 0xdc2bc4bc188ca 0x2f6e2e78adc978b)) (q (w 0x12245f4c75f0515 0x282451081550f6a 0x2fe600188468913 0x28245108a250912) (w 0x14dc01180888913 0x237418c814f0fa6 0x1bbc0d28f971002 0x216c43080e10dda)))) (q (q (q (w 0x69c1d283bb0756 0xc743ee8f1d0896 0x1afc3d88a1b13d2 0x10040aa8963142e) (w 0x282c244893b03b6 0x13cc76e87490f6a 0x3cfc28089890aca 0x17842f3860d0c26)) (q (w 0x1ec424684230b92 0x1d243da879f12c6 0x55450f875f0ea2 0x11a405b84c48113) (w 0x13bc3fe414f8ace 0x3a7c2bb8b03029e 0x108c24680890aea 0x1e7c4d787b112c6))) (q (q (w 0x1d7c3a887490f6a 0x15da044c84702aa 0x53e2ba8e9f141e 0x3802044cbf90111) (w 0x176c75f416582ca 0x2260448b36834f 0x16521d5c00901d9 0x7cc759444b9e32)) (q (w 0x13be3f28e588913 0x318a2cac08b0151 0xcb61968de31a4a 0x159a044c0891449) (w 0x149c2ec47b1829e 0x1ed618387028bb3 0x2c9a3e9c55f168d 0xb4c17c47fd821e))))))) (q (q (q (q (q (q (w 0x127c62642d3872a 0x2c8a17cce6b0af2 0xe560fd8de3082a 0x393a20ac67f0e95) (w 0x33c4b7449f9b62 0x3e72423ca13128e 0xc5449dc0f101ee 0x21943fa8431027a)) (q (w 0x76c20a87a511de 0x3dc3d549638cfe 0xfcc3d7498981e2 0x16e45fa43f387fa) (w 0x11fc5ca47af842a 0x2774183838a935f 0x38c5c049dd84de 0xd3431187330732))) (q (q (w 0x27a607183748733 0xafc124864105c2 0x3c1a6862304de 0x2dc1c34a098732) (w 0xdd2505ca09069a 0xb86124864105c2 0x283e60a87570021 0x1ccc50788911bf9)) (q (w 0xafc4ee811b090e 0x195428d8a0b05c2 0x3c1cc8a090cae 0xb861a686230012) (w 0x8ac00a8d3713b5 0x276c6d78d488733 0x3bd41c54a09802a 0xd3432884870082)))) (q (q (q (w 0x188c0d88d9d057e 0x234a0d8c6f91412 0x190a328c2710566 0x1d3c3284a0b88a2) (w 0xb840d886570e2a 0x282c205863f0c46 0x188c0d8865704e2 0x114a0d8ca0905c2)) (q (w 0x188c32a865304e2 0x233a328ca0905c2 0x277435b4a099026 0x282413886570082) (w 0x1944170834d0c46 0x277639f88d28d6f 0x6c44d7891d0076 0xb8431186510d6e))) (q (q (w 0x4845a485f28363 0x3a5450484d10996 0x11ec2328b6f168e 0x15bc1708623135e) (w 0x1d3c31e46518362 0x18fc3298fd90e2a 0x102c22984c509a2 0x188c1708a0b1412)) (q (w 0x19fc71484148d6f 0xa7444d49af80ae 0x1d3c49b89df135e 0x1c6423584571652) (w 0x190c32a88910e2a 0x36245b483991382 0x8b415e801513b6 0x1ccc17086b70456))))) (q (q (q (q (w 0xb863288623069a 0xb841ccc4851729 0x276a0d8c6230362 0x1b6c3ae4015802a) (w 0x37e2170c4c7073a 0x1064093439d996e 0xd341c18d2d070e 0xd347d28f98824f)) (q (w 0x2a9c4d78a868ca3 0x114a35bc9f5128e 0x3d441c58041022e 0x2b9a38cc34d0492) (w 0x6c434086830e72 0xe0c20b8c6e8ebb 0x49e1a6812716d6 0x6c4340875d1549))) (q (q (w 0x1a0c39c8e6c8ebb 0x79c73d48918362 0x97c6258005005a 0x90417986f70592) (w 0x220440587e10e1a 0x21c443786bd101a 0x14a4033864510d2 0x3cac0988233003e)) (q (w 0x208c43e88dd1a0a 0x23b447588650fea 0x15c22b874b11de 0x2a9c54386b7063a) (w 0x22444fa89471542 0x188c324862706f2 0x1a0c342865d06b6 0x193c328846b0d0e)))) (q (q (q (w 0x1d740d88681002a 0x144a08a56800b 0x193c3288683024e 0x160d88681002a) (w 0x19142e0871902d5 0x164c23382e10ad6 0x314c5e9838b1792 0x2db439984530236)) (q (w 0x188c3278005090a 0x6c43408015069a 0x233a00fcd1b000b 0x147c3da40678632) (w 0x15f432d838b024f 0x19a098c12304e2 0xd343118131003e 0x1600281b10d02))) (q (q (w 0x256200fc5bf0ef5 0x31bc63340678e6a 0x127c73641319eb2 0x160d88683000a) (w 0x295a0d8c1db12b5 0x4446bc42419cc6 0xb260918d7884bf 0xb8678e81db196d)) (q (w 0x2aa218ccccb0c7d 0x37426545298e72 0x19161a9839e8b27 0x7aa327c0e311e1) (w 0x1a2c25641eb8636 0xc6e22984511412 0x1eaa328c6df1071 0x2ea2345cdf11c4e)))))) (q (q (q (q (q (w 0x29e430286090b32 0x16a42da8a628d6f 0x72e0ae81ca8dbf 0x127a37bcdaf0029) (w 0x2e9c00a449f8e92 0x1c6608a8bfe8e1b 0x1322348c22b0d21 0xd5c0b244c98bd6)) (q (w 0xd5e074864e82cb 0x3d92098c4170261 0x12040af464f8f1a 0x1d760888b0082bf) (w 0x612112c225093d 0x3d147ba41858d66 0xf3e3c683ce8d67 0xd223dac7971339))) (q (q (w 0x198c15b434989aa 0xcb6109832c8fc3 0x11c2405c1dd1199 0x19dc31444718f1a) (w 0x203602b89628c53 0x42a41cc6b11955 0xd540b1410b88c6 0x2a5c33f8a0482c7)) (q (w 0x21a61588d8688c7 0x237a437c73915d9 0x692438c4531a46 0x1cf4546488180f6) (w 0x226e3c58d5e9123 0x343a466c0e10acd 0x27546a348cf8d2a 0x286441449418bce)))) (q (q (q (w 0x26768248a9e92c7 0x179479d8edf0d75 0x274477c87b10ace 0x26743c381670b7a) (w 0x16f439a8ad08b7b 0x48c1c545bd95aa 0x1e1e1ea8e568d77 0x1ec2099c5e30265)) (q (w 0x1cf456945e38bce 0x270639e8af0933b 0x2b4a4eac55f0af1 0x276e76e89c19382) (w 0x86c7a34a0b940a 0x284e33b8ef6941f 0xdf6682881906f9 0x2912170c2e11349))) (q (q (w 0x28fc13c8819869a 0x2aa250bca0b0f96 0x3a744bf4a1999c2 0x255c50b8a23019e) (w 0x1d4250bc0c50d86 0x4014509459d8b3a 0xc74361895700ae 0x4741704a1b9416)) (q (w 0x1aac45b8d7901de 0x5541a685070ea6 0x1c1c18e8af11436 0x282c54b805704f2) (w 0x1d5456386c312ae 0x285c2fc87cb147e 0x27020aac5f90b3a 0x129a0aac1551aaa))))) (q (q (q (q (w 0x11ec3b7833113aa 0x1f2c51f89e30d1e 0x55650c89c102aa 0x33fa170c5a91c0d) (w 0x3c8c0a5433186aa 0x11c02a892d0402 0x16763a88c7b1886 0x1b0e51f81071e01)) (q (w 0xafa3aac9db10dd 0x2dac641839710d2 0x2e621cbc3510f72 0xddc3a98d630946) (w 0x1d440a38149087a 0x1b0a251c73915da 0x22da3dcc1470e8e 0x17446f4486980b2))) (q (q (w 0x35e06b87ab0f6e 0x1eae0898109116d 0x1ede69a8d5509bd 0x2ca2437c73b15d9) (w 0x55443749c18b52 0x28fc64a852890df 0x1ee4554452990de 0x1ee607481470f56)) (q (w 0x2bb43dc860f0a51 0x14a65948ab902aa 0x2e0a437c3f91af5 0x3a40a481690762) (w 0x21a4551892c82d3 0xe944778b6b10ca 0x14a4231886f0e96 0xe5a231c3f9140a)))) (q (q (q (w 0xe5e3348b6b0332 0x2ca43a98199183d 0x2bb41cb88690446 0x17e44f1842508c6) (w 0x26940b487b90a52 0x1b920ccc0e90292 0x2ca4003806f0b12 0x86410784a31552)) (q (w 0x5243dc85290bf2 0x66452c422381d2 0x5220ccc1690446 0xe5e074862f1f12) (w 0x66451f82231b35 0x6660748169072e 0x1eac66342238d86 0x3c8c0ccc2230332))) (q (q (w 0x11bc3a0859c8447 0x2bb43db8ad304b6 0x14a40b48a970e72 0x28141018a590446) (w 0x5a63dc81990eaa 0x278c0b49033147d 0x116400341698332 0x7e411181691552)) (q (w 0x17e407487b90332 0x36c7cc41698a52 0x44c77e4199869a 0x96e2e184fc8447) (w 0x2be21cbc005153d 0x1b1c42b446380ae 0x2f421ddc3150776 0x22466f446f8432))))))))) (q (q (q (q (q (q (q (q (w 0x128e23f888c8113 0x120a27ec46d0f9d 0x94c1198d15089a 0x2fb440e82871e56) (w 0x53c280444d80ae 0x167634585d08a53 0x17460f783bd1209 0x3baa345c0030515)) (q (w 0x113446d46c387f6 0x14cc70186e71dc6 0x3322226c67d063a 0x17946f746c780f6) (w 0x168c70b47558902 0x13d45fd47ab8a66 0x149c30447b78c7e 0x3f607e8f928f73))) (q (q (w 0x56228ec51d10f1 0x25dc22344d589aa 0xe5a3e7c7930886 0xe5e5538ec30e6e) (w 0x22242bcc6f0111 0x138462b43db87b6 0x186e374861a90d3 0x21be5d18b9f0019)) (q (w 0x21e631186811b39 0x22360ee85d51091 0x2e92482c1dd1429 0x47445149778f16) (w 0x1cfc56449d592f2 0x1cfc54e49db953a 0x285620d8d249417 0x378c19c8b250395)))) (q (q (q (w 0x5dc00c80788397 0x219c5044019859e 0x36a406e8a0880f3 0xce60898866859f) (w 0x282250bc0611aa5 0x285e50b8105820a 0x2bea50cc73f1549 0x10dc21e83710282)) (q (w 0x2b3a0a0c751069a 0x282250dc73d1a6a 0x2b3a50fca4501b6 0x1cf45754a218e7a) (w 0x2a4c50d8aea9447 0x28960708a089437 0x286a550cd010ec5 0x3f7c1274a1b90a6))) (q (q (w 0x20f41274aa38d7a 0x2be65118ace907b 0xd82580c0510615 0x11e42534b03875e) (w 0x2c9e70c85689647 0x2b9c59bc73515d5 0xd545044a1b9436 0x4545a38d39081a)) (q (w 0xd541138d3896d3 0x454111891b1412 0x89e57d80888447 0x246e091811b1411) (w 0x3f0257dc1071411 0x1ce40ab4915922a 0x11de23b8b4882af 0x2d2601a80330711))))) (q (q (q (q (w 0x46c68d844902b1 0x2dbe25b808896db 0x255a21ac4350ad5 0xec62d4b8182d2) (w 0x2e563c987029707 0x1a0c31186e30905 0x1c3e38784308dc7 0x2e7e8188f431e5d)) (q (w 0x1c3e299831d0e1d 0x204a5d2c1551571 0x21dc6ed4ba7905a 0x13c22d80d1047a) (w 0x1f8c153423d8cde 0x33c5bf89648cdf 0x12fc6a64ba9818a 0x3a5c2b683a508ae))) (q (q (w 0x25944c581ff01d6 0x21943fa8cfd14de 0x123451986bf0ce2 0x7fe4f5831d00ae) (w 0x3ac6d986b512c9 0x18ac22b856d018a 0x1d7c33881ff1186 0x27ac18e8a330d7e)) (q (w 0x31640ed87dc83ff 0x178c2f7898b1b66 0x1afc3af81ff145e 0x32444b241ff9466) (w 0x27ac0ff85970b72 0x25420ffca330d7e 0x3ccc3f888db17da 0x7d429985d10c52)))) (q (q (q (w 0x15c35f86710002 0xc463044bf86b6 0x206c43b8cbf1022 0xc611c80570ce2) (w 0x39c22b6c8cd1025 0x424438462b8f2a 0x21c246dc0150226 0x3554433850101ba)) (q (w 0x5446d89519a6a 0x29044578b6691b7 0x8e44b285a314ce 0x1afc3388b5f01ce) (w 0x28bc1398a3f0a02 0x27ac6aa8a3311b6 0x28ec51885331dba 0x216246dcd35145a))) (q (q (w 0x302447c85c917da 0x216635f853319de 0x23345a9886b11bd 0x1ec42b2896508d2) (w 0x5442c85970b46 0x28bc51689eb1466 0x28c446d893d05ae 0x355476e8a3b1a6a)) (q (w 0x1fc45d4813e90b3 0x7d400086290112 0x216451f8789144e 0x3554519875105ae) (w 0x3b744f580571476 0x34d451688db127a 0x1cfc61242d79462 0x22cc41388dd11a2)))))) (q (q (q (q (q (w 0x14cc5f9860908da 0x540ff446d80ae 0x38540448d35145a 0x28ec3a88795144e) (w 0x2ecc51f8edd13d6 0x7fe6aa8a3305ae 0x7fc49e8b5f0e39 0x1e545138e150112)) (q (w 0x2ecc3a88753147e 0x28cc51d89eb05ae 0x7fe76e80151aaa 0x301216bc0e90e39) (w 0x256440c8357136a 0x543a8875305ae 0xb5e0ff8edd1aaa 0x259c38ec0e71d39))) (q (q (w 0x27b449f8a730786 0x51a40cc7510f2a 0x244c10d849b1b8a 0x23ec3e088dd0a6e) (w 0x34d44f98d4d11fe 0x206470a83b71272 0x3b740ff82d70112 0x1c646bc881285af)) (q (w 0x284a24dc34d01b6 0x2544505405580aa 0x14de6aa8ac9002a 0x2b2429b81151415) (w 0xb5c4a58d5503fe 0x136447f42d79aaa 0x128a29bc6bf1366 0x3a4c29b44a38aae)))) (q (q (q (w 0x101450545378b72 0x16e42b6847f1592 0x3fd41f783888aaf 0x2334409827113aa) (w 0x219c54e456d8b72 0x1fbc09a80ef01f6 0x26640ed8df910be 0x159c40980c50ada)) (q (w 0x15c2dc88cd063a 0x27e41db85571516 0x240452645378a6e 0x1a3c25145578a6e) (w 0x8c4088057148e 0x206c56c89191026 0x192453983af124e 0x155c11c86710d7e))) (q (q (w 0x14dc2dc88cd14a2 0x355476e81ff05ae 0x24044f644a39202 0x3b746aa85370946) (w 0x2912251c2d703fe 0x22429bc34d01d6 0x3b740ff8d550946 0x35e40918cb28947)) (q (w 0x141c4808a5b1026 0x7fc69a834d1aaa 0x344c68385fc8aaf 0xd346d18d79023a) (w 0x141c347c8130adb 0x155c2128d350ebe 0x7fc2518edd1aaa 0x27e45da8d4c8aaf))))) (q (q (q (q (w 0x3f0a38cc3c3019e 0x2582408c3c3019e 0x2f3467e47198e32 0x2a2c3158a4d063a) (w 0x22406783c314e6 0x385431589669033 0x22440c897312da 0x25cc70a89668c57)) (q (w 0x33c18e86b49033 0x29cc52646b58786 0x240440c83c30d6a 0x3b746aa87190c56) (w 0x155c04484a305ae 0x128e5d9815485af 0x84449a42d785ae 0x274c7ab897b0296))) (q (q (w 0x100452f885d1a06 0x2bac08a8015076e 0x8444808a548423 0x268422488091402) (w 0x8463aa8c55022a 0x3a543e9860d0ac9 0x1f0412745579ce2 0x16e43b3897b11fe)) (q (w 0x2862315c3b70b2e 0x155e00a8aeb0aae 0x84657582111431 0x2a4056808b00e1) (w 0x11a410484e909e6 0x18ac5d585651342 0xc344f2885d076e 0x8e44a9881b1e56)))) (q (q (q (w 0x28047448a931586 0x8444808a5515d6 0x2245d981550aae 0x29541db8a5f1586) (w 0x2245d981551202 0x2822054ca011586 0x240429b85070ada 0xb5c0548d351766)) (q (w 0x2a60ff8edd1aaa 0x8261a6825f143d 0x1402108c4171ab5 0xedc3b3425f81ce) (w 0x1e648d807885af 0x246c03c83551aa1 0x155e0ff85378ea6 0xe722b6cc3d154a))) (q (q (w 0x416c45a86090ae2 0x2a74431853300ae 0x38541db8df91516 0x22cc304462b83ea) (w 0x416c31485f10ae2 0x2a5c11c853300ae 0x7d418e8ac71552 0x170c2b545718c56)) (q (w 0x4024062884708ae 0x2a1c7158057130a 0x22418e85711f0a 0xebc49380308ae3) (w 0x33c2018ca730d7e 0x15c51c44fd89fa 0x2faa315c5330c53 0x22235ac5db167a))))))) (q (q (q (q (q (q (w 0x3ec44647198002 0x35542ab89da8eab 0x2b9457e82a89013 0x14cc11c86490062) (w 0x78422740318ada 0x172c36582a9925a 0x34456f805709fa 0x33c4bf81fd0192)) (q (w 0x14cc3aa89a514b2 0x1fd462882a889fb 0x25fc0fe84fd10fe 0x1d544d28a59019e) (w 0x328c09d42a98a66 0x12463e82a909fb 0x14cc11c812d06b6 0x8e427e42a980ae))) (q (q (w 0x10d417844fd80ae 0x31442385cb8b86 0x2924554878909fa 0x7fc00a87490552) (w 0x4b42b888090062 0x3b742b6835b0aae 0x172a154cd551d12 0x292455488470f12)) (q (w 0x301c41044fd818a 0xf7457882830ba6 0x26947dc841903fa 0x1243aa8a5912fe) (w 0x54067812f09fa 0x15c0968e8906b6 0x207c65f412f81de 0xe244de8253107e)))) (q (q (q (w 0x1d5452c89a50832 0x15c096835b0092 0x7445ad428381de 0x1104221872f061a) (w 0x2cbc4ca84191c22 0x2aac14a88b911c2 0x2aa47dc878907be 0x3bc09782831492)) (q (w 0x8e40ff80150552 0x202401880570a66 0xd6c2ab812d0ae2 0x35547448edd0ada) (w 0x4be66b8a868063 0x25ba018c5570062 0x2fac1da899503f2 0xa0e0e8831d1bf2))) (q (q (w 0x217c48f881d00a9 0x4345eb82830402 0xc7411c8cad132a 0xed475d896e80ab) (w 0x251c5248aab00aa 0x4bc744868b04e6 0x355476e80a90aae 0x1560ff80310ada)) (q (w 0x51c6c281071025 0x1e7a141c0e7041a 0x15454e875104e6 0x355476e80a90aae) (w 0xa0c6bf871280ab 0xf0c493896f11b2 0x239c55486bf14e6 0xa0c4c04295928e))))) (q (q (q (q (w 0xc4456e86ed125e 0x1c4c385859f0b32 0x23646da86030dea 0x1afc2998927115e) (w 0x29cc1e183af0782 0xa542ea82ab17ca 0x7843a842838a66 0xa541418749084a)) (q (w 0x97c4c041e18a66 0x29cc1e1873f12b2 0xe24138881284bf 0x97c4ab810d0662) (w 0x9cc0f08ca90832 0x4bc2998e89052a 0x78620c8f30825f 0x7fc2ab8031025d))) (q (q (w 0x1542b68d551dba 0x34d42ab8d5513b6 0x18245848d4c8063 0x336202ac53319a6) (w 0xc676e80310aae 0x174402a850312c1 0x34d413989f3140a 0xd340fa89f513f2)) (q (w 0x34d44f940559272 0x10644c3880b0a66 0x27b452280c51bea 0x27d4104893900aa) (w 0x1cfc5c14055869a 0x4be1a6821118de 0x2c34587859908d9 0x296c52c86bf0ba6)))) (q (q (q (w 0x290c5238a4d14a2 0x3f3460c801c84bf 0x12fc57842838a66 0xa0c2e98ac91506) (w 0x1924097825f19ae 0x9cc744834d002a 0x3fcc49f425f9a6a 0x174c304812f1166)) (q (w 0x2e044ac85330d7e 0x5412f89451296 0x4be69a82731d12 0xe473780a30179) (w 0x36f41688d790066 0x38c2fe8c5b1026 0x84425b8a4518de 0x1a3a01cc1d1069a))) (q (q (w 0xd3452280eb01c6 0x9cc104812f0072 0x4be69a8055002a 0x78c4a390331329) (w 0xe601c8a490002 0x1d4434587730acd 0x44a3849b1846 0x2bdc5974001869a)) (q (w 0x7840778995026e 0x15c40982711af2 0x29144a380c501c6 0x14cc01c80011456) (w 0x34d40978a871556 0x22402a834d002a 0xe62d18c908003 0x35542ab80310001)))))) (q (q (q (q (q (w 0x15b405481ff1dba 0x7fc29b8ed88003 0x3172000c0a90002 0x2018c3b5019e) (w 0x1e4c41240018006 0x1560ed8b7a8007 0x1ea2054c5db08c5 0x120432c412f85b2)) (q (w 0x113457541ff8df2 0xd444f442099576 0x8247448dda84bf 0x34d454c805715d6) (w 0xe4c56e42099576 0xc3c30584ff0b0a 0x168c50e81831dd6 0x209463d83bd19fa))) (q (q (w 0xee481782090e0e 0x1fe443d88631172 0x1fb43f887f30fea 0x26046498057027e) (w 0x28a41ad80eb209e 0x34d454c8ae306f2 0x452d80c51576 0x406c6aa8ac88413)) (q (w 0x34d454c805703ea 0xada141c08914b6 0xa5669a8a990cee 0x1af438a870f15d5) (w 0x380c74c86410dce 0xa5456486230d06 0x18c4073898103de 0x824044828312b2)))) (q (q (q (w 0x2aec69a8a990076 0x115c7a98a5b018a 0x33f457842098ace 0x124c2358d1504e6) (w 0x1fcc129887b10c6 0x45ce83010fe2 0x15c575831d0cfa 0x79c5038d351532)) (q (w 0x10a40a8904a8507 0x207c43181b504fe 0x1fc43f982551002 0x2b2409a837d0fd6) (w 0x269c66580ef07f2 0x108c5d188670b92 0xa0c55587b10bc6 0x260402b802303ce))) (q (q (w 0x314075904f118e 0x281c33e831d0ace 0x28a41ad8edd0cd2 0x2b8c4f3800106f2) (w 0x296c22b8d351532 0x5461048d1115d6 0x332c5648e150345 0x279c3d884230bc2)) (q (w 0x8246888aeb14b6 0x12820d1c1510112 0x355413c8ac904e6 0x296c69a81a31556) (w 0x2241048d1115d6 0x20a8cf5302a2 0x6d655581a38e8e 0x8e44de8e650c65))))) (q (q (q (q (w 0x57c1588b948413 0x188c3418e030dc6 0x57e3c480030076 0x11ac4c0855112b1) (w 0x231c2bc88cd01ba 0x11a45a9886b033e 0x3b74503867d02be 0x1d443ca8abb0a66)) (q (w 0x1ec42e4800315d6 0x5440d18aab0ace 0xe69a8a9913ce 0x14020a8cbb50ed1) (w 0x355400185631a6a 0x375c43388c68007 0x1a24302415f81ba 0x21ac07789a703ba))) (q (q (w 0x17242cb80c510ce 0x1d442b2860d1576 0xc2b4815f12b2 0x2bc440888b8833f) (w 0x1f9c0f485bf0c0a 0x3840448e6b1302 0x67c4638507016e 0x17242c4860d1576)) (q (w 0x120c69a89e70a52 0x15942cb87510076 0xc2b4815f12b2 0x57e1e1883a8007) (w 0x79c1de80570739 0xe00181b4833f 0x1712082c105028d 0x1d0400141a38642)))) (q (q (q (w 0x6d653288128007 0x2822000c0030001 0x3fc40d240038226 0xa0e75d897084ab) (w 0x222001c0030aed 0x4242bb4295964e 0x8045ac40038006 0x8046ab81048553)) (q (w 0x3a60748088820b 0x16bc70783690ef5 0x78c35a42018eae 0x18242c0882a85a3) (w 0x11fc63284ac85b3 0xda618e8cfc8663 0x2ac05282d50101 0x440068a088103))) (q (q (w 0x22143768b34814b 0x98c49442d58fca 0x3ae075808884c7 0x2cd20b9c1730c09) (w 0x16fc052437d8de2 0x87c219439d8b5e 0x8263388208843f 0x3e6a1efc5490149)) (q (w 0x2a32211cfbf15ee 0x10ce0008429a0d2 0x25d4226c73d1301 0x26642f38a9c88db) (w 0x120e829894c88ff 0x4249d059149d 0x128632f8c728937 0x233225bc001111d)))))))) (q (q (q (q (q (q (q (w 0x444444bf8b72 0x13fe1fd8c3089fb 0x140e00087411111 0x1d5c2d7844b0acd) (w 0x482b89fa8897 0xf661ec80888a53 0x9f229bcccb0ac9 0xe7429b427d898e)) (q (w 0x15260878e38898f 0x170403e8d9f174d 0x280c39a8a068aa3 0x3fdc22145298a52) (w 0x11d47764557888e 0x2ae03880aa8ac7 0x25da2b6c5ef0111 0x6240e645718a9e))) (q (q (w 0x14cc63c4189839e 0xd461a88088839f 0x10ba2c2c6d51135 0x237447788651fda) (w 0x1e344fe45c591d6 0x79c06782c28b97 0x21a429784968ba3 0x14be6498390892f)) (q (w 0x2221b7c36f0111 0xdc4044437386e6 0xf2e1e5808886e3 0x2221ebc3d70111) (w 0xddc044437586ea 0x3b61ad80ec86ef 0x22206fc0df0111 0x38c04440db81b6)))) (q (q (q (w 0xd361a6808881c7 0x2221b5c36b0111 0x91c044434f869e 0x9261248088848f) (w 0x942125c35b0495 0x2ca4044425186b6 0x17be62d80888bc7 0x2222fecc1d0111)) (q (w 0x304404443d187a2 0x19066b180888c63 0x2221e9c3d30111 0x342404446699b16) (w 0x1a266b480888d07 0x222345cd6f0111 0x36ec044468f9c8a 0x1b2e72080888d6b))) (q (q (w 0x222371cec50111 0xec404445078a0e 0x1bc646580888763 0x22237ccda30111) (w 0x386404443e387c6 0x1c5676780888e1f 0x2223c4cd3f0111 0x2d5404447e7931e)) (q (w 0xfe01f80888fd7 0xaea317c62f0111 0x1acc04442bb86b6 0x1fe667b80888d67) (w 0x222404cf550111 0xd6c79048199aea 0x20967c18088903b 0xd62024c35b0091))))) (q (q (q (q (w 0x2354044435986b6 0xfae1ad83ea904f 0x222152c2a50111 0x1ed4044483b9656) (w 0x211e1ad8b728f6b 0x3e12021c35b0085 0xd6c813485986b6 0x17761ad85dc90d3)) (q (w 0x22226fc4df0111 0x2dac04445df8bbe 0x16002808890ff 0x20e2098c1310111) (w 0x366c044483986b6 0xd5e1ab8088911b 0x2221adc35b0755 0x20dc04443ab9382))) (q (q (w 0x5a60b48088906f 0x22212dc25b0111 0x3c6c04441998332 0xe5e1cb8088911f) (w 0x2220a0c1410111 0x97c04447cf8f9e 0x21e643c808884bf 0x2b82044c2010111)) (q (w 0x353c24a42019b32 0x8d41b34287850e 0x47408b88d2846b 0x232e0e983a2892b) (w 0x292425c0011095 0x1ae2468c5b10b82 0x212c55546b980ae 0x34ec148827691ab)))) (q (q (q (w 0x29f2148c14b070e 0x348455348db80ba 0x247e5e68df89227 0x5aa1efc53d07bd) (w 0x177c53e453d8b1a 0x1a2e3458642924f 0x298a496c0330af1 0x2f2a49ac58909d6)) (q (w 0x255249cc5a318da 0x24fe57789a300aa 0x25460078b4b16d9 0x28244638b870c79) (w 0x2924a8c951081a 0x1ec21a4c3490e0e 0xd243b785e113a2 0x114a3b7cb4b0486))) (q (q (w 0x15e24b0c0dd1c5a 0x21bc092844909aa 0x4965a589510486 0x2dc58d84490021) (w 0x254462444d59696 0x13540928ec70ede 0x2e1c0a186a8824b 0x28242288579162a)) (q (w 0x1924703886f12c2 0x1dbc71680dd1696 0x2952092c567024a 0x90c05241439436) (w 0x135609285b50b52 0x90c36f87370691 0x16a42da84d5170e 0x3a40a34125824a)))))) (q (q (q (q (q (w 0x3be2121c203142e 0xd26092889b1d62 0x269455489ff147d 0x112466544d59572) (w 0x9022d4cef91cd6 0x3d6421f42418002 0x24ac7028e668d53 0x156c05542b5856a)) (q (w 0x352c2dd86208157 0x1dbe3f186b68b77 0x1cf454f80010ce9 0x1a7c12386469137) (w 0x155c3ba8d448c8f 0x235455345578f1a 0x25460ec89388eeb 0x3b8a4b0c89b1555))) (q (q (w 0xee4833496d8dd2 0xee60f78eeb2062 0x392a3dac20b0f69 0x55c558498581ce) (w 0x5462d18150930f 0x171a48fc1ef123d 0x2d04674498f89d6 0x3de44d181d90baa)) (q (w 0x247a4cac5a30786 0xf0c3dd491f8786 0x174c4288710936b 0x7b418f8aef0dd2) (w 0x2b9c568892b12fa 0x21463ba8a03156e 0x16d46348e510149 0x184703846505c2)))) (q (q (q (w 0x39424deceef1412 0xf40ce49c18a82 0x1a14760419d8952 0xe742c4898e93ab) (w 0x11f42b1857b0952 0x55c2b1c0610226 0x28244de806113aa 0x11944c28e071dde)) (q (w 0x27545b08ab0931f 0x11947778a0900c2 0x394c4a849db931e 0x2adc4be8aed1346) (w 0x17545a149519f8a 0x2bb44d189b503b2 0x25422eacab712fa 0x34a42378d570f46))) (q (q (w 0x1444020839d0ac2 0x28244de85630c82 0x263c23289851dde 0x11be70384eb0a4a) (w 0x295c10c8a770ba9 0x2bb42c6891f132a 0xe742b080a5126a 0x2adc27585250b2e)) (q (w 0x1586501897d15ce 0x1a6c2b0854110a1 0x149423784ad0cba 0x165c72580c50c82) (w 0x263c3ba806113aa 0x3bbc50489bd0ac6 0x276c23289851c0e 0x14e40f6860a88df))))) (q (q (q (q (w 0x6744da892b115e 0x1842cb80c50406 0x24ac10c819c83db 0x295c0f685d50a72) (w 0x280c1ce8aed123e 0x11e455b8ae712fa 0x11bc25884a90d36 0x158c4c7877513b6)) (q (w 0x3bbc5048061137a 0x3144c284650c82 0x67670385971c96 0x12c4253806108a5) (w 0x12b4035884683db 0x1bdc2298a7d08aa 0x1a5c23286411dde 0x1a5c3a9446f833a))) (q (q (w 0x11f4489819d0963 0x11bc03089d5095a 0x11be0ce84650d2e 0x2754256847d02ad) (w 0x11bc0ce869700c2 0x1ac40e406188ca 0x134422a84ad0b8e 0x13ac2aa806108a6)) (q (w 0x381c0ce869703da 0x1bdc7778641130a 0x1b3c18c406188ca 0x251a0cec5c72022) (w 0x7b64b78aa9177a 0x25f449585d30f85 0x1c6c5a78aef15da 0xf0c21c446f8ab2)))) (q (q (q (w 0x2bb44be8a3d03d2 0xa34694838712aa 0x18423784dd0466 0x2d8455b4439808e) (w 0x55c2aa87750872 0x2ec2bd87330c46 0x392c076806d10d2 0x6742c485af0b16)) (q (w 0x13ac2aa85590a7e 0x18423284ad094e 0x1a4470744398d2e 0x42c2e3858b1c96) (w 0x42e3d3848b123a 0x2532237c73712e9 0x13760308bbd0e6e 0x119472a8fe30339))) (q (q (w 0x3a3c275cee90d2e 0x17e423d846f09ba 0x1b3c782815688df 0x119439c846f03da) (w 0x3b420f6c43900c2 0x42c21c446f8b6e 0x55a085c1ed08de 0xb8423282ed08ee)) (q (w 0x42e08585b50e72 0x49423d8737155d 0x42e21c81ed0216 0x55e72586f7029d) (w 0x171c7c882331079 0x2adc09284eb0b12 0x12c44aa8aed12fa 0x18409284eb02ae))))))) (q (w 0x42c73641578216 0x1e14390410b82ae 0x146c5c387a70d9e 0x47ca848b093a) (w 0x119421c81570216 0x10b8d2e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,131956295262361),(2,127008962437172),(3,1135030266030686356),(6,119860593524871),(8,119860593524883),(9,85771705958428),(10,1966243),(11,812186592599971416576866459718),(12,1207024627612819469),(14,279803768797938281253037219872),(15,1139548160517578940),(16,128450877253388956818538501),(19,4612194980714175078429),(20,6653437518339196800118881595760708),(21,86441664369572614550798343),(24,34155880939179279103795225),(28,309519165960682786820964196377),(29,1351806),(31,1008912430745722932),(33,4361213296113865554113411311640601),(36,9335092916379678318617),(38,10330415394599735599109),(42,38385793119739175319576596),(48,15369576601),(51,10201538584),(52,9150490359409638965264),(59,8892371093253319286929),(60,1080990918591832210),(63,139103321989303),(64,62871669612204502599975048),(65,14362329209),(67,12214845561),(68,76473265994285508910686260),(70,8486484173537817460935),(77,14647012062339038109700),(82,131956026753228),(83,1387159816547770404),(84,2576106207839370768051042945015828),(85,40047557410410626946114397745225777286),(88,812155160528571360374599917589),(89,29319919527907518755242016),(94,711654512695975969),(95,1040457422702567571),(96,64683361083513238974857248),(106,20771337599837721755763337266649415684),(107,32154296157679423409373186054131757113508085415940),(109,84122639949876),(111,86321663205428),(113,10000425012),(114,77380144848943670346965168),(116,10268876852),(117,10537312308),(118,702645114753925173),(126,10330505474288394600455),(127,309514328670786163637647212552),(129,19647332235236435579535368),(130,1080951332012195985),(133,72846230235973195788238901),(146,15101255881),(147,131957436178623),(148,279803768797938268057018507284),(151,1814684250760838246568048957738652370049526488246761095172),(152,8449478085502699847732),(153,1153045214363123871),(160,9187347844051558932532),(161,131948912115776),(167,122060220416149),(168,37782916796559235733495828),(169,1589788262325731336),(170,138555177050236),(172,8043748802220925706402),(175,1589839391495528468),(177,8080498149338322731155),(178,968376734893375635),(179,1153060607929049303),(180,138548733771828),(182,4503234731599910820776388678795406),(183,4462669911486872350414054800662668),(185,38387453493361539474243616),(191,6247685326002871438342724295802900),(192,2271899778577775274351287710793772),(194,33854018585804027250196524),(196,67102393467518591308046478),(201,11806488233050628382752),(204,7342628389138921070644),(206,4888635187877549298316761127026844),(207,309519164669266573278274854934),(209,34155733495845923638968337),(211,12987079838376688607257),(215,14905446628855839596585),(216,5829873724570430832665),(217,1802309),(218,139098758103153),(220,66498484090639526938181777),(221,62871189992352237745176712),(224,1085473625552068770),(229,4503172830366779974592985813885070),(231,106691873013579375486484548),(240,869295344537821319),(245,11806479192864413949969),(255,8892375605649576943782),(256,633883637795498102418650144918),(260,37783101282018769385103380),(264,1040437629077045423),(271,77380587521267341570089105),(273,8855405539813670256793),(274,10067435641),(275,104465886789684),(276,12214845543),(280,1153045214363574432),(282,11363464594522804396052),(283,89464348029149190027550728),(285,1603336997580382213),(286,34155881083305463101202437),(287,10773348923201055662084),(288,15503720512),(289,8855342485019229888564),(291,125905424130100),(292,125905692565556),(293,94569275629621),(294,125355869667493),(295,11363757328497979400217),(296,125355869642805),(298,4523522092057984503206996150993036),(299,2150190453584585897409895756611588),(300,1153054010859167904),(301,139101375537204),(302,89464348038143194538647559),(303,103365100068916),(305,8855337954478413062225),(313,1139536063473451095),(314,7181353014),(315,1035923583082487942),(317,1153045214430617760),(318,9445872508401713119451),(319,89464348029139843910148101),(320,4612100378732580282393),(321,1139533861295489052),(323,446499651663900788226638423720145010892808),(325,1135044011402985664),(327,35725294556525674813849158736670826516),(328,576949578293925116660155621526),(330,103364026220596),(338,9335083936123962064948),(339,1000352270494138392211066626080),(340,7674561691126296838279),(341,548888),(342,14764515349),(343,76473265944715673285705885),(345,136349240836183),(346,5030515478852723785504544193970192),(347,3837377668280903606292),(349,864795044049289269),(351,102266259734690),(353,96725429056282854917668884),(354,1711436584655921197),(356,1040449723704950919),(357,2048163),(358,7637744768020833730696),(359,1139542662220816518),(360,4685909887870908629023),(361,105016045478050),(362,539028372989374369486206884551102074175520),(363,1711436584052072501),(364,479138177808791629217637021399581699866652),(367,515044718533180521813973803150),(368,125909182669001),(371,4462387633651458326234293694832648),(372,136905372770497),(376,1153060608667033757),(378,9445602263833748308143),(380,1049465171444154505),(381,1040432130780553366),(382,824246703410585736),(384,279796513545776008663348224020),(385,1139534415212847257),(388,8302025738897511932049),(389,4464580457792821952520),(395,14610330271413866733609),(396,8707908163813708087502),(397,8523301074649155174534),(402,257520848090887012944982867976),(406,544751954487240799467821211788),(407,9335137994714264248482),(408,8560329705973458960519),(412,127008022667399),(413,16712081637),(414,1117014767808471160),(419,77380587539282836839481501),(420,1139543211977138364),(421,8855301951524279926928),(422,12282388532),(423,12550823988),(424,12013690932),(427,81922609283096),(428,75566202645135322781237301),(429,702645114753835061),(436,96718677764131256136867865),(437,98417364869172),(438,118209782145150),(439,103366039732276),(440,103366039601204),(441,97867541938228),(442,846774597487591476),(443,103365100077108),(445,257520848090832965900827885576),(446,314466089897960461844319952928),(447,16644194438),(454,8892371093253386739848),(455,1117012568180719693),(456,4464580457792821968916),(458,477898356109135971996419629198),(459,1117018616031264820),(460,8560329705974398378119),(462,139104328851662),(463,105015844151461),(464,138553633161371),(465,4464440851152645595156),(468,14905446628856040898589),(469,123709756219444),(470,14905446626656480772125),(472,110512194084916),(476,3568292112821534100119627774984186879459794973),(477,37782658519626953905217568),(479,125358352957637),(482,74961592138858519690412062),(483,5030552625516973389041000359534712),(484,9150670547930928717944),(485,106115557187636),(486,9445602249538486378641),(487,626470506366834265832541364386),(488,851275997957562420),(489,1139514621251829812),(490,1139514621251829917),(491,106115557072948),(492,106115556941876),(493,139101174472756),(495,1080987620258488521),(497,1031424931592904756),(498,37783101264017566357487648),(499,9150553446643297149048),(501,7084410015748688412725),(502,11806425149670160539665),(504,14905446628856175190060),(505,14352044306644888551455),(507,115457101755155197461012511),(514,118210789040263),(515,2109610781212689651809977171755033),(517,108312969494662),(518,118210990366855),(519,869299739899117598),(520,136354877866039),(522,206716306792489),(529,34155733486817281222803473),(531,373889326887302675329947213832),(532,15436677192),(533,96718677764131257546350633),(537,16711745608),(538,1067478470777962644),(548,123709756727446),(549,9335052420824188600454),(550,10469826588),(551,77378373722796522057474193),(552,108312768168070),(553,109412279795846),(554,15234908294),(556,120410952949910),(558,10330469437794794242065),(559,1459221259950268420),(561,240188780772654411993527296020),(564,125358017413317),(566,15436316700),(568,626470505776470892131495706781),(569,12027736550504854511622),(575,8412728730129971986462),(577,15436283928),(579,963883583378350214),(580,10330613570575056158737),(583,549710363957796167558068674705),(585,15436611648),(586,963870936242774102),(587,940933566386292390880713711624),(588,279807697917532493240246542368),(589,16711680064),(591,1753209),(592,309519165776233375327597371445),(593,16711950460),(597,8781690634858913194150),(602,1139547059999326328),(603,16711139383),(604,8855446076609772716231),(606,257506036793989633953746812936),(607,15100780691),(608,15053020595190753755202),(610,112710814679174),(611,1139542662489784526),(612,120410952949913),(613,113810326306950),(615,720660063086321799),(616,120407396073606),(617,126035128889807458126962729),(618,9297717512285737893918),(620,1950127362490671124),(621,968363538605678655),(623,125357748592692),(625,13429734148748914237484),(626,136349240836151),(627,31133418915280303409061913),(631,65803925514002631188444720421774032925),(635,9335178533710866424028),(636,131957302001805),(637,9335083938325132976273),(638,16711598134),(639,38385793119740276307656724),(640,15302459540),(641,16711598207),(643,125357748543540),(644,38388006873149807557795872),(645,9150584977888203759736),(646,19949194611138482535448580),(650,4685909879623765975069),(651,8449613206687204286623),(654,126457260597391),(660,1376296),(661,1387190607235522613),(663,475416127657131489626027114516),(667,125908847116494),(669,9445872508951535780027),(670,995397782834741403),(673,9445818456959444811983),(676,968380033428299924),(678,62870046294216368882516103),(680,4158359487402261736120213352620145),(683,9335137974920974434463),(687,968382234062241943),(694,15100780596),(696,1139543211977195725),(697,84122639777820),(706,1139543211977056444),(707,9298194964773397397667),(713,932334193576419462),(714,62870636594538024132509831),(718,3122248623636678210952499758036985970612707346),(724,1139536614907371670),(725,7647018130937722546051923184918536),(726,9445746396066401747101),(729,1139540462795194525),(733,5192923331156999191128259740041336),(734,1139537164662710374),(738,7646782891502649991184493312344096),(741,1139543211641413805),(744,96725429056282854917644313),(748,12986944720490987782175),(750,9335065896985300189237),(751,13154541620),(753,14765203508),(759,103366375276596),(760,257506036793989633953746829320),(762,123157516910679),(763,1387177408263856153),(765,2576123542324171682469133957726216),(766,824246153050751028),(768,7932955736241568268447),(780,2150158270771006118226982751887364),(781,2576145825548512415943817095938080),(783,9445818456959444590737),(786,15436906723),(788,532345652543052176969934569497),(789,532348372884477288111176679449),(790,13134568225872583925796),(791,109962505379892),(792,100616321007668),(793,107599010140684363212816420),(797,123708212748441),(798,136349240836223),(800,13154590772),(802,860288146155643045),(803,8707894637619649519668),(806,1000352269977598010409617891360),(807,9335137974920974426269),(808,9445872497405053116589),(820,100617059221556),(823,435582533445409076593525453312685498605600),(826,16644751446),(833,77378373754321719448969268),(836,124807187562548),(837,8560320682279046381620),(839,16979828788),(840,896314743211597958),(852,58337607596433072847077536),(854,9150634525732254580777),(857,100615381483572),(858,7896012694752540540980),(859,479138343962291102634094280808997119688736),(860,279803768724151291762180300820),(861,7932955736241568268423),(865,96718751479049958212427805),(866,53198639737299335484866695),(867,72845455256526777952116878),(868,13429734148748914294828),(869,1139516820878950452),(870,307042076661112988414421516332),(872,8892371100950639263949),(879,1117016417478754424),(880,30527775260712291088408584),(881,1139516820879081524),(882,122060220211335),(888,801736402056486964),(889,38388006895682649101434911),(890,13577884560991651110985),(891,15369576611),(892,104465886666804),(896,131957436235950),(897,131957436039342),(898,131407076245678),(902,127556302217379),(903,887312490618208308),(906,968358592548855860),(908,8412152194057900466201),(910,15100780697),(911,118210788794515),(913,16980385813),(938,29319661219451688064376857),(941,124259512311991),(942,968374535937269895),(944,38387564200849226951163935),(946,1711436585125765173),(949,14020088505352482988085),(950,732891939054826197901163962393),(951,36998185298977635240150162691437845901240288247840),(952,12987070831176427577376),(954,14362280022),(959,29319919473846178935898120),(960,12987079838376689000521),(963,9335178530957926088861),(964,97867541979188),(978,4464580475937247166496),(979,1135030266232430748),(980,402911604467305548626650698080924291088388),(981,106390084321065883868045337),(982,1031448024357388493),(983,1153045213155139729),(984,122060556394658),(985,1823994134176776196),(986,8892344059557907259444),(987,76171182117838041391014084),(988,12986944728737727979552),(989,229252201357332),(990,1769972931565568044),(991,3514653),(992,3547445),(994,72845455265533977341075596),(996,125909182554260),(997,16912449591),(998,4685968444011913281567),(999,75264524470953386689429556),(1000,126456052047926),(1001,8523364146487838040226),(1002,3481873),(1003,3547409),(1004,633898146602654646518383493313),(1005,16980582641),(1006,4612172442925433061408),(1007,38388006945207401125765145),(1008,3800484180133484503060),(1009,122408425186410819356295234),(1010,119688342092277903713206338),(1011,1031424931324395572),(1012,1153060608666992819),(1013,100616321081396),(1015,3449113),(1017,3514649),(1018,3547417),(1019,14428987415),(1020,69218419633342799179481140),(1021,27807507699133690547486740),(1022,968380033428299912),(1023,3547421),(1024,3383583),(1025,3547423),(1026,111225787599528250737033264),(1027,3252517),(1028,5608481308422950846488),(1029,3579060207449779937300),(1030,20106723552424035064771149813984206852),(1032,1950127361685168153),(1033,9798991985),(1034,67103020796430335752716433),(1035,6383334645262242160775),(1036,72846082535909921343668276),(1039,3481897),(1041,3547433),(1042,9335137994716478775348),(1043,584376917884796147473044504628),(1044,1783483730447679532),(1045,307041169708493860410606764060),(1046,8117414157133750182035),(1047,1842030525603495980),(1048,14942340130748496445506),(1050,152458630924802334858062705820768063848457),(1051,100616455241780),(1052,1711473419906539573),(1053,84631559597455950127243272),(1054,4612122896730717134873),(1057,38388006873149807557607455),(1058,8191075032088595030158),(1060,240188780329932554224498057238),(1061,136903559995478),(1062,69520835587228885514117270),(1063,487779811128841541318787465224),(1065,16712081601),(1066,16107044919),(1067,869298643609600052),(1068,1139537709519003701),(1074,3547457),(1075,127008022642823),(1076,702645114888167477),(1077,127008022716551),(1078,3252549),(1079,123709488201863),(1080,7932829618957179732022),(1081,3318087),(1084,1085494519158644788),(1085,3481929),(1086,3514697),(1087,12617670708),(1088,66497856833787026402918545),(1089,118211393167519),(1090,14610298737421724516418),(1091,12214657078),(1092,15436529718),(1093,3318109),(1094,864791743836618804),(1095,100616321048628),(1096,126457260007496),(1097,1139543210634780829),(1098,34155881083301065054822429),(1099,1884215),(1100,842257802781163667),(1101,14362337366),(1102,126456723136576),(1103,126454441435166),(1104,517249969057446105599272303691146228449284),(1105,125354124558436),(1107,109960961769544),(1108,881519697280694527320983674912),(1109,105562915258432),(1110,86321931657268),(1114,3514721),(1115,138548264091772),(1117,3416421),(1118,3449189),(1119,3481957),(1120,127008022913159),(1122,15436333086),(1123,9798991998),(1125,36572699452641923228180500),(1126,14765236371),(1127,136905372770529),(1128,131956228079773),(1129,117657543163990),(1130,16711860310),(1131,8486470657788112715910),(1133,9150490364359119806584),(1134,3481969),(1135,100065357119542),(1137,126453636186214),(1139,16980582593),(1140,1715930838636208164),(1144,83572682702872),(1145,123155101302880),(1146,229256563753020),(1147,9335020885730118615199),(1152,16711950529),(1153,13134644792563942072388),(1154,38387859393790403114426393),(1155,14130642861308592652320),(1159,107599010140683813456879657),(1160,1085494519158989007),(1161,136354878636152),(1162,5192893615154119108663922715328674),(1165,131955825238167),(1169,67405252188283597323616392),(1171,1117000468720975924),(1174,118210788663431),(1180,37782510954689810357551133),(1181,2150098845719631791801134525636612),(1183,614066017663774060303509528596),(1184,9445746393866707402911),(1185,1040435979809554582),(1191,111225787599531549271654441),(1198,77680605177702377904586888),(1199,126453636186233),(1200,1753174),(1201,2150116177182228783602249391816713),(1205,1035946125218201747),(1206,911162256478245238451875618857),(1211,9335137992517187403981),(1212,100615985537171),(1217,968374535534575763),(1219,16644882646),(1220,14647012049144898576388),(1224,86871217586206),(1230,138553901179004),(1231,871608923411475771952847912968),(1236,77379812613877415105822880),(1237,512564606734553706001419346056),(1238,122060220416159),(1239,4464440867097980248089),(1240,140754200436905),(1241,1711436585125814325),(1242,1878069767647240212),(1244,15347983837391013412896),(1245,7932969247040450379935),(1247,1017933926738600083),(1248,7637857377802727260295),(1249,29319845686869884097708052),(1250,1013428126947205273),(1251,1035951624051941576),(1253,9150490364358582796328),(1254,1139536614974398628),(1255,118210788761747),(1257,11806208975238309601309),(1259,1387164214594281513),(1260,72845344585069535083765900),(1262,117657543164031),(1264,8215069157966257656968425051930630),(1271,66525352976425),(1272,1134992872366907445),(1275,77380587498735597725696160),(1279,123709488029855),(1284,16107323526),(1286,131957436039345),(1287,1013402835159777425),(1288,36573585040478146920652820),(1289,89464237222577361335427080),(1290,7121303503895436451997),(1296,131956831412336),(1297,16107044967),(1298,131951932645510),(1300,1491011),(1307,4686035998006323879967),(1321,14905541226988472623148),(1327,1878056573977665577),(1328,7121298999746992775313),(1329,1117012568181407864),(1330,16979828883),(1332,4464580493531446640672),(1333,887309742778818711),(1336,7932964725840985636894),(1337,4612194980714644938793),(1338,1080990367828746281),(1340,1585320401457225760),(1342,136349240836216),(1344,1212485),(1346,12987016787982040137801),(1352,106113409425558),(1357,212945636025492529259076435972),(1360,4612172457768235859988),(1361,4807240592208833571637136569114649),(1368,16644882552),(1369,9335183041156771029112),(1375,257520848090801439051752808456),(1376,168797668190788820784223236571619326476292),(1382,6004321182859828938078344638955526),(1387,15348488268590047101008),(1390,262470492037476332793191841836),(1401,11806208974138932191261),(1402,626473226892776309469433274421),(1404,16108011632),(1405,1080964526151753862),(1407,15101100189),(1408,36573843150775042707718161),(1409,1387177408666705940),(1410,14093884489946423107615),(1411,3416445),(1413,9150580475938179620984),(1414,4612172460519766851616),(1416,8781695141205171814550),(1417,4612172460519766360093),(1419,3383679),(1420,37783101282031963524636692),(1422,9798991975),(1423,7895918115861831000198),(1424,626467786025530756280291500194),(1425,8560226112736668975239),(1426,869299742987010207),(1430,3121473),(1431,12987079838375883300889),(1432,905316444572688532),(1433,5030631864864080937448332884230327),(1434,38387453493361538668937248),(1435,16107118704),(1436,9335137994716479037636),(1437,12986944728737324933137),(1438,1445708813008764960),(1439,30527775301255134706008105),(1442,15975119076206586167301),(1443,127008023060630),(1444,104465886683271),(1446,999917328266420359),(1447,140754200436937),(1448,5192923328738667914020240177209492),(1449,123160269267102),(1451,112713432014996),(1454,2039913),(1457,9445872508951536042172),(1458,277330607695589446404731625488),(1460,8855405539813670322329),(1463,106115154288692),(1464,968384434159239314),(1466,118209782268051),(1467,104465886789779),(1468,131407076188334),(1470,77380587498732848208527522),(1471,16979828884),(1474,1044947826982305928),(1475,136905372737737),(1476,3416373),(1477,139104932995241),(1478,22065110055969149971275796),(1479,118210990170247),(1480,120959433678995),(1481,112713432014995),(1483,711652310518341665),(1484,128106527760532),(1485,30527775292244086824968224),(1487,1000352270494106844472881258528),(1488,515044718053547161499015979150),(1490,138555176222816),(1491,66497856775239681491124337),(1493,11806488200064943775769),(1494,10939973686),(1495,9335137989766461898914),(1496,16711983273),(1497,16980582625),(1499,563000534983155732),(1500,563000534513197076),(1501,563003283292266516),(1502,563003283292266521),(1503,12986944727637813633041),(1504,1031445274437066899),(1505,4612100382582011887636),(1506,118207567437959),(1507,279804976653788186213557207060),(1509,1711436584387518493),(1511,7416311777694326096017),(1514,4612100385331395133472),(1516,206716307120201),(1517,17614238573113873849913672600012554271),(1518,122060220710935),(1519,2398346974700163563540),(1520,1044961022799585444),(1521,124259512311986),(1523,1085491220019945617),(1524,1121528263644545149),(1525,11806488217657465503775),(1526,3449161),(1527,2892105),(1528,9445872513900143747292),(1531,118210789040287),(1534,76171182140357687318487176),(1536,279807093712985176152765308945),(1537,9335137974922383736992),(1540,4612172460519766851664),(1542,4612122918174146920480),(1545,1139531116677685405),(1547,11806488200064608370720),(1549,13134545706772720951337),(1552,89464348029142593159110694),(1555,139103053660188),(1556,37782916796576829731733536),(1557,13134536684180303421481),(1558,8892344059559316570269),(1559,3578961118363849621533),(1560,2398355985748044546068),(1561,12987016787981905764384),(1562,4612122919274463854624),(1564,968374535937269908),(1567,131953610186864),(1570,12886237208),(1571,9445602257235269116061),(1573,1000352270494138392211066683424),(1578,123709487833241),(1584,99136086609449551411879961),(1589,99136086640987943144570948),(1592,109963377631304),(1595,1117010915759415416),(1597,1157562001888608368),(1599,106690655276233193636855816),(1602,16712081577),(1603,77380587633858430155210914),(1605,900799097895395409),(1606,279803768023161519357078741012),(1607,29319845686869884097691656),(1609,864776896871931929),(1610,122060220588185),(1611,1116979029250982008),(1612,37783101241484723941089312),(1613,1585389670891225120),(1614,4612122919271846379549),(1615,4464621025928227135520),(1616,19647258394216945212899348),(1618,8523413689382341042342),(1619,8523251546600273862791),(1622,4685909879624235917343),(1623,761877),(1624,59847953106111429574983815),(1628,19647258394216945212899336),(1629,10330505466592283009046),(1631,89464237222577360865640456),(1632,89464347903048400192700433),(1633,7046949003121733664788),(1634,5571186955377132642324),(1637,125908712800453),(1638,16912449657),(1640,89464237222577360865640473),(1645,633901773564576422044139577501),(1649,4686035998005518393373),(1652,235299515310100),(1653,1387177408666705956),(1654,10330415389101976133654),(1655,1711436585461653596),(1657,1711436585461260333),(1658,11806353092076122742801),(1660,4612172460519766753309),(1662,11806479192864883712025),(1664,209460522156052),(1666,89464679944432381115809817),(1669,14610298723676822274079),(1670,99136086640974748803276808),(1671,136905372795105),(1673,105565935476894),(1676,1121524411662123108),(1678,1117010917370028152),(1679,10330856742414945779720),(1680,16644882519),(1681,118210789040281),(1682,869298643609600157),(1683,15436070999),(1684,16711983305),(1685,8486470657789723353222),(1686,109413689344135),(1687,1035946125218201734),(1688,9445602263832338882705),(1691,1139543212379906212),(1694,77378373722804218773110941),(1696,1335417),(1697,9798991993),(1699,9445746393866908729503),(1701,9445818456958974943392),(1702,1711436585461653564),(1707,87421443252359),(1712,279807698175895011507852148768),(1714,125359091187912),(1718,99136086640974748669124625),(1721,1085494519158849702),(1723,968361891083649159),(1724,1040432131183132807),(1726,126458870620256),(1730,87971199090823),(1734,1026930674659958889),(1736,19647258425753687946420244),(1737,37783101282017120587423776),(1738,9482639885309171630216),(1739,100617260679231),(1743,6494006103054195196039),(1744,77379554359460933129224351),(1746,118209782243481),(1747,10939998260),(1748,16980385940),(1749,17614238560735380225243086713983975468),(1750,1139516821281816738),(1752,2031703),(1755,1080973869852729385),(1756,6247616059698279057990599152410644),(1760,1085497268072390820),(1761,1878069771674361916),(1765,12987476155143897612359),(1766,309519165702428384634584989728),(1767,14765162565),(1768,106389641527147772022104089),(1770,136354877923448),(1771,118207768879230),(1772,16643981367),(1773,99136086640987943144554504),(1774,257520848017045989605989679112),(1776,139104932995301),(1777,869296994543485073),(1778,8486358058452854882472),(1781,1139540462862303411),(1782,626470203840285498541820240044),(1783,999917328065290393),(1784,10330361346456203501573),(1785,12986944727639021322271),(1788,11806425149670160670752),(1789,9298289543114351247546),(1791,3023129),(1794,9150454357554480742416),(1795,15369732297),(1796,9298167939326604247193),(1797,1139537159830421532),(1801,968380035039117471),(1802,4612194980714980483113),(1806,1117018059497611305),(1807,12987079838376621506589),(1809,1013416029299310728),(1810,125356540420196),(1811,10330568516987066195975),(1814,1335399),(1815,15436529790),(1816,89618586804285),(1818,125356205211813),(1819,8782540869556344792471200375939080),(1821,1153060609606557853),(1822,12214804534),(1823,1491065),(1827,10469974044),(1829,15369576596),(1830,1008926177124515936),(1833,117658348167263),(1834,16980222153),(1835,1139548160517439645),(1837,9150589481488032718968),(1838,76473708644070288323240056),(1840,13134550210372281212969),(1841,12885893184),(1845,14430101654),(1846,16644751480),(1849,1679508),(1850,10604191774),(1857,11363433064927097757716),(1859,136351656697976),(1861,16712081633),(1862,10330505479785952755729),(1864,16644489336),(1865,1802261),(1866,127008492937417),(1870,15100780692),(1871,14899929223),(1872,999917328669073543),(1873,11806353092075787255839),(1874,1040453574142976135),(1875,9335137996365948010660),(1876,999917328065290399),(1877,14429773959),(1878,2576128492272046993798201755557932),(1882,122060220588179),(1883,1387144422915022873),(1884,1459210814321369092),(1885,16979828889),(1886,1884281),(1889,16644751542),(1892,15033376864),(1899,14765662413),(1901,8560329705974398263431),(1905,111225344864159681416273961),(1906,139104932995273),(1907,14765236377),(1909,11806353092076257116189),(1913,1035949974515990728),(1916,16980385988),(1917,87971199082632),(1919,905324141154082951),(1922,1085497268072390852),(1924,1008928926910234782),(1927,968374535467376775),(1929,1026941675011375252),(1930,118207768846472),(1931,968374535937269896),(1932,896305396691673222),(1934,11806488200064138469401),(1935,15089914069593136472110),(1940,999917328065093785),(1941,89464347903039054343864345),(1946,37783101282034715055587360),(1949,1035947774888738918),(1953,14905446628856040955950),(1958,626464157218677831915835392145),(1960,860288145685758111),(1964,869299743725289634),(1968,1008906932516479072),(1969,36574175444402937182822425),(1971,1013410532143866004),(1972,100616253898804),(1973,1116993323573371000),(1981,8892375605650314879142),(1982,9150598493085333971064),(1984,871584748436961944105837625376),(1996,896316943107375250),(1997,12987016787981905371153),(1999,6752310067929776644246),(2003,15436529751),(2006,4888635188480499354405059534512278),(2007,1116958684795887703),(2008,626470506403660189539518193826),(2009,1139547610358268000),(2010,279807698323500492044639010848),(2013,1387212595857367081),(2014,128452537793668148296753200),(2018,140754200338633),(2019,9150666049822886010953),(2021,8855482117502895767718),(2022,240188780329932567419241570324),(2023,7121267469051774681250),(2024,981897982156275784),(2025,18135842811238431282331656),(2027,9445872513898667016349),(2029,67102725648525156399890567),(2030,8194407950801318875095517702299680),(2032,8264843959344669401113),(2033,16980336836),(2034,626473528865958842727098843298),(2035,549700692145365843807275499662),(2037,9150485859658302169097),(2039,126453636186199),(2040,1004404982089474194),(2046,10330505479785952739345),(2048,1130507972356915350),(2049,10330469431197724491796),(2051,702645111263600673),(2057,1153060608063275196),(2060,1265567024185417748),(2061,30527332484806378459922440),(2062,30528070408617470642561044),(2065,1607818055877165076),(2066,77380144848951916751347888),(2069,8486204919017993150497),(2070,12987016787980898795549),(2071,12986944719391476154397),(2072,11806488200064071442464),(2074,13422764104),(2075,711654511488016417),(2076,1387164214124322821),(2077,126454441107486),(2079,15089733919008555704326),(2080,126454038781976),(2082,1080973870188404841),(2083,8855337975369738035254),(2086,1044949476249731207),(2088,109963377303624),(2090,1157564208629350464),(2092,12885745728),(2094,1884247),(2095,15033229408),(2096,15436873824),(2097,126457259679816),(2098,16643981415),(2101,16644489303),(2103,30528955906382802373124125),(2104,9798991959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184085835b1c95 0x2c8a085c4650aca 0x29f20abc00d0a7e 0x2d3c32c81ed92be) (w 0x1c5c38d806d051a 0x129c5f0863f0ab2 0x3842298455095a 0x55c03086f71c96)) (q (w 0x42c70385c10b62 0x392a036c4650d2e 0x672085c06d01d6 0x132c25385650aaa) (w 0x1a5c37b8453098a 0x42c232806d0bbe 0x55c2a5904c8217 0x42e34b84650216))) (q (q (w 0x134474f8623130d 0x15942c485df0dee 0x1d4c085846500da 0x1b9425641578d2e) (w 0xdac399419d88fa 0x15942c5815717c2 0x1194036810b1c96 0x314185406d8d2e)) (q (w 0x55e03187f88217 0xa363f380e314f9 0xc2405284fb0f35 0x268c17085b90f5e) (w 0x76c55b897d1256 0x295c0fa81e703e2 0x744030895500da 0x2bbc3428dd485db)))) (q (q (q (w 0x12fc184ca7d209a 0x2adc17083df08ca 0x2114725436b80da 0x24c040805d1412) (w 0x381c2da86df1efa 0x74c0f289a31256 0xb841ef836b12fa 0x1844aa806d156e)) (q (w 0x38472541e583a2 0x10e602e89c086d7 0x72c28c88db0951 0x72e2a08093078e) (w 0xdac0e588d10ac9 0x74403684650dee 0x268c0f9892b05da 0x7940f4897d03ba))) (q (q (w 0x28220e5c06112aa 0x796036805d06d6 0x392c06284231395 0x165c2dc8ab706d6) (w 0x1844aa806d15ce 0x14e440542ed9256 0x2f042328308878f 0x2a9a176c1e505da)) (q (w 0x31453e819d078e 0x129455b836b1c96 0x268c17683df0a26 0x25540368ae708ca) (w 0x13340f2892b00c2 0x71c0c78564833b 0x1c020c7c4650a26 0x6262918189060e))))) (q (q (q (q (w 0x17a455b85390efd 0x129c34281890b92 0x25540368ae708ca 0x26406281cb00c2) (w 0x63c0708a7d08f2 0x38453e80990066 0x6740f2892b008e 0x234470340999c96)) (q (w 0x381a04cc06d0132 0x26604c8e4b032e 0x34820c4c3110759 0x26d457680498092) (w 0x11c0e5813f0fda 0x255404c897d019e 0x40465c418f80c2 0x272c12f8a3d074a))) (q (q (w 0x18c123828d0642 0x1b45738a0300d2 0x11c0e5806112aa 0x27c0bc8f9a80d3) (w 0x1fbc3ea88b508ba 0xc7442f886110c6 0x31fc7cd41798a72 0x5de29c817b02ee)) (q (w 0x1fc40be87d5013d 0xfb40bb813f0846 0x27e18e853902f2 0x4fc713902d01ad) (w 0x218c3f788b51be2 0x21fc1d28df910be 0x24ac02e8a7d015e 0x29ec52b8069013e)))) (q (q (q (w 0x25f402381cb15b6 0x2b9c03089550132 0x177a02ec18f00da 0x8c504818f08ca) (w 0x2b6c53d902d01ae 0x63c0368ae70396 0x2644be80cd018e 0x2ac2034c06112aa)) (q (w 0x4f40808a3d000a 0x72c03488b90fea 0x63c0308955008e 0x1da4384828880d3) (w 0x168c33382330c16 0x145768ad10c62 0x38c43f83a50d96 0x41ac0988b4914fa))) (q (q (w 0x1fd4583881f1172 0x1a409f87ed0fe2 0x25f402381cb0dee 0x2b9c03089550132) (w 0x1a602e818f00da 0x91c53e80e30d15 0x1a4294869f02ae 0x119437b818f00ba)) (q (w 0x2dc5a38ab080bb 0x1a602e8aa71c96 0x282404cc40d1d21 0x1b402e8aa700d2) (w 0x2adc0928e6c80bb 0x246c113405d80ba 0x14098891300d3 0x27e74886f700da)))))) (q (q (q (q (q (w 0x1b472580e31411 0x188c34287b6816f 0x11e449340c795a2 0xb841ef84a90dbe) (w 0x33602e846500da 0x381a06bc1251d85 0x3ebc05940cd819a 0x3a441a68371074a)) (q (w 0xc7470385970396 0x1b4573809f14ae 0x1672080c0cd156e 0x217c36080f50fde) (w 0x33f401c80b31942 0x27041ce8aed077a 0x108c4be8a7d1256 0x40406280eb01c6))) (q (q (w 0x72c56d8a7b08ca 0x165c0668ab700ba 0xc7403089551c0e 0x1b4573809f14ae) (w 0x2a9c04c80b68073 0x13d45fe40398072 0x280c34f8647054a 0x1b42328e070072)) (q (w 0xe946fc403980ba 0x2bbc39e80c68133 0x27e703806d08ca 0x3bc3888dff0269) (w 0x15ec3748051063e 0x144c5688a031256 0x1a1434f85250a82 0x2bbc25684a90cba)))) (q (q (q (w 0x381c06284b508ea 0x1b457384651c96 0x1740e5806112aa 0x124553405d813e) (w 0x255401c809f00ba 0xbcc0c2404980c2 0x10c416389b280bb 0x17040dc409f876e)) (q (w 0x31e81c89888167 0x2cd2066c90707ed 0x1a5413940f58a66 0x4063c28ee50e9a) (w 0x271a0abc1f501e9 0x12dc57741778002 0x298c0008f3a82f3 0x63e2f08a6282fb))) (q (q (w 0x67639d8bb31bb1 0x130c5d08095057d 0x14a4507892a812b 0x14a20dcc31d0642) (w 0x71e32e86771db6 0x395c0ae84f90349 0x2e7a0aec7590b86 0x3e7a0e5c04d0f66)) (q (w 0x25520f2c12304da 0x482042738e6a 0x1adc2ec8bda851b 0xb1e0178a9a854b) (w 0x40bc027809b09dd 0x1fcc45a813f0272 0x192c7de87f08137 0x15c6468301027e))))) (q (q (q (q (w 0xb860fa831d0cce 0x89c5048117163d 0x14f438a42ed8df2 0x1c3c22883d90796) (w 0x152432085e31b4e 0x2f140a4430181d2 0xc04183c0e90226 0x4c4034430192c2)) (q (w 0x91e123852880d3 0xdca184ce2d13a1 0x98a06dc0db06a2 0x215451d42639916) (w 0xdae0988226863f 0x282214ac3070529 0x454334430780be 0xf1e5b8857886e3))) (q (q (w 0x29f408989df152a 0x4240898a7c87bf 0x86610c84ce87db 0xc742998b3d1d45) (w 0xc021fbc1e315ce 0x41ac180445d9b62 0x11d65d8852888df 0xddc01d873f0601)) (q (w 0x11e66c28a0888ef 0xc042b783b10255 0x122c6d387b48917 0x122c1d88a088917) (w 0x8745988d85028e 0x332c2a282de8917 0x1e2412685691ce6 0x378c34183050756)))) (q (q (q (w 0x4ac35a800f10ae 0xf5c1ec83010ade 0x51c6c284770796 0x70c223424d843a) (w 0x934082861f068a 0x1ba0e1c21d028e 0x93610e8e231b0a 0x9320e1c48b0386)) (q (w 0x254052424d8916 0x14042f187c90c2a 0x1e5c00a824d0756 0xf5c1ec81c30876) (w 0x122c10e84770796 0x388c3178306812b 0x70e04a848b0f2e 0x3684095c62f0255))) (q (q (w 0xf5c2b7822b0526 0x1c344d48856849b 0xc042b7812a8527 0x4ac6d38b248257) (w 0x9341498299088e 0xc046c2814d028e 0x2540e1821d07ae 0x3b0a04ac4770916)) (q (w 0x4ae180856f0ea2 0x265c4b881d51241 0x1cd474340bd817a 0x7560248ac48387) (w 0x93604a85f50601 0xc92149c095007d 0x29d422b90510a66 0x11c2cb83b10bbe))))))) (q (q (q (q (q (q (w 0x36140a685671026 0x394c21e803f0a52 0x4180856f049a 0x4ac04a87070f32) (w 0x3a4201fc47707b6 0x4ac01f831f0f26 0x1bc0a6403f9c7e 0x10f412181051b0a)) (q (w 0x4ac3c9803f08ee 0x1f3a01fc29308de 0x41c23c406f8282 0x1d44113806f087a) (w 0x11dc1eb8da71eb2 0x14a201fc45d007e 0x3a401f405f80be 0x1be2ed8938807f))) (q (q (w 0x25aa04ac7951575 0x1ff2082c0010212 0x426000810f05f2 0x4546958eab12b9) (w 0x2bc4000899c8257 0x29c3b3414191ce 0x2da417c812a814f 0x1d4c3a88001022a)) (q (w 0x28cc0308a2c8257 0x2a4477f8afa8487 0x33e40a0424d841e 0x24045578a8d0a66) (w 0x2822149c0010e7a 0x25d454881070222 0x468c86bf0526 0x1d4c39e87070282)))) (q (q (q (w 0x4ac39f87748527 0x4ae38387490526 0x17242e98c950ee9 0x25d44748bca8527) (w 0x14a435f8239049a 0x4ac03086a7157a 0x240432e8aaf0526 0xfc3a480010ea6)) (q (w 0x4ae39e81410e0e 0x4ac126c7411469 0x1d4a095c0010e7a 0x1eb40be41098212) (w 0x4ac4298ace82fb 0x2592095c73d0002 0x1d1451842938e8a 0x40958d268533))) (q (q (w 0xbe66eb82f885bf 0x98c2d1815f0c0d 0x260481b85c9018a 0x15dc10c814916e2) (w 0x375c46385791522 0x4240a08309007e 0x3c543a880950f26 0x4095875305f2)) (q (w 0x2563a482df0eea 0x24e420b8c8715d9 0x2adc29a895d0712 0x25f41ef8a3d1256) (w 0x17cc784858f044a 0x3a7c7558e6b0b92 0x2a4410c8095007e 0x44c0a581d1043a))))) (q (q (q (q (w 0x1ff478a830910e2 0x237c6d288708213 0x4ac19c81088257 0x1cec20841099e2a) (w 0x42619c8109012a 0x39320a0c2a10a51 0x5620afc5ed0bd6 0x86623e8e550896)) (q (w 0x10c41fa8315105d 0xa868188f1f085a 0xb7e25a8ab30ef1 0x3ec47ac82111229) (w 0x2b9a17cc5cb175e 0x2b4207acaef01ea 0x251a180c6650cf2 0x18ea182c1210e86))) (q (q (w 0x41c088801314d6 0x79c0eb8932860f 0xc7c0d88930863f 0xc7e24080a48363) (w 0x2e5c4cb81db1291 0x401c7f089488757 0x26440eb80128763 0x7440a38d85020e)) (q (w 0x3a47b3401381d2 0x7440a340138026 0x31141838013115a 0x4c0b88425025a) (w 0x23cc0f189908027 0x4c0868111020e 0x19a009c0e90d66 0x43673a801303b6)))) (q (q (q (w 0x17f408e840b0ad5 0x16e4075897906e6 0x2482086c10d069a 0x2522183c90b03ea) (w 0x1bc20fbc1f103ee 0x3d844e4834d0cd2 0x4341d5806703ea 0xe7c6cf410d8026)) (q (w 0xf4403d88f30bde 0x19a47a8841d01be 0x272411386b3070e 0x38d42f740df869a) (w 0xf8c03d88171b3e 0x19a47a8880907a2 0x311411386b3070e 0x10941a680df03ea))) (q (q (w 0xc1c1d5817103a2 0x3d8206fc01303ee 0x47408b88f103ea 0x37e00983ab01be) (w 0x3dac5048b870155 0x45c08e826105ee 0xd3420f83830122 0x7de1a686f08157)) (q (w 0x26c46f280710375 0x1e4400085ef0336 0x277c7b4855b170e 0x2ac0fb822b002a) (w 0x255200ac34d023a 0x269a055c9a303b6 0x4462419b8e7a 0x37c00a80ab03b6)))))) (q (q (q (q (q (w 0x6ee009810d03a2 0x6ec4ac828d0155 0x4c08680df002a 0xc14499401583a2) (w 0x242c00081df129a 0x54086801312aa 0x439e892481bf 0x37c0f8892b125e)) (q (w 0x1aca00ac10d002a 0x256200ac01501d6 0x79c4aa40df851a 0x1cf44ba410d92fa) (w 0x120c0f3846c8377 0x6c408e834d1af2 0x391a08ec013002a 0x4c033801503ce))) (q (q (w 0x7c61ab86b283bf 0x6c40f8811711e1 0x4760098015023a 0x26040ddc0010375) (w 0x43408e81e703e3 0x4e009801503be 0x2bac564890315a9 0x27bc52e401595e2)) (q (w 0x77e0008586823b 0x7de50488cf06fd 0x89e03f819d11bd 0x11443af81df06fd) (w 0x38fc53e41df824a 0x179c21087db0706 0x77c4f1822712ee 0x4940fb8469077e)))) (q (q (q (w 0xae4116822f1412 0x279c4ee8451057a 0x350422841df88a2 0x89e6428a0883ef) (w 0x23ec4db8e31014d 0x230c45f88530f82 0x14a438c8c1b0472 0x23cc22b8a09044e)) (q (w 0x447188a303be 0x29e22881f713be 0x282405387db13c5 0x29e22881f713be) (w 0x3114095809509c9 0x114446980a7126e 0x3fba0efc739014f 0x77c4ef82278002))) (q (q (w 0xb2a053c0a708a2 0x77e00082bd1bf6 0x77c115c22711a5 0x11542058ea70dee) (w 0x282422880a70d2a 0x29c0fb8a7c814f 0x2744000863c814f 0x14a20efcb1d118e)) (q (w 0x239c53141f78e32 0x131426884cb1a86 0x1392116c8b703be 0x77c50488710fb6) (w 0x2e2c080422f916e 0x8bc469873914c6 0x131426884cb1412 0x3b2080c8b703be))))) (q (q (q (q (w 0x8be2b485650b86 0x1d3434a86a303ee 0x2ce47e841f78f0a 0xae60fa87190746) (w 0x3bc45a8c9b0af5 0xaf63a5852f11da 0x11c2e485250efd 0x3f4418d8e95094e)) (q (w 0x197433086731e76 0x14a441288a3057a 0x159406285970572 0x132c22984550ad2) (w 0x29f40fa84c509a2 0x77c08088f103ee 0x22ac77c88f31412 0x22dc053825b045a))) (q (q (w 0x404117907111a6 0x14a2080c8b7014e 0x17b475041df8d4a 0x8b6090849483ef) (w 0x25aa0afc5e702bd 0x4779422f8002 0xaf60008fb28573 0x1db2165c4c30da1)) (q (w 0x84c22742f78cee 0xc1e1a68fce860b 0x2c8218dc0011665 0x1ac40c043578dee) (w 0xe7e0fd8ba68303 0x68a10fc167043d 0x7ec2a841a38a72 0xf2e35185288757)))) (q (q (q (w 0x14a2199c3330a51 0xcdc2944335866a 0xc9e1938528866f 0x14a219fc33f0a51) (w 0x1a7429443418682 0xf66353852887a3 0x14a21efc6990a51 0x1a7c29443e38d0e)) (q (w 0x107634685288817 0x14a221dc6930a51 0xcac29443438686 0xca619485288657) (w 0x14a2032c0650a51 0x16c294406b80d6 0x18e031852880b7 0x14a2130c2610a51))) (q (q (w 0x9ac294426584ca 0x9a6134852884d7 0x14a2122c2450a51 0x99c2944297852e) (w 0xa7614e852884cf 0x14a214dc29b0a51 0xa7c29442a38546 0x9de13c8276853f)) (q (w 0x1aba125c2790495 0x9e4355443d84f2 0x1c613c8070888f 0x7b213cc5991be5) (w 0x7b650486950d02 0x29f2225c2470c85 0x7b60f68d430ea6 0x18fc32182dd0495)))))))) (q (q (q (q (q (q (q (w 0x113e1a082a28497 0x4aa228c2690cad 0x4ae39c88d30e76 0x3822225c3df0895) (w 0x13143af80a71d16 0x2824000830909a2 0x4ae0958a7d0202 0x2fda184c6950495)) (q (w 0x136c4c888df08a6 0x4045ea88430a12 0x11761db850888a7 0x2824236c3cb0ea5) (w 0x7d41db845288df 0x1d3446387931156 0x23cc2b285970202 0x29c2b480ed15fe))) (q (q (w 0x114e504812b11e2 0x15c07f88531155 0x8e422986a1114e 0x23cc23783091146) (w 0x15a406280ed15fe 0x11540538a090202 0x2282053c12b11e2 0xbdc5098ceb005a)) (q (w 0x3fe02b823919a2 0x1064080c2690711 0xa141628b648613 0x98469242898512) (w 0x10645d68389087e 0xdfa162c3790242 0xacc115837f814e 0x23ba115c37f11a6)))) (q (q (q (w 0xf2c3a742b39022 0x29f21e5c79306ff 0x11bc53e4227844e 0x3a2c38c88f288a7) (w 0x29f409588f11412 0x7b422982270456 0xa7a113cd4303db 0x89a14fc269083a)) (q (w 0x1b4c6e0445396ea 0x23e047804488ab 0x3f5a237c3df0e49 0x293a23bc75707c2) (w 0x11e6000894d012a 0xcae19b832b057d 0x24fa245d05516c5 0x63a24acaed076e))) (q (q (w 0x103464b418f8bca 0x1d0451e849d96fe 0x129e51b8aed094b 0x3d6424380411285) (w 0x3fac686404188a2 0x1652228ca951256 0x147614487865a 0x25e424382268953)) (q (w 0x12fe06e81468963 0x3bec0a58111044d 0x41e08384be8223 0x12fe0888b49044d) (w 0x446088805f044d 0x89a00dc01b047d 0x36661c875d01b2 0x48c1c4420f841e))))) (q (q (q (q (w 0x39ac426423f84ce 0x1940a544c38af2 0x13161208a4e80cb 0x22621b1c0c906c5) (w 0x454261416182c2 0x132e23e892c8987 0x13361de81e71b25 0x1d4a1ecc3d90ea5)) (q (w 0x442984cf888e 0x426787810889a3 0xa8c0a0833304a1 0x2ae2128c43b04d2) (w 0x2e6444742838506 0x178a26dc75301d2 0x10140f644dd8ee6 0x29940f644059f32))) (q (q (w 0x45e288d689cb 0x13be0198bc489d7 0x9da27ac26908a5 0x46c5ba838505fe) (w 0x1914151427786aa 0x418217fc389070e 0x91c31844fb8002 0x9a420e82a28a13)) (q (w 0x253c1798c208547 0x21b422f42f38622 0x117e1348b108623 0x17c14b80db044d) (w 0xa5e071822681b7 0x50228cc05b0d89 0x22418c414185fe 0x34dc31186811222)))) (q (q (q (w 0x144407240898d9e 0x151c812857c81cb 0x98418342ff81ca 0x113a183c3d710ae) (w 0xc6603181df04ce 0x3dea1ebc5130af9 0x1dda28dc41d04ca 0x17942a1452387b6)) (q (w 0x1c9c356832a8a53 0x34113432b8e42 0x96612c80118022 0x25040998d4b0021) (w 0x41c08841338416 0x8c412c4107843a 0x91422a41119a96 0x17e02f822a8417))) (q (q (w 0x8c649d87b30c99 0x20da12cc6f5151d 0x24f222ac2670246 0xa6a297c1f50026) (w 0x2982169c38105a6 0x13b42ae4381867e 0x1ec05682cd05ca 0x16c08f8cb0815b)) (q (w 0x6a135c48504d6 0x201c1af83611a9a 0x76c04f87a51a16 0x1f044328679076e) (w 0x2f644728b0711de 0xb361a78be28037 0x10ba152c7710549 0x1862172c42b0026)))))) (q (q (q (q (q (w 0x1fd465d85d90ee2 0x22d40ee827911de 0x23bc02b8b4511da 0x1dcc14a427983ba) (w 0x20d214ac5e301d2 0x16c504434f80a6 0xe44078823086bf 0x23bc3e088650586)) (q (w 0x4fc07b804f0e96 0x1d2c47787f50722 0x14f62d780108463 0x44113807d0a31) (w 0x89a2a1c1fb0a83 0x2e42005c00f0016 0x1214635822708ae 0x3e48d857d08d6))) (q (q (w 0x23b445a82d914d1 0x38dc1d142d98e96 0x134406454580ae 0x45408084c28a93) (w 0x152e665856a8203 0x8ae48d8b770455 0x3ff474680d11311 0x342c1f988330646)) (q (w 0x1fd45838431013e 0x23bc47283fd10ca 0x76c1db874b0f4a 0xedc1da8282813f) (w 0xc8e2e48c9c8507 0xa21f9c419047d 0x9846d643fd90e6 0x15562f6848e8aa3)))) (q (q (q (w 0x2922adc53312d9 0x1b6c36e8c130aaa 0x276400840a58016 0x123c0e285ed0322) (w 0xf541f4841f0122 0x2c60981fb0242 0x1b1c2f68fe68123 0x7ec09085470126)) (q (w 0x9dc46341918016 0x17fc15084c0883f 0x55a150c5cd0a5a 0xb0a0abc5d70dda) (w 0x89a161c8650f82 0x1e841a34547815e 0x109c2be45558016 0x298c03b84811fd6))) (q (q (w 0x1de54a8c131cb6 0x294c09082c11f59 0x2b6c656842d1346 0x294c1be42c18016) (w 0x9a416083b31e3e 0x1cf4568841d0583 0x222c30488b910ca 0x169c2eb8527114a)) (q (w 0xdf653d8adb1056 0x25e41a181910a85 0x3fac29a82e68323 0x4002173ca951256) (w 0x34743ac86fb0842 0x1b542a98af50e4a 0x107413481ff14c6 0x268c656873d15a2))))) (q (q (q (q (w 0x173417383430322 0x109457781f50afe 0x6121a1cebb12aa 0xecc1d3818585de) (w 0x100465682d1166a 0x1dc210c9a30bb6 0x1384296906515a2 0xd0c1be84b309ae)) (q (w 0x1d7c54a8dd9147a 0x3aec4aa81f502e2 0x1de2cb8aef0e0e 0x14fc2d9871b05bd) (w 0x13fc25783a50792 0x3144e58b71147a 0x159c0ef849d119a 0x2b420efc00b15de))) (q (q (w 0x22e4432873d0582 0x149c452888b0c12 0x20ac2d38a3d0bae 0xb0653d8adb0e82) (w 0x7fc5318c130841 0x28f48328ad104d2 0x12cc26b852d1bb2 0x197454a8aef0e0e)) (q (w 0x25540fa81df00ee 0x400216fc5971d76 0x32b457a8fe51a26 0x2c57784250356) (w 0x71c39687868687 0x25e47d682270562 0x347456283431346 0x7fc53186d50596)))) (q (q (q (w 0x28f48328ad104d2 0xb7c160857f0e82 0x77c54a80770cba 0x5c43af859715de) (w 0x2c75d895503ea 0x2fb41fe8f4280ef 0x268c45886ef195a 0x172472d8a7901ea)) (q (w 0x2b9c2998adb0ade 0x2fb401440f589ae 0x2cbc7ee88b110e6 0x14cc0fa85db195a) (w 0x77e18f8ea8838f 0x3d40e389a31826 0x55c41584d709c2 0x29ec56d81710ade))) (q (q (w 0x37543248a9503ea 0x1d7c75d895515ce 0x175c13582e681eb 0x165c26b882b044e) (w 0x29ec56d81710ebe 0x77a0abcebb12aa 0x304c4bc81571cb6 0x28f407a84011346)) (q (w 0x25540fa8dd51bb2 0x3d657780771d76 0x3c02285210be5 0x48c242826b00b6) (w 0x9a422b856b144a 0x1d044398a3d0052 0x2b444328bed054e 0xb9c39e88b91162))))))) (q (q (q (q (q (q (w 0x12ec2bf85cd0c12 0x15bc54a853301ea 0x7d456d85f90b2e 0x1dc5738ebb12aa) (w 0x28942b3402995de 0x99432b8485008b 0x3f1c18086230aaa 0x129454a80290cba)) (q (w 0x165c03b8ae715de 0xdfa014c5f9084a 0x3d601480778f0a 0x2bac0abc0011441) (w 0x11ac5f68c6a838f 0x47c30485791162 0x17e454c8b530a66 0x11a20efc4570b92))) (q (q (w 0x15940ef81ff88ea 0x25620efc00b0f62 0xf640ef426583ea 0x73c30441df84ca) (w 0x15e423588910a66 0x42fc8b53023e 0x7d40ff84570b92 0xf640e7cebb051a)) (q (w 0x159427281c703be 0xa407a8ebb0f62 0x2b2207ac00b0b2e 0x199432f8a991c0e) (w 0x2d7407a41df95aa 0x26c43140298052 0x180204dc1ef0d86 0x3c5a07ac2691986)))) (q (q (q (w 0x13fc51e8101037a 0x37402f81ed1d3e 0x14544d181ef076a 0x8641f34101818a) (w 0x36420ffce551cb6 0x375210cc0cf076a 0x5641f342658672 0x395472d8b4c8583)) (q (w 0x268c06e810103da 0x3d446b41018a2a 0x2b6c54a809b147a 0x268c0f783b514f6) (w 0xd6c05d81ff0a2a 0x314080895501da 0x14544d1856718ee 0x2ee005897d15de))) (q (q (w 0xc0432f81d51529 0xce40f640f595a2 0x165c05d410181ba 0x18944df40bb8052) (w 0x395470381d58022 0xd6c0768d2f1cd6 0xc845ef42df90d2 0x13fa180caeb125e)) (q (w 0xed418087d1076a 0x7440de84c303e2 0x44c5a9814b1aae 0xf6402f80a708d2) (w 0x1dc16f847501ba 0x1ec42b28567018a 0x165c01480bb0002 0x2552014c00b0bf2))))) (q (q (q (q (w 0x3142b540779dce 0x13a42a98feb0efe 0x396c36c872b0a4a 0x3a940f640bb8b92) (w 0x4847d683370176 0x1d0451e826912f2 0x375420e807703ea 0x2ee0058a371346)) (q (w 0x10340f8c97903d9 0x268c05d8741147a 0x165c5778a370f3a 0x168c4be85f9084a) (w 0x2bba180c02915da 0xc861db831f995a 0x68c495826b03d9 0x3a9411341a38b92))) (q (q (w 0x37544bc81a304d7 0x268c5778741147a 0xc0457383b70642 0xa457685a312fa) (w 0x10942fc828a8347 0x68c23681a30052 0xafc1a983848053 0x298a0d1c00b1ea2)) (q (w 0x7b2165c9110596 0x4fc0648a9b0046 0x15bc3f7804d1976 0x1dba180c05714f6) (w 0x10c45cf9031062a 0xc0442f88b10326 0x1d044d18a3d12f2 0xedc0fa8aef146e)))) (q (q (q (w 0x1dc54a8a7b15b6 0x28f44bc83c68327 0x31dc5a38ad10e8a 0x25f40c9831f1346) (w 0x306a0c9c00b076e 0x2e3218ac2392046 0x159c062842903ea 0x167c0c98001076e)) (q (w 0xc7e2cb80290b46 0x3841a1c40d044d 0x28dc6c889811482 0x421a9c0c5076e) (w 0xd4c46288830bd6 0x1ec42b2856708c2 0x7d418f800b0002 0xa42d1859f0326))) (q (q (w 0x39c4a6431f8b2e 0x39c4b9435392ea 0x15cc4ac437d9296 0xf1e2f6851686ff) (w 0xf1c49980e712b5 0xc541be837f146e 0x159c22b80c506a6 0x41db87b10aca)) (q (w 0x167c0c9831f0016 0x64e01485970b46 0xb4218fce371171 0x169c293888b035e) (w 0x19f40c241af9056 0x14b41bd8b3505a2 0xdf620084b309c2 0x1e8421e90130ca5)))))) (q (q (q (q (q (w 0x1f3402e84068793 0xac566405d8802 0x203c48488231006 0x1ef4582874107cf) (w 0x1c1c02e830f030a 0x2b1433b82390792 0x2b440fa8adb0bf2 0x100454a8057084a)) (q (w 0x32b41d383b3074a 0x9bc51e43c995de 0x1e841fb865b068e 0x10941e482cb0c46) (w 0x2c54a8ad10bf2 0x160c2f9851f0902 0xdf40d784bb0afe 0x6ac65683b3074e))) (q (q (w 0x7d453d8adb0bf2 0x17245778ad112fa 0x15c2cb819315da 0x3d321e4c029152a) (w 0x1f42a980c50f8a 0x8e41738fd303f6 0x2b9c1658ac50cee 0x2a5402b81f5003a)) (q (w 0x2b9a00ec00b1826 0x19dc33e8ac50596 0x21ac78c857887ef 0x7ec03e80b3034a) (w 0x741d283f705ce 0x268c6098e5b18ee 0x25f40fa8a950792 0x64c57685c915a2)))) (q (q (q (w 0x129400585970052 0x25f40c98aed15de 0xc7429982d0803b 0x1d0411c83e68167) (w 0x61456287bd160a 0x2b9c02e82cb061e 0x15fc2c183f70166 0xe9c1be81af0976)) (q (w 0x176c65684010766 0x29ec56d819315de 0x3a5454a805703ea 0x1760148ad1003a) (w 0x1744d1800b1359 0x1fd40e5401d803a 0x419400e405d90ca 0xc74299861a803b))) (q (q (w 0x37e457340b38cda 0x2b143f98d3710c6 0x3f4c370813f0466 0xed40fa8a9500ae) (w 0x21a45a34185819e 0x5c409681850ace 0xa42cb801d1562 0x1b3200ec19315da)) (q (w 0x3a0c3898ee30dd6 0x21744308b8911ba 0xed418e85331bf2 0x3a1a0c2c66d03de) (w 0x268c1e381af992a 0xc545628aef0a2a 0x3aec4be83b508ae 0x3140808ad115da))))) (q (q (q (q (w 0xa42cb85670aca 0x7600e89550326 0x2af428a83c71335 0xed40f78b9b15aa) (w 0x17240628fcd06a6 0x43d885650ace 0x2a340058533063a 0x456780290b2e)) (q (w 0x103412641cb803a 0x25d2168c001036a 0x2af456a82d120de 0x4567831d1c0e) (w 0xa42cb81cb05a3 0x74000819315a6 0x40c98ad30fb6 0x1f8456441cb803a))) (q (q (w 0xb8454c8e07061f 0x159c575845706fe 0x165c39e81710aca 0x6142328a9686a7) (w 0x166c0f78bc7158e 0x25fc4f885650b42 0xd4c2cb8a7f15d2 0x2b242328a9886fb)) (q (w 0x7bc2b28bc7030a 0x2bac2d0859b076a 0xdfe2cb89811506 0x6121e4c001099d) (w 0x264c4ad857f0b42 0x1d841e483c71996 0x115c3d8831d0fc2 0x39ac09682ab0aca)))) (q (q (q (w 0x29c089857908fa 0x2c2cb856701ba 0x26841e38ac2830b 0x25ec1da8515062a) (w 0x159c22b82df030a 0xdfc00087b10aca 0xd4c1be800b0b2e 0x740c98029195e)) (q (w 0x1a5418741858396 0x159c3a68457018a 0x1cf43838c7b0aca 0x64c00e81cb030a) (w 0x159a00ec5970052 0x2aba014c00105be 0x2ecc82f41858b7a 0x7400081850327))) (q (q (w 0x1541e38996830b 0x72e1db8949155a 0x233c23f80551295 0x72e1db856f0396) (w 0x72c55d88cf1591 0x85466089248397 0x44440f8a8d0cba 0x20fc5c38d0f0f22)) (q (w 0x8e418a8367155e 0x159c22b80c50396 0xedc00087b10aca 0x72e773846d0016) (w 0x266a10ac3151591 0xedc39e894d00aa 0x5426c88c28557 0x17842f38ccb0556))))))))) (q (q (q (q (q (q (q (q (w 0x115c06284fb0bca 0x43d885650ace 0x2e940e5800b174a 0x165c0c28ee70397) (w 0x56c1134185803a 0xfa40fd81a50a32 0x9da155c07b066a 0x75213bc0010012)) (q (w 0x34bc7358e0708c2 0x159c1ad886901da 0x165c0eac0010aca 0x2af218ac185061f) (w 0x38542f285e11996 0x1cf456787b10aca 0x45d98ba51d16 0x85219ac00b09f6))) (q (q (w 0x178422b80c51996 0x1ec42b285670bca 0xcd44c08ad5076a 0x85600584fb0002) (w 0x89c309805f1aed 0x1ec42b3875101ba 0x13ec10a83358016 0x742cb8185062a)) (q (w 0x1e2c0ca8110830b 0x3a1a0cacda90692 0x2adc532819500f2 0x2bbc6ea801d030a) (w 0x3a4c6184215830a 0x27fc4d180ab0802 0x61455b83b70b2e 0x8545768e87003a)))) (q (q (q (w 0x119c43740ab830a 0x6140558aee842b 0x188c1cc81ec8157 0x16c113431587c6) (w 0x18742a7818e8693 0x2aa1a9c78b0b76 0xfaa055c5971dce 0x1544d1435b9a26)) (q (w 0x33c1da85e715de 0x28f202ac97d12aa 0x2adc1b3c74113fe 0x421bec185003a) (w 0x1e2c2b881670a52 0xdf61be849482cf 0x86451e8eb50bb9 0x21a42b342199346))) (q (q (w 0x4341b3821886ff 0x2ac02a897d12aa 0xdf40c2801d156e 0x2ac4be8955019e) (w 0x4360c28aef030a 0x4043ac87050655 0x4946d4853709ee 0x18442f085e50f16)) (q (w 0x59c0c786d506a6 0x63c2c282bb0016 0x1920b3c42502ce 0x99416740658436) (w 0x434055859702ce 0x59e00e8185156e 0xac3c1850f01a9 0x216c4008b17036e))))) (q (q (q (q (w 0x274c06580d302ea 0x268c0eb84011862 0x7455b85c90bce 0x43409683b515b6) (w 0x25f40b38aed0b4a 0x4340d781850156 0x6e44dc401d830a 0x5f40808ac51b86)) (q (w 0x75c200873d15a2 0x17942f085e71346 0x2bba015cae7076a 0x227200ec185003a) (w 0x2ae00e800110a6 0x208c3e08b0701fd 0x22e445780d10192 0x14d459d877f1092))) (q (q (w 0x239c000889c8197 0x77409440d3803a 0x5bc5a840d58bb6 0xdea07fc77d09f2) (w 0x7444e410d80a6 0x35444f41678002 0x381c1e38c3f18e2 0x354546416f8b2e)) (q (w 0x784510873d1336 0x3aac0628001081a 0x5d62cb8567144a 0x1cf456982091579) (w 0x40ba816f1442 0x3142b284570f62 0x2c2cb81d50ace 0x34c0b380012082)))) (q (q (q (w 0x34e0008d7d0156 0x50c49481f30219 0x24940f9828e821b 0x4086873d151a) (w 0x35f4000904104c6 0x2d4c27981fd0a9a 0x11d41df84690cba 0x13bc06983d90ea6)) (q (w 0x172422b80c5144a 0x1ec42b2856703aa 0x59c000801d0b2e 0x802055c00b0156) (w 0x2c20c812103fa 0x4361e0823481a7 0xd7c0d280b90351 0x3d6412280ad00f6))) (q (q (w 0x2c109833f0702 0x744738a5a815b 0x59e15b8ac88173 0xba43c9874d0cba) (w 0x159c062856508ae 0x774147416f8b2e 0x29d44d38aeb1532 0x17240008e07078e)) (q (w 0x3142b284570f62 0x59a0bac00b0ace 0x5bc0ba8aeb03be 0x15942b38457018a) (w 0x2b5a0b3c0010b2e 0xa6c35f88bb0a66 0x5454c84ef1d56 0x77c01d8af11592)))))) (q (q (q (q (q (w 0xf2c23a8a2515d6 0x159c0ea83d908ae 0x59c00ac0010aca 0x2e44ac859714b6) (w 0x2ac55d80ab003a 0x12041378ca48157 0x1b6c531873d15a2 0x404c1788477068e)) (q (w 0x2c2cb8a5707c2 0x14445ee8cba8173 0x230c39487f50a26 0x59e324862d0d5a) (w 0x59c5688cdb0955 0x268c53181dd0dfa 0x2ebc32788930382 0x1af41f0901308ee))) (q (q (w 0x2a5471d875905e2 0x59e0058ac5093a 0x84c6cf89bb01fd 0x10d44958e05144a) (w 0x59c57384f91802 0x2e456282390cee 0x1af43978759152a 0x11dc1788e3b093a)) (q (w 0x295c55b859707c2 0xf5c1e740b9803a 0x1d5c665855f01ca 0x1b3c1978bf11b72) (w 0x2c00e85970916 0x11ac2e483c481cb 0x2b9c630812901aa 0x1fc45c4887b01ca)))) (q (q (q (w 0x2a5402b813f0fda 0x39600e8a570092 0xb7a07fd01d1529 0x59e2b385650fa6) (w 0x33c0728ac501fe 0x165c05c897d03d2 0x2c0558955156e 0x267a05cc0ab1d0e)) (q (w 0x1fc4458882b10f6 0x4fc18085cd0bae 0x15c53d8adb0252 0xaba072c0d50cfa) (w 0x22c0f28035056a 0x2941cf8deb0d76 0x25e407281f31256 0x3544d1841903fa))) (q (q (w 0x5c4573875f0b2e 0xde400e8a5707c2 0xd6005849d152a 0xf1c2a58ea103d9) (w 0x2cbc4d18c1312f2 0x115c6ed887b1166 0x165c01a80c50ad6 0x2a54299867d00ae)) (q (w 0x7a01acae7093a 0xeac243900109da 0x22c0e68e5b00fa 0x7cc4958e05073e) (w 0x7f44bc815d01ca 0x3544d184190242 0x5c4573875f0b2e 0xde400e8a5707c2))))) (q (q (q (q (w 0x2c01a849d152a 0x21dc45d8c2a803f 0x3142b584571bb6 0x19f401a8ac5003e) (w 0x165c24e8a9500ae 0x255455b8e8715ce 0x2ac00e80b920aa 0x21ec2358016803f)) (q (w 0x1f943f88ea910da 0x4a409f89a30b92 0x15c33e853301aa 0x2b6c3138049152a) (w 0x1f8c0c4401794f6 0x15c09484bd1fa6 0x59a01ac0cf03d2 0xd454a40a58016))) (q (q (w 0x2b1470e8239014a 0x7a453d8adb002e 0x3a1c4aa897d019e 0x2b9c00f897d0b42) (w 0x742cb80b920aa 0xbd200fc0ab156e 0x106c2224035864e 0xd474340b983fa)) (q (w 0x2c52b83e1068e 0x3f1c2ed82e681ab 0xc1454a89a303a2 0x127470982f913ee) (w 0x38ec39782f107c2 0x165c06a8e870016 0x8aa06ac01d14ae 0x2dd2072c41907e6)))) (q (q (q (w 0x3d407fc31504d2 0x3944d185db05ce 0x2adc056892b03e6 0x2b60248ae707c2) (w 0x175c750838f1055 0x29ec56d85c90b9a 0x2c944d5854081eb 0x165c0568e868253)) (q (w 0x7406a905514ae 0xaac09440ad956e 0x20b4609833f06be 0x4a600581fd07c2) (w 0x3d40aec1f305cd 0x165c08f81291256 0x304c0b8875f156e 0x20b41138a951f8e))) (q (q (w 0x3d62cb83e103fa 0x304c07a8e550581 0x2dd47f840f58016 0x1ec134800f034a) (w 0x1cf47ac841315a2 0x2fb43a08a3d0702 0x2cbc17388b10426 0xf8454a85331f8e)) (q (w 0x268c0ee85db15ce 0x165c07a84a50016 0x2adc06a905514ae 0x3a03dc0ad003a) (w 0x37ac56882e304aa 0x1cf47ac8413086e 0x99c091823f070e 0x2a5457383e10012))))))) (q (q (q (q (q (q (w 0x20a2004c00b093a 0x100c0d683ad02fe 0x26244f082d50812 0x33b4027804b01e2) (w 0x176c06781e90efe 0x22e43ff87c10fea 0x7fa056c533165e 0x39451e40d58016)) (q (w 0x2b454a40f58e82 0x268c3a08a3d014a 0x7452b859701ea 0x166c2d08a7b15b6) (w 0x255400f807b12fa 0x2b60558ab715ce 0x1b9c53182690955 0x1cf4385865115a2))) (q (q (w 0xd43ac86bd057e 0x9f43bc877d2026 0x2cbc45988dd15ce 0x9a46ea40f58016) (w 0xe946628388823f 0x28f47ac803504c2 0x33c55b81e90e82 0x255400f807b12fa)) (q (w 0x2b45d785cb20aa 0x740558a570b2e 0x7e0558aef0016 0x9a41288b751395) (w 0x396c40a8a62806b 0x84c60984190242 0x20b450a81c880f7 0x34c51e40ad82b6)))) (q (q (q (w 0x295c2ed89a30e82 0x48e2d1897d003a 0xf8c3118399044d 0x2a547e382e68253) (w 0x9a45ba8129006a 0x268c0ee873d15a2 0x1d0451e80d3060a 0x7452b85970246)) (q (w 0x2bb400585a312fa 0x7f408c80ac81a7 0x9ac56840ad8016 0x268c05681238e7a) (w 0x25f4094c5c90bb6 0x2adc00f8aed0b46 0x165c00e80ab14ae 0x25c0c681c482cf))) (q (q (w 0x15ac3818a0d0172 0x12142f683c70cb6 0x2b44752862304e2 0x7f42cb82270e7a) (w 0x10642d1897d12f2 0x25e090801d14ae 0x11141cf808b0729 0x29cc60083a51256)) (q (w 0x2b1470e86bf0472 0x7f420c8121012e 0x25f400e8a570b2e 0x25e0058ae70b46) (w 0x19f4299884f0ad5 0x5c54a80c500ae 0x1bb444240178092 0x8f44248fb51312))))) (q (q (q (q (w 0x246c5a38a950a66 0x387439e86bf15a2 0x268c0ee8017158a 0x59c3a08a3d012e) (w 0x167c53d8adb0b2e 0x34c5738aed0b32 0x2adc4aa801f0f32 0xb1474340178156)) (q (w 0x295c2ed89a303fa 0x25e2d1897d003a 0x113a05cc1fd0589 0x11ba069c267006e) (w 0x9a42338b79011a 0xe84130863702c6 0xd545ba89830ad6 0xd0406981ed01c2))) (q (q (w 0x9147ac416787be 0x2c133823f053a 0x147c289846e82df 0x15ac1d08a630c6e) (w 0x3841aa898302c6 0x15f45a9816f03da 0x1241ef8d1d02ce 0x2afa0b3c3410172)) (q (w 0x5be54a892b1fd6 0xb6c0b782130145 0x34c14d8f590cba 0x8fc235803d006e) (w 0x3474113857d04ce 0x28f405c89a303ba 0xde00583410e82 0x2c01b8b710ae9)))) (q (q (q (w 0xf741098880806f 0x359418c8226807b 0x28f405c803716a6 0xde1a08ab70e82) (w 0x59c01b811f16e9 0xd0404b8741147a 0x25f400e8a570b2e 0xde55b8aed0b46)) (q (w 0x7452b85970251 0x3a9204bc5a312fa 0x3aa2051c2cb0bd6 0x1f424340d39fb6) (w 0x4a600581fd0aa6 0x396c094815d1255 0x1d0451e841901a6 0x7f40518ad10cda))) (q (q (w 0x28e63b8049152a 0x38405683c70ad5 0x32a051c0a303da 0x2a52065c05103e6) (w 0x4a449580cb171e 0x2b6c0918e5b044e 0x25c0518ac514f6 0x168c4be8017006e)) (q (w 0x295c4aa801f15da 0x2ac2cb8ab7003a 0x396c27983588147 0x2b40d0872f0e62) (w 0x25e40ad81650186 0x7f405180e10232 0x25f400e8a570b2e 0x2adc00f8aed0b46)))))) (q (q (q (q (q (w 0x33ac14440a38156 0x1d0419e8a3c8187 0xe620adc0ab0247 0x1cf456886810c46) (w 0x1c920aec741147a 0x18d431b851f0a26 0x15ac1d081c10a96 0xd544c1816102c6)) (q (w 0x34740ae81ed01c2 0x5760058741147a 0x130441088b50bb1 0x344064903f0f52) (w 0x2b6c011873d2036 0x8e43a081dd14f6 0x248a0b0c67700ae 0x3840b185f30a42))) (q (q (w 0xd140b081ed00e2 0x1234065892b0426 0x28f468e8a7b15b6 0x2adc4aa89a30e82) (w 0x32e0b1815880e3 0x15e42068c9716e2 0x2b1468e8071152a 0x28f40ad8b5302ba)) (q (w 0x295c2cb80a30e82 0x25f42cc859f003a 0x5c01b80970b46 0x2adc4aa801f15da) (w 0x2ac577800b0156 0x67403f8a3c802f 0x17842f28536803f 0x353440888fe806f)))) (q (q (q (w 0xf0c2cb8037158a 0x7452b801f15da 0x5c4be89550246 0x3a7c512407195ce) (w 0xe6422940978ace 0x28e1f1862304d2 0x2ae40f887b050d 0x165c0adc8c10089)) (q (w 0x1cf45688741147a 0x15da038caef00e2 0x5862cb815d86fe 0x4420b1c00b1859) (w 0x1e5c0b08165842e 0x1c400e8a57002e 0x1cac278856482c3 0x1e5c2cb8ab1083a))) (q (q (w 0x153c00e8a570682 0x5c0388161031e 0x8e455187d882c3 0xdc3088ac50d5a) (w 0x2bb44aa8ad102ba 0x14a4088897d003e 0x116c01041678f2e 0x3c407b87a900ea)) (q (w 0x1fb440d883f026a 0x2b1411c8a5f049e 0x178401b874107ee 0x24ac0b3864902ba) (w 0x2f9c4d181d115de 0x33c1e181330222 0x2bb453d859712fa 0x58402b8797003e))))) (q (q (q (q (w 0x295c0388125152a 0x5944aa8017003a 0x7452b80710f2e 0x1c61878021802e) (w 0x18842d68ed70021 0x1e54038821704f6 0x5e00b85970042 0x126a038c00b0f61)) (q (w 0x5e010801d002e 0x3740f681091d21 0x295c00b85970ace 0xfb47354021803a) (w 0x15dc2c88a6280eb 0x25424d415d9cd6 0x7400b802102c3 0x10dc1bf8388802f))) (q (q (w 0x8cc1b283a501ea 0x88419f835f0536 0x3f1c2998b75019e 0x3944d188b90f82) (w 0x2a54619826915de 0x7a400b80ff006a 0x28f4573895512fa 0xc6a00ecab71bb2)) (q (w 0xe1c1c48731024e 0x4dc23580ef0afa 0x3f1c5738feb08a2 0x37ac1c34021952a) (w 0xe9435482dd1a3a 0xd7c14d823306ca 0x2fb400e8021067e 0x22e445887f50f82)))) (q (q (q (w 0x3fc01a8a951866 0x2adc0f48ae7002e 0x2dd44aa897d019e 0x2c6ec8a3d04d2) (w 0xd445a8f80803b 0x5c5e580a311fa 0x745768ae703d2 0x25f455b8dd9147a)) (q (w 0x2a5200ecab112aa 0x23c113416787ca 0x2fb4010835f1a3a 0x30cc45c88b10fea) (w 0x3fc5ba8035152a 0x12043a08a3d04d2 0x2b9c00b839d15de 0x2adc55880cf03d2))) (q (q (w 0x7600e895512fa 0x12456286bf02a1 0x33c0f4801702ce 0x74010caed0786) (w 0x2b9c55b895512fa 0x245128b7e803b 0x375407f8fc701ea 0x268c0d388b117da)) (q (w 0x127454a80e50a66 0x170c5778dd9147a 0xf845738ab7002e 0xccc19381a28013) (w 0x2552047c0b90242 0x2b12004c01d0012 0x2bbc05185db1e6a 0x2ac40ee801715ce)))))))) (q (q (q (q (q (w 0x376451e808f1346 0x255400e800915da 0x15442204009956e 0x48420c801d8712) (w 0x2c00e40b98016 0x1b5c17f84b4803b 0xd0400e8f590b96 0x3474005842520aa)) (q (w 0x109482a80b90442 0x760058c030682 0xfcc709835503d9 0x268c6718aee81cb) (w 0x28f400e8aed01ca 0x25f455b8ad10e8a 0x2e4743401d8012 0x2bbc1a0842520aa))) (q (q (w 0x16c22940b98012 0x9a41518c030442 0x2e4743800b0682 0x76004801d15de) (w 0x33c00e8bbb15d9 0x7655b895512fa 0x34741138267070d 0x65c0c587e91306)) (q (w 0x11047ac85cb0dae 0x41546ec8a3d1806 0x241a0842507c2 0x4202dc00b003a) (w 0x323a05cc5c10b62 0x2a544958feb0a6a 0xebc1e0882881cb 0xe141aa822681eb)))) (q (q (q (w 0x107422f40ff847e 0x2cd439e86e715a2 0x4dc07780ff07de 0x176c30488b90fea) (w 0x14d404789a303ba 0x2a54577892b1fd6 0x9a468e8b1081ff 0x1cf43738ad1083a)) (q (w 0x176c1c083ef02e6 0x4de577808f1346 0xd603680351ba9 0x1bcc1d2813701fe) (w 0x23c4d181dd15de 0x21404e40ff802e 0x26243e380f50032 0x2a547f585350912))) (q (q (w 0x24ac0ee8a7b15b6 0x4dc07f803501a2 0xe9445c87f50fae 0x5c37981a7161a) (w 0x23c4d185db03ba 0x2d4c19e401995de 0x376400c8a3c806b 0x2400e805b15da)) (q (w 0x1932004cab712aa 0x3cc02787b307e2 0x270c161813f01fa 0x1fd4432853303ea) (w 0x2bba00ccdd11172 0x2d44b1401d894a 0x270c09f82eb0726 0x3bac2e881830862))))) (q (q (q (q (w 0x16e0fa83b5019e 0x150419483d516f9 0x304c155848f0bda 0x21600581fb0b86) (w 0x268c04282d715d9 0x1e843d980af01e2 0x7d453d8adb054e 0x22bc58388b910ca)) (q (w 0x2adc5738a951ba2 0x13c577801714ae 0x3944e1813f004a 0x1ffc02d897d03ea) (w 0x22e443287f50f82 0x2a5457385331ba2 0x2b6c53d8ab714ae 0x7c44d14085802e))) (q (q (w 0x8c025813d01ee 0x1ecc1538aee811f 0x21406880c9011e 0x16c4be8a3d03ea) (w 0x21943fa87c10ffe 0x2b9c2998dd11172 0x29ec55b8a57152a 0x82042c01715b6)) (q (w 0x2bba010c9551cba 0x2b9c01089a30a2a 0x18143378aee8043 0x23f42988865116a) (w 0x1afc3b58c2911fe 0x1245768ac5076e 0x29ec56d8017093a 0x2adc52b8ae703ea)))) (q (q (q (w 0x28f4042802112fa 0x25540048a571bb2 0x26c5774021956e 0x295c1da8a7b15b6) (w 0x2164aa897d019e 0x3bac302902f1d59 0x2e2443188b90ba2 0x7d43f687f30fea)) (q (w 0x2d43fd408f876a 0x4fc012804f1536 0x7d428a808f2006 0x15bc57780cf076a) (w 0x295c53d8adb002e 0x2554004897d010a 0x642012ca95156e 0x3c41a740859826))) (q (q (w 0x10bc09c813f05de 0x5cc45c88650fea 0x10042ed81a70766 0x36aa04dc1f5195a) (w 0xfd416185cd0bae 0x23fc61a8c0d07fe 0x2bb41db876717aa 0x39404d89a3010a)) (w 0x7d453d8adb002e 0x4dca950e0e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,131956295262361),(2,127008962437172),(3,1135030266030686356),(4,614085967264416265577876070440),(5,163),(6,119860593524871),(7,3657648922017227914116842937856076462179491913),(8,14631420108),(9,100609676443681),(10,41875732731974763431904921409145970728),(11,118205553811509),(12,153825244086829870207533310045100764766228),(13,20771641885507840472476410611734143001),(14,9335169512215611154552),(15,1139547060267655288),(16,614090803299835196613148975144),(18,5030592243830356320062987894693928),(19,4612194980714175078429),(20,76473745560084128648593461),(21,2765619113079102261628190144705433554909569053),(24,34155880939179279103795225),(26,74961665925838662819627128),(27,1031448024693047511),(28,1117018615159128116),(29,1351806),(30,8117436682278578372753),(31,12953264180),(32,315820422545363654568992668773513369501736),(33,4361213296113865554113411311640601),(34,131956160569478),(36,136354811420792),(38,10330415394599735599109),(42,5030594722128839932375007329001525),(45,239480565333900706056205646789254539095684950496878617),(46,589390163151597349977310011418315700977670),(47,689131016530862120),(48,15369576601),(49,110510113611816),(50,1013394038865403944),(51,10201538584),(52,72543998754043544495996980),(53,110511187370024),(54,16175112393),(55,314474552489378214395135647773),(56,14899970263),(58,1117010918980657272),(59,1117013664404013080),(60,1080990918591832210),(61,42041865936655549325629360099625672824),(63,139103321989303),(64,62871669612204502599975048),(65,14362329209),(66,626470505591958398355360587816),(67,12214845561),(68,9335137995816192106548),(70,8486484173537817460935),(71,382498484063743524635001208446674190704665),(72,626470505591985433147398660241),(74,16711688345),(75,1080985971125313693),(76,11806767449630455439392),(77,185597648167743390811890323168401192679747871681224724),(79,1393961290185095814482701465898801829138128921),(81,1040457422433869864),(82,626464158731486499539558531125),(83,1121514514514231349),(84,2576106207839370768051042945015828),(85,70620065061555931141512658512138018824),(86,67103500524384384827236499),(88,812155160528571360374599917589),(89,2576145825246059586588930526748704),(91,125907571359796),(92,14832746653),(93,191584598571154016922915307303502332831093277986299944),(94,1008893188419747873),(95,1040457422702567571),(96,64683361083513238974857248),(97,284377895766299540824219170094193011852618574971666440),(99,8052879214241725106751337570443287),(101,35727140495990805629542998734246412435),(102,21103786600415720133422095515993243679),(105,549710364216100123086391787655),(106,9335169512215611170936),(107,136354542985398),(108,968374535937302681),(109,1049422835011190824),(111,16711352344),(113,10000425012),(114,5030532801247085578852962087936020),(116,10268876852),(117,10537312308),(118,702645114753925173),(122,14610384314609596538926),(128,1040449721691447416),(129,19647332235236435579535368),(130,1121514518138265747),(131,1013416031312617512),(132,968380035038912647),(133,5497674726697110544392),(134,11363757328498583478292),(136,1153054010859249824),(142,109959283499049),(143,9150409311109491130408),(145,1117014767808012408),(146,15101255881),(147,131957436178623),(148,596753597419666449476697071751),(149,10268852358),(151,1814684250760838246568048957738652370049526488246761095172),(152,8449478085502699847732),(153,9445818456958974828703),(160,8560113500202573299752),(161,131948912115776),(167,122060220416149),(169,1589788262325731336),(170,138555177050236),(171,136905304825968),(172,8043748802220925706402),(173,8855477607855216320669),(174,9150553446640411394168),(175,1004420928095117408),(176,16711360576),(177,1085491218207924381),(178,9445818456958974828701),(180,138548733771828),(182,4503234731599910820776388678795406),(185,38387453493361539474243616),(187,1121520016971981000),(188,8456699959),(192,277331515718263861816842534956),(199,9150598493086072537208),(200,596752993325646487640027045928),(201,139104931864672),(202,1139543211977138333),(204,7342628389138921070644),(205,10604044318),(207,309519164669266573278274854934),(211,12987079838376688607257),(216,711654513232584737),(217,1802309),(218,139098758103153),(221,136899667681308),(225,16644489343),(227,16712073328),(229,5111783780758637952116617627836469),(231,189339823199352568295509468764551143623380731632820264),(234,9187469458833348427829),(240,869295344537821319),(245,11806479192864413949969),(246,9798991992),(251,118211392823431),(261,1085494519158644776),(263,968380035038945433),(264,1040437629077045423),(266,1031448024155988103),(271,9445872500154503274641),(273,8855405539813670256793),(274,10067435641),(275,1196166),(276,12214845543),(278,100615985487958),(279,1121514518138241171),(280,1349348909755331459756506900521918566605463572),(283,89464348029149190027550728),(285,1603336997580382213),(288,15503720512),(289,819739251532431414),(291,125905154768936),(292,125905692565556),(293,8560320698773867503657),(294,126456052047974),(295,11363757328497979400217),(299,2150190453584585897409895756611588),(300,13577884612119143186529),(301,139101375537204),(302,89464348038143194538647559),(303,103365100068916),(307,100616522227752),(308,127005875298344),(313,136349643431960),(314,7181353014),(315,1121514516997365801),(316,62642404865037224442543075635033792537),(319,89464348029139843910148101),(320,4612100378732580282393),(321,8264830448545787519029),(325,1135044011402985664),(326,136899399245848),(328,576949578293925116660155621526),(329,100066027954204),(330,1157564206884790324),(331,10000318516),(332,123157516968032),(333,792724804889280552),(335,72846303851798961427906600),(336,3568292112821534112499934936021202642653323305),(338,479138343962291096286975437379767795712031),(340,7674561691126296838279),(342,14764515349),(345,1697925782552420377),(348,1121518367436030152),(350,139104931856480),(351,102266259734690),(355,212947147625596995554257289220),(356,1040449723704950919),(357,74962293187207959471120504),(358,124259512311860),(359,1139542662220816518),(360,344407132413681594012344557608438627475497),(361,472950223504239066627131375656),(364,168800160716414663565062855432639248334876),(368,279805582297348167637781389332),(370,792336938111085706143752126505),(374,72543445239125842886565940),(377,7464659632430172956683038963916841),(378,9445602263833748308143),(379,89464237222577361268318233),(381,1040432130780553366),(382,824246703410585736),(384,4694644460124645657898445909361069696043171865),(385,1139534415212847257),(387,7121294493397645951016),(388,8523265057397880832040),(389,4464580457792821952520),(392,1787984032748314628),(395,14610330271413866733609),(399,7159948101264211158555420273057800),(400,74958013042610722180603935),(401,8227810860157752311837),(402,257520848090887012944982867976),(403,106114751782952),(406,544751954487240799467821211788),(407,9335137994714264248482),(408,8560329705973458960519),(409,106114751766568),(410,75263934296753961213272104),(411,132503030833192),(412,127008022667399),(413,16712081637),(417,118210990366866),(420,80274080735272),(421,8855301951524279926928),(422,12282388532),(423,18610672720312785016853357644136726537),(424,12013690932),(427,76473118411319672397496521),(429,7084410015747748888629),(431,1080944184649654312),(433,1387137824704372755),(435,9150598488684267298936),(436,96718677764131256136867865),(437,8449478081103243952180),(438,118209782145150),(439,103366039732276),(440,968374536943902772),(441,97867541938228),(442,846774597487591476),(443,103365100077108),(454,8892371093253386739848),(456,4464580457792821968916),(458,477898356109135971996419629198),(459,1117018616031264820),(460,8560329705974398378119),(462,139104328851662),(463,66497856770734981546819697),(465,4464440851152645595156),(468,14905446628856040898589),(469,507612242114533902785096851569),(472,1008892088639037473),(476,3568292112821534100119627774984186879459794973),(477,37782658519626953905217568),(483,1031446924644360351),(484,1121528263913046057),(485,136905372475432),(486,9445602249538486378641),(488,136904835899432),(489,1139514621251829812),(492,16711753768),(493,139101174472756),(497,128108608659496),(502,1117010915356762232),(514,7932924208294323699832),(517,128108474212392),(518,118210990366855),(519,869299739899117598),(520,136354877866039),(522,206716306792489),(526,132506789404712),(527,8486470648440585961513),(529,34155733486817281222803473),(533,96718677764131257546350633),(537,16711745608),(540,932355636938809479),(541,128108608430120),(547,8855486620552901754921),(548,123709756727446),(549,8892362092100639424552),(550,10469826588),(553,118209782268038),(554,968374534258720808),(556,120410952949910),(558,38388006873149807222235168),(561,240188780772654411993527296020),(566,16712081448),(568,626470505776470892131495706781),(569,12027736550504854511622),(570,16711983144),(571,1153060607526183069),(572,136896043286552),(577,15436283928),(579,36557989103176568615828316027817656455),(580,10330613570575056158737),(581,76473450452714096868393024),(585,15436611648),(587,940933566386292390880713711624),(588,279807697917532493240246542368),(589,16711680064),(591,1753209),(592,309519165776233375327597371445),(593,16711950460),(595,41210429085096527986315392240459358239),(596,1117019716550574132),(597,8781690634858913194150),(600,36557989103182915550172773825767415948),(602,1139547059999326328),(603,16711139383),(604,8855446076609772716231),(607,855784545253007506),(609,8486470657790193361049),(610,12885737536),(611,1139542662489784526),(612,120410952949913),(613,118210989990023),(614,37783101282017119312257049),(615,9187559539077065277481),(616,1121521664964173865),(617,126035128889807458126962729),(618,9297717512285737893918),(621,1121506270660206644),(622,1157564205139959860),(623,125357748592692),(625,13429734148748914237484),(626,139098758103160),(627,31133418915280303409061913),(629,9187446932589075677321),(631,14429528199),(634,1040449723704590376),(637,16711942240),(638,16711598134),(639,38385793119740276307656724),(640,15302459540),(641,16711598207),(643,125357748543540),(644,1031424929914322984),(645,9150584977888203759736),(646,19949194611138482535448580),(650,4685909879623765975069),(653,1085494518957334568),(654,126457260597391),(657,9445872513899807907892),(661,1387190607235522613),(663,5608247083309310836769),(669,9445872508951535780027),(670,139103053660364),(674,71946919700934206938922365670058623001),(675,1097747),(676,3122269042073628697510251163484095463016357913),(683,9335137974920974434463),(685,7464241205069784993407111455580201),(694,15100780596),(713,932334193576419462),(724,1139536614907371670),(725,7647018130937722546051923184918536),(738,7646782891502649991184493312344096),(741,1139543211641413805),(748,12986944720490987782175),(753,14765203508),(759,103366375276596),(760,257506036793989633953746829320),(763,1387177408263856153),(765,2576123542324171682469133957726216),(788,532345652543052176969934569497),(789,532348372884477288111176679449),(792,100616321007668),(793,107599010140684363212816420),(807,9335137974920974426269),(820,100617059221556),(826,16644751446),(836,124807187562548),(839,16979828788),(840,896314743211597958),(857,100615381483572),(860,279803768724151291762180300820),(861,7932955736241568268423),(868,13429734148748914294828),(881,1139516820879081524),(889,38388006895682649101434911),(892,104465886666804),(908,8412152194057900466201),(910,15100780697),(911,118210788794515),(913,16980385813),(938,29319661219451688064376857),(941,124259512311991),(942,968374535937269895),(944,38387564200849226951163935),(946,1711436585125765173),(949,14020088505352482988085),(952,12987070831176427577376),(954,14362280022),(960,12987079838376689000521),(979,1135030266232430748),(981,106390084321065883868045337),(985,1823994134176776196),(988,12986944728737727979552),(989,229252201357332),(991,3514653),(992,3547445),(996,125909182554260),(997,16912449591),(1000,126456052047926),(1005,16980582641),(1006,4612172442925433061408),(1007,38388006945207401125765145),(1009,122408425186410819356295234),(1012,1153060608666992819),(1013,100616321081396),(1017,3514649),(1018,3547417),(1019,14428987415),(1023,3547421),(1026,111225787599528250737033264),(1036,72846082535909921343668276),(1039,3481897),(1041,3547433),(1043,584376917884796147473044504628),(1044,1783483730447679532),(1045,307041169708493860410606764060),(1048,14942340130748496445506),(1052,1711473419906539573),(1053,84631559597455950127243272),(1054,4612122896730717134873),(1057,38388006873149807557607455),(1061,136903559995478),(1066,16107044919),(1067,869298643609600052),(1068,1139537709519003701),(1074,3547457),(1075,127008022642823),(1078,3252549),(1079,123709488201863),(1084,1085494519158644788),(1085,3481929),(1086,3514697),(1087,12617670708),(1089,118211393167519),(1090,14610298737421724516418),(1091,12214657078),(1092,15436529718),(1094,864791743836618804),(1095,100616321048628),(1097,1139543210634780829),(1098,34155881083301065054822429),(1099,1884215),(1101,14362337366),(1108,881519697280694527320983674912),(1114,3514721),(1117,3416421),(1118,3449189),(1120,127008022913159),(1122,15436333086),(1125,36572699452641923228180500),(1128,131956228079773),(1130,16711860310),(1134,3481969),(1139,16980582593),(1146,229256563753020),(1147,9335020885730118615199),(1152,16711950529),(1154,38387859393790403114426393),(1159,107599010140683813456879657),(1160,1085494519158989007),(1165,131955825238167),(1184,9445746393866707402911),(1200,1753174),(1212,100615985537171),(1217,968374535534575763),(1220,14647012049144898576388),(1231,871608923411475771952847912968),(1239,4464440867097980248089),(1242,1878069767647240212),(1245,7932969247040450379935),(1249,29319845686869884097708052),(1250,1013428126947205273),(1254,1139536614974398628),(1255,118210788761747),(1259,1387164214594281513),(1272,1134992872366907445),(1279,123709488029855),(1288,36573585040478146920652820),(1296,131956831412336),(1297,16107044967),(1298,131951932645510),(1300,1491011),(1307,4686035998006323879967),(1321,14905541226988472623148),(1327,1878056573977665577),(1330,16979828883),(1336,7932964725840985636894),(1337,4612194980714644938793),(1338,1080990367828746281),(1342,136349240836216),(1344,1212485),(1346,12987016787982040137801),(1357,212945636025492529259076435972),(1360,4612172457768235859988),(1368,16644882552),(1376,168797668190788820784223236571619326476292),(1390,262470492037476332793191841836),(1401,11806208974138932191261),(1404,16108011632),(1408,36573843150775042707718161),(1409,1387177408666705940),(1411,3416445),(1413,9150580475938179620984),(1414,4612172460519766851616),(1417,4612172460519766360093),(1420,37783101282031963524636692),(1426,869299742987010207),(1430,3121473),(1435,16107118704),(1437,12986944728737324933137),(1439,30527775301255134706008105),(1443,127008023060630),(1449,123160269267102),(1451,112713432014996),(1463,106115154288692),(1464,968384434159239314),(1466,118209782268051),(1471,16979828884),(1474,1044947826982305928),(1475,136905372737737),(1476,3416373),(1479,118210990170247),(1481,112713432014995),(1490,138555176222816),(1493,11806488200064943775769),(1495,9335137989766461898914),(1497,16980582625),(1499,563000534983155732),(1500,563000534513197076),(1502,563003283292266521),(1503,12986944727637813633041),(1505,4612100382582011887636),(1509,1711436584387518493),(1511,7416311777694326096017),(1514,4612100385331395133472),(1516,206716307120201),(1524,1121528263644545149),(1525,11806488217657465503775),(1526,3449161),(1527,2892105),(1540,4612172460519766851664),(1542,4612122918174146920480),(1545,1139531116677685405),(1547,11806488200064608370720),(1555,139103053660188),(1559,3578961118363849621533),(1561,12987016787981905764384),(1562,4612122919274463854624),(1571,9445602257235269116061),(1573,1000352270494138392211066683424),(1578,123709487833241),(1584,99136086609449551411879961),(1589,99136086640987943144570948),(1595,1117010915759415416),(1609,864776896871931929),(1610,122060220588185),(1611,1116979029250982008),(1612,37783101241484723941089312),(1615,4464621025928227135520),(1616,19647258394216945212899348),(1619,8523251546600273862791),(1622,4685909879624235917343),(1629,10330505466592283009046),(1631,89464237222577360865640456),(1637,125908712800453),(1638,16912449657),(1640,89464237222577360865640473),(1645,633901773564576422044139577501),(1652,235299515310100),(1653,1387177408666705956),(1654,10330415389101976133654),(1655,1711436585461653596),(1657,1711436585461260333),(1658,11806353092076122742801),(1664,209460522156052),(1666,89464679944432381115809817),(1673,105565935476894),(1678,1117010917370028152),(1679,10330856742414945779720),(1681,118210789040281),(1682,869298643609600157),(1683,15436070999),(1684,16711983305),(1685,8486470657789723353222),(1686,109413689344135),(1687,1035946125218201734),(1688,9445602263832338882705),(1691,1139543212379906212),(1694,77378373722804218773110941),(1699,9445746393866908729503),(1712,279807698175895011507852148768),(1714,125359091187912),(1718,99136086640974748669124625),(1721,1085494519158849702),(1726,126458870620256),(1734,1026930674659958889),(1738,9482639885309171630216),(1739,100617260679231),(1748,16980385940),(1755,1080973869852729385),(1765,12987476155143897612359),(1766,309519165702428384634584989728),(1767,14765162565),(1768,106389641527147772022104089),(1770,136354877923448),(1772,16643981367),(1773,99136086640987943144554504),(1774,257520848017045989605989679112),(1776,139104932995301),(1781,1139540462862303411),(1782,626470203840285498541820240044),(1783,999917328065290393),(1784,10330361346456203501573),(1795,15369732297),(1797,1139537159830421532),(1801,968380035039117471),(1802,4612194980714980483113),(1806,1117018059497611305),(1807,12987079838376621506589),(1810,125356540420196),(1815,15436529790),(1822,12214804534),(1823,1491065),(1829,15369576596),(1834,16980222153),(1837,9150589481488032718968),(1838,76473708644070288323240056),(1840,13134550210372281212969),(1841,12885893184),(1845,14430101654),(1846,16644751480),(1849,1679508),(1859,136351656697976),(1861,16712081633),(1866,127008492937417),(1870,15100780692),(1871,14899929223),(1874,1040453574142976135),(1876,999917328065290399),(1877,14429773959),(1882,122060220588179),(1883,1387144422915022873),(1884,1459210814321369092),(1885,16979828889),(1886,1884281),(1892,15033376864),(1916,16980385988),(1922,1085497268072390852),(1924,1008928926910234782),(1929,1026941675011375252),(1931,968374535937269896),(1934,11806488200064138469401),(1940,999917328065093785),(1941,89464347903039054343864345),(1964,869299743725289634),(1969,36574175444402937182822425),(2003,15436529751),(2006,4888635188480499354405059534512278),(2013,1387212595857367081),(2018,140754200338633),(2021,8855482117502895767718),(2033,16980336836),(2037,9150485859658302169097),(2057,1153060608063275196),(2060,1265567024185417748),(2062,30528070408617470642561044),(2069,8486204919017993150497),(2071,12986944719391476154397),(2074,13422764104),(2077,126454441107486),(2079,15089733919008555704326),(2080,126454038781976),(2082,1080973870188404841),(2083,8855337975369738035254),(2090,1157564208629350464),(2092,12885745728),(2094,1884247),(2096,15436873824),(2097,126457259679816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fb424482c70921 0x14d445c88b10fea 0x2144958feb177e 0x2a5453d856f0356) (w 0x262409e4085947a 0x3c74177834f1052 0x5cc45c88650fea 0x176c0d383b3074e)) (q (w 0x2760fa8cad0802 0x2162e18dcf0109 0x2ec49585b10321 0x1e741db8c0d0a6a) (w 0x2744d1808515da 0x26c06280d10192 0x7d453d8adb002e 0x2a543838ab714ae))) (q (q (w 0x945778dd9147a 0x864aa80090042 0x33c1da84ff15dd 0x2bb2012ca5703ea) (w 0x48472e85770646 0x7d457785151346 0x960128a3d14ae 0x15e40708b930195)) (q (w 0x28f42068d1d044e 0x944be8aef0e82 0x2adc4aa80210016 0x1ae454a40098012) (w 0x9668e8e6a8043 0x1d0451e80a5073a 0x2b140138aed15de 0x7a406780210092)))) (q (q (q (w 0x2adc4aa801712fa 0x3772013cae70012 0x14cc02b8021055a 0x1042042ca950cfa) (w 0x2c9401e81bf1d4a 0x37aa01ec00b087e 0x1f44dd84b109da 0xf451e807b0756)) (q (w 0xe7c63b808b072a 0x7740f989a31256 0xf842e1808503a2 0x2455b8955002e) (w 0xc4418b403d8016 0x2fb46e68f2b092e 0xebc1ae8823160e 0x34445c88af1162))) (q (q (w 0x846198ddd181a 0x19f4299805715b6 0x2344196407b952a 0x2c1ca80a10126) (w 0x268c1e6892a810b 0x1e6403d81dd03e6 0x2400b803d15da 0x255455b802715ce)) (q (w 0x774303403d8016 0x172472d8eb91346 0x34474a863316ae 0x340456888bd018a) (w 0x5c677873d11f2 0x2bbc0248ac5091a 0x236417980f510da 0x134c539881b115e))))) (q (q (q (q (w 0x387411c801d15da 0x9c01e8049158a 0x2455b895515b6 0x2bb201eca5715ce) (w 0x12400e8ac51c2a 0x19f418f401d95ce 0x2a5401080571ba2 0x9a010c31d03ea)) (q (w 0x2b9c01e8021003a 0x5c4aa8ab70012 0x295c1038556803b 0x2bb40d3808f1346) (w 0x1fd44da88b915de 0x39402b813f0fda 0x29ec56d8017152a 0x2adc0f4801d0012))) (q (q (w 0x860058955019e 0x9e72a8e5b0a15 0xf602490191589 0x28f40528e6b0969) (w 0x1ee4aa80ef01f2 0x28f405280250969 0x15641c68ad10e8a 0x4d402380511256)) (q (w 0x9c4d1807b007a 0x33c55b81e90012 0x2bbc4be802112aa 0xa045764025803a) (w 0x1245628239004a 0x255400b897d0042 0x77405440218012 0x2c32789a315de)))) (q (q (q (w 0x2b7417b8180804b 0x43458187630ee2 0x2e24583881f1172 0x175c3f687f10fea) (w 0x15c231813f0b9a 0xf60058d30804f 0x34c72d85c10251 0x25e4090841903da)) (q (w 0x146743804983fa 0x24aa03dc017176d 0x2bbc01381f300a2 0x2bb43838a7b15b6) (w 0x740108a95004a 0x5c4aa8ab70012 0x7740138aee80a3 0x9457680511346))) (q (q (w 0x29ec56d8017152a 0x1c1c0048ab712aa 0xd0a012c021003a 0x31dc5a3402792f2) (w 0x7b2028c73d15a2 0xd40ae8c971306 0x1d0451e8d1d081a 0x9401acaef00a2)) (q (w 0x2bba012c02114ae 0x22e430585270542 0x4fc3f987f510c6 0x5c54a805708c6) (w 0x1460fa8a7b15b6 0x28f422e80d515d9 0x268a047c017004e 0x144577808f094e)))))) (q (q (q (q (q (w 0x2adc4aa802503ea 0x22c2012c0210012 0x2a5400b860b0602 0x14651e89790356) (w 0x14429a80491255 0x295c54a8dd9147a 0x37640248a3c80a3 0x295c02881f31256)) (q (w 0xf842458f128093 0x1242028c8930b86 0x12cc296873d08e6 0x21d417b84e30d92) (w 0x262481f88c901ea 0x208c5f68cbb01ee 0x22e445883c10fea 0x176c0d386f3161a))) (q (q (w 0x2bbc0ee805701a2 0x1244d1805115da 0x2b6c00b856f152a 0x295c062870714f6) (w 0x7740a981a68093 0x2adc01a804880a3 0x182c3c082a0806b 0xc0442f88b10c0a)) (q (w 0x2bbc3a08a3d12f2 0x7d453d8adb002e 0xa82024c1ab152a 0x30d447f852710ca) (w 0x24e1db8767181a 0x14445c80f700b9 0x268c57781f5034e 0x5c54a80570092)))) (q (q (q (w 0x268a024ca7b15b6 0x2bbc576808f146e 0xd40fa804916fe 0x8401280c50192) (w 0x740048ab712aa 0x2554067807a8013 0x7600f8aed0786 0x2b42010c037012d)) (q (w 0x47c39e8b7500f2 0x2ee2012caef1d0e 0x2c645624035802e 0xd44be85b90042) (w 0x2400f8aed002e 0x3a744be401f95ce 0x255400f80c5019e 0x1474754401f8012))) (q (q (w 0x295c00f80248043 0x9600582be803f 0x311a01ac00b1649 0x2c42b40498016) (w 0x1760058d2480a3 0xf4a03dc00b1a79 0x2c0ac408f8016 0x26e0058f58812f)) (q (w 0x3eb204ec00b1031 0x2c5d740a18016 0x2a60058470814b 0x4c2057c00b029d) (w 0x2c19740b58016 0x32e00585928177 0x23da069c00b0331 0x2c5b840d58016))))) (q (q (q (q (w 0x396005836a81c3 0x1a2020c00b0081 0x2c20240698016 0x3ce00582d281e3) (w 0x121a07ac00b060d 0x7452b400b8016 0x28f40b1897d0012 0x2452b801f1bb2)) (q (w 0x28f403c8ab0803b 0x268a00fca650e82 0x23fc4328bab06ce 0x2400b8aef0ece) (w 0x2bb400e83b712aa 0x2bbc02a812280f3 0x2bba00ec009003a 0x240ca801d003e))) (q (q (w 0x131a004c079003a 0x7b200ece6b08b2 0x15dc2f9801f817e 0x7469588671cd6) (w 0x1d0451e81150212 0x40428040558012 0x28f40848d2b00f3 0x15600480550e82)) (q (w 0x2bba010c0210399 0x1a02aca5700aa 0x43c22c8361018a 0x2f2c47f87c10786) (w 0x2455b8aed12fa 0x1be0ec806e800f 0x2bb403780071345 0x25f455b8a950a66)))) (q (q (q (w 0x1e573805515de 0x2bbc1f68b471ba9 0x1e003800900ab 0x89a037c0611589) (w 0x49c32d40bf890a 0xe1c39880bf0afa 0x4541348b750712 0x2ac40048dd9147a)) (q (w 0x181c2e48002817f 0xc742188863116a 0x5c54a8533017e 0xed40f78ae70012) (w 0x2fe55b800712fa 0x14544d18e5b1e51 0x1ac21d8b8515de 0x1ba035c47b0012))) (q (q (w 0x2fc558806b112a 0x25f40048ab7000e 0x41c51e400795ce 0x1ae0048a571bb2) (w 0x3143e4818f0005 0xe1e1800906c2 0x1d9c56288ff0f82 0x2bb41e1806b14e6)) (q (w 0x2b9c00b8a570606 0x75c22e406b8012 0x315416789a315da 0x28f400480170672) (w 0xa6a037c06b15de 0xd2c24281490d22 0xe241c38d2300be 0x9a462a806516ea))))))) (q (q (q (q (q (q (w 0x24558806f022a 0x25f4003806b084a 0xb3c08985a880cb 0x2b145c4800315da) (w 0xfe45798b3f10ba 0x2451e8c551346 0x1ac032831d076a 0xe573897d000e)) (q (w 0x1124102816d0041 0x37bc28e8eb5022a 0xac1678aec8043 0x2bbc0048c951182) (w 0x25f403580031562 0x7c1654003800e 0x2ac400180790672 0xe00480550012))) (q (q (w 0x332003c0350885 0x3a1a00fc1e30bb6 0x295c0018009041e 0x1b9c055402b95de) (w 0x3aec1908aec806b 0x1dc7358b0a80ab 0x43c001812d08b2 0x15400440658012)) (q (w 0x1944d18ab70006 0x1c74001402b8056 0x10aa001c02b0012 0xedc2008767165a) (w 0x7f419980068013 0x2bc28040078092 0x1afc60485c90057 0x2b3c5698abd0a66)))) (q (q (q (w 0x234407640558002 0x8bc39e8501002a 0x239c4e180ef1cd6 0xaa032c53308ea) (w 0x234400a402b88ea 0x113401585ed0e7a 0x7740f4819b11ce 0x140200aca2300ca)) (q (w 0x15400a802b818a 0xc00b847511ce 0x5600180010906 0x28d4077865d0281) (w 0x3aac00c89c3039e 0x314057856509de 0x7d45bf85c3036a 0x29b4432805b12ea))) (q (q (w 0x1f043ff85330fea 0x2b2c5678dd11172 0xf443a640198002 0x2b5400c879f00aa) (w 0x662fc8001149e 0x11ac1ce81b318d5 0x3bc5f685791cd6 0x14cc61989c31162)) (q (w 0x16e5bf829280ab 0x199402a81f520b1 0x4844ad4055802e 0x259c4c08e6b003e) (w 0x16c2b38b7f184e 0x14cc02a80c5019e 0x5400b80030032 0xc00a80191446))))) (q (q (q (q (w 0x17e4001828b002e 0xa340014015802a 0x14aa00ac01512b2 0x115c47f85690f82) (w 0x318200cc4a10ed6 0x1fd443d88b91b96 0x180a00fc5330fe2 0x11ac2e48c6117de)) (q (w 0x15629985790aee 0x3a7c05381191189 0x15a422b83250b92 0x154077813b018a) (w 0x400f862903ba 0x453a853300ae 0x5c00a80df038e 0x10cc00140158006))) (q (q (w 0xedc64c4015802a 0x2ecc830401f83ea 0x13fc51a40558002 0x5402a800280b7) (w 0x196000889680ab 0x1ae000890120c1 0x1afc4ff87df1335 0x2abc56a8abd146a)) (q (w 0x1de4ff899880df 0x1cf456486bf0031 0x194035849300de 0x120c5d2800108ea) (w 0x2eac4d040198002 0x28ec47f89ff10ca 0x29541db87410ece 0x254c55a8aeb1202)))) (q (q (q (w 0xc00b8ba50032 0x2ba00cc055002a 0x4202ac5b7006e 0xde2f280370b6a) (w 0x266a035c0650005 0x265278ad50012 0x15dc035891b1111 0x5427d8177006e)) (q (w 0x6426780030002 0x16a00ac0030002 0x15dc0de80c50986 0x266c087814b0292) (w 0x25d40f78515076a 0x4b4000847915aa 0x37b200cc10500be 0xe746898b5306b6))) (q (q (w 0x15e473581bd1a5a 0x130c6958c951e2e 0x6202dcebb022a 0xc00a8ebb0452) (w 0x3aec00c805b0e7a 0x41402f84750002 0xa2c0018015012a 0x41840018015012a)) (q (w 0x53200cc0030002 0x185c74f82b90196 0x17c3a883350c1a 0x540018019020a) (w 0x159431c877a8033 0x741ce872f06b6 0x111c3cf8d2d1d76 0x1d4426185791cd6)))))) (q (q (q (q (q (w 0x13f408a8d2b0ea6 0x16e04a800100ca 0x27146a389410119 0x3154004815480bf) (w 0x1be04a80011766 0x1ba02fc20500bd 0xc00a80190e8a 0x3640104079802e)) (q (w 0x24010c5e7040a 0x415e8a3502aa 0x3252004c5f9012a 0x40104037806e) (w 0x23601b8ac88043 0x29045d981551c2a 0x5dc03c80090e7a 0x5400c805b02c2))) (q (q (w 0x2682004c0170006 0x7402dc97b0a2a 0x1d4c3cf84471d76 0x1d0451d81150ea2) (w 0x29545758001156a 0x3644bd401d812a 0xedc42181d103ae 0x2ecc01081551342)) (q (w 0x295400e88551476 0x25400b800915d6 0x2600c8003002a 0xd5c04b85130ae9) (w 0x11947038fe3073a 0xe740ea40159caa 0x665c78883036a 0x7600183d90011)))) (q (q (q (w 0x22f40628a810c65 0x33bc35f88f91542 0x34a455e82390ce2 0x452788e715a6) (w 0x8624681430e7a 0x84520840d083d 0x240452740218002 0x2aba03cc001155e)) (q (w 0x25e39e8001024a 0x82053c1251575 0x24001801700d6 0x644c54021803a) (w 0x7c18e8a3f0ec2 0x449e8a3b146a 0x1a6c00a879e80d7 0x5621285f91f8a))) (q (q (w 0x2b4c4ba85c305a1 0x253455e801f0062 0x6456340ab8002 0x6d44ad40af9332) (w 0x9c4bf40bf8032 0xc420680bf134a 0xc743b0801f015e 0x385400c8956803f)) (q (w 0x1d8400f894b1266 0x1ac18e80150156 0x139402d401980ca 0x7e004840d01aa) (w 0x20f44d0802712f5 0x2400f8ae9146e 0x254c00a8ac30472 0x19400b806b0032))))) (q (q (q (q (w 0x840018009003a 0x260420684e48033 0x2b2470a803115e2 0x25645758a41002a) (w 0x7401080650032 0x25c00ac0030012 0x5405380030012 0x2403080158012)) (q (w 0x2abc6178e0a8033 0x8e456a806f07f6 0x5841ec8e1515a6 0x181a00ec001159e) (w 0x83445a89250a72 0x176c5f5897510c6 0x74406a899b0a2a 0x7451a82bd0446))) (q (q (w 0x2af418e8e1515a6 0x5840008acf15aa 0x225c443401d87b2 0x7e4226401f8002) (w 0x2b244878af08043 0x217439e88bb01aa 0x74401083b50862 0x7418e801f0446)) (q (w 0x262a00fc16107b2 0x2b22010ca410ec2 0x217439e8b8913ae 0x15e2013c31d0862) (w 0x8408a827701c2 0x7444b831d003e 0x7e0b0800107b2 0x444b81251461)))) (q (q (q (w 0x2400a8019003e 0x2e92010c0170006 0x74401383b70326 0xf6400f80210446) (w 0x5400c801d02c2 0x288c00b80030012 0xc0048015003a 0x11b4004c019002e)) (q (w 0x1a5426840158006 0x2400187930e9a 0x56001849b002a 0x21042bb87f31a3d) (w 0x2b540498ad28033 0x1f6c004401d94da 0x1cf400e401f8006 0x400b85030086))) (q (q (w 0x1eca00ec00303ea 0x324529881b04ba 0x2f0c5ea88f501a2 0x8e433183bb076e) (w 0x2a3c5468a8b152e 0x400f801d14ba 0xc004846d0676 0x7600a81f5002e)) (q (w 0x2a64564802b2039 0x24236833b003a 0x7600a81f50006 0x860ca85b70051) (w 0x2abc51a89ff1335 0xa67458a30804f 0x95a018c0771559 0x33ac1b1823b1cc2)))))))) (q (q (q (q (q (q (q (w 0xc411c8cd1046e 0x2eac013866d0052 0x219441187c1117a 0x1d0447f88f904ea) (w 0x7c5d283b70ece 0x400b856f00ae 0x2a22014c0090006 0x11b419d80291d16)) (q (w 0x7400a80030012 0xc2dc81ca8053 0x33c00c824e8087 0x10c0ea89810c1e) (w 0x8411c81d1174a 0x2b2402b87910222 0xcec0148a991576 0x54001800908da))) (q (q (w 0xac5e14019803a 0x8e400f8957076e 0xcec00c894b08da 0xc00b8009002a) (w 0x663508752802b 0x5600a80030012 0x7617e81bd0985 0x39ac5a98f091ac9)) (q (w 0x7e19d8115192a 0x61c2a980730551 0x225c4b2891703de 0x33a442e87bf19ea) (w 0x1f6c00e89f10f76 0x3473980c501ce 0x15dc69784eb1cd6 0x43c23681610002)))) (q (q (q (w 0x28dc51f400d8992 0x38bc12687451316 0x17e400087db003e 0x17a006c00d02c2) (w 0x7626480010f22 0x2f0c19d82390061 0x3145d287411462 0xa0c0af8e730fb6)) (q (w 0x2aec08781ab0aee 0x3400e8a4b08da 0x7c14c401d812a 0x740008e8b155e) (w 0x2400a8019001a 0x102001c0170006 0x3f2c32a82b10dfe 0x2631183e304d2))) (q (q (w 0x17c2006c0031cd9 0x2e242fb401581de 0x28200bc13f0fda 0xc9c02e401d84d2) (w 0x4aa003c049000e 0x482e401f81ba 0xe006800311aa 0x349a006c743159d)) (q (w 0x15c00b40218002 0x3200bc1e9019e 0x4831400d8002 0xae3a184788053) (w 0xc67f184390021 0x24f2020c74311a9 0x1d0c03c40438486 0x16e39d80028093))))) (q (q (q (q (w 0x2202ec1210611 0x17242d540098146 0x1cd4001405f9676 0x22140638cec80d7) (w 0x327c45485cf05b2 0x1744d381dd0bb2 0x2b8c57888591556 0x1f043fa85331506)) (q (w 0x22d447288bb11de 0x176001874b11da 0x1ec4d381d10549 0x1c2c186800705de) (w 0x20143cc89810eca 0x1d7c5de8cf30d7e 0x1d240048ac900ba 0x29045418ae315aa))) (q (q (w 0x2c1c575853300b6 0x237447688b511ca 0x1ac822874b11d6 0x2aaa003c003091a) (w 0x21f45788859001e 0x1234822874b11da 0x327c2e489810b2e 0x89a004caeb0006)) (q (w 0x2aac4d38ea512f2 0x172400487390036 0x3d8c75b8c9f1302 0x1f040038a5b03ea) (w 0x2b8c520874b11de 0x1ac8228aeb15aa 0x1cdc001805b091a 0x19c0018ec90006)))) (q (q (q (w 0x2c41b040078006 0x165c0428445074a 0x48475485c9150a 0x22d447787c10cfe) (w 0x21f4630846b0a66 0x744001841511da 0x141441540098832 0x30cc4cf80cf0b02)) (q (w 0x47433f83a3193e 0x318402b88b5091a 0xc20a88ed10fa 0x6e71f8002801f) (w 0x1f46f584ed0015 0x170c1cf8011194e 0x3aa41f08c130bda 0x260420789a7125e))) (q (q (w 0x7a40ee81f31556 0x2bc4007873903a2 0x23b443e8c6108d6 0xde456a8003082a) (w 0x2cec004892e8017 0x22d475485c90c12 0x21f4630846b0a66 0xc003841511da)) (q (w 0x1e644c089a7093e 0x2c3af801704f2 0x1d240358a5b0036 0x23ac46e8259023a) (w 0x1c33f848d082a 0x8c11340098006 0x123408e856f1536 0x105447787f5009a)))))) (q (q (q (q (q (w 0x2e00183a30192 0x24007c06b15d5 0x151418e8b368013 0x1054477800903ea) (w 0x1e00180070cfe 0x2600180cf1421 0x3b240018737000d 0x1e00180670006)) (q (w 0x245a00bc7390005 0x8e3c7807f043e 0x1cd471f807f15e1 0x12142a3405d8006) (w 0x12c02780271536 0x31409f81390462 0x1fd433c85f91b52 0x9e0018bd911de))) (q (q (w 0x36a401389cf044d 0x38fc75e8af11182 0x17426287350e76 0x115c6b640278006) (w 0x112011cef90046 0x74c460897f0b72 0x8c56984d5147e 0x28940d840458bf2)) (q (w 0x27fc46082411b52 0x38fc75e8af1008a 0x1c01387350e76 0x2f64476887d0cf2) (w 0x28944b440278006 0x8c1208eb71182 0x29b453f83791b52 0x19e400380271452)))) (q (q (q (w 0x23b443e88ef0f82 0xc24f800317b2 0x9d43a08ae2804f 0x4ec3fb89ae808b) (w 0x36a477c80c508ae 0x114013404b80ae 0xc1598bd8804f 0x16c0ad8a40808b)) (q (w 0x1ac56a89810b72 0x1c001849f008a 0x1cdc0014007804e 0x3c0018739000e) (w 0x1c0358958800f 0x7cc29a805e800f 0xe6439882c8801f 0x2aac134841d08a6))) (q (q (w 0x6c0358ad5004f 0x1160018739000e 0x26bc129846b1ae5 0x3c141198457050a) (w 0x15c33f86cf1a6e 0x13e20a88ef1046 0x336c00886fb0955 0x224c1f080a52026)) (q (w 0x29342e1878d08ee 0x134097405d92e6 0x15c246811d0cfe 0xd8c4118cd10fea) (w 0x105447787c10472 0x3eec01e404d8006 0x26a01ec95b121a 0xf42e180a90b96))))) (q (q (q (q (w 0x1b5c6f5403d8f1a 0x170c17d83870122 0x324c538898d1232 0x7440ee81f3007a) (w 0x1746688253009a 0x105447787c11046 0xde40018007009e 0x1fd4025403d8012)) (q (w 0x176001841511de 0x290402681f50079 0x13c55d8ac900b6 0x1ac5788ad5000e) (w 0x1ac5558003008a 0xf402e8aaa807b 0x5c022806b15e2 0x3a940568226802f))) (q (q (w 0x1a0405c824b078e 0x4ca01ec9110c46 0x8b400e40458f2e 0x3a026c41d0416) (w 0x3e47688b500a6 0x9e0018027010d 0x3c56482390185 0x9e44c089a7007a)) (q (w 0x2a0c5718a5b0012 0x15c33f87071556 0x2c1c47787c11046 0xc013841511ca) (w 0x1160228006807b 0x14e00180cf1195 0x269c02981651301 0xf455d8797008a)))) (q (q (q (w 0x1c52d8aab004e 0x9e0358ad5002e 0x3c14f8349125d 0x744bc874b066e) (w 0x4844c0803b1b1a 0x134555841d091a 0x2b545de805b1482 0x290200ecabb0006)) (q (w 0x74555805b13fe 0x943ad8cca803b 0x107401d820b0c86 0x2904311851b1222) (w 0x2b8c04f873b1b1a 0x744d38aab1506 0xc56a8707091a 0x32ec4bc800a803b))) (q (q (w 0x2aec00481f51302 0x16c52089a70fea 0x27fc001841511de 0x269c00e805b1482) (w 0x5c01380071556 0x76c2a4400980d6 0x1fd458388390012 0x47420a88ef11ca)) (q (w 0x9c21283b7003a 0x5c0018007091a 0x1cdc001873900d6 0x1ee441840078006) (w 0x268178e1f0fc6 0x22005c86f044d 0x1c033400983de 0x16fc29e40078006))))))) (q (q (q (q (q (q (w 0x761b68b46802f 0x2aaa013c73904e9 0x2a6402d8a41003a 0x1ce4035800715aa) (w 0x1e00187370006 0x2aaa00ec125145d 0x11654c803d824a 0x290455588c109e9)) (q (w 0x1cec001873900d6 0x1360018ebd0006 0x32547358f090acd 0x7a029c007022a) (w 0x1c08a8003044a 0x42029c05300b7 0x1c08a8e6b1ce6 0x1c08a805308b2))) (q (q (w 0x4600d805b0036 0x14e00380e71d3a 0x21745c489d70119 0x454224804d03d6) (w 0x26041da873b1482 0x32fa02ec0070006 0xe2c52f82531036 0xdc0b5839b1592)) (q (w 0x16411383551306 0x2f3c0a28a99008e 0x86c08a8449009a 0x174497805b000e) (w 0x26041da873b1482 0x16c6d440378006 0x1cec520803715e2 0x14c008800300d6)))) (q (q (q (w 0x398c003801118aa 0x7c2b340118006 0x32540848e6b1e12 0x4400d8007022a) (w 0x51c3ae801e806f 0x4540088037043a 0x12fa00fc0070036 0x80c20c8e1306aa)) (q (w 0x1c00d8011003e 0x89a001c003093e 0x3af419c84810e3e 0xc0b485e3002e) (w 0x4608a86b2800f 0x1d400182950ea1 0x5a42f18017000e 0x1ce41cb40078006))) (q (q (w 0xc003801b8e92 0xc03084da803f 0xec26e8376806f 0x3a439f8e6d0ea2) (w 0x1c00f80030eea 0xb32003c00302d2 0x112c66580250006 0x188c43c89110a36)) (q (w 0x18c256401f8006 0x119405b840b08fa 0x1c03340478006 0x7e00f8ebc809b) (w 0xc22a82970a11 0x241d48c4a80a7 0x1a3c2e289650626 0x28a4299852f0c12))))) (q (q (q (q (w 0x22d447788651476 0x2a004c00311da 0x36a477c80e308ce 0x2f6452080091462) (w 0x15f2004c0031476 0x3bc04085c90972 0x81c0458c9f06be 0x7a448b8391044e)) (q (w 0x273400780c51316 0x1a241bb890512ca 0xf6c518825f0d1e 0x21f40048a270046) (w 0x29048238bd911da 0x7c0298a2d1476 0x1c023873b004e 0xc0268247199a))) (q (q (w 0xc39c8749072e 0x2e001801a8013 0xcc2007c0030111 0x2b3c23280b70c46) (w 0x197433d866b1b6e 0x2f4580401b8006 0x5c01881f71242 0x119405b80c501d6)) (q (w 0x4947258e551c0e 0x103405b40178006 0xc31389450086 0x28ec2118916803f) (w 0x165c2068031002e 0x119405b801b018a 0x1b47258e551c0e 0x1c00f90350006)))) (q (q (q (w 0x5e66680090e76 0x134666804f1d79 0x2b0200dc009002e 0x327c619802f0a0a) (w 0x37c481783a31976 0x115c12d898103d2 0x1cd45758c611bb6 0x15c666801b04b2)) (q (w 0x23bc3fa848d023a 0x237447688b510fa 0x19fc026874b11d6 0x6e0018009002e) (w 0x6c39a804b1575 0x1343a588ef0fea 0x2466680170cfe 0x132c25640098016))) (q (q (w 0x119405b847d0d36 0x9dc078400b8006 0x28fc00dc34d002f 0x2457684750f96) (w 0x11d4743401f8006 0x24577800900a6 0x85453e402388ea 0x2adc6d48ef901c6)) (q (w 0xbe02a8da8804f 0x2400380df12a9 0x7c0078ab08063 0x21941dc400f8012) (w 0x358447085a102f6 0x1ba42ad85d70b9a 0xc740fa82e10166 0x2182021c5330cfa)))))) (q (q (q (q (q (w 0xfec60b8499006a 0x2b443118005147a 0x2b6c347897d0086 0xc740fa805714f6) (w 0x2b9c299867d14ae 0x2bbc0018039152a 0x8c004801f001e 0x7c00480270062)) (q (w 0x2c219400f8006 0x9c3158af8804f 0x378453a868f1926 0x9e00180010016) (w 0xc742fd801b1461 0xec45578ab500ae 0xbc5448abb1496 0x1a3c6f08a75004e))) (q (q (w 0xc400780010016 0x8c00f8009000e 0xbd474340078006 0x1cb44138249004a) (w 0x2bbc29d85230fd2 0x1b3c82a80bb0916 0x2e00183db084a 0x2c743800300d1)) (q (w 0x2bbc004801f000e 0x7c00388e70012 0x1d0c2548ad0800f 0xc0048007154e) (w 0x2e0028dd48013 0x2352007c0070081 0x1e00480070e7e 0x1c56a800f0011)))) (q (q (q (w 0x2bba003c0090002 0xdca004c7410e76 0x3a1a007c35101c6 0xc007401b86f2) (w 0xc0748010801f 0x7e0048e3c8023 0xc00f80051d79 0x240058a3c800b)) (q (w 0x145778003000a 0x44448065000b 0x34a40024009800a 0x7e19d80048017) (w 0x1d243ba801708e9 0x5e0018005069a 0x1a011c4750009 0x1400f85f917d2))) (q (q (w 0x8cc00a4025884a 0x5c0044015911a 0x2b3c27389a0802f 0x1fac0758014804f) (w 0x2c01440158006 0xac0024029800a 0x1d543d5895a8057 0x9c4108533116a)) (q (w 0x94c08b8233050a 0xbb41c182270c62 0x2dbc05a80e50df2 0xa401580570936) (w 0x29d400b856f004a 0x4003801f0016 0x8c002834d006e 0x2602012c0030012))))) (q (q (q (q (w 0x9e07d873f033e 0x341417282531b2d 0x1fc43f9881f10c6 0x54013903b1076) (w 0x29d421980df00ae 0xc7400984250002 0x2c1a68017001a 0x1c0028037003e)) (q (w 0x1e00180090046 0x940038049002d 0xc1b74005800a 0x260018372800f) (w 0x3aa005c00306e9 0xc071400d8006 0x5e001834c802b 0x18c200fc0030bdd))) (q (q (w 0xc02840238006 0x9e001808e804b 0x1b8a014c0030cd1 0xc283402b8006) (w 0xc6001850c805f 0x1be201ac0030e31 0xc2f140378006 0x10600187ea8073)) (q (w 0x272021c0030d65 0xc2b640478006 0x12e00184de8093 0x2232026c00310fd) (w 0xc069404f8006 0x14e001888e80a3 0x3a202ac00316dd 0xc01f40598006)))) (q (q (q (w 0x4e0018012807f 0x36a02dc00306e1 0xc22a405d8006 0xe00180f480bf) (w 0x186527890115a1 0x89a031c3ef006d 0x54113404d809a 0x89c00a804e80cb)) (q (w 0x255401a805f1a3a 0x140e187350022 0x46c02740678cea 0x5602f8227002a) (w 0x13e0338735156d 0x28f402f80030099 0x2a9c55b80350036 0x13c01f873512aa))) (q (q (w 0x99c0324003800a 0x14712401b870e 0x542818002809f 0xae202fc00311aa) (w 0x2882033c0710f4e 0x1402034c0010796 0xc1ec8005001a 0x40ac35f8b12801b)) (q (w 0x1cf455e8ad312ea 0xfc00080670b92 0xc02f806907b2 0x46be8005001a) (w 0x17c00188e70006 0x3c2006c0031096 0x10a01fc749002e 0x3bc014405f822a))))))))) (q (q (q (q (q (q (w 0xfe13b803e8053 0x43a0873d146a 0xc46a800d0006 0xdc03240038e7e) (w 0x5c00d8042801b 0xde012804c8037 0x3c2021c1250005 0x28f400b8043005e)) (q (w 0xbe00287410e6a 0x10e44d80031d16 0x10c39a815715cd 0x1646ca80388087) (w 0x1cfc021403980ba 0x7600e80028087 0x70c4b0801104e5 0x763a0801c8023))) (q (q (w 0x1d4c00e84470071 0x402187070ea2 0x410400280030022 0x15d200ec0110002) (w 0x17c14880510c26 0x5c000811500b6 0x410400187530ea2 0x43a48775003a)) (q (w 0x109400a40118022 0x762518002802b 0xe600180490375 0xef43ee83fb0fa1) (w 0x13c35f803903ce 0x4400e80010086 0xfc00a4011805e 0x4644d802f0022)))) (q (q (q (w 0x5610882c9006d 0x295c000873d00c1 0x70a00ec0030022 0xc39a801d1202) (w 0x1cf400a8060805f 0xbc00b8735003a 0x1cfc44d80110006 0xc39b8aee8007)) (q (w 0x5671f8aee8023 0xc56a401d8006 0xc1b6849e805f 0xbc00b8269070e) (w 0x3ca008c01d0022 0x3c00382270066 0x445774007802e 0xc52084b70006))) (q (q (w 0x2aec5c38aea801f 0x1c00640118006 0x3c01d801b0046 0x6400a40078006) (w 0x2a6401d8aeb00a6 0xd2006c00312b2 0x1ce401a400f8e8e 0x2bba00dc005000e)) (q (w 0x2a64006801b0032 0x20a006c00315d6 0x660018a99024a 0x2aec00c801115dd) (w 0x360018a99001a 0xc246804b12b1 0x290455d800f000a 0x3e00280070006))))) (q (q (q (q (w 0x31403280630205 0x4c00f8023074a 0xc029895900ae 0x7840604011800e) (w 0x168c20b826d0d76 0xe94012806503d2 0x7c004898115e2 0x4452d80550056)) (q (w 0x3c00b805312b2 0xc006803b1576 0xc7458014801f 0x14c4ac4011801e) (w 0x4400ac0030076 0x290471f81788033 0x1428040258006 0x15c246830b018a))) (q (q (w 0x1c0098ac90cee 0x2bba015c0050006 0x34012802b1d16 0xae0018019001e) (w 0x2457781d10215 0x296c33b8901008e 0x15c0078ac90076 0x5c015800d0032)) (q (w 0x1400380030022 0x2af2006c00315d6 0x387433886670002 0x92007c005000e) (w 0xa46504011802a 0x1e7c1d280c5004e 0x2bbc3a8801f0046 0x2aec01281f50036)))) (q (q (q (w 0xc7421287070076 0x1c0018011001a 0x7e01a8aba8033 0x8cc43180990015) (w 0x3c09e85f10fe6 0xf2005c007063a 0x6439c80238006 0x9c0018aee804f)) (q (w 0xc00c84a31532 0xa606b8018804f 0xa40008fa70045 0x1044c040018032) (w 0x4564803b099a 0xc00680270022 0xc54c8005000e 0xc0028ac88003))) (q (q (w 0x2aec00d8aee8047 0x5400e401b8006 0x124266897c802b 0x2bbc39183a2804f) (w 0x4c001800715e2 0x9fc01680308053 0x208c00583691a0a 0xe8c47780c510ca)) (q (w 0xc740078bd91506 0x8c02b8013002e 0x6400e80150052 0xc003800d0002) (w 0x340118029004e 0x5400e80190002 0xf24003400b800e 0x12340068707000a)))))) (q (q (w 0x42000c00b0002 0x7c008400b8036 0x1600380050006 0x3600180551301) (w 0x1ce400180450015 0x31446589a6801f 0xec555800913fe 0x3c52d800d002e)) (q (w 0x9400580010022 0x2bbc39c8003000e 0x452d40078006 0x240400240018006) (w 0x1c01080070002 0x6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h66 h92 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,Z4030,Z808,Z808⟩,Z1563,Z2450⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3661,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1011 u28 28),Z4100,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1808,Z2674⟩,⟨⟨Z522,Z3880,Z522,Z522⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R Z2854 u127 127)⟩,⟨⟨Z693,(R Z3960 u127 127),Z693,Z693⟩,Z1384,(R u37 Z2278 37),Z3231⟩⟩,⟨⟨⟨Z61,Z3514,Z61,Z61⟩,⟨Z825,Z4047,Z825,Z825⟩,(R Z1603 u127 127),(R Z2487 u108 108)⟩,⟨⟨Z382,Z3746,Z382,Z382⟩,⟨(R Z1039 u92 92),Z4127,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1856,Z2690⟩,⟨⟨Z557,Z3909,Z557,Z557⟩,Z1202,(R u101 Z1999 101),Z2906⟩,⟨⟨Z719,Z3977,Z719,Z719⟩,(R u85 Z1493 85),Z2344,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,(R Z4064 u127 127),Z908,Z908⟩,(R Z1654 u92 92),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z449 65),Z3782,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1076,Z4143,Z1076,Z1076⟩,(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z592,Z3926,Z592,Z592⟩,Z1226,Z2044,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z767,Z3994,Z767,Z767⟩,Z1518,(R u106 Z2373 106),Z3339⟩⟩,⟨⟨⟨Z176,Z3617,Z176,Z176⟩,⟨Z967,Z4083,Z967,Z967⟩,(R u106 Z1749 106),Z2649⟩,⟨⟨(R u106 Z492 106),Z3832,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1111 85),Z4159,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1910 37),Z2802⟩,⟨⟨Z650,Z3943,Z650,Z650⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2061,Z3178⟩,⟨⟨Z786,Z4013,Z786,Z786⟩,Z1542,Z2409,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z812,Z4034,Z812,Z812⟩,Z1573,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z323 u5 5),Z3668,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1015 u28 28),Z4105,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1814,Z2678⟩,⟨⟨Z542,Z3886,Z542,Z542⟩,(R u85 Z1171 85),(R u37 Z1971 37),Z2875⟩,⟨⟨Z698,Z3964,Z698,Z698⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2304 101),Z3303⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4051,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1627 u28 28),Z2560⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,⟨(R u21 Z1046 21),Z4131,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1866 u108 108),Z2695⟩,⟨⟨Z561,Z3914,Z561,Z561⟩,Z1214,Z2017,Z2910⟩,⟨⟨Z723,Z3981,Z723,Z723⟩,Z1503,(R u106 Z2356 106),Z3319⟩⟩,⟨⟨⟨Z149,Z3598,Z149,Z149⟩,⟨Z927,Z4069,Z927,Z927⟩,(R Z1658 u92 92),Z2594⟩,⟨⟨Z462,Z3813,Z462,Z462⟩,⟨(R u21 Z1081 21),(R Z4147 u127 127),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1892 101),Z2776⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3931,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1231,Z2048,Z3052⟩,⟨⟨Z773,Z4000,Z773,Z773⟩,Z1525,Z2382,Z3380⟩⟩,⟨⟨⟨Z186,Z3632,Z186,Z186⟩,⟨Z971,Z4087,Z971,Z971⟩,(R Z1761 u66 66),Z2655⟩,⟨⟨(R u106 Z501 106),Z3861,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u21 Z1130 21),Z4163,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1932 101),Z2811⟩,⟨⟨(R Z666 u69 69),Z3947,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1319,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z790,Z4017,Z790,Z790⟩,Z1546,Z2417,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z816,Z4038,Z816,Z816⟩,Z1579,Z2470⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1025,Z4109,Z1025,Z1025⟩,(R Z1840 u44 44),Z2682⟩,⟨⟨Z546,Z3898,Z546,Z546⟩,Z1189,(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨Z705,Z3968,Z705,Z705⟩,(R u21 Z1455 21),(R u101 Z2317 101),Z3307⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4056,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u1 Z408 1),Z3760,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1060 85),Z4135,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z567,Z3918,Z567,Z567⟩,Z1218,Z2025,(R u121 Z2943 121)⟩,⟨⟨Z745,Z3985,Z745,Z745⟩,Z1510,(R u106 Z2362 106),Z3324⟩⟩,⟨⟨⟨Z158,Z3606,Z158,Z158⟩,⟨(R Z934 u66 66),Z4073,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨Z473,Z3820,Z473,Z473⟩,⟨(R u85 Z1103 85),Z4151,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1898 101),Z2791⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,(R u121 Z1271 121),Z2052,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z777,Z4004,Z777,Z777⟩,Z1532,Z2387,Z3386⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3641,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z982,Z4092,Z982,Z982⟩,Z1774,Z2660⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,⟨(R u21 Z1140 21),(R Z4167 u127 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1937 101),Z2826⟩,⟨⟨Z671,Z3952,Z671,Z671⟩,(R (R Z1337 u92 92) u122 122),Z2188,Z3188⟩,⟨⟨Z794,Z4021,Z794,Z794⟩,Z1554,(R Z2431 u127 127),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,Z4043,Z820,Z820⟩,Z1585,(R Z2482 u108 108)⟩,⟨⟨Z344,Z3716,Z344,Z344⟩,⟨Z1034,(R Z4113 u127 127),Z1034,Z1034⟩,Z1847,Z2686⟩,⟨⟨Z551,Z3903,Z551,Z551⟩,Z1197,(R u101 Z1995 101),Z2889⟩,⟨⟨Z713,Z3973,Z713,Z713⟩,(R u85 Z1482 85),Z2332,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z898,Z4060,Z898,Z898⟩,Z1646,Z2579⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1065 85),Z4139,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1876 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3922,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1222,Z2031,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z749,Z3990,Z749,Z749⟩,Z1514,(R u106 Z2368 106),Z3328⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z944,Z4077,Z944,Z944⟩,Z1724,(R Z2645 u123 123)⟩,⟨⟨Z486,Z3827,Z486,Z486⟩,⟨(R u85 Z1107 85),Z4155,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1906 37),Z2795⟩,⟨⟨(R Z644 u5 5),(R Z3939 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1282,Z2056,(R u121 Z3138 121)⟩,⟨⟨Z781,Z4009,Z781,Z781⟩,Z1538,Z2391,Z3412⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3654,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z989,Z4096,Z989,Z989⟩,Z1798,Z2664⟩,⟨⟨Z518,Z3876,Z518,Z518⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2838⟩,⟨⟨Z689,Z3956,Z689,Z689⟩,Z1341,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3207 u122 122)⟩,⟨⟨Z804,Z4026,Z804,Z804⟩,Z1559,Z2435,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,Z4031,Z809,Z809⟩,Z1569,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z305,Z3663,Z305,Z305⟩,⟨Z1012,(R Z4101 u127 127),Z1012,Z1012⟩,Z1809,Z2675⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R Z2856 u127 127)⟩,⟨⟨Z694,Z3961,Z694,Z694⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2285 37),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z827,Z4048,Z827,Z827⟩,(R Z1605 u127 127),(R u121 Z2516 121)⟩,⟨⟨Z400,Z3747,Z400,Z400⟩,⟨(R Z1040 u92 92),Z4128,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1860,Z2691⟩,⟨⟨Z558,Z3910,Z558,Z558⟩,Z1205,Z2009,Z2907⟩,⟨⟨Z720,Z3978,Z720,Z720⟩,Z1496,Z2345,Z3316⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4065,Z920,Z920⟩,(R Z1655 u92 92),(R Z2591 u122 122)⟩,⟨⟨(R Z455 u105 105),Z3783,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u21 Z1077 21),Z4144,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1889 101),Z2768⟩,⟨⟨Z593,Z3927,Z593,Z593⟩,Z1227,Z2045,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z769,Z3997,Z769,Z769⟩,Z1519,(R u106 Z2374 106),Z3341⟩⟩,⟨⟨⟨Z177,Z3618,Z177,Z177⟩,⟨Z968,Z4084,Z968,Z968⟩,Z1750,Z2651⟩,⟨⟨(R u106 Z495 106),Z3854,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1112 85),(R Z4160 u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1911 37),Z2803⟩,⟨⟨Z651,Z3944,Z651,Z651⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u106 Z2161 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z787,Z4014,Z787,Z787⟩,Z1543,Z2412,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z813,Z4035,Z813,Z813⟩,Z1575,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z331,Z3670,Z331,Z331⟩,⟨Z1016,Z4106,Z1016,Z1016⟩,Z1817,Z2679⟩,⟨⟨Z543,Z3895,Z543,Z543⟩,Z1180,(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨Z701,Z3965,Z701,Z701⟩,(R Z1393 u123 123),(R u101 Z2310 101),Z3304⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3522,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4052,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨(R u21 Z1049 21),(R Z4132 u127 127),(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1867,Z2696⟩,⟨⟨Z564,Z3915,Z564,Z564⟩,Z1215,Z2019,Z2911⟩,⟨⟨Z724,Z3982,Z724,Z724⟩,Z1504,Z2358,Z3321⟩⟩,⟨⟨⟨Z150,Z3599,Z150,Z150⟩,⟨(R Z930 u66 66),Z4070,(R Z930 u66 66),(R Z930 u66 66)⟩,Z1659,Z2613⟩,⟨⟨Z465,Z3816,Z465,Z465⟩,⟨(R u21 Z1082 21),Z4148,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1894 101),Z2777⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3932,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1232,Z2049,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z774,Z4001,Z774,Z774⟩,Z1527,Z2383,Z3382⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,⟨Z972,Z4088,Z972,Z972⟩,Z1765,Z2656⟩,⟨⟨(R u106 Z504 106),Z3862,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u21 Z1131 21),(R Z4164 u127 127),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1933 101),Z2812⟩,⟨⟨(R Z668 u69 69),Z3948,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1322,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z791,Z4018,Z791,Z791⟩,Z1547,Z2421,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3503,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z817,Z4040,Z817,Z817⟩,Z1580,Z2471⟩,⟨⟨Z335,Z3692,Z335,Z335⟩,⟨Z1027,Z4110,Z1027,Z1027⟩,(R Z1842 u44 44),Z2683⟩,⟨⟨Z547,Z3900,Z547,Z547⟩,Z1191,(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨Z706,Z3969,Z706,Z706⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3308⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4057,Z883,Z883⟩,Z1635,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z411 1),Z3761,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1061 85),Z4136,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,Z1219,Z2028,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z746,Z3986,Z746,Z746⟩,Z1511,Z2365,Z3325⟩⟩,⟨⟨⟨Z159,Z3608,Z159,Z159⟩,⟨Z936,Z4074,Z936,Z936⟩,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123)⟩,⟨⟨Z476,Z3823,Z476,Z476⟩,⟨(R u85 Z1104 85),Z4152,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1901 101),Z2792⟩,⟨⟨Z621,Z3936,Z621,Z621⟩,(R u121 Z1274 121),Z2053,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z778,Z4006,Z778,Z778⟩,Z1533,Z2388,Z3388⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z983,Z4093,Z983,Z983⟩,Z1791,Z2661⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2827⟩,⟨⟨Z677,Z3953,Z677,Z677⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2192 u41 41) u44 44),Z3200⟩,⟨⟨Z795,Z4022,Z795,Z795⟩,Z1556,(R Z2432 u127 127),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3509,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,Z4044,Z821,Z821⟩,Z1587,(R Z2483 u108 108)⟩,⟨⟨(R Z352 u69 69),Z3733,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1036 u92 92),Z4124,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1848,Z2687⟩,⟨⟨Z554,Z3904,Z554,Z554⟩,Z1199,(R u101 Z1996 101),Z2899⟩,⟨⟨Z714,Z3974,Z714,Z714⟩,(R u85 Z1487 85),Z2333,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z899,Z4061,Z899,Z899⟩,Z1647,Z2583⟩,⟨⟨(R u65 Z440 65),Z3776,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1066 85),(R Z4140 u127 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3923,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1223,Z2034,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z756,Z3991,Z756,Z756⟩,Z1515,Z2369,Z3331⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z945,(R Z4078 u127 127),Z945,Z945⟩,Z1728,(R Z2646 u123 123)⟩,⟨⟨Z488,Z3828,Z488,Z488⟩,⟨(R u85 Z1108 85),Z4156,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1907 37),Z2796⟩,⟨⟨Z645,Z3940,Z645,Z645⟩,Z1288,Z2057,(R u121 Z3150 121)⟩,⟨⟨Z783,Z4010,Z783,Z783⟩,Z1539,Z2392,Z3413⟩⟩,⟨⟨⟨Z287,Z3656,Z287,Z287⟩,⟨Z992,Z4097,Z992,Z992⟩,Z1799,Z2665⟩,⟨⟨Z519,Z3877,Z519,Z519⟩,(R u85 Z1158 85),Z1957,Z2839⟩,⟨⟨Z690,Z3957,Z690,Z690⟩,Z1358,(R (R Z2221 u108 108) u123 123),(R Z3209 u122 122)⟩,⟨⟨Z805,Z4027,Z805,Z805⟩,Z1560,Z2437,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,Z4032,Z810,Z810⟩,Z1570,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z308,Z3665,Z308,Z308⟩,⟨(R Z1013 u28 28),(R Z4102 u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1811,Z2676⟩,⟨⟨Z539,Z3882,Z539,Z539⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R Z2858 u127 127)⟩,⟨⟨Z695,Z3962,Z695,Z695⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2291 37),Z3301⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z830,(R Z4049 u127 127),Z830,Z830⟩,Z1606,Z2537⟩,⟨⟨Z401,Z3749,Z401,Z401⟩,⟨(R Z1041 u92 92),Z4129,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1863,Z2692⟩,⟨⟨Z559,Z3911,Z559,Z559⟩,Z1206,Z2011,Z2908⟩,⟨⟨Z721,Z3979,Z721,Z721⟩,Z1500,Z2349,Z3317⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z922,Z4066,Z922,Z922⟩,Z1656,(R Z2592 u122 122)⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨(R u21 Z1078 21),Z4145,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1890 101),Z2770⟩,⟨⟨(R Z613 u108 108),Z3928,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1228,Z2046,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z771,Z3998,Z771,Z771⟩,Z1520,Z2375,Z3373⟩⟩,⟨⟨⟨Z184,Z3619,Z184,Z184⟩,⟨Z969,Z4085,Z969,Z969⟩,(R u106 Z1752 106),Z2653⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,⟨Z1128,(R Z4161 u127 127),Z1128,Z1128⟩,(R u37 Z1913 37),Z2804⟩,⟨⟨Z656,Z3945,Z656,Z656⟩,(R (R Z1313 u25 25) u58 58),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z788,(R Z4015 u127 127),Z788,Z788⟩,Z1544,Z2413,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z4036,Z814,Z814⟩,Z1576,Z2464⟩,⟨⟨Z332,Z3689,Z332,Z332⟩,⟨Z1018,Z4107,Z1018,Z1018⟩,Z1818,Z2680⟩,⟨⟨Z544,Z3896,Z544,Z544⟩,Z1182,(R u37 Z1973 37),(R Z2881 u64 64)⟩,⟨⟨Z703,Z3966,Z703,Z703⟩,Z1447,(R u101 Z2311 101),Z3305⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4053,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨(R u21 Z1050 21),Z4133,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R Z1868 u108 108),Z2697⟩,⟨⟨Z565,Z3916,Z565,Z565⟩,Z1216,Z2022,(R u121 Z2939 121)⟩,⟨⟨Z736,Z3983,Z736,Z736⟩,Z1506,Z2359,Z3322⟩⟩,⟨⟨⟨Z155,Z3602,Z155,Z155⟩,⟨(R Z932 u66 66),Z4071,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u37 (R u1 Z1666 1) 37),Z2627⟩,⟨⟨Z470,Z3817,Z470,Z470⟩,⟨(R u21 Z1083 21),Z4149,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1895 101),Z2778⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3933,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u121 Z1265 121),Z2050,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z775,Z4002,Z775,Z775⟩,Z1529,Z2385,Z3384⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3635,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z979,Z4089,Z979,Z979⟩,Z1770,Z2657⟩,⟨⟨(R Z506 u66 66),Z3863,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u21 Z1132 21),Z4165,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1934 101),Z2814⟩,⟨⟨(R Z669 u69 69),Z3949,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1331,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3186⟩,⟨⟨Z792,Z4019,Z792,Z792⟩,Z1550,Z2426,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z818,Z4041,Z818,Z818⟩,Z1582,Z2475⟩,⟨⟨Z336,Z3694,Z336,Z336⟩,⟨Z1028,Z4111,Z1028,Z1028⟩,(R Z1843 u44 44),Z2684⟩,⟨⟨Z548,Z3901,Z548,Z548⟩,Z1193,(R u101 Z1987 101),Z2887⟩,⟨⟨Z709,Z3971,Z709,Z709⟩,(R u85 Z1475 85),(R Z2325 u105 105),Z3309⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,Z4058,Z894,Z894⟩,Z1636,Z2570⟩,⟨⟨(R u1 Z417 1),Z3762,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1062 85),Z4137,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z586 u28 28),Z3920,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1220,Z2029,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z747,Z3987,Z747,Z747⟩,Z1512,(R u106 Z2366 106),Z3326⟩⟩,⟨⟨⟨Z160,Z3609,Z160,Z160⟩,⟨Z941,Z4075,Z941,Z941⟩,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R Z481 u42 42),Z3825,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 Z1105 85),(R Z4153 u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z622,Z3937,Z622,Z622⟩,(R u121 Z1277 121),Z2054,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z779,Z4007,Z779,Z779⟩,Z1536,Z2389,Z3395⟩⟩,⟨⟨⟨Z258,Z3651,Z258,Z258⟩,⟨Z984,Z4094,Z984,Z984⟩,Z1796,Z2662⟩,⟨⟨Z516,Z3874,Z516,Z516⟩,Z1154,(R u101 Z1939 101),Z2829⟩,⟨⟨Z678,Z3954,Z678,Z678⟩,(R Z1339 u122 122),(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3205 u122 122)⟩,⟨⟨Z796,Z4024,Z796,Z796⟩,Z1557,(R Z2433 u127 127),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z822,Z4045,Z822,Z822⟩,Z1591,(R Z2484 u108 108)⟩,⟨⟨Z375,Z3742,Z375,Z375⟩,⟨(R Z1037 u92 92),Z4125,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1851,Z2688⟩,⟨⟨Z555,Z3906,Z555,Z555⟩,Z1200,(R u101 Z1997 101),Z2902⟩,⟨⟨Z715,Z3975,Z715,Z715⟩,(R u85 Z1488 85),Z2339,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z903,Z4062,Z903,Z903⟩,Z1648,Z2586⟩,⟨⟨(R u65 Z443 65),Z3778,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1069 85),Z4141,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1880 37),Z2753⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3924,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1224,Z2042,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z760,Z3992,Z760,Z760⟩,Z1516,Z2371,Z3334⟩⟩,⟨⟨⟨Z174,Z3615,Z174,Z174⟩,⟨Z946,Z4079,Z946,Z946⟩,(R Z1734 u42 42),Z2647⟩,⟨⟨(R u106 Z489 106),Z3829,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u85 Z1109 85),Z4157,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1908 37),Z2797⟩,⟨⟨Z647,Z3941,Z647,Z647⟩,Z1305,Z2058,(R Z3155 u127 127)⟩,⟨⟨Z784,Z4011,Z784,Z784⟩,Z1540,Z2401,Z3417⟩⟩,⟨⟨⟨Z288,Z3658,Z288,Z288⟩,⟨Z995,Z4098,Z995,Z995⟩,Z1800,Z2666⟩,⟨⟨Z520,Z3878,Z520,Z520⟩,(R u85 Z1159 85),Z1958,Z2842⟩,⟨⟨Z691,Z3958,Z691,Z691⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2222 u105 105) u123 123),(R Z3210 u122 122)⟩,⟨⟨Z806,Z4028,Z806,Z806⟩,Z1561,Z2439,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,(R Z4033 u127 127),Z811,Z811⟩,Z1571,(R Z2459 u64 64)⟩,⟨⟨(R Z322 u5 5),Z3666,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R Z1014 u28 28),Z4104,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1813,Z2677⟩,⟨⟨Z541,Z3885,Z541,Z541⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2859⟩,⟨⟨Z697,Z3963,Z697,Z697⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2299 u41 41) u61 61),Z3302⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4050,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1608,Z2541⟩,⟨⟨Z402,Z3750,Z402,Z402⟩,⟨(R u21 Z1044 21),Z4130,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z1865 u108 108),Z2693⟩,⟨⟨Z560,Z3913,Z560,Z560⟩,Z1213,Z2016,Z2909⟩,⟨⟨Z722,(R Z3980 u127 127),Z722,Z722⟩,Z1501,(R Z2354 u42 42),Z3318⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z924,Z4067,Z924,Z924⟩,(R Z1657 u92 92),(R Z2593 u122 122)⟩,⟨⟨Z460,Z3811,Z460,Z460⟩,⟨(R u21 Z1080 21),Z4146,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1891 101),Z2771⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3930,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1230,Z2047,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,Z1521,Z2379,Z3375⟩⟩,⟨⟨⟨Z185,Z3620,Z185,Z185⟩,⟨Z970,Z4086,Z970,Z970⟩,(R u106 Z1755 106),Z2654⟩,⟨⟨(R u106 Z498 106),Z3860,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1129,Z4162,Z1129,Z1129⟩,(R u37 Z1915 37),Z2806⟩,⟨⟨(R Z665 u69 69),Z3946,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z789,(R Z4016 u127 127),Z789,Z789⟩,Z1545,Z2415,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z815,Z4037,Z815,Z815⟩,Z1578,Z2465⟩,⟨⟨Z333,Z3690,Z333,Z333⟩,⟨Z1019,Z4108,Z1019,Z1019⟩,(R Z1839 u44 44),Z2681⟩,⟨⟨Z545,Z3897,Z545,Z545⟩,Z1187,(R u37 Z1974 37),(R Z2883 u64 64)⟩,⟨⟨Z704,Z3967,Z704,Z704⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3306⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4055,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1631 u28 28) u64 64),(R Z2564 u49 49)⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4134,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1869 u108 108),Z2699⟩,⟨⟨Z566,(R Z3917 u127 127),Z566,Z566⟩,Z1217,Z2023,(R u121 Z2941 121)⟩,⟨⟨Z743,Z3984,Z743,Z743⟩,Z1507,(R u106 Z2361 106),Z3323⟩⟩,⟨⟨⟨Z156,Z3603,Z156,Z156⟩,⟨(R Z933 u66 66),Z4072,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u37 (R u1 Z1672 1) 37),Z2630⟩,⟨⟨Z471,Z3818,Z471,Z471⟩,⟨(R u21 Z1085 21),Z4150,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1896 101),Z2790⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,(R u121 Z1268 121),Z2051,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z776,Z4003,Z776,Z776⟩,Z1530,Z2386,Z3385⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3639,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z980,Z4090,Z980,Z980⟩,Z1773,Z2659⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R u21 Z1133 21),(R Z4166 u127 127),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1936 101),Z2815⟩,⟨⟨(R Z670 u69 69),Z3951,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1336 u92 92) u122 122),Z2170,Z3187⟩,⟨⟨Z793,Z4020,Z793,Z793⟩,Z1553,(R Z2429 u127 127),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z819,Z4042,Z819,Z819⟩,Z1584,Z2477⟩,⟨⟨Z343,Z3696,Z343,Z343⟩,⟨Z1031,Z4112,Z1031,Z1031⟩,(R Z1844 u44 44),Z2685⟩,⟨⟨Z550,Z3902,Z550,Z550⟩,Z1195,(R u101 Z1988 101),Z2888⟩,⟨⟨Z710,Z3972,Z710,Z710⟩,(R u85 Z1481 85),Z2329,Z3310⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z896,Z4059,Z896,Z896⟩,Z1642,Z2573⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1064 85),Z4138,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z587 u44 44),Z3921,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1221,Z2030,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z748,Z3988,Z748,Z748⟩,Z1513,(R u106 Z2367 106),Z3327⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,⟨Z943,Z4076,Z943,Z943⟩,Z1712,(R Z2644 u123 123)⟩,⟨⟨(R Z484 u42 42),Z3826,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1106 85),Z4154,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1905,Z2794⟩,⟨⟨(R Z643 u5 5),Z3938,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z1280 121),Z2055,(R u121 Z3137 121)⟩,⟨⟨Z780,Z4008,Z780,Z780⟩,Z1537,Z2390,Z3399⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3653,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z985,Z4095,Z985,Z985⟩,Z1797,Z2663⟩,⟨⟨Z517,Z3875,Z517,Z517⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z2832⟩,⟨⟨Z688,Z3955,Z688,Z688⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z797,Z4025,Z797,Z797⟩,Z1558,(R Z2434 u127 127),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z823,Z4046,Z823,Z823⟩,Z1596,(R Z2486 u108 108)⟩,⟨⟨Z379,Z3745,Z379,Z379⟩,⟨Z1038,Z4126,Z1038,Z1038⟩,Z1854,Z2689⟩,⟨⟨Z556,Z3908,Z556,Z556⟩,Z1201,(R u101 Z1998 101),Z2903⟩,⟨⟨Z718,Z3976,Z718,Z718⟩,(R u85 Z1490 85),Z2343,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3568,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4063,Z906,Z906⟩,(R Z1653 u92 92),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z446 65),Z3780,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4142,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1882 37),Z2764⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3925,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1225,Z2043,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z766,Z3993,Z766,Z766⟩,Z1517,(R u106 Z2372 106),Z3337⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z962,Z4080,Z962,Z962⟩,(R Z1737 u42 42),Z2648⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R u85 Z1110 85),Z4158,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1909 37),Z2799⟩,⟨⟨Z648,Z3942,Z648,Z648⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2060,Z3158⟩,⟨⟨Z785,Z4012,Z785,Z785⟩,Z1541,Z2408,Z3418⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3660,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1001,Z4099,Z1001,Z1001⟩,Z1801,Z2667⟩,⟨⟨Z521,Z3879,Z521,Z521⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2851⟩,⟨⟨Z692,Z3959,Z692,Z692⟩,Z1378,Z2276,(R u59 Z3228 59)⟩,⟨⟨Z807,Z4029,Z807,Z807⟩,Z1562,Z2444,Z3458⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
