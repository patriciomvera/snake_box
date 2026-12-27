import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 114912455614601) (lf 2039989)) (node (node (lf 110512261111941) (lf 138550679928886) (lf 110512261111941) (lf 110512261111941)) (lf 7315234829) (lf 14027432137) (lf 3244303)) (node (node (lf 117108257235077) (lf 136354743648356) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036711974) (lf 68725718556749) (lf 3277117)) (node (lf 102815008776339) (lf 35738221944865) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 4630683653) (lf 10470015004) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 1695949) (lf 2072701)) (node (node (lf 17043571204103) (lf 14228676692) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 990910679573102740) (lf 3440925)) (node (lf 47832446984211) (lf 12819341499) (lf 69825498701903) (lf 3457353)) (node (lf 1302559) (lf 46734412161093) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 98967321215016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26940786663433) (lf 14027432133) (lf 8523849825)) (node (node (lf 6493974569610265067656) (lf 117661166649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215908654132681342992) (lf 119311441764505) (lf 3375401)) (node (lf 118209782210711) (lf 139100906021021) (lf 12986944728738600452128) (lf 3490133)) (node (lf 18144022437905) (lf 56630151028807) (lf 15906676941) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 16040730831) (lf 3293443)) (node (node (lf 29139004465171) (lf 14228111444) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 8255168603) (lf 3375413)) (node (lf 720660063086346376) (lf 69823216705591) (lf 57731273252903) (lf 3375457)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 16040960177) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 114912455598217) (lf 1876181)) (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 6107603027) (lf 3211543)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 51131384569883) (lf 106115624304816) (lf 66527500738601) (lf 3244397))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 1925327) (lf 8389369917)) (node (node (lf 9961593105864873598982) (lf 1597536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 1540282755446358038) (lf 3490079)) (node (lf 47832446984199) (lf 33539064504349) (lf 69825364418639) (lf 3195211)) (node (lf 52231030431767) (lf 55530236715013) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 11208417415) (lf 116559507521576) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 15906480325) (lf 8523620417)) (node (node (lf 1204243) (lf 13422649416) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 136903762026697) (lf 3162411)) (node (lf 1253401) (lf 106115557073053) (lf 57731139264549) (lf 3473751)) (node (lf 35736342732825) (lf 56630687948871) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 136351522422836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876603) (lf 8781650092566125265038) (lf 3482023)) (node (node (lf 46731190542357) (lf 136353804124246) (lf 46731190542357) (lf 46731190542357)) (lf 92484965266054652776169490) (lf 14967087323) (lf 3506485)) (node (lf 972865490711134344) (lf 69823216607263) (lf 13208364209916567142438) (lf 3539297)) (node (lf 725166411895472272) (lf 57729259987013) (lf 130857454665904) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 8560226109437932765320) (lf 16712007896)) (node (node (lf 42333143965709) (lf 125357211287616) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 6107586579) (lf 3473689)) (node (node (lf 17044108140551) (lf 16644923512) (lf 17044108140551) (lf 17044108140551)) (lf 12282282134) (lf 139103053652125) (lf 3260741)) (node (lf 85837127663780156267462668) (lf 106115489988768) (lf 15638257865) (lf 3244399))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 6241787981) (lf 8523833439)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 119311441649815) (lf 3244321)) (node (lf 100615985504407) (lf 68723839311925) (lf 122610245099679) (lf 3342667)) (node (lf 88521357615255) (lf 97926090784102505085681668) (lf 1007723) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 126455112319016) (lf 22541129293831) (lf 22541129293831)) (lf 128104447402149) (lf 6376005711) (lf 8120967233)) (node (node (lf 82814444134824463330082835) (lf 117661971955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766673) (lf 1117012018962530504) (lf 3309867)) (node (lf 10330320810210796666888) (lf 139100905906333) (lf 57731139018789) (lf 3178845)) (node (lf 53328528744465) (lf 118211393167559) (lf 69826438094895) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 53331750412305) (lf 3383707)) (node (node (lf 29139004465157) (lf 15435874400) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3424567)) (node (lf 50029859676187) (lf 106115691405471) (lf 130857454854310) (lf 3342691)) (node (lf 811043) (lf 44535120437257) (lf 1007667) (lf 13087473688)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 745549) (lf 8523833435)) (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 1531274456545771540) (lf 3277083)) (node (node (lf 47830433718279) (lf 1925246) (lf 47830433718279) (lf 47830433718279)) (lf 4228341787) (lf 69825498701915) (lf 3227975)) (node (lf 121506840682637) (lf 811075) (lf 128108608430249) (lf 3359091))) (node (node (node (lf 4764803079) (lf 786467) (lf 4764803079) (lf 4764803079)) (lf 1035923583082487942) (lf 7315497029) (lf 69827243532351)) (node (node (lf 82209907356971112272592904) (lf 16913031292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622121) (lf 118761685827734) (lf 3309861)) (node (lf 118209782161559) (lf 95509714830349899919622172) (lf 6510338141) (lf 3375445)) (node (lf 1318945) (lf 8412634141899923931268) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 22541129293829) (lf 11275321384) (lf 22541129293829) (lf 22541129293829)) (lf 8560081976655523119240) (lf 5302181903) (lf 3195139)) (node (node (lf 1220629) (lf 14227955796) (lf 1220629) (lf 1220629)) (lf 12953460905) (lf 6376104027) (lf 3522863)) (node (lf 1261025489527668744) (lf 35738356211759) (lf 13134568224772871192612) (lf 3211615)) (node (lf 88521357631641) (lf 127007083520135) (lf 16040911023) (lf 116557896908816))) (node (node (node (lf 92918464454789) (lf 12214599734) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 12396644407632502292552) (lf 3326217)) (node (node (lf 117108257235091) (lf 16912449632) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3359035)) (node (lf 87421711769747) (lf 105015911309471) (lf 1908841) (lf 3506533)) (node (lf 29139809902597) (lf 12101532526851584983048) (lf 1666398938913718322) (lf 10201333784))))) (node (node (node (node (node (lf 548869) (lf 10201579544) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 119310502125705) (lf 2072805)) (node (node (lf 92919001391241) (lf 12214845494) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 14027399313) (lf 3326223)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711958) (lf 51132995575837) (lf 3309885)) (node (lf 981886983952621714) (lf 4362477601) (lf 66527500754985) (lf 3506535))) (node (node (node (lf 4630814725) (lf 92369580261406) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1679555) (lf 68727732019293)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 4228243471) (lf 1761367) (lf 3490077)) (node (lf 30238650327047) (lf 104466222637210) (lf 69825498701855) (lf 3490121)) (node (lf 52229017165847) (lf 55530505183301) (lf 16712016073) (lf 3375481))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 57727112241161) (lf 14832771277) (lf 8523849793)) (node (node (lf 7674638256168252850316) (lf 13422559304) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 136903762043081) (lf 3408169)) (node (lf 118209782145159) (lf 106115557138605) (lf 6913040483) (lf 3539285)) (node (lf 53328528793625) (lf 56630687899719) (lf 16980484301) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 12080382004) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 14027448463) (lf 3326211)) (node (node (lf 46731190509587) (lf 14362083414) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 6376087579) (lf 3391797)) (node (lf 7969714099905612644488) (lf 34638307647519) (lf 13208364209916567371846) (lf 3408225)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 130857723298000) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 1026915284316102788) (lf 119310502109321) (lf 1876149)) (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 5704933395) (lf 3277079)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 104465886920854) (lf 139103053766869) (lf 3547567)) (node (lf 51131384602653) (lf 106115624304800) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 11074084997) (lf 117658348077086) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 1794243) (lf 68726792364093)) (node (node (lf 87420906365063) (lf 15301640259) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 1540278906820018198) (lf 3522847)) (node (lf 84022336846697872777953286) (lf 68723570860085) (lf 52232641437727) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 893035) (lf 3506553))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 14832738445) (lf 8389599329)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 119311307448473) (lf 3195179)) (node (lf 13745439023113) (lf 139101174472877) (lf 59930162520133) (lf 3490135)) (node (lf 53328528777241) (lf 56630687883271) (lf 1957999) (lf 3244417))) (node (node (node (lf 79791760605869319544422404) (lf 138550545711156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 10994736881380318609442) (lf 1712209) (lf 3514795)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 14967070875) (lf 3522869)) (node (lf 972865490711117960) (lf 96111964126363120197550110) (lf 128108608413863) (lf 3162467)) (node (lf 303139) (lf 40136939708425) (lf 129757943038128) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 8560262138234951729288) (lf 8523849851)) (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 1744981) (lf 3490073)) (node (node (lf 30238650343447) (lf 16912449643) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 995415378645057692) (lf 3293509)) (node (lf 85837127663781805736230924) (lf 565315) (lf 15638257833) (lf 3285391))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 7315529805) (lf 8523735135)) (node (node (lf 927837191354310790) (lf 16643981379) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 122060287959238) (lf 3326241)) (node (lf 118208171548823) (lf 33538661785629) (lf 122609976598687) (lf 3178833)) (node (lf 105014031999119) (lf 97926681079912863791333380) (lf 1941739) (lf 3277179))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 97318121824393) (lf 7449747535) (lf 1729451534465302592)) (node (node (lf 10134659219) (lf 14227865684) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 977398781112287384) (lf 3326251)) (node (lf 1261025489527685140) (lf 9298010295745849426076) (lf 13134568226422340206660) (lf 3277149)) (node (lf 53330676293657) (lf 127007486189767) (lf 13503516619794991923246) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 110511187370119) (lf 110511187370119)) (lf 128655344124076) (lf 53331750395977) (lf 3457287)) (node (node (lf 46732801187861) (lf 876640) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125476) (lf 68725718605909) (lf 3473719)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 1071984270166769830) (lf 3375461)) (node (lf 1351717) (lf 57729796874249) (lf 811091) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 745551) (lf 8523833403)) (node (node (lf 95118293082253) (lf 12885934144) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1531270608053633044) (lf 3326235)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 8254906427) (lf 53332690001999) (lf 3342663)) (node (lf 8117414157133615939732) (lf 1614019) (lf 16712016101) (lf 3391859))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 1035927981531652230) (lf 5167947789) (lf 69826438225983)) (node (node (lf 82209907429028706310520840) (lf 1032259) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189333009) (lf 122060220711062) (lf 3211559)) (node (lf 100615985488019) (lf 106115557187765) (lf 53332690051105) (lf 3391829)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 7449862223) (lf 3227907)) (node (node (lf 15944596496403) (lf 15772319828) (lf 15944596496403) (lf 15944596496403)) (lf 11879653521) (lf 8255152219) (lf 3178801)) (node (lf 88520954929289) (lf 35738356211743) (lf 13134568226422339960868) (lf 3277151)) (node (lf 106113677910173) (lf 127008023109831) (lf 16040714415) (lf 117657408552976))) (node (node (node (lf 110510650499205) (lf 125356540198966) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 12396576851988690042896) (lf 3178765)) (node (node (lf 117108525670547) (lf 1032288) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 53332555767837) (lf 3391803)) (node (lf 102815008792731) (lf 105015642808479) (lf 66527500755045) (lf 3539301)) (node (lf 55528894308389) (lf 12101532530700077023240) (lf 2072825) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 86871887822876) (lf 155655) (lf 155655)) (lf 88255274414894044026257412) (lf 128106595147913) (lf 2072789)) (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 941365585509941392) (lf 3522833)) (node (node (lf 6641530511650192507012) (lf 15301853284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396146124410372118) (lf 68725718556701) (lf 3211583)) (node (lf 1286173) (lf 106115691421857) (lf 57731273269289) (lf 3539303))) (node (node (node (lf 78582687194285503361908741) (lf 100066161770526) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811120685952352403462) (lf 1695939) (lf 68727731888189)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 7449600047) (lf 52232641372183) (lf 3522845)) (node (lf 47830836371463) (lf 1548349) (lf 69825364451415) (lf 3539273)) (node (lf 52231030448159) (lf 55531042054213) (lf 16712016041) (lf 3408249))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 15906513101) (lf 8523817057)) (node (node (lf 7674638256168252850312) (lf 125357748158536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 119311441666201) (lf 3457321)) (node (lf 7895918115861830975622) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 53328528793617) (lf 47833655336967) (lf 16980484269) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 483375) (lf 14966972615) (lf 3350935)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 8255135771) (lf 3424565)) (node (lf 972865490711134356) (lf 69823216672815) (lf 13208364209916567371814) (lf 3490145)) (node (lf 106113677893777) (lf 1646665) (lf 130857723297968) (lf 9664708624)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 1026919682362613892) (lf 119311039013001) (lf 2039929)) (node (node (lf 15944059559941) (lf 117660629778496) (lf 15944059559941) (lf 15944059559941)) (lf 15906218149) (lf 6107619411) (lf 3375385)) (node (node (lf 30238247673875) (lf 15436071014) (lf 30238247673875) (lf 30238247673875)) (lf 12752183462) (lf 139103053766813) (lf 3178821)) (node (lf 85837127537679366701088780) (lf 869299194305052832) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 13221568645) (lf 10603986974) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 1053962173398220994) (lf 14020088513050138345532)) (node (node (lf 96217938927759) (lf 15302418532) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 1540282755446259734) (lf 3178785)) (node (lf 84023517546408279781031942) (lf 35738221977645) (lf 69825364418591) (lf 3260747)) (node (lf 86441664369572614550798350) (lf 46734412128261) (lf 909419) (lf 3539321))) (node (node (node (lf 13356032135) (lf 11275075624) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 1695823) (lf 8389599297)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 136903762026649) (lf 3244331)) (node (lf 18143619768329) (lf 139101174472861) (lf 59930162520101) (lf 3539287)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 69826438291535) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 12080627764) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 53331750412361) (lf 3522821)) (node (node (lf 46730922074117) (lf 14362329174) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 122060556427418) (lf 3359031)) (node (lf 1269787) (lf 96114251527134608856825886) (lf 131407143297191) (lf 3228003)) (node (lf 319523) (lf 57729796874311) (lf 1007715) (lf 105563317338136)))) (node (node (node (node (lf 106662426886276) (lf 10469769244) (lf 106662426886276) (lf 106662426886276)) (lf 56628003282983) (lf 8560262142083443769480) (lf 8389615707)) (node (node (lf 9887797121271134789636) (lf 12885778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433647) (lf 51132995510293) (lf 3522841)) (node (node (lf 47830836387863) (lf 16913358972) (lf 47830836387863) (lf 47830836387863)) (lf 4094124083) (lf 1826911) (lf 3342661)) (node (lf 121506840682651) (lf 581699) (lf 136904835915977) (lf 3342703))) (node (node (node (lf 1543577607) (lf 138549069316126) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 5436448781) (lf 8523604031)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 999917878962077846) (lf 3178789)) (node (lf 100615582834823) (lf 68723570810925) (lf 122610177982670) (lf 3244369)) (node (lf 7010483411371519295630) (lf 117111747322053) (lf 1958123) (lf 3309947))) (node (node (node (lf 40133852209159) (lf 136350717116456) (lf 40133852209159) (lf 40133852209159)) (lf 792726454291169416) (lf 6375989319) (lf 3162371)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 1117012018962530456) (lf 3408175)) (node (lf 1261021641035644936) (lf 1564735) (lf 13134568226422340206628) (lf 3293533)) (node (lf 87046201075363972919820312) (lf 127008023060679) (lf 13503584176538449985582) (lf 9664225296))) (node (node (node (lf 110512261111943) (lf 116560447045686) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 53331750395921) (lf 3178761)) (node (node (lf 46732801122309) (lf 1925216) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125460) (lf 51133398294557) (lf 3506487)) (node (lf 10404369013426501156891) (lf 106115691372703) (lf 127558852591782) (lf 3391845)) (node (lf 29140078370853) (lf 12101532530700077023300) (lf 811059) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 876635) (lf 8255135803)) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 12544200348022960848916) (lf 3375389)) (node (node (lf 30238650327059) (lf 16644030584) (lf 30238650327059) (lf 30238650327059)) (lf 8254873627) (lf 69825498701911) (lf 3375433)) (node (lf 8117414155484147122316) (lf 1630403) (lf 15638241481) (lf 3506547))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7315628109) (lf 14093884496544365527102)) (node (node (lf 82209907429036952849072140) (lf 1597566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 119311441764553) (lf 3227943)) (node (lf 118209782145171) (lf 106115557187741) (lf 6510338081) (lf 3424597)) (node (lf 18144022470673) (lf 1630279) (lf 13429788191944845393964) (lf 3506557))) (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 6375989263) (lf 3252619)) (node (node (lf 29138736029715) (lf 136353669906516) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 6241869851) (lf 3277107)) (node (lf 119307280507017) (lf 69823350956087) (lf 130307497435301) (lf 3318163)) (node (lf 106113677910169) (lf 127008023044231) (lf 1076488969238724782) (lf 9664462864))) (node (node (node (lf 92919001325701) (lf 12214689846) (lf 92919001325701) (lf 92919001325701)) (lf 4094009357) (lf 14027448521) (lf 3244301)) (node (node (lf 86321931657349) (lf 126459138850916) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 68725987057741) (lf 3178813)) (node (lf 120407194837147) (lf 860289795624386718) (lf 57731273498697) (lf 3359079)) (node (lf 55528088969221) (lf 12101532530700077006856) (lf 2040037) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 119311039013061) (lf 2072757)) (node (node (lf 110512261243017) (lf 13087801408) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 5839167571) (lf 3490067)) (node (node (lf 7822230220957683957892) (lf 15435915366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973036613654) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 33537051025429) (lf 869299194305052832) (lf 66527500738633) (lf 3178861))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 1794255) (lf 8389500989)) (node (node (lf 43433863667727) (lf 786499) (lf 43433863667727) (lf 43433863667727)) (lf 91277957943850287122137102) (lf 1540282755446358086) (lf 3359007)) (node (lf 47832447049751) (lf 35738222026805) (lf 52232909938719) (lf 3162443)) (node (lf 34636696870935) (lf 46734143692805) (lf 15638012073) (lf 3449251))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 57727649128457) (lf 14027432077) (lf 8523817025)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 136903762043033) (lf 3522857)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 1876069) (lf 3408215)) (node (lf 18143888220177) (lf 56629748359175) (lf 15906480301) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 12080472116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876591) (lf 16040714439) (lf 3416479)) (node (node (lf 29139004497941) (lf 15772336214) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 104576584825608357357961242) (lf 3473717)) (node (lf 972861642219094152) (lf 69823216672799) (lf 13208337187768711561254) (lf 3514795)) (node (lf 106113677861009) (lf 44535120453701) (lf 130857723101360) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 8560262142083443769540) (lf 25233924200)) (node (node (lf 24740957921293) (lf 12885688384) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 5839151123) (lf 3408153)) (node (node (lf 47830433718291) (lf 16643981419) (lf 47830433718291) (lf 47830433718291)) (lf 12752183446) (lf 139103053717709) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 106115624206496) (lf 16712016103) (lf 3211631))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 5436448837) (lf 139104060407996)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 122610110881943) (lf 3211553)) (node (lf 118207768879251) (lf 35738221977629) (lf 105785658228184424664121374) (lf 3293515)) (node (lf 86441664369572614550765582) (lf 55531042021381) (lf 876643) (lf 3187075))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 5436465223) (lf 8389402689)) (node (node (lf 1812127763) (lf 13422805064) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 136903761928345) (lf 3260715)) (node (lf 10330320810210796666888) (lf 139100905971869) (lf 55531981545509) (lf 3359067)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 69826438291503) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 105565330604086) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 44535523123217) (lf 3547567)) (node (node (lf 46732801155093) (lf 15301640288) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 1810525) (lf 3408183)) (node (lf 32437673631771) (lf 106115691405495) (lf 130857454854342) (lf 3309923)) (node (lf 417827) (lf 57729796874309) (lf 1007699) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 30239321546759) (lf 647245) (lf 8389615675)) (node (node (lf 86321394720901) (lf 136352327729216) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 1531274456545771588) (lf 3244315)) (node (node (lf 30238247673863) (lf 1032299) (lf 30238247673863) (lf 30238247673863)) (lf 8254890043) (lf 53332690034775) (lf 3211591)) (node (lf 121506840682645) (lf 680003) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 2617319431) (lf 10604232734) (lf 2617319431) (lf 2617319431)) (lf 819750800968704134) (lf 6241755205) (lf 69827243663455)) (node (node (lf 44531361882121) (lf 16912449603) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 122060287959190) (lf 3227941)) (node (lf 118207768879239) (lf 68723570810909) (lf 122610177917086) (lf 3342673)) (node (lf 8191210140627843072142) (lf 117111478853765) (lf 1941613) (lf 3342715))) (node (node (node (lf 40134925950983) (lf 138549740404776) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915957412) (lf 7449731143) (lf 3187075)) (node (node (lf 84672462880915) (lf 126458065109076) (lf 84672462880915) (lf 84672462880915)) (lf 106114751733905) (lf 1117012018828214424) (lf 3457327)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 13134550210374361710628) (lf 3342685)) (node (lf 87046201075363972919820304) (lf 118210990497927) (lf 16040911055) (lf 109960827043856))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 53331750363153) (lf 3227913)) (node (node (lf 86321931657363) (lf 16643981408) (lf 86321931657363) (lf 86321931657363)) (lf 1387137825643986964) (lf 53332555767885) (lf 3522871)) (node (lf 10404369013426501148690) (lf 106115691307167) (lf 1071984270166769830) (lf 3457381)) (node (lf 55528357437477) (lf 12101424440460528091144) (lf 679987) (lf 117657945423896)))) (node (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 12175328519692063703106) (lf 114248139091603012690067514)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (lf 3154436111) (lf 1531274456545656852) (lf 3391773)) (node (node (lf 47830836371475) (lf 16912466044) (lf 47830836371475) (lf 47830836371475)) (lf 94905178124558541550665754) (lf 53332690001951) (lf 3408201)) (node (lf 8117414157133615890572) (lf 1613893) (lf 15638241449) (lf 3539315))) (node (node (node (lf 4765048839) (lf 1032227) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 7315496973) (lf 8523849849)) (node (node (lf 114909770817673) (lf 116561655005256) (lf 114909770817673) (lf 114909770817673)) (lf 26941055115281) (lf 136903762043093) (lf 3309863)) (node (lf 100615985488007) (lf 139101174472891) (lf 6510321697) (lf 3473749)) (node (lf 53328528793629) (lf 47834058006599) (lf 16980484325) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 109963242962996) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915941000) (lf 14027448519) (lf 3260675)) (node (node (lf 46730922074131) (lf 138552693194836) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 6376087635) (lf 3309875)) (node (lf 119307280490633) (lf 34638576148511) (lf 1892455) (lf 3342687)) (node (lf 106113677910161) (lf 7896134315035445444742) (lf 16040960209) (lf 125353990062096))) (node (node (node (lf 110511187370117) (lf 136351656640566) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 14027448465) (lf 3211535)) (node (node (lf 99516339658901) (lf 15301697636) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 68725987057693) (lf 3244349)) (node (lf 120409073885339) (lf 1581121) (lf 57731273498665) (lf 3408231)) (node (lf 55528894341157) (lf 119311039013063) (lf 2040021) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a30fc5b10c3d 0x146c25349218786 0x4a400349238792 0x121c25449258242) (w 0x24a63dc8774924f 0x1a3433887450959 0x24b628f892b82ae 0xbd2497c51f0959)) (q (w 0x24ce16f893181de 0x1c7449ac7c30e89 0x24e63e186ec926f 0x54c181893b8d1a) (w 0x24fe077893d85be 0x9ac1b282130601 0x197435a86cd0406 0x1c32a865b0cae))) (q (q (w 0x94e12983869283 0x1a324a1c11b02a5 0x17dc2544945926a 0x252616f8302928f) (w 0x121c24c494b824e 0x1f063e187c0929b 0x24ba4a7c0e705e9 0x16fc432492f822a)) (q (w 0x181c48d495190d6 0xddc13949538c02 0x7740b4495586e2 0x2224264888a92af) (w 0x133c45f4959912e 0x132c46e495b899a 0x1fd24adc95b1196 0x256c3ff87f30992)))) (q (q (q (w 0x23dc26788c292b7 0x1ee434f495d8ff2 0x1d143e187388d3f 0x1b943d386a092bf) (w 0xbc6178819312c3 0x1d824b1c1dd1059 0x257c24d49658f86 0x25a624384a712cf)) (q (w 0x1e6633887990bf1 0x238a372c7a70dc9 0x1d224b5c8c3098a 0x1b824b6c7810f2e) (w 0x25c6180896f9272 0x155a4b9c5a90c21 0x1ee439d49758be6 0x1d124bcc76312ef))) (q (q (w 0x1d924b2c54112ca 0xc740bb47658ece 0xf5425c431d89ca 0x1cf63d3873c89cb) (w 0x25ee0c9849d0d42 0x23ba4bcc9790a81 0x1a24095497d8af6 0x1a262d186108257)) (q (w 0x137627184dd0a81 0xc024bfc2cd04e5 0xe424c0c2a3053e 0x1bb4180498385b2) (w 0x261e16f82f6930b 0x18044c4c5fb10d5 0x26362df862e9317 0x2372351c66b0d45))))) (q (q (q (q (w 0x26462fd898f8c0a 0x107c368875d0e5d 0x17ec434499384d6 0xb641c449958c0e) (w 0x26661eb8014932f 0x1b4e13586650da5 0x25c616f8971130d 0x266e1ba822b0615)) (q (w 0x10524cec5f50aad 0x1b8a4cfc4130882 0x22d400a49a18f72 0x14442e1862e916b) (w 0x1d043b386e89347 0x126c4d3c2f7134b 0x131426788e89353 0x232c26388c09357))) (q (q (w 0x1e5c39f49ab9356 0x155c24d89ad8eee 0x26c6113830a935f 0x26ce17c85f70939) (w 0x26624dac7670e81 0xb6412f4999873a 0x26e60f1888e936f 0x18ba4ddc1d91059)) (q (w 0x25dc3d249bd8b6e 0x1df24e0c49b137f 0x7740b049c38f86 0x271e2fb849a938b) (w 0xc42368c6d104d5 0xb641c749c9845a 0x171416785ea9397 0xc0c33386ee939b)))) (q (q (q (w 0x273e4c382df0dc6 0x17924e8c4ff0325 0x274e2d3825f051a 0x27562d382d904b9) (w 0x275e0f1834d0721 0x5aa4ecc6e50f75 0x13ac29a49db81fa 0x6d60db81b508ca)) (q (w 0x1bc229ac5f705e9 0x1e8432d46f18f4e 0x277600386cd0f4f 0x107c00387a70e55) (w 0x277e011824a8f4f 0x1caa4f0c2df05e5 0x147425349e38f42 0x1cec3dc871e93cb))) (q (q (w 0x5f428684ec93cf 0x27a616f830089db 0xd061a0835104e5 0x198a1a8c1fb0aad) (w 0x1ebc39346638cca 0x154a332c41f0cf6 0x1dd424b89eb8be6 0x1d2a333c6670e76)) (q (w 0x27b637a87758ece 0x27a24f7c1fb0491 0x3cc24c49f186ba 0x16dc2f149f389f6) (w 0x17ec320880093eb 0x7ec2c5855693ef 0x27ee1b7838a93f3 0x22224fbc9f71005)))))) (q (q (q (q (q (w 0x129a4fec891074a 0xa1c2f149ff890e 0x178c2e482878bd2 0x27b64f683049403) (w 0x1c8a496c1151259 0x193c44d47238ece 0x1a52502c6411407 0x190447046958cde)) (q (w 0x2552504c5ff140f 0x76c1c8838f0692 0x255419e838a9417 0x28360ed82cd04e6) (w 0x2022507c3a5092d 0x19044364a1181d2 0x1cf43dd4a138c02 0x197432d80068f77))) (q (q (w 0x261633889848cbb 0xa341c880bf04bd 0x11142e484850522 0x17a42f283ff08be) (w 0x184416c89190c42 0x17f42b586410ada 0x23b205fc6411406 0xe9424388cf07aa)) (q (w 0x19ac3a0849f0932 0x24140fd82f70dd2 0x285642c80ef0bfa 0x2c41b781db036d) (w 0x9cc41b81090a2a 0x24bc25584a705ba 0xffc47685e9050e 0xe9446783d507a6)))) (q (q (q (w 0x189c19b85591042 0x17f448281fb05f6 0x18443a287770dd2 0x8cc33886690cd6) (w 0x220c39c873f0e82 0x17d42fb82df0932 0x2464327889b142a 0x15ac02683bd10b2)) (q (w 0x3bc05f84f90ada 0x2792058ca0913ee 0x2fe243849912be 0x6de15682a90711) (w 0xbdc143c5f70931 0x178e23585e287ff 0x1722058c6410161 0x11162f285e9088a))) (q (q (w 0x284a313c58b07f1 0x17c0ab40b18162 0x189e03286268cd3 0x1bda335c66f0d8d) (w 0x8a413946c78cde 0x24be07789868def 0x2312337c66f0dd5 0x9aa375c3af074e)) (q (w 0x1b3413549dd93ba 0x28262fa83008d9b 0x562509c06507f1 0x1cac20f4a158372) (w 0xcee19d8272942f 0x1a3a50cc5fb123d 0x28763718a1b8f72 0xbda50fc9290e3d))))) (q (q (q (q (w 0x1b8e371873b138e 0xbda39dc9290d85 0xd9c49f4a2181de 0x1e5c3904a238226) (w 0x28460778a108e43 0x288a512c9e70935 0x25c0cf4a278386 0x28ae4bb868e9453)) (q (w 0x195632b8655000d 0x1b8a32bc6491431 0xe940fd81591436 0x17f44c5890301de) (w 0xdd441a46e380ca 0x1b8c258830f0386 0x15ac11688570c22 0x195c44c83d5119a))) (q (q (w 0x28b616e8a0a9437 0x74440f88350fc6 0x28be48a81cb0386 0x171c1c881df0909) (w 0x17942f484450522 0x288c42b883505b2 0x17f44c58a2f0dc6 0x286c4408915119a)) (q (w 0xf6c1ea856d0ad6 0x121632b88991432 0x17f44c581fb1205 0x2c42fd84848caf) (w 0x24d4370448593ee 0x1b163cb86c48dc7 0x25142554a1b8d22 0x28c64f2891e945f)))) (q (q (q (w 0xb7c519c9ed0955 0xdd41c54a358236 0x70c44c8835146f 0x226251cc1b903a6) (w 0xdd448f8a3b8c92 0x42408a830f106a 0xbec1928a3902a6 0x1d14338868d0dc2)) (q (w 0x215c32b8a3101de 0x262c51a8881045a 0x8441de88eb090e 0x2882242c48513ee) (w 0x28ac0a946718cde 0x45c0ab49f78932 0x121605884849463 0x24b21c3c1df070d))) (q (q (w 0x121c4fb492d8386 0x28e624389e4946b 0x121251ec1151049 0x287417b44858bf6) (w 0xb7c1824a3f82b2 0x290e03281569483 0x562058c0b111bd 0x162c1254a4581d6)) (q (w 0x12140584a4783f6 0x19452340b18bf6 0x212c28e8858890b 0x2c62ff80b09493) (w 0x292e07984fb017d 0x1f0c3b989f50ab5 0xe942c58a390e8a 0x215c481891f0cae))))))) (q (q (q (q (q (q (w 0x17f446f88eb119a 0x131c1ef845f0bf6 0x1341ce83bd0c22 0x2c4116856d0ad6) (w 0x2c4267861093eb 0x27d62ff89f50ad6 0x1bb4526c7c30d81 0x293e04180c48ddb)) (q (w 0x20d20bec17d0335 0x28cc0848127036a 0x84411b82af055a 0x220416f804d077a) (w 0x283441a41b591d6 0xc241aa8367071e 0x1cac3d0865b124a 0x13dc07a8899083e))) (q (q (w 0x126c4f8881f09e2 0x1ce437a89f3092e 0x1d143a587c30ece 0xe94226891f1472) (w 0x184426788cd07be 0xef410881b50452 0x2c42b5804d073a 0x245448988b7107a)) (q (w 0x262c16f85fd1206 0x23ac24389f51102 0x6d62fd85ff11be 0x27c440f81e31131) (w 0x1d9c39c86f513e6 0x28e43a2874b0f86 0x23ac0da891f090e 0x262c05883bd0422)))) (q (q (q (w 0x17fc46f89f51102 0x131c30841b58bf6 0x2c42b581b5055f 0xc260278160836b) (w 0x293a19dc3430675 0x117c500434385b6 0x133c1ef84290842 0xe7430885fd098e)) (q (w 0x2c42b6856b009a 0xbd2058c1b50c42 0x24ec0a941b592de 0x117e3e187728853) (w 0x15ae17b85f50aa9 0x25322b6c0650499 0x1cae074865b8a0a 0xe3a3a5c94502a1))) (q (q (w 0x2b406249258592 0x27c628284989277 0x27d60b781711325 0x280600580090289) (w 0x126a506c9e707f9 0x22d2527c3a512ea 0x257c24c4a51827a 0x45441a4a53924e)) (q (w 0xcf41a4827294ab 0x295e1698272867b 0x2966025804d0621 0x264a50fca1f07f1) (w 0x159a52dc5cd0b9e 0x163c3084a5d8be6 0x24de49b83f894bf 0xc3c52c82ad0471))))) (q (q (q (q (w 0x298609c84b90622 0xf0c4a6895f0955 0x14144d94a63890e 0xcf24d9c0f3066e) (w 0x29961c7839106e6 0xb24139833d13f5 0xcea4fdca6505a6 0x1eec3164a678592)) (q (w 0x1de2534c49d0f77 0x26b42a94a6b8ece 0xe441698954935b 0x1e5c3c04a6d8716) (w 0x1df6526877c8f03 0x27d2526c07f13b5 0x1b9c4d940a38146 0x42418849b38e7e))) (q (q (w 0x1e5c3bb4a6f8422 0x5a4014816494e3 0x29d6154838e94e7 0xe2c1c882d112a9) (w 0xdbc1b98a5694ef 0x15d252bc38b0722 0x1ba417c4a79877a 0x1d044fc87670bea)) (q (w 0x3cc3cb84970eee 0x7ec1d289b30a0a 0x1dde1b782728e83 0x1d120bdc17b0645) (w 0xe94255855708be 0x15d222fc5430786 0x198c0034745808e 0x64c04789f48cc7)))) (q (q (q (w 0xff24d9c1bd031e 0x29d418649f580c6 0xdcc19d4a7b86e6 0x31219dc391071e) (w 0xac418640ab8156 0x29fe2a1856494fb 0x159a540c2a90615 0x2a161e18a838a86)) (q (w 0x9ca535ca6b0d25 0x29ee1a5833f14f6 0x2a1e1a5833f04e5 0xd4a544c0f313e1) (w 0xe3a138c26d04e2 0x294a1a9c3731502 0xdd41854a53890e 0x1aae38586aa9503))) (q (q (w 0xecc20f89e30e1d 0x20d4093888093c7 0xcec5338a569517 0x23341d289028677) (w 0xbc145820a94cf 0xa2e2da85dc8417 0xf821f1c39d07c5 0xe741ef43e1873a)) (q (w 0xeee1cd83ba87bf 0x17221dcc39b0771 0x17ec32b45b38b66 0x16f62d585bc8b6b) (w 0x892110c1ed0441 0x7b4111422583da 0x7be0f782e883db 0xf3a111c3930765)))))) (q (q (q (q (q (w 0xe541e642e9872a 0xf362d685d48767 0x174a1d8c3930761 0x16bc2a243cf8b5a) (w 0x80e0f582028a8b 0x266a102c1eb0409 0x15f454245c9827e 0x175616789d28ba7)) (q (w 0x296a2eec1df14ed 0x7ac4a046578b5a 0x1986330800683d7 0x1a32cc659000d) (w 0x19b401240078cbe 0x1063398040804b 0x9aa068c68701a1 0x1b2c135465f8d92))) (q (q (w 0x9ae367826a8cdb 0xa9a339c6d7054d 0x1b6415346878daa 0x1b2636e81ee854f) (w 0xc7a0f7c6df03dd 0x1bec18f46cb8df2 0x1b3e393841e863f 0x107a36ac729083d)) (q (w 0x1cbc20f46d78e5a 0x107e398841e8db3 0x1512273c74f09cd 0x1dc42a246dd8eda) (w 0x1be63b785448dbf 0x17e22a2c76b0a89 0x1e7c2fc46fb8f36 0x17e63ce85f88e4f)))) (q (q (q (w 0x187a394c7b30c3d 0x1ed430f472d8f6e 0x1a9e3e186a68c3f 0x139a365c7c30d95) (w 0x1ee418f44e78f86 0x1bee3dc86fa863f 0x19ca020c7970081 0x1d9c34946738f2e)) (q (w 0x1aa63b386a88d27 0x1a92068c76701a1 0x1c2c34246a58e16 0x9638580248d0b) (w 0x197a153c70b054d 0x1ebc367465f8f5e 0x15163d785448d9f 0x19b232cc7b10cb1))) (q (q (w 0x1ec436a466d8f62 0x19de3d086768dab 0x1af235bc7a10d6d 0x1e8438746bd8f42) (w 0x1c3e3d087188e17 0x1c4236ec7a10db9 0x1e4c00347118f26 0x9ae3c9826a800f)) (q (w 0x1c4a36bc7930dad 0x1d743aa47138eba 0x19863ae86608e33 0x1a0a36cc75d0db1) (w 0x1c2434d46838e12 0x19e638486788d37 0x52359c7090d65 0xe6c00a4425884a))))) (q (q (q (q (w 0xe761ce80148737 0x52211c4230029 0x22b400a442b8856 0x1cbe45080148e13) (w 0x52398c8870029 0x22f400a474f9172 0x1d7645280148eab 0x523b3c8730029)) (q (w 0x1fc400a476b9162 0x5645480148edb 0x10b2009c0130859 0x44216400d801a) (w 0x10b60f886de8023 0x151236fc1f10df1 0x7c436e454583e2 0x1b7619b874083e3))) (q (q (w 0x15aa22fc57d08bd 0x7ec2ad456b83f6 0x7ec4ce82f28df3 0xb8c17089dc8e83) (w 0xbec17a81f90edf 0x268449487408ee3 0x4400988b48e83 0xc0a3c9c911001a)) (q (w 0x15d21adc35b024e 0x1b1c1814797845a 0x96c141820e8f37 0x1e7e1b3894a8f3b) (w 0x264a3d0c9c10c1d 0x155c2d582770872 0xf1432e47af8aaa 0x1ec625484ad091e)))) (q (q (q (w 0x1ece48283a5119d 0x1ed646785871209 0x1ede3268647123d 0x2940d580a3035d) (w 0x29c42aa40a3835e 0xb443bb47b98dce 0x1dde1c8838b058e 0x3023e1c373071d)) (q (w 0xec23f8c2ab0566 0x82c0cf48738e1a 0x12243d3419f85fa 0x190448e420b8916) (w 0x2286074849e910f 0x564452ca2b093d 0x22b627d80e91153 0x26844bb89c705e9))) (q (q (w 0x85410d89dc9163 0xb4416382729173 0x22f6086865c85a3 0x13b24a0c21914fd) (w 0x1c34544ed8a62 0xb9c181412d825a 0xc3a4cdc10d0d17 0x27060a0899d86ea)) (q (w 0x20da4e9c4ef1379 0x54a515c88306ea 0xc0a52dc0df0216 0x25dc49c84990bee) (w 0x44c0a9868f0d1a 0x2a1610c856694ef 0x2a3629985310f25 0x2a3e03283a507f9)))))))) (q (q (q (q (q (q (q (w 0x1d52548c2170609 0x2a4e48c800d0022 0x1ee04b807b018d 0x55a037c06f0155) (w 0x22f204bc0530222 0x50c3aa40ab822e 0x2a560898302917b 0xc4c1b6826b0e0d)) (q (w 0x2a5e1aa838c8e0f 0x53a54cc5330969 0x50c528414f809e 0xe5c1c9849694a3) (w 0x1b3c3c385bc9537 0x25541c64a9d8b56 0xb0432f86da953f 0x2a8e1ea84b29543))) (q (q (w 0x1c52552c2770b79 0xe4c01083b10cc6 0xe541c98626954f 0x2aa62d785548c4f) (w 0x159a555c2990601 0xa5c53f4aad807a 0x3b40ac4aaf8536 0x29c43d44ab180b6)) (q (w 0x2ace2a1860f0aaa 0x126424f83ab0415 0x116c2b14ab59536 0xd1c1a2881e956f) (w 0x2aee303891e9573 0x2ab255ec64b0c8a 0x1a543d64aad8076 0x2b06325891e957f)))) (q (q (q (w 0x244a561c5430aa5 0x106423d4ac58c0e 0x10f42ad447b8836 0x36c2844ac7886e) (w 0x1b5c32e875301be 0x17144aa40db942e 0x2a94369878c8a13 0x2ae417e46d38b56)) (q (w 0x2b2621e85529573 0x2a92565ca2b061d 0xf542b74acd8f12 0x2b462a18aac959f) (w 0xfea569c4830821 0x16ac5544ad580ca 0xe6e019839a9553 0x241256bc47707f9))) (q (q (w 0x14c5184ad98c8a 0x7e00f824a9463 0x139256dc0330775 0x1a4c0a94add897a) (w 0x2b86322889a95bf 0x286e0ac8a1b049d 0x9ca571c64511c1 0x19445704ae58592)) (q (w 0x10bc219866695c3 0x2b9e16e87e48ccf 0x2ba62d585af0aa5 0x11fc2eb83db08d1) (w 0x17aa057c533015e 0x1b42234c38d0a12 0x15c215cc2b9057a 0x1d7215ec5d90466))))) (q (q (q (q (w 0x239c009800d0022 0x14261b9838888ff 0x159a299c64511d9 0x122424b475d8436) (w 0x1444286879291cf 0x2bae324891c8a23 0x2af448e4aed912e 0x155c39d824a95df)) (q (w 0x2bba39dc5430432 0x2af4577c9530c82 0xe1e16e8386957b 0xb7424181df08d1) (w 0x250422b856688d3 0x2bc610c85430afe 0x1e4a579c4bd1545 0x246a57ac47d0902))) (q (q (w 0x148c48f4af78c82 0x29ac0ac4af9906a 0x296c558865c94d7 0x190444d4097812e) (w 0x2bf6363878495f7 0x14662908519142d 0x2a4a4c2c9850d81 0x2b92549c9190026)) (q (w 0xd144104ae585a6 0x2c0632088de95ff 0x2af2581c6411205 0x7941c84abd8c02) (w 0x2c1e1de84ba960b 0xf7425c4b098212 0x2c2e14685b287bb 0x267e4cf83bb0825)))) (q (q (q (w 0x15d42b782b1046d 0x1054016840e846f 0x2c361dd840e805b 0x50e1eb81430969) (w 0x30a1ebc6950f09 0x2b5a056c2cb015a 0x16e42a940c380c2 0x26d424b44b58746)) (q (w 0x8741804ad78ef2 0x87c1824b0f86b2 0x1b4436686610156 0x114c22785629623) (w 0x2c563c783cc9627 0x2c5e1d780ed093d 0x295a58cc4c90d11 0x17cc5344a7b94f6))) (q (q (w 0x26d424e4a698bda 0x18b42a985ef0ef2 0x4e40b24b1b94d2 0x2c7e2dc862c963b) (w 0x1d12590c04707c1 0x17042f54045808a 0x1d1609c84b68b83 0x18ba118c2310615)) (q (w 0x4e425c4b238b8a 0x19963328092964b 0x249a593c46507c1 0x10c0b54b29824e) (w 0x1c341114b2b82ca 0x26c0634b2d8caa 0x297652e89208137 0x2cbe2b780b10ae1)))))) (q (q (q (q (q (w 0x2cc6490895f141d 0x228253ec2b514f9 0x12411c48a1874a 0x2cd613d8a9c9667) (w 0x1ec408781190cc5 0x134a3d8ca17083e 0x159a59bc6110bfe 0x5b40c74b3992da)) (q (w 0x2cf64d6849a9677 0x126259fc3a5093d 0x12aa26fc4d909be 0xb7c17a4b418236) (w 0x2b7e56f86e89687 0x72c4564b4585ea 0x22964528152915b 0x2d1e07481cb09f6))) (q (q (w 0x22da54dc4f91535 0x13ec24f4b498bf6 0x279445d4b4b81d2 0x227c54d8739126a) (w 0xe542fd88b70bfe 0x2d3e4518b4d872e 0x2d461cb83951681 0x22ea5a9c9a505e9)) (q (w 0x1e8c3074b558c8a 0x12825acc93516af 0x229a081c103076e 0xf4c2b743b796aa) (w 0x2d6e30188aa87a7 0x183a5aec0f305e9 0xd343174b5f8f4a 0x2d8e16c89d696c3)))) (q (q (q (w 0x2a161cc83951509 0x2c325b2c34705f9 0x1e6c3a64b0d805a 0x2d9e337877a8f37) (w 0x2da625b84650971 0x2dae3cc86e105e9 0x97254ac2df1529 0x16145424b6d85b6)) (q (w 0x2dbe16f86fa950b 0x217254ac3671529 0xb7c2fc4b718c02 0x17e63098399072e) (w 0x2dce259804b096d 0x12e2354c6a90de9 0x12e25bac0490986 0x1144cf4b778092))) (q (q (w 0x16541ec85ff0bfa 0x3bc24d43d98012 0x2dc44cfc393072e 0x2dee19b82f496f3) (w 0x1aa60d586a90605 0x260a5bdc2df16f5 0x16243074b7d868e 0x95c156838e96ff)) (q (w 0x26fc30742c5858a 0x2e065a9849a937f 0x18422bbc3d50aed 0x2a144574b838b4a) (w 0x22be2d1858f113a 0x2dc2542c6130f31 0x2e163bf892913f2 0x1fbc54d895f16a1))))) (q (q (q (q (w 0x2dd42ba4a9b913e 0x2dd62ca83d5046e 0x2a6a5c3c4c30d11 0x229c43884cf0992) (w 0x2d243448b871146 0x22ac5c288ae9537 0x18442d2859b108e 0x227443883990726)) (q (w 0x131c5a748af9536 0x1842457c8af114e 0x2d6c45b4b4989a6 0x26d439085f90c4e) (w 0x227c5b8899f0e7e 0x22bc3f788710bfe 0x17e645d8a9b113a 0x6e40e983911109))) (q (q (w 0x24cc077832502b2 0x1d0c337869510e2 0xfdc23b87d505b6 0x227c5bc873f0e42) (w 0xe4c45787ef0bfe 0x229c54d889d072a 0x189e5b885f9108e 0x24bc5a7c1f304bd)) (q (w 0x1f5416d860110ba 0x19bc313804f00c2 0x17fc44f8b790e86 0x1fbc2fc88470b4a) (w 0x21c454d889d115e 0x17e41db88b28bf3 0x17e61f084b2876f 0x1bea313c22d04b5)))) (q (q (q (w 0x133c4b942ed85da 0x2d545a688b28fab 0xedc09c830e90bb 0xf844b9823890e3) (w 0x12e42328a590162 0xedc2638139096e 0x2d544598871055a 0x4e4188885d1146)) (q (w 0x229c42e88a3076e 0x11e0238b2488cb 0xc8a42ec5950c21 0xd1440641818302) (w 0xb422483ba901b 0x3bc4a14871881e 0x228e4a38304913b 0x4400680130e5d))) (q (q (w 0x32c4ee48af91b6 0xc04587830506ae 0x25fe161897e91b7 0x2a6e1b083651325) (w 0x8821a7c34f1015 0x8862b185670542 0x2c3e07280f50cc5 0x24e408d89470605)) (q (w 0x1dbc17a4b4d926a 0x16362c687968edf 0x1adc0948a910405 0x1ade36886cd0cc2) (w 0x24d4182803f0955 0x4a43d687a30d8e 0x2d6e22783b296ab 0x1bd45b8c775124d))))))) (q (q (q (q (q (q (w 0x183a4a5c94b024e 0x117a5bcc153157e 0xf0c496445f890e 0x190441f492d80ca) (w 0x2e261d28556970b 0x56241fc645107d 0x13c12f4abf957e 0x26fe4df84989717)) (q (w 0x5a25c6c05f02b1 0x24e45ab4b8f808e 0x27b64f684a896af 0x25325c8c1dd0715) (w 0x77454f4b9389f2 0x2e560e38158953f 0x119e2b8846707bd 0x20e25c2cb851071))) (q (q (w 0x78c1c54839907e 0x2e5e19282f8907f 0x13424dec3251379 0x2e660b28161010e) (w 0x20f241cc8391075 0x20e641c8b850bf6 0x274a41dc9a116bd 0x4bc272483d864a)) (q (w 0x2d7e230828a93a7 0x28525c2c5e50bd6 0x13142724a15809e 0x2e761a689a29737) (w 0x1b7a232c4650fdd 0xe640f846df8732 0x10b61cc842c83e3 0x11922a2c3990a89)))) (q (q (q (w 0x267c23247ef96a2 0x274e26289d2933f 0x2b42541c57b1505 0x15ec5594ad18af6) (w 0x2a3e2c58a8e9567 0x250239dc57f0e75 0x10c433349418afe 0x160c2c488fc8ccf)) (q (w 0x13c427b841e96a3 0xd462a18350973f 0x1be2176c2ed0935 0x24a43a08a0f107a) (w 0x161c30787a512ee 0x183c45887a4907b 0x32c55689dc9743 0xbdc17982990626))) (q (q (w 0x19bc4f483050492 0x86416f86c70cd6 0x9d417949dd9072 0x19ac33789dd0492) (w 0x9224eec21905be 0x15fc55782a5130a 0x19824c2c9410432 0xc140108aad0196)) (q (w 0x24a449c82f70aae 0xb7c36186c11342 0x7ec2a182ff076e 0x2abe41c82190afe) (w 0x19bc4ee801905ed 0x277617f83b705be 0xec430a848b0e4d 0xfac21c8aa50cc2))))) (q (q (q (q (w 0x155c2aa87af003a 0x92401c89dd0ef6 0x1c4c3c38aaf0496 0xbfc1db86d10cbe) (w 0x8642bf856715e2 0x7ec16f89850a86 0x1c4e41c89410b5a 0x124630e84910e4d)) (q (w 0x185c1d8820b0e4d 0x10e450b8a9d0e16 0x1224439470b9072 0x187424887270caa) (w 0x10e413b87130e16 0x1dec2ab855507d6 0x2bc417f83b713ba 0xe412489410b5a))) (q (q (w 0x8642bf85670496 0x1e62248c8390a86 0x80417b470b885a 0xe9450684968e4f) (w 0x14c1254873890e 0x20e459649858436 0x171416a85ea941b 0x2a964d282fa85ab)) (q (w 0x228e49c89351145 0x2abe17b8b670aad 0x2bc60a98945124d 0x2cb618983150601) (w 0xa6c14c8a090ac9 0x2d9e1e185629413 0x46c0aa4ba38a86 0x2b6656c88ee974b)))) (q (q (q (w 0x41a5d3c58910b1 0x1e9a007c00f0012 0x249c253810f0792 0x1d6429741079072) (w 0xf0c25547a78daa 0x48417383049753 0x2dfc45187a29757 0x2d6449348a38236)) (q (w 0x2dfe32088ce96b3 0x19044864bad919a 0x2ec616c8254975f 0x2ece291851f11d9) (w 0x2ecc415851d106d 0x2ed6443891a9767 0x23e25dbc63f11f5 0x7344024bb98c7e))) (q (q (w 0x7143e747d18fa2 0x16f23e8c7d1037e 0x17cc2ab855304f6 0x2eee494856a84f7) (w 0x183c3d687a50cde 0x149c2544bbd81de 0x1c6c1d94bbf822a 0xe407686631783)) (q (w 0x20e452d815702a6 0x3b41d6849a9787 0xecc38b86d50cb2 0x694183899b007e) (w 0x25dc49a8b411786 0x1e8c29386c70d2a 0x183c5ac87ad0f4a 0xeb641c8115090e)))))) (q (q (q (q (q (w 0x20e429285291325 0x24c617089309787 0x195a4d9c8391365 0x20e43b846579072) (w 0x22e641c88b88ee3 0x19523d7c8390f5d 0x20e400346559072 0x196641c8658800f)) (q (w 0x198a105c8390415 0x20e432e46639072 0x198641c86608cbb 0x28a368c8390da1) (w 0x20e436640a39072 0x197e41c865e8d9b 0x9aa336c8390cd9 0x20e455a426b9072))) (q (q (w 0x4b641c812c956b 0xae24c9c8391325 0x20e455042b99072 0x25e41c80969543) (w 0x2a9a06dc83901b5 0x20e43694aa79072 0x1c1e41c87068da7 0x2c42055c8390155)) (q (w 0x20e43d84b119072 0x236e41c88da8f63 0x1dba54dc8391535 0x20e4587476f9072) (w 0x1ade41c86b6961f 0x22d241cc46b0bd5 0x7b25e2c0f701fa 0x14da35fc6610d7e)))) (q (q (q (w 0x17ec400453789d2 0x233423b87e2978f 0x126c587841e9793 0x155421c85bc9797) (w 0x2f360fd854306a2 0x240a5e7c6550ce9 0x46c5784bd18bfa 0x34008801497a7)) (q (w 0x107a006c8f50026 0xefc1fa40138cc6 0x15345344bd588da 0x19bc3cc854d85f2) (w 0x127624e87430e72 0xe322a6c5f50a99 0x19143fc4a6983ca 0x2f660fd82f697af))) (q (q (w 0xac12b4bdb85be 0x39c4084bdd84ba 0x287c2a94bdf81de 0xb4404c80c0943f) (w 0xefc253409980ee 0x2c3c21640c18a52 0x4aa168c3c3078a 0x454578412b8cb2)) (q (w 0x146c28b8a1697c3 0x2d761978b5c97c7 0xc0a5f2c3a10025 0xffa5f3c2df0236) (w 0x1eb43d2866f12ee 0x93a5f4c60f07ff 0x1c3c1d94beb83f6 0x4e41884bed942e))))) (q (q (q (q (w 0x2fc6320891897df 0x2fce0b480d302d5 0x5525fac21913d1 0x1a540aa4bf781de) (w 0x228e10c88a297f3 0xbcc1b0827f0e25 0x24e44d082df17ea 0x24a42aa86c11386)) (q (w 0x15fc2a181fb0d86 0xc34599830e8d83 0x2cce36082488e27 0x2d025e0c6631781) (w 0x5825fdc3050bee 0x4842544bfd81fa 0x4bc07c816697ff 0x3006098830a81f3))) (q (q (w 0x300e54184a5060d 0x301613c827f0aa9 0x15fc10c81fb1665 0xb8417188b89667) (w 0x301e32e85189173 0xd422fccb730bf1 0xf0c52e4b73874a 0x2f3e5e7806694bb)) (q (w 0x1b1c10c8c031145 0x228e3d189c30f5a 0x2dda601c065049d 0x270c52e404d809a) (w 0x2fc448a4a5d926a 0xbca48ac8f50bf6 0xe9424d4b7783f6 0x2454322891097e3)))) (q (q (q (w 0x2ac36649119232 0x155c0278b4e922b 0xb84179491987fa 0x3bc1d288b0969f) (w 0xe9427988e69813 0x43c06f81549817 0x7f41d78556981b 0x86c1e58a8283fb)) (q (w 0x2a0e0778ba08437 0x2e8636682170cb9 0x303e08781190cc5 0x46c01c803717f5) (w 0x5d618c817497f7 0x30460f6866d0d75 0x23d2609c375071d 0x1f45fe48f59222))) (q (q (w 0xa7415285649223 0x406080816697fb 0x7ec2a189dd0495 0x25d61d2897493bb) (w 0x3d432e4c15941e 0x14c08c8154982f 0xe401f824c9833 0x12ac38d8c1b8766)) (q (w 0x3076029814b0cc6 0x1c5c12682170cb1 0x249c22a8c1b183a 0x46c5a080ed01be) (w 0x125a60dc7ef090e 0xf2c2554c1d941a 0x239a60fcc0f0cc6 0x1c5420f822309b2))))))))) (q (q (q (q (q (q (q (q (w 0xeac564849691cf 0x9a436487989593 0x136c3cc42698b62 0x2aa411f8a7e8d93) (w 0xf2455b4c218b5a 0x19741348a17020e 0x270c49a8487000e 0x1b5c3a98506820f)) (q (w 0x137c3ab8506956f 0x24d425584a7181e 0x126c21b83930f46 0x1e944bb84870932) (w 0x309626a84129847 0x1eda613c41b0a0d 0x16bc13447b78c0e 0x2ba426c80da84d3))) (q (q (w 0xe9450783c50cce 0x24a44bb8487151e 0x3b43d587230f4a 0x302c1d940db88aa) (w 0x302e331871b083e 0x107c614c3ab092d 0x4a615c663173e 0x8644a08bab0b5a)) (q (w 0x8fc55486d4985b 0x2f041d98bab0e2e 0xe941d78bfb185a 0x126c5d284df086e) (w 0x1eb434a86c70932 0x270c3d2892912ee 0x121c5a084550fde 0x1e8c49a811b124e)))) (q (q (q (w 0x2ba460547ef8c1e 0x2a3c1d280db0cce 0x1e9449489771782 0x3b422a87ab0e46) (w 0xd1c1a740db81be 0x199e1878882869f 0x18fc44d4a8f9456 0x267441a4c0b9132)) (q (w 0x30be4408899185b 0x30bc31f8a8f1815 0x45408487b70c0e 0xa5c1124a8f96b2) (w 0xbf2112c24b049e 0x1ddc3f2434f869e 0x21e447a8821068a 0x14ec0dc85070c7e))) (q (q (w 0x30bc4f888f8985f 0x1b3c3a88607111e 0x17c22a853b1842 0x43c60684ab16f2) (w 0xbac24c84df020e 0x24d43d686950f6e 0x1e8c4e1821b151e 0x24a42a18ac903fa)) (q (w 0x121c30787a512ee 0x8441e68a7e93e3 0x21e43d189c3061a 0x7bc132889b1456) (w 0x1384292878f0f32 0x198420d8517177e 0x27c406f81070cb2 0x150c10d81fd1592))))) (q (q (q (q (w 0x25dc3db82eb090e 0x270c49a87a51252 0x41e547860f0f46 0x308c3a884550d9d) (w 0x126c21b84df0a0e 0x1e944bb84870932 0x2de46078b9e8f1f 0x121c24c853b0a36)) (q (w 0x27c630787a512ee 0x303c331805302a9 0x3086294889a981b 0x1c5c25580050765) (w 0x107c36a8c0f181a 0x1a5444a8c210e2f 0x137c3d189350f5a 0x121c24c849b086e))) (q (q (w 0x308630787a512ee 0x12ac51581090ccd 0x24d422a85290a56 0x245a333c4870f46) (w 0x30be4898c238c7e 0x308461786670e2d 0x10dc1d283af0c0e 0x121c24c849b09be)) (q (w 0x1e944bb87ad0d2a 0x199e30787a3126a 0x12ac38bc03f0495 0x892610c11900a6) (w 0x196425586bb0296 0x19ac2438c2101b6 0x3b43d189350f5a 0xd3c605414b81be)))) (q (q (q (w 0x52c0f980e901b2 0x2a3c08387b70cce 0x2bfc17e434f8c1e 0x7cc55c863f03e6) (w 0x199c074814b01b2 0x2a3c083834f0c1e 0x203417e41078f6e 0x155c06c80e903e6)) (q (w 0xe4c1cc88850936 0xdb20a5c92912ee 0x107c1728705177e 0xc1432c82a50c76) (w 0x228c4a08c1f1592 0x1b1c2a182190436 0x1e9449489770f5a 0x121c5a084551386))) (q (q (w 0x1e8c49a811b124e 0x1fbc06f80ed0c1e 0x2f0c382836c81bf 0xeb414c8ac90cda) (w 0x17d4172824d03ee 0x14c61083c5060e 0x37c06d821716aa 0x25dc3d6866b0d8e)) (q (w 0x11543f787a51252 0x46c49384871682 0x37e30787a3126a 0xadc0dc8a97060d) (w 0x36c60d8a31042e 0x206c4a083a5068a 0x37c2d68ae9112a 0x2d043f7892701d2)))))) (q (q (q (q (q (w 0x270c0a581070236 0x1a543358929126a 0x1eb43d287a30d8e 0x36e3db84870c1e) (w 0x42408a899d1045 0x1edc4228b5901bf 0x2132083c0db1086 0x128c083814b9492)) (q (w 0x5d4068410781b6 0x266c17381c70382 0x1a6c33c866300d2 0xe941d78bfb083e) (w 0x250c5d284df086e 0x2d0422a84990936 0x5d608d8927090e 0x46c49384a30295))) (q (q (w 0x41c30787a3126a 0x191444740db81b6 0x81413181ee820f 0x1ae426d82250f32) (w 0x1941df87b10d76 0x283432c8661085a 0x464087811b181e 0x10dc49a84a7072a)) (q (w 0x43c08d800704d2 0x24d425383950232 0x7be277898c8297 0x21ea102c64711f5) (w 0xf0c506421b8b7e 0xe5408c810f0296 0x52e21b8935094e 0x9a456a8451083d)))) (q (q (q (w 0xe4c6078007141a 0x9a6252810f0236 0x1b5c3ad863f0a5d 0x191c44742e78a76) (w 0xc1e0ed882c85fb 0x1e621a7c64d1129 0x14b447d436d8c3e 0xeb630588ee8733)) (q (w 0x240a30fc8f3083d 0xeb4325860b0c0e 0xfac50640db81b6 0xfac4f143ad803a) (w 0x12ac0aa8455003a 0x14ec00e81588ccf 0x12643d6869513e2 0x1e944bb84870936))) (q (q (w 0x137c333453b8c1e 0x126424d8437124e 0x301419c469b890e 0x216c0fd82fb05c2) (w 0xbec1968bcc8d73 0x1ae4323886d03f6 0x136c5e085430f32 0x198438185070836)) (q (w 0x18ac17d46b9872a 0x1d6e5de81fb0daf 0x1d6c3dbc63f10d9 0x19bc1d286b90fdf) (w 0x126c21b81191252 0x1d5c3d289770932 0x129c1ca8c0d0f1a 0x43c3d18935090e))))) (q (q (q (q (w 0x183c3d6869516b2 0xa84126480d830a 0x22641a081ee9037 0x7be47a82951122) (w 0xc4443d86031101 0x7bc15c856d0422 0x136c3cc82e10da2 0x1d5c0848507083a)) (q (w 0x1b7c34a8185181a 0xf0c11281f50cc2 0xeb432c86bb141a 0x129c1ca8119021e) (w 0x52c08d8437126a 0x1e944bb849b0932 0x183c3d187ad0cd6 0x1ec20f7c48716b2))) (q (q (w 0xefc0f784f3069e 0x464087880d141a 0x24d4253839516b2 0x126424d84370f46) (w 0x183c3d28977090e 0xc3c1aa863c83df 0x226c22b8a210be2 0x216c437841f03f6)) (q (w 0x121c2538395112a 0x7ec19782fa869f 0x13d41a7864710da 0x1f04494866f0d72) (w 0x126421b811b0212 0x30343c687570232 0x1e8c49a84a7072a 0x1eb434a8b59021e)))) (q (q (q (w 0x25dc243849b074a 0x20221a7c60f0f4a 0x19bc1a7865b0eb6 0x25dc24384990f5a) (w 0xd3e0f7860f0f4a 0x15b640586471041 0x13d40e488950f61 0x121c25383bf072a)) (q (w 0xeb450681590ada 0x1eb434a81ef069e 0xe545ac8119021e 0x10dc3d18935094e) (w 0x25dc24384990936 0x1c020f7c60f0f4a 0x9d4135c33904d6 0x216c51082fb05c2))) (q (q (w 0x62c17d434f912a 0xe0c42d834f0adb 0x121c24c87ad0cde 0xa5c30787a512ee) (w 0xe0e31482fa869f 0xbec43645f190b6 0xd3c2f883810c7e 0x8c558824b049e)) (q (w 0x126424d81ef003a 0x19bc3358695090e 0x183c3d289770f5a 0x216c323886c83df) (w 0x7be06d81ef01de 0xbec13fc27f0b79 0x218c5de81fb069f 0x303c3c687ad0cde))))))) (q (q (q (q (q (q (w 0x1e8c49a84a7072a 0x126424d843716b2 0x183c3d28977090e 0x93414f80ba8be3) (w 0x1e6417086d10576 0x2540eb841d09b6 0x18f448b46298a0e 0x16c413385ad06d6)) (q (w 0x13d40c587b11262 0x1b7c11281f50c52 0x5641e183e7077e 0x17c40a583ad141a) (w 0x1a14337866b0d2a 0x45408d87c10f5a 0x303c3ab866106fe 0x196438286bb0d5e))) (q (q (w 0xe5408786550cf6 0x4643d18935094e 0x126424d843716b2 0x183c3d28977090e) (w 0xefc61187b08297 0x52c27987ef141a 0x19bc24c849b086e 0x43c3d289770f5a)) (q (w 0x129c1ca8b590232 0x183c3d18935090e 0x99e07788628297 0x180c435414b8296) (w 0x1074283436b90ca 0x1bf4381865f0e32 0xb840c582750672 0xdfc1b58a2105f6)))) (q (q (q (w 0x10741c187b6883b 0x8c125824f052e 0x126424d8437075e 0x52c076805b1562) (w 0x19ac34a848703de 0x1e944bb87ad0cde 0x199a0a5c0db0c1e 0x306449a886704d2)) (q (w 0xb8c3cc41ef8726 0x1a6c1d685b10b5e 0x21b2134c4ab02aa 0x114430f43838a52) (w 0x12946078a0d15aa 0x9a41c98c19021e 0x137c60c893503de 0x126424d84370726))) (q (q (w 0x1e342de41ef890e 0xbec1718c05181a 0x2ef40fd854b1442 0xe4c494866f10c6) (w 0x121c24c849b086e 0x25dc3d5872303de 0x1e8c3d686950f4a 0x1d6c43142698c1e)) (q (w 0x121c24c81ef04d2 0x25dc3d6866f0d2a 0x1eac39187a30f4a 0x99c0a580db0c1e) (w 0xe0c17341ef81b6 0x137c001886706d6 0x10dc0a58ab10346 0x1a540aa83af0932))))) (q (q (q (q (w 0x25dc24380ed0936 0x36c30787ad0f4a 0x2f0a134c1ef00b6 0x892173c89b112a) (w 0x19b422d86bb0ac6 0x92c12782971326 0x21f4540883086d7 0xe0413a82e706d6)) (q (w 0x288417d85f505c2 0x93c108829704d2 0x8c08484a50496 0x2e940aa81a3086e) (w 0x2ac424c849b09be 0xc00080ed00b6 0x1a54243814b03de 0x25dc3d6866f0cd6))) (q (q (w 0x183c3d189c30f4a 0xe322886c8003 0xb8460286510671 0x152c51082fb0e06) (w 0xebc5de81fb0cc2 0x43c49487ad0cde 0x129c1ca8b590232 0x126c4f987a3126a)) (q (w 0x121c077849909f2 0x52e30787a512ee 0x52c1d6853f02b1 0x3bc24c849b09ee) (w 0x43c08c83950006 0x1a542438b59094e 0x24d43d289770f5a 0x21b2001c60f0f46)))) (q (q (q (w 0x406d80030a3a 0x3bc48b853a8297 0xc28e814b133e 0x183c3d289770002) (w 0x2a143c7400181b6 0xecc0e382e30a86 0x2de401c80690cc6 0x303c38784ab02aa)) (q (w 0x14a420f8a170cf2 0x1e8c49a87ad0d2a 0xebc26f8499086e 0x121c077849b074a) (w 0xe30787a512ee 0x216206dc0011099 0x406d814b8c8a 0x68e30388f881b7))) (q (q (w 0xd140cf41ef90c6 0x277c50640ff81fe 0x67e1d683c30432 0x9a61d383bf0025) (w 0xb9e1e482151325 0x3fa1a2c3170f31 0x219a07fc82103c6 0x3fc401436b958a)) (q (w 0xdbc1b9827281ff 0x7a1c0c8f5061e 0x2f4033401f8032 0x16c42d7879880cf) (w 0x18641e7863c8707 0xe8420f43b38836 0xaee15d86cc883b 0xbea29dc6071771)))))) (q (q (q (q (q (w 0xeca29fc1f5065a 0x7ac134826506c2 0x7d43ca8a0d033e 0x4844c3866303f6) (w 0x19bc33586c705be 0x129c01e87c10f5a 0x10dc5ac87a3126a 0x25dc24384990936)) (q (w 0x26321d9c60f0f4a 0x18643cc4563864a 0xe941d0826905a2 0xf3a2f8c0e5090e) (w 0xc0431e821908ae 0x9941b082e50c36 0x14ee29d886285cb 0xd3e0fd834f0ad5))) (q (q (w 0xece4c381f90765 0xda431e829b1035 0x7d43cc82e10d9a 0x9a4112842d09b6) (w 0xd3c50683ad0786 0x24a43d6866f0cd6 0x126424d84370f82 0x1e3432e87a512ee)) (q (w 0xf432c86bb0cc6 0x183c3d18935094e 0x11940958b59090e 0x1e8c49a84a7007a) (w 0x4ae5ac84870c1e 0x93c05ec0bd179d 0x119413a827d044b 0xd8430d863c84fb)))) (q (q (q (w 0x115c22c827d0672 0x197437f8b5b1782 0xe9441e429b88ca 0x7d413e82f2875b) (w 0xd941b086cd0152 0x105c2178bc117ea 0x2c3c38a85f10446 0x39407a865d0d02)) (q (w 0x121c16f838308ca 0xb7c0fa81ea88af 0xbdc171812a88b3 0x1eb433781fb075e) (w 0x1e944bb84870936 0x77453d45f18c1e 0x7e4095811f105a 0x23cc3fc887916b2))) (q (q (w 0xbea095c8f50c42 0x17c4477812b0ac6 0x23cc31087ad0cde 0x25dc243849909de) (w 0x11941d9860f0f4a 0x23cc30787ad0cde 0x26e453d88788257 0x1fe409580f3102a)) (q (w 0x11621d9c8f506fe 0xf94268445983f6 0x13c10c81630536 0xce413a824f0492) (w 0xb940ea845905e6 0x1bfc1d98b2905be 0x1c6c3ca89b90d62 0x39458788150cba))))) (q (q (q (q (w 0x4ac06c80f301ea 0xdfc29d88f30ff2 0x124c306862105fa 0x42406d84650946) (w 0x1a14337866b0d8e 0x129c01e87c10f5a 0x121c30787a3126a 0x186450b412b96b2)) (q (w 0x19140958bb88537 0xb9630189048257 0xefc11142fd923e 0x1d443a986cf0e22) (w 0x1b7a1d9c4370a0e 0x14ee1df83c30db2 0x278c38683c90a89 0x18943cc853b0446))) (q (q (w 0xdb22a2c4370766 0xdb61df853b0db2 0x285a13fc27f0e81 0xaea2b1c50109e6) (w 0x180c47742bb857e 0x17c609588fa857f 0xaec14b8bcf0495 0xaee232865d0d9a)) (q (w 0x218a30fc32b169d 0x105c61346298c0e 0xa7414f81ac8cbf 0x2e605c82c0835b) (w 0x2f4126429f88f2 0x1b7c36440bd88ca 0x126c0fd843704d2 0xb7c1c189870932)))) (q (q (q (w 0xff2160c3c3090e 0x1b32333c9e9047e 0x2832336c2490426 0x19e624c849b086e) (w 0x3072340c21911b5 0x1cb235cc4170cbe 0x1b6626d86c9862e 0x1c0607a81f9130d)) (q (w 0xcb419382b90cd9 0x27a2336c2df05e6 0xc6c3334703847e 0x136c283872d0862) (w 0x136e0798757092a 0x84c4f482990499 0xe8420f861d0d6e 0x7d426d849707d6))) (q (q (w 0x9361df82df090e 0x125c13a83eb049d 0xbcc18b86d90672 0x3cc16f8487049a) (w 0x185420e8496849b 0xb443cc824d0ac6 0x1bfc24382df0706 0x1d5c35c424d877e)) (q (w 0x25414f441d8cc6 0xa8e15180a8853f 0xaee13a8b2d0575 0x2e2112c4650449) (w 0xbd205cc2250482 0x9a4171836d068a 0x126c1a2c4870a76 0x13c427b8b9f161e)))))))) (q (q (q (q (q (q (q (w 0xbf21b6c3bf090e 0x136e2f8864b0256 0xd3a29dc60710d9 0xebc17186630f1a) (w 0xbdc27b84f9069f 0x7ec23284990936 0x125413f86f88c2b 0x1194587878d09ee)) (q (w 0x129c5ac803d0c2a 0x19bc4bb87a3126a 0x1e9449484870f5a 0x78c4fd427f8c1e) (w 0x23d440188211106 0x5f2333c89b0c3b 0x20dc5ce8a930a1a 0x6e444d891f1042))) (q (q (w 0x2d6c192844d0a82 0x49c24882f31782 0x270c095866705be 0x3644f987ab0eca) (w 0x19442328b0f0e36 0xf430a80f501ca 0x1e8c49a84a716b2 0x24a43d6866b0cde)) (q (w 0x17c413f8a0f03f6 0x183c3d2897701b6 0x17c432584db090e 0x9fe55d886c82fb) (w 0x17c4325812b02fa 0x5f61e283448257 0x9a61d083c504d1 0x107c2558125161d)))) (q (q (q (w 0x39424383a104d2 0x23ea092c52b0a4e 0x1c6432f42698ca2 0x2a74197878b0a36) (w 0x14fc17d8ac70b7a 0x121c24c856b09be 0xe438b434583f6 0xec01a824a89b7)) (q (w 0x30ac26dc4db0956 0x39447d851b0a2e 0x7ec554834501ea 0x36c232848705fa) (w 0x1eb4337866b0256 0x24d43d2892912ee 0xd16323860f0f46 0x149e20f8ac71851))) (q (q (w 0x23e229fc0f30ccd 0x17c617e851d057e 0x126c17b8ac7069d 0x14fc1a7c1fb0932) (w 0x17c449a81fb09b6 0x4ac3d1866b068a 0x19bc3d289771252 0x36c232860f0f5a)) (q (w 0x14a42934345890e 0xd3c58783450a4a 0x17c40fd8aa909b6 0x4ac06d8465090e) (w 0x25dc3d6866f0cd6 0x1e8c49a87a51252 0xccc17d43458c1e 0x48432a434f83ea))))) (q (q (q (q (w 0x141c1d987510956 0x48406843b3886e 0x116c2b486de81a3 0xb0420f82130f32) (w 0x198c22c86b70e52 0x34400386610cf2 0x1b1c3d583290312 0x1e8c1c187011386)) (q (w 0xb7c17a84df16aa 0x121c24c849b086e 0x261c0fa87a512ee 0x34630787ad0cde) (w 0x19740be81210955 0x146c28e8be313c6 0x137c21b80d10766 0x1e944bb84990936))) (q (q (w 0x1eb43378701126a 0xb7c5aa87a30706 0xfea068c4870c1e 0x114420e83570e06) (w 0x1d7c297872d08aa 0x10b43cc864709c2 0xd6c33681f50d02 0x1e944bb866b0d8e)) (q (w 0x1e8c1c187ab0e46 0x19743308b0f01e6 0xb7c5aa80d101ca 0x19bc3808465090e) (w 0x2f020bec60f0f5a 0x12ac18281898432 0x121c093852b024a 0xf32092c0e505be)))) (q (q (q (w 0x8645fa8569054a 0x239c3cc82d10dbe 0x270c20d841909c2 0x1e5424382df0706) (w 0x1e6418d872c854b 0x270c4f48569085a 0x1b243cc42c185be 0x86411f842d05e6)) (q (w 0x116c20e83fb0582 0xb7c297845508a2 0x3cc15282c18ebe 0x4940728661161e) (w 0x24d424382df0706 0xd8430d86ca85a3 0xb7c0fa82ef03d6 0x2fd431d85688637))) (q (q (w 0x2a413e435b8432 0x1e6418b833904c2 0xbcc130c35b085a 0x107c1d0842f0636) (w 0x115c292852902e6 0x24d409281d505a2 0x121c16f83831386 0x1bf43568b0f01e6)) (q (w 0x19fc00386990caa 0xb4623280e50cb2 0x12ac182824d0311 0x24d424382c1024e) (w 0x197458780f305be 0x18e4385418981ca 0x93618283030432 0x93425283f504c1)))))) (q (q (q (q (q (w 0x7540b9831b05e6 0x197c21881890a5a 0xb4424b84d90a0e 0x1a1433586c702fa) (w 0x1c8c4e187a512ee 0x3cc3d183830f56 0x1bf43568b0f0eae 0x19fc00386990caa)) (q (w 0x4ac06880e50cb2 0x2d543d6866f0e02 0xd14243860f05be 0xbf2068c0db08ca) (w 0x34609580d10a3a 0x2541128241053d 0x1b6c33d847904fa 0x84c05484650caa))) (q (q (w 0xeac32c867f03f6 0x195435681d5074a 0xaec4f7417388ca 0x1cdc0b9417d83f6) (w 0xb7c1c183a502fa 0x25405c4173890e 0x5cc228845d04fa 0x4940ea817d0426)) (q (w 0xe0c49a83a50756 0x3cc0fd848705be 0x1b6c356867b161e 0x2e623280e50caa) (w 0x5ce56384d90a0d 0x121c0b980b9092d 0x2c3c3ab80f303f6 0x2e7c61440b988ca)))) (q (q (q (w 0x19b405c851b17c6 0x39458786610cba 0x3440fd898705e6 0xb7c380838316aa) (w 0x36c2328487068a 0x19ac36387a30256 0x25dc3d686850cde 0x2e630787a51252)) (q (w 0x85429786570ad1 0x198c0f88759023e 0x107c50b86d51326 0x15a411f83fa81a3) (w 0x270c38a842d0446 0x5ce3d587230f46 0x2a2431f864d0ccd 0x121c30787a512ee))) (q (q (w 0x5ca0bec0db0172 0x484228845b0cc6 0x15143cc84ab01a2 0x14040fa832b0c4a) (w 0x261c26f82f509f2 0x270c49a84990936 0x1c043d289771512 0x1e8c1c187ad0cde)) (q (w 0x121c30782df16aa 0x5ce10c856881a3 0x84c4f482990179 0xb7c0fa80950d6e) (w 0x25623286550cf6 0x185c04a862505e5 0x7540b9842d0f32 0x116c29583f50c9a))))) (q (q (q (q (w 0x158c22a845108ba 0x1b1c27c84950a02 0x1c8c4e186850cd6 0x1e944bb8a890f56) (w 0x197458787a30706 0x34407286550d5a 0x119424382df16aa 0x183c3d6866f0e02)) (q (w 0x25dc36382a4812b 0x19bc38080e50cc2 0x344587863f0f5a 0x121c3d182df16aa) (w 0x14ba05ec60f0f4a 0xe320c4c75f0c96 0x20845738963067a 0xa541aa88f51006))) (q (q (w 0x91411f86b7054e 0x1b1c23282f303ea 0x117428d82df0cde 0xa6412441f188b6) (w 0xcd4368821313d2 0x1e6430b81f105de 0x5cc031842d111e 0x114422d822307f6)) (q (w 0x62420b851b08aa 0x125c3268125017a 0x198438a863f012a 0x119406880e5161e) (w 0x19ac363812b01b6 0x1eac39189c3126a 0x1e944bb80b91512 0xe0c3d6866f0e02)))) (q (q (q (w 0x183c16f8b550f46 0x27a204ac17d090e 0x1b4410989ef0532 0x39419583350cc2) (w 0x2540fd898705e6 0xb7c380838316aa 0x19ac33780b902fa 0x183c3d687a30d8e)) (q (w 0x25606d8465090e 0x21b205cc51d04fd 0x240a05ec9050c16 0x254314886b0c16) (w 0x34604a812b0172 0x9ca06dc1210d15 0x23d44aa412591ea 0x5f647a8a0a82e7))) (q (q (w 0xd020c4c8f50889 0x23d419e41f191ea 0x89647a8a648447 0xcea120c8f514d9) (w 0x23d452b424591ea 0x98647a85dc849b 0x1dda139c8f5150d 0x23d4008427d91ea)) (q (w 0xa7e47a84688023 0x29ea152c8f515c9 0x23d44fd42a791ea 0xb0647a8a2c8577) (w 0x2a7a168c8f512fd 0x23d404c42ef91ea 0xbf647a86f68133 0x220c5d9813102c1))))))) (q (q (q (q (q (q (w 0x258c3fc41319006 0xc6e0f18814862f 0x8f404a863f0179 0x1b4205ec23d01a2) (w 0x192c5db40d186b2 0x11e4033824e8673 0x7dc55987af0502 0x29fc10a82e70152)) (q (w 0x75437d86370c36 0x1a0c35987330a86 0x107c3678bed0cee 0x9fc2968525142e) (w 0x32c25584550172 0x270c24c80e3019a 0x1a144bb8929126a 0x1eb43d287a30cd6))) (q (q (w 0x25424380050c1e 0x8f4095800108ca 0xeac1d283af0672 0x7cc5b24005817a) (w 0x197443684db1136 0x119428e8be3123e 0xebc1d5800503de 0x8f400080950256)) (q (w 0x1eb43358339017a 0x126406c87a3126a 0x121c30787a512ee 0x183c3d28977092e) (w 0xce413f4005890e 0x2a611e809500cf 0x13ec43680ff1135 0x151c00080950a3a)))) (q (q (q (w 0x8f4095800509de 0xce447c4001817a 0x218c3038001000b 0x611e8001012a) (w 0xdac00086470151 0x611e80950672 0x26fa04acac111f5 0x21b440180a981de)) (q (w 0x2f616182228173 0x2ea2065c2df16a9 0xc1c40a40cd92be 0x4ae079831a81ff) (w 0x181c05c41d590c6 0xe3a05cc095090e 0x2df442c41f785a2 0x197213fc1dd0002))) (q (q (w 0x21c5f181310196 0x283c24b88cf0756 0x121c25187a512ee 0x3d406c814908ca) (w 0x94c60042e781ca 0x5244418a2b0262 0x97a098cbb303ba 0x2ea104c2ef0412)) (q (w 0xb5c18187e50546 0x8242178109056e 0x233c04385a102c2 0x19fc1d0843b00d6) (w 0x195432c841f0cea 0x4c416f80cb161e 0x1a144bb8905092e 0x1eb43d282e70d8e))))) (q (q (q (q (w 0x394410834d0c1e 0x121c06c80f301ea 0x442c814908ca 0x77428b851b0a3e) (w 0x128c5d9827f10da 0xb42035c487137e 0x2ee1c8838b06de 0xcfc13982d10f85)) (q (w 0x1ac47d41318176 0x1ae44d80950172 0x88205cc5430aa9 0x19440354209955a) (w 0xc9c19686d080d7 0x94e13387f88443 0x155a13fc3c50955 0x3cc3f442a38a86))) (q (q (w 0x1fea173ca110fce 0x4a413f42ef81de 0xce64dd881484ff 0x1ae29c806b11f5) (w 0xb6e16d85a704b9 0xe941d7803900d1 0x1a6c25581550382 0x1e9c33b811502a6)) (q (w 0x140427c84d90ac6 0x1a6a034c4870936 0x4920bac1750236 0x23ea19dc37b06f2) (w 0x46c5ac406b80d6 0x153c36c8798867b 0xbdc17a87270cc6 0x8c33c43418936)))) (q (q (q (w 0x23c42c688ee868b 0xd6e139838886b3 0x126417b83410689 0xdbc09243458936) (w 0xde61c4850906d7 0x2d6408481151595 0x1ac401833d1106 0x170c56d437b9136)) (q (w 0x17ac12f84110b7e 0x11dc46780870b4e 0x150416c83bd08d6 0x25dc49a8763094e) (w 0x1f9427d89f30e72 0x6e40f181e71042 0x192c48f84870926 0xece00088591136))) (q (q (w 0xecc32582a7123d 0x226c035806711f6 0xd041b643cd86f6 0x24d424c8345094e) (w 0x1e943d1866f12ee 0x183c06581210f5a 0x3641e6888305be 0x2d6408483b31732)) (q (w 0x128c24988fb0c96 0x22ec035860d090e 0x19c000885906f6 0x2ec1a9827280cf) (w 0x19e134806680d7 0x19a1a0c29d03d9 0x8b418643458c8a 0xdb631f806686a7)))))) (q (q (q (q (w 0xd1443183450346 0xb3616681728347 0xdaa1bdcb910722 0x1914431436b86e6) (w 0x126c00c83f88767 0xe9c5f243cd874e 0x4ec09f8014883b 0x1ff42c687fa885b)) (q (w 0x1e944bb83cc888b 0x2b221e6c7ab0e46 0x115e49489770a86 0xbe222dc963054d) (w 0x156c2fa8a9d0666 0x29c43a1866f135e 0x23e222ec49b0e7e 0x191c31f888f08b6))) (q (q (w 0x116e033852d0a3a 0x1e84234c2eb04a5 0x14740d1848708f3 0x116c43c44d980ce) (w 0x19c28e84d908b7 0x3cc19c816089b3 0x147422d44db81b2 0x15b4522445b80ce)) (q (w 0x1a6c607801d0046 0x14740d180010006 0x149421b841f092a 0x1a541c980670a52) (w 0x1e944bb87ad0cde 0x1fe430787a3126a 0x149428e8437156e 0x13641c980670a52)))) (w 0x1c36d08b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,299613529878632474628034568246),(2,16912425056),(3,1805979735667294212),(6,119860593524832),(7,954862087519248519),(8,119860593524871),(9,262470492037476332790507159556),(10,80273342496864),(15,10920940888539839766533),(18,130868728892618215167950853),(22,8560262142083443769477),(32,128450951049373550557331463),(34,127558852092039),(35,7969961814377993674887),(38,118761685573767),(51,4649124500410815144021),(52,2096708343687246292211325786892280895016551107963551686676),(53,9334921796641772273814),(55,62871559003799854343397511),(61,62871559003799854209179781),(74,16912466041),(75,983009019136208714960300400665),(76,477901076598062975933941399685),(77,62870636653085369849487496),(81,3189150858733424164177580376726053472253952017),(84,36573843380487764587225113),(85,14647012062339038109700),(86,7674633752569565028492),(87,1040449725315408017),(88,1121523314164293729),(92,13134568226422474448932),(93,869298094457823392),(94,869298643810984093),(95,38386973855493776128655380),(96,12618144951404268740681),(97,99135754568056224505602065),(101,13909236889828251312135),(102,12581143376865792696342),(104,122105418783589787358388268),(109,1396163717401862163),(111,58337423061389404214075415),(124,7969961830870668173448),(127,869283245211238428),(128,7969952790685863182469),(129,8117540287063193264261),(131,105561640083520),(146,12483674284),(149,58336611337101117405700117),(150,212945636025492529259076435972),(152,1139516820879122592),(161,8191327264457543311495),(165,92367097700392),(167,10330793692020162609172),(185,106115691282591),(186,39190326541199315507543636593363489667171653722132),(189,855787295844065437),(190,106114684543133),(192,855787295844065427),(196,9298230997419579277484),(207,27038940069584979865303311522569000223425096204294),(209,4464589504578656575540),(214,86441664302022468498087962),(218,1400652473018236948),(219,106115489980583),(234,58337312349436052207476757),(245,28318010464902690997973752619012672195767316824068),(246,10847144907794660253702),(247,8322285620),(248,139100905914525),(251,869299194170777760),(254,107598235323386772274356229),(257,10773348923201055662084),(258,8120959041),(260,7261830578286269596025549368918039),(261,262468981064678267941168398340),(269,1139541010067259446),(272,14905446628856040955950),(273,106115557081245),(274,869295345208918173),(280,855784546259615879),(283,8560329690579020873862),(288,106115489857695),(290,106115154485408),(294,106115490046112),(297,810731502253547541),(304,106115489849489),(307,810700715189280789),(308,8456708161),(309,307041168638452088749129302044),(312,1135011022027219100),(313,139101174472878),(317,901327947572963502295234478148),(318,869298094457749649),(319,12617964804669790674951),(323,1531274456545517588),(325,131407076245678),(333,119688342168844044039979074),(335,76473118285205137123434641),(337,13134550211474074664996),(338,12953534641),(339,139101174423712),(343,136904768675993),(348,14905446628855839596585),(349,106115154313373),(350,127558852468911),(351,16979361888),(352,106113543676049),(354,8560158541147924627616),(358,869299743322611871),(360,106115355779241),(362,1139538263033618577),(365,905316444975276168),(370,16979574884),(371,810733705034899477),(372,12027736550504854511622),(374,8458606640825314068308624958464037),(375,8412399899736201928725),(376,1866130252360779871084523250941964),(382,1040433780048076967),(387,869283249305419806),(388,720660063086346249),(395,869283245211238424),(397,869283249036984348),(398,1270082716897075218),(399,126035017979635242799349786),(412,725163659088871452),(413,105015642783903),(414,36573843389496063554936857),(416,10847144917140509089798),(417,7674606730971398152334),(418,4464589504579327680597),(423,11363433064927097757716),(424,107598235332395619655786537),(425,127006345191593),(428,7305734904836369711200),(429,1139516821348941998),(437,106115691372716),(438,4612231012263396040789),(444,869298094457880748),(445,7121289982101303845017),(448,106115154411670),(449,227056332455986),(451,869299194304913553),(460,52782934188063),(461,108312969494662),(462,109411205955716),(470,626434233611070915574023757865),(472,11953868503918762827780),(473,98964570316852),(475,1491011),(476,1026932878649892996),(477,1026937276964839556),(486,113945095804297184505544709),(487,1648378493358686254),(489,1071984270166843593),(491,2941209),(492,1121523315305422983),(494,1040450275608019079),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(511,13909259409475521249300),(526,2150158272886700121074969509773318),(527,15053020595190753755202),(529,112709740839044),(530,113809252466820),(532,1400637077976170516),(533,120406322233476),(534,824246153117728864),(546,59848580340447028599095320),(555,126034354081518715711144013),(556,3456788386828252150479121295447848218536230916),(557,378846225938547876871979835446),(558,92797316837817163642482679049153434543136569504800788),(559,31133566489239492302766102),(562,548888),(563,70126220897290830721892486),(564,684599925623136277),(572,376370345786154105732430594101),(573,1513259508011958288),(575,981902380337037398),(578,89464237222577360865640473),(584,59488956659663841706005026728650768388),(590,170161456236156128327495548679529095905300),(602,107599010100150317097787465),(621,378854991757508693059210297365),(622,12986944727088527310875),(623,1531276106215890964),(626,1040450275608436886),(627,124826092304153396034289690),(630,1139531116677685405),(648,9335169515514481582200),(652,119688342092277903713206338),(665,117655865139286),(666,1387154318989631508),(667,122610379243678),(669,16979574836),(678,51177813389013529809865595747207389204),(689,119688268305299409180672066),(693,881506399244266231986032812052),(699,8781695141207319584934),(729,1135037413527748780),(730,136897519493157),(734,1639378441399271468),(736,1044961021591658672),(740,869295344739147911),(745,13208332683068834390054),(746,1071967223843987592),(753,130857723297873),(764,8486502191785355886792),(782,869264000939163672),(783,1387177408666705956),(787,8560329682331811217544),(810,1751936540138848260),(811,314470321470415540720478142508),(812,1769950938648330244),(813,12544348967910376710164),(814,1787965337157812228),(816,1823994134176776196),(817,1842008532686258180),(818,2150158270771006118234128973406212),(820,10330361346455935041553),(821,3547433),(823,3547445),(824,15975263202941212065817),(825,128452426897000134244352014),(828,56494218272293882079899336603882012676),(835,125732343802867218601263118),(836,16711876809),(841,3514649),(842,3547417),(845,465562775817001839479646700767038520082452),(847,3416349),(849,3514653),(850,3547421),(851,3383583),(852,232751467765222564116929134614),(853,3547423),(862,3252519),(863,252559716987521837668862312452),(864,89767428043307229095829545),(866,3481897),(867,3547447),(870,1783483730447679532),(872,1819512527466643500),(873,37480722140567033904218156),(874,14499618272979467206722),(875,93091900287288364071419924),(878,309515538334606165947242061853),(881,2810165),(882,3449141),(885,1026930671908069381),(886,2548009),(888,3449143),(893,1878068121400131634),(899,311992928795602618697247981598),(900,1026900988382969956),(905,1035932380182200488),(912,3481929),(913,3514697),(915,11363649242107861958661),(917,12544348967910376710169),(919,954843394345042004),(920,864771401797632064),(925,31133566403654604560826376),(926,3449173),(928,126034354072493372836585513),(930,999917878961954969),(933,12654610563498200170504),(935,1134987379439861884),(938,80273342496894),(942,108202698242201285109817351),(946,3514721),(947,819735405523927094),(949,1035908187637710950),(950,684627416702812184),(951,51177427936563469212387987540404125700),(952,51177427936563469212387987541813526534),(954,3514711),(958,2941225),(960,3481959),(969,1117012568181407864),(971,1044962120432017577),(972,1860053722890649650),(973,1544768760739938326),(974,574473093641759578005508784260),(975,11437553330685045284895),(984,465523892125557326400555437718122614956036),(985,1026930674659663941),(986,1026930674659958889),(988,11400574283493642354724),(989,12581242475300793319484),(992,3383679),(1000,711654512695975969),(1002,136902687924377),(1016,7047444454062500708488),(1052,129757942775889),(1053,20737630312),(1055,869299194304897177),(1070,136904701575369),(1080,586853704731496090487578239174),(1081,257522056942897136030431387656),(1091,136347831435361),(1102,84628017489329076144701465),(1104,102762421323924269040902169),(1106,27808430103891370167156756),(1108,27808430103891370167140360),(1110,3579051193653321211912),(1111,981901280825409620),(1112,15384967400829514850324),(1114,1116972980930379896),(1116,2150190453584401461496005454520324),(1118,7932924193449842868350),(1160,6235720159176139391109),(1162,2150098843603716468584700197396484),(1164,484616593549198387544603745687694238883908),(1168,12618036868861838114889),(1169,12618036870511105556559),(1170,106115624198304),(1171,1540282755446382614),(1172,3416421),(1173,28412966809682178847457288),(1174,31133418915280303409061913),(1175,11363577185613537116185),(1177,11363577188362450542617),(1178,3383639),(1179,12654934849062871531528),(1180,3383607),(1181,62870636662092569238446216),(1182,18740379584583234373206036),(1183,25691961310803128658108438),(1186,2810137),(1187,1540282755446104086),(1188,1396149973036736534),(1189,28412966877252667945951263),(1190,1531274456680013844),(1191,11363464594523139842073),(1192,1067452076055625780),(1193,12147720312),(1195,7969862721992052097160),(1196,8006751685094735937600),(1197,977347095474798616),(1198,977347096280104984),(1199,2810197),(1200,2531613),(1202,12654903335411828523040),(1203,1544781406935744532),(1204,3468379745758919294996),(1205,977365238222078024),(1206,2941271),(1207,2548021),(1208,2287643992259098345492),(1209,136903694819497),(1210,107598235323379625314820132),(1211,3416405),(1212,12581116359116990316576),(1213,1866192158128120523177374324523020),(1214,1026887242541228128),(1216,1396146124410445839),(1217,106115489931424),(1218,89464348038143194538647559),(1219,1387138925356941332),(1220,136901278269492),(1221,16711122996),(1222,139103590645948),(1223,139104864895060),(1224,16979525716),(1226,16979525684),(1227,106115624304809),(1228,968384434159108228),(1230,106115154305174),(1232,3416373),(1233,139101979771037),(1234,2793781),(1235,1535756613347213332),(1236,25692699239112873404039188),(1237,977365239832690760),(1238,12581165904211053658180),(1239,257522057164249056065618214932),(1240,855784546259771542),(1241,3166850113202627131669033295454382120826470417),(1242,3514709),(1243,1044941227764777096),(1244,725165861937872960),(1246,139102985756733),(1248,118210453495967),(1249,3383655),(1250,7121159368915345899656),(1251,1531270607113969684),(1252,127005875314838),(1253,106115624149152),(1254,1139538263033618601),(1255,2287643992258964013076),(1256,703187724824897537175839735820),(1257,1040449724912705683),(1258,905329639316308104),(1259,1139516820409262233),(1260,3121461),(1261,7969714102104837128325),(1262,589428548463732511108972005697780283940902),(1264,1387141674270367780),(1266,12618144956902162448454),(1267,2793801),(1268,1396149973036736550),(1269,13134568226422340083780),(1270,28412966863738020437475350),(1271,89464348029142593159110694),(1273,12544222866021097578525),(1274,99135754491495030840434705),(1275,27808430166941764950343700),(1276,107598124629397786098835497),(1278,8412616123095850721344),(1279,1540282755446382662),(1280,963857191877664901),(1281,105561573007457),(1282,12885925985),(1283,116556621946964),(1284,886458763716739078921877053478),(1286,247610980104290664207699984388),(1287,12544240884268099321929),(1288,810733700538114069),(1289,99135754459968184181399577),(1290,1261096415543894036),(1291,14610298737421724516418),(1292,16711139452),(1293,257506036793989633953746812936),(1294,2531609),(1295,267426484283635815526437519368),(1296,11363577184513824161817),(1297,38386530966984125631946777),(1298,1481731012152557588),(1299,38386973823950984403214361),(1300,66497856775238581375606917),(1301,869299739899117598),(1303,1265559329550417942),(1305,26297162157928486757777430),(1306,27808503967428858670661652),(1307,869298094457749663),(1308,12618144956902162473030),(1309,1135012667737473121),(1310,6715326459403781218327),(1311,16020111946448387969286152),(1312,1396146124611698710),(1313,10330505466592283009046),(1314,10330415389651463372805),(1315,89464237222577360865640456),(1317,38386973832974677473402909),(1318,7969898751339095335045),(1319,881516070503235676836121051156),(1320,9150553435095270719608),(1321,3468402264857574031380),(1322,9297870650066298150935),(1324,13356163207),(1325,10330559504839942021139),(1326,124825428261900238379884582),(1327,16711999704),(1328,8486475169635688054937),(1329,31133234447846165530722324),(1331,9298185943824139460677),(1332,7121298999746992775313),(1333,1607802660835196936),(1335,12281241623),(1336,3481957),(1337,972865490711134341),(1338,869299193432563872),(1339,227806659189820762165157765140),(1340,127558852329543),(1342,16040517807),(1343,13208364209916567396390),(1344,869295344537821334),(1345,36573843348953219870400537),(1348,12544348966810663952413),(1349,9297978755151536250903),(1350,9150589481488032718968),(1352,11437229051169969717255),(1353,119860593524862),(1354,11437553313092724842521),(1356,7969961827575153287318),(1357,2576128490155799620174094440783916),(1360,32038895664264827462058000),(1361,1040453574210543817),(1362,1535760461839237140),(1363,25390246441303524251942918),(1365,11437229051170506792998),(1367,257522057164172478927826354196),(1368,10330559509787811454981),(1369,544994935452770340),(1370,6896281739058667973788143892611076),(1374,1482849),(1375,1697874653382606856),(1377,13134568226422474448964),(1382,1783493629475127345),(1383,1071984270166909129),(1384,13208413748962577801223),(1385,8560194582591139094664),(1386,99135754491495030974652441),(1387,1607835650211070020),(1388,15301812324),(1390,1040449725718405270),(1391,1391629878721429524),(1392,12885893217),(1393,116556353511508),(1395,106114751381520),(1397,136347495702593),(1398,136352327729249),(1399,136351589531745),(1400,28412966877236173258014740),(1401,1040453574143418569),(1402,1117012568382709880),(1403,1135043454063018081),(1404,1134993975838253151),(1405,105561505669184),(1406,2941239),(1408,1135023662853529684),(1409,1135032458946576481),(1410,869298093987963025),(1411,122060220317767),(1412,122060219670551),(1413,1135037413527748773),(1414,574473094970082798742581878982),(1415,15089819494550180372486),(1416,3456759802610970293228846808983953707041439748),(1417,13208337187768711651407),(1418,1765480330611507246),(1419,12544240884268098854917),(1420,16711852233),(1421,63140865368410444705342629295335899156),(1422,7969961814378463568020),(1423,114852565098902885036040252),(1424,1035941177416278153),(1425,139102986404013),(1426,972895730301067417),(1427,1035950523265114246),(1429,972865490711117959),(1430,1396149423549374502),(1431,1121527164670107745),(1432,255046176938135870873455444041),(1433,38387195256937462955900969),(1434,37480722203628425615786021),(1435,1121523864927010968),(1436,12654934865557425012774),(1437,85839452097665674579779604),(1438,267426484283635822124312592404),(1439,12544240884268099248148),(1440,12617964804669589348377),(1441,1387141674270367764),(1442,18135842874288826065534996),(1443,3579051193653321211926),(1444,9187523501482879549592),(1445,12544222866020157857817),(1446,15237433991081979469849),(1448,1035953266741813289),(1449,1535760461839351828),(1451,20871848040),(1452,4464580491881843695638),(1454,11363577191111095369757),(1455,131407076270254),(1456,1139540462862344349),(1457,1139516819939500185),(1459,108202919607636519910301769),(1460,118761685901462),(1461,36875853429412795251048468),(1462,1044928033423761544),(1463,15385134050509878386741),(1464,1932095923027615766),(1465,881444743842984925567394422825),(1466,9187518998432269648040),(1467,11363649245956354228265),(1468,4464580457792821968916),(1469,11363757329598631878676),(1471,109959552180296),(1472,25692699239116721896177684),(1473,16711876777),(1474,1062977070844739758),(1475,16711868617),(1476,107598235323386772274618404),(1477,1044931881915940873),(1478,10330361346455935025169),(1479,65289927183388373549236359),(1481,12544348973408069525524),(1482,10330307299411780313096),(1483,11364045558875070693396),(1484,614082944839078682571887001748),(1485,1040449724912705686),(1486,139101979811997),(1487,123314344747336099095494722),(1488,17613609726801645310645872814238875652),(1489,108202919607636520111628361),(1491,756674014751826021),(1492,12618036865013211799574),(1493,1396163716931960851),(1494,138551887667272),(1495,126452226637921),(1496,869287647956467848),(1497,117658348167263),(1498,138555109081185),(1500,138546988916832),(1501,1032535084037082625523725967380),(1504,252563344724350999821138575364),(1506,9150292209824074612856),(1507,136899399221272),(1508,9298059812248247607377),(1509,462801633109047799366691630839095225655302),(1512,138555176222820),(1513,28412966877248818111520788),(1514,99135754568063921825587268),(1515,83571407527960),(1516,11363649242107862130708),(1517,11363649243207575085076),(1518,1044931881915957381),(1519,954848886466486293),(1520,28412966877236173660692500),(1521,119687567288493311217205314),(1523,11437373172956055117849),(1524,36573843380487762640928788),(1525,89464348029142593159110664),(1526,2150187984958800258232302042628102),(1527,118209782268057),(1528,12544240880419607224340),(1529,972865490711109768),(1530,11437445230550093045801),(1531,10330559516384411435016),(1532,1950072384023330824),(1534,13208337187768711503919),(1535,12617996332616565317651),(1537,89464347903039054343864345),(1539,2576128492272046993798198600974340),(1540,126034243319974085320417305),(1544,262474118076930293647676858374),(1545,869295345208918175),(1546,881516070503235680685217357860),(1547,119989023840511190087385094),(1548,10330568516986596392967),(1554,5030612050569196355788775116439688),(1558,9298028308493077807134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4033851d0ff1 0x116c24381a30006 0xf0c49b84a68007 0x11744c68ad888b7) (w 0x97c11381f304e6 0x230c04385a713aa 0x272447883c30792 0x1ce449a89270212)) (q (w 0x126c4b4850309ea 0xa9c16c81d50636 0x191c322888f11f2 0x68c1758067090e) (w 0x1194277836d0006 0x191443c445d8292 0x1176033845d09b3 0x121c22e834508f1))) (q (q (w 0x83c12b43458346 0x78c153445d97ba 0x23345b1880e88f3 0xa3409244e19112) (w 0x9cc1c4862f06de 0x169c4ea825f044e 0x2b641d288c3010e 0x23e444782d90c06)) (q (w 0xdb403386470c8a 0x111227ac34509de 0xf0c1ac84f10f62 0x121c25380c1077a) (w 0x10dc1c983a7074a 0x309450a82a68183 0x23e444788c30b4e 0x30432386450ff2)))) (q (q (q (w 0x1a5449a84a7077a 0x13d430787ad0f46 0x183424384a30926 0xe7c1b6800300ce) (w 0x285a060c345092a 0x30426c43458d7a 0x11f414540c180ce 0x4944e685d506b3)) (q (w 0x89c139838906de 0x230c04385a704ba 0x129c4e488f10786 0x294c39c8109126a) (w 0xb6415381d50932 0x191c322888f11f2 0x68c1758067090e 0x2f5c060836d0006))) (q (q (w 0x68c06080a900ce 0xe03384d9090e 0x2132054c2790405 0x400180c18c8a) (w 0xce45cc400380ce 0x80e06c84930ff2 0xfd43318431083d 0x1eac391841d079a)) (q (w 0x8c2a78a0c8673 0xdb624d82f7086e 0xf3607982031099 0x1834251833906da) (w 0xbfc1db80cb0002 0x19143cf89770cde 0x18c437d85290a4a 0x2f9c06d87a5090e))))) (q (q (q (q (w 0x18d418184a50212 0x1eb436382df00ce 0x32e0d180030c1e 0x42406583cd0931) (w 0x128c31a830317ce 0x121c16f80010c1a 0x1b1c3cf87a512ee 0xc0d1860f0f5a)) (q (w 0x80a065c0670c8a 0xc5c4c140db81e6 0x36c17a8325111e 0x183442682df0946) (w 0x1b1c3cf866f0002 0x19c32286470f5a 0x2d64084860f067a 0x600181a30196))) (q (q (w 0xe05d80bd0449 0x1914479406783c6 0x141419b87ba8177 0x2ec48b40cb9512) (w 0x174a000c00101b7 0x15d20d1cba912da 0x23ea101c59708ce 0x3a440143399766)) (q (w 0x21416d433d9042 0xdb602783f885b7 0x2d021e6c2d70fc1 0x33450744319672) (w 0x1dd434d40cd890e 0x1bbc37a89770d26 0x119e32e8be2888b 0x96a252cad70aad)))) (q (q (q (w 0x172c2f144f58422 0x140e1e18ba307ea 0x2e0a283cbf90e99 0x13e44fb450989a6) (w 0x80c004820e8a4f 0x7cc27a452b8506 0x68e243845f0346 0x96e12d852b04b9)) (q (w 0x97227ac9ad092d 0x257c13f452b8f3a 0xfea13fc487141e 0x447b43fb8e42) (w 0x2baa29fc6010a5f 0x457745458002 0x13d229fc53f0c02 0xe942a185030b6e))) (q (q (w 0x1cfc39087391386 0x144a27ac487141e 0xdb40d1450389d2 0x1c841e1890314ce) (w 0x121c4668ba90e92 0xdb6327891e8347 0x21ac436864110c5 0x14fc43485fb0a7e)) (q (w 0x25dc176453f8002 0x121c5d4845f0e8e 0x552176c543074a 0x25bc5f3405580aa) (w 0x26d434d445f9266 0x1b8437489350d26 0x8b410145699266 0x15a608d85688adb)))))) (q (q (q (q (q (w 0x231a2c6c64311f5 0x1a22d0c5970b52 0x29641ce406988aa 0x178e2438b308bbb) (w 0x121c1d289671241 0x153e2a7849a8be3 0x154a305c29d0e0d 0xe9417680cd0c46)) (q (w 0x2ea43a389290a86 0x11dc4bc40cd890e 0x79c40e87e113e6 0x23da176c1b903c6) (w 0x185e0008615910e 0x246a314c10914a5 0x2a2230bc0010c2e 0x17aa31bc6e9136a))) (q (q (w 0x185448d46398902 0x249c03484988c2b 0x24d434989b51682 0x1842034c6e10dd2) (w 0x13c26d463b8b2e 0x96a26dcb3d143e 0x165c116856d008a 0x96e0778568808b)) (q (w 0x1a608d848700d1 0xd12022c5fd0089 0x146c28b8209096a 0xd16327858c8413) (w 0xd161a28afb111d 0x4845f182010cb9 0x3342f184b5094a 0x29c413f83a50a86)))) (q (q (q (w 0x121c27c8a0f0e7e 0x226432488f884ff 0xd161a2891f068a 0x23e4252c64906d9) (w 0x14142d284f4896b 0xc6c00188148a37 0x2e0a001c7f90a36 0x114478431b92ba)) (q (w 0x128c18d83e50006 0x5f2001c2eb0002 0xcdc24e40bd817a 0xad40c4431b8a0a) (w 0xe3c1c883490446 0x3cc0ea8815093b 0x26e424e41d585d6 0xc6c40a449d86fe))) (q (q (w 0x151c16c81d5093a 0xe94243861303ab 0x1fe443c88fb05be 0xc6e47885970006) (w 0xc6c4ae85a10c21 0xe9426d431b8002 0x13d431181d4893b 0xb7c093849d0b4a)) (q (w 0x33408487f910f2 0xc24383a50786 0x185a001c31b0a86 0x4001895d1706) (w 0xe30b83450a7e 0x7560f182230721 0x246418dc5b71071 0x3cc19b854d1636))))) (q (q (q (q (w 0x2cbc2ec81d51042 0xe9416c8641121a 0x29c439087430cde 0x283c4da87bd0e7e) (w 0x14fc24385a509f2 0x12760018617068a 0xf0c06682090bc5 0x14fc11e854304fe)) (q (w 0x1cfc53887391386 0x33627c8487141e 0x3342d2849d1691 0x185c251849307ca) (w 0x2dfa066c00308ca 0x190440142098faa 0x1752104c20904ff 0x12762f48189081a))) (q (q (w 0x185c06682090005 0x33641c89188007 0x52425184930a11 0x2f74107420987ca) (w 0x69419a870689b7 0x24cc4938305053a 0xb7c08d8be7113a 0x1d0c33786950d8e)) (q (w 0x185a27ac739126a 0x972104c0030412 0x146e11687970806 0xe4441681b91445) (w 0x2daa2a6c22302fa 0xcdc0658b810a96 0x21e416f854d102a 0x176447d86130a36)))) (q (q (q (w 0xb6430880ef090e 0xf5c0a8454b8b4a 0x13c108811514fe 0x97c12b81b9060e) (w 0xa441468815049a 0x17ac2db85b30196 0x184c145842108fa 0xb640778547090e)) (q (w 0x29f447d88f10b96 0x1694308849d0a96 0xe42065c54705b2 0x1a34192889d0372) (w 0x3bc243879916d6 0x189424c430785be 0x184c03484f51266 0x150c0658879060e))) (q (q (w 0x1274453854b11e2 0x169416c86111186 0xd141bf823d090e 0xc07785470c2e) (w 0x95a034c2090a7e 0x11f410885eb1616 0xa2c2a185650842 0x172c16c8547121a)) (q (w 0x1ce44e1851b14fa 0x127424380ef0932 0x134c441854705b2 0x1694320861109ea) (w 0xd141bf84a30926 0x13e424c81490c2e 0x121c00180ef00d2 0x17f447740038a7e))))))) (q (q (q (q (q (q (w 0x32e2fe890480d3 0x1a432086170006 0x207a001c0030c2e 0x242c1e18a4b00ce) (w 0x233417584a3008a 0x271454542098faa 0x68c06c804f0212 0x151c24385f108b6)) (q (w 0x3320d1c8cd074a 0x5cc31e82910bda 0x7741bd838f06aa 0x1f043908a711516) (w 0x13ec39c873f14a6 0x75440f80f313e6 0x242c59785cb0bb2 0x121c2d282d90346))) (q (q (w 0xe9447c82090a3a 0x20045e887d5119a 0xc30b83450a7e 0x68e2fe8a66819b) (w 0x128c24983e50a11 0x1e0c08a8b708413 0x8441ba8a7f106a 0xa3414882570712)) (q (w 0x108423e85eb0b66 0x172c53e828b1216 0x151c16c849d0a36 0xc1e4b985a90a3a) (w 0x207c3f182c11069 0x2bc427d81d10386 0xf5e077811b14a6 0x22042fe83071205)))) (q (q (q (w 0x147410488cd07ae 0x14fc066814911f2 0x247c0018617068a 0xf2400940038006) (w 0x8c24d40138796 0x26844bb82f70cf2 0x8263cd8926819b 0x87e10f83cb1465)) (q (w 0x14bc183c51d1239 0x2d8c40e43458002 0x249c3a3897713e6 0x151444b83d7890e) (w 0x43ff80030a7e 0x34222dc52f068a 0x29fc48440d186ae 0x17a4108822d0b96))) (q (q (w 0x11ac16c89d50b4e 0x1d8c4658541010e 0x1ce44bb82ed1386 0x20740dc89f309f6) (w 0x121c43f806700d6 0x5cc0fb40678002 0x7741bd834b067e 0x19c093883300d7)) (q (w 0x116c0848545112e 0xc29f83450a5e 0x2402033c0010ffe 0xc03381f78c06) (w 0x49c1eb40678002 0x192429743459066 0x9aa1abc001123a 0x17641f1445b84f2))))) (q (q (q (q (w 0x16fc13988710bb6 0x169c2f583890bd2 0x11ac23b88cb05b2 0x13ec4bb87630a82) (w 0x76c3f0881d13e6 0x124c2e4837503be 0x4c40dc84870946 0x17141bc43e3860e)) (q (w 0x13bc317849d85b2 0x13d6183834d14a6 0x13d440e84fb14a5 0xc1c1f18833022a) (w 0x52425184d501de 0x72c4fb43e38926 0xf341c644d589f6 0x8240dc81d106aa))) (q (q (w 0x20741a6830717a6 0x21fc16f811b09aa 0xd5c44b852f07c6 0x4243806701de) (w 0x97a033c0030a7e 0x17ec0014357810a 0x3cc410400380ce 0x13d60e28540879b)) (q (w 0x76c0be82cd0715 0x14262678688859b 0xebc297c9c30921 0x1b0417b8aaf0dc2) (w 0x14fe16f81fb0a86 0x67c4da84f70931 0x121c17a8b810dd2 0x7e422c419f85be)))) (q (q (q (w 0xc941c482b70492 0x27941aa8361033e 0x1bbc361874717ea 0x121c0908129019a) (w 0x33629f821905be 0x26a20cfc129043d 0x28ca10fc1fb074a 0x27d222cc217078a)) (q (w 0x5c4273454588ee 0x139e08f80130c32 0x1dec3b9866b0a5d 0xb7c2a181fb0aaa) (w 0xe3c0dc85408a5f 0x3cc4d389f28a97 0x15a60e886688a9b 0x15b608a81c315e1))) (q (q (w 0x205a2c6c1d11719 0xb063ef882f0582 0x24ba2d0c5f5135d 0x1bbc22289a103f6) (w 0x1116077811b17ce 0x4542968507124d 0x10761c9841c8a0f 0x45429681bb15e1)) (q (w 0x14b41b382088377 0x19bc538856a8b53 0x1c4a2e4c7430e7e 0x15b20dbc30d036e) (w 0xd3c3b8456d8a3e 0x4643a1866f0bdb 0xbec4de856a8be3 0x185e0bd81248ad7)))))) (q (q (q (q (q (w 0x25dc49785510935 0x249c3a687470cde 0x186607784870236 0x83a312ca1d02a9) (w 0xe2412b8bdd0696 0x8244f683550422 0x15845a04209890e 0x2dbc3778747060a)) (q (w 0x158608d848705be 0xa92326c5d70bd1 0x16a20bdc38d02f6 0x85c4f645a9824e) (w 0x904419465f8252 0xd343ff81e30b52 0x7ec16f854d103a 0x2474333c5fb090e))) (q (q (w 0x28da334c5fb0002 0x164012466d83ba 0x1f845e083af011a 0xa9c2a081e7089e) (w 0x294c01e8763023e 0x13ec525874312ee 0x20740df80f313e6 0x121c33684791066)) (q (w 0x18a2012c30703f6 0x207418780f309f6 0x941a5834d06d6 0x21fc48e8025860e) (w 0x21543ff84650cd2 0x26542fd800100ce 0x1bb4181403d8002 0xd540278109049e)))) (q (q (q (w 0xe2c0b58165056e 0x20741a681e313ae 0xb7c10f854d01b2 0xf942688001090e) (w 0x1660fd84a30926 0x78c08fc4fb1039 0xc1c153816b85da 0x2154243805910fe)) (q (w 0x21a202cc00100ce 0x1ffc01e80590c0e 0x447b85fb0002 0xb7c2d4403d8bf6) (w 0x401e81f680b3 0x1ac1a2403d8bf6 0x17ec3ff866710aa 0x8b412e421f8a3a))) (q (q (w 0x9442a82d9010e 0x15e4232821f10fe 0x232c48487ff007a 0x962fd81f70bf6) (w 0x23da10fc13110fd 0x17ec48e85fb004a 0x21542c581f6804b 0x20cc093821e85db)) (q (w 0x5ac176806b07ae 0x1ffc47b84870a3a 0xf4012891d0bf6 0x2f5c012c9950bf6) (w 0x1624477421f9006 0x17942df82ed909a 0x180c17643078af2 0xd1601e80250c8a))))) (q (q (q (q (w 0xa942ec8645060d 0xc5c02c8878860f 0x9740ad89c889a3 0x1914268415b845a) (w 0x134616c839102b6 0x2f742f285bf041d 0x9cc17e85d904ae 0xb64268834b067e)) (q (w 0xb4412e44d185d6 0x15e426883448a9b 0xd1610f8025007a 0x941a2864511e1) (w 0x13465d38904868b 0xb7c10446298c06 0x220c30181270a3e 0x1ac0ad883711f6))) (q (q (w 0x15e417582d90722 0x97404388ce82b7 0xd2c19f82d105fa 0x24342bc862902b6) (w 0x9401e821f068a 0x9430383b282b7 0x56e0ad853b02b6 0x1ed2104c60315b1)) (q (w 0x161c104421f8c06 0x96012803d02b6 0x942fd80db121d 0xadc599887e804b) (w 0x20ca01ec9d708f2 0xebc1d5866d09ce 0x26bc39c8a5310fe 0x27cc52584fb0a7e)))) (q (q (q (w 0x147401e881d01e6 0x119424381fb11ee 0x243c03388550ffe 0x180c48089950a86) (w 0x1e040fe8490807b 0x1bbc37989290d8a 0x36e16f81fb0a86 0x7da01ec03d1239)) (q (w 0x127441c415b8afe 0x49c3b1887f0a82 0x121c4f983d712ee 0x6e403588330a3e) (w 0x275c40e84fb0722 0x1ffc47b899505b2 0xf42bc815b10aa 0xdaa01ec5fb004a))) (q (q (w 0x15ec104409b8136 0xf6012803d0002 0x1f8441984751365 0x6e40f381dd0a82) (w 0x1a943b1887f054e 0x1d0c4bb83c9019a 0x13ec4f98a4b14a6 0x119424388f70a3a)) (q (w 0x19c42a80f30ffe 0x9448e8295121e 0xd3440e8273064a 0x17ec01e834710d2) (w 0x11ac3b1854a819b 0x17942f58977056a 0x16fc28e84fb13e6 0x15fc48082a511ee)))))))) (q (q (q (q (q (q (q (w 0x23da0adc579090e 0x89c43f812707ae 0x21c419854d0a5a 0x1ffc0ad885500d6) (w 0x33448e85791196 0x2074139833f004a 0xf41a38869069a 0xac42f240cd8bf6)) (q (w 0x9cc2df815b8a9a 0x138440b82d1010e 0xd3419f8621100e 0x17942df88ee83fb) (w 0x826043854d0562 0xa94322884d1186 0xcfc13980010af2 0x15ec2c1803d17ae))) (q (q (w 0xade01280cd0002 0x7cc2f289870435 0x153412f82b1044e 0x64c04889b28437) (w 0x1f443eb88c9104e 0x248c10d8083010e 0x1ce433786a5126a 0x121c27d89f30e86)) (q (w 0x3cc000857b0af2 0x824467421b852a 0xa9442c806b0436 0x42bd85830af2) (w 0xd3419f832504e6 0x119415b880303fa 0x15ec2c18579007a 0x1ae01280cd0002)))) (q (q (q (w 0x21c13982d102b5 0x217c3f4884112a2 0xd1c19f862100d6 0x15ec2c18579007a) (w 0xf601280cd0002 0x90443f80591065 0x14740b5406b849a 0x252a066c48711ee)) (q (w 0xdac419887f0a5a 0x1aa0adc35502e6 0x147c0b5406b819a 0x121c0ee88f71066) (w 0xf4035891c819b 0x1ae4ca85fb0ffe 0x33448e815b1249 0xd2c1a3827310d2))) (q (q (w 0x17ec3ff803d00d6 0x1ac2c0800080d7 0x20ca012c025007a 0xf60ed88f70ada) (w 0x1ae3a186950b19 0x23dc0ef89f30fc2 0xf440e81bb1066 0x141a01ec0ef090e)) (q (w 0xdd43f0883300be 0xd54222887f04fa 0x22cc487803d0716 0x147447b403d81de) (w 0x21fc1f188f6819b 0x6e40668bd282b7 0x9401e886882d7 0x181c2fd891d0bf6))))) (q (q (q (q (w 0x56c30c81f6807b 0x942fd890f00ce 0x21544ca85fb019a 0x17ec48e85fb007a) (w 0x13542f889f2807b 0x9cc14a88f7090e 0xd34508881d10d2 0x243c4598325068e)) (q (w 0x19e2fd803d004a 0xe3c1f1816b10fd 0x6ec419817311ee 0x20740128a110696) (w 0xb441a38869069a 0x17ec48e833f0bf6 0x17ec01e806710aa 0x18a432282be807b))) (q (q (w 0x19e0008589047a 0x127443c40cd909a 0x3bc52984ef0c5e 0x20b20adc0010c32) (w 0x5ae43c838906ea 0x186416c815b022a 0x218c06682bf0002 0x21e2066c6070c8a)) (q (w 0x15ec486415b8236 0x6e45f08a2a8377 0x186444181310712 0xb64000886d01de) (w 0x4314860705ca 0x24bc054893283fb 0x33606681fc8153 0x273c37785490df5)))) (q (q (q (w 0x46c31a863117ce 0x218c000848705be 0x33428e826703fb 0x86e28e884c8413) (w 0x82410d82d902d5 0x33428e852d00ce 0x33428e82bf0c0e 0x8265b7886682d7)) (q (w 0xf40b5806710b1 0x14f44fb421b804a 0x121c43680ef0a72 0x5ac06688fb0236) (w 0xce2133c03d004a 0x99c441899706ea 0xf40b580cd0946 0x336303821b004a))) (q (q (w 0x5ae2bd830710a1 0x86e00086190765 0x1362133c22708b9 0x15e42a382670436) (w 0x7f443c421b8002 0xb44133821b0a3a 0x42bc854702d6 0x24cc431416b9422)) (q (w 0x249c322874d0cde 0x99c43d41fd8236 0x13c3a589268437 0x26c412e81b90212) (w 0xac43228879054e 0x86c2df85e5056a 0x2844000857903fa 0x23fc12d886483fb)))))) (q (q (q (q (q (w 0x158215bc2ff076e 0xedc000825b0b5e 0x1764478886305fe 0x18c415b85bf0bca) (w 0x96e28e80010af2 0x26c45ee842d1059 0x96c43c836b044e 0x15e40fe852d0a3a)) (q (w 0x287417d41fd8002 0x30416881fc84b7 0xd2c192827302d6 0x19c1a3834d067e) (w 0x1a4c4da81748183 0x1ba449c89350706 0x121c16f89330dc2 0xedc436888302d7))) (q (q (w 0x151c31482d104ce 0x21b20bac0010af2 0x284417f83b702d6 0x5ae1928347069a) (w 0x23ec4d8810909a9 0x179415a88211106 0xb4410d8a110b7e 0x9cc0ba816b10b2)) (q (w 0x19c0008579090e 0x284419f834b064a 0x3340608347069a 0x225a000c025007a) (w 0x9600085fb020e 0x19bc458855105f5 0x226a01ec74d0e8e 0x1932000c001004a)))) (q (q (q (w 0x192447b402588fa 0x3060008067923a 0xf4a066c2cb1275 0x17ec06041078bae) (w 0x5ae15485e48183 0x2e20bac0db17e9 0xac40b540b98afe 0x7f62bf853e82d7)) (q (w 0x28a210dc1f505e5 0x13ac0c140fd81fa 0xaa609484588307 0xd42158c4c10e89) (w 0x130407c42b78afe 0x41e2c8810681f3 0x1b4a105c3970415 0xe4c50642cb84ee))) (q (q (w 0xbf62c58b7285a3 0x2fb2183c3951781 0x7741bd4339872a 0xd1e2cc851a868b) (w 0x2822009c3950025 0x15fc2974351843a 0xe560fd849086f7 0x2e8a051c1bd0145)) (q (w 0x79c04c43978afa 0x36e2bf80da8133 0xf2623e85db0bd1 0xf4e4e186c50729) (w 0x159a009c0130acd 0x7240a943d795fa 0x10c42fa8a328393 0xf3443643e38236))))) (q (q (q (q (w 0x3041348000885b 0x213c2bd885084d3 0x29e4255443196a2 0x6ee0dd8904888b) (w 0x9a222cc97d11e1 0x606080010c8e 0x9a62c3857b118d 0x9a4462858111f9)) (q (w 0x1940fd8a3e84d3 0x2684494856a88bb 0x2b7c17b447583f6 0x2eea23cc2e3021e) (w 0xc9c15c44919342 0xc1e22a83068573 0xc9e285850f0f25 0x1a42155c2ab0249))) (q (q (w 0x12742f543fb87f6 0xe743cb449d85b2 0xcec103862689ab 0x4fe09f813b09aa) (w 0x1b4219dc2890249 0x1dba26ac3290666 0x155a26cc2fb03fe 0xb8417a44e1803a)) (q (w 0x139e19f82a485c3 0x2ffa283c11b1479 0x84c4f4450b891e 0x1184008450f86ca) (w 0x4a454840118882 0x384078866088c3 0xb7c5bb451b89aa 0xe4415682728a5f)))) (q (q (q (w 0xe141184539871e 0x3c4393423184e6 0x2f6407883948a77 0x1bcc4d086c50f02) (w 0x2752078c2df0dde 0x39c5a2453d810e 0x14fe16f811b0396 0x268449a894705e9)) (q (w 0x152e0a9868f0d1a 0x152a2b0c1dd054d 0x2bb22b5c11501ce 0xa941c7456d95c2) (w 0x160e1a5833f02e6 0xdf6136826f06f9 0x19ac337801f17b1 0x7ec1bd80b90ef6))) (q (q (w 0x7e10c82df0afe 0x291a1bdc3fb02b1 0x5621fdc5d30efa 0x17cc1eb425b84b6) (w 0x25ca1ebca33060a 0x17dc1eb45db8992 0x2d5c4f443e387c6 0x1866102888e8be3)) (q (w 0x270c2568a6f0ba5 0x183a256c3c3126a 0x4542a546298f6a 0xf0c08d83e28a97) (w 0x34c08243e38432 0x4160da8be681a7 0x2b8a0dac28b0bcd 0x9022f3c0010c0a))))))) (q (q (q (q (q (q (w 0x19360ee85838b06 0x446985e71321 0x17bc31e45e78c0a 0xf8e2c283e28ccf) (w 0x19a6335821913b9 0xc32012c5910049 0xe5c4834235846a 0xa8458a45ad8b5a)) (q (w 0x16b41cb85d30daa 0x291410084e08b5b 0x24342c088ce89c3 0x15341b7830c8b03) (w 0x174e1e18a12861b 0x2e6a191c36f0645 0x88c1c4466d8272 0x2abc2fb89ae8ceb))) (q (q (w 0x19de0fd858b074a 0x243a03fc07f0201 0x190447940bb8176 0x183a080c5fb1226) (w 0x40405d4679957e 0x6940d481528177 0x2ee05d89168203 0x54a0d2c5350931)) (q (w 0xb6433a41a981de 0x281c4694675844e 0x1a061098ba08cff 0x24a18fc16f063d) (w 0x17cc253443f887e 0x234a228cb1308a2 0x29641ef44a79602 0x15d418885d70962)))) (q (q (q (w 0x276431643df8ae2 0xcdc079850505ea 0x3cc5a98a888963 0x175e1568a748ae3) (w 0x19e2341c11316f1 0xd2c5914685838e 0x23a406089908d17 0x291c14b824e8183)) (q (w 0x9ca127c1fb00ca 0x2b0a14bc3851362 0x1ee45ec4385874a 0x126c2db89ea8d37) (w 0x1ab64bb89290c5e 0x11fe23f8001115d 0x127a359c5e715ed 0x1a540768159003a))) (q (q (w 0x1ade3b189770ed2 0x2ad235cc141061d 0x2c5c0a98159006a 0x60619f81808d7b) (w 0x82a10dc3350435 0x127c24c8035003a 0x159a364c15302b2 0x2b440ab80370072)) (q (w 0x1b2e09e80d682af 0x1b3e43b800110e9 0x1904369c5fb11bd 0xaea36ac8d311c2) (w 0x190446946d983c6 0x11630080448db7 0x123624685251241 0x412313c5970c4d))))) (q (q (q (q (w 0x141451a410585be 0x1bb62d289b68dbf 0x1bde33b85f317e1 0x4e41588b270971) (w 0xf041fa42b18982 0x39460b43c19626 0x1bee24584988df3 0x1b9a37bc0ef0ded)) (q (w 0xf4e16f86e107a6 0x2a0237ec6e31681 0x1945fb46ff8282 0x1c0e0e181a88e03) (w 0x19622b4c1130ad1 0x1bf4499470581ba 0x3bc2a5470b890e 0x15c619b85708a97))) (q (q (w 0x37606e81fb08f1 0x423cc4f9123d 0x24a44ba84968e1f 0x17fc470471192ee) (w 0xdb62f3836c8e27 0x9b4141828d1709 0x1c5616382228507 0xf5e10c83c307ad)) (q (w 0x5ca38bc283041d 0x98416b838f0512 0xa0c1c0471983be 0x1cb641d89868e53) (w 0x4f445e47339106 0x1d2e26081668e6f 0xbea3a8c543155d 0x1a023a9c0e7066e)))) (q (q (q (w 0x115419c47578656 0x115630489048673 0x1d421dcc6090771 0xb6412b475183f6) (w 0x1d6e07b80d68eb3 0x7da3afc531106d 0x171c31c476f8bf6 0xa4415a81248ee3)) (q (w 0xad619085eb0bd2 0x294a3bbc2dd1825 0x130c4b9477d8a3a 0x21a432089888f07) (w 0x17640c4478b90da 0x88a0c4c2230692 0x76c3c6c2410592 0x1c5413e478f82fa))) (q (q (w 0x1e2c4314225844a 0x170624085c08e2b 0x128422084090771 0x102626287448773) (w 0x29a21cdc39b0825 0x5cc30b444185ba 0x7c60f88b610b8a 0x2e241c284571669)) (q (w 0xe417444579252 0xc42174c3f507fa 0xb7406344a1827a 0x183438a40c783ce) (w 0x185c1d988688c2f 0x185e58483f88767 0x27ca059c2b30165 0x19bc07985358a6a)))))) (q (q (q (q (q (w 0x1c563b189770ed2 0xe6a382c0eb0e09 0xe6e26289d307aa 0x11423a2c13312ad) (w 0xa14155444f889e 0x101459042858642 0x16b2155cb690972 0x20c5b644058abe)) (q (w 0x24038852a88a3 0x133c26386010406 0x741d842038b2e 0x42c088865c8a57) (w 0x126421b82d08217 0x190441b41118936 0x190c320888e8b5b 0x1e5632088f68f17))) (q (q (w 0x1e5e3fa80010fed 0x2e5203fc4cb00fd 0xd0418244cb81ce 0x17ec06043418606) (w 0xa06140843e8183 0x2621b6c64906d9 0x78407e409984de 0x6061b8818081fb)) (q (w 0x11420f0c59d0b81 0x16142e9443f8b4a 0xa1614282b488a3 0xe5209ac135171d) (w 0x9b413342b585be 0xe561d2871084cf 0xf5a2cec57f0ea1 0x15fc33443d78b0a)))) (q (q (q (w 0x174e07486de8b83 0x21f20abc57b02ad 0x8262d885af0412 0x15ee40080ef10d5) (w 0x5fe111817f0645 0xe761ce8b250ecd 0x10722d8caab0491 0x125c0b880a50142)) (q (w 0x1aac4bb81ab035e 0x38c3a687471186 0x49c52984a90a12 0x79c3ee81b906ce) (w 0x23e4282848711e6 0x14b40f188150002 0x253a050c149062e 0x4dc00a40a5866e))) (q (q (w 0xc4c18140e3825e 0x6455741ab862a 0x278412583d3003a 0x150c16f82190d82) (w 0x86419c401983f6 0x2d04254850109e6 0x24d424c8461060a 0x1a3c34689771272)) (q (w 0x3bc16f811b090e 0x2d0419c84a8835f 0x3b40aa43138236 0xb5c1ab40ed80b6) (w 0xce62ff88de862b 0x28040a3813f06a5 0x162c5f5413f8016 0x2f6407582b4828f))))) (q (q (q (q (w 0x1e0436286ef1342 0xd5e18283538de6 0x121c5d489450e01 0x121c51284508cd3) (w 0x1494294841c88a3 0x1d0c2fa86708a4b 0x3bc0fd86f70cee 0x25dc4948a4e8a53)) (q (w 0x16862d089a88ce3 0x1b7e08481151859 0x23aa37bc51d123d 0x15f449388cd0f06) (w 0x8b41a383de8e03 0x200452a88ea8e23 0x4242848783133a 0x242c2be8701119a))) (q (q (w 0x240c2ff88df0e22 0x15e42fe861105b2 0x1d645ee87168e03 0xa0c5c5471785b2) (w 0x19d40dc836b02a2 0x13ec34a881f0576 0x14743808a530e9a 0x237c2bd88f9123e)) (q (w 0x130c47586df0bfe 0x15f446685091002 0x1c4438b89031216 0x17f430082d90c22) (w 0x191448d47018af2 0x2f423a8c91f11f2 0xc9412647598b16 0x249c578803d0372)))) (q (q (q (w 0x15ec2fe89030dbe 0x1424400860110d6 0x12d444c8759119a 0x147442b87511102) (w 0x2f6201ec8f9123e 0x46c16f89270dc6 0x1804400886b0af6 0x23e448f851d0a12)) (q (w 0x215c2c588cd007a 0xf63a88bd10ea2 0x19bc0aa823f125d 0x249c4f6874d0d2a) (w 0xb7c243811b01de 0xf4e1d783d2847f 0x2eac125801d0221 0x1ba449c86c5136a))) (q (q (w 0x26a417b86e10dce 0x121c16f819f0432 0x121c37b89ec8223 0x1d42371c21911f2) (w 0x22623acc8570b6a 0x7640b042b98572 0x13c37181091516 0x92c40080d9103e)) (q (w 0x1b1449782f713e6 0x1bbc37989a112ee 0x215c10c82ff007a 0x121c47c886b05be) (w 0xcb406846e38eb2 0x244c19282411132 0x1b14184824a865b 0x76419689e10dce))))))))) (q (q (q (q (q (q (q (q (w 0x3cc07a881f0cc2 0x2972184c8b701b2 0xcb61d383a108ce 0x92c088801d0569) (w 0x1b9c4e186c5065a 0xc244d482f70dc2 0x42408d8a8b1002 0x244c3718bf5060a)) (q (w 0x86417f803d116e 0x21ac16f819f10ae 0x67e3ac848711f2 0x3941eb80db0221) (w 0x1d640cf81211756 0xb7c01e88570432 0x1bdc285411190d6 0x39417b86e1126a))) (q (q (w 0x23e2072c2df11f2 0x29e44ff41218dee 0xbdc370819f926a 0x4843a8858f05be) (w 0x163c0cf432d9216 0x22620cfc1210ea2 0xbcc19282210482 0x2a2c0ec819f0dc2)) (q (w 0x84416f82ff1226 0x88441f8898833f 0xc0c1798355064a 0x249c3a686c70cde) (w 0x3d440f8661033e 0x84c196857b01e6 0x22dc4898211042e 0x242c072812105be)))) (q (q (q (w 0x90415c419f90d6 0x1b141798249064a 0x76437786f31342 0xc2440f86610602) (w 0x22dc48980f301ea 0x133c20941d985be 0x92c02783eb119a 0x2c449a86c513fe)) (q (w 0xcb41cf86e10dce 0x2a2c0ec89a905ee 0x3940cf89ed0212 0x1d442c782ff007a) (w 0x200416f84870cbe 0x4444858121047e 0x16d447c885710d6 0x18344a988570ea2))) (q (q (w 0x2e5c13e40b18ea2 0x3cc3f185f503ce 0x262c2da854513f2 0x1cfc337872114e2) (w 0x207c27d8a0f0e86 0x142436c88cd14ce 0xf442b88f9090e 0x2c444085fd1206)) (q (w 0x2a9201ec8990ea2 0xc9427d849903f6 0x93440f82e710d6 0x17f448182bb048a) (w 0x20d428f894681cb 0x268449a81db17b2 0x13ec347868d103e 0x3bc36f89f702a6))))) (q (q (q (q (w 0x6e440085fd1206 0x220444c803d01ca 0x23e43a888570162 0x12d43a8898b090e) (w 0x2c60778be0807b 0x1c743a38bd508ad 0x12b4490857d09e2 0x299c48585430bc6)) (q (w 0x22dc2fe80451206 0xf447c84870946 0xa022c8cd0ea2 0x1502001c03d1226) (w 0x24d43b18a3907da 0x39628e873912ee 0xfa41f789651471 0x147424380e5092e))) (q (q (w 0x13c24a83f681cb 0x175c0f9854d05f2 0x7541928321058a 0x226416c89cb0722) (w 0x19bc27d881f0c92 0x4463a487210e9a 0x2c3c10881290081 0x107c24d843f013e)) (q (w 0xfcc1f78bc90686 0x244c088846b08da 0x13c42d28487116e 0xb7c00180e509ee) (w 0x233428e80451102 0x20043a8803d0a12 0x1d1c4bb874911f2 0xefc1f48bca8083)))) (q (q (q (w 0x1d1c4bb8041078a 0x13c424388b71226 0x233400180e509ee 0x23e440087510a12) (w 0x1d3c0bc875a8083 0x24442fe8203045e 0x24840848a8b1216 0x13ec40f8041124e)) (q (w 0x1474022800301ca 0x169430888f9090e 0x1d4401e8509119a 0x28ea020c91f1002) (w 0x39427d881f03c6 0xc3ea88f9119a 0xf43a88041123e 0x16943a840039002))) (q (q (w 0x1c6412f4041807a 0x1f8c04182d70082 0x6fc0e68899106a 0xf44008003039e) (w 0x2f41a2404591f2 0x71421f87e2813f 0x27c0ea88350bae 0x23e425a889905b2)) (q (w 0x6e43a8803d1002 0xe022881f0006 0x172c0a8804f0ba9 0x19d453f81b906d6) (w 0x207c34a87810576 0x249c27d874d0e92 0x240c38088f914a6 0xbac38b82110dbe)))))) (q (q (q (q (q (w 0xb641a3890b0bfa 0x3bc020861109a6 0x1d4401e84b51132 0xc0a484930946) (w 0x1f8a022c8f90dee 0x27b40e8821105b6 0xb7c08d812117a6 0x184426980451102)) (q (w 0xc0a480ef0082 0x23e424384930946 0x1d42001c03d0ea2 0xe001803d9316) (w 0x1064f0851b130d 0x1264244848b0839 0x2af44714045893e 0xc3204fc52910c2))) (q (q (w 0x120c03740bd845a 0xecc436406f85ba 0x44602e83fc81cb 0x27202ac11700a9) (w 0xb1c3f880c5088e 0x19ac2d8409d84da 0x2d0a062c2130d8e 0x3cc5bd412181e6)) (q (w 0x5e630380e48253 0x23420cfc53311c5 0x13ec46f409f813e 0x7663208904839f) (w 0x233a109c13707b9 0x1e340be42218a12 0x432080028483 0x233432088c2848b)))) (q (q (q (w 0x88628485fb0442 0x926475800311bd 0x1804072424d8c82 0x2f641e9859c84fb) (w 0x17c55042b985be 0xb1e16b825e858b 0x275437682ad0675 0xe441908285081a)) (q (w 0x168c16c8973071e 0x23b40e88a228603 0x1f6c41588d110ee 0x23840e1854a8613) (w 0x14fc408430d906e 0x9241a686cf0002 0x2ecc184830d0c82 0xc36192836b02e6))) (q (q (w 0x28ac476845f11c1 0x1502196c3550342 0x234440984f90e2a 0x152c0828a2a8677) (w 0x2042082c35501de 0xcec08288290ad6 0x93419687d11766 0xc341a4834b0492)) (q (w 0xc94142846b0906 0x2c642d1838f0722 0x2c2082c6890986 0x2c641288750386) (w 0x20a43ec85691091 0x1a3437a8775124e 0x2ecc0588b4d17ce 0xdbc1b883090a0e))))) (q (q (q (q (w 0x1ac5c940b186aa 0x3bc4768ae710b2 0xcfc124864111c2 0xa9416e80b10716) (w 0x130c58c8301020a 0x404305406b8d12 0x1df418284a90706 0x2d0c08d8be7066a)) (q (w 0x1b1c24384f905be 0x24d43a1866f0d2a 0x2c60778b930e72 0x922080c21906ad) (w 0x41646886410bce 0xb12126c6411215 0x16ac13b850f165a 0x1b041a980190496))) (q (q (w 0x7ec2bf801f1666 0x2fd213bc21905be 0x2c42162c2df06a6 0x268449c8933066a) (w 0x122c1d7868f0d1a 0x22940d4836306be 0x70c0898a7713ee 0xc2627c80ef05be)) (q (w 0x2eb2035c06b04f9 0x2874265430d8bf6 0x1ac186432d814a 0x1e5c13f824880d7) (w 0x256c344430d8986 0x1fca19dc7f30c1a 0xcec249830d0d12 0x1ae110806b0fe6)))) (q (q (q (w 0x18343f9895d0d11 0xcee03588fa861b 0x121c40a86370ea5 0x21340fd88e30576) (w 0x23e447784c311a6 0x17ec2fe86111632 0x21e41a1c3010b46 0x9f40358221061a)) (q (w 0x9dc5ba88f0868b 0x21341bf85fd11de 0xc141a9806886af 0x46c42682df0432) (w 0xef437e8bd886a7 0x23bc11b80ef090e 0x17fc2fe83d911a6 0xd5c471835311e2))) (q (q (w 0x8de42682df0b46 0x1abc00a80c90cb1 0xb74241806f00f6 0x55402f87dd03ae) (w 0x2054076889d1832 0x20b447c8571035e 0x1640778001090e 0x132447188d30236)) (q (w 0x23cc42682370986 0xd0c1db834505be 0x1ac186837f0602 0x230c19d822104fa) (w 0x2dfc461406b80d6 0x1ee156823a80df 0x1be03785fb1199 0x212c42180b11091))))))) (q (q (q (q (q (q (w 0x77c3e940c9909a 0x27dc34a85070b1a 0x13e45c984870e86 0x6e41bf80ef0162) (w 0x6bc296888281db 0x1a3c282820901fe 0x121c578815313ee 0x56c17581b901de)) (q (w 0x41447041af91a6 0x3b603581af01da 0x23b4082c64111c5 0x17ec12480ed035f) (w 0x322076c06f170e 0x3b442b8b8706fe 0x149a064c06f0bf6 0x212c077848701be))) (q (q (w 0x16b206fc849109a 0x149c0848115133a 0x4242e940ed890e 0x6e441680ff133a) (w 0x2f641cc8946846f 0x1a3c34689a1126a 0x23bc11b811502a6 0x6bc07781b901da)) (q (w 0x130c12480df0cfe 0x168c0dc80c90c22 0x17f4035806f0bf6 0x234a064c06f1632) (w 0x6e4471815b0ba6 0x76c41540df8c82 0x21dc46888131446 0x288c07f40ed8372)))) (q (q (q (w 0x1b6c0dc837f0162 0x56c320887882b7 0x1bb206fc0df01da 0x1d341418695029e) (w 0x14b433a892706d6 0x190407f8815022a 0xbac38b81b901de 0x168c2ed86db0bfa)) (q (w 0x1792076c783020a 0x16ca082c5eb06b2 0x120420685df0baa 0xc541ba81e8829f) (w 0x16cc14882830712 0x53c2f4828b0842 0x25cc0768185020a 0xbac16c82670c42))) (q (q (w 0x37c1a385a30bfa 0x25cc3c185db05b2 0x3b62fd824881bf 0x176c035822101be) (w 0x37e03780c90f06 0x28ac027811502a1 0xa4414183890dda 0x17a414584210b66)) (q (w 0x99c3888105029e 0x1a5444e88830bfa 0x23ec0778b930e86 0xb6417588ed11c2) (w 0x168c2fd824912e6 0x32406f87830bb6 0x1ae03581b900de 0x1fdc3cb827f0005))))) (q (q (q (q (w 0x1a243fa84c312ba 0x1ac3f9860d1632 0x402035c27d0442 0xd44339406f85be) (w 0xd944c085cf043a 0x6ac14e845a8193 0xb206fc3050606 0x1242016c59107aa)) (q (w 0x3bc1ff410181ce 0xa942e381b4829f 0x10841b7836b06e6 0x336066827282b7) (w 0x6ae46786451185 0x6d627c84ff1021 0x25604a86451771 0x12043b8859102b5))) (q (q (w 0x394303809482b7 0xbac1298be8846f 0x13143368a6084a7 0x234c47181fb04a6) (w 0x179c42682ed11de 0x9fe2f3819e84a7 0xa2e4eb85030812 0x23840fd814f0c1d)) (q (w 0x2b6442c84d11006 0x180c129828b0c8a 0xdbc152836b02b6 0x181411b84ef0356) (w 0x56e1b585c50c5e 0x2f411684010ae9 0x56c2d3849d020a 0x6ac1b582a50b8a)))) (q (q (q (w 0xdcc139837306de 0x2f44cb81b6817b 0x6de2f388e282b7 0x94e187813904fd) (w 0xf5431785e10add 0x6c40f48145032a 0xc3c19180d5046a 0xa9c1c482dd054a)) (q (w 0x2f40ad82530b22 0x191440140d58356 0x261455341458ff2 0x39c2aa88190872) (w 0xbec2fa82e301de 0x19ac0fd8b770e82 0x1e9449487ad0cde 0x55c27084d882b7))) (q (q (w 0x201c2a181cb01ce 0x56c429884710a2 0x1a5433789291386 0x183c3d687a50f46) (w 0x21340ad860e82af 0xc942188ad902ae 0x55e1398295069a 0x8cc2b983d504fd)) (q (w 0x9cc0ab85910bb2 0x55c129814482af 0x8dc06a80bd0356 0x10ac23f40bd8c06) (w 0x7a430289c10276 0xb6c5ee807503c2 0x15341e482670a7a 0x169c0988297044e)))))) (q (q (q (q (q (w 0x9cc19f82c9017a 0xbac0d580d5069a 0x279c24f40bd846e 0x4c6320889881ab) (w 0x1ab209dc00111c5 0x564454868f09de 0x222c2948888828b 0x13e460a41579122)) (q (w 0x1ba44da86e714e2 0x6ae294890282b7 0x16820d8cabd01c9 0x1b720f0c6770be6) (w 0x20544718233890e 0x14a43fc86d9098e 0x17ec47c85ff11a6 0x23e211aca5f00d6))) (q (q (w 0x99e32182538bf6 0xa46447828b91f6 0x17f44778879046a 0x297c16c8710846b) (w 0x8d4426828b111e 0x8d613e88790b1e 0x200a0abc1570fd9 0x216448288cf0a52)) (q (w 0x220c3208234852f 0xa942fd8880854b 0x189c09f820e854b 0x12c1ea8403059e) (w 0x15d438883df1392 0x17f411686110406 0x12e2c782a50c02 0x2cdc1f2806b1409)))) (q (q (q (w 0x17ec2ff8249046a 0x8cc42c413f8b1e 0x1904482861d11da 0x52436a8a0500d6) (w 0x180407285fd027e 0x17fc12482350096 0x190414b413f8bf6 0x184426184c7140e)) (q (w 0x180407282350bfa 0x4fc2ff804b0b1e 0x163c26186108467 0xabc4004235827e) (w 0x237c11a88cd0a52 0x4fc119890310ae 0x3942fe85ff0bf6 0x12e025858f0c02))) (q (q (w 0xe942c581fb03c1 0x2c632780b0827f 0x200c0f0c0010006 0x133c47d827d0467) (w 0x73459d42358096 0x20c3aa87e501ae 0x1bb40ae807d02be 0x10b419b82f903e6)) (q (w 0x39416c81d51042 0x1d0c33786a51406 0x2414114822f141e 0xc24385fd0406) (w 0x23ec38782df0002 0x12c11a88cf01ca 0x124c11a860109a6 0x15c441040d791da))))) (q (q (q (q (w 0x35e06b863a82bb 0x394476823311f5 0x32a0afc04b0c02 0x73602582df17b2) (w 0x23ec0008b930005 0x23b40e686e9136a 0x35c42c860101ca 0x86c06286cc839b)) (q (w 0x283c0ad861f0e86 0x32c16f858b03f6 0x73416f82a90df2 0xbfc38788cf076e) (w 0x35c42c860101ca 0x23b40008003090e 0x297a06bc04b122e 0x23ec0af80d7099e))) (q (q (w 0x56e2638a5e81af 0x8f406b8547052e 0x28541c8415f8196 0xbd40f9832504be) (w 0x1d0c34a866f125e 0x131c40180ef167e 0x17f452f84f9120a 0x35c2fd82d9123e)) (q (w 0x7362cb804b05be 0x73444d864f1431 0x23ec467815f10b2 0x35c3c1815f84fa) (w 0x57c02582ff16ea 0xb0c12b40d781ae 0x35c389415f8452 0x7361b688fa81af)))) (q (q (q (w 0x105201cc0390625 0x4620985730022 0x35a10dc64301ad 0x17ec46f82338c82) (w 0x92211ac5ff11a6 0x8d424985fb0466 0x21cc2a482f8852f 0x1ce4027866f0f32)) (q (w 0x3cc544825f0e86 0x49440a82890a0a 0xc84192818908d6 0x23bc16f8229050a) (w 0x39410189cb0722 0x180452f82d90bfa 0x121c2cb85fb0142 0x8d403586130096))) (q (q (w 0x17ec12480d70ff2 0xa5c47182350926 0x62410d888e8313 0x124c076823304a6) (w 0x8cc3fc4189846a 0xabc101c5fb1002 0x1fe20c4c5970312 0x20b210dca5f098e)) (q (w 0x28402c88150482 0x180407280d70dba 0x1fe4243884d0096 0x257410d88e30312) (w 0x16652f80690c1a 0x164050c5ff11a5 0x4ee09d88d280b3 0x223a02cc05904a5)))))))) (q (q (q (q (q (q (w 0x94c06b80590c86 0xedc19a875680b3 0xe5438f418985fe 0x4cc54c421b8a8a) (w 0x297c26686d2846b 0x90424980ec8483 0x8cc02c40ed82b6 0x4202cc20301da)) (q (w 0x2392008c0430092 0x192406b4043813e 0x92426188cc8093 0x132425f88c0813f) (w 0x22fc26188d081db 0x132446640ed81da 0x1ac446409f813e 0x80e294884c82b7))) (q (q (w 0x90637a869302a9 0x230a129c62517b1 0x3042101c8ef0406 0x5545ec829d006e) (w 0x1b1c34a866f1292 0x28cc19a832b0e9a 0x3bc243870b0956 0x23cc47788d30236)) (q (w 0x56a144c2df11c6 0xc4a0adc8e30c9e 0x23cc4d48499086e 0x2c4243846109be) (w 0x24e407782df047e 0x1ba44da86e1126a 0x12c2af815b125e 0x217404f84c300b2)))) (q (q (q (w 0x9f40fd83e50bf6 0x15542dc852a847f 0xc1438682430aae 0x16c49c8a710caa) (w 0x94c37086e700a6 0xb7c17f83b717b2 0x13f458f429783f6 0xaa60358958854b)) (q (w 0xec42ac85bb01a2 0x19540c4870d054a 0x2f9c23083050cc2 0x19bc49c8a710f7e) (w 0xedc30686e10dce 0x234c0fd82df05fe 0x3ac2f784c911b2 0x46c2f9848f052e))) (q (q (w 0x17ec04f823f01da 0x9f402583e510ba 0xcc415440d180b2 0xb7c30680d105e6) (w 0x9f40fd85fb013e 0x12c1f2885d047e 0xa5e28e80d681a3 0x234c13e82df13da)) (q (w 0x8fc076811b0992 0x12c02c83e510ba 0xc1c25442a581a2 0x14bc37089350956) (w 0x94a0c4c2170312 0xaa202dc0eb00b6 0x16c0c480dd03a6 0x236408d80d1054a))))) (q (q (q (q (w 0x183411f80ed11a6 0x16402582df0abe 0x17ec42e809f0992 0x111202dc27d07ca) (w 0x16408d82110b2a 0xcac60840d18096 0x1c1417b8b4303fe 0x2f9c1a0829d0d76)) (q (w 0x3443a686c70cde 0xb7c17f83b70abe 0xf942fd885d013e 0x16408d805b04fa) (w 0x8cc144405b8096 0x130c26480590abe 0xf942fd885d013e 0x376025854704fa))) (q (q (w 0x34402d82090e8d 0x12c17f80dd007e 0x56a02dc27d05d6 0x17ec42e809f0986) (w 0x140401c40d187ca 0x126426f820902aa 0x46c17582ff01de 0xa5c469403992ee)) (q (w 0x1bd434987750072 0x16c18289ed0dde 0x157c068811b01ba 0x164025827d05be) (w 0x17ec42e809f0992 0x190c154403987ca 0xe4068848701ae 0x17ec42e809f0c1a)))) (q (q (q (w 0x8cc469403987ca 0x17ec42e809f0992 0x2c4034405b87ca 0x27c02c804b00b6) (w 0x9f41f285fb10ba 0x222201cc0d10072 0x193c140806100d6 0x1a6433d831d0c5a)) (q (w 0x45c00b80070caa 0x27440c78113021a 0x1a8c3df815902a6 0x13fc374866f0d26) (w 0xbfc1db80a5066e 0x39c01c804b05be 0x16e02c81cb04fa 0x2ac2a0851901ad))) (q (q (w 0x127c02e83f10742 0x26d43b2815902a6 0x12c17f83b70d26 0x244c01c88cd00b2) (w 0x165c163409f8bf6 0x19403088570fc6 0xe44668059009e 0x68c45640b18bf6)) (q (w 0x24bc44c81f30162 0x13ec04f86e916ba 0xb7c0e5805b11be 0x39c01c85fb0096) (w 0x80a02dc27d00b2 0xc644f481ed047a 0xa040c8817704ca 0x196433e86970d76)))))) (q (q (q (q (q (w 0x12c42fe86eb0156 0x15c424f85ef0912 0x43408b88d30a0a 0x157c19681550226) (w 0x39c01c82ff076e 0x1a4c3708939066e 0x29437489b50d46 0xb7c2fd805b11f2)) (q (w 0x27e02c804b04fa 0xc6402f86bf13d1 0x1a5c0bb828104ca 0x2ac0c781930cfa) (w 0xedc0898117029a 0x24e419b80e705fe 0x29437486a30dc2 0x194035405f85be))) (q (q (w 0x27f401b829d0d7e 0x17c0e483051292 0x122c00e84b10bfa 0x15c424f85ef0912) (w 0xbfc1db855f0a0a 0x1b8449c80e70072 0x29437489b50d26 0x164025827d05be)) (q (w 0x16c47c809f11a6 0x226201bc5ff0bf6 0x20d2024c5fb0092 0x12406b8a270f1e) (w 0x1642fd88df0096 0x17ec40f85ff04fa 0x57a024c0370466 0x9b411482c309b6)))) (q (q (q (w 0x16401c820280b7 0xb5c582403984fa 0x70451180d680bf 0xb34416805f0fba) (w 0x165c02d88150446 0x9f402582eb0072 0xe605085fd00b2 0x17ec47c878b01ad)) (q (w 0xde01b80490072 0xe631e85cb0add 0xa024c5fb1131 0x215a025c0010cb6) (w 0x216442686410bf6 0xebc1008aae80b3 0x17e1e8823480b7 0xe2a04fc5910aed))) (q (q (w 0x2882052c38f09ce 0x19bc2fa85f30a9e 0x3bc3d289770f5a 0x34607786c88163) (w 0x215206bc14b1099 0x83202cc0d700b2 0xbac10740d785d6 0x3964a980e481bb)) (q (w 0x3a076c2eb04e1 0xbac173400f85d6 0x34e17580d28297 0x1c9a0a6c2eb0af5) (w 0x2ca0aac3af138e 0x3c59540b38366 0x57e0fa82fa82b7 0xb7c182850f1229))))) (q (q (q (w 0x12642f985648313 0x68e12083048323 0x7d44f483610311 0x3ec211418983f2) (w 0x1ae443c40fb8206 0x23e2081c8e3105a 0xa081c1030bce 0xd9408140018002)) (q (w 0x2472001c35506d2 0x2cfc3b741038d66 0x150448d876312ee 0x1904153891a8367) (w 0x6ca0e4c8f7123a 0x3cc0dc85230c82 0x78c40e891d09f6 0x23dc0f387e108ee))) (w 0x1b38392 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,572025328839942191),(2,16912425056),(3,1805979735667294212),(6,119860593524832),(7,954848892909838389),(8,574474001738252496559116836999),(9,487301963811353673864738312059618219671556),(10,80273342496864),(12,314468205850280745918492221481),(15,3984960646211910934569),(18,127007486189744),(22,8523368657784785150085),(27,2040039),(28,945856316234855723122272485438),(30,16912449588),(32,6247244621162348395399592877989894),(33,68916667879307815548166169),(34,841831266642862133021270769670),(35,7969961814377993674887),(36,136902083575872),(37,1531271707766267924),(38,118761685573767),(42,10330505474288394600455),(44,1376296),(45,257522057164249040121491521541),(47,7969961827575354613913),(51,16643981377),(52,16710926432),(53,16711688264),(55,31133566345106709893292054),(61,1035932929870848134),(63,959377231817392261),(74,2064505),(75,983009019136208714960300400665),(76,7121222419309793493125),(77,4219219100147671792618166002262152),(78,3914977999496187675971710406951044),(79,1071983719337238694),(80,16710893652),(81,389300641935232441916208542080267184160785),(82,139101174481056),(84,6247705145133938837241673724141572),(85,14647012062339038109700),(86,7674633752569565028492),(87,1040449725315408017),(88,13909299949570896601113),(89,927846536733384838),(92,13134568225872583925796),(93,107),(94,1139516820878729288),(95,38386973855493776128655380),(96,16980295800),(97,99135754568056224505602065),(98,130870057143776410199203876),(99,7674714813513627435144),(100,8620910540316525224013882622099503),(101,16711139428),(102,626460531142316860569103245448),(104,56497869158019043824780075128464867353),(105,5756068781163868618805),(106,1481734860644581396),(107,1026913085091250229),(109,93997782959226897801060393),(110,1026915284114505781),(111,51510100117918976274520047852777078806),(113,968358042658701408),(114,8322482228),(118,1135011021691519029),(120,93997782959210404992327709),(124,968391028141875336),(125,544758907139062834766384636038),(126,8117414155484079988869),(127,869283245211238428),(128,1032474637598514404287347662873),(129,136347495702615),(130,8707908164361785835694),(131,15503843529),(133,14647012049144898576388),(136,99135754491495030840303621),(143,9150287688079015387221),(144,11363577188362450542621),(146,12483674284),(148,11363757346091440709661),(149,58336611337101117405700117),(150,212945636025492529259076435972),(152,1135012667737251904),(154,7969961814378463568007),(157,139102583947360),(159,3726625148993387438100),(161,8191327264457543311495),(162,42040648717225507679179721829435736072),(163,89464237222577361335427080),(165,702645110458195989),(166,9297843628468399939605),(167,13909259409475521249305),(170,102770058316503180099354629),(171,564564738362135384879714967593),(173,65289816399338940839026741),(174,47152756107473800789401650),(175,11363464594522804396052),(181,129757942767783),(185,106115691282591),(186,257522661737839316826474324009),(188,2072628),(189,7121298999745919049885),(190,106114684543133),(191,8080543201829485658269),(192,1139516821147476115),(193,1004404982089474194),(196,51510160965148391471071185977613787161),(200,7261944470583309496451026114625556),(207,14362288214),(209,16624574865259053319356424),(210,102770058275970783923052564),(212,10330559516384881221654),(213,623990693146725068796143673369),(214,86441664302022468498087962),(215,14362320982),(216,794676),(217,5030515481874779913459558674505759),(218,954848891298914397),(219,16980295776),(221,1035953267077488745),(230,8456429633),(231,9298113844446847803421),(234,869291496783978649),(236,125352714993761),(240,3579060210200169848857),(245,28318010464902690997973752619012672195767316824068),(247,8322285620),(248,9335043399329604952221),(251,139104864895076),(254,314467903544966805623409025044),(258,8120959041),(261,32039670540121858879045636),(265,1040450275608043655),(269,17282012708762051217952512947041632273),(271,1139520665344221289),(272,16711360584),(274,869295344135151761),(280,76471679385118692879810695),(282,7969961827575153287321),(283,991284),(290,69825498636373),(292,138552828133500),(294,1135033558458220641),(295,732891939054826197901163962393),(301,18135842811238431282331656),(304,106115489849489),(307,136897721270337),(308,1035953272043544681),(309,307041168638452088749129302044),(313,139101174472878),(315,314467903544872230031234244633),(317,901327947572963502295234478148),(318,2039860),(319,16980295801),(321,127558785278117),(322,127557309030589),(323,1531274456545517588),(325,16710893633),(328,16711680096),(333,119688342168844044039979074),(335,76473118285205137123434641),(337,13134550211474074664996),(339,139101174423712),(341,8597218685024631701641),(344,69521167687169556727668870),(346,886454532439467932373360123908),(347,13134545706772720951337),(348,31133566480215799031472148),(349,106115154313373),(350,127558852468911),(351,16979361888),(352,8412584547317232926736),(354,31133566376633007601950745),(357,4575283464424686755886),(360,30225949719762040749342724),(362,1139538263033618577),(368,1387141674538803220),(370,16979574884),(372,6653437518339196800118881595760708),(375,8412399899736201928725),(376,1866130252360779871084523250941964),(382,107598198429891477224464425),(388,170158797820751664250648349056632969486361),(395,869283245211238424),(397,127555160875089),(398,1270082716897075218),(399,1032478867289171909012273487901),(403,9335169515514951745656),(412,138555176222804),(414,702645113209921557),(423,11363433064927097757716),(429,1139516821348941998),(437,106115691372716),(438,6510272577),(444,869298094457880748),(445,257515709381291294091886362632),(446,105015575683230),(448,106115154411670),(450,107598382910852910686052425),(451,869299194304913553),(458,126034354072506568654004260),(459,13208364209366677250121),(461,574474001627504458328219648134),(462,65289927048272686871511094),(470,626434233611070915574023757865),(475,1491011),(476,66498890031626076663390340),(477,1026937276964839556),(480,886464203882927368394676707396),(486,702630816807034901),(487,1648378493358686254),(491,31133049917338539434254358),(496,1035941177416278150),(497,3800421132487614603289),(509,255046176679795866753950859272),(514,59485508650031222213458178638443257922),(527,15053020595190753755202),(529,112709740839044),(530,113809252466820),(532,1400637077976170516),(533,120406322233476),(543,1121489227089125521),(544,869299194304897169),(551,108211478896886720404004943),(552,255041945365640247503338283028),(554,14295220324),(556,1035953266741813344),(558,250085952787434856848778534932),(562,548888),(564,684599925623136277),(570,1032518465439133596883513319444),(572,1134976381840236629),(573,1513259508011958288),(578,89464237222577360865640473),(582,12618144960200965808201),(592,118209782268051),(594,16912228417),(595,138552693219412),(618,14905446626656480772125),(622,12986944727088527310875),(626,1040450275608436886),(630,1139531116677685405),(634,106389051217826614903824401),(641,1004424227167240348),(647,11437553313092724973609),(648,9335169515514481582200),(652,119688342092277903713206338),(658,2576128491667288976621953020477446),(660,3726625148993387438105),(663,11363649245956488470569),(666,841892317581220102634742194196),(667,122610379243678),(668,1139516820409344160),(669,11363649242107862032389),(688,1139516820879040665),(689,119688268305299409180672066),(694,16644571233),(696,4612068869479248314397),(704,1035937873914699881),(705,139101174235295),(710,10330613552982870097937),(724,4685864854622742921247),(729,1135037413527748780),(734,1639378441399271468),(736,1072164276793168497290850508841),(740,103064911087296948547690516),(747,106114617499808),(750,109413689081988),(753,31133566520768538924982345),(755,2072663),(758,51177427936563469212387985891740778502),(760,4464580474287509905446),(764,8486502191785355886792),(778,16913465464),(779,812155769086766438446113415176),(780,12885893216),(782,869264000939163672),(788,1693478817639678073),(796,1062977069167222960),(806,139101174227097),(810,1751936540138848260),(811,314470321470415540720478142508),(814,1787965337157812228),(816,1823994134176776196),(817,1842008532686258180),(818,2150158270771006118234128973406212),(819,14093884489946221928510),(820,255041945365640239257001074710),(821,3547433),(822,1040449724912951449),(823,3547445),(824,126034354072502719557697556),(828,4464580457792821952520),(831,14228103252),(832,2150098843603716459575852614696964),(833,36573843213825437893599252),(834,36573843096727998553006088),(835,125732343802867218601263118),(837,139102986444973),(842,3547417),(845,2190757759251544510709586683265044),(847,3416349),(849,3514653),(850,3547421),(851,3383583),(852,232751467765222564116929134614),(853,3547423),(859,13023815693936053395461),(862,56497869158021764166160151371535556628),(864,89767428043307229095829545),(866,3481897),(867,3547447),(869,968374535534575763),(870,1783483730447679532),(871,1139528367697477686),(872,1819512527466643500),(874,16711843924),(875,93091900287288364071419924),(876,106115154288793),(882,3449141),(888,3449143),(892,14647097636781151133702),(893,1531274456545263635),(895,968380035039019167),(897,84628386424209449347653654),(899,311992928795602618697247981598),(900,1026900988382969956),(905,16711139412),(906,13023838211936069525533),(912,3481929),(913,3514697),(916,8560325184230681518230),(917,12544348967910376710169),(918,4464580470439084851220),(919,954843394345042004),(920,864771401797632064),(921,55010773916964935329677332),(923,968374535333118078),(925,31133566403654604560826376),(926,3449173),(930,7969961819875954598024),(933,7933059302538444177544),(935,1134987379439861884),(938,80273342496894),(942,108202698242201285109817351),(943,1004423127856300062),(949,1035908187637710950),(950,684627416702812184),(955,869295344135168145),(965,12885942397),(967,12953313437),(969,1117012568181407864),(970,136347965694072),(985,1026930674659663941),(986,1026930674659958889),(992,3383679),(1000,711654512695975969),(1016,7047444454062500708488),(1080,586853704731496090487578239174),(1091,136347831435361),(1104,102762421323924269040902169),(1108,27808430103891370167140360),(1110,3579051193653321211912),(1114,1116972980930379896),(1116,2150190453584401461496005454520324),(1168,12618036868861838114889),(1169,12618036870511105556559),(1172,3416421),(1173,28412966809682178847457288),(1174,31133418915280303409061913),(1175,11363577185613537116185),(1177,11363577188362450542617),(1178,3383639),(1180,3383607),(1182,18740379584583234373206036),(1183,25691961310803128658108438),(1188,1396149973036736534),(1190,1531274456680013844),(1200,2531613),(1205,977365238222078024),(1208,2287643992259098345492),(1210,107598235323379625314820132),(1211,3416405),(1213,1866192158128120523177374324523020),(1219,1387138925356941332),(1222,139103590645948),(1223,139104864895060),(1224,16979525716),(1228,968384434159108228),(1232,3416373),(1233,139101979771037),(1234,2793781),(1237,977365239832690760),(1239,257522057164249056065618214932),(1242,3514709),(1244,725165861937872960),(1246,139102985756733),(1248,118210453495967),(1249,3383655),(1253,106115624149152),(1257,1040449724912705683),(1259,1139516820409262233),(1261,7969714102104837128325),(1264,1387141674270367780),(1268,1396149973036736550),(1271,89464348029142593159110694),(1273,12544222866021097578525),(1275,27808430166941764950343700),(1276,107598124629397786098835497),(1291,14610298737421724516418),(1293,257506036793989633953746812936),(1297,38386530966984125631946777),(1299,38386973823950984403214361),(1303,1265559329550417942),(1312,1396146124611698710),(1313,10330505466592283009046),(1318,7969898751339095335045),(1320,9150553435095270719608),(1325,10330559504839942021139),(1328,8486475169635688054937),(1329,31133234447846165530722324),(1331,9298185943824139460677),(1333,1607802660835196936),(1336,3481957),(1337,972865490711134341),(1345,36573843348953219870400537),(1350,9150589481488032718968),(1353,119860593524862),(1354,11437553313092724842521),(1357,2576128490155799620174094440783916),(1360,32038895664264827462058000),(1361,1040453574210543817),(1368,10330559509787811454981),(1369,544994935452770340),(1370,6896281739058667973788143892611076),(1382,1783493629475127345),(1383,1071984270166909129),(1385,8560194582591139094664),(1386,99135754491495030974652441),(1388,15301812324),(1390,1040449725718405270),(1395,106114751381520),(1397,136347495702593),(1401,1040453574143418569),(1402,1117012568382709880),(1403,1135043454063018081),(1404,1134993975838253151),(1405,105561505669184),(1408,1135023662853529684),(1409,1135032458946576481),(1411,122060220317767),(1414,574473094970082798742581878982),(1415,15089819494550180372486),(1416,3456759802610970293228846808983953707041439748),(1419,12544240884268098854917),(1422,7969961814378463568020),(1433,38387195256937462955900969),(1434,37480722203628425615786021),(1435,1121523864927010968),(1439,12544240884268099248148),(1441,1387141674270367764),(1442,18135842874288826065534996),(1443,3579051193653321211926),(1445,12544222866020157857817),(1455,131407076270254),(1456,1139540462862344349),(1459,108202919607636519910301769),(1460,118761685901462),(1461,36875853429412795251048468),(1468,4464580457792821968916),(1473,16711876777),(1474,1062977070844739758),(1475,16711868617),(1485,1040449724912705686),(1486,139101979811997),(1487,123314344747336099095494722),(1495,126452226637921),(1496,869287647956467848),(1497,117658348167263),(1498,138555109081185),(1500,138546988916832),(1506,9150292209824074612856),(1507,136899399221272),(1516,11363649242107862130708),(1517,11363649243207575085076),(1519,954848886466486293),(1524,36573843380487762640928788),(1527,118209782268057),(1528,12544240880419607224340),(1529,972865490711109768),(1530,11437445230550093045801),(1534,13208337187768711503919),(1537,89464347903039054343864345),(1539,2576128492272046993798198600974340),(1540,126034243319974085320417305),(1548,10330568516986596392967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6964d089770349 0x58a0d9c1b310fd 0x1ce03984c5026e 0x23aa0b1ca710545) (w 0x23aa060c0c1035e 0x8415a41af8bf6 0x8616f8bd9056e 0x2ee20e4c977167d)) (q (w 0x16fc04a41d3836e 0x40e08188e883db 0x53a0fac2150bd9 0x1eb433780ef0dae) (w 0x80e3218000829f 0xee4f4803b1291 0x127a0aac0f502a9 0x181447042098c56))) (q (q (w 0x6260c4892e841b 0x83e5ef814b0fe9 0x8561d280b10aa5 0xe942be81630e7d) (w 0xd9c49e4163967e 0x2b3a10bc1c30226 0x15f41c242238b22 0x43408b86548467)) (q (w 0x6d40e7881e847f 0x10842138512836b 0x10e2fe8042839f 0x64a120c0ef1689) (w 0xfc1fc408b8116 0x9f431f88f6807f 0x94c0bc803c84a7 0x97c02c403d91f6)))) (q (q (q (w 0x97e16c805884a7 0x392132c6450ea9 0xf413e891d0c82 0x4dc45a403d846e) (w 0xe9410d40e5825e 0x6f43ee421b8b16 0x6f63e8882d102a 0x162038c07100b1)) (q (w 0xf5c02c42378b4a 0x1b6440a427185be 0x190430e428190f2 0x1a2140c2810292) (w 0x121c4908633072e 0x24d44e188fb11e2 0xdc110804b0e72 0x12e140803d01e6))) (q (q (w 0x15f420285b90709 0x24842fe8517120a 0x270c0a484650442 0x2434491873f14e2) (w 0x1ce449a80370c82 0x121c01e828113e6 0x11ac27a404b8096 0xe4421f82850fca)) (q (w 0x7540f185d71396 0x1d842cd82d9079a 0x24d4482827114c6 0x20dc49085e3024e) (w 0x121c251803d1766 0x49e01b8245121a 0x914093878f02b9 0xb7c24384f90442))))) (q (q (q (q (w 0x23ec093c03d0096 0x20b43c7881482bb 0x15c40ae85a9024e 0xf402582df090e) (w 0x4bc1558bf28097 0x5760fd821a824f 0x24141aa80db17e9 0x17f41c7861d00b2)) (q (w 0x5244868ae71706 0x3042638037007a 0x79c05a860d0096 0x31c23180b2816b) (w 0x79c53980770132 0xe7415c876a80ef 0x49414780770e12 0x3b4190815b024e))) (q (q (w 0xe441c7818501e6 0xb7405a861100b2 0xdc01e8b830bfa 0x30426386210926) (w 0x1de0f3860d0096 0x220c0fd80630e75 0x243448287b30fca 0x2e0c03b805914c2)) (q (w 0x131c01e80370bfa 0xf94306804b0182 0x270c15a40638442 0x7f4360877301ea) (w 0xdc478807785fa 0x2e0c02c8063007a 0x183402580c1098e 0x2e0c53088790442)))) (q (q (q (w 0x12c06084c7006e 0x19042fe88ef0c1a 0x270c2e0404b80c6 0x22043bd877300c7) (w 0x1645308903056e 0xf945c185fd14ce 0x17ec48589130442 0x12c00080c1098e)) (q (w 0x12e3068037007a 0x19fc02585fb0671 0x21e2025c5ff0096 0x1774440887f0c96) (w 0xe7409b86050972 0x16204cc0f90096 0x1cb40f981fb1762 0x1401e864b1206))) (q (q (w 0x12e44cc861504d2 0x12c3028609009a 0x364109809901f2 0x23ea002c13702ce) (w 0x1360a4831706ce 0x2f6204cc60308b1 0xb4c14940b38bea 0x31e08484b8816b)) (q (w 0x1a0a06dc5a700b1 0x99400a40ed8386 0x3e42fd879281f3 0x1094211874f0856) (w 0x17e262805e824f 0xf209bc72b0001 0x162c127412b8256 0x7560f2822482b7)))))) (q (q (q (q (q (w 0x16a04ec2b30139 0x15fc00c405b81ea 0x3d60ed817a8033 0x1620bdc63f024d) (w 0x167c02c4207840e 0x8962c980588443 0x162127c59900b1 0x21402c40838106)) (q (w 0x21e0438058810b 0x16203ec07d00b1 0x1b402c407980f2 0x1d603a805880db) (w 0x162113c22700b1 0x8bc02c42298452 0x8b61168058845f 0x162040c08100b1))) (q (q (w 0x8ac02c425184a2 0x95e12b80588457 0x16212ac25500b1 0x96402c425d84ba) (w 0x8e611e823880b3 0x3d206bc23d01ad 0x17f445a40f582e6 0x97c12e423d81f2)) (q (w 0x1314043841284b3 0x36c0428ad284cb 0x2244304888a84d3 0xa061b3894884e3) (w 0x12c3988643024d 0xa163aa80f9116a 0x1ac398864f0029 0x183c45a4289824e)))) (q (q (q (w 0xa264d087a50512 0x22d4307814f1565 0xbec198873100d6 0x15fc0fd85290512) (w 0xa143b680ef024e 0x53c11e8708829f 0xdc07c88b4829f 0x30220a7c14f0ed6)) (q (w 0x3bc1d282330412 0xff2104c92912ee 0x29c402782330636 0x7cc39f828984a6) (w 0x8240b18b3f0e3e 0x97c035857d074a 0x49c32784f90e62 0x8dc142876d01de))) (q (q (w 0x1c2400a80370ed6 0x3e445a814f047a 0x542ff872e802b 0x540bd88b4802b) (w 0x8dc59b40158eaa 0x53e00a827c824f 0x22d20bdc2370c21 0x128407cc0f9029e)) (q (w 0x53a11ec02b029f 0x62c37d414f80fa 0x8fc32a815301be 0x3a4342405580aa) (w 0x2ad41f882d081d3 0x1a640bb841b09ba 0x1e0678035000e 0x98c2a084710125))))) (q (q (q (q (w 0x10ec10580070a32 0x1ba44da8b4b13e6 0x195432e89330cf6 0x1a3c0ac8035025a) (w 0x33c0778715034a 0x64c4b08932800f 0x56401a8007025a 0x33c07781a50d1e)) (q (w 0xbc42fb897a800f 0x5e00d801d002e 0x1a8439e86e50a69 0x56400b8007031e) (w 0x1e07781a50d1e 0xa8435e85210c79 0x1b9428789e90152 0x1a8449c87c10e7a))) (q (q (w 0x5e1b280ef0d3a 0x164484824f1195 0x97c108821d1142 0x1bc428789e903d6) (w 0xd9419983290e7a 0xcbc44b866109aa 0x174431e401b83e6 0x2d2c21d80d10a32)) (q (w 0x1641128908803b 0x27a412f8211043a 0x743a186c70a1e 0x13c0f9801b0f8e) (w 0xd9432e80ef02b2 0xcbc44b866109aa 0x1f044da801c8037 0xbda01ac6e10dd2)))) (q (q (q (w 0x13541b280350036 0x6e077865d0cc2 0x1b1c4bb87c90039 0x17ec485401d8dde) (w 0x87400d8035806e 0xb7c19b801d13d2 0xccc36683650c8a 0xa8431e401b8652)) (q (w 0x1ce436387c113d2 0x106427180d10e86 0x6c0c681770836 0xd9434b80ef002e) (w 0x5e19483330d9a 0x146404980b70a81 0x18c42a0401b8cfa 0x1d8c0c6801b086a))) (q (q (w 0x12643a189770d4a 0x56400b85ef063a 0x5e34b833301de 0x17bc15085190c79) (w 0x27cc4f481eb0756 0x24e43e082f71696 0x1a3c34689a112ee 0x1b3435a8365002e)) (q (w 0x45c16f80ab047e 0xccc19480ef021a 0x6e0358048802f 0xb7c29d89a5162d) (w 0x72c00b8006803b 0x17cc34d40078226 0x7ec2e484990bee 0x1ff40258892802f))))))) (q (q (q (q (q (q (w 0xdfc2b64093806e 0x15c01f824a8153 0x3e201fc71f0d86 0x2c74539813501ee) (w 0x21e202bc13903c6 0x2de08481390502 0xe62c883d50071 0x17642ef82730c5d)) (q (w 0x33e323888f0446 0x1f2401c861311f2 0x1b1c28a853706ce 0x4e405b84b310f2) (w 0x684016847d0972 0x2e6a016c3d5098a 0xb12016c02d01c6 0x94a01cc27706ba))) (q (q (w 0x21c12940d1809e 0x43608d806e81c7 0x1600480470009 0x8e2023c22d029d) (w 0x4f4250830f055a 0x4d60258290825b 0x4d447b84a303a5 0x8b4112825c827b)) (q (w 0x4f609e88fa829f 0x4a0bbc32b05c1 0x188c5b582e31172 0x2e424c85bb09e6) (w 0x1ba44e18a71136a 0xeac1d786e10dce 0x15fc0fd89af05f6 0x4e00084870a86)))) (q (q (q (w 0x4641e58a2f1831 0x62e2f380948233 0x1814586840b04a5 0x7b422c83d5012a) (w 0x17ac224818b033e 0x18142d9418b8af2 0xcc2ae828d0776 0x15e42f584490316)) (q (w 0xce102888f04be 0x62e47786030129 0x24fc0bc418d8b12 0x20b41b381130382) (w 0x1d446980f90302 0x1fe43ee84bd0102 0x994134840f0822 0x11642ec83d5024a))) (q (q (w 0x2f42df85c510f2 0xf9447d8095036e 0x97c2f585e90066 0x15e4102888f031a) (w 0x71c2148a408067 0x143425d88150212 0x18bc469846909d2 0x177c139860502f2)) (q (w 0x15d456782110452 0x2641ea82650ff2 0x2540db80bd10f2 0xf94102888f0af2) (w 0x1f7423e8481001a 0x1d60c680330906 0x23ec55184e9019d 0x11f4240800d036e))))) (q (q (q (q (w 0x101c04a8099012a 0x62a019c03300ea 0xce01988c30b0e 0x16400182110be1) (w 0x36c055804f0d9a 0x230c5bc86790652 0xe341d281b901fe 0x2c40aa825f0aa6)) (q (w 0x1714477817317b2 0x23cc45385b70b7e 0x24a44bb82df0c42 0x1b1c54a882d0f4a) (w 0x24cc13c832501de 0x1eb4337892f03e6 0x3a2001c1790c1e 0x34286881501a2))) (q (q (w 0x17ac3ee848108fa 0x97c46180db053e 0x180c4778bd9074a 0xc31784ef093e) (w 0x24cc497832503e6 0x25dc33782df01de 0x1b1c54a882d0f4a 0xe0bc860f0f5a)) (q (w 0xc03ac60511a5 0xafa001c03311f6 0x3bc24f8099874a 0x852055c7a512ee) (w 0x263431788ef0b6e 0x1e9449480ab09de 0x234c43c860f017a 0x2ae01980030c0a)))) (q (q (q (w 0xc9405e80991505 0xcc30288d30156 0x18840f7800310f2 0xac3a588d28007) (w 0x151c06b813f0062 0x2ae12882828133 0xe241b58311045a 0x4e401e809904be)) (q (w 0x12ea04cc0bd036e 0xac40e7850307c2 0x112c188822b045a 0xdac34585c5016a) (w 0x2d609c825f0712 0x26e401e8099027e 0x4ac05e83e506fe 0xa9c0db860511a6))) (q (q (w 0x97c4eb4099857e 0x8d4016882c81a3 0xe541ed88c312d6 0x179c277850d001a) (w 0x360db860511a6 0xf542c880cf10e1 0x156c1d288c312d6 0x23c4006862f0b6e)) (q (w 0x234c068802103f6 0x6dc2f386051346 0x24a43d6866f0cd6 0x23bc3d189c30f4a) (w 0x26443c860f0c06 0xc3fc803d0066 0x92c0288aa0801b 0x104070868113de)))))) (q (q (q (q (q (w 0x2f6406283330652 0x14ec335852f03f6 0x12da010c2df0cde 0x234c0d684c10a2a) (w 0x278402080f3030e 0x1aac47988a70e5a 0x1eb436380b70cde 0x186c18f402d8c1e)) (q (w 0x23c406484d50d9a 0x7cc0ff8257044a 0x47432e8661005a 0x17c401d89490422) (w 0xe440dc8317009a 0x205429d802104be 0x270c30188ef001a 0x1e8c3d486c70cde))) (q (q (w 0xb7c30787ad0f4a 0x23cc453809910f2 0xf40db837f0066 0x3647d80030ff2) (w 0x1eb4337812100e9 0x2054192803d0c1e 0x4e41c04021869a 0xd2c0108879005b)) (q (w 0xc3fc800d036e 0xe30c80950066 0x162407984fb17d1 0xf0459a400d83f6) (w 0x862a182330546 0xce3d680630f45 0xe441c481dd06f9 0x7cc071403b8696)))) (q (q (q (w 0x1062f889710f6a 0x97412b807d01b9 0x18a2020c0410422 0x176411487a5013e) (w 0xe241928273034a 0x13ec301804106aa 0x8940688821079a 0x97c01d803d1106)) (q (w 0x53c03880468083 0x10612f820d0082 0x9cc1c080ab0169 0xc4409c80d1044e) (w 0x11e05e813907ca 0x1e944bb8b3f05c9 0x1362c088cf0c1e 0x6ec2df816b0209))) (q (q (w 0x97412981f30e5a 0x13ec02680db010e 0x208412f803d079a 0x11c441820d01a2) (w 0x48441040418082 0xeb2023c325069a 0x52026c1fb12ea 0x13144e98073149a)) (q (w 0x3640f1804d119e 0xcc5ec8821121a 0x24a43018ad9001a 0x183c3d687a50cde) (w 0xf444182df122e 0x226c13f8041041a 0xc3228651012a 0xcc2c482e48067))))) (q (q (q (q (w 0x226c04a827f0082 0xce00186450ca2 0x834006c00d05c9 0x10401982ff0c3a) (w 0x226c13f8149007a 0x25400186450ca2 0x238430280948067 0x18e201ec0030c8a)) (q (w 0x2cfc56c404181b6 0x183c3d289770c06 0x208427d8033067a 0x10410f88cf173a) (w 0x25401e85c304be 0xc32286511136 0x10400681b08083 0x194444d8b9d1042))) (q (q (w 0xf40018645012a 0x3bc05e8732801b 0x6c42c4852903f6 0x254328889b15b2) (w 0xc32280331006 0x10604a8603007a 0x8442f88bfd0e0d 0x74433c804f00b2)) (q (w 0x245c41b829f0fca 0x1e8c4e1889b04be 0x1eb43378b4301b6 0x3b439681f30c1e) (w 0x220c396804703fe 0x150c44d88cf017a 0x183c3d6866f01de 0x122421e8020808f)))) (q (q (q (w 0x2fc41d28b3f0466 0x24a44e18723008e 0x1e943d187ab12ee 0x5e445d80ef0c1e) (w 0x24343018ad90376 0xcc40180950c96 0x19143288041007a 0x1cdc11840218006)) (q (w 0x6e4015823d028a 0x53c1538257009e 0xae112825f045a 0x154c3c3843d0b79) (w 0x25dc4948055167e 0x7fc10086c70d2a 0x2a0c3d687a50162 0x220c16f860f0e5a))) (q (q (w 0x226c1d285870056 0xae07789171176 0x208427785b716c1 0x11e5a5849f0aa6) (w 0x20dc08485310975 0x1f940e8868316f2 0x24a4023839f04d2 0x183c3d280b112ee)) (q (w 0x1d7c25d404781de 0x37a026c1090226 0x24e44c385511696 0x1a3c34689a112ee) (w 0xb7c07781a90482 0x2084276883680a3 0x13402881cb0386 0xf544418a93008e)))))))) (q (q (q (q (q (q (q (w 0xac46780bd004a 0x843018ad902f2 0xf4006804104be 0x245c13f80331006) (w 0x1944322889b012a 0x2002001c0030c96 0x2202006c8df0356 0x20d2010c90b07c6)) (q (w 0x52012c91f1446 0x238a00ac07100fa 0x78c4ed402b827a 0x20d40e188008067) (w 0x1060898702807b 0x21e2015c02b0ff1 0x3ec06940478c9e 0x4404084430772))) (q (q (w 0xf5456e8413081e 0x1102008c3b5097a 0x89c139404d869a 0x1f3429487de80a3) (w 0x1660fd839480ab 0x12941bf85fb0ad9 0x1c629488ee80c7 0x246a039c0630515)) (q (w 0x1cc47b407583ee 0x17fc253406380c6 0x13e444c407d8bf6 0x1c43fc4081911e) (w 0x5ec038c00d09f2 0x124c04085fd00d6 0x1f603185fb00fa 0x2c02040c0811115)))) (q (q (q (w 0x17f40064095897e 0x1ac25f809509f2 0x234c2948068812b 0x1ac04a87f900d3) (w 0x1f425f85fb0102 0x60c0ce409580c6 0x22401480270016 0xd24141822b04a6)) (q (w 0x7541c0831104de 0xf401288810017 0x1e3c58084f91002 0x97c01b84ef036a) (w 0x97c0054027846e 0x2a5410486ee8017 0x20b4005802990f2 0x23bc28288150f1e))) (q (q (w 0x1fe447888d311f2 0x25411b85fd004e 0x12bc2fd808100d6 0x13bc03e84bf0986) (w 0x1c2005c03700c6 0x20403584a70bfa 0x42c3c4827a804f 0x19c40a8849b0402)) (q (w 0x1c7c34a89771252 0x1f8c03080c30e4a 0x15f4012888103aa 0x240c533803d106a) (w 0x53440088b71216 0x6d427b84f90f1e 0x542012c06b006e 0x1c6347871f0c2e))))) (q (q (q (q (w 0x17942f5822716bd 0x8cc0f985b704ae 0x18403889290ce2 0xaec0ea81b90fba) (w 0x23c42be823704be 0x17f447783a5006e 0x1e3c416802900d6 0x23bc2348505102a)) (q (w 0x943fc88f111f2 0x1ac01385fd094e 0x1f426185fb0102 0xdc031800b0bfe) (w 0x7c4de80188017 0x9e19a815e804b 0xa615b806514d5 0x17ec2ff847911c1))) (q (q (w 0x2e00588fb0016 0x7c40ed83770719 0xde443f4061869a 0x97c0308833144e) (w 0x3d2030c68b069a 0x1e4a038c68b069a 0xaf4083812502fe 0x11d405c85791212)) (q (w 0x1f842c6868f1252 0x289c43f836b009a 0x4fc46580711066 0x16dc480806103f6) (w 0x1a2c5b08b9d131a 0xd343ff80ef09de 0x181446e84fb103a 0x18c005889711ee)))) (q (q (q (w 0x246a030c00b123a 0x2c030807d8f2a 0x442005c00b123a 0x47c4c84061874e) (w 0x13ac583408981a2 0x11b43c983f5012b 0x2c3c0848b9f089a 0x1b1c391803f0606)) (q (w 0x1dec3bc89290336 0xe9409f855b01b2 0x13bc25189ab0b16 0x7ec487814908ca) (w 0x225c27d881d03c6 0x26616f800b00c6 0x2da425b84eb0f25 0x3f40e287e0813f))) (q (q (w 0x27c08480e50d52 0x84c5e2819b02da 0xb7c00f89090132 0x20cc43f83670a46) (w 0x1c415d85b7123a 0xd345ce8b6103c6 0x24044c884fb103a 0x13bc48d80890c06)) (q (w 0x23dc03188970016 0x20200fc8f7110e 0x7c02585ff0bf6 0x54a005c0630016) (w 0x1da435b8695000e 0x24ba00fc0e70396 0x268449c8b110046 0x42011c48b0666)))))) (q (q (q (q (q (w 0x2bcc1278a8d0a62 0x9cc04580ac8023 0x1f841c381df064a 0x1da42a0846b08ee) (w 0x1a3c34a86350d3e 0x20cc0e58153127a 0x22b2031c0e7042e 0x18a02ec3a700ba)) (q (w 0x174003893d06aa 0x22cc487800b0946 0x8a02ec0e70396 0x1a3c346836106ca) (w 0x54c49e8b4513ee 0xb7c07381cb168e 0x1c00e81f68047 0x128c30288dd0046))) (q (q (w 0x2074459890f0016 0xe22031cbb5123a 0xdd4028c30b00a2 0x14dc2fc40718282) (w 0x2261b5868b039e 0x8840f981631201 0x89c03c825d04aa 0xe24028827314a2)) (q (w 0x242446584d70112 0x1c40f4860511ba 0xd6a028c2a704be 0x96416a822706d6) (w 0x97c06d8483010a 0xa9c03881e900a2 0x18c43f8bb504be 0x207407388f71212)))) (q (q (q (w 0x2372028c00b0ffe 0x23dc465860500ba 0x247412f807110fe 0x2a6c23887e080bb) (w 0xccc24482690a82 0x27dc1cf83ab0c6a 0x1c5a3893d0482 0x180c00f8901003a)) (q (w 0x1741ea801111ba 0x128c038887f05be 0x97c459890f0016 0x207407388f70396) (w 0x46028891d0ffe 0x95c0f4806d0479 0x97c116814f054e 0x85c43f401d844a))) (q (q (w 0x23dc0088833003a 0x24743ff881d01ce 0x23dc48e8af700a2 0x760ed85828023) (w 0x85c48e401f8022 0x176077898e80a3 0x17400f80511065 0xc4200fc7ff11ee)) (q (w 0x81c52880f90456 0x6640ca82930d96 0xdac34585c5032e 0x7c43f82a70712) (w 0x1854008825f069a 0x23da008c8f70ada 0xa1c5ec401f8ada 0x21fa028c9a112ee))))) (q (q (q (q (w 0x121416f82110dfe 0x1b14301890108ba 0x17603281590d22 0x64c0fc81710cc9) (w 0xd3c34f825b031e 0x39c0ac868f1342 0x56c165814680c7 0x180c480858b0202)) (q (w 0x11b423b80630652 0x20cc291854108e6 0x243c005891d00ba 0x1a44362868f1166) (w 0x1940ac86950ed2 0x2ed431080e70396 0x77c066405d9196 0x114c333406384c2))) (q (q (w 0x63c35e8499034e 0xbec37486a3136a 0x2cc2ac406d81ce 0x10cc217866f14e2) (w 0x1af450b87430e7e 0x1c6028868f03f6 0x5c12382430d0d 0x105c22980a70b7a)) (q (w 0xccc26a836900e2 0x148c2a0847b00da 0x1e243e586610ca6 0x20cc04b8a5b0e6a) (w 0x13c029848300c6 0x6a42c681590fc2 0x1a3c3b187c51562 0x180c48081fb00a2)))) (q (q (q (w 0x2c310860511ba 0x39c0e588b3121e 0x207444b805d07ca 0x2ed43ff88f70022) (w 0x5e47b80a911ee 0x23dc029c6051769 0x24043018bb480bb 0x23dc02e88dd0a52)) (q (w 0x1763ff80111196 0xb740f2809b0099 0x1f84027887f0906 0x1a3c2c681590082) (w 0x20cc48081c300a2 0x225c005801d0c06 0x17402988dd01de 0x1ffc47b8011002e))) (q (q (w 0x23dc05488f7176a 0xe9c06a80608023 0x9cc018809c802f 0x2941c8816104aa) (w 0x97c0f380830a72 0x9cc01787f0803b 0x2941c880e504aa 0x79c041801d0a72)) (q (w 0x7243b1401d84be 0x3cc30185411202 0x6f429184771322 0x193400e88330fc2) (w 0x4447b881d0016 0x247457b8897123a 0x4fc480402f91ee 0x20744c880f30c06))))))) (q (q (q (q (q (q (w 0x232c0178bb51196 0xbe47b8aeb11ee 0x3c36882950475 0x4740b781670cc2) (w 0x28c0c781090246 0x24404686a70d46 0xbc437086e9011e 0x1ea007c2df05f2)) (q (w 0x180c1c480dd0012 0x3cc3f0800f064a 0x264400e803b0926 0x21fc1b386411236) (w 0x97448788b30016 0x36c12f825303e6 0x2474291881d037e 0x131404387451066))) (q (q (w 0x1ca2004c011005e 0x97c12980090272 0x44017808701b6 0x17c4194009912e) (w 0x945fa832706ce 0x44304890101e2 0x3e43f802f103a 0x237407981fd03ed)) (q (w 0x242448e881d001e 0x2bdc47b800910fe 0x22d2007c91d11ee 0x1314002807f025a) (w 0x9b401640058272 0x50c0e78536803b 0x741c082390d16 0x2fbc2b08139098a)))) (q (q (q (w 0x23dc004800f000a 0x2bdc008802f112e 0x23dc05488f7123a 0x974117839a800b) (w 0x164412f808704a6 0x131409984e48013 0x24e40638302801f 0x3cc4808bdb0dc2)) (q (w 0x246c30288dd0c06 0x21fc16f83670c82 0x3c41984c5103a 0x2447b83d5123a) (w 0x440178005112e 0x23dc48e866d0c92 0x16008802f000a 0x5a40b280f70029))) (q (q (w 0x39400a80328013 0x2bda004c009025e 0x3e008800501a2 0x4400281e30011) (w 0x225c007891c8013 0x143c78896801f 0x1dc3208074802b 0x5441981b3003b)) (q (w 0x232c48484c111ba 0x560078011112e 0x2372012c60515ed 0x15c43f8025003a) (w 0x24240028011002a 0x247400788971196 0x225a00ac8f70152 0xd8413540098012))))) (q (q (q (q (w 0x5d400c829904ea 0x180c4808b330afe 0x243c48d860511ba 0x225c02b887f030a) (w 0x19040048011000a 0x1314484891d11ee 0x260338011002a 0x3e47b80a9001d)) (q (w 0x2bc0fd821b0fc1 0x13b430187931202 0x24002800b173a 0x247457b860511ba) (w 0x7c00788f71196 0x11cc14d863c802b 0x663c882e9079e 0x1e4c1fa80950335))) (q (q (w 0x64226846d0a22 0x143c181871b0212 0x1f1406c86f9161e 0x4fc01f86ef0e3e) (w 0x7ec2c583a500b2 0x240416f83670a46 0x2374301887f123a 0x1814153834d173a)) (q (w 0x243c459800b0946 0x140f180090abe 0x20cc44b8bb50022 0x232c47b800f002a) (w 0x177c567400f80ce 0x2c3457a850d16c2 0x13143028b9d0c06 0x246c2b6859107aa)))) (q (q (q (w 0x24002891d0c82 0x1647b8011001e 0x301a003c0070045 0x2b542a0848b078e) (w 0x25dc39087690932 0xe8434786910d2a 0x5c03288a902b2 0x1142f9875c8013)) (q (w 0x11b44bb89c30932 0x241f3868f0d1a 0x2603288a902b2 0x19bc36382190311) (w 0x4608b8044801f 0x564698469167d 0x8643a187850321 0xedc47f88d5001e))) (q (q (w 0x17ec126401785fe 0x207a00cc037121a 0x16c41a878f000e 0x150c2ff88df144e) (w 0x247c48189130afa 0x128c46688991002 0x17ec17f83b705be 0x205a003c5fd0032)) (q (w 0x4a200ec82f0f1e 0x23844108b3f134a 0x1ac0be820f0c82 0x7642ff8afb04be) (w 0x1400585fd000e 0x23841848836803f 0xbfc1db8803122e 0x76400f85ff0c82)))))) (q (q (q (q (q (w 0x142fe8019000e 0xc6c2a040078016 0x25dc53887630466 0x2cfc01e8af90e7e) (w 0x240c46f80ef1382 0x17ec5e385ff1102 0xd4024823704be 0xdc5d740198036)) (q (w 0x7cc3908288803f 0xe9459f81630e7e 0x190440188e101de 0x1ac2ff81d90afa) (w 0x7c57d823704be 0x142fe80070032 0x5ac5c240078016 0x8cc0f985b704ae))) (q (q (w 0xe9439f8a710546 0x23c446980150afa 0x97c03585ff11de 0x1c4478237006e) (w 0x1e002800b0bfa 0x5647e852911ad 0x4200cc0370126 0x5c0d187430b9a)) (q (w 0x235403280ef001e 0xb7c3fd88ff120a 0x3e10c82ff076e 0x46294803911c1) (w 0x4440180770fe9 0x744160400f801e 0xbbc00481c30396 0x1fec455890511aa)))) (q (q (q (w 0x22e436284848013 0x11741d482750d22 0xa412d8a1b02b2 0x2b32008c06503f6) (w 0x27e405c810b0746 0x19ac4948a431806 0x15043b487630d2a 0x20a43ec852308ee)) (q (w 0x3ac5ef878f03aa 0x3415381b90022 0x14a444f854303f6 0x14a443a88e10c82) (w 0x3603580bb0012 0x58c02a81d50295 0x343fa87eb02ba 0x3a004c00903f6))) (q (q (w 0x1ac2fe80190b0a 0x1614004400d8bfe 0x3405d85fd0032 0x1ac003800b0bfe) (w 0x1a40354009800a 0x1400487f90bfe 0x17ec0984009800e 0x17fc0ab400b9136)) (q (w 0x1c00280090bfa 0x262fd84a4800f 0x1a006c0471101 0x145c3800500e6) (w 0x24025800a800f 0x160028007026a 0x7d42b340078206 0x1d0c2fa877f0cde))))) (q (q (q (q (w 0x141409b8571034a 0x424380ef066e 0x1e00388f68013 0x200a005c06506f5) (w 0x2262007c89b0096 0x23ea008c8010096 0x234200bc8e103c2 0x6600380050bfe)) (q (w 0x1ac0bd83e509a5 0x124c0028149111a 0x6bc32180070032 0x144768007000a) (w 0x2234021806a803f 0x642498005000e 0x140d78643003e 0x6600288ed000e))) (q (q (w 0x1c0a483e5024d 0x1c00d801f800a 0x7c035878a8037 0x226a00dc01b000e) (w 0x6c00f802380d6 0x1924050401b800e 0x6200fc01b000e 0x7c012c01b039a)) (q (w 0xa62ff8006803f 0x7c00d82030031 0x17ec010401b804a 0x6400d8007006e) (w 0x1bc138401f8c82 0x224c437811b03c2 0x1c01b801f00d6 0x23c400fc01b0032)))) (q (q (q (w 0x158a010c007006e 0x1c844a68ad508de 0x963a3874912ee 0x6c01083e310f1) (w 0x223a010c01f0032 0x7c010802d80d6 0x1924133401f800e 0x7e00f8021800e)) (q (w 0x7c00380371219 0xbc1f18882805f 0xc600f801b0032 0xc4035801f1135) (w 0x4344414031800e 0x6c00f801908aa 0x5c00c402f805e 0x3200bc02f003e))) (q (q (w 0xc400280170d9e 0x190441a400d805e 0x24ac084830b06ea 0x8441e1892d0a3a) (w 0x201200bc06507f6 0x72c15d87cf0eee 0x2c0c00b81b903a2 0x24b400680070bfa)) (q (w 0x52006c0190036 0x6c00380370bfa 0x20407780be802b 0xf0c2fd800d1116) (w 0xa400c8007002a 0x914445400d8c92 0x3403580190052 0x2d9a006c649000e))))))))) (q (q (q (q (w 0x113c32b841f0b5e 0x270c0bb8027091a 0x1a3c34689a1126a 0x1614032800b02b2) (w 0x940eb400b8786 0x161429280091242 0x197435881150786 0x4641d386630016)) (q (w 0xe84334810f090e 0x23fa005c0ef08a2 0xe4c00540178bfa 0x3bc09f8451002e) (w 0x6c00380150daa 0x64006813b0492 0x1c0168029000a 0x72005c021001a))) (q (q (w 0x22ea006c89b0bfa 0xa436a401d8016 0x454006401f800e 0xf0c33481190012) (w 0x4fc00a80170b0a 0x2c00d8007003a 0x3bc00c84870926 0x2c0038023003e)) (q (w 0x2c38980068013 0x22ec00980ca801b 0x6c01b890d122e 0xcc4077800b000e) (w 0x3400480190002 0x19042fd80108003 0xdb40008007001e 0x1401580050182)))) (q (w 0x9f4000c0030002 0x60008178800b 0x1f2003c0031239 0x1c00280010006) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,Z1851,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z183,Z4063,Z183,Z183⟩,(R u21 Z1086 21),(R u120 Z2049 120),Z3385⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,(R (R Z1363 u28 28) u59 59),Z2346,Z3602⟩,⟨Z656,Z1620,Z2655,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3960 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R u101 Z1889 101),Z3158⟩,⟨⟨Z305,Z4082,Z305,Z305⟩,(R u21 Z1142 21),(R Z2165 u105 105),Z3454⟩,⟨Z528,(R u85 Z1475 85),Z2390,Z3656⟩,⟨Z724,Z1723,Z2689,Z3854⟩⟩,⟨⟨⟨Z113,Z4017,Z113,Z113⟩,Z995,(R u101 Z1932 101),(R u64 Z3267 64)⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,(R Z1206 u56 56),Z2253,Z3508⟩,⟨Z557,Z1536,(R Z2457 u44 44),Z3713⟩,⟨Z782,Z1771,(R u120 Z2791 120),Z3880⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z3325⟩,⟨⟨Z465,(R Z4123 u127 127),Z465,Z465⟩,(R u57 Z1242 57),(R u37 Z2290 37),Z3563⟩,⟨(R Z612 u92 92),Z1566,Z2604,Z3758⟩,⟨Z814,Z1814,(R u120 Z2889 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1857,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z189,Z4067,Z189,Z189⟩,(R u85 Z1107 85),(R u57 Z2070 57),Z3424⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,(R Z1367 u59 59),Z2354,Z3613⟩,⟨Z681,(R (R Z1654 u92 92) u128 128),Z2662,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1896 101),(R u64 Z3174 64)⟩,⟨⟨(R Z326 u5 5),(R Z4086 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3465⟩,⟨Z532,Z1506,Z2399,Z3663⟩,⟨Z743,Z1728,Z2693,Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),(R u101 Z1937 101),(R u64 Z3274 64)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u120 Z1217 120),Z2263,Z3517⟩,⟨Z565,Z1540,Z2545,Z3721⟩,⟨Z789,Z1782,Z2804,Z3886⟩⟩,⟨⟨⟨Z164,Z4047,Z164,Z164⟩,(R u21 Z1057 21),Z2009,Z3335⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1256,(R u101 Z2304 101),Z3569⟩,⟨(R Z616 u92 92),Z1573,(R Z2619 u59 59),Z3764⟩,⟨(R Z825 u112 112),Z1821,(R (R u120 Z2910 120) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1867,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z262,Z4071,Z262,Z262⟩,(R u85 Z1111 85),(R u57 Z2083 57),Z3436⟩,⟨⟨Z517,Z4157,Z517,Z517⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2375,Z3637⟩,⟨Z696,(R (R Z1658 u92 92) u128 128),(R u120 Z2679 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,(R u37 Z1907 37),(R u64 Z3214 64)⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2205,Z3471⟩,⟨Z544,Z1513,Z2421,Z3670⟩,⟨Z751,Z1734,(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩,⟨⟨⟨Z147,Z4027,Z147,Z147⟩,Z1019,(R u37 Z1960 37),(R u64 Z3283 64)⟩,⟨⟨Z429,Z4114,Z429,Z429⟩,Z1222,(R Z2270 u112 112),Z3524⟩,⟨(R Z587 u44 44),Z1546,Z2557,Z3742⟩,⟨Z795,Z1796,Z2826,Z3897⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u85 Z1066 85),Z2020,Z3341⟩,⟨⟨Z476,(R Z4134 u112 112),Z476,Z476⟩,(R Z1309 u28 28),Z2330,Z3575⟩,⟨Z622,Z1582,(R (R Z2642 u113 113) u123 123),Z3774⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,(R u57 Z2925 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u37 Z1875 37),(R u57 Z3117 57)⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),Z3446⟩,⟨⟨Z521,(R Z4161 u127 127),Z521,Z521⟩,(R u21 Z1461 21),Z2385,Z3645⟩,⟨Z712,(R u37 (R u1 Z1678 1) 37),Z2683,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z985 u81 81),(R u37 Z1911 37),Z3227⟩,⟨⟨Z375,Z4100,Z375,Z375⟩,Z1187,(R (R Z2220 u105 105) u123 123),Z3495⟩,⟨Z548,Z1524,(R u64 Z2438 64),Z3707⟩,⟨Z777,Z1761,Z2770,Z3875⟩⟩,⟨⟨⟨Z153,(R Z4033 u127 127),Z153,Z153⟩,Z1038,(R u37 Z1971 37),Z3319⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,(R u120 Z1226 120),(R u37 Z2278 37),Z3543⟩,⟨(R (R Z591 u28 28) u44 44),Z1558,(R Z2566 u58 58),Z3752⟩,⟨Z804,Z1801,(R u120 Z2839 120),Z3907⟩⟩,⟨⟨⟨Z179,(R Z4056 u112 112),Z179,Z179⟩,(R u21 Z1081 21),(R Z2032 u56 56),Z3359⟩,⟨⟨Z489,(R Z4139 u112 112),Z489,Z489⟩,(R Z1313 u58 58),Z2341,Z3589⟩,⟨Z645,Z1591,Z2647,Z3782⟩,⟨Z897,(R Z1842 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3931 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3939 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z906,Z1853,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z184,(R Z4064 u127 127),Z184,Z184⟩,(R u85 Z1103 85),(R u120 Z2056 120),Z3390⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R (R Z1364 u28 28) u59 59),Z2347,Z3603⟩,⟨(R Z670 u69 69),(R u64 Z1626 64),Z2656,Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u101 Z1890 101),Z3166⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,(R u21 Z1143 21),Z2170,Z3456⟩,⟨Z529,(R (R Z1496 u89 89) u125 125),Z2392,Z3658⟩,⟨Z731,Z1724,(R u120 Z2690 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,Z999,(R u101 Z1933 101),(R u64 Z3268 64)⟩,⟨⟨Z403,(R Z4105 u112 112),Z403,Z403⟩,Z1213,Z2257,Z3509⟩,⟨Z558,Z1537,(R u57 Z2490 57),Z3715⟩,⟨Z784,Z1773,(R u120 Z2793 120),Z3881⟩⟩,⟨⟨⟨Z160,(R Z4041 u112 112),Z160,Z160⟩,(R u21 Z1046 21),(R u101 Z1988 101),Z3327⟩,⟨⟨Z466,(R Z4124 u112 112),Z466,Z466⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3564⟩,⟨Z613,Z1570,(R Z2615 u59 59),Z3759⟩,⟨Z815,Z1817,(R (R u120 Z2906 120) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z932 u81 81),Z1859,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,(R u85 Z1108 85),(R u57 Z2074 57),Z3427⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,(R (R Z1388 u89 89) u92 92),Z2361,Z3620⟩,⟨Z687,(R (R Z1655 u92 92) u128 128),Z2663,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 Z1898 101),Z3178⟩,⟨⟨Z331,Z4087,Z331,Z331⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3467⟩,⟨Z533,Z1507,Z2400,Z3665⟩,⟨Z747,Z1729,(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),(R u101 Z1940 101),(R u64 Z3276 64)⟩,⟨⟨(R u1 Z408 1),Z4111,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),Z2264,Z3519⟩,⟨Z567,Z1541,Z2547,Z3722⟩,⟨Z790,Z1785,Z2806,Z3889⟩⟩,⟨⟨⟨Z165,Z4048,Z165,Z165⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3337⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,Z1288,(R u101 Z2317 101),Z3570⟩,⟨(R Z617 u92 92),Z1574,Z2630,Z3765⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R (R u120 Z2911 120) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,Z1868,(R u57 Z3106 57)⟩,⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,Z2117,Z3437⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,(R u21 Z1449 21),(R Z2377 u112 112),Z3639⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,(R u37 Z1908 37),(R u64 Z3219 64)⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),(R (R Z2217 u105 105) u123 123),Z3475⟩,⟨Z545,Z1517,Z2426,Z3689⟩,⟨Z767,Z1735,(R u101 (R u85 Z2736 85) 101),Z3870⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,Z1021,(R u37 Z1961 37),(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u65 Z434 65),(R Z4115 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1223 120),(R Z2271 u112 112),Z3525⟩,⟨(R (R Z588 u28 28) u44 44),Z1551,(R Z2562 u58 58),Z3746⟩,⟨Z796,Z1797,(R Z2829 u56 56),Z3902⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2022,Z3345⟩,⟨⟨Z478,(R Z4135 u112 112),Z478,Z478⟩,(R (R Z1310 u28 28) u58 58),Z2335,Z3577⟩,⟨(R Z640 u5 5),Z1584,(R Z2643 u113 113),Z3775⟩,⟨Z883,Z1837,(R u57 Z2926 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R u37 Z1879 37),(R u57 Z3118 57)⟩,⟨⟨Z287,(R Z4078 u127 127),Z287,Z287⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3449⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,(R u21 Z1462 21),Z2387,Z3651⟩,⟨Z720,(R u101 (R u65 Z1692 65) 101),(R u120 Z2684 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z988 u81 81),(R u37 Z1912 37),Z3231⟩,⟨⟨Z376,(R Z4101 u127 127),Z376,Z376⟩,Z1188,(R (R Z2222 u105 105) u123 123),Z3500⟩,⟨Z550,Z1527,Z2439,Z3708⟩,⟨Z778,Z1763,Z2771,Z3876⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R Z1039 u92 92),(R u37 Z1972 37),Z3321⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,(R u120 Z1227 120),(R u37 Z2284 37),Z3545⟩,⟨Z596,Z1559,(R Z2567 u58 58),Z3754⟩,⟨Z806,Z1808,(R u120 Z2842 120),Z3908⟩⟩,⟨⟨⟨Z180,Z4057,Z180,Z180⟩,(R u21 Z1083 21),(R Z2034 u56 56),Z3372⟩,⟨⟨Z492,(R (R Z4140 u112 112) u127 127),Z492,Z492⟩,(R (R Z1314 u28 28) u58 58),Z2342,Z3591⟩,⟨Z647,Z1596,Z2649,Z3783⟩,⟨Z898,(R Z1843 u44 44),(R u122 (R u121 Z2973 121) 122),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3940,(R u1 Z9 1),(R u1 Z9 1)⟩,Z908,Z1854,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z186,Z4065,Z186,Z186⟩,(R u85 Z1104 85),(R Z2059 u112 112),Z3399⟩,⟨⟨Z506,(R Z4147 u127 127),Z506,Z506⟩,(R (R Z1365 u28 28) u59 59),Z2348,Z3608⟩,⟨Z671,Z1635,Z2657,Z3792⟩⟩,⟨⟨⟨Z61,Z3965,Z61,Z61⟩,Z962,(R u101 Z1894 101),Z3168⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,(R u21 Z1144 21),Z2188,Z3458⟩,⟨Z530,Z1500,Z2394,Z3660⟩,⟨Z734,Z1726,(R u120 Z2691 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R u101 Z1934 101),(R u64 Z3270 64)⟩,⟨⟨Z404,Z4106,Z404,Z404⟩,(R u120 Z1215 120),Z2258,Z3512⟩,⟨Z560,Z1538,Z2511,Z3716⟩,⟨Z786,Z1774,(R u120 Z2794 120),Z3882⟩⟩,⟨⟨⟨Z161,Z4042,Z161,Z161⟩,(R u21 Z1050 21),(R u101 Z1995 101),Z3328⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,(R u57 Z1248 57),(R u37 Z2296 37),Z3566⟩,⟨(R Z614 u92 92),Z1571,(R Z2616 u59 59),Z3762⟩,⟨Z817,Z1818,(R (R u120 Z2907 120) u128 128),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z933 u81 81),Z1862,Z3052⟩,⟨⟨Z258,Z4069,Z258,Z258⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3432⟩,⟨⟨Z515,(R Z4153 u127 127),Z515,Z515⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2365,Z3632⟩,⟨Z693,(R Z1656 u128 128),Z2677,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 (R Z1904 u69 69) 101),(R Z3183 u58 58)⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3469⟩,⟨Z538,Z1511,Z2401,Z3666⟩,⟨Z748,Z1730,(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),Z1958,(R u64 Z3277 64)⟩,⟨⟨(R u1 Z414 1),Z4112,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1219,Z2265,Z3521⟩,⟨Z570,Z1542,Z2548,Z3724⟩,⟨Z792,Z1788,Z2823,Z3895⟩⟩,⟨⟨⟨Z173,(R Z4049 u127 127),Z173,Z173⟩,(R u85 Z1060 85),Z2016,Z3338⟩,⟨⟨Z474,(R Z4132 u127 127),Z474,Z474⟩,Z1296,(R (R Z2325 u105 105) u125 125),Z3572⟩,⟨Z618,Z1577,Z2639,Z3769⟩,⟨(R u21 (R u1 Z842 1) 21),Z1824,(R u57 Z2923 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3952 u112 112),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z943,Z1869,(R u57 Z3111 57)⟩,⟨⟨(R Z272 u5 5),Z4073,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1129,Z2135,Z3439⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,(R u21 Z1452 21),Z2382,Z3641⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),Z2681,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3979,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u37 Z1909 37),(R u64 Z3221 64)⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,(R u85 Z1170 85),(R Z2218 u105 105),Z3488⟩,⟨Z546,Z1518,(R (R Z2429 u112 112) u127 127),Z3691⟩,⟨Z771,Z1749,(R u101 (R u85 Z2742 85) 101),Z3871⟩⟩,⟨⟨⟨Z150,Z4031,Z150,Z150⟩,(R Z1036 u92 92),(R u37 Z1969 37),Z3317⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1224 120),(R Z2272 u112 112),Z3538⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,(R Z2563 u58 58),Z3747⟩,⟨Z800,Z1799,(R Z2830 u56 56),Z3904⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,(R u21 Z1078 21),Z2026,Z3351⟩,⟨⟨Z479,(R Z4136 u112 112),Z479,Z479⟩,(R (R Z1311 u28 28) u58 58),Z2336,Z3578⟩,⟨(R Z642 u5 5),Z1585,(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨Z894,(R Z1839 u44 44),(R u57 Z2927 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1885 37),(R u57 Z3124 57)⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R Z2142 u58 58),Z3451⟩,⟨⟨Z524,(R Z4166 u127 127),Z524,Z524⟩,(R u21 Z1467 21),Z2388,Z3652⟩,⟨Z722,(R u101 (R u65 Z1698 65) 101),(R u120 Z2685 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 Z1913 37),(R Z3237 u59 59)⟩,⟨⟨Z377,(R Z4102 u127 127),Z377,Z377⟩,Z1193,Z2251,Z3501⟩,⟨Z554,Z1529,(R u64 Z2445 64),Z3710⟩,⟨Z779,Z1765,(R Z2777 u56 56),Z3878⟩⟩,⟨⟨⟨Z156,Z4036,Z156,Z156⟩,(R Z1040 u92 92),(R u37 Z1973 37),Z3322⟩,⟨⟨Z462,Z4121,Z462,Z462⟩,(R u120 Z1228 120),(R u37 Z2285 37),Z3559⟩,⟨Z600,Z1560,Z2586,Z3756⟩,⟨Z809,Z1811,(R Z2858 u127 127),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z181,Z4059,Z181,Z181⟩,(R u21 Z1084 21),(R u120 Z2043 120),Z3375⟩,⟨⟨Z496,Z4141,Z496,Z496⟩,(R (R Z1335 u89 89) u92 92),Z2343,Z3598⟩,⟨Z648,(R Z1605 u127 127),Z2650,Z3784⟩,⟨Z899,(R Z1844 u44 44),(R u122 (R u121 Z2974 121) 122),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1855,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z187,Z4066,Z187,Z187⟩,(R u85 Z1106 85),(R u57 Z2067 57),Z3408⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,(R (R Z1366 u28 28) u59 59),Z2353,Z3610⟩,⟨Z677,(R Z1653 u92 92),Z2661,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3969,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,(R u101 Z1895 101),(R u64 Z3173 64)⟩,⟨⟨Z320,(R Z4085 u112 112),Z320,Z320⟩,Z1154,(R (R Z2191 u44 44) u59 59),Z3460⟩,⟨Z531,Z1501,Z2395,Z3661⟩,⟨Z736,Z1727,(R u120 Z2692 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1008,(R u101 Z1935 101),(R u64 Z3271 64)⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,Z1216,Z2259,Z3515⟩,⟨Z562,Z1539,Z2541,Z3718⟩,⟨Z788,Z1775,(R u120 Z2795 120),Z3883⟩⟩,⟨⟨⟨Z163,Z4044,Z163,Z163⟩,(R u21 Z1052 21),(R u101 Z1996 101),Z3331⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,(R u57 Z1251 57),Z2299,Z3568⟩,⟨(R Z615 u92 92),Z1572,(R Z2618 u59 59),Z3763⟩,⟨Z820,Z1819,(R (R u120 Z2909 120) u128 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),Z1865,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z261,(R Z4070 u112 112),Z261,Z261⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3433⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2372,Z3635⟩,⟨Z694,(R (R Z1657 u92 92) u128 128),(R u120 Z2678 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u37 Z1906 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,(R u85 Z1167 85),Z2203,Z3470⟩,⟨Z542,Z1512,Z2406,Z3668⟩,⟨Z749,Z1732,(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R Z1015 u28 28),(R u37 Z1959 37),(R u64 Z3280 64)⟩,⟨⟨(R u1 Z417 1),(R Z4113 u127 127),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1221 120),Z2269,Z3522⟩,⟨(R Z586 u28 28),Z1545,Z2551,Z3733⟩,⟨Z793,Z1791,Z2824,Z3896⟩⟩,⟨⟨⟨Z174,Z4050,Z174,Z174⟩,(R u85 Z1062 85),Z2018,Z3339⟩,⟨⟨Z475,(R Z4133 u112 112),Z475,Z475⟩,Z1305,Z2329,Z3574⟩,⟨Z621,Z1580,(R (R Z2641 u113 113) u123 123),Z3773⟩,⟨(R u21 (R u1 Z847 1) 21),Z1830,(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,Z944,(R u37 Z1873 37),(R u57 Z3112 57)⟩,⟨⟨Z284,Z4076,Z284,Z284⟩,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),Z3445⟩,⟨⟨Z520,(R Z4160 u127 127),Z520,Z520⟩,(R u21 Z1456 21),Z2383,Z3644⟩,⟨Z710,(R u37 (R u1 Z1677 1) 37),Z2682,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3980 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z983 u81 81),(R u37 Z1910 37),Z3225⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,Z1182,(R (R Z2219 u105 105) u123 123),Z3491⟩,⟨Z547,Z1519,(R (R Z2432 u112 112) u127 127),Z3696⟩,⟨Z775,Z1753,Z2753,Z3872⟩⟩,⟨⟨⟨Z151,Z4032,Z151,Z151⟩,(R Z1037 u92 92),(R u37 Z1970 37),Z3318⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4117,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1225,(R Z2275 u112 112),Z3540⟩,⟨(R (R Z590 u28 28) u44 44),Z1554,(R Z2565 u58 58),Z3749⟩,⟨Z801,Z1800,(R u120 Z2838 120),Z3906⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,(R u21 Z1080 21),Z2029,Z3353⟩,⟨⟨Z486,(R Z4138 u112 112),Z486,Z486⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3579⟩,⟨(R Z644 u5 5),Z1587,(R Z2645 u123 123),Z3780⟩,⟨Z896,(R Z1840 u44 44),(R u57 Z2928 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z3129⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),Z3452⟩,⟨⟨Z525,(R Z4167 u127 127),Z525,Z525⟩,Z1470,Z2389,Z3653⟩,⟨Z723,Z1712,(R u120 Z2686 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4015 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R u37 Z1915 37),(R u64 Z3265 64)⟩,⟨⟨Z397,Z4103,Z397,Z397⟩,Z1194,Z2252,Z3505⟩,⟨Z555,Z1530,(R u64 Z2451 64),Z3712⟩,⟨Z781,Z1770,(R u120 Z2790 120),Z3879⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,(R Z1041 u92 92),(R u101 Z1985 101),Z3323⟩,⟨⟨Z463,Z4122,Z463,Z463⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z3560⟩,⟨Z606,Z1565,Z2594,Z3757⟩,⟨Z811,Z1813,(R u120 Z2888 120),Z3910⟩⟩,⟨⟨⟨Z182,Z4062,Z182,Z182⟩,(R u21 Z1085 21),(R u120 Z2047 120),Z3384⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,Z1341,Z2345,Z3601⟩,⟨Z654,Z1606,Z2651,Z3786⟩,⟨Z901,Z1849,(R u122 (R u121 Z2975 121) 122),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
