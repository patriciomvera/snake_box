import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2724366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 15302418532) (lf 30239724216359) (lf 30239724216359)) (lf 117111478853765) (lf 130307497435301)) (node (node (lf 86321394720901) (lf 3178845) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 10256777031044682629126) (lf 85771570872336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1396149973036711958) (lf 14698602707) (lf 16443416757)) (node (node (lf 86441664369572614550765582) (lf 11274838056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472877) (lf 53332555817045) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3309885) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 13422649416) (lf 1384489) (lf 1384489)) (lf 56629748359175) (lf 9076870068535266394278)) (node (node (lf 927837191354310790) (lf 3375461) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 15906480269) (lf 13503584176538449985582)) (node (node (lf 1319061) (lf 10469269532) (lf 1319061) (lf 1319061)) (lf 1482921) (lf 1098997070629994644) (lf 8389615675)) (node (node (lf 35736342732817) (lf 13087703092) (lf 35736342732817) (lf 35736342732817)) (lf 34638576148511) (lf 69825498701911) (lf 3490067))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 876589) (lf 126458199326806) (lf 876589) (lf 876589)) (lf 44535120453701) (lf 15638257893)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 16040714439) (lf 129757943038128)) (node (node (lf 120407194837147) (lf 10470015004) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 1139548161054703804)) (node (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (lf 4362575921) (lf 1008928926708973774) (lf 3211553))) (node (node (node (lf 40134925950983) (lf 3178833) (lf 40134925950983) (lf 40134925950983)) (node (lf 3020201997) (lf 138553766936676) (lf 3020201997) (lf 3020201997)) (lf 630851) (lf 16712016073)) (node (node (lf 14295408787) (lf 3506553) (lf 14295408787) (lf 14295408787)) (lf 33538661834789) (lf 14027432137) (lf 2023603)) (node (node (lf 85837127663781805736280084) (lf 12214255651) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 16711950553) (lf 8523817057)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 1013431976446263456) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 56627600613383) (lf 1925315) (lf 56627600613383) (lf 56627600613383)) (lf 125907840311429) (lf 9003056068993060733092)) (node (node (lf 918828891648401540) (lf 3342685) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 7315529805) (lf 15906676909)) (node (node (lf 14429708439) (lf 98965710602256) (lf 14429708439) (lf 14429708439)) (lf 9076653868811560468630) (lf 51132995510293) (lf 16577781975)) (node (node (lf 122608365592731) (lf 117659019165736) (lf 122608365592731) (lf 122608365592731)) (lf 139100905906333) (lf 68725718605853) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 13422805064) (lf 26940786647049) (lf 26940786647049)) (lf 98531217821735768159698950) (lf 9076870067985174806694)) (node (node (lf 82209907429036952849072140) (lf 3539301) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622097) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 1777801) (lf 105563585773596) (lf 1777801) (lf 1777801)) (lf 16711688361) (lf 1540282755446358038) (lf 114248139091603012690067514)) (node (node (lf 10625756967207516225552) (lf 123157382692916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 69823216672799) (lf 52232909938719) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 10994736881380318609442) (lf 14362329174) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12101532530700077023240) (lf 16712016103)) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 981886983952629915) (lf 100066161770526) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325083) (lf 15101272279) (lf 139104597409980)) (node (node (lf 15101075617) (lf 126456051843126) (lf 15101075617) (lf 15101075617)) (lf 12953575613) (lf 1004422578034032798) (lf 3227941))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 136354877866086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 876623) (lf 9150634525732254580904)) (node (node (lf 14295474325) (lf 3277179) (lf 14295474325) (lf 14295474325)) (lf 1387141674136125476) (lf 15101206729) (lf 1859795)) (node (node (lf 103914386186389) (lf 14227767331) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810909) (lf 6376104027) (lf 8389599297)) (node (node (lf 88255274414894044026257412) (lf 136352327729216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 16913031292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412634141899923931268) (lf 56631493189671)) (node (node (lf 43432789811215) (lf 3342687) (lf 43432789811215) (lf 43432789811215)) (lf 7449468943) (lf 7315628109) (lf 139104127590605)) (node (node (lf 100615985488007) (lf 13087408144) (lf 100615985488007) (lf 100615985488007)) (lf 12953510057) (lf 12544200348022960848916) (lf 25233924200)) (node (node (lf 8191210140627843072142) (lf 11275165736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244511) (lf 68725987057693) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 126458065109076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 5302181903) (lf 16040730801)) (node (node (lf 32437673631771) (lf 116558702215196) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 9076798002144061571270) (lf 2072701)) (node (node (lf 10805829777) (lf 15772057652) (lf 10805829777) (lf 10805829777)) (lf 106115691307167) (lf 105785658228184424664121374) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 1532079) (lf 15772418144) (lf 1532079) (lf 1532079)) (lf 119311039013061) (lf 136904835915945)) (node (node (lf 29139004465157) (lf 3506547) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 53331750363153) (lf 2023669)) (node (node (lf 33537051025429) (lf 123155906297886) (lf 33537051025429) (lf 33537051025429)) (lf 1548349) (lf 123709622493385) (lf 8523735103)) (node (node (lf 417827) (lf 138550679928886) (lf 417827) (lf 417827)) (lf 869299194305052832) (lf 6510321697) (lf 3227943))) (node (node (node (lf 13490069641) (lf 3359063) (lf 13490069641) (lf 13490069641)) (node (lf 12684992677) (lf 16644923512) (lf 12684992677) (lf 12684992677)) (lf 1679555) (lf 876643)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 6107603027) (lf 16712114405)) (node (node (lf 846764701413228684) (lf 15435874339) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557187765) (lf 8255168603) (lf 1729451534465105984)) (node (node (lf 125906229502117) (lf 13423370312) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 57731139018789) (lf 3522861)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 117661166649416) (lf 127004935774343) (lf 127004935774343)) (lf 47834058006599) (lf 13208364209916567142438)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 15906513101) (lf 69826438291535)) (node (node (lf 10134659209) (lf 136349106503696) (lf 10134659209) (lf 10134659209)) (lf 2039991) (lf 972894631594852500) (lf 1121531563521933528)) (node (node (lf 53328528793629) (lf 11275321384) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956087) (lf 105181121531399715726917660) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023044231) (lf 66527500738633)) (node (node (lf 3422740499) (lf 3195245) (lf 3422740499) (lf 3422740499)) (lf 11879702673) (lf 14027448519) (lf 130857723297968)) (node (node (lf 10404369013426366930962) (lf 126454307012636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341811) (lf 9076798002144061472918) (lf 8389500989)) (node (node (lf 10805813393) (lf 105565330604086) (lf 10805813393) (lf 10805813393)) (lf 1581121) (lf 123710025162911) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 15638241449)) (node (node (lf 10182836931262867980292) (lf 3408249) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170899) (lf 14027448521) (lf 2007219)) (node (node (lf 51129505521685) (lf 138549069316126) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860085) (lf 14564368585) (lf 14093884496544365527102)) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 680003) (lf 123710025113761) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906349229) (lf 1925246) (lf 15906349229) (lf 15906349229)) (lf 1794255) (lf 1925347)) (node (node (lf 47830836371463) (lf 3506559) (lf 47830836371463) (lf 47830836371463)) (lf 34638307680279) (lf 6107586579) (lf 16980549845)) (node (node (lf 34636696870935) (lf 1032227) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021021) (lf 14967070875) (lf 3227907)) (node (node (lf 1026915284316102788) (lf 14362894422) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 117111747322053) (lf 13134550210374361710628) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 15435874371) (lf 56628003282983) (lf 56628003282983)) (lf 125907571875973) (lf 9003074085041039229124)) (node (node (lf 112710479126669) (lf 3244381) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 10671546515) (lf 86871082516496) (lf 10671546515) (lf 10671546515)) (lf 1396146124410372118) (lf 14430134419) (lf 16712130791)) (node (node (lf 88521357615255) (lf 13087604776) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472861) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3326269) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 15772221512) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 8781695141208057757862)) (node (node (lf 26940249612297) (lf 3391845) (lf 26940249612297) (lf 26940249612297)) (lf 1450033) (lf 1062963875027648652) (lf 16040911055)) (node (node (lf 1220745) (lf 92369446043676) (lf 1220745) (lf 1220745)) (lf 16711590057) (lf 1761367) (lf 8523833435)) (node (node (lf 53328528777233) (lf 109963242962996) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 385059) (lf 15772336214) (lf 385059) (lf 385059)) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (lf 12953460881) (lf 13893165199) (lf 1007715)) (node (node (lf 120409073885339) (lf 10603487262) (lf 120409073885339) (lf 120409073885339)) (lf 12819341499) (lf 14564384981) (lf 139105000128700)) (node (node (lf 123708011454621) (lf 117659958689846) (lf 123708011454621) (lf 123708011454621)) (lf 4362575905) (lf 1008928926708973726) (lf 3244321))) (node (node (node (lf 22541129293829) (lf 3342673) (lf 22541129293829) (lf 22541129293829)) (node (lf 7315234853) (lf 15301853284) (lf 7315234853) (lf 7315234853)) (lf 745549) (lf 16712016041)) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 15101206733) (lf 2056419)) (node (node (lf 85837127663781805736280076) (lf 12885426211) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 16711885001) (lf 8523817025)) (node (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 1859779) (lf 123709555343520) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 16643981379) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182341) (lf 9003074083391570215076)) (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468967) (lf 6241755205) (lf 16980484301)) (node (node (lf 14429642887) (lf 100065222246416) (lf 14429642887) (lf 14429642887)) (lf 12953510069) (lf 1531274456545771588) (lf 16577781943)) (node (node (lf 7010483411371519295630) (lf 123156577386536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084401006900703232156) (lf 53332555767885) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 3408193) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331929636) (lf 117661971955796) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 118211393167559) (lf 1908841)) (node (node (lf 97317584773257) (lf 3359079) (lf 97317584773257) (lf 97317584773257)) (lf 35737416605737) (lf 7449747535) (lf 16040960233)) (node (node (lf 972865490509791368) (lf 10469531676) (lf 972865490509791368) (lf 972865490509791368)) (lf 2040001) (lf 1540278906820018198) (lf 16980599003)) (node (node (lf 10805829789) (lf 125356405981236) (lf 10805829789) (lf 10805829789)) (lf 69823216607263) (lf 69825364418639) (lf 3244315))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 1433773) (lf 125359358771296) (lf 1433773) (lf 1433773)) (lf 12101532530700077006856) (lf 15638257865)) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 1712209) (lf 811059)) (node (node (lf 981886983818403986) (lf 105563719991326) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 136903762043081) (lf 8523833439)) (node (node (lf 123708011454609) (lf 12214689846) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421857) (lf 1843297) (lf 3309861))) (node (node (node (lf 13490004103) (lf 3473749) (lf 13490004103) (lf 13490004103)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 876635) (lf 1925227)) (node (node (lf 14295408773) (lf 3309947) (lf 14295408773) (lf 14295408773)) (lf 1387141674136125460) (lf 15101206673) (lf 1859763)) (node (node (lf 103914654638229) (lf 14362001443) (lf 103914654638229) (lf 103914654638229)) (lf 95509714830349899919687708) (lf 8255152219) (lf 8389402689)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 15504023779) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 1032259) (lf 100617059377319) (lf 100617059377319)) (lf 8412670170696942895236) (lf 13208364209916567371846)) (node (node (lf 9961593105864873598982) (lf 3490145) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 91277957943850287122137102) (lf 6241755149) (lf 139104127590573)) (node (node (lf 118209782145159) (lf 125353990062096) (lf 118209782145159) (lf 118209782145159)) (lf 1581239) (lf 1531274456545656852) (lf 16712130793)) (node (node (lf 1318945) (lf 15771959336) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 68725718556749) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 14227955796) (lf 92919941079177) (lf 92919941079177)) (lf 118210990497927) (lf 66527500755017)) (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 7449862223) (lf 15906709713)) (node (node (lf 50029859676187) (lf 117658213859356) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 8191327264458147414166) (lf 8389615709)) (node (node (lf 12953329823) (lf 136351522422836) (lf 12953329823) (lf 12953329823)) (lf 105015911309471) (lf 123710025195735) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (node (lf 1925295) (lf 136354475212896) (lf 1925295) (lf 1925295)) (lf 114912455598217) (lf 128108608430249)) (node (node (lf 46731190509573) (lf 3539315) (lf 46731190509573) (lf 46731190509573)) (lf 92484965266054652776169490) (lf 12396644407632502292552) (lf 2056437)) (node (node (lf 51129237069845) (lf 125354929586206) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026805) (lf 136904298930389) (lf 8523604031)) (node (node (lf 811043) (lf 12214845494) (lf 811043) (lf 811043)) (lf 1597507) (lf 12986944728738600452128) (lf 3309863))) (node (node (node (lf 13490266249) (lf 3408215) (lf 13490266249) (lf 13490266249)) (node (lf 11611185293) (lf 16912449643) (lf 11611185293) (lf 11611185293)) (lf 1794253) (lf 1007723)) (node (node (lf 47830836371475) (lf 3359103) (lf 47830836371475) (lf 47830836371475)) (lf 12685058213) (lf 5704933395) (lf 16712114389)) (node (node (lf 846763051944411276) (lf 1925155) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557187741) (lf 8255135771) (lf 3162371)) (node (node (lf 125906229436549) (lf 14227767363) (lf 125906229436549) (lf 125906229436549)) (lf 55531042021381) (lf 59930162274341) (lf 3522863)))) (node (node (node (node (lf 106662426886276) (lf 3178813) (lf 106662426886276) (lf 106662426886276)) (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 3228003) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 14027432077) (lf 69826438291503)) (node (node (lf 10805764233) (lf 138548129792016) (lf 10805764233) (lf 10805764233)) (lf 12953493673) (lf 1098997070630109332) (lf 2056315)) (node (node (lf 35736342749201) (lf 100067638165556) (lf 35736342749201) (lf 35736342749201)) (lf 35738356146207) (lf 1826911) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 385069) (lf 14228111444) (lf 385069) (lf 385069)) (lf 7896134315035445444742) (lf 66527500738601)) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 14966989007) (lf 1071986469257216176)) (node (node (lf 10404369013426501148690) (lf 15771861020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 9076798001593970114710) (lf 8389369917)) (node (node (lf 12953329821) (lf 12214362166) (lf 12953329821) (lf 12953329821)) (lf 35738356260913) (lf 123710025097375) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094042157) (lf 15301697636) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550856883) (lf 15101206735) (lf 2056439)) (node (node (lf 51131384602653) (lf 10604232734) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 16711885013) (lf 8523849849)) (node (node (lf 29139809902597) (lf 116561118134336) (lf 29139809902597) (lf 29139809902597)) (lf 811075) (lf 123709958062288) (lf 3424553))) (node (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 138555109113976) (lf 15906218125) (lf 15906218125)) (lf 1925327) (lf 2056427)) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 14430150867) (lf 16980549813)) (node (node (lf 34636696838159) (lf 98967321215016) (lf 34636696838159) (lf 34636696838159)) (lf 106115557138605) (lf 14698569883) (lf 3252619)) (node (node (lf 1026919682362613892) (lf 15033172035) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 125907840344261) (lf 13134568224772871192612) (lf 3260721))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 30239321546759) (lf 15436636262) (lf 30239321546759) (lf 30239321546759)) (lf 125908377247941) (lf 9003074085041039229092)) (node (node (lf 112710479093893) (lf 3277149) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 5436448837) (lf 16980484325)) (node (node (lf 14429642899) (lf 9663963152) (lf 14429642899) (lf 14429642899)) (lf 1396149973036613654) (lf 8043744303020015894674) (lf 16712130775)) (node (node (lf 122606352326807) (lf 109962437656616) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971885) (lf 68725718605909) (lf 3391749))) (node (node (node (lf 2483200005) (lf 3326271) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 136352864600136) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883271) (lf 9076843046387410583718)) (node (node (lf 82209907356971112272592904) (lf 3457381) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622121) (lf 1695823) (lf 16040911023)) (node (node (lf 1777813) (lf 98966515908636) (lf 1777813) (lf 1777813)) (lf 2039989) (lf 52232641372183) (lf 8523833403)) (node (node (lf 10625612834976808796176) (lf 116560312827956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638307647519) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 483375) (lf 136353804124246) (lf 483375) (lf 483375)) (lf 12101532530700077023300) (lf 128108608659657)) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 16040845519) (lf 1007699)) (node (node (lf 837756402579759250) (lf 92369580261406) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 123709622509769) (lf 139105000063164)) (node (node (lf 12953329809) (lf 123157516910646) (lf 12953329809) (lf 12953329809)) (lf 4362477601) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 40134925950981) (lf 3375445) (lf 40134925950981) (lf 40134925950981)) (node (lf 4094009357) (lf 15435915366) (lf 4094009357) (lf 4094009357)) (lf 876621) (lf 15638012073)) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (lf 29140480991253) (lf 123709085556881) (lf 2056403)) (node (node (lf 85837127663781805736230924) (lf 1597475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 9150593986187843240136) (lf 8523620417)) (node (node (lf 88253503491431971867082756) (lf 12885778496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 1859683) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137479) (lf 16644595832) (lf 56628540137479) (lf 56628540137479)) (lf 8412670172896167502018) (lf 9003074085041038983332)) (node (node (lf 17043571204103) (lf 3277151) (lf 17043571204103) (lf 17043571204103)) (lf 4228243471) (lf 7315497029) (lf 16980484269)) (node (node (lf 14429905047) (lf 105562780467216) (lf 14429905047) (lf 14429905047)) (lf 1499317) (lf 1531274456545771540) (lf 16577650871)) (node (node (lf 8191075032088930599054) (lf 125355600674856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 68725987057749) (lf 3522821))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 123159530176596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 7674566190327676371080) (lf 3408231) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 6375989319) (lf 16040960209)) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (lf 2039977) (lf 1540282755446259734) (lf 16980598971)) (node (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (lf 96114251527134608856825886) (lf 52232641437727) (lf 3277083))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 1532077) (lf 126458870415456) (lf 1532077) (lf 1532077)) (lf 114912455614661) (lf 15638257833)) (node (node (lf 46731190509587) (lf 3359091) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 53331750412361) (lf 679987)) (node (node (lf 981886983952621714) (lf 10603749406) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 14564384969) (lf 8523833407)) (node (node (lf 303139) (lf 15772074038) (lf 303139) (lf 303139)) (lf 12953559217) (lf 6510338141) (lf 3326245))) (node (node (node (lf 11342520453) (lf 3490133) (lf 11342520453) (lf 11342520453)) (node (lf 12685025453) (lf 15436071014) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703106) (lf 893035)) (node (node (lf 14295670933) (lf 3342715) (lf 14295670933) (lf 14295670933)) (lf 1387137825643986964) (lf 1728595) (lf 9224480056518695862450)) (node (node (lf 720662262378037388) (lf 15033172003) (lf 720662262378037388) (lf 720662262378037388)) (lf 95509714830349899919622172) (lf 6241869851) (lf 8120967233)) (node (node (lf 125906229469349) (lf 12885934144) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692805) (lf 1876069) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 1597566) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 13208364209916567371814)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 7315496973) (lf 9298226494919463764140)) (node (node (lf 7896026205551422750854) (lf 126453501706256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711688375) (lf 119311307415701) (lf 16712130777)) (node (node (lf 18144022470673) (lf 136350717116456) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211759) (lf 51132995575837) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 11879653543) (lf 15772319828) (lf 11879653543) (lf 11879653543)) (lf 127007083520135) (lf 66527500754985)) (node (node (lf 3422724115) (lf 3539303) (lf 3422724115) (lf 3422724115)) (lf 11879702697) (lf 6375989263) (lf 15906709681)) (node (node (lf 10404368998033204142098) (lf 123155772080156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124083) (lf 9076798002144061571222) (lf 8389615677)) (node (node (lf 15100813471) (lf 138550545711156) (lf 15100813471) (lf 15100813471)) (lf 105015642808479) (lf 123710025195679) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124076) (lf 138553498501216) (lf 128655344124076) (lf 128655344124076)) (lf 8560262142083443769540) (lf 16712016101)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 51131384569883) (lf 126454441230366) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026781) (lf 15101272277) (lf 69827243532351)) (node (node (lf 1351717) (lf 12885450816) (lf 1351717) (lf 1351717)) (lf 565315) (lf 123710025179345) (lf 3326247))) (node (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 16913358972) (lf 15906218149) (lf 15906218149)) (lf 1925325) (lf 1941739)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 9002857884217955877012) (lf 6107619411) (lf 16712114357)) (node (node (lf 846764701413179532) (lf 16643981347) (lf 846764701413179532) (lf 846764701413179532)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 810742502202318980) (lf 14228676692) (lf 810742502202318980) (lf 810742502202318980)) (lf 97926090784102505085681668) (lf 13134568226422340206660) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 125357748158536) (lf 127005338427527) (lf 127005338427527)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 15906480325) (lf 13503584176538450182222)) (node (node (lf 1319063) (lf 9664708624) (lf 1319063) (lf 1319063)) (lf 1581237) (lf 9002984002601856041108) (lf 8523849851)) (node (node (lf 53328528793617) (lf 105565196386356) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956079) (lf 53332690034775) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 368675) (lf 123159664394326) (lf 368675) (lf 368675)) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 16040730831) (lf 130857723101360)) (node (node (lf 87421711769747) (lf 136349911810076) (lf 87421711769747) (lf 87421711769747)) (lf 8254906427) (lf 123709622509781) (lf 14020088513050138345532)) (node (node (lf 15100813469) (lf 13087719478) (lf 15100813469) (lf 15100813469)) (lf 4362592317) (lf 122610245099679) (lf 3522847))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 15772450916) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 136904835899561)) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (lf 837769598330101906) (lf 14027448465) (lf 2023651)) (node (node (lf 51131384569877) (lf 11274616867) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 136904298930377) (lf 8523849825)) (node (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 123709958062240) (lf 3457321))) (node (node (node (lf 9887797121270329483268) (lf 3359067) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1433647) (lf 16644030584) (lf 1433647) (lf 1433647)) (lf 1794243) (lf 1941613)) (node (node (lf 47832446984199) (lf 3178881) (lf 47832446984199) (lf 47832446984199)) (lf 34638307581975) (lf 14698586323) (lf 16443547861)) (node (node (lf 86441664369572614550798358) (lf 100066832859176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 16846119067) (lf 3260675)) (node (node (lf 1026919682631049348) (lf 15033983072) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 112713432342661) (lf 13134568226422339960868) (lf 3277107))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 1925187) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289221) (lf 8707908163813707907236)) (node (node (lf 774704907479523460) (lf 3293533) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228243495) (lf 6241787981) (lf 15906676941)) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (lf 11437260579116744491030) (lf 1744981) (lf 16712130743)) (node (node (lf 122606218076311) (lf 116559507521576) (lf 122606218076311) (lf 122606218076311)) (lf 139100905971869) (lf 51133398294557) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 138551887888456) (lf 26940786663433) (lf 26940786663433)) (lf 98531217785703672605851654) (lf 9076870068535266164902)) (node (node (lf 82209907429028706310520840) (lf 3506533) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189333009) (lf 5436465223) (lf 16040714415)) (node (node (lf 1319049) (lf 100066027552796) (lf 1319049) (lf 1319049)) (lf 1581225) (lf 1540282755446358086) (lf 8255135803)) (node (node (lf 10625756967207516225564) (lf 117659824472116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823216672815) (lf 69825364451415) (lf 3211543))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 876603) (lf 138552827412566) (lf 876603) (lf 876603)) (lf 12101532526851584983048) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 14966972559) (lf 1007667)) (node (node (lf 981871590655615122) (lf 98966650126366) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845873339) (lf 136904298930391) (lf 1139548161054703804)) (node (node (lf 15100813457) (lf 125356540198966) (lf 15100813457) (lf 15100813457)) (lf 11806208975238779502624) (lf 1008928926440472734) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315365933) (lf 15772467302) (lf 7315365933) (lf 7315365933)) (lf 745551) (lf 136904835670185)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 14027432081) (lf 2056371)) (node (node (lf 103914654638235) (lf 13422362659) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810925) (lf 1794139) (lf 8389599329)) (node (node (lf 88255274378863047984037892) (lf 15772155968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 6913040483) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 16912449603) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 5167947789) (lf 15906480301)) (node (node (lf 118209782145171) (lf 9664225296) (lf 118209782145171) (lf 118209782145171)) (lf 16711606453) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 53332555767837) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929608) (lf 125358553464916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 113812943986823) (lf 57731273498697)) (node (node (lf 7674638256168252850312) (lf 3424615) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 7449731143) (lf 16040960177)) (node (node (lf 17044376608787) (lf 109961632350236) (lf 17044376608787) (lf 17044376608787)) (lf 1116998272919437480) (lf 12617996332616565440534) (lf 1135045110511911098)) (node (node (lf 123705863954589) (lf 12080472116) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405471) (lf 69825364418591) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 1925293) (lf 15033262176) (lf 1925293) (lf 1925293)) (lf 128106595147913) (lf 136904835915977)) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 53331750395977) (lf 1666398938913718322)) (node (node (lf 1286173) (lf 116558836432926) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 16711885015) (lf 8523735135)) (node (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (lf 12953559201) (lf 6510338129) (lf 3211559))) (node (node (node (lf 13490004101) (lf 3539285) (lf 13490004101) (lf 13490004101)) (node (lf 15906250925) (lf 16643981419) (lf 15906250925) (lf 15906250925)) (lf 1695949) (lf 909419)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 5839167571) (lf 16980582645)) (node (node (lf 846764701413228692) (lf 15301640227) (lf 846764701413228692) (lf 846764701413228692)) (lf 95509714816837451367415836) (lf 6376087635) (lf 1729451534465302624)) (node (node (lf 125905424130181) (lf 13422362691) (lf 125905424130181) (lf 125905424130181)) (lf 55530236715013) (lf 55531981545509) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 116561655005256) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 13208337187768711561254)) (node (node (lf 96217938927759) (lf 3162467) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 14027432133) (lf 1957999)) (node (node (lf 10805764245) (lf 15771762704) (lf 10805764245) (lf 10805764245)) (lf 1499305) (lf 1098997070630109380) (lf 16712114409)) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 68725718556701) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 15637749927) (lf 136353669906516) (lf 15637749927) (lf 15637749927)) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 7449731087) (lf 130857723298000)) (node (node (lf 10404369013426501156891) (lf 125354795368476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8254890043) (lf 9076770979996205891734) (lf 68727731888189)) (node (node (lf 123708011454623) (lf 12080627764) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 123710025162959) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 15033417824) (lf 1417261) (lf 1417261)) (lf 7969930299079227113608) (lf 15638241481)) (node (node (lf 46732801122309) (lf 3375481) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 123709085573321) (lf 2007251)) (node (node (lf 33537319477269) (lf 136350046027806) (lf 33537319477269) (lf 33537319477269)) (lf 33539064504349) (lf 136903762026697) (lf 69826438225983)) (node (node (lf 29140078370853) (lf 13087801408) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 123710025179297) (lf 3375401))) (node (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 1032299) (lf 12684992653) (lf 12684992653)) (lf 1695939) (lf 1958123)) (node (node (lf 30238650327047) (lf 3408255) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 5839151123) (lf 16980549861)) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 14967070931) (lf 3195139)) (node (node (lf 1026919682631073957) (lf 14362001475) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3211569)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 819750800968704134) (lf 126457259802696) (lf 819750800968704134) (lf 819750800968704134)) (lf 47833655336967) (lf 9076870068535266394310)) (node (node (lf 113811198697607) (lf 3342691) (lf 113811198697607) (lf 113811198697607)) (lf 12819226767) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 1777815) (lf 86871887822876) (lf 1777815) (lf 1777815)) (lf 16711688373) (lf 1098995421161226388) (lf 8389615707)) (node (node (lf 53330676293663) (lf 12080144436) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 53332690001999) (lf 3391763))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 483373) (lf 125358687682646) (lf 483373) (lf 483373)) (lf 1646665) (lf 66527500509225)) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 14966972615) (lf 130857454665904)) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (lf 8254873627) (lf 119311441764553) (lf 139105000128748)) (node (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 122609976598687) (lf 3178785))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 22541129293831) (lf 22541129293831)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 647245) (lf 128108474212521)) (node (node (lf 12147925139) (lf 3473785) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 123709085556937) (lf 2023635)) (node (node (lf 85835946946058649289785356) (lf 12080021539) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977629) (lf 15101272265) (lf 8523849793)) (node (node (lf 55528088969221) (lf 123158187999296) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 123709957996704) (lf 3522857))) (node (node (node (lf 9887797121271134789636) (lf 3391835) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719399) (lf 16912466044) (lf 3288719399) (lf 3288719399)) (lf 1925339) (lf 68726792429645)) (node (node (lf 10256632915856606773254) (lf 3342721) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1396149973036711974) (lf 14295916691) (lf 16443547829)) (node (node (lf 86441664369572614550798350) (lf 105564391079976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557073053) (lf 1126021967331868826) (lf 3293443)) (node (node (lf 1368103) (lf 15301640259) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 128108474179749) (lf 3309875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a394c6730e51 0x167c2934a81883a 0x13bc2944a838846 0x2a1e47888a2950b) (w 0x1d163a486d30e89 0x212c3a4c8f510e1 0x185c36583029513 0x1e243c588b11026)) (q (w 0x81c296887710f2 0x20323c4c41d0c6e 0x23c4477478b91ea 0x181c36a860c91df) (w 0xe9c10082fe8c0f 0x1f143f281e70492 0x1dcc3bc87750ef6 0xe4208460d801a))) (q (q (w 0x1cfc28b851b0d0a 0x2a2e27e86f90e56 0x5b40ba83450299 0x16ec2da8480951b) (w 0x2a463668528951f 0x146629086d70a31 0x1be439f86e50a35 0x2a4e16483008a43)) (q (w 0x13bc2864a9581f6 0x23ce47a88f2952f 0x13bc54cc0fb0a55 0x14cc36f85389537) (w 0x14e62db842b0a67 0x2a764f4832d12fd 0x2a7e4da86851355 0x2a8637a86fb14f5)))) (q (q (q (w 0x2562551c6db0e7d 0x2a9652a89eb036e 0x2a9e190831d12fd 0xebe1d783b104a9) (w 0x2aa62ad8563142d 0x2aa45128559146d 0x158c2b08a1a9553 0x294c2af8a249557)) (q (w 0x3b428d4aad9556 0x21c447a8864955f 0x2ace478882a9563 0x265255ac32b1539) (w 0x2a7654e8ab5064e 0x2ade0e481b312a1 0x143a55cc4e90bb5 0x13bc55dc5271562))) (q (q (w 0x1e4446686ce957b 0x2afe3778718919b 0x2652560c6f30e31 0x1c62561c321064a) (w 0x2012562c7030c9e 0x153451e480591ba 0x157c50c4ac79436 0x21da563cac70a92)) (q (w 0x2002564c8b11196 0x2b3617f8acb8f16 0x219a567c6c90bf1 0x1a143014ad191e2) (w 0x2b5632f860295a7 0x2b5e4bf83171371 0x2b5c189832712f9 0x224e44a889295af))))) (q (q (q (q (w 0xf1c559cab31005 0x15cc19f813a95b3 0x2b6e21885368ae7 0x14443d988dd10d1) (w 0x16e429a416582ca 0x21a61fc85168f67 0x2b764ec855f13bd 0x2b7e514855f14ad)) (q (w 0x2b0c4bd832d1365 0x2abe3808aae95c3 0x292a571c4330a65 0x6ec48f4ae58c5a) (w 0x3fe3d380fe95cf 0xbc23d3c78b1051 0x20161e3882d100a 0x2ba649483271245))) (q (q (w 0x2bae146828905fd 0x632576c3f90a31 0x203417f4aef8356 0x2bc627485e2901b) (w 0x26d2579c2c905d9 0x1d1257ac6f50dde 0x1be451b4af78d0a 0xc9c4bd4af98dde)) (q (w 0x2692553caa7133a 0x3b451d4afb8df2 0x2bea57fc9b715fb 0x223c42e4afb8df6) (w 0x2c06124846d0fd2 0x2c0e37d86ef1365 0x1d0a582c4330035 0x1d0a583c6fb06fa)))) (q (q (q (w 0x1e0c3f54b0986a2 0x2b3457947eb8492 0x2c2e36b8536959b 0x2b32586c4fb0a35) (w 0x1b2c2fc4acd8592 0x2c4637d8742961f 0x1cb412a4b13870e 0x2c5e0d5812a962b)) (q (w 0x251258cc6f90a35 0x125c22d4b1b8356 0x23c44014b1d88b2 0x2836506801a963f) (w 0x2c864c883171395 0x2c8e18b832d139d 0x1d12592c6d70e85 0x22544044b278d16))) (q (q (w 0x2cae1768b2990da 0x2cbe1648b2d8a1e 0x2cc62a685631489 0x2cc4512854f1431) (w 0x2294465886a9663 0x2cd62fc850f1667 0x2cde17786cd0a21 0x267259cc89510d9)) (q (w 0x2c1259dc9a90392 0x6ec4ef4b0587be 0x6ac4a84b3d837a 0x19f43a24b3f837a) (w 0x20b446e88da9683 0x2b8e2d98ae291b7 0x4aa5a1c1b50bb9 0x16e42994b45837a)))))) (q (q (q (q (q (w 0x2d2647a88aa968f 0x1a1435b4b4b9142 0x2d3e5a58616969b 0x143a5a8c72b0afd) (w 0x1fa41244b538d9a 0x2d5626086a88fd3 0x1d0a5abc6d90e7d 0x2d6e38c8b598db6)) (q (w 0x200c1808787101d 0x2acc1754b5d8592 0x2d7e038812a9567 0x266a5b0c3251349) (w 0x27025b1c319064a 0xe6417f4b658632 0x200c47887d896cf 0x1f6c46e882c9007))) (q (q (w 0x2da62bc85c08fb7 0x2dae0c8818b097e 0x2054297878f10f5 0x2dbe1ff860896db) (w 0x1c625b8c6cd05d5 0x1c0c38c45578aae 0x2dd646a877896e7 0x9525bbc00d0fca)) (q (w 0x21625bcc377070a 0x2dd6236800d16ea 0xba25bdc0290459 0x235442c4b7d8592) (w 0x2e062d0852696ff 0x2e0e43388f11099 0xbfa5c2c1410afd 0xe2412a4b878592)))) (q (q (q (w 0x7742fc437986f2 0x1e063c187809713 0x228c28586c90be9 0x21e23c1c78710ce) (w 0x228e4098787912a 0x2e1a5c5c1dd0455 0x86c1bc4b8d8732 0x163c06a850c971f)) (q (w 0x77431e85f89723 0x27841f589d89727 0x2e5e2778526972b 0x2e6637985410e31) (w 0x87a5cdc8a30a59 0xc0a5cec295046a 0x12e435f4b9f9146 0x21425d1c43b1743))) (q (q (w 0xfac2854851912a 0x1dec3bc800c974b 0x1dee3c8880c8ef3 0x2e023c8c6f10c05) (w 0x2036277850d1562 0x2e9e17686cd0a19 0x1ae435f84990d29 0x268c1f589aa8d2b)) (q (w 0x271c1f589be9753 0x1f7e3c787de9757 0x202a40ac78f1029 0x2ddc124478f8f1e) (w 0x1f963f282489017 0x11b25bbc6cb05fd 0xdc412a485990b2 0x2eb6342860486e3))))) (q (q (q (q (w 0x7da5d7c27103e9 0x213a0fbc2f304e2 0x30c16e484f9196 0xb765c1850e8187) (w 0x18125d8c08102e9 0x1d944bf4bb38d26 0x1dd43b9800c976b 0x1dd63a488008ee7)) (q (w 0x14aa3eec8cb0fb9 0x1d944f54bb7973e 0x2eee1cb83049773 0x27b25dec4ef1701) (w 0x1d9451d4bbf863e 0x2f0e3b289989783 0x146a5e2c2c90605 0x32428f4bc78192))) (q (q (w 0x2f2e09e80c69793 0xc6421d8b9d1741 0x1c0c38c854f0ac6 0x187430d805907be) (w 0x3542c7880c9743 0x225445385fc901b 0x2f3e47a87d6979b 0x5ba5e8c54f0e31)) (q (w 0x158c38c4bd38282 0x2ace06a8ab297ab 0x1a525ebc32d043d 0xcb45ce821f0496) (w 0xc6430e861b00b2 0x2e8437786f114ea 0x2f6607783029743 0x1bb25edc397170d)))) (q (q (q (w 0x24a25eec34d0696 0x228c2954bdf86d2 0xdec1b84be1860e 0xdee02c8bd686e3) (w 0x1a525ebc55b1581 0x2e8a5f1c7190de2 0x2f8c1ef854f0ac6 0x94c14a80590e62)) (q (w 0x187418c837b0496 0xdee5d087030c36 0x8aa30dcacb05d5 0x13ec28e461d8fbe) (w 0x2e8e47a88a09743 0xbb45f1c6cb0bed 0xea407d8be097cb 0x1afc24c86b897cf))) (q (q (w 0x184c361875897d3 0x14ac364861297d7 0x2fbe2cb8a9697db 0x2c025f8c5970a19) (w 0x115a5f9c1310266 0xeda5fac54509d2 0x112a5fbc24b049a 0x16dc2984bf99706)) (q (w 0x14042d9853097f7 0x43c281853697fb 0x175c29b410f8e1a 0x2ac428645d78a76) (w 0x29d41b84ab1950a 0xdfc12a437186fa 0xf94305437386e6 0x2ffe5ca850e86ff))))))) (q (q (q (q (q (q (w 0x2c02600c8f11159 0x185a34dc6990d36 0x13a422e4c038d92 0x301e5448446980b) (w 0x21dc18386cd0a5d 0x22cc30b43079022 0x21e643c86cb112a 0x3541b48597166d)) (q (w 0x14ac43c8be0966f 0x3ec2d7830690f3 0x137c2f143078752 0x3026099857497c3) (w 0x1d02599cb330be9 0x23d43d84c0b8cfa 0x4cc604816110fa 0x2a3c4a3413389ea))) (q (q (w 0x22c20b0c9a11362 0x300443344f59196 0x13bc5d4850e8f63 0x16dc2f04867887e) (w 0x138c2f148b189b6 0x30062d985dc951f 0x285a455cbcf1155 0x23c4054bcf8cc2)) (q (w 0x604098812f011a 0x21b2046c19502fa 0x201c59b4195979a 0x232c452486d90d6) (w 0x2cde601852a914b 0x5ba1a7c13f069d 0x18d450f4bcd827e 0x1a143a04c098c7e)))) (q (q (q (w 0x303e3a08a74981b 0x14ac2fc8ba310e1 0x2e8e2f3841d07d6 0x1472608c0510c49) (w 0x12642f14c1381da 0x1e063c0800c982b 0x14ca60bc20714d1 0x1c243124c198b66)) (q (w 0x3076033844a9837 0x21e260fc75b13a5 0x54c0be4c21883a 0x21943dc850f0a16) (w 0x21c443a88f511ba 0x54e27783eb0a52 0x4523dcc5e70c29 0x111a08ac011001e))) (q (q (w 0x20cc41842dd85ba 0x21c62f386169063 0xac448c4875883a 0x13a4325845a9847) (w 0x22be46e88ae984b 0x95246ec59b0bb9 0x2fc2613c38106ea 0x17ac30f4bf181aa)) (q (w 0x2ac62778ab09853 0x1ef2615c3e508a9 0x65428547bd9066 0x10d621a8c24832b) (w 0xfdc2368b7f106d 0x256407d89d096ff 0x1cfc371860a984b 0xcc13981f8985b))))) (q (q (q (q (w 0x1cbe33d872e985f 0x10f2354c6770d51 0xf7c21d443d87be 0x10361ee840c8877) (w 0x1052282c3e10a09 0xf74207441587ba 0x10461ee8410881f 0x14e2209c3dd0825)) (q (w 0x19dc5aa45398a8a 0x2e663828b9896ab 0x1a0a061c34b0185 0x73c108434b8cda) (w 0x83e0e7820e8423 0xfda169c1d105a5 0xf5c21443f787aa 0x109e1eb84268853))) (q (q (w 0x1a820f2c1cd03c9 0xf541fa46838cde 0x1a76337869c87eb 0x17a234fc66f0d3d) (w 0x7340f345e98ce2 0x7a60e681e883cf 0x2eca350c6fd16dd 0x1c046094b6f8dee)) (q (w 0x21d631788749767 0x2eea55ac70f1569 0x1bdc6164bbb81f6 0x2a2e23e8a8a9827) (w 0x1a6a099c5a90265 0x734306469b8cde 0x1dfe3bf800c8c1b 0x323bbc7770019)))) (q (q (q (w 0x1e14015400d8efa 0xae3c6802a8efb 0x2ea3c2c79f0175 0x1f8412440bb8f42) (w 0x1e7e3f182488f1b 0x9a2124c7e70491 0x1fbc13447a18fda 0x9a63f882688fc3)) (q (w 0xb4a149c7f30525 0x1ffc16947e38ffa 0x1f9e40b834085a7 0x11b21a0c8190681) (w 0x215c23647ed90aa 0x1fc642d846c8fdf 0x11b23f9c85d08d9 0x21f42ba446d90be))) (q (q (w 0x15d643f85748ffb 0x17a23ffc89b0bd1 0x22642f44817913e 0x215644e85e89033) (w 0x1b3a2f4c8970bd1 0x234c3674857919e 0x1b3e46886ce90b7 0x1ca242ec8e90e51)) (q (w 0x23ac394485f91da 0x1ede47a87b68e53 0x1ff23f3c8f50fcd 0x23c43be47fd91ea) (w 0x1e1647887848efb 0xd023d0c8f10f41 0x23c42ba434191e2 0x215e47888568aeb)))))) (q (q (q (q (q (w 0x1eea3f0c8cb0fc1 0x225405d47bb912a 0x1ed641987b48177 0xaa3cec8330f39) (w 0x20cc134402b9066 0xa4e419829284d3 0x1e32419c8e5107d 0x23943f6478d91ca)) (q (w 0x17a647285e88fdb 0x22e23e3c8e70f8d 0x239c3bb483f91ce 0x1e7e473879e8eef) (w 0x20623f7c8e70fdd 0x23543e4481991ce 0x1f4646a87d08f93 0x210a41bc8d5106d))) (q (q (w 0x23543ff484391aa 0x20e646288388fff 0x21123fdc8c50ff5 0x23140064845918a) (w 0x9264628248801b 0x20ea3f8c8c50fe1 0x223c423483b911e 0x21f64478886908f)) (q (w 0x1fca3bfc88f0efd 0x209c41247f3911e 0x1f3641387cc904b 0x1f523d7c8270f5d) (w 0x209c41147d5904e 0x209e504801a9047 0x6a23bc4770035 0xf7400d43e187c2)))) (q (q (q (w 0x21fe4b2801a87bb 0x6a1e9c3d30035 0xf8c00d43df87be 0x11c6238801a87c7) (w 0x6a23ec47d0035 0x280400d48879306 0x22564f8801a911f 0x6a44bc9f50035)) (q (w 0x284400d489993ae 0x227650a801a9137 0x6a44fc9f90035 0x281400d48b9937a) (w 0x232e4fe801a918b 0x6a467c9a10035 0x24b400d48d19222 0x6600c84808037))) (q (q (w 0x1202009c0130901 0x74c40b4017802e 0x205e0e988548903 0x20622f4c1d30bd1) (w 0x74c3ff481983a6 0x21562398a8a8fff 0x2f92469c62f1745 0x1e9c1e348d583ba)) (q (w 0x17f23d3c397152a 0x2c3c17448e583ba 0x1ac21a48e783ba 0xd7c1b0893e886b) (w 0x18fc31d8a1c91d3 0xb34165880a91d7 0xbc417581db11db 0x195c1ff845c91e3))))) (q (q (q (q (w 0x239a488c4e911eb 0x2832473cb1f150e 0x29c400980170032 0x13a4201845c925b) (w 0x3ec180445d8cae 0x1c2c3124965872e 0x20541804217842e 0x1cb415d838a9307)) (q (w 0x1a143a2873f0d82 0x2a524d0c6590dee 0x199422d49bd8752 0x123458049d789d2) (w 0x17dc2fc866d04ba 0x268c20e89ac93e3 0x298c1f58a2893eb 0xe7c1cb89d293f3))) (q (q (w 0x28a431c8a6293fb 0x1da43b18a7e9403 0x1e9e1af87a6940b 0x186e164861b1529) (w 0x2dd2504c83507e9 0x29f2508c4f309e2 0x2d4c1754a158eba 0x2c52545cb1f15a2)) (q (w 0x9be3a2874304de 0x2c3e10182091015 0x14da05bc0b70269 0x81c3dc4b158dca) (w 0x73c0e6822a96eb 0x16f42808b849747 0x16042364be58e56 0x30c61688300985b)))) (q (q (q (w 0x143a619c7dd11bd 0x1cb43a14c358192 0x30e61038616986f 0x30ee2df85bd1259) (w 0x4c00b80191131 0x30fe1028302987b 0x29e400980171139 0x74c2fb896e9883)) (q (w 0xf945e44c43839a 0x31163de817c9793 0x311e24f80350821 0x31261ec83d50a15) (w 0x19b43f688b70695 0xacc3c687f49897 0x21863f68860989b 0x14c2627c3a305fd))) (q (q (w 0xd2a628c7090862 0xb3c6274c5384ba 0x315633885f6989f 0x315e33b829d16f1) (w 0xc1262cc6cb0c2d 0xbfa62dc28104fe 0x7341164c5d8502 0xfc43c14c5f839e)) (q (w 0x12430b47838cfe 0xa1413f87b898c3 0x31961be82f498c7 0x17dc633c8a511bd) (w 0x2842634c5e70e22 0x3124286851307e2 0x31860238c6098d7 0x306a636c8d90e21)))))))) (q (q (q (q (q (q (q (w 0x28a4536864b0862 0xeb619e83ac9837 0x1c42637c5e70be9 0x17f2638c7dd11be) (w 0x1d0a639c48b0922 0x17d263ac2f50dce 0x12442fa4c778d96 0x31d637d8c7498f3)) (q (w 0x147a63dc4310c3d 0x19f439f4c7d89f6 0x31563368c5498ff 0x298a640c03b07b9) (w 0x941164c838ec2 0x6400b888e990b 0x14fc56d4c878026 0x21444704c8989f6))) (q (q (w 0x323663882309917 0x58a647c2b704a9 0x279c61e4c9180fa 0x324e0ea85fc987b) (w 0x32563b6876713d5 0x17d264bc2c31239 0x132264cc66d0ce2 0x26426e86a3086e)) (q (w 0x641ef44dd8b7e 0xa9415587e89937 0x1a9410d8620993b 0x4c00b889e993f) (w 0x1ff2521ca430032 0x13c42854ca182a2 0x32963b28a7c9947 0x8ba60bc629182d)))) (q (q (q (w 0x1cac3a148ab9156 0x32a63468744994f 0x185a655c72b1259 0x179c3188b75095e) (w 0x13ec6284cad840e 0xa7412a4caf8a7e 0x1b8c39686250c3e 0x32c63a287430d1a)) (q (w 0x192c659c43108b5 0x1364270892c996b 0x32e63ae8a7a996f 0x1d0265dc7651451) (w 0x1d945314cbd8e5a 0x33063b289d2997f 0x3202661c75d13d9 0x4c2084c81802e))) (q (q (w 0x331e40a88b4998b 0xf1a3bdc77b0fad 0xe1c63a47db8fb6 0x29e400c8c409993) (w 0x13ec2a085169883 0x13ec2a0851a9997 0x81c4558616999b 0x323a455c6310bce)) (q (w 0x105c29d42bd857a 0x10ac2198c9a991f 0x187c14e821e9937 0xc422a429d8c4a) (w 0x105422a4ccf88b6 0x334e026845699a3 0x302a66ac0ef0609 0x198438c4c0b86a2))))) (q (q (q (q (w 0x20b6457882c99af 0x17d2457c2d905e9 0x27ca66cc3e90cfe 0x12742084cdb9892) (w 0x229c59c850a99bb 0xe5410582fe99bf 0x338e106830299c3 0x12ae25584a70c25)) (q (w 0x27ba672c4170889 0x339e1eb83d5088a 0x1882674c4971259 0x5321bdc61f06f6) (w 0x135c2f04ceb8182 0x149a677c5bb19db 0x1a1439f4cf18b36 0x33d63958cf38dee))) (q (q (w 0x144267bc6b30e7d 0xfac22345119672 0x152408487b299f3 0x5c009807499f7) (w 0x304203ac4eb09c6 0x33942984c11809e 0xf82672c59b0b9e 0x12fc21e4cfd80d6)) (q (w 0x140c29b8cff8a6a 0x3ec5424d018e0a 0x2614319898e9a07 0x1dcc41a83f69a0b) (w 0x34266018a809a0f 0x342e34481f10c09 0x18120cac3eb0329 0x13ec29b4d0d8bd6)))) (q (q (q (w 0x344626586bc9a1f 0x145a689c2631895 0xfac59a4d1589f6 0x1d245a48bec9a2f) (w 0x346627486c097db 0x143a68dc15502f9 0x44c6874b339666 0x6140c3816c8227)) (q (w 0x16dc26b85da830b 0x347627485e0830f 0x15be2b4856f0a19 0x347e0e781d105fd) (w 0x1bb2690c78b11ad 0x5f2691c6f10bd6 0x229c3de885119ca 0x27fc5c9863d1152))) (q (q (w 0x14c44c0843d1a46 0x1db45058705065a 0xe5c0cf83db07aa 0x16945094ce593de) (w 0xc0440987bb02fa 0x26ec077819f072e 0x348e16482ea833f 0x4b40cf81091299)) (q (w 0x152c2bd87050a6a 0x67e4dd82c90af2 0x3394692c5dd13f5 0x4244a6811d01de) (w 0x3492672c7050a6a 0x14d408e8ce5033e 0x15ec2be8479025a 0x30c4dd87050af2)))))) (q (q (q (q (q (w 0x146a0cfc54f05be 0x1bcc672c5170072 0x349e19589d49a4b 0xc944cf419f833e) (w 0x284a0cfc19f1a53 0x7242ee4d2b8ebe 0x34be3b289d49a5b 0x177a698c58d1891)) (q (w 0x2fc1e94d338996 0x5044b2894c9a6b 0x27544cf838b0592 0x20541a2832b064a) (w 0x1d0c39f827910f6 0x284a69bc57d0dde 0xf5c69b8d399702 0x1dac4ea4d3787b2))) (q (q (w 0x27dc69b8a0f0656 0x1e9a69bc9bb033e 0x2534495890f0562 0x64c0da81bd038e) (w 0x17744ea899f1302 0x27ec1958325065a 0x67c4fb85791a6e 0x34dc4fd419f9376)) (q (w 0x2d0a0cfc19f0ac2 0x165c6244d378ac2 0x34ee2b08d2c9893 0x2e4469ecb2905d5) (w 0x1d845094d3f81aa 0x34d60758d349a83 0x284a6a1c3271301 0x1d244668b970e96)))) (q (q (q (w 0x35161ed83d907ae 0x11146a3c63f1a85 0x177c2658d451096 0x157c4fb89f313de) (w 0xb242ee85490aaa 0x27ec0e483d507ae 0x15e40cf8a0b1a82 0x15545574d459376)) (q (w 0x352618e899e955f 0x235c3884d459a8a 0x176a6a6c7491a97 0x146a6a7c4e90a8a) (w 0x27ba6a8c5350da2 0x18e42fa4d5387fe 0xf5433e868513fe 0x1d8c5094d5587b6))) (q (q (w 0x356627585de9aaf 0x27ba6adcd5713a9 0x355c5054d5d89d2 0x35144ea819f1aaf) (w 0x1176037845c833f 0x2a661ec83d71531 0x17e26a2c42d0c3d 0x311443d4d5f8c76)) (q (w 0x35863b48a0e988b 0x358e0de81b5028d 0x31ea6b2c5b90bb9 0x31142974c7b8e12) (w 0x2602622c3d907ae 0x17403684470c7e 0xf4a036c3d507ae 0x136c6b3c0190026))))) (q (q (q (q (w 0x303637b8c0c9ad3 0x351c3884d6b93fe 0x35be06a82ea9adb 0x319e3888c670bf1) (w 0x35c60dd81b3028d 0x18fc0368c8b0e21 0x35c4095806f13de 0x18fc223406d87a6)) (q (w 0x14da6b8c3d507ae 0x7746af4d738e12 0xa726afc3db07aa 0x35d638484310bd6) (w 0x18ec4f78a0313fe 0x2604315863f0c6a 0x35e613a81f49aef 0x17428e8d711aa5))) (q (q (w 0x6cc036812b018a 0x27fc4a680ef0dfa 0x21446af8a990a56 0x235c4708a870e92) (w 0x34d41ec83d711b2 0x27da6a9c31d133e 0x150c69cc9fb1a72 0x1d241ec83d70aaa)) (q (w 0x166c2ef4d7b91ae 0x27dc2b285271afb 0x235c3a4870f07ae 0xe0c3a24d7f87b2) (w 0x283c4958d551b03 0x15244fd8d310b1e 0x19c48781c51afe 0x18fc22284470996)))) (q (q (q (w 0x2a1c1ea83d7087e 0x336c4f988e110a2 0x71646c8ad11af6 0x27bc2af854d1a71) (w 0x1d241ec83d7038a 0x350a0e2cd4311ae 0x357c6a14cdb9aa6 0x13ec28d86fd13fe)) (q (w 0x23645438cdb13ee 0x71418e899f1a6a 0x25341d48a1299b7 0x14ac4fb4d318212) (w 0xf5c07783011a62 0x4f44954d3187b2 0x143c036894d01aa 0x34d61ea83d91532))) (q (q (w 0x30e256dc70915b5 0x1d0a69cc3db07ae 0x354e37b8d438706 0x1bdc376850300d9) (w 0x1c24509871d141e 0x35dc69c8a030bd6 0x1c6c6988d3513ee 0xb246af885713fe)) (q (w 0xc9c4cf80c31302 0x20541ed83d9063a 0x2d243a48a8711c6 0x336c4f981c511ae) (w 0x236456889bb033e 0x336c4f98c351ab6 0xf541ec88d915a2 0x1b66ad819f1376))))))) (q (q (q (q (q (q (w 0x357261acd4113f5 0x178c19389810c7e 0x138c6b44cdb8392 0x157c6a389ee9a63) (w 0x1b43888c3519b6 0xffc28e406d9ab6 0x10c42748cce99b7 0x351e37c87469a6b)) (q (w 0x1d02668cccf19a1 0x260c43d4d558702 0x357629e8b189307 0x35a64ea87651425) (w 0x35de1ed83d51711 0xf6c1ec871b1199 0x5d4016812a9af7 0x12640094d7f81ca))) (q (q (w 0x158469b85e30b76 0x16ec27180129b07 0x6bc2b08d370bc6 0x281c1a2814d0296) (w 0x5340d78d829b0b 0x281c3a287430e5a 0x1d0a6c1cd850dde 0x36146c1814b069a)) (q (w 0x1bbc0cf8d6913f6 0xcac1e9806d1416 0x22a21a6c06d1416 0x35a617683d38f1e) (w 0xf6c1ea81dd0bf6 0x14d425f85368bf7 0x1c142a085349b07 0x361e37787429b0b)))) (q (q (q (w 0xbaa0d8c1b116bd 0x3545afc8cd1002 0xf6c1ec82c906be 0x27ca6c5cd291b13) (w 0x1bbc2b08d8b0a36 0x13ac2b085e29b17 0x31140c9819b121e 0x4f44a680fb0b5e)) (q (w 0x3140968d8b1256 0x626c5c399017e 0x151c29a85b7164e 0x3145038d8b13ee) (w 0x1d944fd4d8b8182 0x362e5098d8b1b1b 0x349a3d9c5470f65 0x361c36d871b1b16))) (q (q (w 0x1bbc2ad851a9a4f 0x1cfa6c5c0c5017e 0x362c4f98d890e36 0x9e4192899f0dde) (w 0x4f449583250716 0x2a626c4c9d5068a 0xb244b288130f0e 0x25340a48387133e)) (q (w 0x36264ea83451b12 0x1c6422786491a01 0x2fc37781670256 0x314382854f0a6e) (w 0x363450940bf8182 0x31438281490f66 0x36244fb80bf0182 0x349c1a2832b13aa))))) (q (q (q (q (w 0x113e3778ccc817f 0x1ece37785530a35 0x67c4dd80bf0699 0x34e205fc06d1416) (w 0xcb44c0419f8c6e 0x349e5038d30869b 0x2754509875f141d 0x2fc0368a0b0656)) (q (w 0x2fe69589d480db 0x1c0c698c6490e31 0x362e3218b729b13 0xf6c1ec82c90d9d) (w 0x2d2c69c4d8d8e3a 0x36463798ccc9b1f 0x35a66bb81dd1ad1 0x14d26c9c6550e31))) (q (q (w 0x275202bc53100ae 0xc94195899f171a 0x22d440a82071426 0x198c31589811a72) (w 0x34e64dd86491406 0x1c1427d854100ad 0x365e36b87189b2b 0x204a6ccc70517a1)) (q (w 0x363c6bb4d9b8f76 0x267c37889ff0c62 0x35de1a683251b32 0x1bbc6c7c7050e31) (w 0x34e46bb89ba9b33 0x3676593840e9aef 0x14cc25d8501002d 0x152c22d8b1d0a6e)))) (q (q (q (w 0x13e02780550e0a 0x367e38285470e31 0x363e2a786d51b1d 0x153c3828d970a6d) (w 0x10e46c7862500aa 0x1b469c8d771406 0x6bc2ee4d398e0a 0x31141cb89d49aef)) (q (w 0x311607d81930386 0x24ac2cd8d771299 0x1e1c6248b971536 0x1d746c689fb1672) (w 0x1bbc4cf89f3141e 0x192438c86f50de6 0x27dc4dd83d71426 0x27ea624c7031a72))) (q (q (w 0xcac6974d8d8ac2 0x27fa6c7cd8d1a5f 0x363c5094d9795ee 0xbcc3024c499892) (w 0x10426d0c7411b1f 0x14646d1c6850d16 0x35a41a64da58a42 0x3244cf89ff0c5e)) (q (w 0x52a6b4c43f1b4a 0x35a457b834502d2 0x3c00a88551b4a 0x267c164843f1b1a) (w 0x5a0b4ca03064a 0x178c2bc84bb09c6 0x34dc4a64d698bba 0xf5c5cb8a9b0b36)))))) (q (q (q (q (q (w 0x13d40cf834c9a6f 0x27cc4fd8d3710ee 0x2fa0b4ca0302d2 0x31140a3434d8392) (w 0x2534096859b0af2 0x283c1a68d68828f 0x36344fd8a0702d2 0x51c55c416993ee)) (q (w 0x27ec00a8a071ad2 0x27dc0b489ef1b1a 0x13a40da85e2828f 0x5a44f78147069b) (w 0x34e462489fb1b1a 0x284a0a3c9bb00da 0x51e0a381699a5e 0x21a2622c6fd19b5))) (q (q (w 0x15f40a54c498df2 0x3a428d457d8e5a 0x13ec2a18cdb8df2 0x2c963728b249a5f) (w 0x34de0a38d411415 0x1c4269cc6af07a1 0x51c6ab4d418c7e 0x6dc08381909aaf)) (q (w 0x5141d8809b0af2 0x1d0c1a28c270296 0x281c37c8d5713aa 0x542be8d3713f6) (w 0x33cc4ff4d8d80da 0x157c4f78ce70c72 0x7242ef85dd0996 0x2af4435859b109e)))) (q (q (q (w 0xf541ec83d70a1e 0x35222bec0150afa 0x356c495857d01aa 0x282c0368d8d13e6) (w 0x15f669b89fb028e 0x1d2455eccf10bb9 0xf641eb88d7038a 0x260431d8d9699e3)) (q (w 0xe0c67883270e22 0x51c5058d5713aa 0x34dc4fd857d037a 0x33c637287428afb) (w 0x352636d86e500ad 0x355e0be8d9b0601 0x35a260acc150e89 0x5450385791ac6))) (q (q (w 0x1d8c4ea4d638a92 0x15246b18a131a5a 0x282c036857d13ee 0x1b669b89fb028e) (w 0x18fc3888c8b1ae1 0x322e3ad8a128afb 0x34de26f83fb08ad 0x1b4645cc8b141d)) (q (w 0x1b02036c1471416 0xdf457b41478582 0x157c6b689ee9ac7 0x6d42ef41c5838a) (w 0x25342cd84cb1ad3 0x214454d8b9719ce 0x1c4446b88e10e92 0x157c2a489f707ae))))) (q (q (q (q (w 0x35b64dd855513e6 0x7546bd880105d1 0x1a141a886050e7e 0x35841648af70dee) (w 0x18cc50185eb0c56 0x27546b6863913fe 0x26ec2af89ef038a 0x714190899e838b)) (q (w 0x27bc6b6863f1302 0x1da44ea41c58abe 0xa6435b4d618392 0x2bdc3428b791a32) (w 0x281c2748d61141e 0x27bc033857c9adb 0x26040e3890f1ada 0x5c693457d8642))) (q (q (w 0x1cac27184db1a4f 0x281c342873f0bc6 0x14626b6c6ff1916 0x35b26c6c0ed07fe) (w 0x178a2bec1c50afa 0x19c265890f038e 0x35b64f78d7119ce 0x26040cf88b310a2)) (q (w 0x195c32c8a0313de 0x26ec2be862b0c82 0x7246ad457d838a 0x140c06348b38bc6) (w 0x35c608280df05b2 0x2b8e29c8ae3002d 0x2a6654c81b51299 0x22ca6cbc63b0e21)))) (q (q (q (w 0xd2a459c1c509d2 0x11843e688bf1ac2 0x11846b681e488c3 0x339c13184cb0bc6) (w 0x2a1c42885f90bea 0x18e438888d911c2 0x15f44ff88b313de 0x7141ed83d5000e)) (q (w 0x5c6b3400785be 0x98e3428cbc83cb 0x118626d8a071a4d 0x2b8a0f2ca0703c9) (w 0x1ac08584331a6e 0x22ce064812a8afb 0x2d42571c4ff1889 0x1740954b518b66))) (q (q (w 0x18e46b54cbd81de 0x27dc54c85e299cf 0x26045018073196a 0x13a44ff8d5f0c5a) (w 0x339e67389ef181a 0x1c441a88735141e 0x229446c82eb0e36 0x2b443c78749119a)) (q (w 0x143c437886510d6 0xf6c1ea83d90192 0x349e4f9899f0592 0x143c43588a519cd) (w 0x339e4f983d507b2 0x24ac69bc1bd02dd 0x35ec6734d5f81aa 0x2b443a488d90e22))))))))) (q (q (q (q (q (q (q (q (w 0xf646af850f10ca 0x267c164806d07aa 0x7140038d2713e6 0x34f42874ce79376) (w 0x357e1ea83d91a4f 0x35449583831ab5 0xb2467383511abe 0x27cc003899f1376)) (q (w 0x16dc0f24c8b9916 0x1dd41754ce78b66 0xd4406485e31532 0x1d0c28d84e913ee) (w 0x1be442a872b16a2 0x13f4509875b141e 0x26ec16481c500da 0x1dd66458007133e))) (q (q (w 0x17ec35f86651301 0x11840f282b70d4e 0x127461389ff0822 0x1cfc3a1867d0d0a) (w 0x131435f45fb940e 0x127423081e50bb6 0x1c441a8862b0e8a 0xaf440088d705d6)) (q (w 0x3242fd872d1af6 0x281c28d8ce50a2e 0x2f9a2fdc6f90592 0xf2c4a682a103fe) (w 0x178c2ed85bb098e 0x11840f282b70d4e 0x1d0c4fb868b184e 0x17ec37284fb0e7e)))) (q (q (q (w 0x1d8c50789d50df2 0xf6450383d70eb6 0x7143ba8a130592 0x322c4dd8007133e) (w 0x716039845a800f 0xf2e07d8b6d1379 0x126428b86e50e7d 0x189a2fdc6f9092e)) (q (w 0xf1a3bac7090862 0x113c15889f31566 0x172419681211302 0xe5c1af8d2b141e) (w 0x27544a6890f1256 0x7240da81c7037a 0x267c16485e30326 0x11cc23785db064a))) (q (q (w 0x113e4dd80071416 0x19244f7819f1405 0xe64180419f8cc2 0x284c1e5894c921f) (w 0xf641eb85b50797 0x16ec1e5492b8b36 0xf641eb892b03ca 0x34a467389f70b36)) (q (w 0x1c505844f0bb6 0x34ec05f43cb9376 0x15fa05fc0071416 0x33da227c6d30dae) (w 0xf2c38c84610e56 0x282c05f8a0f0dde 0x15fc23040bf800e 0x2fc36d86df00da))))) (q (q (q (q (w 0x67c38c40bf8796 0xc141038a030e06 0x21ec43b881509ea 0x1bd407d83a90a5e) (w 0x16d44cf8a13129a 0x12ec4fb81e51256 0xf5c05f859b19ce 0x1c50589bb07b2)) (q (w 0x24ac4cf419f8796 0x339c4fb83238646 0x198c22787189257 0x24ac0038a0b00da) (w 0x26040038a0b1376 0x1b61e58461033e 0x2fc25d832303c9 0x2604036870513ee))) (q (q (w 0x1c50589bb033e 0x15841e584e30796 0xba2003c0071416 0xe340c7406d86c2) (w 0x67e2818ada817f 0x1c1414e804f0c49 0x27ea027c64f0862 0x33320b4c00702d2)) (q (w 0x2c20f2c6f301d2 0xe1c57b40838106 0xc8e35386b88163 0x14c21e5c2210cd1) (w 0x15646c6444f887a 0x282c0038c3488c3 0x150c586400782d2 0xffc68a416981da)))) (q (q (q (w 0x19a628085348a07 0x1ba43048d790c05 0x384571492b8dae 0x26ee2cd8d32929b) (w 0xc224eac6f715a5 0x31fc2fa49ef8e1a 0x27fe172885693ef 0xf1a501c6f90a2d)) (q (w 0xc4c6ad4a078562 0x2a6600383191416 0x1052559c27303e9 0x105622a8ccf093a) (w 0x225a571ca910605 0x28d400b80130032 0xe3c059880a986b 0x31fe17f8ce10606))) (q (q (w 0x1ae25dec4231779 0x1d141bc86a5056a 0x188c384843a9917 0x8942234ccd8c42) (w 0x3222673c875083a 0x154c5604c898e12 0x33de01d81f49583 0x1b8c302879104e2)) (q (w 0x34563428af70e7e 0x85a694c3871251 0x35c3c042178bd6 0x14045a84d2b819e) (w 0xd261a4814a96a3 0x34ce26b84df002d 0x95269dca910601 0x23b41754d5b8686)))))) (q (q (q (q (q (w 0x140e37e850291db 0x63258bc107162d 0x191c10b418d8692 0x3f461f81e6842f) (w 0x1fa43f2877f0f92 0xc0c025852a83cf 0x238c46b88150e92 0x129c213434981fa)) (q (w 0x7340e8806c894f 0x204c3c38a8480db 0x358654a8d5f81f6 0x234a6b3c7f30e51) (w 0x43429b48d389de 0x35b63b189629ad7 0x258a6bdc75b12e9 0xfac2fc4d8d8ed2))) (q (q (w 0x36960e981cd1b37 0x258a6d3c76912e9 0x1d844bc4da98eda 0x36b63b189789b57) (w 0x25b26d7c67d1885 0x19f42fb4db18ec2 0x36d66d689629b67 0xc3e18789750616)) (q (w 0x36de27581c7015d 0x105c218887112e1 0x36b44ba4db9839e 0x36f6384829c9b77) (w 0x259c4b88d7512dd 0x257431f86350c76 0x1bec0b44d758c56 0x36fe5b3897882d3)))) (q (q (q (w 0x352a6e0c1d1039e 0x34841814d4b8f16 0x34860e881cf0e22 0x370e00b801910fd) (w 0x13ac2f14dc58026 0x24146e4c1c71b8f 0x24166388ba30562 0x7c4352826304a9)) (q (w 0x1a1430286b705e6 0x25c44b784e90bd6 0x18fc31a863b12ce 0x25744b189050c56) (w 0xc94190831d12ea 0x36fa482c6fb12e6 0x18fc38888e3102a 0xc8418e895d12c6))) (q (q (w 0x157c4b381d1039e 0x15844ba830f12c2 0x13b428d430f920a 0x2e7c29449058192) (w 0x31c60f88b6e973f 0xc3c4b6831d1b51 0x347a187c32512ea 0x12742074da9871a)) (q (w 0x74427788569b7f 0x163454b4dcb83a6 0x25dc1928da69b9b 0xc744b1430f861e) (w 0x131400b430f861e 0x188c25c8ccc9b4f 0x373e31a8710999b 0x3a417783691241))))) (q (q (q (q (w 0x257c0e681d10192 0x19fc1fa4dd1861e 0x73400285f90bee 0xcac4ba467f83a6) (w 0xc9c4ae4dd38c76 0x20e433f8dd31bab 0x258c17680db0f4a 0x140e8836106d2)) (q (w 0xc3c4af81cd0016 0x25bc1748b1f150e 0x7444b38559188a 0x3744187895f039a) (w 0x25ba33fc969163e 0x19c1594dd18caa 0x238c3ef8c5f1746 0x25d44ae863f0e22))) (q (q (w 0x90c11e832b064e 0x36c3d287fb12c6 0x1b417682e906d2 0x73400580050cfe) (w 0x257c42b84ed163e 0x160e881d3061e 0x744005c73505d1 0x14187895f039a)) (q (w 0x2e344bc4005963e 0x257c11ec96300db 0x144078961061e 0xbc0954243839e) (w 0x180c34481f501d6 0x17ac37e83ff0d42 0x259c4b8896f0ab2 0x18ac31f86350c76)))) (q (q (q (w 0x6cc4ae89750e22 0x250c12183270656 0x258418180fb01de 0x25a418781d1039e) (w 0x1600288d9101e 0xc641898d8d12e9 0xc0c4b04005800a 0x19fe3ad89788487)) (q (w 0x257c0e7832b0479 0x19fc4ba423d861e 0x2c6e5423d847a 0x74411e880f163e) (w 0x14187895f039a 0x1da41898962800b 0x25d2005c00512c2 0x144b0800b0632))) (q (q (w 0x2e2ae8718800b 0x25dc11eccf312dd 0x18ec11e467f8e36 0xf446d48960847b) (w 0x258c49081bb0626 0xa8c1a883c101aa 0x1e3c5d182e905da 0x8f438888e30fbe)) (q (w 0x1e2c0028977039a 0x74c0e888cd0e36 0x8f6277830f12be 0x258c4b083bd170d) (w 0x257c0e78327062e 0x1e3c17486a1861e 0x7340e8871111c6 0x2bc23d2c30f12be))))))) (q (q (q (q (q (q (w 0x2bc64b387fb8abe 0x259c039855f1809 0x143c1f2867f0c72 0x1a14645467f8c56) (w 0x18cc31c897112de 0x24840de87fb12ce 0x1db44b6867f01aa 0x1e94315832712c6)) (q (w 0x25dc4b9823d12ba 0x744466878b000a 0x13bc187895f03a6 0x19fe1a88b40847b) (w 0x2bc211ec23d12e9 0x36ac4b68dd50c7e 0x24846d689630376 0x235c176871101aa))) (q (q (w 0x7340e8823d1002 0x8f64ba830f12be 0x1e9631d8c0d12dd 0xd443d286a112b9) (w 0x7340e882e90e22 0x236438d830f12be 0x2b4440a878f119a 0x25d411e886f10ca)) (q (w 0x144bb81d303a2 0x36944b7423d89de 0x203c5c646a192ce 0x73c38d885712f2) (w 0xc3c4af81d303a2 0x2bc658482e88f4b 0xc3c4af81cd03a2 0x20043c5806c9613)))) (q (q (q (w 0x258c3d28b0900db 0xc3c4af81cf0656 0x25dc11e84ef0dde 0xc644b047a5800a) (w 0x258a11ec23d0f4a 0x2c7c57847a58656 0x25844bc8b67101e 0x7440e786db0e0e)) (q (w 0x1be4187895f039a 0x144bb823d12d2 0x25a45eb832b12c6 0x1b9428f4af1847a) (w 0x19f41f28d471b1b 0x310c2fc80c906a2 0x1e3c54382ed05d2 0x25c443a88b5115a))) (q (q (w 0x1974328896712de 0x7340e881cf0cce 0x1be4187895f03a6 0x144bb823d12d2) (w 0x1d12328caf10c56 0x6cc4b1465d86a2 0xeec06489430256 0xba407780fb00ba)) (q (w 0xc0c62f8ba305da 0x20543ef878f1a3e 0x257c0e681d1039e 0xc644b0862b061e) (w 0x156c328895d15e2 0xba2328c23d12d2 0xcac1a8896300da 0x7440e786e50e82))))) (q (q (q (q (w 0x25dc18c89610df2 0x19f411e8969000a 0x74c32888a90bee 0x257c578862b039a) (w 0x17e41f28517061e 0x7342ad86511152 0x8f44b486f903a6 0x2bc4315800512ee)) (q (w 0x31b2036caf11ba2 0x199e1748651963e 0x17ec2dd85b51b89 0x25cc2aa85e30bba) (w 0x310e6d5896c95e3 0x37044b181b315e2 0x73c18180fb1286 0x25dc11e896903a2))) (q (q (w 0x2bc60368975000a 0x146a636c0730255 0x33c637c855519e2 0xba406483511886) (w 0x2bc44078b1f15e6 0x8f44b481cd03a2 0x1b44ba800512ee 0x178a002c30f12be)) (q (w 0x724696823d8976 0x12744b1801715e3 0x21fc4908a0306be 0x3a407086e50e56) (w 0x33c43a2874301d6 0xc3c4af897306a2 0x36d26a3c5550df2 0x258403689750626)))) (q (q (q (w 0x1c8c42b4005800a 0x13a42a885e280db 0x36b631e8da49b53 0x1bbc4bb875f12f1) (w 0x142a7896a9b6b 0x195433086a09b97 0x22946e587190c56 0x144b58705100e)) (q (w 0xeec5d146a19b6a 0x22a440a87df170e 0x25844b789671b5a 0xc6431586550cc2) (w 0x1a84174854f0e32 0x1c140e681d1039e 0x25746da800512d6 0xeee187895f065a))) (q (q (w 0x8b42fc84430c2d 0x201c5a487dd114a 0x74c0e681cf1002 0x1a845e382ec8d43) (w 0x19244b7896712e2 0x2e6431586550cc2 0xc3c4af81cd03a2 0x25a42a084fb1b6a)) (q (w 0x1a86002896b0776 0x25745d1c6631731 0x25ac1dd89690d42 0x36ec1ddc7a5000a) (w 0x16cc6bf8dc28d43 0x144b58973037a 0x317c6198d968f4b 0x174028895d1aea)))))) (q (q (q (q (q (w 0x14dc09583270626 0xeec4ba800512d6 0x34841938d749867 0x3bc086810b12c2) (w 0x25d4002896b1866 0x1a844b181bb0776 0xbb406480d51242 0xc3c4af81cd03a2)) (q (w 0x1bdc4b786d70da2 0x3712619c6f912d2 0x18e46d24d2192e6 0x25d26bac3bb12ea) (w 0x90a6d2c3bb1b56 0x2b6c121c0ef021a 0x144b581d1039e 0x36e46154dab8dae))) (q (q (w 0x36ac4b8862d0bf2 0x25ac0e981cd09d2 0x25b41dd8975000a 0x22946ba89671b4a) (w 0x2004403878b1692 0x25a437b896f1866 0x1bc22c4c2b8df2 0x4140cf4d758806)) (q (w 0x2c742808da6833f 0x42c6088adb0a66 0x187c6ba819f10fe 0x25cc38485eb0862) (w 0x90a43fc00512d6 0x144b581d1039e 0x16dc60a87a48487 0x1b944908535037a)))) (q (q (q (w 0x25a458480d50db6 0xbb4002896b1a8e 0x257c0e682e906a2 0x1aa23d2c1d1061e) (w 0x12f635c86c1097a 0x18fc4b7887f12cd 0x21fe1dd89750c76 0x203c58f87a51885)) (q (w 0x25be1dd897512cf 0x1f6458f87a51b61 0x6cc095805d18be 0x347c4bc83a91286) (w 0x1e961dd897512de 0x23344a184ed19f5 0x1d843a683a912da 0xbb4566880112f2))) (q (q (w 0x73c43f87a50192 0x257c0e981cd03a2 0xc4c4b08c2b061e 0x25ac38483bb12ea) (w 0x25e23d2cdd5000a 0x20045a486150ea2 0x7440e782ed159a 0xc3c4af81d3039a)) (q (w 0x2d243a8861490ff 0x4ac02e8c5f0fae 0x73c1d489430366 0xeec4ba863503a6) (w 0x18d443f80c912f2 0x2e1a0e9c3bb12ea 0xc9c4ae81d312ce 0xc4c4b087a512e2))))) (q (q (q (q (w 0x257c1dd8975039e 0x258a0e7cc2b061e 0x34da0e7c1cf0d42 0x1cb4395892119d6) (w 0x351c4b48b0901aa 0x3241a88da512da 0x203c58f82ed05d2 0x30ac0e781090486)) (q (w 0x144b581cd03a2 0x25b20e7c30f12be 0x73c2a481d39b4a 0x103a0e7c00512d6) (w 0x138c36046a18076 0x153456d47a58d16 0x30346d7874090ff 0x30cc29a83510dca))) (q (q (w 0x1e3c543824305d2 0x74447188d9102a 0x257c002896b039a 0x1c440e7862b061e) (w 0x73c31583bb12ea 0x74c002896b0a92 0x71c27585e0839f 0x74c2a485dc8487)) (q (w 0x73a4a1c00512d6 0x1e2c6e089610e1a 0x258c002896b1002 0xba40e989430392) (w 0x6f44b1892106be 0x7440e989430392 0x736187895f039a 0x2c9a0e7c4fb1ab9)))) (q (q (q (w 0x7246b641d18706 0x25e469084e30bc6 0x25b42a485b70b66 0x25ac4bb81cd1b4a) (w 0x161dd8975000a 0x5d428c86fd188d 0xeec6bd41cd8a36 0x1bb2002c979000a)) (q (w 0x2f7406181410e5e 0x74e1ed88168187 0x1202187c3db0ffd 0xf6c2f443bb87b6) (w 0xf6e1ed88188903 0x140a2f4c4fb1b09 0x15644a645038a7e 0x67e2a6819e8ddb))) (q (q (w 0x10d2397c5511221 0x18b443844358abe 0xdee381837a8fff 0x44a131c6f704c5) (w 0x157c22e41138e1a 0x1e9e0cb87a688bb 0x340240bc62d18d1 0x15342be4819802a)) (q (w 0x61e2a281868afb 0x345203ac4db00e9 0x193464548718de2 0x170c23c85c69223) (w 0x188c36e86268b87 0x188e3188b748b8f 0x1d2313c5930f05 0x1954438407589d2)))))))) (q (q (q (q (q (q (q (w 0x18d431d8a588f07 0x34ac616850a90e3 0x133c26680611422 0x1406b8445088e) (w 0x16042c5846c9243 0x25362f38b889287 0x34124aec0191901 0x27fc287495f9812)) (q (w 0x239c33f88e492c3 0x23644b3ca8712c7 0x23624b4c6390e22 0x202a4b5c7111516) (w 0xa0419980b318c2 0xc0c11582ed05d2 0x20543ef878f170e 0x202e00282070592))) (q (q (w 0x202c115825b05d1 0x81c16487df0f1e 0xa3c3bd822a9017 0x188c103863118c6) (w 0x3184059877e8ef7 0xbb42fc8303004e 0x1f5c58f8a870f16 0xbdc00382c90fb2)) (q (w 0x81c31881dd0bce 0x7c176496d800a 0x1c164878f1016 0x13cc42d480b85ee) (w 0x314c3bf83f50e3e 0x27c40108443091a 0x202c45485f90bee 0x25b4116822b0086)))) (q (q (q (w 0x1fa43c6883b116e 0x185c65682f7000e 0x1dec2f382070c62 0x188c33781dd0592) (w 0x13e442d44f3800a 0x284442d44f98e4e 0x312c41b872107ea 0xfd6002848d10b2)) (q (w 0x216c3b984f11411 0x13cc1fa872709f2 0x17dc221848d04ba 0x1c40588a90bf2) (w 0x188c3378cad05ee 0x185c11680430456 0x142f382070c62 0x13c61dd88cc87eb))) (q (q (w 0x142a27cc1e305d9 0x20de27783eb17f2 0x53242dc0051a0d 0x5cc0ba8011035e) (w 0xdea0a6cc2f03f2 0x2c4a0b9cc3d0d46 0x1ec443a496f8e56 0x229467385f88f63)) (q (w 0x21944358b49109e 0x25c62f384ef174a 0x2b8a4b9c49d0e89 0x250a4bac78b0e92) (w 0x145d2850f1a56 0xbb41e985f892ef 0xccc19a82fe92f3 0x27c65bb86148667))))) (q (q (q (q (w 0x292a309c41d0c25 0x297464349ff9906 0x1a341c287449413 0x13a42a885da95c7) (w 0x2c7632584589613 0x2dd608581051139 0x16c25bbc63b1331 0x29dc5c4c7ef1116)) (q (w 0x10742954bdd9426 0x11b42c2850a97f3 0x3d416883029857 0x1dcc3d180d8985b) (w 0x9640f440d9800a 0x310e6a68a849867 0x29fa623c75b14f1 0x295a62fc7670ec2))) (q (q (w 0x1a942e34c698eb6 0x320e3ad8a549903 0x5c009801911a1 0x8f42ee48d1922e) (w 0x3d407e80d8847b 0x321e27185de922f 0x2352645c53d1405 0x9dc6ad4ce7950e)) (q (w 0x2bbc0b6816f053e 0x10c45fe429f831e 0x3ec1824ceb8e12 0x21242134d018752) (w 0x169c2d58b009a0b 0x1ba428f4d07800a 0x140464d158daa 0x2fce0028bf2811b)))) (q (q (q (w 0x23c234dc0050d35 0x1458748f1800a 0x1dce0028772961f 0x1dda006c0050019) (w 0x145084777800a 0x1e0600287809423 0x1dfa3bcc0050ef1 0x143f4477f800a)) (q (w 0x1fae00287ea8fd3 0x1e323f2c0050fc9 0x143cf478d800a 0x92600282488f3f) (w 0x2c02635c00518d5 0x1464e4b01800a 0x31360028c4c993b 0x23b263fc00518fd))) (q (q (w 0x1469548ed800a 0x1600281e69a3f 0x79e2ad85431489 0x37606e80e51419) (w 0x2622690c77f0fd1 0xd2a695ca3f03ba 0x179c4a685f7091a 0x1dcc3c94d3783ba)) (q (w 0x31ac2b58d668f27 0x345a635cad110ae 0x5c4654d178bce 0x351e52880190026) (w 0x11126a6c78108d9 0x18526adc4cd0832 0x20545a483030d96 0x1b026aec8e311ae)))))) (q (q (q (q (q (w 0x35b62748d678d0a 0xb246bac1dd05d9 0x1b9e3738b569af7 0x2d5e0e485490bc5) (w 0x9e613d827902e9 0x3616062857b0295 0x36962d584190a4d 0x107420f8d1f0775)) (q (w 0x3fe3bb80fe9b4f 0x36ae12582510715 0x1c2410c84390c49 0x36b605980d88433) (w 0x36be2cf859d10b1 0x35ba045c27b0115 0xf9c6a6427b86be 0x142c06980cd1adf))) (q (q (w 0x107c20c84ef17de 0x3ac2ac85189b63 0xb044c94db58802 0x1e3c5688ba69b73) (w 0x29d25d3c8e311b2 0x13a435b4dbb8eb6 0x18126e0c6750cee 0x11d46e1c6030d42)) (q (w 0x36e26e2c6790cea 0x1d9c53a4dcb8c7e 0x374e6a58a949ba3 0x109a6eac1dd0461) (w 0x238a6ebc8591086 0x1d0230ecd970c3a 0x376633a867b0df6 0x2e1a6edc6ef0e81)))) (q (q (q (w 0x18d46dc4ddd840e 0x377e33a87449b73 0x376e33a867b1bb5 0x1e44302831f19ed) (w 0x19d412786f10caa 0x1cfc6e8424f8cf2 0x11ec6a386750cf6 0xdfa6e8c47f08ea)) (q (w 0x2144118844b03aa 0x350447188e10fbe 0x19c26886790cea 0xdfe1ff8a2314e2) (w 0x37166e28dc11ba1 0x8bc10383131399 0x19c38888e30fbe 0x264c6e286571446))) (q (q (w 0x11d423f847b11a2 0x288c0338c8c9b8b 0x180c305865703aa 0x234433c86750546) (w 0x11d423f847b0586 0x43c413467994e2 0x2734521853d0226 0x111c1038417083a)) (q (w 0x23843ef8851045e 0x11ec23a871111c6 0x2944511806708fe 0xf941bf83ff0816) (w 0x264c1518dc50cf2 0x11fc23d82c311a2 0x93c5388db908ea 0x1bdc6238a74821f))))) (q (q (q (q (w 0x29741278a71021e 0x44e103822e821f 0xf3453c8ddf1b75 0x37743a88622849f) (w 0xdfe3eb878b1692 0x19e610381dd0456 0x1dec13383590fd1 0x2d2417485f712da)) (q (w 0x1f643eb8b1f150e 0xb2453a81dd0456 0x27346ed89b1040e 0xa8c18a83cd063e) (w 0x43c31885e70cd6 0x43e1278a711326 0x94c53a83711bb1 0x43e160810e849f))) (q (q (w 0xba20e5c1cb0bc5 0x77416482311006 0x7fc20b85c684a7 0xdc63c08d04862b) (w 0x19d433d86ef0e7d 0x1d846e08a508cd7 0x18ac6e58a791446 0xc420848278e22)) (q (w 0x209c1958a70988f 0x28240338dd4904f 0x18ac32586411446 0x323623f847b08ea) (w 0x19c11783150891 0x37042658a231b96 0x93c4d88c8d0d6e 0xb0c16088d11326)))) (q (q (q (w 0x29c43ad876114a2 0x19dc1518a790656 0x19d423f847b08ea 0x238c3ef810f14ce) (w 0x43e41388e110a2 0xc563028cf70c05 0xf7a23ac0f50a51 0x1d8c53c447b81c2)) (q (w 0x216223fc10f13ce 0x1de406c85870b2a 0x19ec37c873e904f 0x13ec6454a238cea) (w 0x1be427d8ce494a3 0x97c13385f69917 0x1d7c3358a74991b 0x11fc538810f13ce))) (q (q (w 0x18c433c410f94f2 0x113e02b844e88ff 0x25321dbc3b70611 0x76c118466b87d6) (w 0x29d620e8d088cf3 0x2cda034c79300d1 0x29d23c9c42501fa 0x3ec3c44b37840e)) (q (w 0x316662c82fe9a0b 0x22ca684c8151692 0x13bc542850d01de 0x36e60e387fa9167) (w 0x19ec1a88361181d 0x2c3c115467b8cea 0x1d245a48a74981f 0x370602c843c94eb))))))) (q (q (q (q (q (q (w 0x25c26e2c76313cd 0xe6453c4dcb8c6e 0x19d433b86b89ba3 0x754178410f821e) (w 0x376656582e88cef 0x77433d82c91bba 0x376e0ee82e88cf7 0x3762029c0530879)) (q (w 0x374433d4dd983ba 0xc944f389cd1362 0x299c52e832b0632 0x198c32486551326) (w 0x143a33dc10f0e2e 0xdc0fa499387d6 0x297616582e893cf 0x299e1f585851945))) (q (q (w 0x37460ec82ab0461 0x17e2430c86109a9 0x1ffa6efc1df07e6 0xf1a6f0c209084a) (w 0x8143bc4de39062 0x19741754de58fca 0x4de19d81368cbb 0xe4e1ce83930fd1)) (q (w 0x19ec538824f1b89 0x93e33d8a710eb6 0x14621cec08902e9 0x371453840318062) (w 0x1e3c32e4dc58cf6 0x29c433a871111c6 0x24ec06a82c90cf6 0x28d418989cd1b02)))) (q (q (q (w 0x93c4d886751446 0x19ec5388dc51b76 0x197603989d6849f 0x43a127c24f14f1) (w 0x1852087c24f0c56 0x19c224424f8d86 0x19ee07e87788ceb 0x1e4a49dc6d10e81)) (q (w 0x88c17449b1841a 0x22ec1a549cd970e 0x8b245dc5f50ef2 0x202e0ee85e71016) (w 0x2e944ebc3eb159d 0x28d606b87789447 0x8ba538c1d90fd1 0x29e621380430096))) (q (q (w 0x310c29380491b59 0x1c4446b874909de 0x216c2854acf9532 0xfdc2b48ca29b77) (w 0x142a6e2c83d08da 0x233263cc3f118f2 0x91e33982470fc6 0x1ee43ff84af0d05)) (q (w 0x232462988170446 0x30aa3f1cc63117e 0x31023ffc83d07ee 0xe1c593895b0b76) (w 0x1d8c27485df140a 0x379e2b588cc9857 0x19bc62a82250f71 0x1fc444285989bd3))))) (q (q (q (q (w 0x37b623385989bd7 0x37be424888914f2 0x142a6f8c671048d 0x250c2368df387e2) (w 0x19bc6a64df58f02 0x37de1038623185a 0x37e64e8830b13d5 0xb4a694c37d1a51)) (q (w 0x315c65843398672 0x1c2c32583090c3e 0x2e544dc89e305aa 0x32c216ac10f0df6) (w 0xc2c4e489bf0c96 0xb541be8b070db6 0xe3419c88cd0bca 0x105c47982df0eb2))) (q (q (w 0x1bec3a484ef0a4e 0x86c64042d5821e 0x1bec3a18b790c96 0x9fc108430b821e) (w 0x8b2640c22d0462 0x195c6b34dfb8096 0x37f63ad89ea9acf 0x8426ffc0b114c5)) (q (w 0x30cc0f4822f0476 0x1ca44664e019902 0x1f3c3e58e009c07 0xdc2702c7770efe) (w 0x30cc1164e0787ce 0xdc43e582070226 0x37fc4a04e098efe 0x8ba706ca7f1c17)))) (q (q (q (w 0x216a707c22d1866 0x265a708c0210886 0xb0c1e84e138eb6 0x385e145822e9c2b) (w 0x11b270cc6851825 0x236454383711bd2 0x37a61eb88d71692 0x386e49487631281)) (q (w 0x207e1b68249103d 0xd2a70ec019119d 0x38861788e1f84ce 0xf440b7813f0579) (w 0x11ac2cc4e238706 0x389e3b189b69c4b 0x2262714c6851b01 0x5d40358c2f115e))) (q (q (w 0x1bec6948d7f0256 0x27ac56e81bd01ce 0x22be4ef89d91252 0x161c2c28763133a) (w 0xfac2f68c4301de 0x38ae18689b8985f 0x1c6c1854e2d81ea 0x17b420b89b905aa)) (q (w 0x278c25783eb13b2 0x13bc3a485270846 0xc2e0da87fa85ab 0xb54717cd031296) (w 0x38b43bf878108da 0x2a644ef89d913d6 0x1d24293804901de 0xb561f583f309de)))))) (q (q (q (q (q (w 0x1c4446b848b0ec6 0x1d8c4ce4e319886 0x30bc3ad8e311c67 0x2364568850f0a1a) (w 0x3322617c4ef0e22 0x38c64978a2701ce 0x64c40b87fb03aa 0x8fc19a83c70696)) (q (w 0x22f419c82d30fc6 0x233405c877f0f02 0x28a2169cb490bce 0x3cc70d81bd1856) (w 0x122c54c82d306e2 0x295c3a485270092 0x295c3fd8e3085a7 0x7641b783c70326))) (q (q (w 0xb3c64e822b03aa 0x179c10388cd05f2 0x3d43bf83711042 0x3bc54c88af05a6) (w 0x17b43a485270092 0x34cc0098e1c85a7 0x6f411e85e317c2 0x26a45d489250abe)) (q (w 0x15ac2c3858505a6 0x310c27784670ace 0x238c3ef883111ae 0xfac1f985ed0e22) (w 0x88c1e342d3821e 0x1fec3dc88170326 0xcd651486830696 0xcf419a830d1389)))) (q (q (q (w 0x31ac11f824506aa 0x16642f389ed119a 0x230407a80b9084e 0x1e044218881116e) (w 0x11b442c87ed0fde 0x2d2447188311532 0x124286848b11ae 0x2b4428783eb07e6)) (q (w 0xcd6277871111b2 0x115219cc30d13a5 0x157c1b7c64b09d2 0xc345d589c90f73) (w 0x1d24293841707ca 0x17b4277871111ae 0x210e185895a9043 0x192c4aa48af93f2))) (q (q (w 0x1fec27481b508aa 0x17b445744558abe 0xcd421188211a06 0x2b44286850f05a6) (w 0x149c6218c2f11b2 0x13bc38888d70e92 0x30bc4db8c2f14ae 0x2e439988cc866b)) (q (w 0x179c211846d0f02 0xdbc53648218092 0x17b41f28adf13f2 0x6f449c48b787d6) (w 0x30ae2af87fb06de 0x2084615830d137d 0x1c4446b8a9909de 0xfcc20b848b07ca))))) (q (q (q (q (w 0x108c45b482187d6 0x208407a878108da 0x12420b848b1532 0x1c4446b87490a4e) (w 0x26dc1f98c4309de 0xcd45f78a5705a6 0x2b44287850d185e 0xb4e277871111b2)) (q (w 0x2ea419acb3b0ff5 0xee42f6831d1352 0x2b4428782d31043 0xb4e277871111b2) (w 0x341238df706e1 0x11ac33888cd0172 0xfac169867308d2 0x238c40a8a9907e6))) (q (q (w 0x1434287848b1692 0x149c02488d915a2 0x13bc38888d70e92 0x1f4470042479886) (w 0xb4e3f688590f8a 0x1f543c080f51c01 0x216a5f7c46d0f9a 0xbec7074c2b9c5a)) (q (w 0xeec3e58c2f919a 0x26e407a87810efe 0x2674277856b061a 0x1064221841d17de) (w 0x124245899d1856 0x1f143ea8e0097df 0x2fba615c4810776 0x1f7c6218a990ec6)))) (q (q (q (w 0x235c3a4852711c6 0x26e25f7c4ef0e22 0x277c4ec830d1c5e 0xfb43b18c6b933a) (w 0x1c4446b874917de 0x380619c89b697df 0x2a64024885b01ea 0x15ac1694e1b8916)) (q (w 0x381405c8c2b119a 0x1f2c2b58c2e85a7 0x1dfc2368c2b8776 0x107416980f50f02) (w 0x13bc70d84190886 0x30be024848b1532 0x109c466884703a5 0xdba702c4670ad6))) (q (q (w 0x295c5368a2915be 0x8b44db8339040e 0x30bc1f680210052 0xf9447187df1886) (w 0x235c3a48527082e 0x2fbe5f784ef0e22 0x216a617ce2b1339 0x384420e820716f6)) (w 0x16f7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,1491011),(5,9187586568371679535305),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,130868728892618215167950853),(24,972894627433619589),(39,616564870247980526487073112232),(41,1035941177416278159),(43,9076798002144061571207),(52,21763099804354644795244548),(54,15385156568508619440178),(58,8634089656273023074441),(65,62871706577752443885592712),(69,1067465272343003277),(70,389300641935207681905832873525591345864708),(88,139103590326429),(91,10404368998033204142103),(93,129660319644891343849947155),(95,8191075032088930598975),(97,41875671944170399535920279178701938843),(108,19949194611137382822494212),(110,1116979029250982008),(127,19949268407121976427069444),(135,235),(137,89464348038150891925479432),(138,963870386419851397),(153,2474681780119004701627357191184404),(155,10404369016175280226331),(163,1062977069368484009),(166,37887561961829607508515083702670434452),(169,16783410208714565355257269412828520470),(176,8302039248048467902494),(178,1866192158128120523177374324523020),(180,139102651064501),(185,616564265785070720821954609216),(194,8227964015537009361036),(195,123709488226505),(198,4503234731599910820776388678795406),(202,267426484283608800526548410404),(207,127008023060627),(216,7969898750788869718161),(226,8560262142083443769513),(229,1013428677374386321),(230,534854480019712092008292262036),(231,1139534415213011092),(232,139101979811997),(233,222108194734179),(242,136903627808925),(243,119311306784854),(244,10773348927599370608644),(251,125357010518181),(263,10847144907794660253702),(264,10847144912193109417990),(267,1040457421293019305),(268,8560329705974398263431),(286,123709555335328),(289,123709958062225),(291,228689857253927585985362827678836639211540),(292,1806001728584532012),(295,13208422760010325221414),(297,257522055762161382530610438152),(305,139103590383803),(308,130870204740245898366582796),(311,9335151508261589885102),(316,1067448230181314708),(317,11363577191111095369757),(329,130870278536229392593764366),(334,609136625549358428175966994566),(335,579423039672220842821793530004),(350,128655813984433),(361,1391929019352513414734306549383393633753921041364315133774396836069380),(362,20740721225744860033122915558404007392266153292328079207170071),(366,257517220870620737397615394824),(387,128150822743997068924469279),(389,15101141151),(391,218259904036963),(394,604186074354943536044875022504),(401,1062977069301235887),(409,1396149423549374502),(410,8301940155656889172020),(412,12147736630),(416,126035017979635242799349786),(420,13909236889828251287559),(421,1639378441399271468),(422,123709555286175),(423,75564874335441879278280861),(439,8523409190730717511876),(440,252563344724350999821138575364),(441,1053948428361777309),(444,1139539361270186141),(445,1121527164670107874),(447,89767428043307229095829545),(457,14905541226988472623148),(462,505136361888357663348114980996),(470,96114251792847536963043358),(471,1053948428495978655),(475,4989948187695199432464221724721302),(477,224307217989731),(485,9150634525732254580777),(489,2924853),(493,216060880781411),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(506,59488956659663841706005026728650768388),(507,11953940561512800755716),(518,1026937276964864197),(519,954875284611965060),(520,1026932878649892996),(521,1026937276696404100),(522,586853704731496090487578239174),(531,12027736546106405347334),(532,12027736550504854511622),(538,127008694149255),(541,963883583378350214),(542,1035941177416278150),(551,609136020754362200886062203080),(554,8301940165559205019678),(558,125909182521477),(560,125908377215157),(566,15053020595190753755202),(568,112709740839044),(570,12617996332616565317651),(571,113809252466820),(573,959376132037197956),(574,120406322233476),(575,38387195256937462955900969),(576,213861857525859),(595,12027736547755672788998),(597,13208337187768711651407),(606,1062977070844739758),(622,1040449725315408017),(632,124836643967869845626306610),(633,886396201694690895436865437737),(634,3481959),(636,11363649242107861958661),(641,125908511531209),(642,981902380739747986),(648,15827720793143261036564),(652,118761551593620),(656,1139540462594072724),(665,999917878962077846),(668,1013428127551529110),(683,9187586568371679437001),(695,1531276106215890964),(697,1270082716897075218),(698,126035018123768025208995866),(702,8634107674520226177159),(737,123160269340830),(739,1071984270166769830),(747,74357239909522245437104278),(756,1121518367436087446),(765,1139529467276435661),(771,1062977070777794724),(774,28318010464902690997973752619012672195767316824068),(777,108202919607636519910301769),(781,26296424243129542303277076),(782,36573843420999817516859428),(785,13208364209366676987945),(787,15385147564608570695757),(808,20737630312),(814,1013428676904665257),(819,4464580473187864035364),(820,9076798003793396162710),(821,881444743842984925567394422825),(826,99135754491495030974652433),(827,1387199398966370324),(828,89464347812967061796225029),(829,119989097627488584571437060),(831,16979435581),(833,1648386740299874350),(842,76171108339870595208839340),(845,314470321470415540720478142508),(846,1648386740300070990),(847,1648378493358686254),(848,954875284611965093),(852,131407076245678),(871,1927607717301207090),(883,16980476083),(886,125908377215123),(916,14905536733288342437946),(919,1031448024021803144),(930,16980476092),(932,3383639),(953,1751936540138848260),(954,8781695141207319584934),(955,1769950938648330244),(956,1787965337157812228),(957,886396201694677381888801579044),(958,126033025614159698469126149),(959,1823994134176776196),(960,1842008532686258180),(961,1139547610291798184),(962,126033542186047456325828627),(963,3514711),(964,31133308234815862091358230),(965,3383607),(966,1751958533056086060),(967,3547445),(968,9187541525778134745284),(969,886468435123296013547863326727),(974,3547409),(975,1769972931565568044),(976,126034501461787381667758092),(978,1139538264174731440),(979,26296534901074886576562205),(983,3350811),(984,12581143384562709635110),(985,9335174021313602404500),(986,3547421),(987,3383583),(988,1040455222471213252),(989,3514655),(990,3547423),(995,3219749),(996,3252517),(998,3350821),(1000,3252519),(1002,3350823),(1005,10957658747848140128288),(1006,3481897),(1007,3547433),(1008,128452353101016640017170444),(1009,555400308323673603121236482456278089998377),(1010,1783483730447679532),(1011,124826092160020613624643610),(1012,1819512527466643500),(1013,1842030525603495980),(1014,14352044320389790793794),(1015,14499618272979467206722),(1016,14794766178158820032578),(1017,14942340130748496445506),(1021,15101141152),(1022,124826092304153396034289690),(1023,4549814825290597214354594864633513172867235844),(1025,2531625),(1026,160950945671151468505186172948),(1029,589428548463732511108972005697780283940902),(1030,38386973832974677473402909),(1034,3547447),(1035,544994935452770340),(1036,75264118746180302954217619),(1039,307041168638452088749129302044),(1040,7120898128796514295860),(1041,3350845),(1042,3350847),(1043,17614157418716658088526419101206233092),(1046,2941249),(1048,3547457),(1049,3187015),(1051,257522056942897136030431387656),(1052,3285317),(1053,3318085),(1055,3219821),(1057,123708548038686),(1058,3285319),(1059,3318087),(1063,3481929),(1064,3514697),(1066,1139531116745236680),(1067,1878068121400131634),(1068,14610298737421724516418),(1069,247610980104290664207699984388),(1070,14757962780698666025018),(1071,15053110685878018850874),(1072,262472305868950137102397882384),(1075,841868142126996347231526092820),(1076,9002984002601856114889),(1078,128150748948012475185659933),(1080,1035953266741813289),(1082,13208332683068834390054),(1084,2109625640725028670359478737354774),(1086,3318109),(1087,1040449725517078678),(1091,756685010740740136),(1095,1026900988382969956),(1097,3514721),(1098,900800198816596040),(1099,954843394345042004),(1100,864771401797632064),(1101,1134987379439861884),(1102,80273342496894),(1103,963850593599782998),(1105,2810167),(1106,3481957),(1109,31133566412661804285370376),(1111,8412728676802651267102),(1112,1013428677844263072),(1113,6937425948963483173411686378561621),(1115,557132864155530977117333004357),(1116,819735405523927094),(1117,3969701442674456415904330652360672586038820868),(1122,1035908187637710950),(1125,1008886589873487968),(1126,1860053722890649650),(1127,810728206269186100),(1128,981897982155816976),(1129,31133566489239492302766102),(1130,881506399244266231986032812052),(1133,3088705),(1134,123709554950239),(1138,107598382910851808959569961),(1139,126034354072493372836585513),(1140,1134992872366907445),(1141,1026930674324283433),(1142,51177427936563469212387987540404125700),(1143,3416445),(1144,51177427936563469212387987541813526534),(1145,3383679),(1146,8449581680390435315848),(1154,1098997070629068821),(1159,11437553318590417354774),(1160,9335115479467456536733),(1163,215421516141055859897210675204),(1168,31060567259791251540050830394205915729809016954901),(1173,70126147096801536703266948),(1174,1117012568181407864),(1181,1139548161256030396),(1185,123314344747336099095494722),(1190,107598235332395619655786537),(1198,8634058124478226407589),(1199,1035937876733272169),(1200,8458606640825314068308624958464037),(1201,1032549596496473782450599141417),(1202,11437373174605322534943),(1203,126039851215756279643807785),(1204,76469022657594832114327593),(1205,36573843348953219870400532),(1206,1002839641639843438053548269609),(1207,139102919237789),(1208,2109625644956638050465994297081897),(1209,139101979844796),(1210,15237433991081509568534),(1211,3791270980257251462960290220463081835398078470),(1212,257522057164172478927826354196),(1217,1544768760739938326),(1225,12544240880419607224340),(1232,76473007636265341965115548),(1240,108211478896886720403791879),(1245,123705796321361),(1246,11437553330685045284895),(1254,6288309566936781686715703032684585),(1258,1139538264443338948),(1259,107598235323379625314820132),(1267,810742502202318997),(1271,7932955736241568268438),(1272,886458763938104537795170590758),(1274,8486403092793753395252),(1275,881489781753752353368714264644),(1276,1026930674659663941),(1278,100059920719903),(1279,125359358943332),(1280,1026930674659958889),(1281,1139529467276443844),(1282,16912425025),(1283,96716463925156081215733777),(1284,1026940575633997924),(1286,1116972980930379896),(1288,262468981064678267941168398340),(1290,136347831435361),(1297,881516070503235680685217357860),(1306,119989023840511190087385094),(1313,981902380337037398),(1320,1139534415213011140),(1326,1387141674538803236),(1331,12544348975607361216585),(1336,122105418945716624359235621),(1338,124825428261900238379884582),(1340,6612798422729536300421297610293289),(1344,12618036868861838114889),(1345,12618036870511105556559),(1346,1540282755446382614),(1347,3416421),(1348,2810185),(1349,15384967400829514850324),(1350,65892360838755939798630540),(1351,123709555318944),(1352,1540282755446104086),(1353,1396149973036736534),(1354,11437373172956055117855),(1355,1531274456680013844),(1356,67),(1357,12617964806318856790047),(1358,8053588008),(1359,1067452076055625780),(1360,134702322122872),(1361,139104798802156),(1362,9297884160865784561694),(1363,4295393320),(1364,119305065365576),(1365,136903761068104),(1366,119305065463880),(1367,123709354033333),(1368,3468402264857574031380),(1369,810740302977540228),(1370,16710631464),(1371,106113677393950),(1372,123709958062281),(1373,28412966877263664068984852),(1374,103371459584749450016997446),(1375,1139547611433074904),(1376,1121531562716569813),(1377,12147687464),(1378,1121530463137759433),(1379,119303454769224),(1380,2941271),(1381,2548021),(1382,2287643992259098345492),(1383,2454429081982990357641964999057412),(1384,3416405),(1385,9335151507164830122180),(1386,73753182891143743537709225),(1387,4295409704),(1388,11400380605617169367072),(1389,8523368657784919367830),(1390,977386678698704960),(1391,119305468117064),(1392,8053489704),(1393,16980025517),(1394,8412724170455587283040),(1395,869283249371987996),(1396,85766202261532),(1397,1396146124410445839),(1398,972894631259349140),(1399,8191070527389791600782),(1400,123709555335361),(1401,1387138925356941332),(1402,136905640345652),(1403,16980418748),(1404,139104663568468),(1405,139104663273524),(1406,99515802566740),(1407,81922072674356),(1408,262470492037476332793191841836),(1409,139104663568436),(1410,968384434159108228),(1411,139104999710901),(1412,123709958037705),(1413,9076901584935490994326),(1414,1098997070764351636),(1415,2150190453584585897409895756611588),(1416,139104999669941),(1417,139104999612573),(1418,9261373529272213880982),(1419,7969709598504874213511),(1420,1139529467276443796),(1421,756693258620698654),(1422,8523368650087532626056),(1423,3416373),(1424,7181090856),(1425,11342381110),(1426,16980271292),(1427,16980222140),(1428,2793781),(1429,1535756613347213332),(1430,25692699239112873404039188),(1431,25692699239113973116993556),(1432,119305065381960),(1433,267426484283635822124312592404),(1434,257522057164249056065618214932),(1435,7261949420530040974526888299388969),(1436,3514709),(1437,810736450055700532),(1438,88521222914112),(1439,88521222914078),(1440,16980082797),(1441,123709958062239),(1442,8302007697010540576904),(1443,8302007728899599098006),(1444,3383655),(1445,2941285),(1446,1139541563179573456),(1447,13171443699621292458022),(1448,1139534415481462938),(1449,1531270607113969684),(1450,131407076188334),(1451,123709488234689),(1452,139104798802108),(1453,9335174031760237985980),(1454,1391646373409366038),(1455,36875853429412795251048468),(1456,136903425425460),(1457,16710549556),(1458,136903425425462),(1459,11437553318590417354790),(1460,1008928926440472731),(1461,554661822473859659052858130574),(1462,11474298200046573240342),(1463,9335097462319832473764),(1464,1387154318989631508),(1465,1121530463204991192),(1466,118207634505854),(1467,756674014751826021),(1468,1139539361270243502),(1469,27038940069584979865303311522569000223425096204294),(1470,1387141674270367780),(1471,2150183033198643116711202311913476),(1472,12618144956902162448454),(1473,2793801),(1474,9224371956382669463709),(1475,1396149973036736550),(1476,2555846082366163931527589801771038),(1477,89464348029142593159110694),(1478,11437553318590417379366),(1479,76473192207287221424021661),(1480,12544222866021097578525),(1481,107598124629397786098835497),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,136904768676053),(1485,1400671166997774358),(1486,100067437764742),(1487,28412966863738020437475350),(1488,9002984003701568995476),(1489,136903627808937),(1490,12544240884268099321929),(1491,13909259409475521249300),(1492,8412616116498780954676),(1493,8412616117598292582454),(1494,9335151507164830122148),(1495,851279296895164548),(1496,6936696433976766767237),(1497,972894631594852533),(1498,864783495955488808),(1499,26297162157928486757777430),(1500,1135012667737473121),(1501,11437373174605322436639),(1502,103367843513969610435764303),(1503,136901345394752),(1504,116554742792257),(1505,92365486825512),(1506,1396146124611698710),(1507,1098997070630109205),(1508,1098995421160185877),(1509,63475173286816934754680979),(1510,6936818032816711508116),(1511,1121524414547656776),(1512,1121531563521933527),(1513,8080520668986331078804),(1514,1121531563521933513),(1515,136905708339413),(1516,1396198901304148006),(1517,11437274089915827929119),(1518,38084705520614419095715870),(1519,7084252354570109820981),(1520,1013428677173125280),(1521,13134568226422339821604),(1522,1139531116677685405),(1523,314463067140644518311135330335),(1524,130857454641328),(1525,7748766872050519959116362566647870),(1526,124825649627337670324174870),(1527,17539368987352351688046066584267557113498467467305),(1528,12544348966810663952413),(1529,2150128559605231334346751075393563),(1530,8302003217603390636168),(1531,105565935476894),(1532,12618036865013211799574),(1533,74357239914028594649227462),(1534,9076811514592278274246),(1535,841868142865338988141386137620),(1536,1013430327178879136),(1537,13208337187767704928294),(1538,8560302678878136598664),(1539,12654934849062871531528),(1540,1035937873579024425),(1541,1139548161053663293),(1542,139105000005820),(1543,3300654586388159899674493626128887334977028100),(1544,9076843046387410083975),(1545,1139540463466348708),(1546,9335065929974206136480),(1547,41211057931422660685249863994376003623),(1548,8302021240249378193558),(1549,8338896686504523645000),(1550,99135754491495030840434705),(1551,100063947726902),(1552,2109625640725028683870277619466262),(1553,9150233644881339097129),(1554,9297978755151536250903),(1555,1139539361538744494),(1556,9076870068535266418886),(1557,20742045468776015993021119751741590577903391738340610614034436),(1558,1396163716931960851),(1559,105557411676212),(1560,1396149973036482579),(1561,10773348927599706152964),(1562,981901280825409620),(1563,139104597016763),(1564,108202698242201285109932073),(1565,9150589481488032718968),(1566,981897982156210240),(1567,11437229051169969717255),(1568,119860593524862),(1569,4464580491881843695638),(1570,8449581680390569533588),(1571,1026932878649893001),(1572,9335025395928628043977),(1573,37480722203628425615786028),(1574,32038895664264827462058000),(1575,1396185707433091110),(1576,8523395679932775022793),(1577,1639378441399271473),(1578,1603340298196131876),(1579,1139542110049312935),(1580,886458763716739087169086742566),(1581,1396146124343336982),(1582,11437229051170506792998),(1583,16912425057),(1584,13208337187768711176199),(1585,13208337187768912715823),(1586,76473560971027511392895124),(1587,4464580495730872451108),(1588,123153691910240),(1589,6937059482441644921512380449947700),(1590,7969898756287098962068),(1591,13134568226422474448964),(1592,9335097462319832539309),(1593,13134550210374026240036),(1594,1139514071965794452),(1595,13134568226422339960883),(1596,881516070503235683983752314957),(1597,8781695141208057897161),(1598,1098996520874180756),(1599,3456759802610970310560007358970267057571020804),(1600,6004321182859828938078344638955526),(1601,1135030259923492960),(1602,89464347758918367367462917),(1603,123709957972128),(1604,1040449725718405270),(1605,1139529467410686085),(1606,13134550210374361653293),(1607,9076798001593969721415),(1608,386605299826214757733571640212996665507844),(1609,13134824933800324931652),(1610,138551350992993),(1611,106114751381520),(1612,1603340298196131908),(1613,70730204196258027646017668),(1614,14905446628855839596585),(1615,9076843046387410460847),(1616,8376937252090876889603288491859989),(1617,1531274456948449348),(1618,136347495702593),(1619,139104597270716),(1620,16980082861),(1621,9335183041156771053688),(1622,13208332683068297371689),(1623,1040453574143418569),(1624,626472017819373796635119763644),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,1135043454063018081),(1629,109957672927297),(1630,972865490374549513),(1631,125351037247553),(1632,100062068219958),(1633,105561505669184),(1634,70730573144651400432124101),(1635,2941239),(1636,1139510222534189204),(1637,1121530462063993028),(1638,589329584920792349826102902918),(1639,8560262142083443769477),(1640,574473094970082798742581878982),(1641,65289669010057028514799751),(1642,1396198901773951014),(1643,1121531563521802441),(1644,107599010100150317097787465),(1645,1139529467276443805),(1646,1067478469435760772),(1647,1607835650211070020),(1648,11437445232199360462895),(1649,11437445226701466550279),(1650,1098997070630109317),(1651,1032535084037082625523725967380),(1652,9150566960191495512184),(1653,8523409192380991725769),(1654,8302034751047723458720),(1655,8302007724501753921695),(1656,1139534415078588564),(1657,16980590821),(1658,16980418779),(1659,887308094182588581),(1660,99135754586077220420763656),(1661,1108009217821393055),(1662,950370032092782724),(1663,4990042280206309504225034221305990),(1664,11437553330685045162015),(1665,12617996332616766644255),(1666,31133308234815862091358239),(1667,2576128491667288936085707345477676),(1668,1072180899449401205105204060198),(1669,9003056068993060610221),(1670,9003074085041173471396),(1671,9076770979996407218326),(1672,130857722839121),(1673,37480722203628425615786021),(1674,124808865546388),(1675,257522661737839327822798422036),(1676,1062977070509400240),(1677,5801001907481576369783034735730710),(1678,1013431976446206112),(1679,15089819494550180372486),(1680,262463237744553761983627837444),(1681,1387141674270367764),(1682,1121515068766961797),(1683,25692699239116721896177684),(1684,1139514621720789020),(1685,8412679160296561352741),(1686,123709958062273),(1687,139102651064477),(1688,1121531563521925336),(1689,8634089656273023344775),(1690,70126220946839223790018693),(1691,7383678546517717019819654160678953),(1692,8818611126460476784800),(1693,103374594981762692249214998),(1694,1535760461839351828),(1695,29319587441475446460792861),(1696,206716306792489),(1697,1139548161054351517),(1698,74357719601440902302261449),(1699,1008926177124515936),(1700,1130525566757953671),(1701,20871848040),(1702,262470492037476332790507159556),(1703,123709958054089),(1704,67103352950442793689596052),(1705,1139548160047718557),(1706,9335178535360133603501),(1707,232751467765222564116929134614),(1708,123709957603473),(1709,99135754568063921825587268),(1710,113945317250806005604073494),(1711,11474298200046774444063),(1712,28412966877252667945951263),(1713,139103590424757),(1714,1013428677843878047),(1715,1139536613766406320),(1716,123709957996703),(1717,9076770979996205891767),(1718,9335097462319765594288),(1719,17614096571487847391846150224063021060),(1720,118209647952019),(1721,8523368657784919343254),(1722,11363649242107862130708),(1723,1013431976445862045),(1724,1067452079008948356),(1725,11363649243207575085076),(1726,123709018079327),(1727,7969840204543939494021),(1728,139104060186781),(1729,9076770979996205965462),(1730,116010960257179),(1731,139105000169660),(1732,136905574113496),(1733,1121530463137865944),(1734,1130537661184376980),(1735,73753182904656193364926645),(1736,136903627808916),(1737,1121531563521908952),(1738,1121518367436087431),(1739,206716307021865),(1740,1139547610493419735),(1741,107598235323386772274618404),(1742,9335007374382420426884),(1743,1121530463204942039),(1744,626473226745202418463415222453),(1745,1139541011276013700),(1746,12618144951404268740681),(1747,2028486098790218399601680219283477),(1748,123709353959584),(1749,864795044384989340),(1750,19949194611138482535448580),(1751,119687567288493311217205314),(1752,462804790350073675779050220645598882185245),(1753,13135149190774271000612),(1754,14295834757),(1755,1013406682913554568),(1756,15101141137),(1757,462800636228615779887016488839898437042180),(1758,574474002033395896488501248134),(1759,1067469673342738564),(1760,1035941177416278183),(1761,604186074354943536047022768328),(1762,555397317154975466006884425784626829082628),(1763,123709554950289),(1764,15101264017),(1765,255046176864326375480163336233),(1766,12544348973408069525524),(1767,206716307038249),(1768,89464348029149190027550728),(1769,36573843357957120254713887),(1770,89464348029142593159110664),(1771,2150187984958800258232302042628102),(1772,11474329710398611537961),(1773,11363649245956354228265),(1774,11437445230550093045801),(1775,107598235323386772274356229),(1776,108203325431501441642864647),(1777,15975173135897138167840),(1778,17613609726801645310645872814238875652),(1779,15237452008780970213426),(1780,305336283823982144756312752356105744825891931329445892),(1781,2515281263158786803703400460992540),(1782,105181121531399714988720156),(1783,37271592431024742972193084475093835429611324121116),(1784,124836348752399673659392018),(1785,12544240884268099321933),(1786,3791270980257251475340597455278065041350377476),(1787,32704555890997843541900107150508521062232009785348),(1788,1135006620221702198),(1789,89464347894028006462652423),(1790,1135012667737448512),(1791,1139510222064173156),(1792,8456159284),(1793,8377635459945621024145679254503474),(1794,68623464335791973149101133386507239430),(1795,16949381144215908341804923156946796548),(1796,221502997016559089918075834167429225614762821153767428),(1797,1139510219983585308),(1798,815220810108928028),(1799,6004316231099598000573751083728900),(1800,247610980067397176060280905734),(1801,1134999473597915176),(1802,869299194304921745),(1803,89464606297067675128766472),(1804,139103590449316),(1807,1639378441399271485),(1808,901313440463150630997365915668),(1809,626468389160148859258366304404),(1810,105181121580940961096761372),(1811,98964167204916),(1812,139103590424733),(1813,105565263495222),(1817,864790093025452084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724366,get4 s2724366 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724366 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x386e1f684191a99 0x143a70ec55f0361 0x2364568850d17de 0x2fbe12384ef0e22) (w 0xc744d483351345 0x149c20e83358772 0x13bc38888d70e92 0xfb420c82d29c5b)) (q (w 0x1f7c46b84ef066a 0x124245871111c6 0xee45838df885a7 0x38be189899a866b) (w 0x1204466871b066a 0x38441fb80b9106a 0x38b416980210886 0x1d2429380490916))) (q (q (w 0x310c277871111ae 0x295455287fa8173 0x1d6438d8b07144e 0xbec7028dd7095e) (w 0x216c014822d05fa 0x2dec70883b911e6 0xb4e245804901ea 0x386c3c0877f1855)) (q (w 0x2dec70884ef07da 0xcd6245804901ea 0xb4c4d484551345 0x340c07a8b7b066a) (w 0xf9447187df0172 0x149c02484170916 0x13bc38888d70e92 0xc7471740b99886)))) (q (q (q (w 0xcd618e89b685a7 0xcd205cca990172 0x143c5f780b90eb6 0x1c4446c8ad10a1a) (w 0x29da05cc24709de 0xc744f242478ec6 0x2e44d7824708ab 0x108c1018b008173)) (q (w 0x2a9619b88cc848f 0x2fbe3b0876d13d9 0x2e45f787610669 0x31d433e8c928173) (w 0x16546a64c2b8e8a 0x3322649c0d30b0e 0x24a400e80b103f2 0x276420c8c93159e))) (q (q (w 0x340c4a581b50ff6 0x27ac1868ae31372 0x1d8c3ad89e513be 0x12405980c91532) (w 0x1c4446b87490a4e 0x32120fccc4309de 0x941184c85803e 0x7e405c4e05803e)) (q (w 0x1064430844a83f3 0x37fc1c38c2a90c3 0x6c45144dff9282 0x164c2c2886115be) (w 0x29dc53f891d12b6 0x19cc33888cc8363 0xac46ff81b08ce3 0x2a64567801f1c0a))))) (q (q (q (q (w 0x310c07785090192 0x236454388e30fbe 0x13bc29388e110a2 0x235c3a483391a06) (w 0x1fec51441b18e22 0x256c64981b50832 0x240a339ca5714ee 0xeea430c1b5038e)) (q (w 0x324c3f281d90846 0x1ca4338822b119a 0xe3c1ca82f905fa 0x5740ac84ef078e) (w 0x1de43c085970b0e 0x12405980d30efe 0x2cc681867282b3 0x13bc3a485270092))) (q (q (w 0x2a64621871111ae 0x7e44f683390362 0xb7c18e815d8172 0x7e63b18e2a8363) (w 0x19ce2f687fb1729 0x22ca394c9df036a 0x142c02e844315ba 0x1d2429388d915a2)) (q (w 0x386a481c4ef11ae 0xeec1f388cd0e46 0x8b41038c6b05f6 0x238c3ef87291866) (w 0x1e0446c8ad10a16 0x149c024877f0f96 0x240c4f28c4309de 0x1d24681894b036a)))) (q (q (q (w 0x1ca638889df11ae 0x119c391869f0eb1 0x386c16a83f698d7 0x9c0598781107a) (w 0x6c446c8ad10a16 0x1d2429380491532 0x310c38888d709de 0xb564f282df0172)) (q (w 0x31ac16a845f1c0d 0x8bc089820105fa 0x252c0da89030e52 0x1cc43c088c913be) (w 0x12447981f91a06 0x142c0138a990a4e 0x1f7c0d888d915a2 0x2e462180b311c6))) (q (q (w 0x235c3a484ef05be 0xf9c23641b18e22 0x6c63b181b085ab 0x6c4394c7631bf9) (w 0xa9e15387e48363 0xb6417f814b017d 0x75417a82c705ae 0xc740d840bf8456)) (q (w 0xb5e3ad8a268363 0x386c10082fd18d5 0xfac1f3841d1c1e 0x232447988e30fbe) (w 0x1243bf87cb0f02 0x1c4446b87490a4e 0x29ca481cc4309de 0xd741784dfd8eb6)))))) (q (q (q (q (q (w 0x6c47194e0783ae 0x75c12d82f09c57 0x32040ea8c129c5b 0x2ffc221841d0d0a) (w 0x2ffe1f284ef13b2 0x34dc02e825d0461 0x115c4f181dd11aa 0x157c274836f07ee)) (q (w 0x1f7c3b18bff087e 0x105c54388e30f1e 0x143c24583e50e62 0x20f446c8ad10a1a) (w 0x1ddc3e78781117e 0x235c3a485270092 0x2ffe62184ef0e22 0x2ffa718c76313c9))) (q (q (w 0x2bdc4f04bff9532 0xbac0ee83510ec6 0x1e3c5ff82cd05da 0x31aa5ffc71111c6) (w 0x183470d82450746 0x75c464885b16f6 0x3d4579878103ba 0x1e3c3ef88150592)) (q (w 0x149c02488f311c6 0x122c62188d70e92 0x2b44277850d0a1e 0x277a635c71111b2) (w 0x31ac5ff8e338ec6 0x2bda5ffce311532 0xbc44f08e3186a2 0x2ffc0ed83f30ec6)))) (q (q (q (w 0x2b44471878f0a1e 0x2ffe38884ef11b2 0x190457b8b8f0c49 0x278c4f0870b0bd6) (w 0x1fec4ec841d12d2 0xdb25c7c10f082e 0x2a1c2fe88e704ce 0x149c2848b8e84cf)) (q (w 0x1c4446b84ef0e92 0x3544948b3d1372 0x86c3528628971f 0xde436d86e313c6) (w 0x2e5457b8cf3083a 0x43c20b87fb13b2 0x24a459e8b8f0a16 0x149c46c8ad11372))) (q (q (w 0x1c4446b84ef0e92 0x2e3e5ff876301aa 0x386c6d387231199 0x33c27783eb07ce) (w 0x1c3c17b832e97ff 0x2e3c7194e358362 0x1a7a5c7ce2b1c6a 0xbfc3ac8207095e)) (q (w 0x9141d182cf0e4a 0x149c22189029c57 0x13bc38888d70e92 0x22cc02e8e089207) (w 0x268c1fb855f08be 0x1e0441e88211206 0x1f7c54c8509004e 0x12446c8ad111c6))))) (q (q (q (q (w 0x1c4446b87490a4e 0x310c05989af09de 0x26a41dc8b3b1c5e 0x20860d88b8f0172) (w 0x324c20c87fb1345 0x149c0248a991b5a 0x13bc38888d70e92 0x22ce62180b3135e)) (q (w 0xe0c1e88279075d 0x381449282a31b02 0x208428588b301a6 0x3247178d03128e) (w 0x13bc05c89a91676 0x2b4447187df0362 0x1c4446b874911b2 0x20860878b8f0772))) (q (q (w 0x22ce0ee8e2111a9 0x2bcc481c1db18d5 0x1d641428e16924b 0x233416587e50756) (w 0x32041dd856b03ae 0x216c708841d1c36 0x238c3c787df1166 0x143c24588f3150e)) (q (w 0x1de446c8ad10a1a 0x1ddc3e78781117e 0x235c3a485270092 0xa1662184ef0e22) (w 0x3fa1d5c3131395 0x149c0248a99050a 0x13bc38888d70e92 0xc4c4e342859886)))) (q (q (q (w 0x38161a88c6b95ee 0xb3417682eb03ba 0x1cc4471878f050a 0xbc2142c7110756) (w 0xa140ed83f31c0a 0x13bc28788e30f1e 0xa1638888d915a2 0xb2457986711205)) (q (w 0x235c54c84ef050a 0xa1638888e30f1e 0x4ac189855f1755 0x314c40b49038392) (w 0x240c02e8c810462 0x1c4447187df07e2 0x7744b185ed117e 0x1cc438888d9150e))) (q (q (w 0xe0c1898926902f 0x205c06a890398d6 0x33c06b87770f9e 0x149c02480c91a3e) (w 0x13bc38888d70e92 0x320240bcc4301de 0xa124b1c443083a 0x1a240bca99102e)) (q (w 0x31ae1188bab8152 0x99654c825b04ca 0xdb41d187250eb1 0xdc425784b104ca) (w 0x2a643bc881d094e 0x25a61f58968895f 0x7741fa82e9095e 0xba2702c2c90e62))))))) (q (q (q (q (q (q (w 0x1f9404981d704ca 0xdc46ee83a70746 0x2ffc1fb845f090a 0x1de43cd8d1f107a) (w 0x19c454c80cf01ae 0x18323cdc4ef0592 0x385270bc2c903ae 0x1bdc4a98913075e)) (q (w 0x2334033871b0e86 0x8ac10383bb095e 0xdb412b825b0462 0x38ac70b82e906a2) (w 0xb240d386711c0a 0x1f0c40e88171a06 0x347c3bc88491192 0xa1406a80d7019e))) (q (q (w 0x1f7c40a8a990392 0x2d24471879d0f1e 0x1d24293804911e6 0x310c277871111ae) (w 0x20845c783b90e62 0xc4c4e24285821e 0x1e3c54c8925102f 0x3816527871111c6)) (q (w 0x159270ac1dd1c2d 0x81c09584af087e 0x96c118822b00ba 0x69c70a82e906da) (w 0x205c68182c91c56 0x232459e87c3103a 0x347c49a87791092 0x32406a80d7019e)))) (q (q (q (w 0x20841428a4f1c0a 0x1c3c3988b8f0772 0x3bc54c85230a0e 0x1e743c787df102a) (w 0x149c02488f311c6 0x13bc38888d70e92 0x1d6c4da42859886 0x6c614281b11043)) (q (w 0x1d6c5c7c31313a1 0x385e2c3836c9c0b 0x2162702ce050e51 0x1e3c4924e218e46) (w 0x3812492c71111c6 0x16a717c2851c6a 0x4f4040889b012a 0x19c48d816f02ea))) (q (q (w 0x1740ff8207095e 0xdb412d82310456 0x38bc0e483b9034e 0x1d6c52a8959127e) (w 0x38ac70a82e906a2 0x212446487c3103a 0x35406b8d1f0ef2 0xb2407a89250192)) (q (w 0x6c46fe8e051a06 0x149c20b8049050a 0x1e3c3ce874911e6 0x235c07788150fbe) (w 0x13bc3888c4311c6 0x1f44640405b9532 0x20611687e5048e 0x2565418a8116fd))))) (q (q (q (q (w 0xbf41b6825b0455 0x1d8402d413d8732 0xf9470c8a6280b7 0x386c2c281b194fe) (w 0x122c0ea81dd10b6 0x1cec459885a848f 0x1f3c12382f112c6 0x2a643c08777117e)) (q (w 0x2a1c471878f0fbe 0x2b44286850f0916 0x1d24293804911b2 0x310c277871111ae) (w 0x29fc57b8a62848f 0xbac0ee83510e76 0x385a142c2cd05da 0xf043c680811036))) (q (q (w 0xb2c39d8e2d04fe 0xbb4178822d0462 0x2a6412381db0042 0x149c14280490916) (w 0x143428788d70e92 0x1e3c27788d915a2 0x310c38888e30fbe 0x10641fb424794ee)) (q (w 0x220444287ed1072 0x74a142c48b0b32 0x12be20c841d0fe6 0x2dfc41a84230901) (w 0x1cdc46684af07ee 0x380a240c48b050a 0x1cee20c84af0fe6 0x91e02d82470171)))) (q (q (q (w 0xe6c034819b078d 0x1de464e87e5045e 0x1f9a3c6ca990efe 0x74c308878d0722) (w 0x15ac2b688cd1b4e 0x2a64067877f09de 0xb940eb81dd01ae 0x33cc531456d85ce)) (q (w 0x1f46466871b14fe 0x1fb63b484ef1b4e 0x1e3654c8b0f0f19 0x6f452587fb1439) (w 0x8f241cca4b126e 0x25046208adf037a 0x20e4679872b14ae 0x24960de87fa910b))) (q (q (w 0x221452a893f144e 0x15b42cc84830fda 0x235c06a81dd05ca 0x1c4447187df1062) (w 0x222406780d701fe 0x1da454c80491a3e 0x1cb41db89d28adb 0xee45318cf30db6)) (q (w 0x7fc108827d14fe 0xb1c1658c9d0456 0x15ac42f43b78ed2 0xedc17488cd06a6) (w 0x235c277841d1b4e 0x1c44471878f0fbe 0x1ddc3e7877f1a3e 0xede3b480cf01ae)))))) (q (q (q (q (q (w 0x33cc36d830913a5 0xf1c1c68a7f1072 0x8ac03481ff0336 0xb2c1718c9d0462) (w 0x1dfc3ef8831058e 0x37ba3f6c7691532 0x8ac587837108be 0xba41e0835d06a6)) (q (w 0x35c06a83b70fda 0x238c3c787df019e 0x5dc54c8d1f0e22 0x387c47343b78ed2) (w 0xedc63985fd0fdb 0x236454380ef0ada 0x33c06b80ff0e22 0x2a640248d1f117e))) (q (q (w 0x38921dbc7690a12 0x1da41db856d88ca 0x12468f888901aa 0x108c0e943b79532) (w 0x164c39987ff119a 0xc4c4e9473389de 0x1dc2442c9ed0fff 0x161442c47338e66)) (q (w 0x2b7e3b885858b26 0x340e4e3831313c1 0x2792153c2ad054d 0x22126f7c9cb0626) (w 0xde449c43b7876e 0x1a14606860b0bd6 0x6c26fec10f0dee 0x181a0d8c1d50ed2)))) (q (q (q (w 0x142a701c6850cae 0x236456883b70362 0x1e320d8c4ef0e22 0xb2c1718c9d0f42) (w 0x303a3c6ca990efe 0xba41e0835d06a6 0x123424783710f1a 0x6c44b1885b08be)) (q (w 0x238c3c787df1062 0x1243bb87cf01fe 0x142c54c80cf01ae 0x1c4446c8ad1076e) (w 0x15d20d8ca7709de 0x108c1e38de902f2 0x8ec03482110336 0x32741a582310456))) (q (q (w 0x1b2c16582e30bee 0x238c3ef88310d8e 0x1f3c45f877f01fe 0x315454c80490eee) (w 0x15d646c8a8703ba 0x1a425382890151 0x8ac69b807f0fca 0xf0c1ae83530462)) (q (w 0x31542ba82e90782 0x6c40ee83eb07e2 0x1e3c3ef80d50ed2 0x212454388e30f3a) (w 0x1de43cb8d1f117e 0x2a6406b80cf0092 0x1d2429383b70a16 0x23645688c4311ae))))) (q (q (q (q (w 0x1dc20d8c4ef0e22 0xf9c42c88cd0e3e 0xb9427784191b4e 0x91c0d88884876f) (w 0x1a411641b180b6 0x1de43f282a704fe 0xd6452e43c39532 0x1e360348c808aeb)) (q (w 0x57602d815d136d 0x5e61e3817902c5 0x7a4619836304c2 0xd5458747a1832e) (w 0x2a40bd83c706c6 0x2a64118822b00d2 0x4c40b140a9832e 0xdc405483c1193a))) (q (q (w 0x216c22f8485091e 0x1f2c6f887a112c6 0x1dfc00681970f9e 0x9c6d680ff0eee) (w 0x6c454c815d0a16 0x20c412380b30772 0x238c3ce87b50fbe 0x149c02488d915a2)) (q (w 0x13bc38888d70e92 0xe6c3f240a99886 0x1a4117417b8722 0x1f940bf808f0512) (w 0x65c1e3835502a2 0x23e54c877902f6 0x327415881311921 0x2e941f8808f0782)))) (q (q (q (w 0x1e5c6f8815d0a16 0x1de43bf800d032e 0x940ec8dad01fe 0x2cc1dc81b11532) (w 0x1ef43ef8831048e 0x236456888e30f6a 0x235c3a485270092 0x2a462184ef0e22)) (q (w 0xee40d8815c82f7 0xd8c03c817886ab 0x2a64118808f00d2 0x1e3203cc1970166) (w 0x1f3c03c82b10fc6 0x36b407f87810eee 0x142c5d2802707e2 0x2a40bd8c5506aa))) (q (q (w 0x1d245a485270092 0x1ef43da8ad1150e 0x235c05988310fbe 0x1c4462188e311b2) (w 0x16c54c84ef0ed2 0x30ba03cc1b1048e 0x23fc3b8408f85a6 0xd6c39e40a98f02)) (q (w 0x2b741b741798e42 0x5ee4ef89d913c6 0x26a45d487b91359 0x6c4047424787ca) (w 0x117c6f6407980f2 0xa1c144817e8363 0xa0c140817e850f 0x1ef43ef82870456)))))))) (q (q (q (q (q (q (q (w 0x29605282b28507 0x2eac117428789a6 0x2c3c1e1822a8513 0x2a6414442d39532) (w 0x11b43ea82108513 0x379a1aac419083a 0x7742458e1b03a6 0x19c4579850d0a1e)) (q (w 0xd6e20e84ef0592 0xe465c382250895 0x217c2cc838f090e 0x7746d388cd0ad6) (w 0x142444482c909de 0x8ac10087e48737 0xf041ae83530f43 0xa4a3dcc2c905d2))) (q (q (w 0x32741ca820115d6 0xf9c70d8727000a 0xe6c6d3850b119a 0x106420e869d06b6) (w 0x214446c8ad1102a 0x13bc46b867111c2 0x9ec3c088c90efe 0xb2438888e30f1e)) (q (w 0x216a1cdc1d703ba 0x1a76286850f0916 0x36ea3eac20718fd 0xdc43f1c45f0362) (w 0x75c1cd869d0faa 0x1da413d87b903ba 0x238c3c787df102a 0xb2433888d915a2)))) (q (q (q (w 0x1de4277871111ae 0x217a1cdc7811112 0x258e2b587b9866e 0xb243388a9915bd) (w 0x23fc277871111ae 0xcdc3f24a5d8832 0xba4466820104b6 0xedc0e9822d0462)) (q (w 0x29742858ba50886 0x1e3c3ef841d06b6 0x19c446c8ad111c6 0x13bc38888d70592) (w 0x1e0447f877f0ef2 0x1a721dbca990736 0x1cca52ecaf303ba 0x1dfc46b82c90ce2))) (q (q (w 0xedc1cd878111fe 0x2a6438888d915a2 0x2a2399c1dd09de 0xa3c0024adf9532) (w 0x1cf436187210c2a 0xdc41038ddd15be 0x142c42d845f091a 0x7740eb82e70e66)) (q (w 0x19c45a488ef102a 0x29741cd88d70592 0x1e3c46c8ad1076e 0x3d407e871111c6) (w 0x74a30ac4ef1532 0xd641b388cd05a6 0xb2433880a90e6a 0x1e82054ca990efe))))) (q (q (q (q (w 0x9943b883590786 0xfd41b884a70962 0x69c30a82e90152 0xe6c1db8a5d01aa) (w 0x1de442488ff0f86 0x3ec07a8a990f02 0x1e743c787df01fa 0x2d2446c8ad111c6)) (q (w 0x1c4446b82c90ce2 0x76c57940a989de 0x32743d042d381ae 0xb24174835d06a6) (w 0xede1128b868737 0x217c243833d0721 0x2224284856b0b32 0xa04117439181aa))) (q (q (w 0x1c9c0028201170e 0x142c22183e708da 0xb2427781d70722 0x110c11843918832) (w 0x258c1b6850b04b6 0x13bc1c882e9066e 0x142a1c8c0d50592 0x161438f82d585aa)) (q (w 0x19c46d388cd0722 0x106440e84ef0592 0x1e0444487e28723 0xa1e03f82868ad7) (w 0xf0a146c28d0125 0x31aa30ac25b0666 0x89c05247339532 0xb4c05440a58e66)))) (q (q (q (w 0x2a638888e30f1e 0x110c11782fb0fa1 0x30cc1208c930a16 0x1f7c46b84ef03d2) (w 0x1c4446c8ad111c6 0x1dfc0e984190f96 0x90620e80fd01ea 0xbec28586711925)) (q (w 0x1cd6118822b0886 0xbec0b185731199 0x110c1f3822d00fa 0xac41e2815d0a16) (w 0x1ed407d83b90782 0x74c3bc87ab0f2e 0x90439a841d0efe 0x2a405c8acf0832))) (q (q (w 0x2b443a4852700b6 0x3f447187df11b2 0x310c38888d701ea 0x1dc42778a9900f2) (w 0x3f402d878111fe 0x2a6403c8c4301ea 0x1f4155877080fb 0x238c3ef82410e6a)) (q (w 0x2e456788d915a2 0x1e0447f805b0152 0x310c07a8a9901fa 0x235c3a485270832) (w 0x1f627780790e22 0x19c4466871f1b61 0x142c2218e0f05f6 0x1f7c0e9807d0b2e)))))) (q (q (q (q (q (w 0x2b3c46c8ad111c6 0x1f2c02d80a90172 0x3f454c80f50efe 0x1d24293841d1886) (w 0x13bc03c871111ae 0x2e9464c8c9280fb 0x2a6420c807d07d6 0x2a1c56880fd01ea)) (q (w 0x2a405c8acf11b2 0x1c4446b87490a4e 0x1e402d8c4309de 0x142c0ac877080fb) (w 0x81c1b8845f10b6 0x23fc27781e90456 0x3d43bf87cb0f02 0x6840b1424181fa))) (q (q (w 0x118c704813b00d2 0x564285885b08be 0x20c407d88d709de 0x2b4447187b50fbe) (w 0x1de43d5871111b2 0x1dc454c80fd01ea 0x1e0447f825f04c2 0x90411f80f501fa)) (q (w 0x13bc3a48527159e 0x20c43ef88d915a2 0x310c38888d711c6 0x217c466413b9532) (w 0xbec1b881d308ce 0x8fc09d822b040e 0x238c3ef88310482 0x1d2429388d915a2)))) (q (q (q (w 0x2b3c277871111ae 0x2a6407a877f0f02 0x1dc209dcc4301fa 0xee40ae42418562) (w 0x1d2429380a902bb 0x310c277871111ae 0x27b2130c05b00f2 0x142c13083c1866a)) (q (w 0x1a4704845f10b6 0x238c3ef813b0482 0x2a405c88d915a2 0x1c4446b87490a4e) (w 0x1e0447f805b09de 0x310c07e8a9901ea 0x93a09dc07d00f2 0x97c11d873d0d06))) (q (q (w 0x1a4153822b03d2 0xdc47048179040e 0x216c22f8465091a 0x1f7c09d85970a16) (w 0x23644778ad111c6 0x2a405c8acf1692 0x1c4446b87490a4e 0x23243bc805b09de)) (q (w 0x3d43bf87cb0f02 0x1e462180fd1532 0x5441e3413b80fa 0x1b1c17c87fd02a3) (w 0x11b43b887d50342 0x31e403481d91926 0x179c089861d0cde 0x2d241b882070c46))))) (q (q (q (q (w 0x5e654c878111fe 0x149c2118417116d 0x5e4120ca5709de 0x2054543807d0276) (w 0x56428580f501fa 0x2b3c47188310fbe 0x1d2429380a90172 0x2a6402d8c4311ae)) (q (w 0x1e438888d915a2 0x23fc02d877109de 0x3d454c80fd0f02 0x188a0acc0791886) (w 0x1e0446483710d06 0x88c12085fc82f3 0x314c64e82cf05fe 0xa940bc845f08d2))) (q (q (w 0x2a1c4718815077e 0x1d242938b4911b2 0x1dfc277871111ae 0x56409d807d117e) (w 0x3d454c80fd0f02 0x56602d80791886 0xbfc111c33d1199 0x16c0ac87708483)) (q (w 0x2a6407e878111fe 0x56603c8c4301ea 0x1c7c2f98ca10e79 0xdc41038df70c3a) (w 0x93e3a485271692 0x108c0bd831d048d 0x238c40a824f048f 0x1d24293841711de)))) (q (q (q (w 0x310c07e80f511ae 0xf9431385ed1532 0x2b4456785970a16 0x93e277871111b2) (w 0x91c1b88c6302f1 0x165c28583e5049e 0x4ec2f681590ed2 0x2d2446c8ad100fa)) (q (w 0x2a405c8acf082e 0x1c4446b87490a4e 0x3f407a805b09de 0x1f654c80791886) (w 0x58a09dc1a902c5 0xb3c19982ff0676 0x81c03480a3054e 0x117c24783711c12))) (q (q (w 0x2a643bc850910b6 0x9c0ae850a82b3 0x149c05480b900fa 0x16c62188d70e92) (w 0x1e438888d915a2 0x149c05483c109de 0x16c62188d70e92 0x1e627780790e22)) (q (w 0xd5416682450e75 0x37bc1f384ef1c36 0x19c470d407d9532 0x13bc03e82c901ea) (w 0x1f61f380491532 0x2a64f58dfd13c1 0xc4c4e38dfd13a1 0x9f410080a98152))))))) (q (q (q (q (q (q (w 0x233438d87270fca 0x2cc6d382e50ef2 0x1f423585810a1a 0x8bc11881d503ae) (w 0x2a641f283ed0886 0x2b445c888e30fbe 0x310c293804911b2 0x1c4446b87491502)) (q (w 0x250a03ec76d09de 0x142c2878d1f14ee 0x23645688a9900fa 0x149c20c8c430092) (w 0x13bc38888d70e92 0x1cec55282ea80fb 0x13bc2578e1b059a 0x279416483aa8173))) (q (q (w 0x2e4287415d8ce2 0x16042c589431a3e 0x2a20bcc41909de 0x2334159871b04fa) (w 0x7540eb82e5033a 0x1fdc3e78c8101fe 0x2a654c80b30eee 0x23340d28727054d)) (q (w 0x1f0405482c901f6 0x386c3bb87790ba6 0xf94221844107ce 0x142c05980d71b4e) (w 0x1db40ae81790a1a 0x1e3c3ef8a9900fa 0x2e44470889311c6 0x149c02488d915a2)))) (q (q (q (w 0x235c3a48a811886 0x1f63b384ef0e22 0x2a642d8e110cf1 0x19c4466809503a5) (w 0x75c411836d066e 0xbac176883d1076 0x1d2400182cd07ee 0x9fc53b8080812b)) (q (w 0x38b4176822d0596 0x384405481db05a6 0x14243b6809510b6 0x238c3c787df1532) (w 0x12446c8ad11722 0x1c4446b87490a4e 0x160403e8c4309de 0xa0c10840818b16))) (q (q (w 0xb2c17281390456 0xcf40bf40958fbe 0x254466885f067e 0x1eac07f85d10f7a) (w 0x2cc3bb87cf0ef2 0xb243e840959532 0x2a0c25881d3012a 0x149c02480b30efe)) (q (w 0x1e3204aca990e92 0x1de416582e5054e 0x2a654c87770f9e 0x9140bf819d0565) (w 0x217c19f833d047e 0x1fe407f80a9119a 0x2cc3bf81d30ef2 0xcf44e640a99532))))) (q (q (q (q (w 0xb24466885f12c6 0x12c404a81d30152 0x1db453b89431506 0x2cc06b8d1f0efe) (w 0x2a642c080810a1e 0x1e3c3de87df102a 0x23645688b9111c6 0x235c3a485270092)) (q (w 0x1f462184ef0e22 0x25670189d88103 0x380c6068383125d 0x4e668180950153) (w 0x4e464a83131849 0x75417288cd0e36 0x1a411782310c22 0x2a6407f8177033a))) (q (q (w 0x2e4447187df11ae 0x13bc38888d915a2 0x1db406b80b30092 0x254c71189e081ff) (w 0x28a209cc10f126e 0x75453f81391c06 0x3774115838d0273 0x205407f80fb040e)) (q (w 0x3245c888e30fbe 0x1db422f837107ca 0x216c24285d30326 0x1d24293804901ae) (w 0x1434059807d11ae 0x2b442858a991886 0x238444984ef11b2 0x16c03c80810e22)))) (q (q (q (w 0x5763b6888481ff 0xe3405181390459 0x3ec1038ddd034a 0x1db40c980ff02ba) (w 0x117c24283710ba6 0xf943bc885b0f86 0x142c06480b301ae 0x205454c80810a1a)) (q (w 0x238444988e30fbe 0x12446c8ad11722 0x1c4446b87490a4e 0x1e403e8c4309de) (w 0x1f603c876700b6 0xf02040c76d00f1 0x1f602d808100fa 0xb343c088bf1165))) (q (q (w 0x162c2c6808187e6 0x2a64286850f05da 0x1fb447240a383ba 0x347c45f858b0a12) (w 0x310c02480a31532 0x2b4446b87490a4e 0x2a1c27788e30f1e 0x310207fc71111b2)) (q (w 0x25044ad81d117a6 0x174c0c9832f14fe 0xdc42538351094a 0xb2407d83f505d2) (w 0x16c387888505ee 0x23844498b4905be 0x347c42480c91722 0x35c067876d1532)))))) (q (q (q (q (q (w 0x149c62180490146 0x1f7c3c788d70e92 0x2e940ee8a8711c6 0x2364568807901fe) (w 0x1d9c03e84ef0e22 0x1db41e0407d80f2 0x16e02d807900fa 0x246c51384cb0ce9)) (q (w 0x1e66ac87fb0bbe 0x304a03ec41f0171 0x1a1457b83510cee 0xf9453f8a630147) (w 0x238c3c784ef0a1e 0x2e638888d915a2 0x3fe1f3841f1c35 0x11b429580f91a3d))) (q (q (w 0x33c27783e701fe 0x5762af8d1c8273 0x4e62d685a90271 0x136c0bcc72b1881) (w 0x6f464385df0e7e 0x6963b68a5682ff 0x250437b868502fe 0x2e406a8a7f14c6)) (q (w 0x6c205cc05b0b36 0xd7c45e859f10fa 0xbc4639834b1896 0x143446a856f1c0e) (w 0x247a122c1dd09de 0x10c6fd4247836a 0x98601f822c849f 0x17b44b3892513f1)))) (q (q (q (w 0x14ac023826084ff 0x16746fa824f849e 0x250413f8a570b3e 0x35406b80cf14fe) (w 0x2e40ee8c55048a 0x1f7c02d8a9909de 0x2a1c56888e30f1e 0x1c4446b874911b2)) (q (w 0x33cc39588d08173 0x35642ef891309b6 0x1d8c05c424590c2 0x11b46398df28173) (w 0x9fe0518d0284c3 0x9fc141cb8f13d5 0x247a13fc50f07ca 0xa964a589531c52))) (q (q (w 0x136c39589031879 0x340c2ef8cf309c6 0x38a449a42f9836a 0xa9417c8a4b13be) (w 0x16bc13f828301aa 0x166c27788850b42 0xbb4639808084ff 0x2060ee850d0a1e)) (q (w 0x982141c0b91109 0x347c14185a70b56 0x77462a824f0102 0x2a6427780b904fe) (w 0x238c3c787df00b6 0x1d2446c8a8715a2 0x2aca040c71111ae 0xd9417840b98066))))) (q (q (q (q (w 0x3d43b9426183ae 0x166414288810a56 0x3d405d427f8916 0x12cc30c81d28507) (w 0xd6c2368201119a 0x1e0470a800510ba 0xa0c006877f0d3a 0x2054470835702aa)) (q (w 0x235c33882d31692 0xb24175856f0692 0x13bc286850f0916 0x2bcc0eb88d915a2) (w 0xa9638888e30f1e 0x1de403e80f50a55 0x167c2d08daf16fe 0x15bc24582a504fe))) (q (q (w 0x2364568850d0a1e 0x238c3c782d30e92 0xb241a488d70ce2 0x112203ec4ef0e22) (w 0x12a42b5838f076e 0x22442d8885f095a 0xeec46687630ae2 0x25941cd81d70faa)) (q (w 0x236456887df102a 0x235c33888e110a2 0x1de43bf8d1f01aa 0xb241a4807d019e) (w 0x1e3c1698a9909de 0xdc2152c71111c6 0xcce18182f9840e 0x3ec2d681390a56)))) (q (q (q (w 0x4e606782c909de 0x377430c828f0d05 0x369c0e9833b840e 0x118c2b88dc5119a) (w 0xb243388b4908ce 0x217a19fc8c909de 0x18641dd88cd067a 0xcf61648b49170e)) (q (w 0xeec17487b91199 0x112419e8207044a 0x12b425484b30ad6 0xcf644882c90b62) (w 0xcf21aac6f70c11 0x1dfc68f80d5067e 0xb243388139019e 0x1f9a1adc74909de))) (q (q (w 0xb9c30683a30e4a 0x18621d5c2c903ae 0xede1038ddd0eae 0xdb411d809304c9) (w 0xedc1dd88cd066e 0x12141d582e90477 0x16ac09a846d07ce 0x69c1ad879b0b4e)) (q (w 0x19c45a487490272 0x347c06a84ef0592 0x1eb43b9881b0f7e 0x33c3bb8799001a) (w 0xe4417c435b9532 0xcf407d852b0606 0x354164874909de 0xbe606787791a3e))))))))) (q (q (q (q (q (q (q (w 0xc04103875509e1 0x111411d433d8606 0xeac174833d0a4a 0xbe42d781a7026a) (w 0x15a42cc81b1090e 0x2054152835b0a16 0x2364568879d0fbe 0x19c447088511692)) (q (w 0x347c44480d511ae 0x1eb43b9881b0f7e 0x33c3bb8799001a 0x1e3c169805b00fa) (w 0x1c44164834911c6 0x4d654c808109de 0x278211dc5250665 0x2a45314095812a))) (q (q (w 0xba40ea8a7f012a 0x233438d885f066e 0x8ec19d82c90776 0x142c1f283e70eda) (w 0x16842ce8daf1286 0x1de446481350b3e 0x1f406a80cf1a3e 0x2b4440a805b1532)) (q (w 0x1e3c1698b4911b2 0xd2446b867111c6 0x20427787110592 0x1ccc113828680fb) (w 0x1e54269826500fe 0x24c54c87730fea 0x1ddc3cc81dd0402 0x1efc0d383eb07e2)))) (q (q (q (w 0x2e2a054ca990ee6 0x2a209ac1dd0c2a 0x19c41f5813510c6 0x292054c4ef0592) (w 0x12a425a826500fe 0x69c09a82010152 0x1d241f583f10272 0x77427782c90ce2)) (q (w 0x1efc3ca8d1f01aa 0x2a6406787730fea 0x31cc2b48598814b 0x2a4052850a8153) (w 0x222406a81dd09de 0x37ca052ca991a3e 0x2942cf8daf1286 0x347c3bf87790736))) (q (q (w 0x77457982e9019e 0xb4c338834900fa 0x2a6427780810592 0x1f7c40a88d700b6) (w 0x2b44471879d0f1e 0x1f638888d9150e 0x80c2d8869b0c31 0x1e04187888b01e6)) (q (w 0x11b442c87ef1602 0x186411284488103 0x2d2441e83bb07ee 0x296470885111ae) (w 0x277c4ec8b3d02b9 0x1da444241359252 0x111a101c07d0eb6 0x292132c41f00c2))))) (q (q (q (q (w 0x3d425484b30f02 0x1204466852b0102 0x164c0eb83590e6e 0x2bcc2b782eb0b1a) (w 0x2d243a4850d0a1e 0xb4c46c8ad117e2 0x235c33888e30f1e 0x13bc38882c90692)) (q (w 0x29610386188103 0x8045c382810511 0xb240eb807f000a 0x1fe54c87730f2a) (w 0x1c8403f873705d1 0x69c05283bb119a 0x12cc2d684450ed2 0x161425684a9096a))) (q (q (w 0x20542c685090b26 0x21445a4879d0fbe 0x23645688bf111c2 0x1de468f88d70ce2) (w 0x20406787730f7e 0x2a6427782c90692 0x1c44471878f05a6 0x2b4440a833e80ff)) (q (w 0x1e3c16980cf0efe 0x20468f875b11c6 0x13bc46b82c90692 0x16c20d3c71111b2) (w 0xf42143c8910ece 0x250464b8ab706e6 0xa4c13e838d021e 0x75c1148225000a)))) (q (q (q (w 0x1e3c40a8a9905d2 0x12cc25a859f0592 0x2e1c140822a8453 0xb9c1b387e90402) (w 0xcbc46687210452 0x112405280670776 0x12b425484b307ee 0x4e40d3828708be)) (q (w 0x20f43ad807f0a16 0x2040678d1f0efe 0xb7c02d8a990e1e 0x2d243a487df102a) (w 0x1f45f888e110a2 0xb4c17b88d915a2 0x235c33888e30f1e 0x13bc38882c90692))) (q (q (w 0xa045c3407f8406 0x1dfc3f482011716 0xba4067835906ce 0xd2403f81dd15e6) (w 0x80c16482d30ce2 0x20543ef878f00fa 0x13bc38888e311ae 0x3cc05d407d9532)) (q (w 0x1d8c700407f825e 0x20ec3e5408180fa 0x11c2248e0f07ee 0x12b4254852b007e) (w 0x11c295403f8002 0x1f2c20f80611c1e 0x401f87f316fe 0x266c189899c8003)))))) (q (q (q (q (q (w 0x271c6b189b8807f 0x26d201fc03f061a 0x1f4040803f1bf2 0x16b40008d4c807f) (w 0x6d40ae40478b52 0x2ee37186028103 0x375a09cc0cd1925 0x14ac10382d11c36)) (q (w 0x3ec2d68bbb12ca 0xb4403f41a789de 0x2332023c851008e 0xc04257807f8eaa) (w 0x1e0407a82d10a56 0xfb44db85ab08da 0x2674696855f1346 0x26a44d780011c4e))) (q (q (w 0x1f7c40a859b1532 0x214446b874911c6 0x143c245856f11c2 0x236456884ef0a1a) (w 0x2dec21342038e22 0x11c420800307da 0x29dc0008deb0fde 0x3ec2d785ad0a56)) (q (w 0x235c3a488e30fbe 0x122c2b788e110a2 0x2b44277850d0a1e 0x180a023c71111b2) (w 0x17ac34282298c82 0x1bec143ca6314da 0x12b425980a50527 0x912169cbdd054b)))) (q (q (q (w 0x30c2122c861190e 0x1d8c16942e781ea 0xbe61f288d71692 0x1fe168807f05cd) (w 0x2c1c39f868513c1 0xbec29543338df6 0xfb4010822d084e 0x1fc46687810052)) (q (w 0x16ac3a484ef03a6 0xa4010822c8677 0xcca19fcc2d0f02 0xcfc103833b0e36) (w 0x1fcc3f7846d1082 0x1d2454c84ef0002 0xbe416984550b56 0x238c3ef88150406))) (q (q (w 0x238442888d71692 0x143c24583e50ade 0x236456884ef0a1a 0x80e54c80470e22) (w 0x166c5c484ad00f1 0x6d453988e110a2 0x57a03cca5512b2 0x8c412d82ad0352)) (q (w 0x341c01480210046 0x1c942b987630f02 0x81c0e9833b00fe 0x21043d6833f0402) (w 0x1fbc3f8846d0f82 0x1e42d58deb0fe6 0x11c1018a730002 0x1434287856f0916))))) (q (q (q (q (w 0x1f7c40a8a9909de 0x236456888e30f6a 0x238442888d70e92 0x3fc1b840018e22) (w 0x7c2254023804e 0x142c09c8e0c808f 0x81c4db8a770046 0xe5c5dd82e7040a)) (q (w 0x2b4447188151532 0x1d2407d852b11b2 0x1e6277871111ae 0xf020afc31d13bd) (w 0x16b42d7800100f2 0xc744f540798b52 0xab60218e0e8407 0xab429542d3840a))) (q (q (w 0x1f1c3bb80fd040a 0xbe634981f4855b 0x1c3c17b83b9065d 0x81c2134333807e) (w 0x20d4169833f1066 0x11ac6e283f70f9a 0x2fe4143433b88c6 0x2a6427785250676)) (q (w 0x2b4447187df102a 0x1c4446b874911b2 0xa1e01383e50df6 0x64405f809716f1) (w 0x1f5448e838d0556 0x383c365806705fe 0x1bec06482070c2e 0x256c0da8293021e)))) (q (q (q (w 0x216c0a787c514ae 0x2cc07e89170ee6 0x159c143852b01de 0x2a64277846b08c6) (w 0x205403e805b0b36 0x2d243a488e30fbe 0x9c1f2871111ae 0xa1e1f38426817f)) (q (w 0x14ac33882071712 0x2407a80b5185a 0x222c44682ad108a 0x2a6427780bf0b62) (w 0x1f7c40a807d00b6 0x1c4446b874911c6 0x2d241f282a5004e 0x1e4000871111ae))) (q (q (w 0xccc02d807d007e 0x2f742ca8e0c817f 0x37fa149c569095a 0x16c444582ad01a6) (w 0x32454388e30fbe 0xa4c29580b30ad2 0x1e446c8ad10a16 0x1c4446b87491532)) (q (w 0x28a2152c00109de 0x111452b895b0616 0x142c14982a50952 0x236456884ef017e) (w 0x1e438888e110a2 0xccc02d807d007e 0x8a205fc76314fe 0x2a7c37b82298bd6))))))) (q (q (q (q (q (q (w 0x952149c9ab135a 0x43c1d74255821e 0xcce0878694854b 0xdca19dc10f06f1) (w 0x43c613435b821e 0xde60878b7886e7 0x9ba009c10f0025 0x43c00b426f821e)) (q (w 0x660878018802f 0x33121c8c10f1961 0x43c03a439b821e 0xaf608782bc80eb) (w 0x15f21d5c10f1935 0x43c02743af821e 0xefe0878910809f 0xa7a1e2c10f1a65))) (q (q (w 0x43c4ae429f821e 0xa9c12c8c4c821f 0x29e416787c918b6 0x3fc1a4824f05a6) (w 0x13bc15688410046 0x1d2447187df102a 0x1fca1fbc02711ae 0x1fc0e98847050e)) (q (w 0xa4c22a83f70012 0x205446b8a9909de 0x16ac2d383e511c6 0x1c4400083c10a4a) (w 0x1cc405f83c0850f 0x11a220c22100fa 0x245c4d18047890e 0x34b4649855f1bd6)))) (q (q (q (w 0x2a644d489af133a 0x110e07e80b30e62 0x111422fcaf71071 0x324c6f58d29090e) (w 0x2cc07e844308aa 0x1d242cd8a990a56 0x2fc470885111ae 0x16ac2d3807d0002)) (q (w 0x2b44285805b0882 0x1cc401f871111b2 0x362221c4ef0442 0x99409c8deb008e) (w 0x34a422f40479532 0x9643f2445f81a6 0x29e416787c918b6 0x21041a4824f05a6))) (q (q (w 0x11c22f82ad06e2 0x238c3ef88151532 0x238442888d70e92 0x142c22085ab0b4e) (w 0x13bc38888d915a2 0x2fc22a84430a4a 0x1f4398803f0002 0x1f8212cc22100b6)) (q (w 0x109c2258227044a 0x208c3f5884706d6 0x74c2498491090e 0x37ac19e82010746) (w 0x2d461682e700fe 0x115412c8009019a 0x205446f88d71532 0x2fc470885111c6))))) (q (q (q (q (w 0x16ac2d3807d0002 0x2364568850b0882 0x13bc398803f0e22 0x88402d84430a4a) (w 0x268c60e824480ff 0x34b42ef855f0996 0x1fc4d4899d1676 0x1c4447088510b36)) (q (w 0x2fc03e803f00f2 0x1fe110805b0e62 0x1a41138c4f054d 0x4ea0e9ca990ef2) (w 0x15cc1e182a704b6 0x383c17d88cd0e4a 0x1eb43bc8c3303a6 0x2a643b987c5001a))) (q (q (w 0x1ccc0ab82688277 0x80411280930fd2 0x2334392875505fe 0x1dfc3ce87df102a) (w 0x319404a41579532 0xb1c17d822b03aa 0x29c0d442278df6 0x80412f809302c6)) (q (w 0x15cc118822f0c1a 0x89c46681570e4a 0xf9c246848f0276 0x205422a846d090a) (w 0x3243ce87b50fbe 0x1eb43c0850907ca 0x2a6401380b3001a 0x1e643e083bb0526)))) (q (q (q (w 0x3f448b82ad0f02 0x9c143852b0166 0x2a64277807f07ca 0x235c3a488e30fbe) (w 0xfc03c80010e22 0x169c39880bf00fa 0x88402d84410b56 0xbfc3ab80a480f3)) (q (w 0xdf417a82c70476 0x74c11581d5012a 0x1bec22a846d07ce 0x16ac2d380c9017e) (w 0x383c19f83e50882 0x2d243c987730f8a 0x30b454c88d70e92 0x9c03c8207102a))) (q (q (w 0x1f7c02d807d0002 0x1cc401f871111c6 0x5744d1407f8442 0x26bc59d846d07ce) (w 0x2a6419f807f1352 0x2fc03e87df0b36 0x16c22085ab0b4e 0x81c3c988e3102a)) (q (w 0x235c3a48b4900f2 0x884398803f0e22 0x4e422a89ae80ff 0x1fc2858c8501b2) (w 0x1e41038c2d0f26 0x405f84410b56 0x2a6403e805b09de 0x2b4447187df102a)))))) (q (q (q (q (q (w 0x235c5a4874911b2 0x884398803f0e22 0x1e616782408003 0x217c15382271199) (w 0x1cc4707806900f2 0x1dcc3e287790f02 0xacc11840799532 0x7a40b181a300d2)) (q (w 0x217c2b9823f066e 0x1e410082fb119a 0x343d687810e62 0x123c54c87730f8a) (w 0xeec236852b07ce 0x205406c87810046 0x16842cf85a30f6a 0x32402d80010b3a))) (q (q (w 0xab43fb850907ca 0x1f7c46b8749004e 0x1cc401f871111c6 0x13bc1108a9900fa) (w 0x3f41fb852a8047 0x2a6403e84ef0046 0xfc38888d70e92 0x42ce859f0e62)) (q (w 0x8e22a822100b6 0xf6c41283ad1199 0x1cea03cc8411092 0x109c1f384af0446) (w 0x14ac338820100f2 0x3d405a8c2d05ce 0x13bc4db80230012 0x238c40a8a9900fa)))) (q (q (q (w 0xfc38888d70e92 0x16842cf85a30e62 0x88402d80010b3a 0x1b2c14782fe8047) (w 0x81c05286170d06 0xc14146828880f3 0x68c03c852502b2 0x12141f3848f00d2)) (q (w 0x168c3ce87b508da 0x42ce85a10b3e 0xcfc46480d900b6 0x383c27782ad0f32) (w 0x2d243c987730f8a 0x205461688d70e92 0x9c103807d1532 0xfc38888e30fbe))) (q (q (w 0x292034c2210e62 0x1a4232866f16f6 0x8c1038c2d0f26 0x238c3ef88151532) (w 0x1c4446b8b490e92 0x8e1108731007e 0xfe2c78e0b136d 0x1f427780230a16)) (q (w 0x168438888d915a2 0x8e110805b0002 0x13bc011803f0a19 0x1c4446c8ad100fa) (w 0x88402d80010b42 0xfe1678aa48047 0x6000876d0045 0xf02011c2031369))))) (q (q (q (q (w 0x1d6c034c22100fa 0x88403e802300f3 0x1f404740238002 0x4c467407f8442) (w 0x24e1ca87e8811f 0x2fa04ac7690045 0xee41108095192a 0x1e2000c0010046)) (q (w 0x169c1e040238ed2 0x14ac10384ad1bae 0x13bc00480f5185a 0xe9c68340099532) (w 0x93c167830503b2 0x1e607e8349040a 0x169c2d588590ef2 0xfcc1f8800900d2))) (q (q (w 0x2b443a48ba50a16 0x236446b88150fbe 0x13bc03f8d9711c6 0x88454c807d00b6) (w 0x16841e040098002 0x256110805b00fa 0x37da053c1390a1d 0x32b46f08c791bbe)) (q (w 0x205454c84ef0bce 0x23645438ad111c6 0x46cb88d71692 0x1e603c81388167) (w 0x30b46f5822518e5 0x112c43380470272 0x132c4d18ba904ca 0x26a469685df0abe)))) (q (q (w 0x2a6403e8ab7063a 0x15a401185ed0b36 0x2b4447188150012 0x238442888d9150e) (w 0x254000807f1b2e 0x16c03485ab0b5e 0x19cc00040478442 0x1a42d7894b036a)) (w 0x11c4ef822100b6 0xb5812a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4464580495180378578985),(2,28317776298909169624835092882556359134184931999748),(3,1491011),(4,299613529878618960530483183657),(5,9187586568371679535305),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,4612231011162743545897),(21,130868728892618215167950853),(24,972894627433619589),(31,15237452002731642806327),(35,477881429081378294465728872489),(39,75264155684704446714396840),(41,1035941177416278159),(43,9076798002144061571207),(45,50779349004306307181355049),(52,38085627898348852421853225),(54,15385156568508619440178),(58,1013429776952918153),(60,85270414591767830767147095325796939238782282662833763565238610815763706257429),(62,50779349004302458756177961),(63,36573843357969765242421289),(64,123709957939359),(65,62871706577752443885592712),(69,1067465272343003277),(70,389300641935207681905832873525591345864708),(71,65894058146388948185825332),(73,122105418783589787358388268),(74,36573843403006862437122089),(81,11364333886018043682836),(82,108202919607636518030991401),(83,56494339986559451681841626718876704774),(84,59157704398011392666285937046048768028),(88,139103590326429),(89,299612925378806657869221912617),(90,299613529878596441431760961577),(91,10404368998033204142103),(92,98967322140813),(93,9261364533069216522436),(97,41875671944170399535920279178701938843),(110,1116979029250982008),(127,2150158273491421285300415744196626),(135,981897982156251301),(137,89464348038150891925479432),(138,963870386419851397),(153,2474681780119004701627357191184404),(154,8191219112636886548508),(155,10404369016175280226331),(156,262471398990104467994314973190),(158,28867958020458762706045726030857752341798705135639),(163,1062977069368484009),(166,37887561961829607508515083702670434452),(168,792301272474824569175759085589),(169,16783410208714565355257269412828520470),(175,123157449801792),(176,8302039248048467902494),(178,1866192158128120523177374324523020),(180,139102651064501),(185,616564265785070720821954609216),(188,1139548708260118654),(189,59849060059348248283381824),(191,76473561164706487578370174),(194,8227964015537009361036),(195,123709488226505),(198,4503234731599910820776388678795406),(202,267426484283608800526548410404),(207,127008023060627),(210,123153759019073),(211,2096685879127920874375667229881918514696343459968632217606),(216,12839492374438441771036),(226,8560262142083443769513),(229,1013428677374386321),(230,534854480019712092008292262036),(231,1139534415213011092),(232,139101979811997),(233,421971238626510478211339006128324262019076),(242,136903627808925),(243,119311306784854),(251,125357010518181),(252,864790642781265974),(263,10847144907794660253702),(264,10847144912193109417990),(267,1040457421293019305),(268,8560329705974398263431),(276,1099008066954502340),(286,123709555335328),(289,123709958062225),(291,1013398437313626140),(292,1806001728584532012),(295,846840451219166216171825692679),(297,257522055762161382530610438152),(298,12483674284),(304,11363433064927097757716),(305,139103590383803),(306,99135754523020228232028167),(307,4650135511410566546577432805108820656108371996),(311,1139544858761240750),(316,1067448230181314708),(317,11363577191111095369757),(319,2096546697404050337859731011664431555195394842131978829828),(321,1062178850868946647605405974547),(322,1382790498649770401601173323471359296974061572),(334,609136625549358428175966994566),(335,67101286662874169003393172),(338,106115691282591),(339,14610298719827592028177),(350,12953534641),(362,67797524066767048029186841210625007682),(363,1135017065783959624),(366,257517220870620737397615394824),(371,1396163717401862163),(380,76473302878739515617616004),(387,128150822743997068924469279),(389,15101141151),(391,218259904036963),(394,604186074354943536044875022504),(401,1062977069301235887),(409,9298230997419579277484),(410,12953042996),(412,12147736630),(413,139100905914525),(415,556753465871342752221904209435695251767302),(416,126035017979635242799349786),(420,13909236889828251287559),(421,1639378441399271468),(422,123709555286175),(423,75564874335441879278280861),(426,9335097462319832662180),(429,106115557081245),(439,8523409190730717511876),(440,252563344724350999821138575364),(441,139101174472878),(444,139100905971886),(445,1121527164670107874),(447,89767428043307229095829545),(456,76473634987715428330553532),(457,14905541226988472623148),(461,8412697195593711812805),(462,505136361888357663348114980996),(469,8043748802220925706372),(471,1031448024156020871),(475,59489240672820323180530519413730222121),(477,224307217989731),(479,1139540463600345245),(480,8456241204),(482,1013429776953188487),(485,9150634525732254580777),(489,2924853),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(506,59488956659663841706005026728650768388),(518,1026937276964864197),(519,954875284611965060),(520,1026932878649892996),(521,1026937276696404100),(522,586853704731496090487578239174),(532,12027736550504854511622),(538,127008694149255),(541,963883583378350214),(542,1035941177416278150),(551,609136020754362200886062203080),(554,12147580992),(558,125909182521477),(560,125908377215157),(566,15053020595190753755202),(568,112709740839044),(570,12617996332616565317651),(571,113809252466820),(573,959376132037197956),(574,120406322233476),(575,38387195256937462955900969),(597,13208337187768711651407),(606,1062977070844739758),(622,1040449725315408017),(633,886396201694690895436865437737),(634,3481959),(636,11363649242107861958661),(641,125908511531209),(642,981902380739747986),(648,15827720793143261036564),(652,118761551593620),(656,1139540462594072724),(665,999917878962077846),(668,1013428127551529110),(683,9187586568371679437001),(694,12839492380485957165084),(695,1531276106215890964),(698,1387177408666705956),(706,119688268305299409180672066),(737,123160269340830),(739,1071984270166769830),(747,74357239909522245437104278),(756,1121518367436087446),(765,1139529467276435661),(771,1062977070777794724),(777,108202919607636519910301769),(781,26296424243129542303277076),(785,13208364209366676987945),(808,20737630312),(814,1013428676904665257),(819,4464580473187864035364),(820,9076798003793396162710),(821,881444743842984925567394422825),(824,227056332455986),(829,119989097627488584571437060),(831,16979435581),(833,1648386740299874350),(846,56494218272293882079899336603882012676),(847,1648378493358686254),(848,954875284611965093),(852,131407076245678),(871,1927607717301207090),(883,16980476083),(886,125908377215123),(916,138551351042169),(919,1031448024021803144),(930,16980476092),(932,3383639),(953,1751936540138848260),(954,8781695141207319584934),(955,1769950938648330244),(956,1787965337157812228),(957,886396201694677381888801579044),(958,126033025614159698469126149),(959,1823994134176776196),(960,1842008532686258180),(961,1139547610291798184),(962,126033542186047456325828627),(963,3514711),(964,31133308234815862091358230),(965,3383607),(967,3547445),(968,9187541525778134745284),(975,1769972931565568044),(978,1139538264174731440),(979,26296534901074886576562205),(983,3350811),(984,12581143384562709635110),(985,9335174021313602404500),(987,3383583),(989,3514655),(990,3547423),(1005,10957658747848140128288),(1006,3481897),(1007,3547433),(1010,1783483730447679532),(1011,124826092160020613624643610),(1012,1819512527466643500),(1021,15101141152),(1023,12953042998),(1025,2531625),(1026,160950945671151468505186172948),(1029,589428548463732511108972005697780283940902),(1030,38386973832974677473402909),(1034,3547447),(1035,123158255108150),(1036,75264118746180302954217619),(1039,307041168638452088749129302044),(1040,1135006070667681844),(1043,17614157418716658088526419101206233092),(1046,2941249),(1048,3547457),(1051,257522056942897136030431387656),(1055,3219821),(1057,123708548038686),(1063,3481929),(1064,3514697),(1066,1139531116745236680),(1067,1878068121400131634),(1068,14610298737421724516418),(1069,247610980104290664207699984388),(1075,841868142126996347231526092820),(1076,9002984002601856114889),(1078,128150748948012475185659933),(1080,1035953266741813289),(1082,13208332683068834390054),(1084,2109625640725028670359478737354774),(1087,1040449725517078678),(1091,756685010740740136),(1095,1026900988382969956),(1097,3514721),(1098,900800198816596040),(1099,954843394345042004),(1100,864771401797632064),(1101,1134987379439861884),(1102,80273342496894),(1103,963850593599782998),(1105,2810167),(1106,3481957),(1109,31133566412661804285370376),(1111,8412728676802651267102),(1112,1013428677844263072),(1116,819735405523927094),(1117,3969701442674456415904330652360672586038820868),(1122,1035908187637710950),(1125,1008886589873487968),(1126,1860053722890649650),(1128,981897982155816976),(1129,31133566489239492302766102),(1130,881506399244266231986032812052),(1133,3088705),(1134,123709554950239),(1138,107598382910851808959569961),(1139,126034354072493372836585513),(1140,1134992872366907445),(1141,1026930674324283433),(1142,51177427936563469212387987540404125700),(1143,3416445),(1144,51177427936563469212387987541813526534),(1145,3383679),(1146,8449581680390435315848),(1154,1098997070629068821),(1159,11437553318590417354774),(1163,215421516141055859897210675204),(1168,31060567259791251540050830394205915729809016954901),(1170,15101141149),(1173,70126147096801536703266948),(1174,1117012568181407864),(1181,1139548161256030396),(1185,123314344747336099095494722),(1190,107598235332395619655786537),(1199,1035937876733272169),(1200,8458606640825314068308624958464037),(1202,11437373174605322534943),(1204,76469022657601429519638569),(1205,36573843348953219870400532),(1206,1002839641639843438053548269609),(1207,139102919237789),(1208,2109625644956638050465994297081897),(1209,139101979844796),(1210,15237433991081509568534),(1211,3791270980257251462960290220463081835398078470),(1212,257522057164172478927826354196),(1217,1544768760739938326),(1225,12544240880419607224340),(1232,76473007636265341965115548),(1240,108211478896886720403791879),(1245,123705796321361),(1246,11437553330685045284895),(1258,1139538264443338948),(1259,107598235323379625314820132),(1267,810742502202318997),(1271,7932955736241568268438),(1272,886458763938104537795170590758),(1274,8486403092793753395252),(1275,881489781753752353368714264644),(1276,1026930674659663941),(1278,100059920719903),(1279,125359358943332),(1280,1026930674659958889),(1281,1139529467276443844),(1282,16912425025),(1283,96716463925156081215733777),(1284,1026940575633997924),(1286,1116972980930379896),(1288,262468981064678267941168398340),(1290,136347831435361),(1297,881516070503235680685217357860),(1306,119989023840511190087385094),(1313,981902380337037398),(1320,1139534415213011140),(1331,12544348975607361216585),(1336,122105418945716624359235621),(1338,124825428261900238379884582),(1344,12618036868861838114889),(1346,1540282755446382614),(1347,3416421),(1348,2810185),(1349,15384967400829514850324),(1350,65892360838755939798630540),(1351,123709555318944),(1352,1540282755446104086),(1353,1396149973036736534),(1354,11437373172956055117855),(1355,1531274456680013844),(1356,67),(1357,12617964806318856790047),(1358,8053588008),(1360,134702322122872),(1361,139104798802156),(1363,4295393320),(1364,119305065365576),(1365,136903761068104),(1366,119305065463880),(1367,123709354033333),(1368,3468402264857574031380),(1370,16710631464),(1371,106113677393950),(1372,123709958062281),(1373,28412966877263664068984852),(1374,103371459584749450016997446),(1375,1139547611433074904),(1376,1121531562716569813),(1377,12147687464),(1378,1121530463137759433),(1379,119303454769224),(1380,2941271),(1381,2548021),(1382,2287643992259098345492),(1384,3416405),(1385,9335151507164830122180),(1386,73753182891143743537709225),(1387,4295409704),(1388,11400380605617169367072),(1389,8523368657784919367830),(1390,977386678698704960),(1392,8053489704),(1393,16980025517),(1394,8412724170455587283040),(1395,869283249371987996),(1396,85766202261532),(1398,972894631259349140),(1399,8191070527389791600782),(1400,123709555335361),(1401,1387138925356941332),(1402,136905640345652),(1403,16980418748),(1404,139104663568468),(1405,139104663273524),(1406,99515802566740),(1407,81922072674356),(1408,262470492037476332793191841836),(1409,139104663568436),(1410,968384434159108228),(1411,139104999710901),(1412,123709958037705),(1413,9076901584935490994326),(1414,1098997070764351636),(1415,2150190453584585897409895756611588),(1416,139104999669941),(1417,139104999612573),(1418,9261373529272213880982),(1419,7969709598504874213511),(1420,1139529467276443796),(1421,756693258620698654),(1422,8523368650087532626056),(1423,3416373),(1424,7181090856),(1425,11342381110),(1426,16980271292),(1427,16980222140),(1428,2793781),(1429,1535756613347213332),(1430,25692699239112873404039188),(1431,25692699239113973116993556),(1432,119305065381960),(1433,267426484283635822124312592404),(1434,257522057164249056065618214932),(1435,7261949420530040974526888299388969),(1436,3514709),(1437,810736450055700532),(1438,88521222914112),(1439,88521222914078),(1440,16980082797),(1441,123709958062239),(1442,8302007697010540576904),(1443,8302007728899599098006),(1444,3383655),(1445,2941285),(1446,1139541563179573456),(1447,13171443699621292458022),(1448,1139534415481462938),(1449,1531270607113969684),(1450,131407076188334),(1451,123709488234689),(1452,139104798802108),(1453,9335174031760237985980),(1454,1391646373409366038),(1455,36875853429412795251048468),(1456,136903425425460),(1457,16710549556),(1458,136903425425462),(1459,11437553318590417354790),(1460,1008928926440472731),(1461,554661822473859659052858130574),(1462,11474298200046573240342),(1463,9335097462319832473764),(1464,1387154318989631508),(1465,1121530463204991192),(1466,118207634505854),(1467,756674014751826021),(1470,1387141674270367780),(1472,12618144956902162448454),(1473,2793801),(1474,9224371956382669463709),(1475,1396149973036736550),(1476,2555846082366163931527589801771038),(1477,89464348029142593159110694),(1478,11437553318590417379366),(1479,138551418126390),(1480,12544222866021097578525),(1481,107598124629397786098835497),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,136904768676053),(1485,1400671166997774358),(1486,100067437764742),(1487,28412966863738020437475350),(1488,9002984003701568995476),(1489,136903627808937),(1490,12544240884268099321929),(1491,13909259409475521249300),(1492,8412616116498780954676),(1494,9335151507164830122148),(1495,851279296895164548),(1496,6936696433976766767237),(1497,972894631594852533),(1498,864783495955488808),(1499,26297162157928486757777430),(1500,1135012667737473121),(1501,11437373174605322436639),(1502,103367843513969610435764303),(1503,136901345394752),(1504,116554742792257),(1505,92365486825512),(1506,1396146124611698710),(1507,1098997070630109205),(1508,1098995421160185877),(1509,63475173286816934754680979),(1510,6936818032816711508116),(1511,1121524414547656776),(1512,1121531563521933527),(1514,1121531563521933513),(1515,136905708339413),(1516,1396198901304148006),(1517,11437274089915827929119),(1519,7084252354570109820981),(1520,1013428677173125280),(1521,13134568226422339821604),(1522,1139531116677685405),(1523,314463067140644518311135330335),(1524,130857454641328),(1525,7748766872050519959116362566647870),(1526,124825649627337670324174870),(1527,12885893217),(1528,12544348966810663952413),(1529,2150128559605231334346751075393563),(1530,8302003217603390636168),(1531,105565935476894),(1532,12618036865013211799574),(1533,74357239914028594649227462),(1534,9076811514592278274246),(1535,37726427255218218923819748748294928732881879736326),(1536,1013430327178879136),(1537,13208337187767704928294),(1538,8560302678878136598664),(1539,12654934849062871531528),(1540,1035937873579024425),(1541,1139548161053663293),(1542,139105000005820),(1544,9076843046387410083975),(1545,1139540463466348708),(1546,9335065929974206136480),(1547,41211057931422660685249863994376003623),(1548,8302021240249378193558),(1549,8338896686504523645000),(1550,99135754491495030840434705),(1551,100063947726902),(1552,2109625640725028683870277619466262),(1553,9150233644881339097129),(1556,9076870068535266418886),(1557,881489779466072385641662685252),(1558,1396163716931960851),(1562,981901280825409620),(1563,139104597016763),(1564,108202698242201285109932073),(1565,9150589481488032718968),(1566,981897982156210240),(1567,11437229051169969717255),(1568,119860593524862),(1569,4464580491881843695638),(1570,8449581680390569533588),(1571,1026932878649893001),(1572,9335025395928628043977),(1574,32038895664264827462058000),(1576,8523395679932775022793),(1577,1639378441399271473),(1579,1139542110049312935),(1580,886458763716739087169086742566),(1582,11437229051170506792998),(1583,16912425057),(1584,13208337187768711176199),(1587,4464580495730872451108),(1588,123153691910240),(1590,7969898756287098962068),(1591,13134568226422474448964),(1592,9335097462319832539309),(1593,13134550210374026240036),(1594,1139514071965794452),(1595,13134568226422339960883),(1596,881516070503235683983752314957),(1597,8781695141208057897161),(1598,1098996520874180756),(1599,3456759802610970310560007358970267057571020804),(1600,6004321182859828938078344638955526),(1601,1135030259923492960),(1602,10920940888539839766533),(1603,123709957972128),(1604,1040449725718405270),(1605,1139529467410686085),(1606,13134550210374361653293),(1607,9076798001593969721415),(1609,2150165700526935801809428260470790),(1614,14905446628855839596585),(1615,9076843046387410460847),(1617,1531274456948449348),(1618,136347495702593),(1619,139104597270716),(1620,16980082861),(1621,9335183041156771053688),(1622,13208332683068297371689),(1623,1040453574143418569),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,1135043454063018081),(1629,109957672927297),(1630,972865490374549513),(1631,125351037247553),(1632,100062068219958),(1633,105561505669184),(1635,2941239),(1636,1139510222534189204),(1637,1121530462063993028),(1638,589329584920792349826102902918),(1639,8560262142083443769477),(1640,574473094970082798742581878982),(1641,65289669010057028514799751),(1642,1396198901773951014),(1643,1121531563521802441),(1644,107599010100150317097787465),(1645,1139529467276443805),(1646,1067478469435760772),(1647,1607835650211070020),(1648,11437445232199360462895),(1649,11437445226701466550279),(1650,1098997070630109317),(1651,1032535084037082625523725967380),(1652,9150566960191495512184),(1653,8523409192380991725769),(1654,8302034751047723458720),(1655,8302007724501753921695),(1656,1139534415078588564),(1657,16980590821),(1658,16980418779),(1659,887308094182588581),(1660,99135754586077220420763656),(1661,1108009217821393055),(1662,950370032092782724),(1663,4990042280206309504225034221305990),(1664,11437553330685045162015),(1666,31133308234815862091358239),(1668,1072180899449401205105204060198),(1669,9003056068993060610221),(1670,9003074085041173471396),(1671,9076770979996407218326),(1672,130857722839121),(1673,37480722203628425615786021),(1674,124808865546388),(1675,257522661737839327822798422036),(1676,1062977070509400240),(1677,5801001907481576369783034735730710),(1678,1013431976446206112),(1679,15089819494550180372486),(1680,262463237744553761983627837444),(1681,1387141674270367764),(1682,1121515068766961797),(1683,25692699239116721896177684),(1685,8412679160296561352741),(1686,123709958062273),(1687,139102651064477),(1688,1121531563521925336),(1690,70126220946839223790018693),(1692,8818611126460476784800),(1693,103374594981762692249214998),(1694,1535760461839351828),(1695,29319587441475446460792861),(1696,206716306792489),(1697,1139548161054351517),(1698,74357719601440902302261449),(1699,1008926177124515936),(1700,1130525566757953671),(1701,20871848040),(1702,262470492037476332790507159556),(1703,123709958054089),(1704,67103352950442793689596052),(1705,1139548160047718557),(1706,9335178535360133603501),(1707,232751467765222564116929134614),(1708,123709957603473),(1709,99135754568063921825587268),(1710,113945317250806005604073494),(1711,11474298200046774444063),(1712,28412966877252667945951263),(1714,1013428677843878047),(1715,1139536613766406320),(1716,123709957996703),(1717,9076770979996205891767),(1718,9335097462319765594288),(1719,17614096571487847391846150224063021060),(1720,118209647952019),(1721,8523368657784919343254),(1722,11363649242107862130708),(1723,1013431976445862045),(1724,1067452079008948356),(1725,11363649243207575085076),(1726,123709018079327),(1727,7969840204543939494021),(1728,139104060186781),(1729,9076770979996205965462),(1730,116010960257179),(1731,139105000169660),(1732,136905574113496),(1733,1121530463137865944),(1734,1130537661184376980),(1735,73753182904656193364926645),(1736,136903627808916),(1737,1121531563521908952),(1738,1121518367436087431),(1739,206716307021865),(1740,1139547610493419735),(1741,107598235323386772274618404),(1742,9335007374382420426884),(1743,1121530463204942039),(1744,626473226745202418463415222453),(1745,1139541011276013700),(1746,12618144951404268740681),(1748,123709353959584),(1749,864795044384989340),(1753,13135149190774271000612),(1754,14295834757),(1755,1013406682913554568),(1756,15101141137),(1758,574474002033395896488501248134),(1759,1067469673342738564),(1760,1035941177416278183),(1761,604186074354943536047022768328),(1763,123709554950289),(1764,15101264017),(1765,255046176864326375480163336233),(1766,12544348973408069525524),(1767,206716307038249),(1768,89464348029149190027550728),(1769,36573843357957120254713887),(1770,89464348029142593159110664),(1771,2150187984958800258232302042628102),(1772,11474329710398611537961),(1773,11363649245956354228265),(1774,11437445230550093045801),(1775,107598235323386772274356229),(1777,15975173135897138167840),(1778,17613609726801645310645872814238875652),(1781,2515281263158786803703400460992540),(1791,881489779207669337727397560348),(1792,8456159284),(1795,11363487112520941248532),(1801,1134999473597915176),(1802,3456788386828252150479121295447848218536230916),(1806,8301940144115641647249),(1808,119688342168844044039979074),(1811,98964167204916),(1812,139103590424733),(1816,16980418621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724366 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c54c80791bd5 0x1f7c40a80090ad2 0x25446b874911c6 0x88402d80690b56) (w 0x2b4427780b50a1e 0x403f8d9711b2 0x24a40ea8cc880d3 0x324034859518e6)) (q (w 0x26744f580b50a1e 0x23645688a87008e 0x1f427780091b2e 0x2601180010442) (w 0x105c1b740478eda 0x4c00c88b880d3 0x88403e8e0080f3 0x2eea03fc0090ec6))) (q (q (w 0x2cc5c48dd7040a 0x11c47188151532 0x142c1f88ba500fe 0x2438888d915a2) (w 0x16c256800109de 0x6444d40958442 0x135c1e280130167 0x8c53f40b589be)) (q (w 0xe3c124888c817f 0x259418085b1072a 0x76428786cb122e 0x31cc1f88c7903be) (w 0x2a6403e84ef1bd6 0x238c40a80230002 0x1c4446c8a8715a2 0x15a403f80470012)))) (q (q (q (w 0x29c2011c22100b6 0x11c52b40d98efe 0x137c26b8c408277 0x6400b88c482af) (w 0x20451441598026 0x16c2cd808192b6 0x13bc09d8001174a 0x88438888d915a2)) (q (w 0x16a404a852a8277 0x16c277813b01f6 0x88438888d70e92 0x69c287409580fe) (w 0xb9c10285951926 0x16b41cb8bbb0046 0x238c40a8a9909de 0x235c3a488d915a2))) (q (q (w 0x15a403f80090e22 0x8e110805b012a 0x250407388af1bfd 0x11c52b88d9150e) (w 0x17b405f80230e22 0x1114040407f8002 0x2e2425684a9115e 0x214454c807f0b2a)) (q (w 0x17b40238a5711c2 0x1c4404a85690046 0x88402d859b0002 0x1d8c110807d136e) (w 0x2653b80018012 0x26bc004876308a9 0x6110807d0002 0xd22004c76714fd))))) (q (q (q (q (w 0x12a422240238592 0x8c68f4047895a 0x4193899880b7 0x1994602407d93da) (w 0x5c047407f80e6 0x64443408f8032 0x6cc57340958026 0x39e2f385f6817f)) (q (w 0x41c04e818d0321 0x16e277805a813b 0x2ca09dc76d00f9 0x31b2059c013002e) (w 0xd743f4415d8abe 0x281403e416386a6 0x69e3b4807c831b 0x181a0d4c55f0cb9))) (q (q (w 0x14aa0f4c6590d0a 0x157c03f4203883e 0x88e2f385f880ff 0x89e00083211331) (w 0x24d2101c0fd0405 0x20211dcb3f048e 0x295c568859b174a 0x1bdc342817e8103)) (q (w 0x4ec52b808114c6 0xb2406a89651282 0x2b4428689d3136e 0x1c4447188d9102a) (w 0x63403e859b09de 0xc5c4cc4081844e 0x248a040c0010102 0x1734040417f9636)))) (q (q (q (w 0x8fe0008aa6831b 0x90615a82bb04a9 0xa0a11cc6650472 0xa43bc82e7026e) (w 0xb2402d82ed0a1e 0x205447084ef0046 0x236456888e30f1e 0x6ac4a5405b8f5e)) (q (w 0x347c28740bf817e 0x2e242d8848b1122 0x16c44141378ad2 0x15a409b81b11112) (w 0x236456884ef0046 0x4de19389de80b7 0x9160e481bd1251 0x952123c32713b1))) (q (q (w 0x27b2124c3b50766 0x85c53642598ed2 0x9a619389ec842f 0x2664143c31713a5) (w 0x259413442898002 0x9ec134428d8592 0x20543c7828d00b6 0x26dc38882c911c6)) (q (w 0x69c144818d044e 0x404089991426 0x6400b801a80b7 0x9c43a2401b8026) (w 0x13a433286be8103 0x69e3c38526831b 0x13bc20c80ff014d 0x78417440a78b0e)))))) (q (q (q (q (q (w 0x71c480428986ba 0x121c26a428d837a 0x1fa41c78b868527 0x5c04a42ad841e) (w 0x1e600b8078812b 0x27e2159c58f1281 0x105c21f841d042e 0xb1e5938c40842f)) (q (w 0x44cc815d0349 0x256c0d580c901de 0x16c03e8c4301f6 0x89c4db80d51282) (w 0xcec5e6825485a7 0x298c14482ad04fa 0x26641df868d0d0a 0x1da453f8a6d0592))) (q (q (w 0x6ac1698a29083a 0x205400080fb12b6 0x250406488e30f1e 0x1ddc3e7877f01aa) (w 0x1d24293804901ae 0x310c277871111ae 0x33c509805b00fa 0x26641438227136e)) (q (w 0x6a452b42ad8002 0x105c00089990276 0x1c4446b87490a4e 0x4ee514805b09de) (w 0x1da40ea835514fd 0x274c32385eb15e6 0x107410b89f914da 0x143c1f2813b087e)))) (q (q (q (w 0x2b443a48527055a 0x238c46c88d70f1e 0x1f411389b70e22 0x4277805b1332) (w 0x4e43c082d480b7 0x277a03ec0d3019a 0x1d844d4413b8ec2 0x83e145820e842f)) (q (w 0xfb4287801f088d 0xab61f68d6e844f 0x214446c8ad1044d 0xeec036422791c2) (w 0x16c3b1823e85a7 0xb5626d85de847f 0x456b876300b5 0x33c06b8d2085f7))) (q (q (w 0x24a41df89e2866f 0x2ea19ec7630e52 0x33cc32c86850dee 0xd560de815c8693) (w 0xfac156878105a5 0x57412342d387da 0x4de064823b026e 0x2f846bf82790739)) (q (w 0x6cc2af8e1d1b02 0x121c236415d8706 0xab411384450f02 0x216a113c8e110a2) (w 0xbb424580290bde 0x1fec4c542478a1e 0x4dc4c2817f04f3 0x4113824701aa))))) (q (q (q (q (w 0x1e3c17b80070046 0x1d843b189bd15a2 0x1d2c42b85ab0b4e 0x3bc17388d909de) (w 0x16c3a983010a4a 0x1c4447188150592 0x262a0bfc23f05f6 0x4d44a2899702ba)) (q (w 0x35409b89851246 0x142c28682ad0192 0xb9c18080ef02fe 0x166c2d385ab0ea6) (w 0x13bc01182c90002 0x236456882f7000e 0x1c444718815137a 0x1d6c3b182fb047e))) (q (q (w 0x1d6209ac05b0ec2 0x1f920aecb87041e 0x7840ae83a70746 0x27842fa85fd0d86) (w 0x1ca419e867d0d0a 0x1ddc3e783270ec6 0x406b85090ef2 0x29c20e88f3150e)) (q (w 0x1d245cb88d915a2 0x3d4277802311ae 0xbdc00381351886 0x16c38888e3102a) (w 0xf420bfc2fb047e 0xa9409f820f857a 0xe0c6c0868d02de 0x25144bf89971246)))) (q (q (q (w 0x143c064823b02fe 0x369420e80a705a6 0x13bc01182c90002 0x236456882f7000e) (w 0x1d8c4718815137a 0x2e5c02d87610eb6 0x3d438888d70e92 0xbec11f81351886)) (q (w 0x4de06a8136814f 0x2e1c105832702f5 0xfc3bc874d0fca 0xf94014825f10ae) (w 0x143c17682eb048e 0x1c16484ef026e 0x5ee20b8ad105ee 0x262c4c281b30ff5))) (q (q (w 0x29c0bd894512fe 0x236427780230002 0x238c40a89bd0f1e 0x2e5c02d87610ec6) (w 0x3bc38888d70e92 0x8fc09a8c4301ea 0x24944c240a785f6 0x2ffc09b89231316)) (q (w 0x29c285850d01aa 0x4d45cb8c4301de 0x1d244de87630ec2 0x236446b881515a2) (w 0x1c44011800711c6 0x8fc17d82f70592 0x8e00084ef00b6 0x26bc00083211321))))))) (q (q (q (q (q (q (w 0x19c446b405b8046 0x16c59082c90e22 0x627780010046 0x8e5fc8ac910e9) (w 0x16e26f83fd08ad 0x592053c48b1bd5 0x1ee2ca83f100f6 0x4d64d587b110cd)) (q (w 0x283209bc1eb16dd 0x18820b2c103020e 0x16ec496417b8d4a 0x7ae1f88dea82ff) (w 0x1af2105c5bb05a9 0x196430242278d4e 0x1a4c12a423f8d0a 0x11c00f8826848f))) (q (q (w 0x2ce45cb8447174a 0x2284453874910a2 0x234c2fc80f501fa 0x13bc2f3841d1a2e) (w 0x337c2fc42d387d6 0xcf663b830085f7 0x36fa1b5c80f0601 0xe630486050072)) (q (w 0xe56212820d10f1 0x143a1cec1411259 0x107c60343ad8042 0x1d7c4f443b38406) (w 0x13d447c8bea876b 0x1a6429388770f0e 0x2b821e1c4230b56 0x25821e2c0010442)))) (q (q (q (w 0x2fe4469887315a2 0xf6e2f383eb09de 0x215c28782e50bf1 0x149a172cad1150e) (w 0x107c6a643f7882e 0x3541aa893c884f 0x40c44e43558192 0x2ca413d4103820e)) (q (w 0x11061cb8d60820f 0x4221c75f14f5 0xb240838bf088ab 0x27a422a8a7c820f) (w 0x136c49644558002 0x321c14f85df0282 0x1d7c53e4457837a 0x118e271892c88bf))) (q (q (w 0x178c2ee823d0b6a 0x119e1108a9c88cb 0x115622a80010772 0x3472234c4e10d81) (w 0x1d7c4e9446b8aba 0x12161c683c68903 0x2592245cb1f04f5 0xcb422a448f8592)) (q (w 0x2a6c451896488ab 0x124e3b28a7e8923 0x108e21284231a99 0x203a020c0410891) (w 0xf9455d448b8916 0xa428744a7882e 0x2c7c56882ed0d3a 0x2edc42780408953))))) (q (q (q (q (w 0x106101841f10ee 0x1432256c58101fd 0x2b4413d850f03d6 0xa414241eb963e) (w 0xbb4287850d0a56 0x2c7c568878704f6 0x13bc180880f1026 0x260c54240298592)) (q (w 0x143c053850c850b 0x12be0008a7c814f 0xbbe59a86cb05dd 0x169c1cc81eb06d5) (w 0x7ae16484ef0b56 0x6d41b5caad0bb9 0x255c08f8456896b 0x6f42ee84af0b5e))) (q (q (w 0xf1406480d5127a 0x12be0008a530b36 0xc5c4e781eb14f9 0x115439883c5095e) (w 0x255a0f5c0011416 0x273c07d84af88ae 0x32406a893d062e 0x134e077859b0002)) (q (w 0x78c2878b2905dd 0x3cc236878107e6 0x1ec2d485ad01f2 0x24f448c895706be) (w 0x64c0de81c7036a 0x1ee0008a0b09de 0x177c55684cb0889 0xd7c427893d1aee)))) (q (q (q (w 0x294c2878d2710d6 0x3e41f5836a81f3 0x273c16480fb12ae 0x1494269807b062e) (w 0x13bc529846703d6 0x1ee2cd8001078a 0x7ae1068425176d 0x403d85a114f9)) (q (w 0x836164890e80f7 0x20541068317139d 0x1ec53e8a8510f6 0x2892177c001078a) (w 0xdae1f283eb00fe 0x294c5128aad17c1 0x8841778a9c884b 0x1b443942ef8002))) (q (q (w 0x10741e18b9708da 0x1a2c1df8a690bce 0x115c2da892d0906 0x3f44ab8d1f0416) (w 0x273c16480fb0732 0x282c2778a7d062e 0x6f422a80c900f6 0xd5451280d5127a)) (q (w 0xf1452982ef01de 0x41108a9d0002 0x2ccc361815c80db 0x1fa43e7867d19c2) (w 0x23cc3bb877f0e8a 0x78c1a88353102a 0x349c437886503c2 0xe64164850f165e)))))) (q (q (q (q (q (w 0x33bc2da892c82bb 0x2ab42128d7703c3 0x282c0ae83eb144a 0x349a0aeca53036a) (w 0x57449e835f06d6 0x3ec07e80f512ae 0x29f418b89cf0592 0x11541e2822109de)) (q (w 0xbbc0008a5300f6 0x1a3412a406d80da 0x2a720aec74500f7 0x1b6000822100da) (w 0x88454e80011949 0x24a036c06d0002 0x45914093871e 0x82c6558cf285df))) (q (q (w 0x169c4ab846d0906 0x29f450585ab0b5e 0x16bc2574355837a 0x10468f835486d7) (w 0x166c0de85df0996 0x13bc18b89cf0592 0x297c06a893d1416 0x41e2845500da)) (q (w 0x24f40de85dd155a 0x452983c501aa 0xe6401440418b36 0x1cc45918a7d0b4e) (w 0x1b41e280411416 0x32aa014c00108aa 0x1061058cf309c6 0x32406a84571279)))) (q (q (q (w 0x3ec4ab80ef0b36 0xa41e28a5305de 0x12d452943558002 0x3e41f2834888cf) (w 0x3ec4ab81b506aa 0xa429282ef0592 0x297c1e284ef0b36 0x4529845500da)) (q (w 0x33cc371823e8053 0xe6453e40f98dee 0x9021aac2c9050a 0x10467986c10e5a) (w 0x782236c6590d0a 0x28945568467084a 0x11b20f0ca53036a 0xd5407d8957036a))) (q (q (w 0x297c1e2802905de 0x4529845500da 0x1b60ad8d1a8053 0x411080291539) (w 0x2a740008a7d0eca 0x952014c0010442 0xc2437582db02f6 0x43a0adc70b0492)) (q (w 0xd2439584db09c6 0x3e667980f91342 0x1a441fd80bb0e7d 0x97c40f40bb8dee) (w 0xb6e2b085e08493 0xfac177c7810775 0xd566938b5f07da 0x21cc38d8a8713ed))))) (q (q (q (q (w 0xfac2778bf907b6 0x1c6c4fb43c58bce 0x2502172ca8705ca 0xfac17243db81aa) (w 0x88455a42e58bce 0x11565a483f4884b 0xbb44bc880107e6 0xb240ee85e706fe)) (q (w 0x12be0ed8e1488cf 0x8b41fa8cc703a5 0xb240ee847f06fe 0x3f40f544b5840e) (w 0x2d241db852683d7 0x2cb21dbc78b0e92 0x2e02269c1dd07d6 0x2004391874901fe))) (q (q (w 0x13bc1758d2706aa 0x1434256850e86ab 0x20243a48b391702 0x12ba256c4ef1002) (w 0x21bc4328815007e 0x3fc0d386ce807f 0x143c1b685810e4a 0x206c01f8b910a1a)) (q (w 0x76c3c087730776 0xd5425682ed04be 0x134c2d080f501fa 0xbb207fc4ef0592) (w 0x21ec3c782eb0492 0x2a142c783a3074e 0xb2407f8ab1050a 0xbbc01f40ff8b42)))) (q (q (q (w 0x1e3c17582ed03b6 0xe4201fc2c910de 0x107c5db41a7882e 0x105c5db4249840a) (w 0x97e310861f03fe 0xbbe25f84b90bbd 0xe8c257813d05d1 0x20543ef878f1bba)) (q (w 0x2ce41d6413d8592 0x8ac116880903a6 0x37741d184af05da 0x2a64254880f0fb2) (w 0x74e23382070592 0xd56381864f17a9 0xe8c439881b04cd 0x9241428a850ee6))) (q (q (w 0x35c06a82c909de 0x99e1f581dd019e 0x1cac593864902e5 0x5ce37787430dc6) (w 0x20246ad8b3912ed 0xd4447382e9109a 0xfac13380fd02e6 0xb2439884ef03ba)) (q (w 0xd544ec842512fe 0x5ce2d086ef13c6 0x5cc1b6c78313c1 0x34c20b9c42505be) (w 0x1c0c0b989df0ac2 0x1c620b9c6ef13c6 0x27844ef86430ac2 0xb2427784d301fe)))))))) (q (q (q (q (q (q (q (w 0x278c1aa89d90e06 0x25fc377873102e6 0x1b845e54173884a 0x1bc38c88991256) (w 0xf94095865b00d6 0x12d4285856313c2 0x2ef4540894313b2 0x252c05f886f10f6)) (q (w 0x2e7c07780fb027a 0x32410382df0b42 0x206c06a89291a3e 0x7ac54c80d70ee6) (w 0x33c27782c912fe 0x107426f89d8817f 0x21ec2da8b97187a 0x2e7c07d813d1296))) (q (q (w 0x177411e85e30b36 0x2fc4ef8b3d0ac2 0x33c49487731036 0x1bbc39880d501ae) (w 0x81c27782c903d6 0xcac4bf8a9902e6 0x38c417540bf884a 0x2e7c07a81d3095a)) (q (w 0xb240f58a990b42 0x119c4f0820709de 0x143c0aa827e827b 0x1e143c382eb0a1a) (w 0x204c2d38b1f15a2 0x3d46168b9f101e 0xe16484ef0006 0x177411e85b51879)))) (q (q (q (w 0xbac0da8351182a 0xedc5f388011296 0x158400181d3083a 0x2fc233813d13be) (w 0x25fc0b981eb040e 0x1cc427782c90656 0x3072001ca99084a 0x195452c40bf89a2)) (q (w 0xc644dc413d8c92 0xc0e9c32b02e7 0x22843ef84548007 0x179c0ee85f71152) (w 0xcac4f6427f8592 0x25c2001c003075b 0xeee21f89ab1752 0x109619583251339))) (q (q (w 0x2cac5c840038006 0x1b2c59a445581aa 0x2a257c4d3095b 0xfac25744d38c9e) (w 0xf5415644af83ba 0x16bc1d48284855b 0x2a1c33e88d487ab 0x21ec43987450f1e)) (q (w 0xbc2278c4ef0a52 0xd4443d85098f1e 0x159e0ee84f1150a 0x15a6178867f11a9) (w 0x2cca005c65b0015 0xcac4f2456b87d6 0x171a001c0030ae3 0x18f41b645738d46))))) (q (q (q (q (w 0xcb454e856313b2 0x18ac377870f0e32 0xdb619583250006 0x15f638786311539) (w 0x1e443028403175d 0x18dc4ec8685181a 0x1c3c54e832d064a 0x1b7436d862b0dde)) (q (w 0x1c0c4f1857d13c2 0xe1b6832b0006 0x17943a086af04bd 0xaf43f48c8d0e5a) (w 0x2a1c1e8877f05d2 0x81406b80cf0f1e 0x21cc1c683a3074e 0xa145cf84f110f6))) (q (q (w 0xb2427785a1150a 0x1a8c35f436d83ba 0x24b465b82bd0807 0x1d0c278c72b0e5a) (w 0x115449e838303a2 0x273c16484ef0afb 0xc744d981dd0626 0x16660008029132a)) (q (w 0x294c2cec1c90ff5 0x451285990b47 0x111c5448b968b33 0x4ac02e81a70b53) (w 0x16841b6856501de 0xc4c4e785070b96 0x3241f5843f0a46 0x24f41c18a7d0376)))) (q (q (q (w 0xa44ca84af01aa 0x418e89b309de 0x1cac177892c834f 0x69c52987430722) (w 0x24f41c181bb03a2 0x13bc2cc84af01aa 0x26cc01489951532 0x34e20d3c001063a)) (q (w 0x16841428d81071a 0xe0c277825f14fa 0xf441a782bc850b 0x360434682a505df) (w 0x6ec14280fb12ae 0x13bc22a893d0706 0x273c18e89b30592 0x1b6436a86d30626))) (q (q (w 0x2e0c4bb434f8b46 0x10ec20b84a5088e 0x4ac02e8c11053a 0xa142b280ef01fa) (w 0xb2429185070b96 0x3241f58313139e 0x12bc06a893d0376 0x13bc0148995144a)) (q (w 0xa16000831d1366 0x97c29486ad1af9 0x255c105839c84bf 0x1d2412f80fb06db) (w 0x5bc33e88e51142 0x7441428a531b02 0x35449e83830376 0x289425783eb0192)))))) (q (q (q (q (q (w 0x13bc0d386d5069e 0xc4c4e782c91532 0x265418e89b303ba 0x23920d3c0010052) (w 0x1f7c452823118a6 0x20dc437886b099e 0x16a420c894312ee 0x4ac68f805d117e)) (q (w 0x159413380ef01fa 0x148c28385cb0b42 0x12bc06483eb03ba 0x40148995144a) (w 0x35844ab425f89de 0x177c1c682a50b36 0x1ad434686b307a2 0x29f2133c3831b02))) (q (q (w 0x6ec1338a5304be 0x289425780d5127a 0x1cc427781a70c96 0x26cc01489951532) (w 0x418989cf063a 0xc0008a690006 0x33dc2788d54834f 0x1a14301860507f6)) (q (w 0x97e32285eb0dee 0xc740d38a5f144a 0xc000802914d2 0x12407a803e84cf) (w 0x2e442c7880d1562 0x7446e1403f81aa 0x17ac37b86850c82 0x10fc07f80d5127a)))) (q (q (q (w 0x1cc42838a7d04ce 0xa44ca8a691532 0xc4c4e7831d1366 0xc00081a714be) (w 0xfe277803e8093 0x25ca07fc0fb07a9 0xec67b840f0702 0x1a1432086030c0a)) (q (w 0x10fc133c5eb0dee 0x3fc4ab828583c2 0x69c52f804914fa 0xb240148a690a0e) (w 0xc4c4e7831d1366 0x24f2024c0030002 0x13bc22a81a79a86 0xb2402486db0da2))) (q (q (w 0x26cc0ee8313139e 0x40148995063a 0x3540d3439d8006 0x13bc1ce81e1095e) (w 0x1b6c3688029132a 0x12453e80ff12ae 0x273c18e89b30592 0x69e00180010626)) (q (w 0x168401f8d531279 0x1b6c01489951532 0xc744d9804914fa 0x69c52f8313139e) (w 0x297c14280030002 0x255c0148507034e 0xb245348a7d01fe 0xc4c4e7831d1366))))) (q (q (q (q (w 0x24f201fc0030002 0xb2407f4049924a 0xa1614a85c6834f 0x97c52f81dd0af9) (w 0xb2454e82df064e 0x28942778313139e 0xd3a1cec00314d2 0x297c0ee839d0da2)) (q (w 0x289416f8a6904be 0x18ac54e8003064e 0xbe4304425f807e 0x273a17cc6f70c06) (w 0x7844ab8313034e 0xc53e800304be 0x18f41338a5e84bf 0x141c21f8327153a))) (q (q (w 0xfc12f82df0006 0x283212fc00314d2 0x154312434f80d6 0xe7618e89b280ab) (w 0x367212fc00304be 0x1fec52543d583e6 0x115431d827888ab 0x43c26c86c084f3)) (q (w 0x180c39582bd07f6 0x303413184558c0a 0x9e437b85eb0d0a 0x9e60d38ab70c56) (w 0xc4c13c859d1389 0x261413388ea84f3 0x13c43b0827889e3 0x141c01f825f05be)))) (q (q (q (w 0x262c31d8a4a84f3 0x1ae427486850acb 0xdca2bec62b0d7e 0x1d842be85998d4a) (w 0xb7c2788279079a 0x9e6283803f04be 0x9e22bec6f71759 0x1b8c22a4279864e)) (q (w 0x1a1437b8c0d04c6 0x34643b08a4c88ab 0x1a1422a8375057a 0xc9c315898f10e2) (w 0x97c01f8279143e 0x168e5bb8a6284f3 0x18ac27885ad88aa 0x1ae43428a6289e3))) (q (q (w 0xdcc4cc86a50c76 0x16c61ba862b057a 0xb7c283832709e2 0x97c01f827914da) (w 0x2a9c31d89aa84f3 0x18ec4bd44f1863a 0xf544d145cd9356 0x1a1422a86050c06)) (q (w 0x141c27886f70bd6 0x9e412f803f0c56 0xaf435286b889e3 0x17341b985d18d0a) (w 0x18ac278837506fa 0xc9c13c825f007e 0x18ac22a887089e3 0x173418d898e8b9b))))))) (q (q (q (q (q (q (w 0x13c450f89ad06fa 0x9e613c825f007e 0x13c631585ad1451 0x1814301837d07a9) (w 0x1bdc2f5868504ce 0xc9c315895f131a 0x141c21f863f0c72 0xfe12f803f04f2)) (q (w 0x12a417581550505 0xb2427780d50a1a 0x115452d415595a2 0x264212fc62b0c76) (w 0x412f8279864e 0xfc510800314de 0x18ec2e88a5a84bf 0xdd41b983271322))) (q (q (w 0x43158a6504be 0x97e001803f14de 0x412f863f04f1 0xfe001803f14de) (w 0x7ac64280cf0969 0xdfc164820708ce 0xc7418989b3139e 0x29bc014899509de)) (q (w 0x289422a8a5f04bf 0x13d46ef83f484f3 0x203c4088a870fba 0xa0e16481dd0bce) (w 0x29f213cc27914f9 0x9e432b8a5f04be 0x115452f425f944a 0x97c54e862b0c62)))) (q (q (q (w 0x97e0018a25007e 0xc9c4c284551319 0x18d431680010c56 0x97e01f825f0002) (w 0x2e4407d81e112ad 0x20243c58b390606 0x81c16482eb1002 0x3542778313139e)) (q (w 0x24f41a8803f153a 0x97c1be89b30706 0x35b44c542798006 0x34fc1938985131a) (w 0xf3456b8ae90592 0x97c1c1835109de 0x431686350c56 0x18d4553803f04f2))) (q (q (w 0x97e01f82790002 0x19ac13ccaf714bd 0xc4c4e783b71142 0x29f431b841d09de) (w 0xc12f803f153a 0x29f21eac003073a 0xb241758801076e 0x13bc31b8313139e)) (q (w 0x2a744d980d5083a 0xd441c1837d127a 0xc12f803f07aa 0xf54319800087ab) (w 0x235201fc03f04be 0x97e58f8a871682 0x359a1eac65708a9 0xf54525445589d2))))) (q (q (q (q (w 0xa9410744a99436 0x4c00b8894841f 0x1a940c644b58032 0x142628488e28b5b) (w 0x1ae22e6c63d095d 0x2a1c61545998b32 0x98c15e45d187d6 0x1cac3518c3c8bc3)) (q (w 0x9ac4b98c0d0d72 0x181418a860304e2 0x278c37b86850bd6 0x88431d863513c2) (w 0x2b741a645ef8c56 0x252c3b089d913be 0xc4f4899d034e 0x42f78ad7007e))) (q (q (w 0xd3601f800313d2 0xbc22b9c42d0ae5 0x21cc3c78a8b0be2 0x1cb467945f190f6) (w 0x125c1df89a08be7 0x8fc30181ef081e 0x278c34286f70bd6 0x10fc31c863313c2)) (q (w 0x8fe2f7897f0c56 0x411f834d13d9 0xfc283800313d2 0xd3626c8402847f) (w 0x30f4270868b0d81 0x1cac3968241069a 0x25fc31689e31622 0x276411f862b0c76)))) (q (q (q (w 0xc4f480010c72 0x63409d4403807e 0x100c1bc86a5056a 0x276431d897f047e) (w 0x431689e30c72 0x27b401f800313d2 0x136435b413b807e 0x1cac12a8c3d0d4a)) (q (w 0x6363428c0d04c6 0x1adc35c844d0509 0xfec0c683790d4a 0x278c2f58c710c06) (w 0x18ac31f863513b2 0x8e20c6c6850df6 0x1ae43608c5708a6 0xddc31982b513b2))) (q (q (w 0x17ac60689e306f2 0x7b40f486050dc6 0x2784342818d12fe 0x27a4000862b0276) (w 0x8fc37d8003007e 0x149c20b84148007 0x97c15188730d82 0xe7c06a835f100a)) (q (w 0x255c49e85af032e 0x7840ee892509d2 0x2ab45b989b314a6 0xfe00184ef0a0e) (w 0xe4209dc7650005 0x636395892d085a 0xfe0018765007d 0xfc0f4c35514f9)))))) (q (q (q (q (q (w 0x63636d818c807f 0xa8c20b84150d81 0xd7c2f888050a4e 0x16bc0cb839f01aa) (w 0x13a44928957127a 0x4ec5568a5303c2 0x141c1aa89b303ba 0x7a401f800309de)) (q (w 0x7a63528254807f 0x1a34371872d06f6 0x8fe3518c408473 0x57211cc2390e85) (w 0x1d0c371872d193e 0x2dcc65d8aac82bb 0xc01f8263944a 0x19243258a24807f))) (q (q (w 0x100e1aa8a5e850b 0x1cfa01fc285007e 0x1c46db45f18e56 0xac41a689190142) (w 0x3540cb88050546 0x255c49e8dab073e 0x294c0f08925086a 0x26cc1a882850772)) (q (w 0x26cc0ee8a7d0eca 0xfc201800306aa 0x56c088843a807f 0x6bc10d820b0b8e) (w 0xfc13140718676 0xd3a01fc2850006 0x1a8c6a240a180de 0x56e09d8a7c8223)))) (q (q (q (w 0x1a429342638dde 0x255c28785af07ca 0x2ab40f087491672 0xd7c17888011012) (w 0x294c492893d01aa 0x77400184ef04c6 0x1bbc5128a7d1606 0xfe01f86ef14be)) (q (w 0x1bbc514856316b5 0x98e3308a2880d3 0xa0c6ee406980d2 0xd3e1cc8631050b) (w 0x26fa1aac3990509 0x100e50e8a1f069e 0x17d649389251389 0x37722fbcaab0e31))) (q (q (w 0x2d642fb460d9596 0x100c308c6610276 0x1bbc01f80030632 0x18444d1461580d2) (w 0x1a637780690c2a 0x2294073c63101cd 0xbc439f88070cfa 0x1f74115461183ba)) (q (w 0xba463f88070556 0x81c14180d703d6 0x29dc4e986110592 0x1bbc27787190db6) (w 0x18c40ee80070006 0x18542b18a288c2b 0x98c5368a6306a2 0x69c185895484c7))))) (q (q (q (q (w 0x17d230ac9c9149a 0x18c430880d506aa 0x5521aac0030c2a 0x203c4098937163e) (w 0xe640f58ddd124a 0x29644e38a4b0592 0x4ec2fb86db06aa 0x1c13184030cc2)) (q (w 0xfc00184ef0632 0x1a603483510dde 0x2d8a0aac765136d 0x357c68041eb85ee) (w 0x26a418589470b5e 0x266c10389b70276 0x1a44d189ad03d6 0x7ae53e8069807e))) (q (q (w 0x108c2c387230265 0x65c2b3852701e6 0x255c49e85af06be 0xfcc1f881e1124a) (w 0x13bc12f8b3510e6 0xc5128a0b14de 0x294c2f3863103ba 0x12606a804881e7)) (q (w 0x289409d8a5301e6 0x2464158880481e7 0x255c0c981c7073e 0xc51281e10ff6) (w 0x4ec529835103ba 0xfc53481eb01e6 0x12403489b314be 0x26cc0f5813b14a6)))) (q (q (q (w 0x181201fc069144a 0x1b74606831504e2 0x195434286f70db6 0x1a63c1803e8093) (w 0x3ce18a826b0c09 0x13141628aad0485 0x17ac60686a904da 0x1adc14c80f30dc6)) (q (w 0x1bdc529845509d2 0x56c51286570d0a 0xfc03480030772 0xc543718cf2807f) (w 0x4ce395874680d3 0x25120f5cbc30005 0x26644be81a70616 0x25ec2ae87190e0e))) (q (q (w 0x262a12fc6610dde 0x26544c2825f03d6 0x2ce4490403f807e 0xb9420e88a7109a) (w 0x29b453b89f90cd6 0x2a6421f84ef14c6 0x6560ee819484bf 0x98e27785cd14c5)) (q (w 0x8e20cac63d0329 0x8fc1bd42398dde 0x1d04371872b164e 0x97a11cc6ef0472) (w 0x1bbc11c8a630c7a 0xb244e5423984c6 0x356c13282e912ee 0x229c426878f1672))))))))) (q (q (q (q (q (q (q (q (w 0xfac2fe88e71152 0x1c277863d03ba 0xbec36582e8847f 0x1e0443789430f1e) (w 0x21346ad826512ee 0xfac11f88e70cda 0x1c277863d03ba 0xd4453180cf01ae)) (q (w 0x192412f423f84c6 0x98c11f82390c56 0xa09dc13b0dde 0xfc18c813b02aa) (w 0x1cb464f82548277 0x19c14942398dc6 0x25c422384450362 0x1a94038423f883a))) (q (q (w 0x5e2038c33b0712 0x6f43a18b27047a 0x1bbc52b89410ac2 0x5ec14d8b6a82f3) (w 0x1a346a382550986 0xe44371872b0e5a 0x2dcc08f87430e8a 0x2c9c37785230e06)) (q (w 0x8ec1428a4d0c92 0x27141cc81a712a2 0x18f425780d502f2 0x2d6a12fc4ef0006) (w 0x98e12f86ef0ac2 0x8ec0de81a7124d 0x15843a286b30bc6 0xc640bc825f04c6)))) (q (q (q (w 0x13bc31e84af01aa 0x23fc398876e82f3 0x239c42682651a3e 0x1c1f5817906a2) (w 0x18f4257813b0632 0x5ea11dc4ef007e 0x1c0c3248b930bca 0x7fc4038a4d114a)) (q (w 0x2e3419d82e907ea 0x7744e289350592 0x239c45687d9101e 0x32f212fc63d06a2) (w 0x249c11883c5037a 0xb2c1648c9d1392 0x15b4454878f05d2 0x1cfc33e819511ca))) (q (q (w 0x15845b987190db6 0x3240ee86ef0e62 0x33c3bf87d901aa 0x99468f888901ae) (w 0x1c1f588e7109a 0x13bc001863d095e 0x4ac2da8074832b 0x255407785e30bba)) (q (w 0x24e40d3820d037a 0x19242b0823f1392 0x222411d825f032a 0x21341328d1f10c6) (w 0x5e41a888e7101e 0xfac06480d501ae 0x1cc4277863d095e 0x4ec18c80070006))))) (q (q (q (q (w 0x1e1c55e4075807e 0x5e620e8ddd1026 0x298c1cc84ef027a 0x296209ec0031496) (w 0x6d409e8b7302f2 0xe640d389530ac2 0x1d44e38a4b14c6 0xfc00184ef0632)) (q (w 0x2dca03ac13b0dde 0x22ea09ec6490ac2 0x3f407a8595150e 0x21d40118917115a) (w 0x81c0ec81df026a 0x26b41dd82d30bce 0x18f418c899b027a 0x267c4d58ba91352))) (q (q (w 0x13bc09d8075135e 0x1bbc01f843f0e62 0x1d63b28a6c8047 0xb6a011c7830045) (w 0x149c0da84cb0b36 0x21344398945088a 0x18bc20e82e50922 0x7ac4c5813d131e)) (q (w 0xfac18c897d0592 0x25ec377800309de 0x4d43c1898c826b 0x25da011c03f0046) (w 0x214459c8d5b04ca 0x4d61f5863d09de 0xd4431e8b410bf9 0x229c5c986cb05d2)))) (q (q (q (w 0x282c09a880907d6 0xfda09ac1dd14de 0x255c43985c70b5e 0x239c10d86a514fa) (w 0x148c1a8833b00e2 0xb5425f861e80e3 0x9540a1892d0d46 0x5bc34686d5193e)) (q (w 0x1c4593874502ba 0x86c31440718e16 0x177c4968255097e 0x1aac371872b0e5a) (w 0x1d143a1868d0d66 0x1a7a09dc70b164e 0x166c3ac85270832 0x32746ac83930e4a))) (q (q (w 0x19c5c589190556 0x23243e98c810422 0x23dc1328d1f0efe 0x29f43ec884d10e6) (w 0xd4419d88e704fa 0x77431e8a0b14de 0x6f406780d707d6 0x35449e813514a6)) (q (w 0xbdc27780030b9a 0x9541988c9c8287 0x18a40ff821b1716 0x149c12784170efe) (w 0x22842cd87df0e92 0x1b5447285df1152 0x19f434686b30d56 0x1c40a187450276)))))) (q (q (q (q (q (w 0x282c537843f0e16 0x3241f581dd0c7a 0x294c0de80cf01ae 0x173406a893d026a) (w 0x1c630784ef0006 0x6c434f83990eb1 0x23243618a7d0152 0x347c5c98ba51112)) (q (w 0x202413288a51672 0x9f442688f7100e 0xd4419d88e705d2 0x77431e8a0b0e62) (w 0x173406a893d07d6 0xb2430784ef0006 0x20544b2836c8153 0x5bc33e88e51152))) (q (q (w 0xb240548b270e8a 0xfac31e8071139e 0x4d452981bd0192 0xc2e680d5127a) (w 0x26ec222407189de 0x229c3a488510a4e 0x29a420e866b1142 0x4d452981bd00e2)) (q (w 0xfac2e680d5127a 0x294a038c4ef0c7a 0x4d601180a982b6 0x37aa09dc07104f1) (w 0x149c54b856f0b56 0x200440487491672 0x13bc1f283e70146 0x23c2051c5cb0e62)))) (q (q (q (w 0x21bc030878f1c0e 0x13bc051850f05ba 0x128c49640a38006 0xcc54680410416) (w 0x1a1460981f50022 0xdaa008ccf30e56 0x2fe429380ef0b36 0x6c426a4041883a)) (q (w 0x19c24388631112 0x99422384451a3e 0x21dc568884f0a16 0x441f2804110e6) (w 0x107405180c9037a 0xc54315864114d2 0x33cc13e8a7d0dc6 0x13bc0a783890676))) (q (q (w 0x1bdc5058a6f0e62 0x172c0388a5f0d0a 0x265409a813b06a2 0x4601f80231366) (w 0x2c3a020c6411a19 0xb2c30b82dd00ca 0x107445686cb059a 0x29a43158a8b1a4e)) (q (w 0x304c020860507ca 0x1cb41c5825704e2 0xee42778cf30dc6 0x1bdc0018a0b14de) (w 0xd440388a5f0d0a 0x26cc49e80d50276 0xfc01189950022 0x8e31884668023))))) (q (q (q (q (w 0x91a01fc70309a5 0x2f2c44e40718e5a 0x6ac095806f00d6 0x4d645185288147) (w 0x4ee2b081bd0bc5 0xcec3a180710e89 0x50e1a1838a80e3 0x206349808116dd)) (q (w 0xba20adc2c904f5 0x3945d8415d83ae 0x3142bd850482f3 0x65607e8248818b) (w 0x33aa045c4a10115 0x14f464541b18a8a 0x846325857283d7 0x253210dc6f11b15))) (q (q (w 0x1bc4005423b8c62 0x44632581108017 0x44a11fc3d91421 0x18f433541138c6a) (w 0x9261eb8370848f 0x272038c6f700e1 0x3f41ca409d802a 0x6ae0d5829e849f)) (q (w 0xfd212bc63104fd 0xfac6e5425f83ba 0x27623c809c84c7 0xfa132c6310505) (w 0xc94008403f8dde 0x13bc3d8899284f3 0xa0e3428da084ff 0x377c59a820101b1)))) (q (q (q (w 0x1b1c361872516ce 0x9fe103827e81b3 0x1ea149c32d04f1 0x1ee3a187450e5a) (w 0xe346ee429b8676 0xb2e3838cd6853f 0xb365a487dd04bd 0x420bfc5b502fd)) (q (w 0x329452942d3862e 0xb6e001829305ab 0x2240b842dd8616 0x115c6ac814101ca) (w 0x3bc0bf892d0d1a 0x24f41068b270e8a 0xd441af88150416 0xfac4c98d2710de))) (q (q (w 0xb6c0da82dd144a 0xb4c4e782c90006 0x29f427782931366 0x11b452f40898526) (w 0x4416d81b50112 0x129c03f40898526 0x4203fc4ef0352 0x255c53e81a71646)) (q (w 0x22614989b30112 0x3292072c65715a5 0x2220b8c0030526 0xb4e14989cf061a) (w 0xf1c25b82ab17e5 0x60403687590402 0x1ef447c8d0102fa 0x1e1c2ca8831102a))))))) (q (q (q (q (q (q (w 0x14a455886c710f6 0x16bc0cb80fb01fe 0x249449e81e112ae 0x13bc4ca817114a6) (w 0xb4c1cc8a0b14de 0xa4c21f8a7d0006 0x4a036c0890642 0xde20b8c4df09ae)) (q (w 0x138c4b986b70d4a 0x10430181f3081e 0x1a1437d86410bd6 0x21bc68488648557) (w 0x13ac60e891885bb 0xde413742e58996 0x1de43f286bd04fa 0x15ac6ef81d90cfa))) (q (q (w 0x29bc36582cf0bf2 0xb9445286fb1416 0x264c435884f0c7a 0x12541a5426f87d6) (w 0x77c0158dd10bfa 0x1f7c41f877700ca 0x9bc17f402b8c7a 0x106434b869f0516)) (q (w 0xb6c0448b970eb2 0x29bc31e80d911e6 0x1d24101802b1182 0xe6440a82e710ca) (w 0x21ac45282d314fa 0xfac277899310de 0x282c001806d144a 0x255a015c7310526)))) (q (q (q (w 0xac2cd85af1ad2 0x213c31e82e514fa 0xfac277899310d6 0xa4c0368a2505b6) (w 0x1b451282d304fe 0xae0448ac30526 0x143c28685870559 0xf0c43c82dd01ea)) (q (w 0x107431b8207049e 0xaac4ca893d14d2 0xac52f83210162 0x22453784ef0a0e) (w 0x29f400182d30732 0xa4c16d806d144a 0x19666386168057 0x143a036c6571699))) (q (q (w 0x372448c4089855a 0xd7c49e40d98562 0x9be1e181388407 0x532054c2790151) (w 0x1d1463a872d04ea 0x536589838712de 0x2e9443588a51855 0xb3c53882fa84ff)) (q (w 0x1841d9428b8d96 0x3ec09a8d0085a7 0x18dc61041358b5e 0xf6c4db42e7840e) (w 0x26ac06a893685f7 0x267406a89288663 0xd564928a248677 0x2a401580c90299))))) (q (q (q (q (w 0x4e413f414d8022 0x24f45058a6f0832 0x4418689cf05a6 0x265431e84ef0192) (w 0x172c5568a5f07d6 0x9e4015814d0152 0x9fc6be8b9684ff 0x1744426887305ca)) (q (w 0x2ab41f589950c7a 0x2a40da8a5f0b96 0x9e401580c90022 0x214c0d08de284ff) (w 0x177c6ac82e51232 0x105c03385a88343 0xae414a86291232 0x1cfc35e86db0dc6))) (q (q (w 0x2a40bf85d50d16 0xb963528279132a 0xb946ac8c230341 0xfac4ca863d127a) (w 0xe6452f85cb155a 0x2a40da830d139e 0x29f400186fb029a 0x4413f837906a2)) (q (w 0x12242fe41a184f2 0x14942238445044a 0x213c4528b670602 0xa2c437886b102a) (w 0x169c09c807d10b2 0xde413e81a10b56 0xc1cc8a6f04fe 0xb4c3bf877914fa)))) (q (q (q (w 0xfac008830d139e 0x2a42e58aad0c7a 0x34c2778a5f132a 0xac0a6893d019a) (w 0x98a09cc2791416 0xb4c09c8a6904de 0x13bc18689cf0732 0x24f40088a0b14de)) (q (w 0x265431e8a7d0006 0x2a42e58aad07d6 0x9e452f802b029a 0x68618689ce8273) (w 0x65c1cf815301f6 0x4e40a9c9570b5e 0x297c05485cb155a 0xc0a6893d0022))) (q (q (w 0xf1a09cc27914fa 0x1de441887e506c6 0x14a4102820110f6 0x3fc07d8135059e) (w 0x65c1cf830d139e 0x78406c89570b5e 0x29bc05485cb09de 0x34c00889951416)) (q (w 0xac0a6893d019a 0x4e413c8a7d0006 0x9fe0da846484df 0x2a409c826f02a6) (w 0x53449e801114be 0x4e613c8a7d0006 0x1eec414815102f9 0x5360cb88130f16)))))) (q (q (q (q (q (w 0x60429780910491 0x71c3db87491232 0xd8c1e387fb1052 0x80416787790fca) (w 0x34044b28205040e 0x29bc0cb80d9029a 0x16bc51289951416 0x177a048c3a901f6)) (q (w 0x316206cc1af02fe 0x21ec43b881509ea 0x2a042d3807c829b 0xf0c12782dd029a) (w 0xc344e78399040e 0x24f431b841d14fa 0x4415580b114d2 0x29bc01584ef0a0e))) (q (q (w 0x10fc09c89951416 0x2a42e581e10006 0x2440d0407d84f2 0x2c449e85cb155a) (w 0x81c09a409194fa 0xaac534830d139e 0x33453e8091087e 0x141c058893d01a6)) (q (w 0x2654054802b09de 0x9e403e89570272 0xc84008c0030022 0x3541aa893c80fb) (w 0x246149802b05b6 0x5fc534868b077d 0x47c52f84570c5e 0x255c0de827f08da)))) (q (q (q (w 0x29bc01480c9034e 0x2c8c16d80d5127a 0x244149802b0022 0xa4c4d9829314fa) (w 0x694001401180fa 0x23ac4c240298022 0x262c31a8a4c8057 0xac31c898c80fb)) (q (w 0x18d4536402b91d6 0x1d8c2d140919332 0x2a600880030002 0x18fc51484550349) (w 0x18ac07980031332 0x1a142f580110002 0xc18687630dee 0x103a066c0110152))) (q (q (w 0x1aec069c44d092e 0x5ec30f821d173a 0x1b6c39682550d4a 0xcbc63882f3181a) (w 0x104301803b019a 0x18ac38785070bd6 0x4400080030772 0x2a605486850dee)) (q (w 0x2a400187630121 0x1772054c0110002 0x9c418a40cd8b6a 0xbea079c5eb0082) (w 0x157c2ed4139924a 0x13a409c807f0b36 0x4405480011402 0x18b4536407f8052))))) (q (q (q (q (w 0x2b94526413994c6 0xc3b1807e82a3 0x1d8c014407f8022 0xefa014c0110006) (w 0xee401480f90d0a 0x54e03f80a90006 0x115415a807101f1 0x18cc00183b91452)) (q (w 0x1fc0a9802914da 0x1d8c00880010152 0x952001c0110006 0xa637d8379186e) (w 0xe00183210151 0x1c637186d50e85 0x15a203fcac11435 0x2a60ee8b1f150e))) (q (q (w 0x28b207ccb1f19cd 0x2c6201fca37007e 0xfa071c0e309fe 0x1c0c57c864f0aae) (w 0x5f601b851882a7 0xe0c14d82b707a1 0x64425d80ae834b 0x101430540998132)) (q (w 0x952057c6f90d22 0x312449641e1852e 0x1fa210ec6e50e56 0x1042124c35706ca) (w 0xdd415e424f892e 0x1c0c327855684df 0xa2e158823084f3 0x101400b801907b9)))) (q (q (q (w 0xf8428f42938816 0x5c009839b0032 0x11241f48426852f 0x75c00242d38896) (w 0xbdc00382c903ba 0xa6c1d881a4800b 0x1dcc3d180da834b 0x13dc23a40db9532)) (q (w 0xe9c1008b8685b7 0xbce07e8c3e85cb 0x280a03cc4e300f1 0x4c00c83e107ba) (w 0x8f442a84e3002e 0xd562aa87fb0bc6 0x19f40ee8be31bb5 0xd8e679873f1496))) (q (q (w 0x1be40548bc911cd 0x1cb4346820e86d7 0x1dfa107c7430e8a 0x280a1b6c0cb01a2) (w 0x200c17843718822 0xe260a08c3486f7 0x5ba124c36d0491 0x24c410581d10712)) (q (w 0xd4451980c90492 0xdb637b80408417 0xd4460a823d1869 0xe46377813c8713) (w 0x2a521c9c2c91bb5 0x13f428d43959bb2 0x1a21d3c1210737 0x1be434283d50702)))))))) (q (q (q (q (q (w 0x20546ee43b18cae 0xeee06884f88767 0x13d46ba80d104bd 0x203c4088b1f0fba) (w 0x48428d43bf8592 0x13b45e3861a878b 0x2a5440987870a52 0xec452f43d781f6)) (q (w 0x24f21ecc3bf144a 0xec466d8a5f077e 0x1e2409a8a2509da 0xb7c4ca82071bba) (w 0x255c19380fb0752 0x4d65348a7d0b42 0xb7c3c483d90605 0xec64ca82070592))) (q (q (w 0x6440c585790295 0x146c07083dd0136 0x170204dc51719ca 0x36140c7818b098e) (w 0xec4077809b09fa 0x24f415281b3064e 0xe0c1c0837506e6 0x16842e586f90a46)) (q (w 0x6cc107414b94fa 0x1be409a814b031f 0x32dc264413594d2 0x3374353809f085e) (w 0x145c672892d07ba 0x1d0c57b86e50e56 0x7446c080e30536 0xc4c4e7409f8df2)))) (q (q (q (w 0xf5a09ac13501c7 0xd442d086f90752 0x52e53e895701c6 0x59465b84fd0135) (w 0x1a943258db50d7e 0x1a1432080f282cb 0x10642c182d281e7 0x2fc22485d307de)) (q (w 0xb4e31e806709a2 0x3bc04d8d850315 0x26e15081ff0606 0x68e48c81a305a5) (w 0x224c16d809b012e 0x20243c58749109e 0x297c6ed8801100e 0xb240b28a2501e6))) (q (q (w 0x26540d98313139e 0x1a940a582a5064e 0xdd41b9893d057a 0x1be41a883830702) (w 0x16845378a0b05be 0x344130409b94fa 0x1a7c46087770f3e 0x11436287590522)) (q (w 0x60429685290962 0x2c7c3dd878711f6 0x204c40a812f0262 0x3ec54a8d57101e) (w 0x38c022c2c90752 0x24f40cc8327132a 0x170c4ab809f025f 0x29bc50585cb0a46))))) (q (q (q (q (w 0x26c3078a7d0b42 0x1be409a809b031e 0x14a448282ea8137 0x18fc278409f9522) (w 0x146c06480a8826b 0x1d0c57b86e513fe 0x4d438888d90df2 0x298c3428520826b)) (q (w 0xb246918ddb0192 0x238c3c7831313a6 0xc9c4cc80910e22 0x1ffa0a5c76106a2) (w 0x1e3c17481658592 0x1c444ff88e303ba 0xd440a585b101e6 0x266416f85cb0df2))) (q (q (w 0x4d20a5c761064e 0x52c19389990b96 0x27a204dc09b0ec2 0x4d65f78a7d0eca) (w 0x34144e7409b8136 0x1a0c19f88c88297 0xa3c2e7859f088a 0x2946ee89b114ea)) (q (w 0x28a44e9841d040e 0x1d2450985590626 0x20543ef88511692 0x1c4447188d711c2) (w 0x29b419389990122 0x376a0c0c7610136 0xd4407989ff02ca 0x266416f85cb0df2)))) (q (w 0x2f2447241658ec2 0x19f44ff86e501f2 0x5943a28af70e86 0x238c46c878f150e) (w 0x1564514863f1a82 0x1d844cc85cb0df2 0x3e619381810136 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,421967749017621098016838501415330152333316),(3,1491011),(4,138546921807969),(5,1121531562515243209),(6,1805979735667294212),(8,139096274690133),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155915292),(17,314467903544966805623409025044),(20,139100369043628),(21,1026930677478531177),(24,972894627433619589),(28,604184865318429938479321612437),(31,76473081441260979087999060),(32,1099008066954502308),(34,1416241616779832755577963358750483729814380573),(35,12101532538946816909380),(36,9335174033409303806120),(39,75264155684704446714396840),(41,1035941177416278159),(42,74357498236005667501695111),(43,9076798002144061571207),(45,68010047270111171421732997),(50,11474343244840013709350),(52,626471413061307075289234636968),(54,1139541562978074825),(56,16980402364),(58,126450683093057),(60,8302016732800856014902),(61,139104597016750),(62,8486511172590022500448),(63,75264709114047156185727048),(64,1139538264443338925),(65,62871706577752443885592712),(68,56494339979131811446129347815173931014),(69,130302598054029),(70,389300641935207681905832873525591345864708),(71,981897982156111924),(72,1035920281728655465),(73,14905446628856175190060),(74,981897982156013608),(76,512564606734553706001419346056),(77,76473708648580479248425013),(78,8191286701821508419719),(79,56830744406143107305389453304612167702),(80,1117003218305491064),(81,4381520469960350863972083021545598),(82,108202919607636518030991401),(83,462804624196584106184806590227570263031828),(84,126039851215756278637076500),(87,9335083949870810767524),(88,139103590326429),(89,1135026966690889852),(90,9298172442926567202940),(91,10404368998033204142103),(92,98967322140813),(93,1139538264443166921),(95,99135754568056224505733137),(97,41875671944170399535920279178701938843),(98,117661972979867),(102,1013430327178428575),(105,954878033323925636),(108,74961702787801061480702072),(109,3099179116718851145732),(110,1116979029250982008),(113,136352394838070),(114,9335151505515361149124),(115,13134568225872583925796),(121,76473561142190686250369192),(124,626472621138400762763103887413),(127,4685864854622742921247),(129,87421308928126),(131,37782068178780599597047837),(135,981897982156251301),(136,1108012517094449353),(137,89464975227449398050234376),(138,963870386419851397),(151,22655427612897954324540586402260243747548130877471),(153,1139544861982810300),(154,16644571233),(155,9335097462319832473769),(156,1035953267077488745),(157,136904298856605),(158,136905574113505),(161,7084410015749225414812),(163,1062977069368484009),(165,5030488228151489184663239636885535),(166,103669226418631032005124134),(168,8486529217774857560160),(169,76473745609616025551896660),(170,98962556592180),(171,1013429776953188478),(172,1035947774888738918),(173,11363577191111229612061),(174,11363464594523139973161),(175,123157449801792),(176,8302039248048467902494),(177,14905446628856040955950),(180,139102651064501),(184,1013429776953188485),(185,136902083084342),(188,846764701413154949),(189,9076843046387410395302),(190,972894630655074437),(191,9150598493085333971064),(194,8227964015537009361036),(195,123709488226505),(198,42041926865600493570734111649892368504),(202,26297162171439285639913479),(207,127008023060627),(208,136351589531702),(209,2157999182933019510717463947025179198201077923888201179154),(210,9335151485719722320029),(211,4685864854622742945823),(212,123708548628649),(213,8191070527389791600788),(216,1040455223679312073),(226,8560262142083443769513),(229,1013428677374386321),(230,534854480019712092008292262036),(231,1139534415213011092),(232,139101979811997),(233,16710631478),(240,105015844151468),(242,136903627808925),(243,119311306784854),(244,131407143190700),(245,1139534415213011077),(251,125357010518181),(252,864790642781265974),(257,9150287688076867641397),(261,23112503762721255109132544204644845269085434585094),(262,11437553318590417379350),(263,9335151485721601376415),(264,127007486189734),(267,1008905281101307956),(268,8560329705974398263431),(269,136904701681880),(270,626473529124141192270933729400),(273,13134550211474074664996),(275,1062963875161702575),(276,1099008066954502340),(284,76473819464163364680687788),(285,13134545706772720951337),(286,123709555335328),(287,32039670540121858879045636),(288,12483698857),(289,123709958062225),(290,123705863176220),(291,107598198429891477224464425),(292,262463237855265752723526688774),(295,1026935627428962436),(297,257522055762161382530610438152),(298,12483674284),(299,32644797613767974375989252),(300,105561573007481),(303,7261835529744121302002566739337220),(305,31133566511758590756855849),(306,93997782959226897801060393),(307,626467483794048822777889587368),(308,11342430272),(311,139101174472881),(316,1121530463137734857),(317,11363577191111095369757),(319,1117016417142825080),(321,76473782561668017872978101),(322,257522661737839316826474324009),(323,11342430262),(324,11363649248705133297709),(325,89464347867006408698503176),(326,123705862881296),(329,1031444175731146949),(331,604183655986723404135114801300),(333,139104596902045),(334,609136625549358428175966994566),(335,11437841569857290018857),(338,106115691282591),(339,14610298719827592028177),(341,76473081517835373067698357),(342,262470492295739760873408970758),(345,702630817612669013),(350,12953534641),(355,1139530566318129278),(357,1121530462131003575),(358,8621046651157975999391358970568708),(362,136354475212865),(363,1135017065783959624),(365,1540282755446136851),(366,103064763508823717417771046),(370,11437553313092724973609),(371,255041945254959779763485745174),(375,619028357324096065914090545309),(377,11437373169107428777991),(380,626467786025566774630070681732),(381,810733703290069013),(387,128150822743997068924469279),(389,15101141151),(391,218259904036963),(394,604186074354943536044875022504),(401,1062977069301235887),(408,8412526031313100775445),(409,9298230997419579277484),(410,12953042996),(411,2150145887743171664255145149112326),(412,12147736630),(413,7084360458005006254101),(414,7221305374369186113958928139608086),(416,126035017979635242799349786),(420,139103590449321),(421,1639378441399271468),(422,1044962121036144816),(423,314467903544966811121101479977),(426,139103322153120),(429,106115557081245),(433,484613270905322764729207151215306231685161),(437,8458391266765672964624954918608937),(438,1139540463600836772),(439,8523409190730717511876),(440,626466576620073274987484086404),(441,139101174472878),(444,139100905971886),(445,1337602078234935316),(447,89767428043307229095829545),(452,626465669999509052205881262141),(456,139104932913377),(457,11363649245956488470569),(458,2048738790276218430029222100934687),(461,1098998720098902164),(462,136352394838068),(467,1098998720098902177),(469,8043748802220925706372),(470,16711139392),(471,1031448024156020871),(473,15975344272682642743337),(474,1116998269227999352),(475,68623971405938606922119857149657391145),(477,11363649242107862032389),(479,93997782959210404992327709),(480,8456241204),(481,38387232159450403762200638),(482,1098997070630109345),(485,9150634525732254580777),(489,2924853),(490,1139536613296578748),(493,702630816807034901),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(518,1026937276964864197),(519,954875284611965060),(520,1026932878649892996),(521,1026937276696404100),(522,586853704731496090487578239174),(530,16710631476),(532,12027736550504854511622),(538,127008694149255),(541,963883583378350214),(542,1035941177416278150),(544,28412966877254317213392927),(545,1135043454063018049),(551,609136020754362200886062203080),(554,1139536614907257008),(558,125909182521477),(559,136347831435329),(560,125908377215157),(561,9150598490336890830968),(562,9150598489234090483832),(564,1062977069167222960),(565,1121520017173192864),(568,112709740839044),(571,113809252466820),(573,959376132037197956),(574,120406322233476),(575,38387195256937462955900969),(576,100063947268150),(578,11806776430441095626784),(581,11474257655553352679453),(583,11437373174605322559519),(585,138546787393601),(596,76472823101268406066479176),(597,13208337187768711651407),(598,257522056684620191652565516308),(602,981897982156275784),(606,1062977070844739758),(622,1040449725315408017),(633,886396201694690895436865437737),(634,3481959),(641,125908511531209),(644,1697890048424574996),(648,15827720793143261036564),(652,118761551593620),(656,1139540462594072724),(665,999917878962077846),(668,1013428127551529110),(683,9187586568371679437001),(690,8412724196295184293984),(696,16710983744),(698,1387177408666705956),(702,1139538264443338916),(706,119688268305299409180672066),(716,76473265998790206305050800),(718,15101141185),(721,1026913082473914473),(726,8523409182482702393513),(739,1071984270166769830),(747,74357239909522245437104278),(752,1139536612759666865),(756,1121518367436087446),(759,76471642451064060195110953),(760,139104597410011),(761,16980418747),(765,1139529467276435661),(771,1062977070777794724),(774,11400551742402673942569),(777,108202919607636519910301769),(781,26296424243129542303277076),(785,13208364209366676987945),(808,20737630312),(819,4464580473187864035364),(820,9076798003793396162710),(829,119989097627488584571437060),(831,16979435581),(833,1648386740299874350),(847,1648378493358686254),(848,954875284611965093),(852,131407076245678),(883,16980476083),(886,125908377215123),(916,138551351042169),(919,1031448024021803144),(930,16980476092),(932,3383639),(953,1751936540138848260),(954,8781695141207319584934),(956,1787965337157812228),(957,886396201694677381888801579044),(958,126033025614159698469126149),(959,1823994134176776196),(961,1139547610291798184),(963,3514711),(965,3383607),(967,3547445),(968,9187541525778134745284),(978,1139538264174731440),(979,26296534901074886576562205),(985,9335174021313602404500),(989,3514655),(1005,10957658747848140128288),(1006,3481897),(1007,3547433),(1010,1783483730447679532),(1011,124826092160020613624643610),(1012,1819512527466643500),(1021,15101141152),(1023,12953042998),(1026,160950945671151468505186172948),(1029,589428548463732511108972005697780283940902),(1034,3547447),(1035,123158255108150),(1036,75264118746180302954217619),(1039,307041168638452088749129302044),(1040,1135006070667681844),(1046,2941249),(1048,3547457),(1055,3219821),(1057,123708548038686),(1063,3481929),(1064,3514697),(1066,1139531116745236680),(1068,14610298737421724516418),(1076,9002984002601856114889),(1078,128150748948012475185659933),(1082,13208332683068834390054),(1087,1040449725517078678),(1095,1026900988382969956),(1097,3514721),(1098,900800198816596040),(1099,954843394345042004),(1100,864771401797632064),(1101,1134987379439861884),(1102,80273342496894),(1103,963850593599782998),(1106,3481957),(1109,31133566412661804285370376),(1112,1013428677844263072),(1116,819735405523927094),(1122,1035908187637710950),(1125,1008886589873487968),(1126,1860053722890649650),(1128,981897982155816976),(1133,3088705),(1134,123709554950239),(1138,107598382910851808959569961),(1139,126034354072493372836585513),(1140,1134992872366907445),(1142,51177427936563469212387987540404125700),(1143,3416445),(1145,3383679),(1146,8449581680390435315848),(1170,15101141149),(1173,70126147096801536703266948),(1174,1117012568181407864),(1181,1139548161256030396),(1185,123314344747336099095494722),(1199,1035937876733272169),(1202,11437373174605322534943),(1204,76469022657601429519638569),(1205,36573843348953219870400532),(1206,1002839641639843438053548269609),(1210,15237433991081509568534),(1212,257522057164172478927826354196),(1246,11437553330685045284895),(1258,1139538264443338948),(1259,107598235323379625314820132),(1267,810742502202318997),(1271,7932955736241568268438),(1272,886458763938104537795170590758),(1274,8486403092793753395252),(1276,1026930674659663941),(1278,100059920719903),(1279,125359358943332),(1280,1026930674659958889),(1281,1139529467276443844),(1282,16912425025),(1283,96716463925156081215733777),(1284,1026940575633997924),(1286,1116972980930379896),(1290,136347831435361),(1297,881516070503235680685217357860),(1306,119989023840511190087385094),(1313,981902380337037398),(1320,1139534415213011140),(1331,12544348975607361216585),(1338,124825428261900238379884582),(1344,12618036868861838114889),(1346,1540282755446382614),(1347,3416421),(1350,65892360838755939798630540),(1351,123709555318944),(1352,1540282755446104086),(1353,1396149973036736534),(1354,11437373172956055117855),(1356,67),(1358,8053588008),(1360,134702322122872),(1361,139104798802156),(1364,119305065365576),(1367,123709354033333),(1371,106113677393950),(1372,123709958062281),(1375,1139547611433074904),(1376,1121531562716569813),(1378,1121530463137759433),(1379,119303454769224),(1381,2548021),(1382,2287643992259098345492),(1384,3416405),(1386,73753182891143743537709225),(1387,4295409704),(1388,11400380605617169367072),(1389,8523368657784919367830),(1392,8053489704),(1393,16980025517),(1398,972894631259349140),(1399,8191070527389791600782),(1400,123709555335361),(1401,1387138925356941332),(1402,136905640345652),(1403,16980418748),(1404,139104663568468),(1405,139104663273524),(1406,99515802566740),(1407,81922072674356),(1408,262470492037476332793191841836),(1410,968384434159108228),(1411,139104999710901),(1412,123709958037705),(1413,9076901584935490994326),(1414,1098997070764351636),(1418,9261373529272213880982),(1419,7969709598504874213511),(1420,1139529467276443796),(1422,8523368650087532626056),(1423,3416373),(1425,11342381110),(1426,16980271292),(1427,16980222140),(1430,25692699239112873404039188),(1432,119305065381960),(1434,257522057164249056065618214932),(1435,7261949420530040974526888299388969),(1436,3514709),(1437,810736450055700532),(1438,88521222914112),(1441,123709958062239),(1442,8302007697010540576904),(1443,8302007728899599098006),(1444,3383655),(1445,2941285),(1446,1139541563179573456),(1447,13171443699621292458022),(1448,1139534415481462938),(1449,1531270607113969684),(1450,131407076188334),(1451,123709488234689),(1454,1391646373409366038),(1456,136903425425460),(1457,16710549556),(1458,136903425425462),(1459,11437553318590417354790),(1460,1008928926440472731),(1462,11474298200046573240342),(1464,1387154318989631508),(1466,118207634505854),(1470,1387141674270367780),(1474,9224371956382669463709),(1475,1396149973036736550),(1477,89464348029142593159110694),(1478,11437553318590417379366),(1479,138551418126390),(1480,12544222866021097578525),(1481,107598124629397786098835497),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,136904768676053),(1485,1400671166997774358),(1486,100067437764742),(1487,28412966863738020437475350),(1488,9002984003701568995476),(1489,136903627808937),(1490,12544240884268099321929),(1491,13909259409475521249300),(1497,972894631594852533),(1498,864783495955488808),(1499,26297162157928486757777430),(1500,1135012667737473121),(1503,136901345394752),(1504,116554742792257),(1506,1396146124611698710),(1511,1121524414547656776),(1512,1121531563521933527),(1515,136905708339413),(1516,1396198901304148006),(1517,11437274089915827929119),(1519,7084252354570109820981),(1520,1013428677173125280),(1522,1139531116677685405),(1524,130857454641328),(1526,124825649627337670324174870),(1528,12544348966810663952413),(1530,8302003217603390636168),(1531,105565935476894),(1533,74357239914028594649227462),(1534,9076811514592278274246),(1536,1013430327178879136),(1537,13208337187767704928294),(1540,1035937873579024425),(1541,1139548161053663293),(1542,139105000005820),(1544,9076843046387410083975),(1545,1139540463466348708),(1546,9335065929974206136480),(1547,41211057931422660685249863994376003623),(1548,8302021240249378193558),(1549,8338896686504523645000),(1550,99135754491495030840434705),(1551,100063947726902),(1556,9076870068535266418886),(1558,1396163716931960851),(1562,981901280825409620),(1564,108202698242201285109932073),(1565,9150589481488032718968),(1566,981897982156210240),(1568,119860593524862),(1570,8449581680390569533588),(1571,1026932878649893001),(1574,32038895664264827462058000),(1576,8523395679932775022793),(1577,1639378441399271473),(1582,11437229051170506792998),(1583,16912425057),(1584,13208337187768711176199),(1587,4464580495730872451108),(1588,123153691910240),(1591,13134568226422474448964),(1593,13134550210374026240036),(1597,8781695141208057897161),(1598,1098996520874180756),(1599,3456759802610970310560007358970267057571020804),(1601,1135030259923492960),(1602,10920940888539839766533),(1603,123709957972128),(1604,1040449725718405270),(1607,9076798001593969721415),(1617,1531274456948449348),(1618,136347495702593),(1619,139104597270716),(1620,16980082861),(1622,13208332683068297371689),(1623,1040453574143418569),(1625,70126220906306276918108296),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,1135043454063018081),(1631,125351037247553),(1632,100062068219958),(1633,105561505669184),(1635,2941239),(1637,1121530462063993028),(1638,589329584920792349826102902918),(1639,8560262142083443769477),(1640,574473094970082798742581878982),(1641,65289669010057028514799751),(1642,1396198901773951014),(1644,107599010100150317097787465),(1645,1139529467276443805),(1646,1067478469435760772),(1648,11437445232199360462895),(1649,11437445226701466550279),(1650,1098997070630109317),(1652,9150566960191495512184),(1654,8302034751047723458720),(1656,1139534415078588564),(1657,16980590821),(1658,16980418779),(1660,99135754586077220420763656),(1661,1108009217821393055),(1662,950370032092782724),(1663,4990042280206309504225034221305990),(1669,9003056068993060610221),(1671,9076770979996407218326),(1672,130857722839121),(1673,37480722203628425615786021),(1674,124808865546388),(1679,15089819494550180372486),(1681,1387141674270367764),(1682,1121515068766961797),(1685,8412679160296561352741),(1686,123709958062273),(1687,139102651064477),(1690,70126220946839223790018693),(1693,103374594981762692249214998),(1694,1535760461839351828),(1696,206716306792489),(1697,1139548161054351517),(1699,1008926177124515936),(1700,1130525566757953671),(1701,20871848040),(1703,123709958054089),(1704,67103352950442793689596052),(1707,232751467765222564116929134614),(1710,113945317250806005604073494),(1714,1013428677843878047),(1717,9076770979996205891767),(1720,118209647952019),(1721,8523368657784919343254),(1722,11363649242107862130708),(1724,1067452079008948356),(1725,11363649243207575085076),(1728,139104060186781),(1729,9076770979996205965462),(1731,139105000169660),(1732,136905574113496),(1734,1130537661184376980),(1735,73753182904656193364926645),(1736,136903627808916),(1737,1121531563521908952),(1738,1121518367436087431),(1739,206716307021865),(1740,1139547610493419735),(1741,107598235323386772274618404),(1743,1121530463204942039),(1745,1139541011276013700),(1748,123709353959584),(1749,864795044384989340),(1753,13135149190774271000612),(1754,14295834757),(1756,15101141137),(1758,574474002033395896488501248134),(1760,1035941177416278183),(1763,123709554950289),(1764,15101264017),(1766,12544348973408069525524),(1767,206716307038249),(1769,36573843357957120254713887),(1770,89464348029142593159110664),(1773,11363649245956354228265),(1774,11437445230550093045801),(1778,17613609726801645310645872814238875652),(1801,1134999473597915176),(1808,119688342168844044039979074),(1811,98964167204916),(1812,139103590424733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724366 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc55483130295 0x255c19385a1132a 0x282c1c1812e8297 0x112097c5a114de) (w 0x3372022c5a10332 0x2bdc28f8175006a 0x24f46c080e90376 0x1e1c29484ed008a)) (q (w 0xea407d8a951026 0x16845378a0b0df2 0x52c097855901c6 0x29f41dc8a9d12ae) (w 0x2fc04c8918808b 0x1cac28f83e50526 0x376c52f8cf30dca 0x81c53a88011096))) (q (q (w 0x38e16486f90c6e 0x2640c58b690321 0x224c16d81a3012e 0x201c4048749109e) (w 0x3cc52f8ddb1002 0x4a409280e314d2 0x24f415282bd023e 0xe0c1c0837506e6)) (q (w 0x172c37c852306a2 0x29f42d08a6f1416 0x26540018aa90366 0x273c16482df064e) (w 0x6cc10780450626 0x26c07c80450df2 0x3ec5cd8964808b 0x11409a40978592)))) (q (q (q (w 0x20543a48d3a808b 0x26638888e311ae 0xcd204dcd5d0e21 0x38e09a8761008a) (w 0x26cc07cc31d0269 0x1af2022c04501c6 0x249a071c68d04da 0x145a097c9b906be)) (q (w 0x1be439f8d2519ba 0x1e3c6428d748297 0x95c07388a90fbe 0x81c164863103ba) (w 0x606330855682cb 0x1f9462680630ef1 0xbcc172825d0746 0x5945c3822d185a))) (q (q (w 0xdfc23f8631077e 0xbdc00382c9040e 0x6b40d2406383ba 0x63e19580448317) (w 0x376a0cccbb51331 0x68e16481651816 0x696531876513c1 0x26e212ec07513c5)) (q (w 0xef46ed42619982 0xb2440a878f1bba 0x25b46298b8a851f 0x1a0c46088c7107e) (w 0x188c656877b091a 0xa3c45488b50476 0x77410382c913da 0x1482148c1650c62))))) (q (q (q (q (w 0x1d94031892901d2 0x594336867d0522 0x156c18c82610e62 0x12438c4261808a) (w 0x9840d282918caa 0x1be42ad8d8904ba 0x6960c78199008a 0x6940aac1551339)) (q (w 0x1be46a1418f831e 0x1b7c38a814a834b 0xcb40c7414b8db6 0x1cac149418f808a) (w 0x19212eccf30692 0x1965db83030d92 0x1160228325031d 0x31020c7c55514ad))) (q (q (w 0x36a411e84e310aa 0x63c52b81c90bc6 0x9860e48354831f 0xd8a0c7c045031d) (w 0x1e3c37c836b0dca 0xa8646c8a8711c6 0x19f428f83e511c9 0xd443a187450dca)) (q (w 0x2a406482a105a7 0x1c4437c88d9150e 0xb2440b42a1808a 0xbcc124430385d2) (w 0xc0c16482e515e6 0x293c4fd88150f1e 0x292c2b282a0866b 0x1144d48a531316)))) (q (q (q (w 0x1b2c6d9873e8543 0x1be41b58ddb0dca 0x32416981dd150e 0x2a654386f90152) (w 0x2a2150c2610541 0xb4e47188d90f1e 0x1c4219fc3d305e1 0x344422242d385a6)) (q (w 0x182c6a383e50d4e 0x214418181d5015e 0x1c4447188e10f1e 0x1cac32b8a1b083a) (w 0x1a1467980690dc6 0xf341c083511352 0x3cc03e8a4d06e6 0xa7c52640698df2))) (q (q (w 0x75455b804107a2 0xc4c4e28335137a 0x18fc38888e3102a 0x1be403484a90bc2) (w 0x360449a898b0bda 0x1a64d48a530d0a 0x147a057c4c50d79 0x89a14fc60b13ce)) (q (w 0x136c1ba8373057a 0x1b94395829f0526 0x1d1439f83810dc6 0x63c150868500d2) (w 0x199a034c0450df2 0x352c5c3418f8592 0xa7e3b18a56844f 0x11452982a193be)))))) (q (q (q (q (q (w 0x48458c430380d2 0x298a19ac55506aa 0xd8e2d1899905a6 0x25fc4f085ef05a5) (w 0x1a41b1876305a7 0xec6713899c86d7 0xcd21b5c06906d6 0x2a21dec30309fa)) (q (w 0xe7c50340a9963e 0x71c0c989571232 0xf362aa835504fe 0x26541a880a91056) (w 0xf5e4f483d39366 0x116c14a80ab0589 0x36a4108842d069a 0x18c45128a690aa2))) (q (q (w 0x136c1eb862b0c7a 0x1a2c34683bd125a 0x2ae4ca830300d2 0x29f44f483d314bd) (w 0x1544088821c8423 0x18f43188a2514d2 0x1cfc36d86e30422 0x265452f8a7d0156)) (q (w 0xc0c03486f906d6 0x8461b189b68157 0x8443b182d31339 0x336c10183cc8423) (w 0x80e4ca882b0aaa 0x18f4534818d1449 0x2a1c05480e70c56 0x27a453e81dd0406)))) (q (q (q (w 0x8444ca89b314be 0x1d0c33e868b0dca 0x1a437c80ab0e8a 0x1b9419a40698606) (w 0x1a6181806919e6 0x57a055c20710e9 0x1145298a570ec6 0xea404c40e780d2)) (q (w 0x83a04cc5af01f6 0xc74034415f836e 0x22a43c5833c831b 0xe5c1e388311052) (w 0x24744ad82b101f6 0x19f44f68a630b46 0x71c0da83e506a2 0x146467885210326))) (q (q (w 0x2664076855506aa 0x6d404c894a8407 0x25fc4f0863b06aa 0x39c03482030ec6) (w 0x7e419c4203831a 0x7e60c680690406 0x3ec18281ff182d 0x1e2c2ed84bf0342)) (q (w 0x24b441484db0d4e 0x1a2c53e839f079a 0x1b7c37484fd06a2 0x2abc678852112ae) (w 0x2654076855504fe 0x7e44f48ae30052 0x63603480e7031a 0x63467986e5155d))))) (q (q (q (q (w 0x1ea034c06901ce 0xc9c034407b86e6 0x11452982a101cf 0x9041918254831b) (w 0x1a14371872d026e 0xc8c1b941378cb2 0x1a2c14b41a18582 0x7e642a86f90a42)) (q (w 0x2c7c46c8a010e21 0xd440fc80c91a46 0x80e2aa8855058e 0x105c4f6809712b5) (w 0x2c242cd830b0352 0x176a04bc9b70406 0x8462e4820389c6 0x7e204bc097050d))) (q (q (w 0x2aba10ec55501da 0x19943d28c4109fa 0x2b8c01482b5043a 0x84461e4097812e) (w 0x15541aa81b510aa 0xe9c2e442118a46 0x36a45848551036a 0x1be42918211043b)) (q (w 0xa1a04bc0970ec6 0x1e3c3a4809f01f6 0xd7c38888e311ae 0x27b450089b70b36) (w 0x6f42ed895b1282 0x1be42aa8355036a 0x6a204fc32109b6 0x27c0d4cb09097e)))) (q (q (q (w 0x1be46728370813f 0x252c04c8ad68423 0x18e41108355036a 0x1d8c04f89e113b2) (w 0x25c0d48097013e 0x1724101892c812f 0x148c2aa827f10aa 0x39c034818d012e)) (q (w 0x63437c8523043a 0xa8c3d38b22813f 0x2db4106421d8d7e 0x1074591824181f6) (w 0x13b410e864d14d2 0xd540de8211127a 0x26cc51289e90aaa 0x166c2dd84c512ae))) (q (q (w 0x87653e84db08de 0x136c10e85550bb5 0x6340738097013e 0x6a4034832100d2) (w 0x25e0c68069013e 0x25c679813704b9 0x194c0e2406980d2 0x2a043648612812f)) (q (w 0x39e2aa8af0813f 0x2aa09bc32b00d1 0x29340c6c28f116a 0x156c1928d891352) (w 0x1144c580690df2 0xcb402289df1496 0x11450d8069026e 0x6a618c89c4826f))))))) (q (q (q (q (q (q (w 0x4de0228069026e 0x2bdc3c186e31b1d 0x71632a868519e6 0xcb403481370df2) (w 0x2b2c5c6413780d2 0x1b6c4ef8a570346 0x26a410381810656 0xc64192898b138a)) (q (w 0x293452586f9065a 0x1a4387813702a6 0x1e42022c0450006 0x196c2ab86dd0d0a) (w 0x1be409b804507fe 0x22b4055404580d2 0xcac4ce89d90152 0x278a09bc70f153a))) (q (q (w 0xc9409b415384c2 0x154c37c8d8902a6 0x4de034804503a6 0x95c4cc82411289) (w 0x2ac27a830682a7 0x25ec4a389b7040e 0x268a0a9c41d02a6 0x54e0a9898502ca)) (q (w 0x24e410ec2b10f4d 0x263c4d68955122a 0x176c00e859b02a6 0x13b426d867d19ba) (w 0x1ecc0fc85210a32 0x6d40e381bd0242 0x1be42a98d8906aa 0xac441583c6803b)))) (q (q (q (w 0x242c05489fd02a7 0x6f44be812f1292 0xc640c981b5038e 0x745b183b906aa) (w 0xc9409b8069008a 0x87449b401d80d2 0x6f44e389531226 0xd5418c81b5038e)) (q (w 0xc944d5826113c2 0x1a4022801d131a 0x1be40a587190cc6 0x7603480450aa6) (w 0x195467986db1581 0x1a4022801d0153 0x1b6c679814a803b 0x11400e862b1582))) (q (q (w 0x4846d4401d80d2 0x740c086df0f66 0x7603480450df2 0xc022c7611475) (w 0xcac51b4069803a 0x28b400e800300d2 0x276a09bc003003a 0x7451681371782)) (q (w 0xcb451b41378006 0xba4179820a8297 0x77417282c915e6 0x7e60db800313e6) (w 0x7e44d2837d041d 0x261c04c894f036e 0x1c44471878f102a 0x28dc51d8639026e))))) (q (q (q (q (w 0x740018a17145e 0x82e18989c0836f 0x6de00e8003036e 0x261c04c81f9129d) (w 0x238c3c788150006 0x2bec10581f98e22 0x285c31c8a3b036e 0x740018a37145e)) (q (w 0x1d8c51d41b7826e 0x6dc120c9db041f 0x6de00e8003146e 0x28ec3b1832713b5) (w 0x30d212bc003003a 0x95c0db427f89c6 0x6de001801d146e 0x28c212bc2c90729))) (q (q (w 0x261c377818d027a 0x2d8400e800313b6 0x2b8c014413d8656 0x28bc09e8a168053) (w 0x4dc00e8003036e 0xc00e81b716ca 0x71209ec1b7065a 0x28dc0dbc13d0dee)) (q (w 0xc00e8a2d00d2 0x1a4022814a80d3 0x11600e8003145a 0x235c5a48c03076d) (w 0x81c20e863f1a82 0x1a418e89a480d3 0xc51d8987142e 0xaac1334069803a)))) (q (q (q (w 0x28c4034820a838b 0x28dc022813d038a 0x28dc1208003003a 0x1a60db8003003a) (w 0x1b0426d85f11869 0x1a1432c82c10f4a 0x11409e80030dee 0xc120801d00d2)) (q (w 0xc034814b003a 0x81c4054045803a 0x136461a40698fbe 0x1b041c181d10266) (w 0x18c151867d1262 0x114519847f02ca 0x7400183b9130e 0x28ec0fc813680c7))) (q (q (w 0xc4c38a2f0c76 0x57c4a74133803a 0x269457d837d0132 0x4dc4c3863b0266) (w 0x740018a3b145e 0x28c403189a48267 0x28dc01f8661063e 0x172c022813315f2)) (q (w 0xc51d8a2f026e 0x74001820b003a 0xf54137845480c7 0x4dc02280630267) (w 0x4f61cb825680c7 0xc00e80630481 0x2d8430681a282bf 0xe645e787190db6)))))) (q (q (q (q (q (w 0xfc2ae8a311476 0x10fc0af8af9146e 0x4dc4c385cb008a 0x74517806313b6) (w 0x1574165403f8006 0x27040af8af9146e 0xc09b8045007e 0xa0c024403f803a)) (q (w 0x196c00586db0dba 0xfc37b820f146e 0x74001806313b6 0x276a005c137008a) (w 0x7451d87630b3a 0x52c09b80450006 0x2e005801d0006 0xd3200ec0670515))) (q (q (w 0xdf418a403f8c96 0x33cc57b86e30702 0xae412a40458d0a 0xffc2ac851680c7) (w 0x52e07a867a826f 0x180a0afc31b136d 0x27820d1c499092e 0x28a20dbc9e30c5a)) (q (w 0x24aa0fcca6d0c66 0xbf430c420b81d6 0xa2107cb4917da 0x43443f424184a2) (w 0x10c4329862484af 0x25e43668b3484cf 0x9be0ee863d07d6 0x30a20c0c6f30301)))) (q (q (q (w 0x2dc428642838d46 0xa2e1008de4850f 0x21642c2858901b5 0x145a06dca990ef2) (w 0xc22105c5190416 0x1cbc513428f821a 0xa5e52a8a3914c2 0xaae1af85090e21)) (q (w 0x14d429b85bf0879 0x187c02c821e8573 0x69c1ce421f8c42 0x4453d875f13d2) (w 0x2fc2008c9cf12ae 0x2cb2163c0d51a7a 0x512165c1db07da 0x60c060834502ce))) (q (q (w 0x60e274885482cf 0x51429980150879 0x113a00ac34502ce 0x5600a87430da2) (w 0xbec4db8a010555 0x2b32169c9ed1282 0xcec4dc899d0752 0x75416987631296)) (q (w 0x11f4666803d03fe 0x90404586b30d5a 0x46c0a280710e8a 0x3040b3810d022e) (w 0x54384866900ae 0x34b45a1850116a2 0x71c679840d037a 0x1cac23c85db0bba))))) (q (q (q (q (w 0x22e55c850708e6 0x45e4ee87631491 0x22e0018d2d0116 0x19f40b28325134d) (w 0x1cfc4e189891482 0x1bbc18c832d1b12 0x5166798a45147e 0x273c164848b0419)) (q (w 0x1c2408e866885a7 0x5142808b51002a 0xc04581bd1572 0x2d0c2ee872b08f2) (w 0x1d0c3b18af88117 0x276c3348a3b02ce 0x6f400a81830e12 0x11e42808b511a5a))) (q (q (w 0x2d0c2ee85db0e56 0x2c51540158116 0x22c2ed8183028b 0x562ed84e9002a) (w 0x269a045c3811951 0x14c20b3c9a50006 0xfac63741838856 0xc0e26086bc85e7)) (q (w 0x60a184cba70e21 0x257a0c1c5b70a8a 0x16dc67641c5838a 0xeac1b7430b8a8a) (w 0x64009815907ba 0x28fa18ac545002e 0xc6e4c48a450c76 0x30d218fc70d1ad5)))) (q (q (q (w 0x10f2191ca430006 0x2d5a19ac4b9002e 0x17742d9823d04fe 0xcc213fc1c90a92) (w 0x376c24c84971826 0x3540ea89230036 0xe0c1648d2305d2 0xfac504401b86a2)) (q (w 0x2544688685183a 0x6c3a28c15096a 0x238c470878f10a2 0x6e265823d0e22) (w 0x118c00d81c50055 0x16cc11e8b570656 0x9fc0e485490bba 0x2d5c11e831300f2))) (q (q (w 0x7242a485dd0b66 0x6c271808e8037 0x2d5c2ee823d0b66 0x23c27285490392) (w 0x17742d9823d16ae 0x6a015c1c90a92 0x15240e4802b1b8e 0xd5413f401b8a0e)) (q (w 0x6e18e81c90036 0x2d5a015c6d11545 0x16cc00a407989c6 0x1674193801a802b) (w 0x71636d8b148037 0x7140158b0b0e7d 0xba60058cb884ff 0x14cc29b85770b89)))))))) (q (q (q (q (q (q (q (w 0xce621289b28663 0x22720aec36702b9 0x190c304433b8ec6 0x19c3ed8230867b) (w 0x2c4d342318562 0x18246bc8790868b 0x2aa1a6c6550de2 0xdb2055cddd198e)) (q (w 0x106c22243638d0a 0x1a4430543678956 0xdb60678a3486d7 0xb2440082cd100d) (w 0x1c142a38530859b 0x15240848b4686e3 0x10640238b968703 0x1bcc2ad8516808f))) (q (q (w 0xe762aa8518872b 0x15a1d3c5b700ad 0x2c53d43ab8b66 0x72e27581ca876f) (w 0x2d4a1dec0eb0a39 0x2b4458f827b01aa 0x193c2168cd0879b 0xb1e1b482c687a7)) (q (w 0xf5e00184ef14fe 0x2b4454389d70a15 0xfa619289b687b3 0x2c1f8c76b14fd) (w 0xa0e21b828287eb 0x92c13582750979 0xfde3798d8884d7 0x2f121f4c3e914f9)))) (q (q (q (w 0xec0be4403840e 0x9ae32a826a82fb 0x9aa205c76b14ad 0x7d40fd855b0436) (w 0x16f4334426b85be 0x81c20e8064881b 0x156c0be826a80cb 0x106618c89d284d7)) (q (w 0x29f2135c26b14f9 0x28ec1f4826b065a 0x17ac10c899884d7 0x28a431581f90c7e) (w 0x26640f7889c8433 0x7be514863f0432 0x29fa10cc5031475 0x27b21f4c76715ee))) (q (q (w 0x2bca155c2ab0626 0xaac4e984238ca2 0x2bfc07481ef1282 0x75451d80c901c2) (w 0x146a0f7c21904d6 0x1bf458642198a86 0x972155c1ef1476 0x4d41f480450342)) (q (w 0x1d9c53f86fd0e1e 0x14f452b826b0c02 0x31f212eca3b0556 0x28ec12e81ef0dfa) (w 0x9742ff8c7c84bb 0x7be0f78a3b0dfa 0x2202ac0550539 0x10dc5fd425d8df2))))) (q (q (q (q (w 0x3e40fd42ab8e12 0x3e613581ef0e1e 0xec01b825d18f9 0x3e651d826b01f2) (w 0x7ea1f4c53d02f9 0x14f427d83e91766 0xec57e81fa87d3 0x7bc07c8a5707d2)) (q (w 0x7ec380851b1476 0x295c29e83e90076 0x7bc51d84fb01f2 0x13ec2d98d5081f3) (w 0x5d40e1825883f7 0x31e44e80c70292 0x29b412cc5e718cd 0xfe450080c70872))) (q (q (w 0x9341388273021e 0x14d40fe84bf0b72 0x1b4436c87010a6e 0xec1f28a6303aa) (w 0x7ec27d8b1914fe 0x146a063c4fb0a36 0x13ec0638a5704ba 0x43e01d8b74818f)) (q (w 0x962004c00914ad 0x31a0fdca6d0272 0x2272063c543021e 0x1c2429b843901c2) (w 0x31c28a803b09f6 0xf9453181d503f6 0x31e51d826b03de 0x31a087c5e712f1)))) (q (q (q (w 0x3452063c03b16ea 0x8cc44e8267017a 0x10c422c802f009a 0x4e429f87091912) (w 0x3102017c62b1402 0x7244588a8f1802 0x1da43b389ed14ae 0x2bcc0af41fb84d6)) (q (w 0x3240ea831113a6 0xbc38888e30f1e 0x9ac0f780f9018e 0x147452b81351476) (w 0x7ec53f86f914a2 0x9ac06384fb0e1e 0x28144f6402f9476 0x28ec2a1802e818f))) (q (q (w 0x3e60ba8940805f 0x220afc4b30d05 0x8a2004ca490016 0x24431f8a2907fe) (w 0x26642d182210dfa 0x3241788afe8123 0x2c50241ef83aa 0x7ee135802f1492)) (q (w 0xbc00441fd84d2 0x7ec1e0400984d6 0x2df41b480f88467 0x274c38888e30f1e) (w 0x9d413880910626 0x2c53f81d503ea 0x5f416f80b90392 0x7ba05cc5551492)))))) (q (q (q (q (q (w 0x9d41b480910ca2 0xdc07481f51282 0x2411982df0172 0x29fc0fd89ed03fa) (w 0x9ac0178a490016 0x2f6409540099476 0x43a017c05d044a 0x16cc334403783ba)) (q (w 0x1bc42f5833c8123 0x3e6218836e8173 0x2d3a087c4010779 0x18c42f3823b040e) (w 0x5f41f782cc82fb 0xe720bec2c91bb6 0x19846cc41ef81d2 0x300c29741fb8a96))) (q (q (w 0x18dc183814d09ea 0x3ec2d78997040e 0x196436041fd883a 0x1c3c19c42258d0e) (w 0x93620285188467 0x17742f184e302c1 0x5862b08177036a 0x9664db875f0849)) (q (w 0x14ca12ec75f136d 0x8f42ed811d0972 0xa444da42678b6e 0x1bc42b0832d04b2) (w 0xf6090803c84d3 0x9ae195875f1339 0x1b7c3828ce502cd 0x9644da8af50e32)))) (q (q (q (w 0x49c01e42718ac2 0x127425084990bc6 0xf63a1873f03ee 0x4742eb86490879) (w 0x9c4389800f0bc6 0x54047803d0dca 0x9a4196834504ce 0x138c57a89b50ac2)) (q (w 0xd141338015011e 0x9c433089b50ac2 0x2d8a007c9b704d6 0x27d44d180671156) (w 0x26ac3248661135a 0xf6196897b04d2 0x4ec3a28277010d 0x104c271868b0946))) (q (q (w 0x542db81fb011e 0x3724007826902ce 0x49e2b08259136a 0x1b7c66e803d0aad) (w 0x146c2908519134e 0x49c1aa81211b22 0x15846e489090562 0x2b84119800f04d2)) (q (w 0x1c3c12c8af5136a 0x1d7c00589b4801f 0x335201ec425136e 0x105c3eb85330f16) (w 0x81c03388ab045e 0x7ec4d6862b1346 0x26d457a8d891b32 0xe5c01e89a704ba))))) (q (q (q (q (w 0x24242128b630562 0x584121897b128e 0x9a44d58561065a 0x19545cc400f801e) (w 0x49e1958154807b 0x544588a8f011d 0x49c00789a8811f 0x1c143788d92801f)) (q (w 0x108422341278a8e 0x586167828a82ab 0x2920b3c6f304f1 0x1645ce41f7882e) (w 0x5ba02cc61f0c42 0x30a09fc13f06b6 0xdcc2f040c3818a 0x1c2414140c5856e))) (q (q (w 0x90e34382288467 0x114c12cc6fd0821 0x97628c851b092e 0x1c142a781090cd1) (w 0x150427d853084d3 0x3184671426b8e0a 0x9de0378cfc84e3 0x10a2119c6410465)) (q (w 0x10e222844b0086 0xc213cc4391ae5 0x3a45a2403181d6 0x17a405e83de8507) (w 0x26ca05ec26b1b2a 0x364210bc00f042e 0x13ec2a08d25017a 0x9ae0f3851a817b)))) (q (q (q (w 0xa4601a849f081d 0x782183c32d132d 0x28a20f0c34304da 0x28ea136c9990c7e) (w 0x1d7c51443118eb6 0xcf63ad889c8673 0xd0e3af875d13bd 0xdaa1adc6ff1a15)) (q (w 0x1bfc0f980130812 0x7c41c282f486d7 0x16e429d41f18dfe 0xb1e27782c685eb) (w 0xdbe07080eb08ed 0xe161ef83dd1639 0xfd21cec6ef1b11 0x16f413443bd8eca))) (q (q (w 0x5e60dc817884d3 0x21a209bc6fd026d 0x1c3414741b98aa2 0xeae28083aa851f) (w 0xa0a07cc54501f1 0x1bdc07942838aaa 0xf0631c8cf881e7 0x97a1f4c54904cd)) (q (w 0x1b6c11c425f8592 0xf4e23783d28473 0xda1ecc3eb07b1 0x1bf410540378c62) (w 0x19631b80648417 0xb2a034c63100d1 0x18cc53542cb81ae 0x167439443ef944e))))))) (q (q (q (q (q (q (w 0x167406343f58006 0x87a1fac00307ea 0x103e35d8621052a 0x104e00183270e51) (w 0x104c0018327018d 0x289c31f89968827 0xc1fa84130eb6 0x4209826d0002)) (q (w 0x1d6c1f7400187ea 0xfec18a426d83f2 0x183c07c82330362 0xf8418f88b881f3) (w 0x3174115431587be 0x8400f89788457 0xdfc5be822d059a 0x7742f382c9040e))) (q (q (w 0xc7e19289a2803f 0x7cc0f680d3081d 0x1042f587090c3e 0x10637f86410452) (w 0xdc2069c00b1481 0x16dc0c385db066a 0x1d14372868b02b2 0x151c00a816b1b0e)) (q (w 0x138c0ac41f381a6 0x540f985e3047a 0x20620f9c0d30a8e 0x1764546816d0182) (w 0xdc20b6c5470b72 0x1b940b68d49087a 0x126424d84df0e7e 0x11bc2a380150dde)))) (q (q (q (w 0xdc6133815882db 0x151c00a813b02da 0x10f20b6c1f301a6 0x176c6a4853109be) (w 0x7ce37286db08de 0x2c9c1c1876313c5 0xdc40b68a6914da 0x34a0b6c0d3002a)) (q (w 0x291a069c16d0a92 0x15542a48a390002 0xcac13d89ea82db 0xfbe192800e86e3) (w 0x8f41fac4e30165 0xfee2b081b5019a 0x1e9c1588dc71235 0x146c52380e9127e))) (q (q (w 0x8f405984fd0b66 0xc1c37985610bba 0xc944da832b13d6 0x2ce4ac831913a2) (w 0x17a448d821d148d 0x4740e385d9127e 0x256427180b3037a 0x27ac183831913a2)) (q (w 0x2ce19289b50656 0xfda207c6611b3d 0x11041f743f78ac2 0x7f453583f71472) (w 0x166c183822112b2 0x29aa1fbca7f0732 0x18f412944139b12 0x108631e8dd484a7))))) (q (q (q (q (w 0x18dc20e814d1501 0x104a213c4ef040e 0x104e1cc83070156 0xfdc0da83fb0bc5) (w 0x2d0c4ac43f78ac2 0x298410d8a6b03fa 0xfdc18382210826 0xc944da86f30732)) (q (w 0x304458b41fd9472 0x190c053829d0192 0x16ac20b87030bd6 0x2a142958a6b0b4e) (w 0x8845078a7305ce 0x29e49f84ef05ee 0x2bbc14e84c30875 0x17ac32180c31822))) (q (q (w 0x111a061c6f10e06 0x20442d3884f055a 0x10746ee84270786 0x1740618a6b0c6e) (w 0x32406a812b127e 0xbdc291822114e6 0xb240ca8507087e 0x3d407784ef136a)) (q (w 0xb742d380888187 0x18dc20e84270786 0x29aa044c4ef040e 0x3d406180890436) (w 0x26d4164819514e6 0x29840da830709de 0x1e1c13d80a68113 0x203c4098b1f15a2)))) (q (q (q (w 0x172c5308089041a 0xb241cc83f7060e 0xc944da81a712b2 0x2394639834a8113) (w 0x2c7c54383d90512 0x77431e82c9101e 0x105c22340a787d6 0x213402e86250187)) (q (w 0x239c09586d50e2e 0x58c07781ff0826 0x29c172820d171a 0x33c68f877f117e) (w 0x29ac59687030192 0x18f40ee80ab07d6 0x256416581b50112 0x26d416481a7032a))) (q (q (w 0x283c53984ef064a 0x15840fe8399060e 0x158405a85e28113 0x29c2da846a814f) (w 0x15846b240a7836a 0x2244f540ab836a 0x22618c832b13a2 0x291c53f80a7144e)) (q (w 0x1b2428840a78156 0xdc4492893e816b 0x2c7c0448a270592 0x26d45238a95101e) (w 0x256453f83a9064a 0x58e18c89d1014e 0x298414b81231889 0x3212091ca39144e)))))) (q (q (q (q (q (w 0x48c6ba825f0c62 0x29ac10381810dbe 0x13d40b18a3902ce 0x203c4088b1f0fba) (w 0x291c0448a95144e 0xea42b083070b96 0xb24053895914fe 0xc944da831913a2)) (q (w 0x364409085e28113 0x22405380b30ac2 0x246c58f81528167 0x23a40c981c704f6) (w 0xc1c09d85e3127e 0xea419589eb0ac2 0xb24053895914fe 0xc944da831913a2))) (q (q (w 0xfd2053c0b31472 0xfd2059c11d0122 0xfa405985dd0b66 0x29c04487050ac2) (w 0x29e2568b2c8113 0x2ce044800114f5 0x2cc52a876114f5 0x29fc5dc832b14fe)) (q (w 0x27aa059c0b314aa 0xfcc166411d8656 0x2df41248af28247 0x31e39480c682a7) (w 0x58e1928a7b063a 0x33642c986c91749 0x69e3b580b282cf 0x18a0fec4070a31)))) (q (q (q (w 0x85c4db4063857e 0xd142a4808e841b 0xec44d9408f841a 0x138c1124217801e) (w 0x26cc0478820844b 0xee459d89b7001e 0x3e10685cb042e 0x8aa029c4c300a5)) (q (w 0x23e10088150fbe 0x3a106c0d51a45 0x33d45214217863a 0x1a1432c82250342) (w 0x28aa0d0c375057a 0x89649980d506aa 0x18e452085ad1431 0xdcc0d08a3f0c5a))) (q (q (w 0x30220d0c375057a 0xc6c4c480f30266 0x2c7c46c87110342 0xd441c182251a46) (w 0xc4c4e182df0e1e 0x36340d240f395ee 0x249450c41338df2 0xf940998a2b07d6)) (q (w 0x8946c0867d11ca 0x1e3c5438d750192 0xc6c6cb88e311b2 0x1c3c4c480f3147e) (w 0xc9c18989c30592 0x277451e8a47042e 0x29243b187610eb6 0x1d8452440f38392))))) (q (q (q (q (w 0xbaa079c0f3147a 0x354164835f15b2 0x45e07981168267 0x5a0d0c37d001d) (w 0xd6a0d2c3ab074e 0x26a112c5eb0c82 0x14f4600409b840e 0xb3c1d183408457)) (q (w 0x42c13c42498e4a 0x586168816084f3 0xa2652380b31471 0xb246ba8123006d) (w 0x48e2c6850c806f 0xbba14bc00b13a1 0x15fa14ec6d90da6 0x1ce400f40c18182))) (q (q (w 0x2e12156c1650c62 0x10c466742bf8b6a 0x418842cf8c96 0xa2614482d1822e) (w 0x2bb216ec5b31a9d 0x31436042e78aa2 0xaf2177c6410d0a 0x4fe0d682b7027e)) (q (w 0x28f215bc00b01e5 0x1c0c5e842bd8016 0x27aa183c6430de2 0x151c00a43118eba) (w 0xc7620480128637 0x28ea1a0c08914a9 0x1ba402a43458ebe 0x10dc2db82ab0a66)))) (q (q (q (w 0x22942c68a2280ab 0xd2e4048b39100e 0x29e13786c9014d 0x612137c75f0681) (w 0x6bc0098c87010a 0x2d45c94085857e 0x21b417888a51012 0x165c0ee836901aa)) (q (w 0x6163af8088816b 0x274a0d7c4e30275 0xcac1ce89b9030a 0x6160d483190ac2) (w 0x6121adc54f1385 0x61619589b90ed6 0x27441ce835b052e 0x29a0c2c319030a))) (q (q (w 0x29e1f5863d03ba 0x171a14bc1811439 0x36221adc6a3086e 0x102c05943718dea) (w 0x29241b885610006 0xd841d64371977e 0x61416482eb06eb 0xc6e680b286fb)) (q (w 0x27b42478842874f 0x2ce41d38a570656 0xdf440088090f16 0x3c52480030166) (w 0x86a1bec18506e2 0x6ec0ba43a78ac2 0x2e401c89ed0522 0xbac0ea835106c2))))))))) (q (q (q (q (q (q (q (q (w 0x48c437878f05da 0x17ac32183a714ae 0x29c4a08a630de2 0x141c1be8a2907ae) (w 0x292400180b309de 0x3c164832d1332 0x69a01cc18506e2 0x2e652483ad0006)) (q (w 0x298a091c6d51589 0xb244cc8ddb0436 0x2120d3c561030a 0x28c0ab810307a6) (w 0x1b5c36c86f1057e 0x256c6c485610da6 0x69c400878b091e 0x292419589ed06c2))) (q (q (w 0x2162b08185001e 0xb24051c3751bb5 0x11c42c4103830a 0x229459c816714ce) (w 0x201c4048749109e 0xdb431e81031002 0xe9c0ca8a6313f2 0x2e452b80851452)) (q (w 0xb2401c80c905f6 0xcb44cc8371001e 0x292400180b309de 0x29dc0c282f7000e) (w 0x6bc62040398a0e 0x6f432480551802 0xbdc381834b14ae 0x28c01c854f030a)))) (q (q (q (w 0xfac0ee80b51282 0x8841648a290c7a 0xc1c01c4047830a 0xeb2023c04714c6) (w 0x153c1ce40558772 0x11e01c804714fe 0xfbc023832d1331 0x27b437783f0808f)) (q (w 0x11c2a58329158a 0x55c04b40858072 0x152c0428a570362 0x21601c80470862) (w 0xbdc0428123009d 0xe4023854b030a 0xb240ee89788073 0x13e3798cca808f))) (q (q (w 0x2b0452483bd14ad 0x28ec38186491732 0xe602a89ed0072 0x14b202ac3611a45) (w 0xe2042c0fd083e 0x1d7401c40978eca 0xc040b083048147 0x359205cc2f7000e)) (q (w 0x138c61e40fd836a 0x178c11e85b50207 0x252c2b081b50bba 0xe41cc83a913be) (w 0x277a091c32b030a 0x55e01c832b0ebe 0x5861ce854f0579 0xd020b3c205066d))))) (q (q (q (q (w 0x24da0abc15702c2 0xe20b0ca2f04f6 0x55c1c883410ebe 0x87c1258332834f) (w 0x15d40b3420580b2 0xb945c38d7502ba 0xbdc00388150f1e 0x1772003c1dd0592)) (q (w 0xb1c4ee4167848a 0x1e2c18080ef0a6a 0x59c1b48ddb1002 0x1c47d87590b36) (w 0x1b5c4ed82050d2e 0x362456080390daa 0xbdc38185ed0c92 0x1cc44f285610246))) (q (q (w 0x69c4bf81850592 0x1e1958157065a 0x1584003821b13c1 0x1e1958157034e) (w 0x1094003871d0071 0xe744f54007834e 0x55c2b081a7000e 0x28c4f540078656)) (q (w 0x2ca01cc54f073a 0xe44ee80030146 0x2f5c4ed4039800e 0xe632487030072) (w 0x28e05f83d91099 0x1c04b832b0071 0xe60b88cce800f 0x25e00b801307c1)))) (q (q (q (w 0x2ff205fc32b13b1 0x2a3c04a41238e0a 0x78c4bc40959162 0xb0c041415787e6) (w 0x192c3ba4083837e 0x15641ff820a82cf 0x6163af899882e3 0x25fc4c4800b132e)) (q (w 0x6144bf41a78656 0x4c43f341858656 0x23f43f2876f0e4a 0x9c407887730ef2) (w 0xabc3c58b490602 0x4cc0ab88010552 0xe5c06a835f04f6 0x179c4a289071246))) (q (q (w 0x64c0da81c7037a 0x26040938095131a 0x25fc38785cb1322 0x2afc315831b0656) (w 0x25f41648007131e 0x3c0c289970632 0x69c2a38705064a 0x261c27d8b18837f)) (q (w 0xc6c04a81bf0242 0x69c2a38185132e 0x266400d8e12812b 0x26620c2c095132a) (w 0x69e04a89950ec6 0x6160d3818512fd 0x26220d3c75b1331 0x69c4cb800b030a)))))) (q (q (q (q (q (w 0x266204ac095132a 0x61604a898b0ec2 0x2544c5832b0331 0x3a04ac185132a) (w 0x3ac0fe418585b2 0x3ec03240eb8aaa 0x69e0858c888333 0x3a076c0ed001d)) (q (w 0x1bec00740df81be 0x78e190800e837f 0xe2a0fec30d001d 0xddc007420585be) (w 0x7b60f6800e8417 0x7d210dc2df065d 0xe1c00741f585be 0x9ee550800e843f))) (q (q (w 0x3a148c379001d 0x2c1c00742a988c2 0xb666b8800e855f 0x3a0b4c169001d) (w 0xb7c6d540b18162 0xbb616f82f885d7 0x50a024c2df0091 0x904007414385be)) (q (w 0xa6014800e8483 0x3a17cc2df0699 0x7c400742fb86d6 0x106020800e83e3) (w 0x3a0b1c163001d 0xb7c0b8400f844a 0x29140088a7c82e3 0xe841d287e88023)))) (q (q (q (w 0x343bf87a90202 0x1b0424b8606801b 0x151465941018d0e 0x10cc6698d0e844b) (w 0xc1e60f89d085bf 0x11c2186cdb508f5 0x1b4416f8db501c2 0x137c1fc84fb0372)) (q (w 0x5a0dcc2e70a8a 0x10cc2a285391832 0x343c08c8bf485bf 0x15140d2830d07ba) (w 0x3846da81b909f6 0xf7408582de8233 0x38408c86d10a2e 0x6e427d85451b6a))) (q (q (w 0x146420083dc8233 0x46428d86d1034a 0x6962a281b909f6 0x642d980c10cd1) (w 0x1b443698183034a 0x15140dc81190a36 0x1d7c53540c189f6 0x12432a8abe8233)) (q (w 0xac414683888093 0x2e3423f801f077e 0x276c51d8631040e 0x2c51580150036) (w 0x261c2b08049145e 0x28dc1f78a37065a 0xbfc3658c388307 0x368c52841a59692))))) (q (q (q (q (w 0x6e6060874503d6 0x29f2059c0030165 0x2b44143428d85d2 0x42c0954287963e) (w 0x2772035c06b0a9a 0xfac05a42df8656 0xd843a28a46816b 0x1d7c52442e786a2)) (q (w 0xc3618c89c285d3 0x229411680210475 0xe4c40382cd0fba 0x81c0b2867d05ce) (w 0x2624695830d0c62 0xcb451f80071482 0xb7c52283ef148a 0xcac5224021948a))) (q (q (w 0x1241748a4685cf 0xb9c4ee856107de 0x29141968a450042 0x8ec013825e8043) (w 0x2922013c2c91aea 0x1260108a3d0eca 0x2d245c3838f09e5 0xe4c34088010f16)) (q (w 0xb7a173c20702ca 0x45c16fca450092 0x9dc2ac88f485d3 0x195c0b8430d8dda) (w 0x126425c809682e3 0x1bf432f8ad508b2 0x13f4374855907fe 0x5c418686ed04ee)))) (q (q (q (w 0x295209bc1370552 0x25a0b8cc5f18d2 0x320a04bc4ff09fa 0x2c52242a9857a) (w 0xc861a48044861b 0x1eca107c41d041d 0x10f2192c3550242 0x1c142a381230756)) (q (w 0x176c0f983348247 0x2ca0f9c6e50a62 0x11e409143298ebe 0x1e3c1064123800e) (w 0xc2c5f08c40865f 0x3ca185c545002a 0x8600180210006 0x6c01082610289))) (q (q (w 0x3ce19380948043 0x516496800702b1 0x7ca130c5b31259 0x1b9436d85b70556) (w 0xaae0da835483e7 0x2ba199c3a11529 0x18bc17940af8976 0xcd61668b7c85e7)) (q (w 0x111a19bc70f05bd 0xb0404a404b8096 0x7b60f680948583 0x28321a4ccc71871) (w 0x28a1a5c1050216 0x42051c63d07d6 0x286a000c5230002 0x252008ca2d026e))))))) (q (q (q (q (q (q (w 0xcb404a434d8cc6 0x35c5a4825e86d7 0x91c011837f1142 0xdc65a4806884bf) (w 0xdd645c817d111d 0xdde4e2817d1495 0xde60ee837b0841 0xdee2a6819f0709)) (q (w 0x421bec0fb12e9 0x29452588b5065e 0x295c1938095003e 0x1141bb4011938a) (w 0xd440088327012a 0x1a5c1c189350342 0x105c1b986a5149a 0x51c22683208023))) (q (q (w 0x1f40a88a1b0d0a 0x1a9452680110c66 0x252008c31306e6 0x16f46a3404592d2) (w 0x13a4036407d8b7e 0x51e65385c480db 0x36f20d0c65913a9 0x11444a43218c96)) (q (w 0x223c005889f0a9a 0x7141a8893a865f 0x35c07783350a6e 0x59401b8bc50cfa) (w 0xc840ac820704ca 0xc5417b8045096a 0x2c44f83e3065e 0x11f423b83e107be)))) (q (q (q (w 0x25444781dd08e2 0x14740648422808b 0x225c37c8543062a 0x2c44f81dd008a) (w 0x223c31d83dd07c2 0xcec44c4045812a 0x39637b80e482b3 0x11217bcba30129)) (q (w 0xcac506889b064e 0x18ac2114045842e 0x1a1430582ed03aa 0x2e8406480450342) (w 0x2c44f8543062a 0xf8c10b832b141a 0x11644d86f907ba 0x226a0d0c76d1419))) (q (q (w 0x150450142ed8016 0x294446583e10342 0x226c1ee80451132 0x252022c2ed113e) (w 0x1d8444e41a18cca 0x232c010815885db 0x2f620acc89b05da 0x81c44782c904ca)) (q (w 0x25417c83150a6e 0xf741f1832d0a9e 0x51444b83e107be 0xc8c0ac892d0e0a) (w 0x11c444d847d008a 0xcda022c3ef08ee 0x16e403e41458016 0x20e273808280fb))))) (q (q (q (q (w 0x55a087c559021d 0x18c400f415781ae 0x6b60d6829c803f 0x32002c1db0009) (w 0xaec04a400d9532 0xaee32c8094853b 0x252176c64d0129 0x8d404a42b5856a)) (q (w 0x1ce0398094846b 0x25217cc3170129 0x84c04a4237846e 0x85610a80948427) (w 0x7d204ac1e30129 0x88416241e38442 0x86e110821a83eb 0x11602281591419))) (q (q (w 0xa940d64159867a 0x88613a81e2835b 0x9d637887910c12 0x88630482210c05) (w 0xa962a6807308b1 0x27844ec813713b5 0x21d45a58d9a858b 0xdac50643178bce)) (q (w 0x8841f7432182b2 0x98c44786f10caa 0x232c44a88970b1a 0x15842b1855b113e) (w 0xf8c1ee80450a9e 0x5645068007118a 0xb9c44742218642 0xfbc45c827506c2)))) (q (q (q (w 0xf8c1ee80450632 0xcac44c8007118a 0x9d61908159141a 0xb9e0ac83ef1419) (w 0x231420e831906e9 0xd843308895000e 0xb9c1958899008a 0x283413a86550642)) (q (w 0x55c166432382b2 0xe541648393112e 0xd841918049062a 0x195444785e705ce) (w 0xc8411082750c56 0xcac462889907c2 0xf740ac8a0d000e 0x10841604045808a))) (q (q (w 0x13a411240498546 0x27740fd89d882af 0x278a0acc32b13d6 0x952110c0070656) (w 0x4d2112c29d056a 0x12c11642758772 0x12e42687d900c2 0x18603981a108b5)) (q (w 0x99a039c5b704c1 0xcc0f142618a8e 0x1a1c30584a304e6 0x17b4187403389c6) (w 0xd42768411119a 0x5d40e687e5093e 0xa0a01ac35106b2 0x1dc077877d00ba)))))) (q (q (q (q (q (w 0x5d454882e305c2 0x1d242aa8351006a 0xd60f783e501d2 0x1ec1a883930429) (w 0x59c30f86d500e2 0x17632584310e12 0x1de35683730e89 0x1d8c4ef805d0d4a)) (q (w 0xd8459e816e80bb 0x33fc687417586a2 0x13ec0158056839b 0x15c05785c480af) (w 0x377202bc685018a 0x13ec0e640af8692 0xae40288d0e839b 0x146382800709f6))) (q (q (w 0x4dc51683430165 0x1f7427a80271496 0x203c4088b1f150e 0xb2419589df16ce) (w 0xc644e2820707de 0x295c0038a4d06d6 0x21441b380da84e7 0x161439e40db9692)) (q (w 0x29430284b30cfa 0x13d436185e5172e 0x2044057814d11de 0x31fc04981d5101e) (w 0x81c02a815d16fa 0x15605983610592 0x33845cb815f0149 0x20043c587491692)))) (q (q (q (w 0x1d3c05240938592 0x204436484f51502 0xe645c680af029a 0x293420e8637040e) (w 0x286c52b81a9000e 0x9cc1f7832b13be 0x148c15440af86d6 0x2be52b80af14a6)) (q (w 0x1a140b8414d947a 0x10fc5638cd082bf 0x1be403e81468353 0x5c41b981a9195e) (w 0x544218803f0d4a 0x277c057811702be 0x18ac360849d0d7e 0xa7c4ef82c1053e))) (q (q (w 0x292c1778170807f 0x277c31a863b149a 0x10c41524147853e 0x5c415e868502a2) (w 0x51c16086c1007e 0xfe315829f13be 0xf5435c80110549 0x18ac0a886850dee)) (q (w 0x392008c2bd0582 0xdcc3a040e58bd6 0x1ea0a3c6ad0d4a 0x1b540a385c7042a) (w 0x85403b407b8e56 0x10c403d862518f6 0x5c415e80110e12 0x351c14f89df0c56))))) (q (q (q (q (w 0x4601f84d909c2 0x293452580e502e1 0x4600886350c76 0xea45258b5d00b9) (w 0x1f44a88cf3055e 0x295c56d8c5101de 0x351c15e85010e56 0xc4c4e284d909c2)) (q (w 0x33cc0a8407782e2 0x351c0b8872b00ee 0x4422884d909c2 0x4614f89df007e) (w 0x1ae46a3872b028d 0x1a1437b82330346 0x17ac0b882bd05de 0x18e41608a4d1496))) (q (q (w 0x4450d863f0c66 0x4614f89df0c56 0xfe27d86f90431 0x105203bc4b90605) (w 0x2b1c218864b00ba 0x19f42fe83eb1436 0x9c0ee8a4d0e8a 0x2c6978a2d01e6)) (q (w 0x238c3c787df057a 0x235c5a488d9150e 0x27143888af71496 0x17610b80110626) (w 0x2e2c116805f1899 0xd5c0a980cb0516 0x7746ba808f06ca 0x1e3c1dd87df0726)))) (q (q (q (w 0x24d4079805f8592 0x238c57b8a4b00ba 0x27ec18989c50e22 0x85c1dc8011149e) (w 0xfc516405d94ae 0x1e3c691820d0192 0x85c15e871111c6 0x205c1c1893506a2)) (q (w 0x108a008c01100ba 0x57400681db190a 0x205416482071bba 0x1c44471878f0fbe) (w 0x5c201fc0f101ee 0xc22008c2a10022 0x77431d80d50b1e 0x1ee3c7839280bb))) (q (q (w 0xbcc11183671a25 0xdc446b408f8bce 0x166457b40e591c6 0x17c47141478d0a) (w 0x73202fc63b1b2e 0x6cc60680570db6 0x150c09b8855079e 0x341f2815482a3)) (q (w 0x940eb802f1742 0x348c0c780c90196 0x3bc0a883d106a2 0x1e3c428838d0806) (w 0x238c4708227102a 0x7e45148dcf040e 0x3141b1813714da 0x34bc4a0805f14c6)))))))) (q (q (q (q (q (q (w 0x2451d86f90a86 0x274c1648a771426 0x2502004c9ed042e 0x361a88383041a) (w 0x9610b878f15ee 0x3bc60d86e910fd 0x20541138a9303fe 0x28a4536871111c6)) (q (w 0x2e743588166805f 0xbc668838d07a2 0x1534325843100d6 0x7440dd89691452) (w 0x35d44a08a6d0192 0x944ff805d01ca 0x1c44471878f001a 0x85c4e982c914ee))) (q (q (w 0x2c07980090a0e 0x1db40b889ed056e 0x51a004c0110ec2 0x18ec5368a63018a) (w 0x3cc004862b0c6a 0x1d843b689ed02e2 0x19040a340098022 0xc4c004400d818a)) (q (w 0x443b0876d13da 0xbb410a817a8013 0x960d084688023 0x238c40a820713e1) (w 0x1a82017c8d71692 0x894301857d0f4a 0x2bdc67983470dc6 0x17615d86f70d0a)))) (q (q (q (w 0x2d54030405f8012 0x3e422a8b4d056a 0xaec02f854509d2 0x17e00581170012) (w 0x18603382b10225 0x3bc20b82f512b5 0xbc04d80a513fa 0x247403186bd0d2e)) (q (w 0x2c08b89d300c2 0x1f7c31f80090ec6 0xbe46b8b4911c6 0x37041588485051d) (w 0x372429b8193123a 0xbc2a4810d0bc6 0x2c08b8c4109c6 0x29b46e788e31062))) (q (q (w 0xac3b18a290012 0x15240f9402f8dce 0xd1c372872b005e 0x2457b8cf306a2) (w 0xbe342800b022e 0x78c14886a50081 0xec57b8cf30472 0x17ac1b182290102)) (q (w 0x2c08b802f0c82 0xbe02f86f70d0a 0x2d5429c803916e9 0x545a682990d52) (w 0x13a407c865708aa 0x45c004802f0a8a 0x328a017c7630016 0x2d24428808f0b0e))))) (q (q (q (q (w 0x235c4708ad1150e 0x250402fc71111b2 0x120c27185e3037a 0x242a480151882) (w 0x284c00581170e62 0x1524133876314da 0x298c00581170012 0x1d8c5148a0113f2)) (q (w 0xf1c17c89fc80c3 0x82c4a083cd1056 0x8940c981bd12b6 0xd442f185b90546) (w 0x2c9c27182030f4a 0x242a480151882 0xbb43b1800b022e 0x45c004854904ce))) (q (q (w 0xf6c1bc406b8016 0x365c46d83c6811f 0x78414a828f13fa 0x23c01486a50d7a) (w 0x16e40c981bd12b6 0x80c1a885e30dce 0xac459384e30d16 0x5448e8c4100ce)) (q (w 0x2c08b85491b92 0x1d8c51480090ec6 0x45c004806b07d2 0x298c4fc80610016) (w 0xad435440618ec6 0x960d080250d6e 0x1aa407181f50d79 0x30e441683c680d7)))) (q (q (q (w 0x7f420b89d313fa 0xac4043802d00b6 0x2dd413f402d923a 0xb425183fd160a) (w 0x944175814905b2 0x24946dc806b0496 0x29b418581930772 0xd446a785b912b6)) (q (w 0x31043458025164e 0x13a40c38545002a 0x2c08b8a3b00c2 0x29b42f381390012) (w 0xb63b1802f14c6 0x55c20a811b04fd 0xc2c016864b0862 0xbc030854509d2))) (q (q (w 0x45c00487631476 0x844ed402d8016 0xf94061827e805f 0x21c44c84a30216) (w 0x8140a482fb05b2 0x178c428824b167a 0x373c27188e100d6 0x7cc0338cfb187a)) (q (w 0xac37186e50e5a 0x1a146798af700ba 0x372448680150b96 0x27644f186330a92) (w 0x2400581170036 0x40c2f14061805a 0x120c02f408f9162 0x23c1228267187a)))))) (q (q (q (q (q (w 0x18cc03089e1172a 0x2a6400a89d913c6 0x45c39885490036 0x24016802f0016) (w 0x1af41e5822480bf 0x2040f140618d6e 0x19042f58363063a 0x17637b805d0486)) (q (w 0x27845ca863912d5 0x276402f80d500ba 0xd440478245005e 0xb41338c3d164e) (w 0x2c08b8549002a 0x21441e0405d8012 0x18a4388841711c2 0x190414a806713c2))) (q (q (w 0x1adc35e80110c56 0xa439f86a50dc6 0x138c345805d037e 0x54133890d187a) (w 0x17c38485491b92 0xbc4ec800b022e 0x78a008c009005a 0x6c008402f8076)) (q (w 0x4600581170012 0x1aa01dc6570175 0x13a44928db905d6 0x1a2c59384e9004a) (w 0x151400a8187187a 0x44004800b022e 0x41444c405d805a 0x55c167827f009a)))) (q (q (q (w 0x1a2c274864b0862 0x151400a8187187a 0x105c077827e809b 0xea41038c39060a) (w 0x235c5a488e3102a 0x252c0fe89b90e22 0x278c2f381b713da 0x13a4012803b13c2)) (q (w 0x13402e8d4f0b72 0x61c0168c3d0d16 0x45c0088545002a 0x45c00d80090016) (w 0x5a2008c0090016 0x1cb403086a905d6 0x93c547873f02d6 0x99c149821119ba))) (q (q (w 0x13ec37c870f0372 0x29440f580c1039e 0x45c008853d002a 0x112012c0090016) (w 0x94016c27901c2 0x7ac29e81cf09f6 0x2400581170022 0x2400581170036)) (q (w 0x1a2414e86c08023 0xebc02240258576 0xcc012403b88ba 0x128c07686e9010e) (w 0xa4c12686870a2e 0x138c0758dc90dfa 0x962aa8a8f037a 0x3cc019c011018d))))) (q (q (w 0x6400b8044809b 0x70c64340138026 0x138c34786bc8033 0x17e008826c80bb) (w 0x242a482d102d9 0xa2400440818022 0xb5c51440878022 0x2042ee408f8022)) (q (w 0x26e01980090392 0x27444ac83a91bb9 0x100a052ca7f14d6 0x274c536895b007e) (w 0x2054052875b14ee 0x16e40268d4111c6 0x17c00880090136 0xfe04780870a46)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150598470542258004053),(1,16979255381),(2,51509734987502575441508606129801043986),(3,2040039),(4,1835129),(5,2072663),(6,139103724937409),(7,127008962355252),(8,2072697),(9,14631420108),(10,1139534415481471191),(11,119860593524871),(12,1013431975707943069),(13,139103322169537),(14,89464347903048400192700433),(15,38387195256940211869229097),(16,16980385985),(17,314467903544966805623409025044),(18,8449622215536196305101),(19,7261984144513478249273217291558953),(20,16979968052),(21,16980566252),(22,69823436044575709332676740),(23,887303695665373225),(24,118761551110277),(25,1572985),(26,1405457129670859473390098204027166962974780499806972557775578847346693),(27,31133566480215799031472148),(28,70125999554385140944257157),(29,1031448024156020882),(30,136904567349461),(31,8486457146990773870645),(32,589330793846625478553500041268),(33,6653437518339196800118881595760708),(34,9798992004),(35,257522057164172480027539349524),(36,89467631891887675096342536),(37,125732122491488924701327367),(38,991272),(39,136903627808964),(40,616559429491437895252769423497),(41,126457260597391),(42,11154556740489680275811971288596875660996689782672041722779476985852772356),(43,42041480593160232740091173520092151943),(44,74357719601440902302056625),(45,68010047270111171421732997),(46,1071980420131061933),(47,126457259958377),(48,614090199279714842849350058170),(49,12483698833),(50,31133049917338539434254358),(52,1072164276793168497290850508841),(53,42041622584879716089621190415668609065),(54,1139541562978214089),(56,16980402364),(57,9150598493086072537208),(58,126450683093057),(59,129756265242800),(60,123709488210113),(61,15975335264383876374569),(62,1004420928095117408),(63,75264709114047156185727048),(64,14564360313),(65,923344037020311688),(66,12617996332615961337863),(67,14363033721),(68,138555177050236),(69,16980123821),(70,389300641935207681905832873525591345864708),(71,13422764104),(72,9076811514592278274198),(73,4081456981274068874095027312495222590781431849),(74,426024),(75,117112150016204),(76,4686017987457581506591),(78,8191286701821508419719),(79,886468435344661454830715985993),(80,1117003218305491064),(81,250093207781356225952919879697),(83,3726625148993387438100),(84,1139547610292166869),(85,136904298913951),(87,15033172055),(88,139103590129716),(89,8322211925),(90,37782658488106155097006109),(91,10404368998033204142103),(92,767554863178799545422083964932),(94,136904097587413),(95,136902620020800),(96,123709488275657),(98,139103590424753),(102,1013430327178428575),(105,1139537164662710374),(108,74961702787801061480702072),(109,2630071402835252347068176785925259132178731207275862605828),(110,1116979029250982008),(111,10000425012),(115,123709354008769),(121,1581096),(126,123709555400863),(127,4685864854622742921247),(128,1044961021390094500),(131,37782068178780599597047837),(135,1098995421161267333),(136,1108012517094449353),(138,963870386419851397),(139,14362288214),(140,1135033558458220609),(142,138555176222784),(145,1121520016971981000),(147,136904567431383),(151,7084369465202650300469),(153,210469454010727376716709494813),(154,16644571233),(155,15369674953),(157,136904298856605),(158,250090184470570409514183761951),(159,869292045533159572),(161,7084410015748688412725),(162,16980582614),(165,14647106643980540108804),(166,15034138720),(169,6247244621162348395399592877989894),(172,1121464482708127808),(173,11363577191111229612061),(174,11363757328498919055401),(176,762639980793634386975482355762),(177,16912449588),(178,3984960646211910934569),(180,139102651064372),(182,1135030815719129209),(185,136902083084342),(186,47456020683650368419635253),(188,103364630290565),(190,255046176163273525740431646761),(191,9150598493085333971064),(192,136905708183753),(193,76472860080287563211505719),(194,12013690932),(197,1139544859096637597),(198,255046176679795873351960272937),(199,4464580473187998277668),(202,26297162171439285639913479),(204,31133049917338539434254367),(207,127008023060627),(210,8377402720568368475406257415856166),(211,1040449725718405255),(213,8191070527389791600788),(214,9039773894211399835805),(215,136904298832029),(216,1040455223679312073),(226,1130522268155822230),(229,123709555220625),(230,609136020532996767301737037958),(231,1139534415213011092),(232,139101979811997),(233,16710631478),(242,136903627808925),(243,119311306784854),(244,131407143190700),(245,1139534415213011077),(246,125905154768936),(247,123709353918621),(248,9335083923479846879284),(251,108206203155103788065808425),(253,139104932782281),(254,1499188),(257,123709958062285),(262,11363577188362450542621),(263,1022571721747150195295842197559),(265,100617059360808),(267,1581108),(269,1116998272918396969),(270,215421213909605466986906886161),(271,139100905775156),(272,16710942784),(277,1013430327111753888),(280,2109551357672841624852033526038545),(282,11879637032),(283,15637733416),(285,13134545706772720951337),(286,123709555335328),(287,32039670540121858879045636),(288,16980074548),(290,123705863176220),(291,107598198429891477224464425),(292,15385156547615750807578),(297,250085953045711798476992749576),(298,12483674284),(299,1040449725517078711),(300,9039863975001919627396),(302,65289853518036206349262980),(303,314467903544966815519147991081),(304,136904298913999),(305,31133566511758590756855849),(306,93997782959226897801060393),(307,123709555400911),(308,136903896260767),(309,9002970490149545115734),(311,1135044003818635329),(312,886458763716739102561779728391),(314,16643792961),(315,116011966808201),(316,1040450275608510599),(317,134698496884788),(321,1013427024684040328),(322,257522661737839316826474324009),(323,15384998935372755279892),(325,2150098843603716459575852614696964),(326,136347495702615),(329,1031444175731146949),(331,9187586559574310420552),(333,139104596902045),(339,14610298719827592028177),(341,139103322153119),(342,38388006922709194332610601),(345,702630817612669013),(349,15638241320),(351,9224385467181551575197),(354,864746109674258496),(355,4612077878327770497053),(357,25692699261630871540932613),(361,5030488230267736517742854200860694),(362,136354475212865),(364,118207835955252),(365,1540282755446136851),(366,123709756727497),(367,14362280022),(370,11437553313092724973609),(372,1753174),(373,864795044049289269),(374,15638257704),(379,136903627808808),(380,1499176),(387,138550679904310),(390,139104865665144),(392,1135012667737251904),(395,257522661737848336671320621092),(397,1139547610023682263),(399,136902620020788),(402,1139547610023633106),(404,69824827531329),(408,609134207144267341509550129302),(409,11437373171306787676191),(412,109959551975489),(415,1607818055877165076),(416,138555176222816),(417,123158188253309),(418,116556621840449),(421,1117010915222388856),(422,16712015912),(423,314467903544966811121101479977),(426,139103322153120),(429,1044962121573064870),(433,139103724937380),(437,2039848),(438,14647097636781151133702),(439,117111881113734),(445,8523364146483743998084),(446,15237433991081509568543),(448,123709488152735),(457,11363649245956488470569),(461,1098998720098902164),(470,16711139392),(473,15975344272682642743337),(474,1116998269227999352),(475,136347764326487),(478,6510272577),(479,93997782959210404992327709),(482,1098997070630109345),(492,126034354072506568654004260),(493,702630816807034901),(500,15101255887),(503,2039860),(504,138546921611329),(518,9076784491345179041942),(519,1121530462735098057),(524,16711139382),(538,127008694149255),(545,1135043454063018049),(554,1139536614907257008),(559,136347831435329),(562,9150598489234090483832),(575,38387195256937462955900969),(576,100063947268150),(583,11437373174605322559519),(585,138546787393601),(622,1040449725315408017),(634,3481959),(656,1139540462594072724),(665,999917878962077846),(696,16710983744),(702,1139538264443338916),(718,15101141185),(756,1121518367436087446),(761,16980418747),(765,1139529467276435661),(781,26296424243129542303277076),(831,16979435581),(847,1648378493358686254),(852,131407076245678),(883,16980476083),(930,16980476092),(932,3383639),(956,1787965337157812228),(959,1823994134176776196),(965,3383607),(967,3547445),(989,3514655),(1006,3481897),(1007,3547433),(1010,1783483730447679532),(1011,124826092160020613624643610),(1021,15101141152),(1023,12953042998),(1026,160950945671151468505186172948),(1034,3547447),(1039,307041168638452088749129302044),(1064,3514697),(1066,1139531116745236680),(1112,1013428677844263072),(1134,123709554950239),(1142,51177427936563469212387987540404125700),(1145,3383679),(1170,15101141149),(1174,1117012568181407864),(1185,123314344747336099095494722),(1271,7932955736241568268438),(1278,100059920719903),(1286,1116972980930379896),(1290,136347831435361),(1331,12544348975607361216585),(1347,3416421),(1351,123709555318944),(1353,1396149973036736534),(1354,11437373172956055117855),(1356,67),(1358,8053588008),(1364,119305065365576),(1381,2548021),(1389,8523368657784919367830),(1403,16980418748),(1404,139104663568468),(1408,262470492037476332793191841836),(1410,968384434159108228),(1420,1139529467276443796),(1423,3416373),(1426,16980271292),(1427,16980222140),(1432,119305065381960),(1435,7261949420530040974526888299388969),(1436,3514709),(1444,3383655),(1451,123709488234689),(1456,136903425425460),(1458,136903425425462),(1479,138551418126390),(1480,12544222866021097578525),(1487,28412966863738020437475350),(1488,9002984003701568995476),(1517,11437274089915827929119),(1519,7084252354570109820981),(1522,1139531116677685405),(1524,130857454641328),(1531,105565935476894),(1536,1013430327178879136),(1541,1139548161053663293),(1542,139105000005820),(1564,108202698242201285109932073),(1565,9150589481488032718968),(1571,1026932878649893001),(1597,8781695141208057897161),(1607,9076798001593969721415),(1618,136347495702593),(1619,139104597270716),(1626,8523368657784785150088),(1627,1117012568382709880),(1628,1135043454063018081),(1631,125351037247553),(1633,105561505669184),(1640,574473094970082798742581878982),(1645,1139529467276443805),(1650,1098997070630109317),(1652,9150566960191495512184),(1656,1139534415078588564),(1657,16980590821),(1658,16980418779),(1661,1108009217821393055),(1671,9076770979996407218326),(1679,15089819494550180372486),(1682,1121515068766961797),(1686,123709958062273),(1687,139102651064477),(1690,70126220946839223790018693),(1696,206716306792489),(1707,232751467765222564116929134614),(1714,1013428677843878047),(1725,11363649243207575085076),(1728,139104060186781),(1729,9076770979996205965462),(1736,136903627808916),(1740,1139547610493419735),(1743,1121530463204942039),(1764,15101264017),(1769,36573843357957120254713887),(1773,11363649245956354228265),(1774,11437445230550093045801),(1808,119688342168844044039979074),(1812,139103590424733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724366 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16cc04dca8f0025 0x34b2052c53d0b6e 0x22c400940bb8aaa 0x31e00883068187) (w 0xfc01980bb0011 0x37743a8809e8197 0x29b204fca7f14d6 0x2d2404f875b166e)) (q (w 0x238c46b88150e92 0x17c04780110e22 0x45c0e480a480bf 0xcc004804d00be) (w 0x32c2cd803f018e 0xca01fc033042e 0x26a01fc03f0626 0x17e29e88b10456))) (q (q (w 0x300432081010025 0x63c1c981d514c2 0xfc01983d106a2 0x1e3c31f80091162) (w 0x440478d4111c6 0x1643588b568137 0x12453086410bd6 0x26c161891b00ce)) (q (w 0x31c3ef803f0e12 0x1340478d4111c6 0x724008816d010e 0x4a024c0090066) (w 0x3bc048805980f2 0x31c024838d1526 0x238c40a803f0e12 0x21c458804d1a82)))) (q (q (q (w 0x2401981c902da 0xcc1898011011e 0x3342dd80128093 0x256404c8b8e80f3) (w 0x45c026863f00f2 0x12405d805f151e 0x23c0088a7f02da 0x4600480330392)) (q (w 0x7244588c0100b1 0xcc04380810093 0xd44a0404d8012 0xa2c362818f02a6) (w 0x57429483a5000a 0xdf4199808505b6 0x29dc16480fb1ba6 0x1e3c40a88d90c7e))) (q (q (w 0x350446b874911c6 0x1e44ad80f30ffe 0x17c547859b022e 0x1d6c02685550176) (w 0x2454c81c90022 0xfc307808f0066 0x243fd8033042e 0x1601980090392)) (q (w 0x23b2004c4e30025 0xb240ae401186da 0xd625280128067 0xd7c52a8d2f1269) (w 0xd845ef403f86c2 0x1661598a3a809b 0x28a4536824714c5 0x2160ee83d88103))))) (q (q (q (q (w 0xd7459380351601 0xd441a98ca706a2 0xb201ac29b04fa 0x1d9402c402d89f6) (w 0x21e1b5827480b3 0x2fa2047c34d1b31 0x84c11b82350d52 0xcfc11d409193de)) (q (w 0xd8c52f409983ba 0x9d400380748137 0x1d940f28a3a80eb 0x15f40178602813f) (w 0x9d2017ccf30dc6 0x195465f409f813e 0x2982052c54f1b32 0x2960528a39007a))) (q (q (w 0x324023812f0131 0x18c40278d9107ca 0xd7c00f40c78bce 0x31c51d893116ca) (w 0x27c05283b90632 0x1d413a876b010e 0x1954342802e80eb 0x1ec454402f8dde)) (q (w 0x29dc04089d3006a 0xc6432a8cbf0eca 0x1c37781fb1b32 0x2a642a7858b0b02) (w 0x1d428380590926 0xd6043876b04ea 0x270202cc0d31499 0x79418c8a2d0306)))) (q (q (q (w 0x1d601a800700b2 0x1d7c52b812714c5 0x70400e891480f7 0x17c3ee8a1f0c56) (w 0x2934403840f1b3e 0x1ec0ee809905e2 0x364437983e50192 0x1ee1b08007009e)) (q (w 0xd12043c2dd0245 0x21c004407b80f6 0xd12043c2610276 0x298a03dc07b05ee) (w 0x1ec1a0409f8132 0x292a03ac03500ea 0x23c4e2802f069e 0x16452b854f0632))) (q (q (w 0x1bbc14d824b000e 0xc6c0d78012805f 0x1d401a802f04c2 0xd043af8a56805f) (w 0xbe0438035005e 0x954354806300b9 0x1cfc175806b0e5a 0x4c34584e3164e)) (q (w 0xc6c377800704c2 0xf601e8a4a80bb 0xfc0038a4d0132 0x3644064836b07ca) (w 0x172031ca2d009e 0x18c03ac26f0772 0x324149809e80f7 0x36442db85b307ca)))))) (q (q (q (q (q (w 0x29b41af80bd009e 0x1c03d89411476 0x292a031c36b00c6 0x366450d8655014e) (w 0xd0406a854f03f6 0x24d42cb8341011e 0x1d603a807b8a9e 0x2f6c3728cfb12b5)) (q (w 0x2004348878b0e7e 0x81c01b815b14c6 0xc641f4801313a6 0x165c1a086ef0636) (w 0x1d44a083db14da 0xdac03d8705000e 0xbe01a802f00c6 0x178c2ee84e300e5))) (q (q (w 0x18e2a481bd006f 0x1d6017803514a6 0x4a03dcbf70285 0x4e101801504ce) (w 0xb439686a900c1 0x73c0f580250e7e 0x16dc51b8af90182 0x1a2c01b85d90b66)) (q (w 0x962a4801300e6 0x20140ea81dd0135 0x24641dc82b100d6 0x1af4151813280c3) (w 0x23e04886a9139e 0xa8c09982f9139d 0x1b9c04782ed0d82 0x434169408f8d16)))) (q (q (q (w 0x354030409181de 0x1ec0128091011e 0x1a2c593839f05d6 0x64c0e385d912ae) (w 0xdc2db85b900e6 0x24f41af83b90026 0x294c03a80258a92 0xbc2218035005e)) (q (w 0x27aa017c02f14fa 0xd64ed89df0b1a 0xde0b2867f003d 0x62a030c0770a75) (w 0x1d60458383035a 0x145c149834b1b05 0x163c51b81e719ca 0xac372872b127a))) (q (q (w 0x2bdc3428cf30706 0x1de4f485230dee 0x179c3188047139d 0xb41f28a690626) (w 0x9ac67285170192 0x28dc57c84fb03ce 0x11e01789e90a46 0x140403dc579191d)) (q (w 0x1294266892d088a 0xc0468f80ef1286 0x5bc40a88510096 0x32445488a7150e) (w 0x18f41f580a70bfa 0x29bc54c85231662 0x163c49e81bb03ba 0x1c24164802f13d2))))) (q (q (q (q (w 0x24b2045c16514d2 0x23e6c185350af2 0x355c0bc819d1231 0x4b404780ef0696) (w 0x2c9413c80dd02de 0x59453487090116 0x273c1d485a50592 0xc4c33e8a7d12ae)) (q (w 0x7446c081bb00ea 0x11c2c7893d0706 0x29ec079807714be 0x11e529802f13d2) (w 0x11a03ac02f1539 0x122023ca53142a 0xbc4f480470a92 0x278442a8292808f))) (q (q (w 0x360c2198319018e 0x384022810b1a1e 0x13ec0278d911a4a 0x163c2c889db13d6) (w 0x8842a787051252 0x11c195802f13be 0xdc4f0404980ea 0xc6432a89b9009f)) (q (w 0x79401a8d9913da 0xcac2a780750092 0xd601780470442 0x224026801f02e5) (w 0x884093805d13c2 0x21c1b5832b13da 0xbe0178047006a 0xb628d8ce50059)))) (q (q (q (w 0x303201ac1f70701 0x5f40c88a5f0792 0x14d420b80530db6 0x13ec5348a250a66) (w 0x6cc084852303ce 0x145c2028a5e808f 0x30346234049806e 0x1b6c1a88ba10256)) (q (w 0x14d4023809d06de 0x13ec08481b31876 0x1482023c52303ce 0x297c02b868506de) (w 0x255c1d48ddd077e 0x2a74024892d008e 0x27a449e8af910aa 0x79c27d8a69139e))) (q (q (w 0x294c65c8523146e 0x185c20d823e808f 0xfb41f386c904e2 0x202459c85131722) (w 0xa1c106880f115a 0x29ea024c0d50592 0x1241a88af706d2 0x97c103863714be)) (q (w 0x29bc0178047153a 0x273c5298a25127a 0xb2023ca7d14d2 0x2be429181e709f6) (w 0x29c52f402d946e 0x24f401680d5001a 0x29ea016c9e9144a 0x2a740168049942a))))))) (q (q (q (q (q (q (w 0x27a41898a53008e 0x1d4401a8956805b 0x1e2c5a48ddd0752 0x2a7431b820d1002) (w 0x24f41b48a25139e 0x29a40e4805f146e 0xb400d8a7b14fa 0x15246b2403593d2)) (q (w 0x23743ac40478392 0xbfc0ff86210d2e 0x1c7402389570752 0x23cc2f5864114fa) (w 0x2d44008a5f0f16 0xb243848a9d041a 0x28dc18989cf006a 0x72453d805f06d2))) (q (q (w 0x27a401685490036 0x329400dca25127a 0xd60128a7c805b 0xd4023c45f14f5) (w 0x6e0168a530036 0x6c09b803714bd 0x33d465b402d939e 0x195c06286850d82)) (q (w 0x28dc06a802314be 0x27a400d893d005a 0x2a744e78a6914fa 0xc4c53e8a531972) (w 0x8e529827513d2 0x2b6c65b82771969 0x1c242a68109081a 0x43c506402d833e)))) (q (q (q (w 0x67c0d384fb0df2 0x3bc1ad8330806b 0x1e2c17f830103fe 0x35452f8d7b1002) (w 0x29ec01a8a37001a 0x273c16483a90eba 0x1c24325854d127a 0x10c453e802d12ae)) (q (w 0x8c4f48a9d14a6 0x1ba408840358036 0x153408682570662 0xd201bc4310e12) (w 0x294c53e80370eca 0x8e00d8023005a 0x8a00dc01b0b3a 0x6c4f48443004a))) (q (q (w 0x1b94030401b94fa 0x303461d892d0db6 0x7445f280c50d0a 0xe8c40f40238706) (w 0xa1400f828104b6 0x38a452f847f0c62 0x29bc53d8d2f146e 0x27a418989cf029e)) (q (w 0x294c3ae8a9d0036 0x1de2012ca6914fa 0x92016c0f701e2 0x18c00d402585aa) (w 0x6c0318024806b 0x294c13a8a9c804b 0x7740518918806f 0x8c4968a5f09ba))))) (q (q (q (q (w 0x6c01781d117ca 0x34bc51b8109004a 0x289453e8cb90036 0x294a011c03714a6) (w 0x1d62011c023026a 0x10c34f84cf1c42 0x2c9403d40439186 0x1334496844502de)) (q (w 0x21240778043094a 0xdb468f82e50602 0x203c42688f70192 0xfac04280a70096) (w 0xea42d281dd0c7a 0x273c53e8a5f0592 0xe0c0e88a37001a 0xbc2918d2f0626))) (q (q (w 0x1c243078a6f1416 0x12400d81bb004a 0xdc011895713d2 0xd416a8a2514a6) (w 0x1c43568c7a8047 0x7440068cd11b02 0x10c42a68d2f0706 0x1d7453d81350c96)) (q (w 0x8c012801b14fa 0xe4506400d94a6 0x192c00681b1086a 0x8c2a6819f0862) (w 0x464536400d804a 0x8e3b584928037 0x963b581fb0925 0x278c6cc8655009d)))) (q (q (q (w 0x153c0b98311000e 0xcac4f6832b06d6 0xbac056806a806b 0x48428b8745093e) (w 0xcac003868b0bf6 0xde379851b01d2 0x360c02980170046 0x13ec68781cd00a2)) (q (w 0xd42a78705000e 0x5e134810906d6 0x21445488ad00d1 0x28ec4e98a630102) (w 0x1d945368a771452 0xd4003862b0caa 0x8a00bc01706d6 0xd42a780171b32))) (q (q (w 0xefc5ed40178632 0x256c5318941040e 0x19543b28a6d13a6 0x1c66d8d990632) (w 0xd401184fb0a9e 0xa12011c01706d6 0x274c4ad8a6313fa 0x19543b28a6d1476)) (q (w 0x1c6cc83190c56 0x5c1b580350a9e 0x1d9401a40178046 0x5e01a801707e2) (w 0x1f4029803704dd 0x17a468780511b06 0x153c382800709f6 0x277c1b58a570212)))))) (q (q (q (q (q (w 0x8e19580170156 0x19544e2825f1495 0x29342a78d990632 0x8c516826f000e) (w 0x295c50d89df06d6 0x8e00b832b0156 0x13ec2a783c500bd 0xe4c01e40358de6)) (q (w 0x27146ee880f163e 0x277c18c839f007e 0xd452b8a4d12a2 0x5ca01ac32b000e) (w 0x276c09389e104be 0x27644f189ed13be 0x17201bc32b000e 0xcac0038a4d00b2))) (q (q (w 0x292c04381608073 0x2a1c3ee84f5004e 0x37744078811163e 0x366432a82c90732) (w 0x372448540278a9e 0x91c45487df003a 0x26fc4e089c703ba 0x195401c8027138a)) (q (w 0x153c6cc83190c56 0x8c01a803704de 0x106200ec36b002e 0x22a44508b4900d2) (w 0x295c093808114c6 0x745368a771476 0x5c011836b006a 0xcac6614017800e)))) (q (q (q (w 0x5c21f852302b2 0x740128016803b 0x252c1d48284803b 0xc6467d86311372) (w 0xdac4ed86d713c2 0x277c060840f024e 0x1c1400389e313da 0x2f6c4ad40238656)) (q (w 0x1b5c531826519f6 0x30420781271476 0x1d7c5368a57040e 0x7ec1a08705000e) (w 0xdac00b801d0046 0xd0401183190902 0x3400b81fb003a 0x136c06c400d805e))) (q (q (w 0xa34522401788de 0x34186401d801a 0x178c11e8ce88047 0x2c0234025819a) (w 0x9e54e800d148a 0x27a2017c1410355 0x72c48c403588be 0x2c7c3dd8033011a)) (q (w 0x186c407881301a2 0x255c07d83a9152a 0x2ec1b4859b02fe 0x7240108a8f14f6) (w 0x345228a6f1416 0x745298555004e 0x87448c4021927a 0x29140da81c712ae))))) (q (q (q (q (w 0x9c00e8a53001a 0xdc1aa8442806f 0x8649e802113d2 0xde00e8a53139e) (w 0x39c2f1809704b9 0x3a4018821b151e 0x9c01b81bd0506 0xc600e8a530aaa)) (q (w 0x8600e802114a5 0x24b408a82590735 0x155454780e7004a 0xed407481ef037a) (w 0x840de835514f6 0x294c4e7800d0062 0x24b2010ca7d003a 0x42012c17f005e))) (q (q (w 0xe8c1e887e506a2 0x1e3c1808033071a 0x14a4100887b102a 0x2cc27782c9173e) (w 0x29a41d988fa8023 0x1b0434b86410eb2 0x138c01386870d7a 0x2da017c01d14a6)) (q (w 0x20243f38b3914ce 0xbc52f8ddb1002 0x1eac07f871d0746 0x642cd80110296) (w 0x24f40de832913d2 0x29bc0ca80b3058e 0x291427782cb1416 0x745298027001a)))) (q (q (q (w 0x83c3eb40318592 0x18ac320822f14d2 0x1af436082fd0d2e 0x345228687005e) (w 0x7452984e3004e 0xbc1298a5e805f 0x19c38e8031054e 0x642cd80110296)) (q (w 0x24f40de832913d2 0x29bc0ca80b3058e 0x291427782cb1416 0x745298027001a) (w 0x6241e840118592 0x64008835102ea 0x6f400b813f004a 0x2cc16482c7127a))) (q (q (w 0x34522832913d2 0x2462008c01d14a6 0x5c00880250106 0xb1c49e8129024a) (w 0x2cc164801d14a6 0x34522832913d2 0x5e0de84648023 0x400b811f0021)) (q (w 0x2894163893d14fa 0x273c164801d14a6 0x29140108a370166 0xc4c4f44001801a) (w 0x1d7c1db40118ebe 0x4453d401793d2 0x40068a450016 0x16744f4400194fa)))))))) (q (q (q (q (q (q (w 0x40118a7b0ebe 0x653e801d14a6 0x276a008c32b13c1 0xb240cc40198656) (w 0x74195894a803b 0x8e54780788043 0x96000800d0289 0x15f2011c0230bb9)) (q (w 0x8a013ccf30dc6 0x4dc53140238aa6 0x195403f402f9452 0x472018c297026e) (w 0x41d6875d028a 0x3416f83bd001a 0xde1b580008067 0x59436d8c0b003d))) (q (q (w 0x47416286610e32 0xcac05f8221075a 0x6a01ccaa90002 0xd0200dc001000e) (w 0x8a012c001004a 0x8840108023836a 0xf6000800d05be 0x743af802312b5)) (q (w 0x3416f803d0036 0x120200ec7310002 0xcac0b9803d8632 0xdc0008025003a) (w 0x760068033029a 0x2552012cacb091d 0x40038a59027a 0xc40b2800d05be)))) (q (q (q (w 0x33c436f867d06a2 0xd540908b190a42 0xd0405482ab0072 0x340a685530de6) (w 0xb12018c0370002 0xcac11083ad055a 0x1d7c01740398002 0xe4c012895a805f)) (q (w 0x6c1b0802f003e 0xc439880230072 0x53416f8001006e 0x7e00e800d0066) (w 0x1b7c192803d0681 0x74c18c89bf0302 0xcc0a6801d003e 0xd0200ec001001a))) (q (q (w 0x645b28183068a 0xcc0a6801d1462 0x660068001000e 0x158409d823d0011) (w 0x1c6436d86df057e 0xcac2b082451252 0x2cc1648021058e 0x53401b82df0032)) (q (w 0x1954110800d0066 0x40e980010de2 0x229c10480da8013 0x33c06b83171142) (w 0x77412385e70b26 0x4413180a707d6 0x15c411086370012 0xb7c00c80b30002))))) (q (q (q (q (w 0x152004c00d006e 0x19543788a770126 0x243af8637083a 0x3d43bf80010166) (w 0x1940a588c3032a 0xdc27782c90596 0x2a6400682df0032 0xc00d875f14c6)) (q (w 0x6400482df0166 0x63400d4011801a 0x2401b80030022 0xe00682df0032) (w 0x64059875f0011 0xc20c800d05be 0xd0c1d640038002 0xb7c05980010656))) (q (q (w 0x2bc3b58019001a 0x6400682df0166 0xb1c49289288013 0x2fc18c89b90592) (w 0x3416f80190166 0x2400080030656 0x4400183388023 0x3416f80190166)) (q (w 0x2cc3af80108007 0x6e00682df0032 0x274c08389251281 0xb7c00c84ef0166) (w 0xc18c8011001a 0x1400d80010012 0x1bc0cf80448003 0xc69a837a8007)))) (q (q (q (w 0x41f74003886a 0x58c00081688013 0x2c174400d8002 0x2e000800d02c6) (w 0x40f682bb004d 0x2e3af800a801b 0x2c008c00513d1 0x252005c001042e)) (q (w 0x1e2c0d240198002 0x760028a7c8037 0x2e00083ef0016 0x114582810b0a6d) (w 0x1410b89e8803f 0x2d82010c00104ea 0x82011c0010016 0x1451b40218012))) (q (q (w 0x37a011c00b0046 0x40c240258002 0xbe000821e804f 0xb62018c00104f5) (w 0x405840338002 0xe600081fc806f 0xa201ec0010481 0x40f840298002)) (q (w 0x10e000831e807f 0x58a020c0010081 0x400740458002 0x60008216801f) (w 0x294a006c00d0089 0xdc0224047800a 0x9401f8254806f 0xec2f98299004e)))))) (q (q (q (q (w 0x24023845500da 0x9e2a48dc8804b 0x30e460684170389 0xf1c07786cb06a2) (w 0x2d24417830505fe 0x8bc3eb87dd0f16 0x9c48c82b100ce 0x28944ab8637032e)) (q (w 0x152407e8005127a 0x81c1cc8025008e 0x2cc1748009006e 0x3402280210046) (w 0x3600080090022 0x34008c0090039 0x40028034801b 0x81c00d401d8012))) (q (q (w 0x3600e800c8037 0x845268007008d 0x7a40204007801a 0x29a2005c00b001e) (w 0x17cc093800b000a 0x114059868505d2 0x3453e80230ebe 0x27a400280070012)) (q (w 0x1e00080050012 0x273a005c02d0171 0x1e00380050012 0x922006c0431449) (w 0xe4003400f8262 0x409a8046800f 0x2452f401d8012 0xa003c007000a)))) (q (q (q (w 0x30a001c5490c96 0xbc0de8b27002a 0x2c3f240218a92 0x4e2a480128017) (w 0x28400d841700b5 0x1b940198829003e 0x1cfc0158149078e 0x2c9c345803d06a2)) (q (w 0xc534801300e6 0xac42a480150042 0x5600480271232 0x20ac3c5800f0015) (w 0xf1c0ec81df1052 0xa41a8827d0462 0x28940098073164e 0x24f40cd82b1002a))) (q (q (w 0x9c0108a6f1232 0x5dc1cc801d0012 0x3e2a480fc8017 0x18c4006800314d1) (w 0x255c4e7800b0c7a 0x64004800f0072 0x1c00e80450062 0x1416f875f1532)) (w 0x400489e88007 0x5a001c003000a 0x2400280030002 0x22))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z4088,Z941,Z941⟩,Z1753,Z2586⟩,⟨⟨Z284,Z3742,Z284,Z284⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨(R Z534 u12 12),Z3896,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨⟨Z749,Z4020,Z749,Z749⟩,Z1541,Z2330,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4108,Z989,Z989⟩,Z1775,Z2642⟩,⟨⟨(R Z352 u69 69),Z3775,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,(R u101 Z1941 101),(R Z2830 u56 56)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3941,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 (R u76 Z1434 76) 92),(R Z2169 u110 110),(R u57 Z3112 57)⟩,⟨⟨Z791,Z4037,Z791,Z791⟩,Z1565,Z2388,Z3408⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1048 21),Z4126,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1819,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),(R u101 Z1996 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z648,(R Z3960 u127 127),Z648,Z648⟩,Z1470,Z2252,(R Z3206 u128 128)⟩,⟨⟨Z818,Z4054,Z818,Z818⟩,(R u64 Z1621 64),(R Z2429 u127 127),Z3470⟩⟩,⟨⟨⟨Z151,Z3689,Z151,Z151⟩,⟨(R u21 Z1082 21),Z4146,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1874 37),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z489 76),Z3863,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1293,(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨⟨Z694,Z3985,Z694,Z694⟩,Z1513,(R u76 Z2268 76),(R u64 Z3270 64)⟩,⟨⟨Z901,Z4071,Z901,Z901⟩,(R u101 (R u65 Z1703 65) 101),(R Z2486 u128 128),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z946,Z4094,Z946,Z946⟩,Z1757,Z2591⟩,⟨⟨(R Z296 u69 69),Z3749,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z545 76),Z3901,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1393,Z2135,(R u121 Z3039 121)⟩,⟨⟨Z766,Z4024,Z766,Z766⟩,Z1546,Z2339,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z4113 u127 127),Z1001,Z1001⟩,Z1791,Z2646⟩,⟨⟨Z377,Z3783,Z377,Z377⟩,Z1190,(R u37 Z1960 37),(R Z2858 u127 127)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z3946,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u92 Z1438 92),(R (R Z2193 u44 44) u59 59),Z3129⟩,⟨⟨(R Z802 u12 12),Z4041,(R Z802 u12 12),(R Z802 u12 12)⟩,Z1572,Z2395,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4132 u127 127),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1843 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,(R u57 Z1239 57),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R Z668 u69 69),Z3965,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1487 85),(R u76 Z2256 76),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u76 Z822 76),Z4058,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u92 Z1633 92),(R Z2434 u127 127),Z3491⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3710,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1102,Z4151,Z1102,Z1102⟩,(R u37 Z1880 37),Z2697⟩,⟨⟨(R u76 Z498 76),Z3870,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2054 120),(R u121 Z2942 121)⟩,⟨⟨Z703,Z3995,Z703,Z703⟩,Z1519,(R u37 Z2278 37),(R u64 Z3277 64)⟩,⟨⟨Z908,Z4076,Z908,Z908⟩,Z1724,Z2511,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4100,Z962,Z962⟩,Z1761,Z2610⟩,⟨⟨Z309,Z3757,Z309,Z309⟩,(R u21 Z1145 21),(R u37 Z1913 37),Z2796⟩,⟨⟨Z555,Z3905,Z555,Z555⟩,(R u92 Z1425 92),(R Z2142 u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,Z1556,Z2345,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1015 u28 28),Z4117,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1799,Z2651⟩,⟨⟨Z405,Z3789,Z405,Z405⟩,Z1199,(R u37 Z1971 37),(R u120 Z2895 120)⟩,⟨⟨Z621,Z3950,Z621,Z621⟩,Z1447,Z2217,Z3158⟩,⟨⟨(R u76 Z808 76),Z4045,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1587,Z2406,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1066 85),Z4136,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1855,Z2682⟩,⟨⟨Z476,Z3840,Z476,Z476⟩,(R u57 Z1251 57),Z2029,(R u121 Z2930 121)⟩,⟨⟨Z677,Z3972,Z677,Z677⟩,Z1500,Z2260,(R u64 Z3220 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4063,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1656 u128 128),(R u64 Z2451 64),Z3501⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3716,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1107 85),Z4157,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z524,Z3875,Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2070 57),(R u121 Z2974 121)⟩,⟨⟨(R Z721 u110 110),Z4003,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1527,(R u37 Z2290 37),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z927,Z4080,Z927,Z927⟩,Z1729,Z2557,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4104,Z972,Z972⟩,Z1770,(R Z2619 u59 59)⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2823⟩,⟨⟨(R u76 Z593 76),Z3915,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u92 (R u76 Z1430 76) 92),(R Z2165 u110 110),(R Z3099 u128 128)⟩,⟨⟨Z781,(R Z4033 u127 127),Z781,Z781⟩,Z1560,Z2353,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z4122,Z1038,Z1038⟩,Z1811,Z2661⟩,⟨⟨(R u1 Z420 1),Z3811,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z3954,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1458 21),Z2221,(R u64 Z3173 64)⟩,⟨⟨(R u76 Z814 76),Z4050,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1606,Z2415,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1077 21),Z4141,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1868,(R u120 Z2686 120)⟩,⟨⟨(R Z480 u12 12),Z3859,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u121 Z1271 121),(R u120 Z2043 120),(R u121 Z2934 121)⟩,⟨⟨Z684,Z3979,Z684,Z684⟩,Z1507,(R u76 Z2264 76),(R Z3237 u59 59)⟩,⟨⟨Z896,Z4067,Z896,Z896⟩,(R u37 (R u1 Z1677 1) 37),Z2470,Z3509⟩⟩,⟨⟨⟨Z261,Z3722,Z261,Z261⟩,⟨(R u85 Z1111 85),(R Z4161 u127 127),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3885,Z530,Z530⟩,Z1353,(R u57 Z2083 57),(R u121 Z2978 121)⟩,⟨⟨Z736,(R Z4015 u127 127),Z736,Z736⟩,Z1536,(R u101 Z2317 101),Z3321⟩,⟨⟨(R Z932 u81 81),Z4084,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1749,(R Z2565 u58 58),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z4089,Z943,Z943⟩,Z1754,Z2588⟩,⟨⟨Z288,Z3745,Z288,Z288⟩,(R u21 Z1132 21),Z1905,(R Z2777 u56 56)⟩,⟨⟨(R u76 Z539 76),Z3897,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨Z751,Z4021,Z751,Z751⟩,Z1542,Z2333,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z4109,Z990,Z990⟩,Z1782,Z2643⟩,⟨⟨Z370,Z3776,Z370,Z370⟩,Z1182,(R Z1957 u110 110),(R u120 Z2838 120)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3943,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1435 92),Z2170,(R u57 Z3117 57)⟩,⟨⟨Z792,Z4038,Z792,Z792⟩,Z1566,Z2389,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1049 21),Z4128,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1822,Z2675⟩,⟨⟨(R u65 Z449 65),Z3821,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1228 120),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨⟨Z654,Z3961,Z654,Z654⟩,(R u85 Z1475 85),(R u76 Z2253 76),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z819,Z4055,Z819,Z819⟩,(R u64 Z1622 64),(R Z2431 u127 127),Z3471⟩⟩,⟨⟨⟨Z153,Z3696,Z153,Z153⟩,⟨(R u21 Z1083 21),(R Z4147 u127 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1875 37),(R u120 Z2691 120)⟩,⟨⟨Z492,Z3864,Z492,Z492⟩,Z1294,(R u120 Z2051 120),(R u121 Z2939 121)⟩,⟨⟨Z695,Z3987,Z695,Z695⟩,Z1514,(R u76 Z2269 76),(R u64 Z3271 64)⟩,⟨⟨Z903,Z4072,Z903,Z903⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2487 u110 110) u128 128),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z4097,Z954,Z954⟩,Z1758,Z2592⟩,⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1910 37),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z547 76),Z3902,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 Z1421 92),(R (R Z2138 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1547,Z2340,Z3337⟩⟩,⟨⟨⟨Z61,Z3615,Z61,Z61⟩,⟨(R Z1011 u28 28),Z4114,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1796,Z2647⟩,⟨⟨Z396,Z3784,Z396,Z396⟩,Z1193,(R u37 Z1961 37),(R u120 Z2886 120)⟩,⟨⟨(R u76 Z613 76),Z3947,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 (R u76 Z1439 76) 92),(R (R Z2194 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z804 76),Z4042,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1573,Z2399,Z3445⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1060 85),Z4133,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1844 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,(R u57 Z1242 57),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R Z669 u69 69),Z3966,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2257,(R u64 Z3214 64)⟩,⟨⟨Z823,Z4059,Z823,Z823⟩,Z1635,Z2435,Z3495⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3712,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u85 Z1103 85),Z4152,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1885 37),Z2700⟩,⟨⟨(R u76 Z500 76),Z3871,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨⟨Z709,Z3997,Z709,Z709⟩,Z1523,(R u37 Z2284 37),(R u64 Z3280 64)⟩,⟨⟨Z922,Z4077,Z922,Z922⟩,Z1726,(R u121 Z2516 121),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z4101 u127 127),Z967,Z967⟩,Z1762,(R Z2615 u59 59)⟩,⟨⟨(R Z326 u5 5),Z3762,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1154,(R u37 Z1914 37),Z2797⟩,⟨⟨Z558,Z3910,Z558,Z558⟩,(R u92 (R u76 Z1426 76) 92),(R (R Z2143 u44 44) u58 58),(R u92 Z3087 92)⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,Z1557,Z2346,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z4118,Z1018,Z1018⟩,Z1800,Z2655⟩,⟨⟨(R u1 Z408 1),Z3791,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u120 Z2897 120)⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R u21 Z1449 21),Z2218,(R u64 Z3161 64)⟩,⟨⟨(R u76 Z809 76),Z4047,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1591,Z2409,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1068 85),Z4138,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1857,Z2683⟩,⟨⟨Z477,Z3841,Z477,Z477⟩,Z1256,(R Z2032 u56 56),(R u121 Z2931 121)⟩,⟨⟨Z678,Z3973,Z678,Z678⟩,Z1501,Z2261,(R u64 Z3221 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4064 u127 127),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1659,(R Z2457 u44 44),Z3505⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3718,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u85 Z1108 85),Z4158,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z525,Z3880,Z525,Z525⟩,(R u92 Z1325 92),(R u57 Z2074 57),(R u121 Z2975 121)⟩,⟨⟨(R Z722 u110 110),Z4006,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1529,(R u37 Z2296 37),Z3317⟩,⟨⟨Z929,Z4081,Z929,Z929⟩,Z1732,Z2560,Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3598,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z980,Z4105,Z980,Z980⟩,Z1771,Z2630⟩,⟨⟨Z343,Z3769,Z343,Z343⟩,(R u85 Z1166 85),(R u101 Z1935 101),Z2824⟩,⟨⟨(R u76 Z596 76),Z3916,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u92 Z1431 92),(R Z2166 u110 110),Z3105⟩,⟨⟨Z785,Z4034,Z785,Z785⟩,Z1561,Z2382,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1044 21),(R Z4123 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1813,Z2662⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u120 Z2908 120)⟩,⟨⟨(R Z644 u5 5),Z3956,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1461 21),Z2222,(R u64 Z3174 64)⟩,⟨⟨(R u76 Z815 76),Z4051,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1608,Z2417,Z3465⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,⟨(R u21 Z1078 21),Z4142,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1869,Z2687⟩,⟨⟨(R Z481 u12 12),Z3860,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u121 Z1274 121),(R u120 Z2045 120),(R u121 Z2935 121)⟩,⟨⟨Z687,(R Z3980 u127 127),Z687,Z687⟩,Z1510,(R u76 Z2265 76),(R u64 Z3265 64)⟩,⟨⟨Z897,Z4068,Z897,Z897⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2482 u110 110) u128 128),Z3510⟩⟩,⟨⟨⟨Z262,Z3724,Z262,Z262⟩,⟨(R u85 Z1112 85),Z4165,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,Z1355,(R u121 Z2093 121),(R u121 Z2979 121)⟩,⟨⟨Z741,Z4017,Z741,Z741⟩,Z1537,(R u101 Z2320 101),Z3322⟩,⟨⟨(R Z933 u81 81),Z4085,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1750,(R Z2566 u58 58),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z944,Z4090,Z944,Z944⟩,Z1755,Z2589⟩,⟨⟨Z291,Z3746,Z291,Z291⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z542 76),Z3898,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1366 u28 28) u59 59),Z2112,(R u121 Z3028 121)⟩,⟨⟨Z757,Z4022,Z757,Z757⟩,Z1544,Z2335,Z3330⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3612,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z4111,Z992,Z992⟩,Z1785,Z2644⟩,⟨⟨Z375,Z3780,Z375,Z375⟩,Z1187,Z1958,(R u120 Z2839 120)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z3944,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 (R u76 Z1436 76) 92),Z2188,(R u57 Z3118 57)⟩,⟨⟨(R Z798 u12 12),Z4039,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1570,Z2392,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1050 21),Z4130,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R Z1839 u44 44),Z2676⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R Z665 u69 69),Z3963,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),Z2254,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u76 Z820 76),Z4056,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u64 Z1626 64),(R Z2432 u127 127),Z3488⟩⟩,⟨⟨⟨Z157,Z3707,Z157,Z157⟩,⟨(R u21 Z1084 21),Z4148,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u37 Z1876 37),(R u120 Z2692 120)⟩,⟨⟨(R u76 Z496 76),Z3866,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1296,Z2052,(R u121 Z2940 121)⟩,⟨⟨Z697,Z3990,Z697,Z697⟩,Z1517,Z2270,(R u64 Z3274 64)⟩,⟨⟨Z904,Z4073,Z904,Z904⟩,Z1712,Z2488,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4098,Z956,Z956⟩,Z1759,Z2593⟩,⟨⟨Z305,Z3754,Z305,Z305⟩,(R u21 Z1143 21),(R u37 Z1911 37),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z548 76),Z3903,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2140 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1553,Z2341,Z3338⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u28 28),Z4115,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1797,Z2649⟩,⟨⟨Z401,Z3786,Z401,Z401⟩,Z1194,(R u37 Z1969 37),(R u120 Z2888 120)⟩,⟨⟨Z618,Z3948,Z618,Z618⟩,(R u92 (R u76 Z1440 76) 92),(R (R Z2195 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z806,Z4043,Z806,Z806⟩,Z1577,Z2400,Z3446⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1062 85),Z4134,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1845,(R u120 Z2680 120)⟩,⟨⟨Z466,Z3833,Z466,Z466⟩,(R u57 Z1245 57),Z2016,(R u57 Z2928 57)⟩,⟨⟨(R Z670 u69 69),Z3967,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),(R u76 Z2258 76),(R u64 Z3215 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4060,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u92 Z1643 92),(R u64 Z2438 64),Z3496⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3713,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1104 85),(R Z4153 u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z501 76),Z3872,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1312 u28 28) u58 58),Z2064,(R u121 Z2945 121)⟩,⟨⟨(R Z719 u110 110),Z3999,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1524,(R u37 Z2285 37),(R u64 Z3283 64)⟩,⟨⟨Z924,(R Z4078 u127 127),Z924,Z924⟩,Z1727,Z2541,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z4102 u127 127),Z969,Z969⟩,Z1763,(R Z2616 u59 59)⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,(R u85 Z1156 85),(R u37 Z1915 37),Z2804⟩,⟨⟨Z564,Z3911,Z564,Z564⟩,(R u92 Z1427 92),Z2158,(R u92 Z3088 92)⟩,⟨⟨Z779,Z4031,Z779,Z779⟩,Z1558,Z2347,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1020 92),Z4119,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1801,Z2656⟩,⟨⟨(R u1 Z414 1),Z3792,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1215 120),(R u37 Z1973 37),(R u120 Z2898 120)⟩,⟨⟨(R Z640 u5 5),Z3952,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1452 21),Z2219,(R u64 Z3162 64)⟩,⟨⟨(R u76 Z810 76),Z4048,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1596,Z2412,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4139,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,Z1865,(R u120 Z2684 120)⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,(R u121 Z1265 121),(R Z2035 u56 56),(R u121 Z2932 121)⟩,⟨⟨Z681,Z3974,Z681,Z681⟩,Z1503,(R u76 Z2262 76),Z3227⟩,⟨⟨Z883,Z4065,Z883,Z883⟩,(R u37 (R u1 Z1666 1) 37),Z2466,Z3506⟩⟩,⟨⟨⟨Z190,Z3719,Z190,Z190⟩,⟨(R u85 Z1109 85),Z4159,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,Z1339,(R u57 Z2076 57),(R u121 Z2976 121)⟩,⟨⟨(R Z723 u110 110),Z4011,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1530,Z2299,Z3318⟩,⟨⟨(R Z930 u81 81),Z4082,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1734,(R Z2562 u58 58),Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨Z981,Z4106,Z981,Z981⟩,Z1773,Z2639⟩,⟨⟨Z344,Z3773,Z344,Z344⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R Z2827 u56 56)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z3917 u127 127),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1432 76) 92),Z2167,(R u57 Z3106 57)⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,Z1562,Z2383,Z3399⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R u21 Z1045 21),Z4124,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1814,Z2663⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1223 120),(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z645,Z3958,Z645,Z645⟩,(R u21 Z1462 21),Z2250,(R Z3183 u58 58)⟩,⟨⟨(R u76 Z816 76),Z4052,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u64 Z1610 64),Z2421,Z3467⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R u21 Z1080 21),Z4143,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1870,Z2688⟩,⟨⟨(R u76 Z486 76),Z3861,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1282 u81 81),(R u120 Z2047 120),(R u121 Z2936 121)⟩,⟨⟨Z690,Z3981,Z690,Z690⟩,Z1511,Z2266,(R u64 Z3267 64)⟩,⟨⟨Z898,Z4069,Z898,Z898⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2484 u110 110) u128 128),Z3512⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3733,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1129,(R Z4166 u127 127),Z1129,Z1129⟩,(R u101 Z1898 101),Z2753⟩,⟨⟨Z532,Z3887,Z532,Z532⟩,Z1358,(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨⟨Z747,Z4018,Z747,Z747⟩,Z1539,(R u101 Z2322 101),Z3323⟩,⟨⟨(R Z934 u81 81),Z4086,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1751,(R Z2567 u58 58),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z945,Z4092,Z945,Z945⟩,Z1756,Z2590⟩,⟨⟨(R Z294 u69 69),Z3747,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z543 76),Z3900,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1367 u59 59),Z2117,(R u121 Z3029 121)⟩,⟨⟨Z763,Z4023,Z763,Z763⟩,Z1545,Z2336,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z4112,Z995,Z995⟩,Z1788,Z2645⟩,⟨⟨Z376,Z3782,Z376,Z376⟩,Z1188,(R u37 Z1959 37),(R u120 Z2842 120)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3945,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u92 (R u76 Z1437 76) 92),(R (R Z2191 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R Z800 u12 12),Z4040,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1571,Z2394,Z3424⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1057 21),Z4131,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z1842 u44 44),Z2677⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,Z1235,(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨⟨(R Z666 u69 69),Z3964,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1482 85),Z2255,(R Z3209 u110 110)⟩,⟨⟨(R u76 Z821 76),Z4057,(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1627 u28 28),(R Z2433 u127 127),Z3489⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨(R u21 Z1085 21),Z4149,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1879 37),Z2693⟩,⟨⟨(R u76 Z497 76),Z3868,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1305,(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨Z700,Z3993,Z700,Z700⟩,Z1518,Z2276,(R u64 Z3276 64)⟩,⟨⟨Z906,Z4074,Z906,Z906⟩,Z1723,(R u57 Z2490 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4099,Z959,Z959⟩,Z1760,Z2594⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,(R u21 Z1144 21),(R u37 Z1912 37),(R u120 Z2795 120)⟩,⟨⟨Z554,Z3904,Z554,Z554⟩,(R u92 Z1424 92),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,Z1554,Z2342,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1014 u28 28),Z4116,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1798,Z2650⟩,⟨⟨Z404,Z3787,Z404,Z404⟩,Z1196,(R u37 Z1970 37),(R u120 Z2889 120)⟩,⟨⟨Z619,Z3949,Z619,Z619⟩,(R u92 Z1442 92),(R Z2196 u59 59),(R Z3155 u127 127)⟩,⟨⟨Z807,Z4044,Z807,Z807⟩,Z1582,Z2401,Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1064 85),Z4135,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1854,Z2681⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,(R u57 Z1248 57),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z671,Z3970,Z671,Z671⟩,Z1496,(R u76 Z2259 76),(R u64 Z3219 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4062,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u92 Z1644 92),(R u64 Z2443 64),Z3500⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3715,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1106 85),Z4156,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,(R Z1313 u58 58),(R u57 Z2067 57),(R u121 Z2973 121)⟩,⟨⟨(R Z720 u110 110),Z4001,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1525,(R u37 Z2287 37),(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z925,Z4079,Z925,Z925⟩,Z1728,Z2551,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,Z4103,Z971,Z971⟩,Z1765,(R Z2618 u59 59)⟩,⟨⟨Z334,Z3765,Z334,Z334⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2806⟩,⟨⟨(R u76 Z592 76),Z3913,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u92 (R u76 Z1428 76) 92),(R Z2164 u110 110),(R u92 Z3093 92)⟩,⟨⟨Z780,Z4032,Z780,Z780⟩,Z1559,Z2348,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1024 92),Z4121,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1808,Z2657⟩,⟨⟨(R u1 Z417 1),Z3810,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1217 120),(R u37 Z1974 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z642 u5 5),Z3953,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1456 21),Z2220,Z3168⟩,⟨⟨Z813,(R Z4049 u127 127),Z813,Z813⟩,(R Z1603 u127 127),Z2413,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1076,(R Z4140 u127 127),Z1076,Z1076⟩,Z1866,(R u120 Z2685 120)⟩,⟨⟨Z479,Z3858,Z479,Z479⟩,(R u121 Z1268 121),Z2042,(R u121 Z2933 121)⟩,⟨⟨Z683,Z3978,Z683,Z683⟩,Z1506,Z2263,Z3231⟩,⟨⟨Z894,Z4066,Z894,Z894⟩,(R u37 (R u1 Z1672 1) 37),Z2468,Z3508⟩⟩,⟨⟨⟨Z247,Z3721,Z247,Z247⟩,⟨(R u85 Z1110 85),(R Z4160 u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,Z1341,(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨⟨Z724,Z4013,Z724,Z724⟩,Z1533,(R u101 Z2313 101),Z3319⟩,⟨⟨(R Z931 u81 81),Z4083,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1735,(R Z2563 u58 58),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u81 81),Z4107,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1774,Z2641⟩,⟨⟨Z345,Z3774,Z345,Z345⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R Z2829 u56 56)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z3940,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u92 Z1433 92),(R Z2168 u110 110),(R u57 Z3111 57)⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1563,Z2387,Z3403⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1046 21),Z4125,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1818,Z2667⟩,⟨⟨(R u65 Z437 65),Z3817,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z647,Z3959,Z647,Z647⟩,(R u21 Z1467 21),Z2251,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z817,Z4053,Z817,Z817⟩,(R u64 Z1615 64),Z2426,Z3469⟩⟩,⟨⟨⟨Z147,Z3670,Z147,Z147⟩,⟨(R u21 Z1081 21),Z4145,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1873 37),Z2689⟩,⟨⟨(R u76 Z488 76),Z3862,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1288,Z2048,(R u121 Z2937 121)⟩,⟨⟨Z692,Z3983,Z692,Z692⟩,Z1512,(R u76 Z2267 76),(R u64 Z3268 64)⟩,⟨⟨Z899,Z4070,Z899,Z899⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2485 u110 110) u128 128),Z3515⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3735,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1130 21),(R Z4167 u127 127),(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1901 101),Z2770⟩,⟨⟨(R Z533 u12 12),Z3892,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨⟨Z748,Z4019,Z748,Z748⟩,Z1540,(R Z2325 u110 110),Z3325⟩,⟨⟨Z936,Z4087,Z936,Z936⟩,Z1752,Z2583,Z3560⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
