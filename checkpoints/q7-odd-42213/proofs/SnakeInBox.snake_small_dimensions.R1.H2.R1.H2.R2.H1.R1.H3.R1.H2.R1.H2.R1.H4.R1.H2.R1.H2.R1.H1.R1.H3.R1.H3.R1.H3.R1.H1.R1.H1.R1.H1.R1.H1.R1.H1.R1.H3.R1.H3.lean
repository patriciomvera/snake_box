import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375433) (lf 155655) (lf 155655)) (lf 303139) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 7449747535) (lf 1957999)) (node (node (lf 117108525670547) (lf 2031784) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 120409073868947) (lf 16644882534) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196298414) (lf 139103053652125) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 12101532530700077006856) (lf 130857387475110)) (node (node (lf 112709673787525) (lf 85771570872336) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 14966972559) (lf 140203907735727)) (node (node (lf 47830433718279) (lf 116561118134336) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 119311441764553) (lf 140754603065534)) (node (lf 8117288054694580748428) (lf 141300197728433) (lf 69825364418639) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 26939175854089) (lf 126454038577176) (lf 26939175854089) (lf 26939175854089)) (lf 11216124826914795126800) (lf 101553901283135817486237712) (lf 132507192107185)) (node (node (lf 819738705199775878) (lf 2064579) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557073053) (lf 136903761928345) (lf 141304224686273)) (node (lf 2214830097) (lf 55531042054213) (lf 53332555735073) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 5167947789) (lf 1958123)) (node (node (lf 84672462880915) (lf 1597603) (lf 84672462880915) (lf 84672462880915)) (lf 8855301943827497320592) (lf 8855378520966094717072) (lf 811059)) (node (node (lf 119307280490633) (lf 123159664394326) (lf 119307280490633) (lf 119307280490633)) (lf 4228341815) (lf 53332555767885) (lf 3326211)) (node (lf 53328528744465) (lf 56630151028807) (lf 9445746397716005191888) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 57729259987013) (lf 13208364209916567371814)) (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 5302181903) (lf 69826572574799)) (node (node (lf 7822230220957885309074) (lf 123157382692916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 1153060608667254972)) (node (node (lf 119859250946194) (lf 2031723) (lf 119859250946194) (lf 119859250946194)) (lf 11806208975238779502624) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 112710479093893) (lf 16644177936) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 53331750412361) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 16644571200) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 136904298930391) (lf 141304359002337)) (node (lf 8117414157133615890572) (lf 1153027620231151776) (lf 123710025195735) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 128108474212521)) (node (node (lf 7674566190327676371080) (lf 16912678936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 10330320810210796666888) (lf 16644636744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7084401006900703232156) (lf 9150562459341049888920) (lf 141303956119745)) (node (lf 4362346521) (lf 55531042021381) (lf 12986944728738600452128) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3178861) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 29139004465171) (lf 1335403) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 5704933395) (lf 2040037)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216672815) (lf 12839352759550854397980) (lf 3449251)) (node (lf 106113677893785) (lf 56630687948871) (lf 9445746397715736690848) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (lf 10773348923200854310916) (lf 57729796874309) (lf 131407277777095)) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 14027448519) (lf 69826438291503)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 12752183462) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 51131384602653) (lf 17046683755) (lf 51131384602653) (lf 51131384602653)) (lf 1441187619047604256) (lf 69825498701911) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 128106595147913) (lf 136904835916005)) (node (node (lf 1171471) (lf 98966247473176) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 47832446984199) (lf 14228676692) (lf 47832446984199) (lf 47832446984199)) (lf 35738221977629) (lf 136903762043033) (lf 141304358969537)) (node (lf 6375530511) (lf 565315) (lf 140202833862863) (lf 3162411))) (node (node (node (lf 79187223900077411688054791) (lf 3424613) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044931881915941000) (lf 1794255) (lf 136904835670185)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 1261025489527685128) (lf 123159530176596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362592315) (lf 6241869851) (lf 9482770504547611443392)) (node (lf 6510092321) (lf 112713432342661) (lf 141302345490649) (lf 3424567))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 15906480325) (lf 132507057823917)) (node (node (lf 29138736029701) (lf 2064419) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 51132995510293) (lf 2072789)) (node (node (lf 1269787) (lf 16913268832) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 121510733455517) (lf 3383707)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 59930430971941) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 12101424440460528091144) (lf 130857454854310)) (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 14966972615) (lf 140203907735783)) (node (node (lf 1677910023) (lf 126456051843126) (lf 1677910023) (lf 1677910023)) (lf 1531963) (lf 122060287959190) (lf 141304358887647)) (node (node (lf 103914654638235) (lf 2064632) (lf 103914654638235) (lf 103914654638235)) (lf 106115691323553) (lf 8523620447) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 116558433779736) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 106115557187741) (lf 136903762026649) (lf 141304224751857)) (node (lf 10551960982613844475918) (lf 1630403) (lf 1144037465621479630) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 5436448837) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 16912711708) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 123709085524113) (lf 1007715)) (node (node (lf 88520954929289) (lf 131955623329876) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956087) (lf 122060556427418) (lf 3227907)) (node (lf 35736342732817) (lf 8412670170696942895236) (lf 141302345490593) (lf 3391803))) (node (node (node (lf 110511187370119) (lf 3408241) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 1597608) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 10404369013426366930962) (lf 16644866148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866551) (lf 139103322218701) (lf 3244301)) (node (lf 123708011454609) (lf 118210990497927) (lf 13134568226422340206628) (lf 3211591))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 8486430125394151096454) (lf 61029942616103)) (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 5436465167) (lf 69826572574823)) (node (node (lf 86321931657349) (lf 2064552) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036711974) (lf 1761367) (lf 8255135803)) (node (node (lf 102265051635858) (lf 16913317990) (lf 102265051635858) (lf 102265051635858)) (lf 1581121) (lf 8265136760400524181660) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (lf 30239724199943) (lf 114912455614661) (lf 1908841)) (node (node (lf 95118293082253) (lf 10939924496) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 16040714383) (lf 140203773452495)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 12685107355) (lf 136903762043093) (lf 140754602934462)) (node (lf 8117414157133615939732) (lf 141300197630113) (lf 6376054863) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (lf 128104447402121) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 82209907429036952849072140) (lf 10201423896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783081) (lf 123709085573321) (lf 141303419363537)) (node (node (lf 963853893275631750) (lf 17047249022) (lf 963853893275631750) (lf 963853893275631750)) (lf 139101174472877) (lf 9150593986187843240136) (lf 141304224555201)) (node (lf 4362346525) (lf 46734143692805) (lf 1585320401457348688) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 7315628109) (lf 1941613)) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 8855446076609906966672) (lf 679987)) (node (node (lf 119307817394313) (lf 15772336214) (lf 119307817394313) (lf 119307817394313)) (lf 69823216705591) (lf 53332555767837) (lf 3350935)) (node (lf 53330676293657) (lf 56630687899719) (lf 8302034753247350751392) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 40136939708425) (lf 13208337187768711561254)) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 7449862223) (lf 69826572574767)) (node (node (lf 7822230218758660702340) (lf 16644472884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 1286173) (lf 2031851) (lf 1286173) (lf 1286173)) (lf 1441187619047702576) (lf 69825498701915) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 10846928735012479320070) (lf 114912455614601) (lf 62129454227529)) (node (node (lf 918828891648401540) (lf 16912613392) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 62127843434569) (lf 9372026984762365821102)) (node (node (lf 3691175943) (lf 16913006656) (lf 3691175943) (lf 3691175943)) (lf 35738222026805) (lf 123709622509721) (lf 141304359002305)) (node (lf 6375612439) (lf 9445602264933595480224) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 1695949) (lf 136905372803273)) (node (node (lf 7674638247921714299016) (lf 139648178307096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 123709085556937) (lf 141303419117745)) (node (node (lf 10330320810210796666888) (lf 16913072200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298010295745849426076) (lf 9150593986187708924056) (lf 141303419248833)) (node (lf 6509830169) (lf 97926681079912863791333380) (lf 1585320401457250336) (lf 3522869))) (node (node (node (lf 40133315338245) (lf 3244397) (lf 40133315338245) (lf 40133315338245)) (lf 3288703013) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 46732801122323) (lf 1925283) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 6107619411) (lf 2040021)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341879) (lf 123709890978005) (lf 3482023)) (node (lf 123705863938201) (lf 56630687883271) (lf 9445746396616225063072) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 57729259970569) (lf 128108608413863)) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228259887) (lf 14966989007) (lf 69826438094895)) (node (node (lf 1677910035) (lf 13087719478) (lf 1677910035) (lf 1677910035)) (lf 12752183446) (lf 122609976533143) (lf 1720444884831944766)) (node (node (lf 85837127663781805736280084) (lf 16644964464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1441187618913386528) (lf 6510338135) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 1140973575) (lf 105563317338136) (lf 1140973575) (lf 1140973575)) (lf 16040452239) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 33538661785629) (lf 136904298930389) (lf 141304358904033)) (node (lf 6375858199) (lf 581699) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3457381) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 1794243) (lf 9150666052579048063176)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 1261025489527668744) (lf 126458065109076) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 69823350956091) (lf 6376087635) (lf 3162371)) (node (lf 18143888220177) (lf 117111478853765) (lf 123710025179297) (lf 3473719))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094009381) (lf 13758931085) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 2064547) (lf 46730922074117) (lf 46730922074117)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 2072757)) (node (node (lf 1946378259) (lf 139653010145376) (lf 1946378259) (lf 1946378259)) (lf 106115691372719) (lf 139103053766813) (lf 3457287)) (node (lf 106113677861009) (lf 118211393167559) (lf 57731139018789) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 16040714439) (lf 132507192058063)) (node (node (lf 3691192343) (lf 16644489270) (lf 3691192343) (lf 3691192343)) (lf 4228358203) (lf 118761685827734) (lf 141304358887615)) (node (node (lf 121506840682651) (lf 17047683198) (lf 121506840682651) (lf 121506840682651)) (lf 141300197744817) (lf 69825364451415) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 95667176464518) (lf 117657945423896) (lf 95667176464518) (lf 95667176464518)) (lf 35737416605713) (lf 53331750363153) (lf 13577312605488242360368)) (node (node (lf 118209782161559) (lf 2031683) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472891) (lf 136904298930377) (lf 141304224751841)) (node (lf 10551960982613441822734) (lf 1613893) (lf 1843297) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 6241787981) (lf 909419)) (node (node (lf 10134659219) (lf 1376419) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 132505178546321) (lf 1007699)) (node (node (lf 119307817394327) (lf 16644735060) (lf 119307817394327) (lf 119307817394327)) (lf 4362592303) (lf 1810525) (lf 3252619)) (node (lf 53328528777233) (lf 8412670172895966150788) (lf 123709890961617) (lf 3473723))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 110512261111943) (lf 110512261111943)) (lf 90673421238059478307602444) (lf 1695823) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 14228455508) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 102814874558611) (lf 16913301604) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833775) (lf 123709890863261) (lf 3457297)) (node (lf 864779649611399312) (lf 127007083520135) (lf 13134550210374361710628) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 6375989319) (lf 62129856897103)) (node (node (lf 117108257235077) (lf 17047027838) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036711958) (lf 52232641372183) (lf 13946306040904549089338)) (node (node (lf 119857237680274) (lf 139653412798566) (lf 119857237680274) (lf 119857237680274)) (lf 35738356260897) (lf 9298154428528259072156) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 112710479126669) (lf 13087408144) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 3691175955) (lf 123158187999296) (lf 3691175955) (lf 3691175955)) (lf 12819325083) (lf 119311441764505) (lf 141304359002361)) (node (lf 8117414157133615939724) (lf 869299194305052832) (lf 8523604055) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 647245) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 131951596797976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 132505178595529) (lf 141303419363505)) (node (node (lf 963870385950048390) (lf 117661166649416) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472861) (lf 8265118743802991411352) (lf 141303956250849)) (node (lf 6509830173) (lf 55530236715013) (lf 12986944728738600452128) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 7315496973) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 14362632278) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 5839167571) (lf 1666398938913718322)) (node (node (lf 720660063086346376) (lf 16644751446) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341883) (lf 51132995575837) (lf 3391749)) (node (lf 53330676293649) (lf 47833655336967) (lf 9445746397716005191840) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 57729796874311) (lf 13208364209916567142438)) (node (node (lf 110512261177481) (lf 3277179) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 7449731087) (lf 62129856700463)) (node (node (lf 7822230220957683957892) (lf 16912908340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 51129237069845) (lf 2064491) (lf 51129237069845) (lf 51129237069845)) (lf 1441187619047702560) (lf 6510338139) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 128107668906183) (lf 1621357445551800420)) (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 62128917192783) (lf 9372022478413690945710)) (node (node (lf 5838659591) (lf 139650862661696) (lf 5838659591) (lf 5838659591)) (lf 33539064504349) (lf 136903762043081) (lf 141304358969585)) (node (lf 6375858209) (lf 1153027620231053472) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3375461) (lf 4764917767) (lf 4764917767)) (lf 1044928033423917192) (lf 1794253) (lf 136905372803241)) (node (node (lf 7674638256168252850316) (lf 10940022812) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 1261025489527685140) (lf 139651399532616) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564735) (lf 1794139) (lf 9482770506747171700928)) (node (lf 4362346513) (lf 117111747322053) (lf 1585320401323032608) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 3309933) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 14027432077) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 2031651) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 5839151123) (lf 2039989)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523341871) (lf 139103322218715) (lf 3514795)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 6913040483) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 57729796874249) (lf 131407143297191)) (node (node (lf 7379454317793767399556) (lf 3408255) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3288719375) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 30238247673875) (lf 116560447045686) (lf 30238247673875) (lf 30238247673875)) (lf 12282282134) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 85837127663781805736230924) (lf 16913399920) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691421873) (lf 69825498701903) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 3154255887) (lf 13087473688) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 11658630518499585654812) (lf 136903762026697) (lf 141304358904001)) (node (lf 10551960982613844508694) (lf 680003) (lf 140202699579599) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3506533) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 1053962173398220994) (lf 9150666052579048063144)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 84122774184073) (lf 14227955796) (lf 84122774184073) (lf 84122774184073)) (lf 35738356211759) (lf 14967087323) (lf 3187075)) (node (lf 35736342732825) (lf 125907571875973) (lf 141302345490641) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3342703) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 14832738445) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125476) (lf 12544200348022960848916) (lf 17249018089)) (node (node (lf 3959660571) (lf 126459138850916) (lf 3959660571) (lf 3959660571)) (lf 140200686117047) (lf 123709890928845) (lf 3178761)) (node (lf 123705863905425) (lf 127007486189767) (lf 59930162274341) (lf 3260741)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 12101532526851584983048) (lf 127558852591782)) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 13893165199) (lf 132507192058031)) (node (node (lf 5838675991) (lf 16912924726) (lf 5838675991) (lf 5838675991)) (lf 4094124083) (lf 122060220711062) (lf 141304358756543)) (node (node (lf 121506840682645) (lf 17047715966) (lf 121506840682645) (lf 121506840682645)) (lf 141300197744801) (lf 6376087639) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 113261375774854) (lf 123155503644696) (lf 113261375774854) (lf 113261375774854)) (lf 62126769446957) (lf 62127843385361) (lf 13577312604388730732592)) (node (node (lf 118209782145171) (lf 2031811) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021021) (lf 123709622395033) (lf 141304224751809)) (node (lf 1318945) (lf 46734412161093) (lf 53332690051153) (lf 3440941))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 6241755205) (lf 1007723)) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 132506252353681) (lf 1007667)) (node (node (lf 119307280507017) (lf 16913170516) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956079) (lf 53332555817045) (lf 3260675)) (node (lf 53330676293661) (lf 1630279) (lf 123709890961569) (lf 3178813))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 5436465223) (lf 8855504637150434525356)) (node (node (lf 86321931657363) (lf 14362673238) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 140754200363224)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 864796144299327662) (lf 139103322218653) (lf 3358995)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 13134568226422339960868) (lf 3293511))))) (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 1646665) (lf 13208364209916567371846)) (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 7449731143) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (lf 1396146124410372118) (lf 1540282755446358086) (lf 16980484285)) (node (node (lf 119859250954395) (lf 16107044971) (lf 119859250954395) (lf 119859250954395)) (lf 35738221944865) (lf 1826911) (lf 3473689))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003266567) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 5838659603) (lf 131954281152576) (lf 5838659603) (lf 5838659603)) (lf 104466222637210) (lf 123709622509769) (lf 141304359002353)) (node (lf 8117414155484147122316) (lf 1153027620231151792) (lf 8523604047) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (lf 792726454291169416) (lf 745551) (lf 136904835899561)) (node (node (lf 6493974569610265067656) (lf 16644243480) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 9150593986187843240088) (lf 141303956250817)) (node (lf 2214797329) (lf 55531042086981) (lf 1585320401457348640) (lf 3424565))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 14027432133) (lf 62129722662957)) (node (node (lf 46730922074131) (lf 15436374118) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 6107603027) (lf 2072825)) (node (node (lf 7969714099905612644488) (lf 16913186902) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228309039) (lf 12839366271999406604316) (lf 3416479)) (node (lf 88521223381137) (lf 56629748359175) (lf 9445746397716005126304) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 44535120453641) (lf 13208364209366475784230)) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 100949364644900102929432590) (lf 69826438291535)) (node (node (lf 7822230220957885309060) (lf 139650057355316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465886920854) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 51131384569883) (lf 2064619) (lf 51131384569883) (lf 51131384569883)) (lf 11806208975238779502624) (lf 53332690001999) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 119310502125705) (lf 1621357445551800392)) (node (node (lf 918828892453707908) (lf 10939990040) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 53331750412305) (lf 1974385)) (node (node (lf 5838921751) (lf 14227767363) (lf 5838921751) (lf 5838921751)) (lf 35738221977645) (lf 119311441666201) (lf 141304358969569)) (node (lf 4228079639) (lf 1153027620096835744) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957384) (lf 1695939) (lf 132506789159081)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 114912724066449) (lf 9445818464107210014896)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356244535) (lf 6376104027) (lf 9482770506746634698944)) (node (lf 6509830161) (lf 125907840344261) (lf 123710025212065) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 40133852274697) (lf 40133852274697)) (lf 3288702989) (lf 14832738501) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 2031779) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 1744981) (lf 2072805)) (node (node (lf 972865490711117960) (lf 16644833376) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405495) (lf 123709890977949) (lf 3547567)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3359055) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 12101532530700077023300) (lf 130857454854342)) (node (node (lf 15944059559941) (lf 3441023) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 14027448463) (lf 110621361574202983892762670)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 999917878962077846) (lf 14093884496544365527102)) (node (node (lf 88521223397525) (lf 139654083887216) (lf 88521223397525) (lf 88521223397525)) (lf 106115691421857) (lf 6510338127) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 119311039013001) (lf 136905372803303)) (node (node (lf 5301739535) (lf 109961363914776) (lf 5301739535) (lf 5301739535)) (lf 35737416622097) (lf 53331750395921) (lf 13577312605488510992432)) (node (node (lf 100615582834823) (lf 1597547) (lf 100615582834823) (lf 100615582834823)) (lf 11658617006051033448476) (lf 119311307448473) (lf 141304358772929)) (node (lf 10551960982613844508686) (lf 1614019) (lf 1008928926708973774) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3539301) (lf 11208302727) (lf 11208302727)) (lf 876591) (lf 1679437) (lf 8855486620552901755048)) (node (node (lf 1812127763) (lf 16644276252) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 119307280507029) (lf 15772319828) (lf 119307280507029) (lf 119307280507029)) (lf 4362592311) (lf 14967070875) (lf 3195139)) (node (lf 53328528777241) (lf 8412670172896167502018) (lf 123710025113761) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3375473) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 15906480269) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 12080971828) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125460) (lf 1531274456545771540) (lf 17249018073)) (node (node (lf 6107144219) (lf 131956697071716) (lf 6107144219) (lf 6107144219)) (lf 140200686117039) (lf 139103322218709) (lf 3211529)) (node (lf 123708011454617) (lf 127008023060679) (lf 13134568226422340206660) (lf 3162439)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 12101532530700077023240) (lf 1071984270166769830)) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 16040845519) (lf 140203907735759)) (node (node (lf 30238247673863) (lf 139650191573046) (lf 30238247673863) (lf 30238247673863)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 140754603065566)) (node (lf 121506840682637) (lf 106115557105825) (lf 8523604059) (lf 3490079))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 1187857) (lf 125354526933016) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 118209782145159) (lf 2064451) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472885) (lf 136904298930329) (lf 141304224686305)) (node (lf 2214830105) (lf 55530505183301) (lf 53332690051105) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 7315497029) (lf 1941739)) (node (node (lf 10403111059) (lf 12215148598) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 811091)) (node (node (lf 119307817394325) (lf 139652204838996) (lf 119307817394325) (lf 119307817394325)) (lf 8523358271) (lf 51133398294557) (lf 3293443)) (node (lf 35736342700049) (lf 47834058006599) (lf 141302345375905) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 6376005711) (lf 9298226494919463764140)) (node (node (lf 117108257235091) (lf 15033761888) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 121510330671253) (lf 8523833435)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 1144019871287689390) (lf 121510330736797) (lf 3424531)) (node (lf 1008911880453062800) (lf 127008023044231) (lf 1062977070777794724) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1221ac43509bd 0xd5c1c647058cba 0xf8c283499f8386 0xfa42c785069343) (w 0x4a409880029347 0x1e144438842934b 0x26a62728508934f 0x26ae1b8837704cd)) (q (w 0x213a4d6c6db0e25 0x21e643c884f911e 0xb8c4d7c0f505ed 0x26ce2da85149363) (w 0x20044dac893104d 0x26e644987cc936f 0x53418289bb8f02 0x26fe07a89bd85c6))) (q (q (w 0x11ce239846f034d 0xdec39082ad062d 0x1c2419e834704ce 0x1d543d182109383) (w 0x5324e1c0030ea6 0x1a0c38849c58246 0x65c06e8182938f 0x6a41918188832f)) (q (w 0x26d43c041a18342 0x1c4c36e83049393 0x1db444b87d51397 0x1da6415882f0ed2) (w 0xc124e6c6e30a11 0x274609789cf85c6 0x142a4e9c8931121 0x14224eac4e5025e)))) (q (q (q (w 0x139409785a50ed2 0x16b41f9851693af 0x276e379899893b3 0x1cec49249dd8dda) (w 0x1d2449549df8e7a 0x181a4efc9df12e2 0x14fc4a349e18bda 0x14f44a449478a82)) (q (w 0x22f24a3c94712de 0x251c46388b70a76 0x251e449881a916f 0x221c3ca49e3904e) (w 0xbce17981950f8e 0x1f1e3b888810dc9 0x24aa440c88f0fc9 0x24b24f2c7310e4a))) (q (q (w 0x24b64f2899d0e7a 0x22444f3c893107d 0x13e24f5c5cb13d3 0x27be28389ed93c6) (w 0x17224f8c7370bc9 0x27d63b389f39082 0x172a4fbc83f0b95 0x27e63f5876d108e)) (q (w 0x1cac49449fb8712 0x27f649689991336 0x27fe42f887d1059 0x1bf2500c9b90f85) (w 0x1b7c2fd4a038ca2 0x281e447881c940b 0x171427a8a099082 0x279c41344f589ca))))) (q (q (q (q (w 0x1732505c5c513cf 0xc0a3b3c7671082 0x1d9c40e4a0d8f9a 0x283e4f385068ecf) (w 0x20fc3b888910e29 0x284e11a861c9423 0x211a50ac3f70c39 0x285e3f588479092)) (q (w 0xe24440c8810f89 0x226c42385c89433 0x27d64fa881c9437 0x207a50ec3f70a35) (w 0x65427d8795110e 0x1db43e482f88f2b 0x1b6c387481f9046 0x2832510c507143f))) (q (q (w 0x27ac3894a0d8ee2 0x28961ac87129447 0xe42513c8930fc5 0x28a644887710fc6) (w 0x26e43f14a2b8e22 0x28be32586fc945b 0x1402518c2cd04cd 0xb8c17c4a33879a)) (q (w 0x252c392894c946b 0x28e64498876946f 0x1bb451dc6e71219 0x1db63b68796947b) (w 0x1b9c3cbc6f112b5 0x1ee441e8812947f 0x242a520c2590892 0xc52521c6f30dce)))) (q (q (q (w 0x12345104a458466 0xb6c1d344898912 0x28861fc8016891b 0x1eea523c34d0625) (w 0x13ea3ddc2590ec6 0xfe428d4a49935a 0x29361ba83129497 0x1c52527c233061d)) (q (w 0x119c2204a518d06 0x9f41334467887e 0x295644787c494a7 0x24f6477893d002d) (w 0x160452bc6730e11 0x296e42487c894b3 0x207c27c4a5d9046 0x259252fc2e3103f))) (q (q (w 0x2512530c52f0a82 0x251653089490a62 0x2986429887d1041 0xc3a531c5fb09f2) (w 0xde41334a65845e 0x289e513889094cf 0xe4a514ca290e29 0x1d9c27e4a699102)) (q (w 0x208e424882294d7 0x932510c3b91441 0x1c22536c205040e 0x224c42c4a6f8cc6) (w 0x29c637f871290b3 0x17821cec39d0625 0x19b43674a738af2 0x29de37184f894eb)))))) (q (q (q (q (q (w 0x22423dcc7b904b1 0x8dc1274a399472 0x9f41704a798c82 0x29f611a831494f7) (w 0x12642aa846f08a9 0x29ea53fc5e90bd6 0xc3c127824d06f6 0x2a063208a7b846a)) (q (w 0x942541c17d0ab1 0xeb2109c2cd0426 0xb4436b4a8585b6 0x26b42844a878cea) (w 0x81c18a88de9513 0x94414386ce9517 0xb6c1274a8d8c9e 0xd141d74a8f8c9e))) (q (q (w 0x28b41c64a9183d2 0x1dc43e683069527 0x2a562bf8a328ee3 0x5ba54bc08b02cd) (w 0x5b254cc1bd00ce 0xd641814a9b8116 0x40c07e8016953b 0xc0a550c169153f)) (q (w 0x5aa549c3591526 0x2a960888aa381c6 0x2a4a553c10302dd 0xbda554c33103ba) (w 0x221c4154aab8dc6 0x141c557c897155b 0x7441af83909563 0x2ad644388049567)))) (q (q (q (w 0x172c20f8ab79086 0x225c44387d09573 0x2aee44287588fa3 0x203a55ec0030f6a) (w 0x2aee22480031576 0x203a55fc2e305e9 0x16442834ac1910a 0x2b1637388c89587)) (q (w 0x2b1e40e888f1005 0x1fc1284ac9882e 0x2b3637083029597 0x99a567c2e30605) (w 0x2f2568c33d068e 0x27a438942ab8556 0x7442cc8a2295a7 0x1d8c3b04a2386be))) (q (q (w 0x1d8e36f85f68ec3 0x1f5456ac849105d 0x2b661ac8ace95af 0x2b6e2b180f909ed) (w 0xea256ec20905f1 0x143c37e4adf86de 0x283c2e3450f8e3e 0x2b8650485c6941f)) (q (w 0xe32571c4e50a0d 0x1732572c2f71102 0x2b5c1834ae78972 0x48c171850d15d3) (w 0x2bb6424880895d7 0x54c3c5c76f0f15 0x2bc625f85ca95df 0x233a579c3c109e5))))) (q (q (q (q (w 0x1d6400148cf81de 0x278c561475b8eb6 0xe9a57ac4e509ee 0x1b3257bc2a90542) (w 0x11ac33f4af9894e 0x1f5a57dc6cf0daa 0x8c413347d78ede 0x28d607a8a3495fb)) (q (w 0x9623b7c76f0f95 0x2adc2e647cb957a 0x2bfe25c8416957b 0x11223dac7b504b1) (w 0x21f443d4b01901e 0x105a581c84510f7 0x2c1e2e68b05956e 0x2c2625c83c10c56))) (q (q (w 0x2c2e1e0862b082d 0x25f64bd872512f9 0x2c36392872d1329 0x2c344ce8739132d) (w 0x243e376890e961f 0x143c588c6e71339 0x283650688009627 0x2c4e30a86131625)) (q (w 0x28f258ac06702a5 0x247408d814d01ea 0x1dac3c38903046a 0x12e40f18b0b100e) (w 0x1b9c1ee892d161e 0xfdc589897d146e 0x223c3c1476b8dd2 0x3d417c47c58f8a)))) (q (q (q (w 0x46c1b589be92fb 0x201e43e8806946f 0x3d44674b138f0e 0x2c2c589814c919f) (w 0x2b1e56384f8962f 0x28da58cc6dd1449 0x27c0d44b1b8396 0x2c7e3f38390963b)) (q (w 0x2c860a989a70b99 0x1c4a591c11b0611 0x26ec0a84b258dba 0x2c9e50387829377) (w 0xa594c56109e5 0x25ea3a9c7550ea6 0x252c1e087558dd2 0x2cb611a89029657))) (q (q (w 0x2cb448e8b1b1479 0x2cb448e476b8ed6 0x2b14373876a965b 0x2cbe4da87c28ed7) (w 0x48c4e289c90a15 0x158c2e349c989ca 0x2cce574850a9663 0x1c8259ac12305c6)) (q (w 0x2cd45964b3786ea 0xf744b384e5147a 0x1dae3b58ac50442 0x2cb627b8b270299) (w 0x241259cc11b060d 0x221c3c24905846a 0x53459dc7e70f0b 0x2b0a59fc391167b))))))) (q (q (q (q (q (q (w 0x1b9c3b54b4189ca 0x2d0e07881528ed7 0x1dae373876b12b9 0x172a5a2c0a30199) (w 0x1f941c64b478b26 0x1e2452d82f69693 0x279c2e54a5b829a 0x164c5a6c50d1697)) (q (w 0x2d460888312969f 0x137a3b5c6eb0ed5 0x79c06380cf014a 0x285e50b85cc96a7) (w 0x2d5607c856315e9 0x8d45abc6e71205 0x263e373898e96b3 0x275a5adc089019d))) (q (q (w 0xd5c5674b5d86d6 0x2aa61718aa896bf 0x2b6a5b0c12f1665 0x2d8e27285630ece) (w 0x1d644d2836b0615 0x3ec224880f110a 0x13cc27c855d0ac2 0x224c424881b0faa)) (q (w 0x26745a08827105e 0xf0423d84990e3e 0x1bf42a0894b0802 0x18c1dc83dd0442) (w 0x23c43b586150c26 0x1ba44bd898d127e 0x2d6448e8a3d05c6 0x1bac4ae896709ca)))) (q (q (q (w 0x150437e47598dce 0x269629886fc901f 0x1d663b586130eb2 0xcc46c81e701a1) (w 0x9445548287043e 0xb7436880891256 0x12ec4ca88ab0e8e 0x81c11084a70972)) (q (w 0x2a642e546d185da 0x2a7c400883f0832 0x2aa43e688d91126 0xf74103822115b2) (w 0x236220cc0630772 0x6f42b181111542 0x1f542e585c3060e 0x202444388491086))) (q (q (w 0x1d1c4ca8b0b100a 0x240c36884191256 0xee41ee82070442 0xf0437b82e300c6) (w 0x25ec375895d1296 0x1664373891d0dd2 0x2c2c1ab8a0c8833 0x10644968b0f0972)) (q (w 0xf7411083f71296 0x25ec3b586150c26 0xb8c375895d0dd2 0x28f45ac86e7123a) (w 0x8845b044198eb2 0x139448e82e307ba 0x1bac4ae841912ce 0x106651e8b590dce))))) (q (q (q (q (w 0x1504368c08f02dd 0x1d6656b850a8def 0xb745ad476b8616 0x201629f86fc8f9b) (w 0x1264200480992e6 0x1bf428785410e3e 0x202603188090772 0xbda506c4e51669)) (q (w 0x28b41844a019402 0x8d447f43098722 0x23fc575891691ff 0x14ec45b89611212) (w 0x161c24c8401080e 0x1bf428786ed0e3e 0x18c1dc83dd0442 0x143e20c86150c26))) (q (q (w 0x14cc4b48a0d12bd 0x243c1ee86fd0a52 0x8844658973123e 0x185420c88090a1e) (w 0x143e28789050c26 0x10644b9873b1339 0x12442f145338a1e 0x1cee59e83928c27)) (q (w 0x25c2404c8931099 0x143c29987250e5e 0xd7c389450f8832 0x1b842fc45338b4a) (w 0x1b5423586ce91ff 0x243e4dd8b22920b 0x245e30386d90e2d 0x25861f185a50a19)))) (q (q (q (w 0x26aa4b4c6df0c0d 0x26ee1d483af05a6 0x2902506c6830e1d 0x1aea54cc17502ee) (w 0x221c44b4a399472 0x96c12f837e953f 0x1c002814286ff 0x2aa62d685149543)) (q (w 0x146a575c5a90a29 0x281427c4b23827a 0x4f449e4b358782 0xdd42d7872296b3) (w 0x14742e9851a96b7 0x26a44f184f68ba7 0xce41a0826696c3 0x2d9e589814a96cb))) (q (q (w 0x223c42d4b69883e 0x184031831496d7 0x2dbe24d86aa96db 0x2dc634786911481) (w 0x10725b9c6df0c15 0xaa411f4b75936e 0x2de602b816c96ef 0xc541898b6d16ed)) (q (w 0xc2a5bbc13b0a36 0x225c3e987170dba 0x217442f888710fa 0x2124430860a96f7) (w 0x2d92417c82f0dc2 0x2df61d683af06e6 0xb2c1338b6515bd 0x181a56fcb7d05aa)))))) (q (q (q (q (q (w 0x20bc3b54b7f8db2 0x132c2f5476b8a16 0x2dec304482f8af2 0x2146443885096f7) (w 0x2172530ca610bed 0x251c4484a9f953e 0x217e43e885e9123 0x2a2a40ecb6b1039)) (q (w 0x2dae5bb89478276 0x2dde26385ad0bd1 0x2e062d4856f0bc9 0x2a625c1c085154d) (w 0x2d43e54b85816a 0x6e40ba81730166 0x13ca059c1c1036a 0xf743104b8793c6))) (q (q (w 0x16944ce4b898d02 0x44418a4b8b92ce 0x21f44294b8d8442 0x5b4015816890a7) (w 0x2e4631b86fc971f 0xa841d64b938e8a 0x2e5e14083ae972b 0xdbc1b982d504cd)) (q (w 0x18725ccc3a9075e 0x142a5cdc22107ba 0xdbc1334b9d96e6 0x2e8655789a8973f) (w 0x14625d1c3750621 0x1cdc5ad4ba58a3e 0x17ec404882696b7 0x17b41f183c10a16)))) (q (q (q (w 0x294e1518a529013 0x10825d3c0590c39 0xa9c3904ba9897a 0x2eb623585ea9757) (w 0x145a3b0c7610005 0xd341d44baf8b52 0x2e541884bb18652 0xdec5334bb386e6)) (q (w 0x13cc0c681b494cf 0x221c40d879d09f2 0x1424413882b1126 0xc42413c4e50782) (w 0xdec390882b855a 0xe3c5138714976b 0x17b43044bb78d06 0x2eee2d785189773))) (q (q (w 0x2ef600380050289 0x2eda563cac70839 0xc3a5dbc5a506be 0x1fb25dfc221069a) (w 0xd3418847ed8fde 0x2f0e150830e9783 0x182a5e2ca670625 0x14225e3c3e30bda)) (q (w 0x18e42204aaf955e 0x2a7c38a4bc989ae 0x2176443885c9797 0x99a4a3c2ff128d) (w 0xd2a5e6c3430676 0x2f325e7c25b04c6 0x2f0c1d64bab9756 0x13945b04bc386e6))))) (q (q (q (q (w 0x1e863f787a096c3 0x28ba5e8c6110e3d 0xfec5e44bd38a76 0x2f561a687229793) (w 0xf2c2248ac10fe5 0x2b06097891c8fe7 0x2f5e4a583c112f5 0x1ab202dc05b0555)) (q (w 0x198435342ab8cc2 0x10161dc84048d4f 0x100a354c6610d51 0xee420044038772) (w 0xf5e1db83d68803 0xf621edc3b707b5 0x149c4ec43d9876e 0x8f6103823c8d5b))) (q (q (w 0x8fa120c2070481 0x1984355423f840e 0x19f632f867c8d57 0x86a32fc65f0cfd) (w 0x81410f421b840a 0x876102821c843f 0x2dba33fc20514a5 0x1d145e946618cc2)) (q (w 0x19ae32c866a93b3 0x8aa334c6590cd1 0x80c116422b8406 0x8b61d883ca8407) (w 0xfc21e5c3b307d9 0xecc1f743ed8766 0xfc632d869687df 0x84234ac65b0d29)))) (q (q (q (w 0x1ec53c42118402 0x294e3138bc68d2f 0x2582525c52d1495 0xb445464961823a) (w 0x29fe1db8a7e94f3 0x2eaa244c5a10911 0x196c5b84a8d8742 0x2dae17f8b6a96df)) (q (w 0xa100c2011385 0x1d5c001475f8ebe 0xe3ae80028eaf 0x142013c765004d) (w 0x1df406c40518ee6 0x3663bf80d88ebb 0x9623b2c7b104b1 0x1edc12c47738f66))) (q (q (w 0x9ee3de827a84b3 0xc7a3bec7d9063d 0x2034224431f8fb6 0x1ec640884488eff) (w 0x11223d9c8130891 0x205c2474449902a 0x1b9644186e4891f 0x1e6a382c88d0e09)) (q (w 0x224c3ae479b9126 0x123e449848e8ebb 0x1df2013c88f004d 0x223c372477d911e) (w 0x1dee43e877a8dcb 0x362028c87d00a1 0x21243c440d9910e 0x1e7e424879e8f13)))))))) (q (q (q (q (q (q (q (w 0x1fda3ccc7ef0f31 0x22243b247b79112 0x1dfe444877e8ecb 0x1dca3abc88b0ead) (w 0x22143d247739116 0x1eae44287aa8f4b 0x1fd23dec8850ff5 0x21c400147d990e2)) (q (w 0x96643882588007 0x1e423d8c8710f61 0x20f43fe4791907a 0x1fbe41e88388fb7) (w 0x1eca3afc83d0ebd 0x1f843c947b3907a 0x1ebe3f087ae8f27 0x5a227c44f002d))) (q (q (w 0x24dc00b43b7876e 0xee61dc80168fc3 0x5a229c453002d 0x24c400b47f591f2) (w 0x1fee4a080168fef 0x5a3fec943002d 0x244c00b480d9266 0x204e49a80169023)) (q (w 0x5a40ac8b5002d 0x229400b4817920e 0x5e46880169073 0x115200ac01508a9) (w 0x2c22a483d91c2 0x4600884548017 0x1f8222ac8eb1079 0x236c3fa47e191d2)))) (q (q (q (w 0x1fde47187f68feb 0x1ff23fdc8f30ff5 0x239440647fd91ea 0x204646f8810901b) (w 0x2052409c8e71025 0x237440b4815915e 0x20e64518838902f 0x2a3200bc8cd002d)) (q (w 0x189c404483d872a 0x212603c8bc89013 0x1f2a438c33111b1 0x24f23e5c2e705ca) (w 0x262c0058011002a 0x4dc099893c90fb 0xd5c09783049107 0x221e3eb8304910b))) (q (q (w 0x2226126827d043d 0x1a5e11b86410d2e 0x222e26b864f0881 0x223631d86990d9d) (w 0x1c7c39182b106f9 0x13b41f2875a86fb 0x1eca276c5090a1a 0x247a447c5a30b3a)) (q (w 0x1782449c35f06ae 0x22962d888a3898e 0x1d7617381730eb9 0x93418883790cfd) (w 0x22be11a863b049e 0x2dc0da8b850371 0x28044e840b78372 0x1c8245ac35705c6))))) (q (q (q (q (w 0xddc1d648cd8d32 0x20f65e6883d11a3 0x2e7a46dca6905e9 0xebc1d482c905a6) (w 0x23861b983ac91bb 0x239e46e8bcd0592 0x2b9a41ec83d0751 0x129c06848e983c6)) (q (w 0xa8c15780c691d7 0x13a42738aba91eb 0x241e07784fc91f3 0x13f2489c4b90841) (w 0x24c60a9891f964e 0xbda499cabd0841 0x24d652a8a0714ee 0x24de16982c904cd))) (q (q (w 0x1d6a4a0c06701a1 0xd341d24943822a 0x28062c58a709387 0x29a625684b50891) (w 0x1c7a538c58d0b8d 0x172a546c6810b0e 0x1ada386c6bb0e1a 0x21fa55dc6590cb6)) (q (w 0x24dc4544abd8f16 0x1c325b8c8ef1316 0x19aa386c84b10fe 0x171a5c2c7b310da) (w 0x15742c58a0113d2 0x4541758304973f 0x2eae2ae84f285d7 0x2f1e2ae858b0b8d)))) (q (q (q (w 0x532538c55d14e1 0x13da5e4c0e70226 0x20fc50389d3135a 0x21f25e9c5c71082) (w 0x1c8c24f8bd98b66 0x1b8c1824bdb8e42 0x1e0450389b909ee 0x2f7608d814d0f06)) (q (w 0xcde19b82590fbd 0x2f7e1b585990e29 0x181a5f0c3f31365 0x26045f1c5ed0d06) (w 0x3425f2c3dd07ee 0x1c8a040c09f0102 0x12d42e64be78e56 0x2fa61b28712896b))) (q (q (w 0x5424a0c94102a5 0x47c4a14beb8232 0x2fb608d83049287 0x20fc3eb89d31395) (w 0x4fc5ac49cb9096 0xa4c14b871096b3 0xa4c14b871497df 0x1dfc434866897e3)) (q (w 0x1dfc40c4bf38cb2 0xfdc28a44c18982 0x245608d89149033 0x1c8a5fac7270e3d) (w 0xdd43914bf78e4e 0x4fc09e87fa97f3 0xa5c1488bb897f7 0x1214245860697fb)))))) (q (q (q (q (q (w 0x30062f685f697ff 0x17f2601c179036d 0x1c4a602c45d08c6 0x6e2603c3530e02) (w 0x17da604c293052a 0xfdc30b4c0b88c6 0x303e34c8639181b 0x300a608c03b076d)) (q (w 0x12ec2104c03852a 0x305611c83169827 0x304260bc6990c3d 0x18c28e4c11840a) (w 0x161c28b4317862e 0x21bc34a4c1987ba 0x306e1ad839090df 0x1c7a60ec7010e21))) (q (q (w 0x541dc4c1f8d3e 0x308e11c86189843 0x444064c258d3a 0x20364b180150016) (w 0x258e2e58ab70841 0x2ade1fc813f0a35 0x21f426683cd0875 0x145428d85b300aa)) (q (w 0x1c8a1e6c3f917c2 0x301c5204c2794ce 0x1e143f3838c980f 0x16042b9887c9853) (w 0x274c58c83049857 0x26ac3914b199372 0x201c2104c2d8e6a 0x26ac3904c2f8f0e)))) (q (q (q (w 0x145a618c73505aa 0xfdc2204c3387ba 0x133443e4c358c72 0x16644ce4c37898a) (w 0x30ee34c871e9873 0x1eca61ec7d710c5 0x2c0261fc5950b16 0x2eaa620c5950b16)) (q (w 0x227438a4bab89ce 0xb5416582669887 0x311e1ee851c988b 0x269c2e54c498222) (w 0x46c48e4c4b82a6 0xfcc1fc8c20989b 0x313e143865e9843 0x31463f189b90609))) (q (q (w 0x10fa629c3f70a2d 0x2c6262ac46707b6 0xab411e4b1986b2 0x2c7a11ec61d0c2e) (w 0x272c2e54b1f8f0a 0x282427e4c578222 0x1104017843898b3 0x31761ed843898b7)) (q (w 0x171c62fca0909ed 0x318e15886a898c3 0x145a632c7230e3e 0x1c3a633c3f9027e) (w 0x28a2634c5c713d2 0x1f9a635c59906be 0x1bc6094c6d90ba 0x105c24285ca9827))))) (q (q (q (q (w 0xadc60d4c6f8952 0x2ff65fe83909837 0x46c638c3570609 0x2ffe5ff85ca98e7) (w 0x13ca1e5c04f0795 0xc0a42ac8551046 0xc1a63ac355044a 0x1ed43af89430452)) (q (w 0x11f43034c778f72 0x2ffe5ff8c798902 0x93a63dc5970b95 0xc4263ec08d0442) (w 0x16cc28a4c7f845e 0x1a6431c86169903 0xf2407984fc9907 0x185c2878618990b))) (q (q (w 0x126c2014c878e16 0x1002645c6111913 0x323603084990a26 0x28ba647c7470df9) (w 0x7745984a2f8a6a 0x324626185e89663 0x1c8206cc17301b1 0x340484c938d52)) (q (w 0x2e3c0b4816d021a 0xb7e14082de992b 0x1c2241ec3751079 0x238216fc3af05be) (w 0x2e6419d8bcd188a 0x325e44d87149733 0x5a264cc87b0d75 0x1a646184c9b8276)))) (q (q (q (w 0x327602c84029863 0x327e28c851b0b5a 0x1b5a02bc057174d 0x1dbc17d466f8cde) (w 0x26d42844ba78412 0x328e2e3883f1943 0x20f2652c13b0a31 0x1cac390483d8e56)) (q (w 0x2e663a08b98994f 0x2f4a654c56316c1 0x32b607c8cab8ac6 0x206c657c9b51351) (w 0x32ce09d851a9963 0x1af265ac72d0df9 0x12642014cb7897e 0x32ee28d85191973))) (q (q (w 0x32f634283e10c0d 0x32fe1af859914a1 0x5ba660c12f1351 0x181a661c16900aa) (w 0x2a361f189a1151a 0x1fc63a987f10459 0x2e1e1e08b871341 0x2d825b9cb731341)) (q (w 0x7745b14cc5825e 0x185c20c861896c7 0x1a0c56a8c968833 0x7445a34c979342) (w 0x331e158882a968f 0x288c41f86db1941 0x127c3544a238b96 0x241e1e089069993))))))) (q (q (q (q (q (q (w 0x1062569cad30b8d 0x1a2438746318c62 0x333613a8bf29997 0x1a241ef8489091d) (w 0x181a244c9d3136a 0x33462868ccf93fe 0x17b431383c114c5 0x3356398872299a7)) (q (w 0x1e0266bc06f1751 0xa8411f4cd9995e 0x337626b86d699b7 0x13e20c7c18f0369) (w 0x7e44734cdf94c2 0x33861e084fc91cf 0x338e29384d70bd1 0x154e2a7855309ed))) (q (q (w 0xbda672c1230a15 0x1d242f24ce785c6 0x33ae48f814c99d3 0x2a9a676c6e7127d) (w 0x3b40a64cef8106 0x16441ac876899e3 0x2cc62c88b308ed3 0x2bc2679ca5d05ed)) (q (w 0x7146514cf5839e 0x178267bc12f0b26 0x140267cc4d70a4e 0x179a083c10707a6) (w 0x1462280c73f09ba 0x16b43094cfb8a56 0x2a605481a08c27 0xbda67ec0670839)))) (q (q (q (w 0xd143844cff81f2 0x317662d8c5c9a03 0x337426b85270ce6 0x221e443883099bb) (w 0x215a681c4c90bd1 0x126428d4d058ede 0x7dc0b44d078a32 0x272c2e34d098a7e)) (q (w 0x342e0f183570236 0xe32686c2e317d9 0x72c2e34d0f98a2 0xfdc31e84669a23) (w 0x3456403841c9a27 0x345e29f87490df9 0x1462686c36b1a19 0x2bfa68cc51500c2))) (q (q (w 0xe4268dc3b10766 0x347e1ab8d1d83a2 0x146a690c2dd0495 0x146a691c05f0a5a) (w 0xffc30e805f0a52 0x349e02f851a9a4b 0x21e62fb88790d69 0x1c22694c1e115e1)) (q (w 0x7dc2f24bad975a 0x7241c64d2b8e86 0x34be2d785e09a5b 0x34c612482a90759) (w 0x1562699c2a30da5 0x33cc27c4d358b52 0x34de2d5855899e7 0xc1230fc3f70c3d))))) (q (q (q (q (w 0x1aea69cc2e306b2 0x24ea69dc2bf097a 0x193437e4ced99da 0x34fe43d86b89a7b) (w 0x1872621c7d71885 0x18f41fb823d1a46 0x35064f587149a47 0x13546a1c0a501a1)) (q (w 0x351e26286d49a8b 0x14526a4c1dd0719 0x4446384d4b8806 0x353626b844298e3) (w 0x5b26a7c2350499 0x354609b807980f2 0x5aa6a9c08f0885 0x1c22017c02f0072))) (q (q (w 0x1646594d558642 0x3566047816c9aaf 0x16bc38f4d5b8a7a 0x307e2d88c1e9abb) (w 0x19a20bec17d01c1 0x11c41ed427584ea 0x2712334c43918b6 0x27341834d5f81ea)) (q (w 0x2c00a87f69ac3 0x1aaa4abc9570022 0xb0c5184d63854e 0x1a7416386ce9463) (w 0xf6a6b2c70915a2 0x2b8227fc03909fe 0x359e2b18adb038a 0x35a61b183691481)))) (q (q (q (w 0x1d8265ec6291979 0x34d26b5c0eb01f6 0x132c0084d358ada 0x299c3904d6d8986) (w 0x33c60df8cf09adf 0xa60198029048d 0x35c601b802b048d 0x172a3e5c7cb05ed)) (q (w 0x284a6b9c4bb039e 0x11f41f74d758c6a 0x35de56a89a887df 0x27440978d798faa) (w 0x23c637388f09af7 0xc42404c4e51011 0x30a40a64d7d846a 0x35fe1b98c7e9853))) (q (q (w 0x17ea6c0c13f1489 0x4dc18a4d838782 0x19c1284d858466 0x8cc06f81429b0f) (w 0xe320a1c311064e 0x287c2844d898386 0x362e6ab816c943f 0x14226c6c34d17b9)) (q (w 0x2f2c3044ae995d2 0x363e3e887109797 0x1002542c3751509 0x5926c8c6190936) (w 0x351a6c9c13700ee 0x1a646434d478d3e 0x11dc145867c9b2b 0x1b4629e86d088ef)))))) (q (q (q (q (q (w 0x5a40b2808f0a85 0x12d26ccc1111b2f 0x1dbc43144b58ac2 0x36763508bcc9b37) (w 0x17aa6cfc08f02cd 0x116c2b44da18926 0x368e1ba8ca68ad3 0x1bf26cac6371b29)) (q (w 0x20c0b74da58a52 0x36a609a8a1c9b4f 0x1b3c36b84950555 0x36b60338aa29b57) (w 0x1c22476c8f111d9 0x134436b48f18cea 0x14bc50e4daf8ce6 0x2eb62bc8bac9b63))) (q (q (w 0xc4a6d9c34514b1 0x13fa38ec5190e3a 0x1c9c46644ff88de 0x36a62978da8919b) (w 0x21226d9c7411b65 0x1ccc45248498a7a 0x344e2968d12914b 0x2f8a3aec0e90eb9)) (q (w 0x3465d4be38c4a 0x306e0e68c1a9977 0x2e1234bc0050d2d 0x14841e64b858cb2) (w 0x31ae0e88c6a879b 0x239a698c2c31a61 0x168424448e78e86 0x288e2c88a228913)))) (q (q (q (w 0x359266ec73f19b9 0x1404a4d658c76 0x1c08740938126 0x1ec34b40958212) (w 0x43e2c88c968213 0x3152244c4ab0911 0x22a234bc43f0072 0x24f264bc901011a)) (q (w 0x112203dc90100f6 0x2a326dac55d0ac2 0x6a2546c85b1052 0x36e63848db788ee) (w 0x1fc26ddc20f05f1 0x1ca438f47f191da 0x19d416b86d69b7b 0x36fe238870885af))) (q (q (w 0x35864dc89b51ac1 0x2bcc27c8d6b1b69 0x34142fd4dc191da 0x33640a64d0585f2) (w 0x2b36566860899b3 0x17b46e1c3e30c0d 0x371e3958d009b8b 0x372603b82330499)) (q (w 0x4326e5c46b0cf9 0x142a6e6c00d000a 0x19942fb4dcf87c6 0xefe36f83bf1ba3) (w 0x186a6e9c29b07e1 0x73c4504dd58d4a 0x9d42fb48a1838a 0x179213ac6df0bf6))))) (q (q (q (q (w 0xa6c35d4da19b42 0x1b6c6654dd78522 0x376611a8ba29997 0x1ad435d82711709) (w 0x27ae4f58a0c970b 0xd641718c510715 0x28e651c871498a3 0x17e422f86671481)) (q (w 0x2baa22fc8ed0bf6 0x166c3874ddb87ee 0xb944d74ddd8dfe 0x134c264800a935f) (w 0x172c22d85c69bbf 0x2ce47680b29bc3 0x2dba54cc8ed1531 0x23b43a94b6f91da))) (q (q (w 0xe47680028ea7 0x23e23abc8ed0ead 0x23b43b048f991da 0x1d6e476875a8ec3) (w 0x1ee23afc8ed0ebd 0x23b405b47b991da 0x1eee47687ba816f 0x1d923dac8ed0f69)) (q (w 0x23b43b9476591da 0x96647682588ee7 0x301a276c8ed09d9 0x23b45204c0791da) (w 0xcde47683369483 0x31da4a1c8ed1285 0x23b46b44c7791da 0x1f2e47687ca9ad3)))) (q (q (q (w 0x1b5a476c8ed1ad5 0xd7c6964d6b894e 0x231c29289649a5b 0x148c29c88ba9bc7) (w 0x3f449e45399bc6 0x378e1bf821e9177 0x37964a785311171 0x379e07e81031279)) (q (w 0x353c04188830629 0x7445724de9846a 0x37ae1af8599164a 0x1eb63af87ad0405) (w 0x6d40db80470ec1 0x3a607b818d01d2 0x11e0da8047036d 0x15a407588ed02f2))) (q (q (w 0x1dfc3c9883301d2 0x172c6f084810892 0x1f8c3cd865b0b8e 0x16e2074c7eb108e) (w 0x18cc606418d8aaa 0x15a63af87b88aab 0xaee26082bb1481 0x37926f0c12d0a11)) (q (w 0x33b40744de58a72 0x1c4c3808deb071a 0xd7c38a81d11402 0x3d457240e98b32) (w 0x8d431a86189bd7 0x37be04482469bdb 0x37c64a584bb1155 0x37ce27c88ed0891))))))))) (q (q (q (q (q (q (q (q (w 0x19144a484b91325 0x1fb41c64df58c92 0x7441af80e9113a 0x1a0c3128bca81d3) (w 0x1d4c3ba4df78bda 0x300a039c0731bf3 0x1d7c3ad87b90f1a 0x79c044816c9807)) (q (w 0x1ed43d5822a9bf7 0x37fe25c8a389bfb 0x3182700c4b90d75 0x5b2701c5890aba) (w 0x220c49e8e0580ee 0x48c66c4e0799de 0x382e3b084489c13 0xf1c06a804d08fa))) (q (q (w 0x141c4d485c30046 0x2ab442384f709e6 0x225444b889b140e 0x105a011c59109ca) (w 0x2b3a06ac4a907be 0x89434883691b1e 0x383609e85189b1f 0x329a237c46f1b7d)) (q (w 0xb41244d9d9b3a 0x6fc51b4dbf849e 0x3d407688d29c1f 0x7dc29585ea91a7) (w 0xa2c14481a89c23 0x2bf61038afc9c27 0xa0614482810755 0x724144c11d19b1)))) (q (q (q (w 0x96c13183489c2b 0x8dc1ff861c9c2f 0x2a5e2978a969c33 0x16262c785891601) (w 0x267a70dc2970d29 0x28b61ab8305145a 0x382a70ec33119fd 0x48c1824e1f877a)) (q (w 0x1f5c4e84e2185c6 0xa6e14d820293a3 0x5ba711c13b0629 0x53a712c16d01b6) (w 0x30cc3064e278f16 0x38a639887209867 0x3582715c3e3082d 0x40c0b24d618246))) (q (q (w 0x2de602f8b789c5b 0x3fe09a80ff02d5 0xee2717c13b02d9 0x79c0b3810301fa) (w 0xd7c0e483909c63 0x38d61aa8a409c67 0x216a71bc0f51c29 0xcbc3dd485b926a)) (q (w 0x38ee6da8e398656 0x352a440c8810715 0xf8c5b94d4b9a32 0xfac0988b9c96e7) (w 0x38f60f18390973b 0x349a71fc11d1351 0x21645b94d2780c6 0x349c1204b73936a))))) (q (q (q (q (w 0x18e03184029c83 0x2d7a721c6871481 0x16442e14e459372 0x3d449a4e478972) (w 0x392e1af87149c93 0x16642e5883f13a6 0x4446504e4d8d06 0x199c3328a409943)) (q (w 0x2ac65588a0c9c9f 0x225c36f885d1b85 0xf8c3418a0d1562 0x39461e084f89b87) (w 0xf0449a4e5381ea 0x1d944344e5581ea 0x1a43ab87c090d3 0x178a72bc2c100da))) (q (q (w 0x4843b04e5989b2 0x29f42014e5b822e 0x397e15e838a9cbb 0x1732730cccb1481) (w 0x13642a44e638ac2 0x1ea22a4c5e70bca 0x116c35e4e658ee6 0x11fc24284169ccf)) (q (w 0x399673282029cd3 0x39ae1ae83530f71 0x1a0c736cb7f138d 0x1d0c2be8d009cdf) (w 0x10c421285fe9a03 0x39c636c8608884b 0x1b3a739c683141a 0x20c7164e758c9e)))) (q (q (q (w 0x39de1a787b49c5b 0x18225cec2291739 0x5aa73cc299053a 0x12bc5204105820a) (w 0x9dc35e4e7b9836 0x39f62978d5884ef 0x1472502c3c11409 0x311c20f4e7f9cba)) (q (w 0x3a0e07d875a9d03 0x262a742c5931acd 0x11fc35d498b931e 0x1ca4391448b8916) (w 0xf1c60584f2931f 0x1ec441b85669817 0x3a2622385669d0f 0x261a1f7c3ef0a0d))) (q (q (w 0x102c3f84e8b8d6a 0x102c3f94e8d8042 0x142c0a784850042 0x13e422e89a90aa6) (w 0x1f7a205c4e509ee 0xbf2242c33504b2 0x1b5a2a9c32f041a 0x382a3efc66d0c86)) (q (w 0xeba747c3c307be 0x2942748c33f0e86 0x36d25dfce73177e 0x8ec30e4e938ec2) (w 0xdcc10382668477 0x262c189831506de 0x3a460fb8e909d2b 0x11225f4c70117d1)))))) (q (q (q (q (q (w 0x1c4c2438e978dfe 0xc6c3894e998e2a 0xf7c1164e9b8e02 0x20cc41b877f0fb2) (w 0x1ed2116c45d0ace 0x3a223ecc35106b6 0x1c0c3e34833888a 0x11743f847038f6a)) (q (w 0x3a3a3e3c4f709f2 0x399a3f8c3bd07ca 0x122c2a78e8708c6 0x399e1ba8be68917) (w 0x159a744c2070621 0x1fea602cc050a9e 0x1a946de4e8f826e 0x26ae4c589aa9d3b))) (q (q (w 0x2702133c98b04cd 0x262c53f49c19316 0x2bee4c58afa94ff 0x2d92568c98b15a1) (w 0x262c5be4b659316 0x19fe4c5867e96fb 0x2f32533c98b14cd 0x262c5e24bcd9316)) (q (w 0x22be4c588ae978b 0x2372005c98b0015 0x262c4dd48dd9316 0x24de4c589369377) (w 0x52008c98b0021 0x262c61640159316 0x31164c58c44985b 0x2e62618c98b1861)))) (q (q (q (w 0x262c41e4b999316 0x2b7e4c58ade907b 0x309a610c98b1841 0x262c4734c279316) (w 0x35be4c58d6e91cf 0x3592518c98b1461 0x262c6b64d659316 0x377e4c58dde9adb)) (q (w 0x367257ec98b15f9 0xd543dc498b9316 0x3a7e5d188109b3b 0x204a750c0150ff5) (w 0x204e00580150022 0x1c8a751c6410871 0xea2752c3750e6e 0x278c6e74ea79356))) (q (q (w 0x23c3278d4c93c7 0x353427f85e09d53 0x26aa27fc64f09ae 0x3aae1d483af059a) (w 0x243646480f51219 0x3a7a756c59312e1 0x4c004800f040e 0x2c00a87f49d3f)) (q (w 0x26ac51883ac8feb 0x3aac1a1833b1d5f 0x3ace0fb8eb18e56 0xebc1d4836f1461) (w 0x2f3451888e09d6b 0x36e2470ceb50676 0x1c243778dbd0d7e 0x29f43544eb78bce))))) (q (q (q (q (w 0x1c2424a86bf02ae 0x99a0abc5e70bca 0xf20a1cbc50286 0x447504eb9813e) (w 0x14f46cf4ea18016 0xcac19787b89b3f 0x22f407a89089d77 0x14f4047888a917b)) (q (w 0x242633685fe9117 0x3aa275ec3e50a15 0x17b42fd4ea98a7a 0x13fe29e84fe9d7f) (w 0x233c45680f91161 0x3af60988ebc9163 0x93a760cad10e11 0x5aa761c2dd0c9e))) (q (q (w 0x1fea762c08f0a7a 0xd047574d859b0a 0xce639b8eab0672 0x3abe3948ad11d6d) (w 0x3aba75bca071519 0xdec6de8ad102ae 0x293a0abc7290e46 0xb441334a4f826e)) (q (w 0x168c7434ec7858e 0x20f2764c45d0a9e 0xd6c520483d9d3e 0x3b3647684f89d97) (w 0x247219cc1f10671 0x237e46f89111d62 0x3b12488cea51255 0x13e227fc08f09fe)))) (q (q (q (w 0x37643544ac99592 0xb0c16681429d4b 0x1c7a0a1c375074e 0x101424c8ecf8936) (w 0x1c8424f85b69da3 0x19d44e045b78e46 0x1afc3508ec09da7 0x3b4e3938ed29d83)) (q (w 0x19d412882830e11 0x3b56393864f05a2 0x110c03086410809 0x3b5e2d885d70876) (w 0x247276cc11d1191 0x19246e54e8f9d1e 0x23c29e843f0876 0x130c354871e9b97))) (q (q (w 0x10fc21d86410bae 0x3b7601287c69db7 0xbd276fcbcd074d 0x3aba770c32f041a) (w 0x3a943904e9d9d3a 0x2a144888bcf0b62 0x3a7c41e8eab06ea 0x384c4e048df91be)) (q (w 0x2b3a488c7290afa 0xfc61f88dd306aa 0x18ec34c82d10d9d 0x374e2698ea0950b) (w 0x1fd2709c57d1d39 0xdbc13347f58022 0x3ad45e18bcc9d3b 0x3a7e3208a129787))))))) (q (q (q (q (q (q (w 0x87a74ec3731d39 0x3a96123824f0c8a 0x387a6a8c53d1aa1 0x1ebc1014e1f8786) (w 0x39c07987608407 0x13e41e0840a9dc7 0x3b9e34587109dcb 0x302a774c7611d31)) (q (w 0x3bae4278a070bda 0x37b2776c6ff1d0d 0xe2a6bacd750cc2 0x87a1c5c7111c36) (w 0x131c2f34ded8146 0x1a2c35b4eef8e7e 0x3bce56881a89de3 0x3bd61f18b750a0d))) (q (q (w 0x3bde6df821f0491 0x1eae11587ab1601 0xb7a6cfc1eb1b3d 0xa6c38a42df979a) (w 0xda474c429b959e 0x9cc3b0875b0f6a 0xbdc22e8e9b004a 0x33b417184f905f2)) (q (w 0x15f40f581569df3 0x2df41618b649df7 0x3bf60f48eb59d6a 0x294a488c9111789) (w 0x187277fcdcf13fe 0x18626c8c63f1b22 0x3bc4634f018cc2 0x28ec48540ef91ae)))) (q (q (q (w 0x3c0e29d8a029477 0x3c160f5853f02d1 0x10f2783c9dd1475 0x2c0c35d4f098776) (w 0x3c3637387fa9e17 0x2bca787c1370266 0x7446514eb79d6e 0x2cc42b18c5e9e23)) (q (w 0x291449e4b3189ca 0xf1c04d8794948b 0x2e842994c5f8aca 0x3c4e70f84f89743) (w 0x2bc278ac72f1e05 0x356278bc9a913ce 0x643af4d598a82 0x3b0e0468ec29e33))) (q (q (w 0xad415f8c97049d 0x3c7634e86189e37 0x3c7e26484d310f9 0x139427c8b271389) (w 0x3c8616c88a8964f 0x4bc788c5931e21 0x3c961e38e869e47 0x235c07781d51659)) (q (w 0x12ec3b340ef918e 0x1da44d4476795e6 0x3bac4204f278b22 0xc2c1018db49e53) (w 0x2c9452886890d16 0x2b5420542038e2a 0x1f3c3ea8a070f12 0x2dfe3418b7e9e57))))) (q (q (q (q (w 0x1bf2796c1ed0749 0x3cc63268f2f8e8a 0x3cce31f86a5190d 0x268c2248b9d0ec1) (w 0x20c03b87fa973b 0x3cde56089a89e6b 0x112c24883db0885 0x1ac420b4f3998aa)) (q (w 0x3cee3f6887e8d63 0x2bca42ac8550bf5 0x28247234f3d9412 0x2ede15f8bb69413) (w 0x371279fc2210499 0x1a0457c49ff93fe 0x2be61f18dc5082e 0x21527a0c7cf0609))) (q (q (w 0x389c4184855878e 0x193439c86fc9c4f 0x3d1613586b69e87 0x1dae1f582290ed5) (w 0x9324ebc35913ad 0x8943044f478412 0x1410f46878d0e 0x3cfa7a4c27d1b22)) (q (w 0x202477f8f3f8412 0x3d241274eff89ca 0x29842794f49849a 0x2226444824e94c3) (w 0x35279dcf3b0721 0x3d362448f4b9002 0x34864548c971a41 0x2dd675e83e516e9)))) (q (q (q (w 0x2b42617cc2f02a1 0x226c48b4f4f8562 0x141c4168ad510be 0x245e1f485a10d1e) (w 0x3ade2f684e51d6d 0x3ad27a8c53f1e61 0xb6c4c94f5383e2 0x2be43318a609eab)) (q (w 0x206c42c83c10bda 0x13945798821100e 0x7dc26b8a7e94c3 0x260257ccea91116) (w 0x33f477f4f579876 0x201c1f1897b17ae 0x13944a58dcf105a 0x3d662a08a0299fb))) (q (q (w 0x2d941a086a115f5 0x99c57e8f1c9eb7 0x13e417785fa9ebb 0xbbe503884f0dca) (w 0xd641ee87590609 0x7240a6475985c6 0x3bc615c8ef09ebf 0x3c127b0c069029d)) (q (w 0x23640f58cef1e1e 0x3d8e29f80e301f2 0x26742818b8b1741 0x1a5c1ee8ab09743) (w 0x19440478ec50b4a 0x216c6e24ab19296 0x260c3418ab10782 0x3d8c5d0811114fa)))))) (q (q (q (q (q (w 0x267427284ef123a 0x216e4ce89d70a7e 0x2e2c21f83dd0a0d 0xeec5eb8651011e) (w 0x1f244da882309f2 0x140c7b182f70f86 0x2472558c53f09ca 0x1b745588ba193ae)) (q (w 0x216e4ce8f0710b6 0x5b478280fd1e69 0x2e82558c1eb0a7e 0x7ac6778ab11e1e) (w 0x3c1c29f885b10e2 0x1244202485b933a 0x3852558c43f0886 0x3c1c07a85031716))) (q (q (w 0x1d144ca885b1192 0x186a42dc9990e5e 0xfa46684ba18d02 0x216c4bd4cd18b42) (w 0x3d9603087fa90b7 0x90e0b282430629 0x26d43c488230815 0x3642205c7c30f92)) (q (w 0x33bc3fd4f67846a 0x3dae37489989ed3 0x367c46b485b90b6 0x26026cfc0e301f2) (w 0x3db6110823514a6 0x29027b7c1e70ded 0x6e438a8481053e 0xcac2b0855d1446)))) (q (q (q (w 0xd7c3d0889b065e 0x2b540748f1103a2 0x139408889a91062 0x26827b8c591127e) (w 0x2db41dc49ff93fe 0x5ac34b810301fa 0x27fc4a58541011e 0x3a4197832b16de)) (q (w 0x158c2b0855d11b2 0x24fc47984e509de 0x2cc27b9c59112f6 0x13945c34f7581f2) (w 0x1a5c1ee8af4970f 0x1504047816b01c6 0x260c7b98b871296 0x19342c88f7114fa))) (q (q (w 0x3c1c277874f133a 0x25ec42d89710706 0x3dbc4554af59332 0x172c25c84bf1296) (w 0x23644da8103107e 0x164c0e88d671352 0x139408881331d1e 0x21145a34f6f85fe)) (q (w 0x12e41f18b0b100e 0x124401784429eef 0x1a5c5b684051e72 0x19442a0808f02d6) (w 0x29f44c18f771296 0x13bc57a8b0d1ede 0x216c4b88f070a06 0x3c9a017c99912f6))))) (q (q (q (q (w 0x216c4b8899d1582 0x2cca57ac02f123a 0x2dd61f28b750086 0x162406a89b71351) (w 0x3ec476875b1b6a 0x38d22c4c56101d6 0x201c18280d5069e 0x2094410820d0fae)) (q (w 0x15742c484f914be 0xb8c1e08b750ac2 0x139478889b789ca 0x38d60888f07127e) (w 0x22ac1ee84bf1699 0x6f40f38c550b26 0x44428186f7177a 0x3dbe04785410ca2))) (q (q (w 0x36c34b81031ec9 0x23c2a086511ede 0x2b6c52e8e1c9edf 0x3dbc4a54f7985c6) (w 0x23644bd84ef1c6a 0x1394783891d1ef2 0x24fc56089b69c6b 0x24747918f07123a)) (q (w 0x2b045a749b789ca 0x22ac0de83dd097e 0x5ac6fd816d0d2e 0x252c3288541011e) (w 0x3de446c8e35136e 0xbc48e8af5161a 0x25c478384e509de 0xbe4cc897b10b6)))) (q (q (q (w 0x13941e089ed1341 0x12e41f18ac8936f 0x3852564c4e50782 0x3c1c07a8af58b26) (w 0x216c4b8802f1192 0x216e1508240805f 0xc1a586c251049a 0x1ba40174b4f8442)) (q (w 0xd5c6bd402f9332 0x24746fdc5931af7 0xc1c79f8a349c6b 0x25e4795840b0c6a) (w 0x102e17180f51276 0x36fa791c6891481 0xe861d08b65045e 0x3cae01789df1331))) (q (q (w 0x235c2a181e91c0d 0x36fc2c98d670c82 0x139428184ef1106 0x24aa79fc2350b76) (w 0x2c744554f79805e 0x252c7238d730ab6 0x40c37d85410742 0xbfc0998e8f19de)) (q (w 0x16443a3899511e6 0x1146e043a183d2 0x25ec7a68913082e 0x20a450384e517ae) (w 0x12e4203882d100e 0x1a0431889828df7 0x1bec1b58bdf021e 0x226c4ca8f0709ca)))))))) (q (q (q (q (q (q (q (w 0x3dba087c91d15aa 0xe84087894b0dd2 0x281c41f8adb11b2 0x4444d48829136a) (w 0x33b478384e509de 0x26647bc8747132a 0xbc4fe85911192 0x1b64667410f9e56)) (q (w 0x16446e183e31342 0xe746ac43a18d06 0x29f44c183a11296 0x21a2667c747132a) (w 0x9c45f8866b0e02 0x158470086b50e1e 0x17bc3188e470d02 0x1bec43d883f1136))) (q (q (w 0x164441689b515aa 0x13941d089830972 0x16446768cc104e3 0x7a46b388d88cd7) (w 0x2474335894b1ab2 0x23242c8810f199e 0x3c1c27289fd132a 0x3de43a38f2b005e)) (q (w 0x37b4128410f9332 0xb640f680d10bde 0x129c25688ab0fe6 0x172c57880670042) (w 0x194455081cb0296 0x20fc4a588d909f2 0x15842ae878b140e 0x20a44da82710ac6)))) (q (q (q (w 0x4444d48b611062 0x51c17684e50a06 0x16444ca893f01ea 0x3de43a3810f13fa) (w 0x3cac0178f071332 0x217c44d8bbe8df7 0x2b82434c82d15aa 0x2bc656d856303ae)) (q (w 0x29f44c188691c7d 0x27f42c889950df6 0x26647bc8747021e 0x31f237dc02f1e56) (w 0x22ac183865105b2 0x9c40f087d71296 0x48c4d48e091062 0x164437d891d05c6))) (q (q (w 0x3d449f89fd132a 0x3c1c7bc8747021e 0xbe4cc8f2b005e 0x3aa2087c39b0621) (w 0x9c626b888b14fe 0x170a37dc75b0fb1 0x12ec4fa43ef87de 0x7cc46b88a915b6)) (q (w 0x2be253fc1bd03d2 0x2524463896f116e 0xe561ca872295f3 0x22a263ec4d10bd5) (w 0x2fe448d4cc1838e 0x133436b4ccf8b0e 0x20940d689d09b87 0x139427b8b61165a))))) (q (q (q (q (w 0x353a0d6c11d01ea 0x295470e49d18412 0x1ba47818bd69bdb 0x5343c18a0709f2) (w 0x232407a811d0392 0x3c1c2728f511256 0x1bf271fc999005e 0x2f8c4ce4f2b8c7e)) (q (w 0x206c5038859151a 0x2f5c2728f6309f2 0x17b4781894b07c6 0x191c4bd863f1306) (w 0x22127a6c53f0dfa 0xb8c4eac9d515ae 0x260c1f18f4d123a 0x3c0c37e894b0c7e))) (q (q (w 0x24ac4ca88c90a7e 0x38fc4cc802f1e0e 0x3d9c02b8f489e9b 0x33927a4c63f046a) (w 0x3d8e4da83071736 0x3d227b7c6831b89 0x1ac466f4f498dd2 0x260c2f683e31b8a)) (q (w 0x208442c88071e92 0x2f5c4a584f91036 0x140c3748f0312f6 0xd5c4df46b189ca) (w 0x37160918cdf8392 0x24ac4ca86b1123a 0xbb471f8f4d01ea 0x1ac64cc802f1e0e)))) (q (q (q (w 0x3dca71fc3790cfd 0x3dc45c389950c9a 0x25c427285910742 0x25ec4a5892b0d62) (w 0x3d647a489830dd2 0x3c1c176802f1332 0x2dcc7a54f4d8a06 0x8842c9812d1b82)) (q (w 0x2a340888315140e 0x25c4272864d19fa 0x2f5c4a5893f0d62 0x3d647a489830bda) (w 0x25ec2818f0705da 0x267401789990dd2 0x3ddc4ca4a8d9e9a 0x3d244bd8983151a))) (q (q (w 0x3c1c17685030dd2 0x252c49586b112e2 0xbc4cc88c91eb2 0x24ac35889711c6a) (w 0x2bd44b84a8d9e0e 0x24ac54680f50d62 0x2d9475546b19e0e 0x38c0338ac6951b)) (q (w 0x14fc0fb8d0902da 0x7a45b283ae958f 0x34263318d6a96e7 0xeb2546c1e91519) (w 0x2a3654683770586 0x1b5457d843714f1 0x4444588b60886f 0x50c189858716ca)))))) (q (q (q (q (q (w 0x22c6281837517f2 0x2fe459b822f1991 0x332466a4afb9746 0xb3416189ab1c52) (w 0x814103824897f3 0x284c217824e9993 0x376457d4e29846a 0x1b5c627824895f7)) (q (w 0x182422584c50442 0x22c44c282ab0bda 0x1a0416d8cc90bde 0x51c1768e29198e) (w 0x3d427b881b10b2 0x17bc16d843709ca 0x313e32386fc9163 0xea2664c11d1b9d))) (q (q (w 0x3766194834d037a 0x21840888ad51b9d 0x2f5c1f18f6f158e 0x18fc323898312f6) (w 0x13947a88d17132a 0x3bf446c4ac79296 0x3d244c183e316aa 0x252c47982ed0a06)) (q (w 0x2b0467e4b559eb2 0x2b045b04cfd8bde 0x2dcc46c80f90ac6 0x33f44c184190d3a) (w 0x1644479864d05b6 0x3d64563897116aa 0x247433589950eaa 0x252c563897116aa)))) (q (q (q (w 0xbc78388c91eb2 0x260a335c9990d62 0x252c2818f4912c2 0x37644d849619e06) (w 0x258448e8e211abe 0x1f5c3c5876f136a 0x258617688251036 0x3c0c4b08b2b09f1)) (q (w 0x2664358802f09ca 0x2586783866b01ea 0x26544c18ac912f5 0x1bf4326863f0c8e) (w 0x140c27784070a8a 0x4746bb4ac792e2 0x9241108bb910c2 0x131436b865f050e))) (q (q (w 0x331c15589830896 0xb6c21b8e290d02 0x47478b44378bde 0x3ad40de81ed1156) (w 0x10dc4ca8af111b2 0x164438588f309ca 0x336221bca030ca2 0x2cae091865f8396)) (q (w 0x10dc4bd4b5581ea 0x252c5aa891d0dd2 0x25844b88591158e 0x3c1c335814701ea) (w 0x10de4cc86b1005e 0xca407c82e319e5 0x2f5c75588d911be 0x139437481f70672))))) (q (q (q (q (w 0x3d64479838305da 0x23642b18eb68cd7 0x140c7a489831dfa 0x3d644a588f305da) (w 0x2a3246fc66b12e2 0x29844c1496183d2 0x13d2530c64d1b2a 0xe54455858703b6)) (q (w 0xbec104825105b2 0xe562b180f90652 0x3aac0de85930b89 0x260c033863f072a) (w 0x265425c8ac91226 0x237c48e82e314c2 0x3e47ac894b0782 0x201c412876f0ac6))) (q (q (w 0x2b6c50388411042 0x25c4479896111b2 0x260a1cac4e50cd6 0x13942818f491992) (w 0x33c227acf031296 0x26d427a891d0246 0x13e4412881b0f16 0x3c0c19c8bd711b2)) (q (w 0x3d447982ed09ca 0x1ba44bd83951192 0x26643588437133a 0x236219ccf07005e) (w 0x331c1d3856316ca 0x2bec59b82db1162 0xe5446488f306ea 0x194450186e912f6)))) (q (q (q (w 0x164c5aa44f5933a 0x2b1c4a584f5123a 0x232407a833912e2 0x2674374897b072a) (w 0xbc78386b1086e 0xfa4705402f9332 0x302c743433987d6 0x1c5436c86ff0d12)) (q (w 0x213c44d8af30a66 0x26a44148ad5140e 0x90c08885a506be 0x38c07c88d703d6) (w 0x25bc49d8f0709ca 0x26a40888a7c8487 0x13e440d89b50b4a 0x17bc27286530486))) (q (q (w 0x1ca44cd89490782 0x1cfc4c987431252 0x2942121c02f12de 0x14ca1cacf6f153e) (w 0x213c44d85fb0db2 0x353c4148ad50412 0xf04088815d1352 0x29f40998e070b4a)) (q (w 0x57607c88d703d6 0x141c38a83dd1741 0x13e440d89b513a6 0xe544c0823502ba) (w 0x264c12185a506be 0x1d0c39f899b1252 0x3c1c272896f0e52 0x5764a483c1005e))))))) (q (q (q (q (q (q (w 0x13944db8dad1de9 0x3b82121c5910782 0xbbc44d8c070dba 0x1a4434789290ede) (w 0x1574418882915aa 0x26844ff87410ac2 0x260432985ed170e 0x24ec0178f0709ca)) (q (w 0xbbe4a483c10bde 0x7a4703813314f9 0xbbc31d83958ea2 0x140c2dd85430e16) (w 0x164c6b388d709de 0xbbe783815d09ca 0x35458583e51b81 0x21044218a07156a))) (q (q (w 0x1c9c4c984b9168e 0x1394177899b13fa 0xf0449d802f1e0e 0x3bfa177c15d1292) (w 0x3bd412180670222 0x90e2c883c109ca 0x288c0f384bb1151 0x44409981d11c0e)) (q (w 0x25243a08a7d1252 0x235c1218981072a 0x139438585911ace 0x140c2dd85431292) (w 0x3ddc4c0424389de 0xf746ea82e0872b 0x164c6a78b4d042a 0x20c6df81bd03ce)))) (q (q (q (w 0x44409988831c0e 0x235c1ca8a7d046a 0x1c9c4c984b916c6 0x90c4cd89fd0e56) (w 0x5742dd854305de 0xbc783850309de 0x266a0aec949118e 0x25bc017872916ba)) (q (w 0x2d746fd89fc8487 0x3c1c0ae891b0486 0x90e158830e82bb 0xbc177c6ef12f1) (w 0x10c20f415d82ba 0x19044e8845e8087 0x1b6437f86890d16 0x14cc5f487151302))) (q (q (w 0x2b54427889b14a2 0xd7c2d2893b1052 0x22a41988bb6872b 0x7ac0fa898111ae) (w 0x4446ad8a7d037a 0x3c1c2d283951352 0x1f3a1cac993011e 0x275c48d43e99bda)) (q (w 0x1cfc4948395083f 0x301a21bc02f0e86 0x6e438a8483053e 0x20c456a87a11136) (w 0x288c78889a908b6 0x7445cf859109ca 0x378c6e4429f86be 0x13d607e893d149e))))) (q (q (q (q (w 0xf6a2fdcd971c5a 0x3b1c21e817b08e6 0x3724128893d0d96 0x5ee327808f11de) (w 0x2f2c5b7856110a9 0x87c1bf830f0442 0x17b42f7870b0412 0x283c2b08b6e88e7)) (q (w 0x5ec11083dd1796 0x13942778473049a 0x16442f7808f1276 0x5ee2f68b9f0c9e) (w 0x36d42248f290b8d 0x57c0bd80190ec2 0x139453e8981122e 0xd7c0e88b9f0b22))) (q (q (w 0x49c096832b0652 0xcbc14f81110bf6 0x1d44327893b01d2 0xe0c4b78f7511ae) (w 0xbb438585ef086e 0x57e27785031e0e 0x57c0b5810309e9 0x3a4197829f0222)) (q (w 0x17bc047893b05da 0x3c1c4b78f7511ae 0x1c2c1c187510c9e 0x1eaa0afc41f086e) (w 0x33446ee83eb0532 0x3bac5f18a511ce6 0x20a427285ed0d06 0x2b5444d882d10be)))) (q (q (q (w 0x43c79f417b9352 0x4cc0bd8981046a 0x164449d8f070222 0xbfc01787411326) (w 0x13dc1e48e9287d7 0x22541048a0714c6 0xd341cd8a51048e 0x268c0938a4f0466)) (q (w 0x21a40bd893d1bc2 0x260407180fd0bda 0xfac53e8e2d1b2e 0xbfc6b388d703d2) (w 0x3c1c272850309de 0x25bc2c8808f1276 0x24a43a08993086e 0x3d1a0bdc02f02be))) (q (q (w 0x1b64110845f0c82 0xc2c344868b1302 0x2fa452887131402 0x213c44d836b17be) (w 0x20c44148ad50fae 0x23c49d81111352 0xe6e78382e30b22 0x1a1c3dc820d08bd)) (q (w 0x1b9442f87b30e02 0x20b42b0855d109e 0x26a45b08cd11052 0x17b4171859109ca) (w 0x1bfc5ce43eb8d06 0x1b94556885d1b76 0x225444b876f1dd6 0x16442728a51113a)))))) (q (q (q (q (q (w 0xfac09485ed05c6 0x21dc25f86ba883f 0xad416c88591152 0xd3418083a51772) (w 0x260434183eb083e 0x38b407e893d0212 0xbc78382ed068a 0x38c1cd85ef1276)) (q (w 0x359c46b81e91b2e 0x264c0bd891b0736 0x16440af89290e82 0x140c277843712de) (w 0x57e0178f0709ca 0x5ee1ee83bb13dd 0x15cc2798c371e11 0x38b445d43018ab6))) (q (q (w 0x235a1cdc1e91b2e 0x57c17743eb9ace 0x27c779415f805e 0x22a40f38081058a) (w 0x20fc5a384a7097e 0x3c444d4855b136a 0x40c2c988ef09ca 0x164c6b388d70103)) (q (w 0xb1608884e51106 0xcac3b588ed05ed 0x11243d88705069e 0x139452a8eeb0dca) (w 0x10de2f68f0705c6 0x164c22fcd791109 0x444162891b05c6 0x2912239c02f1e0e)))) (q (q (q (w 0x13bc6cb84f581fa 0x164c6b388d70a06 0x25bc2398f0709ca 0x212c3f68d1c8cd7) (w 0x12fc15f8a47168e 0x235c33581e71152 0x139423985931ace 0x306a335cf0712de)) (q (w 0xcac42587b90fda 0x12fc15f89fb168e 0x1d6c3af88a90fb2 0x38b4096812703ce) (w 0x235c33580190102 0x13942c98d6703a2 0x2f14134893b1e0e 0x1c9c4c9847311de))) (q (q (w 0x27f44cd872912de 0x3d02239c15f005e 0x10de78382e3086e 0x1ac60f282bf0721) (w 0x11cc365cdfb1235 0x1ca44b789fd1e0e 0x574017815f1336 0x201c021415d918e)) (q (w 0x3af41f2882d1666 0xbe419782108087 0x3c9427b415f85ee 0x29545038e1d09f2) (w 0x142c012822c88e7 0x387417c84f909ee 0x1f5452a8a0715aa 0xb8c27283050f9e))))) (q (q (q (q (w 0xa6c56b8ac2845b 0x112401189171d32 0x26a2011cf0709ca 0x27e435846e5910e) (w 0x894381470583ca 0xc0c77083ef0bda 0x1f5c3b789b51082 0xb8c412881b140e)) (q (w 0x1c0e25f870487df 0xa6a382c5f50d6d 0x274c5a087150c0a 0x2b643d4829b936a) (w 0x206c10787d70eae 0x139427c8a5f104a 0x3c9c094813106b2 0x8240f28d208c0b))) (q (q (w 0x1a4c14882f91452 0x88414d87ad0f86 0xd6432782e315b2 0xa6e49d87570f52) (w 0x2b5444e8ef91681 0x1f543eb8a55140e 0x8c48b829b0f9e 0xf1c1ac84e50892)) (q (w 0xf243ab87a90ec2 0x24ec0988f070c0a 0x13da011cf270252 0x1ffc011855d07de) (w 0x18141e487610eb6 0x101c49d8f0709ca 0x3c9c094813106b2 0x1d0c2c8896e8047)))) (q (q (q (w 0x266a094c92913fa 0xbc394829b8b4a 0xe4a1f7c59312de 0x38dc7834605857a) (w 0xbc4b787431252 0x2bd43b5c15d07de 0x1eae783815d01ea 0x19c64b81e10295)) (q (w 0x43e087824e8f5b 0x1f7435a86890efd 0x3a6c13983350bea 0xcd607a82f712fa) (w 0xb6419a89c31649 0x6f40f085c11152 0x21ec44d84f919b2 0x20b456a876f140e))) (q (q (w 0x15842ae88311052 0x3d449d8b611352 0x1dac57888d7068a 0x139478383ef02ba) (w 0x24a43a0899313fa 0x57408e802f0f56 0x3d40f18cd8866b 0x12e425687f28b83)) (q (w 0x72c0a585cb0042 0x1e2c503883f09f2 0x15744188829136a 0x2d844c989a90ac2) (w 0x24ec2e089290e82 0x25222e0c4e501ea 0xf74253840f0882 0x54c5a085cb00ce)))))))))) (q (q (q (q (q (w 0x281c3c589b51082 0x16ec2a388251036 0x17d627781470a06 0x396c2838a691695) (w 0x48408b80211d1a 0x37d421c89488eff 0x172c1ee87f1094e 0x1e2c4da884b0a0e)) (q (w 0x13943bf81530f02 0x140c2dd85471276 0x45c4bc84ef028e 0x170221cc45d0776) (w 0xfbc3b58335023a 0x5760178f0702ba 0x161c47781570535 0x10da19ac1eb0afa))) (q (q (w 0x2bcc2a7883306ae 0x384c4c089e309ca 0x24ec01784e51336 0x235c4b7858711de) (w 0x10de15f8c5087df 0x1b6417880710716 0x2bcc6058c050842 0x3bac40387e3113a)) (q (w 0x26e43eb8a07109e 0x112418287cf0fa6 0xfbc2d0859b06b2 0x1d4c41d88750eea) (w 0x246c171804311da 0x22dc25383c1066a 0x15f40f585e50bce 0x3ac07c80fb11ae)))) (q (q (q (w 0xbc78384e501c6 0x161c463815d1276 0x22bc4cd404392de 0x29f444185a50106) (w 0x206c4da8dcf1302 0x13944a483c109f2 0x266c18687228717 0x220c01d85a5049a)) (q (w 0x23c32784ff1d52 0xe2e2c385ef0716 0x70c46b857d02ad 0xbc0de85a51336) (w 0x60a1f7c58711de 0x1aa469b8a7d01be 0x178426184cb10fa 0xf042ad8949116e))) (q (q (w 0xdec6de84f909ee 0x25bc77d872306f2 0xbea1bcc8ef118e 0x194a22eca630dc2) (w 0x91c11a830d1ab6 0x176c0b644ff84a2 0xa1c44180d10e12 0x13fc10a8283050a)) (q (w 0xafc45481f50112 0x20943f6838f056a 0x3bec46b833106f2 0x266c391834d14ce) (w 0xe2c4c983ef0b4a 0x23bc0178f0709ca 0x161c2f788c702ba 0x3d02141c04312de))))) (q (q (q (w 0x16842cd835908e6 0xc121bcc2e309ca 0x13e441287d717aa 0x7ac2f288b70782) (w 0xe2e17184e50afa 0xe2c46b83311459 0x246c17183791336 0xbc78380430506)) (q (w 0x161c463815d1276 0x15e443e404392de 0x125443e42838ada 0x20bc2f285e90ada) (w 0xde64b78949116e 0x24a40fb8eb10535 0x246a14dc8c711de 0x235c19a83ef825e))) (q (q (w 0x6ac1c7433581f2 0x11741048247056a 0x179c2be88d70662 0xc3c2538067069a) (w 0x201c7b68417083a 0x20843f6876f10b2 0xf0427c88251036 0x161c2728d5b1292)) (w 0x6ae19a85050222 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,1520415932510994187084163764002817279275647140456177262612),(19,126033025614159698469126149),(20,792726454290980997),(23,9297920179767735935061),(33,2765522453112216388793551057333355300719362070),(35,10551960982613844508679),(40,128450951049373550557331463),(43,127558852092039),(45,13825794191),(49,1035941177416278183),(57,21763099804354644795244548),(60,7969898751338826875015),(61,1117003218305491076),(64,23112760206314626321927955445046797112340556292118),(73,900812294652559497),(74,954862087519273109),(84,544759511306622050728527675525),(89,47522051017481406482645613344060481540),(91,389300641935232441916208542080816939974673),(106,99135754568063921825587268),(108,127242468005663734767976467),(116,572010483352567861),(119,614065413200738163195948572694),(127,7969961830870668173448),(130,7969952790685863182469),(131,8117540287063193264261),(132,8523422693281852891271),(135,77682044068785470446026888),(148,9482766000938252165184),(161,5192928272639515811843154218598552),(171,347130055658815803393863585041862202990745),(174,77682634256467102534393941),(175,762659319474267695125717221380),(189,60151327966379042438529044),(190,986374640124461203),(198,1144037465621504206),(199,708130115659372115452030590998),(203,102265387180181),(208,66498963579883003948712076),(213,12857055425155464793112293283293055311566951958604154459824151),(214,3394592769463074332697),(256,30225580658762184805892100),(257,285874654246201747948771095031146506943484295058210822),(264,1315106069726666756),(265,8560158544446727987336),(269,810742502202318980),(270,1026919682631073957),(271,1026919682631049348),(277,1324087980348203014),(278,9683563515260542841629544350213245661047360241684),(285,1044962120432017543),(286,8560329690579020873862),(287,1035923583082487942),(288,1035927981531652230),(289,1076460928000901270),(300,1806001728584532012),(307,102266259734690),(312,633898146196754203357199204505),(314,901327947130241644526205239364),(315,111225344837124888237309997),(317,126941195826498353548787724),(320,9445800424966601416864),(321,1139547060267884750),(324,3468379745756368805908),(333,626472621581014519846753796120),(335,2576128492271751886425419048910870),(341,1144045712428351662),(349,1248986025796747394734326425294449235749904430),(354,23112760206316952714309499731810612127894348505141),(363,77380587593332631719485585),(367,42540427909024748703827352296633925776),(373,1396149973036507155),(375,16980574308),(377,1866130252360779871084523250941964),(384,3791471090716486428303947950476205055042822226),(388,19647332212727234408218646),(395,8191322747112812363911),(399,128150638163960843855085594),(410,344406965955819688216817298154336693706773),(411,32038784983802034472189980),(412,2150190460839210870385628521054212),(444,5192923331156925390610921933045784),(446,9445881505702947012790),(447,139650863194285),(453,12857067688861236346638468274276450477030856107696351216844820),(458,185597556935396144752822188189873408059978044286869569),(461,41210611658986027037979723166907547782),(462,1157531219388539030),(464,314470925970277394523921989705),(475,887298196832829572),(476,896305396087570564),(479,107598567378292547061915721),(485,12027664488512367419431),(486,77078171670978891817230471),(491,1026937276964864197),(492,1026937276696404100),(493,1026937276964839556),(500,11474257655553352679453),(501,74959156637158852818255925),(502,12027736550504854511622),(503,136351656370199),(504,7424129475846127265390361259204661),(512,963883583378350214),(513,1035941177416278150),(514,1035945575865442438),(517,2765606853607532297826628350323533797063335958),(524,1121527164670107745),(527,95043005503199350957757562276294054639478736142376980),(530,8707894637619850805385),(538,72544146368541726703468748),(539,314470924531237678898573656081),(540,12454805894559122269251798030871771494220374381269913545400340),(548,15053020595190753755202),(551,932334193106534532),(553,986377388634980484),(554,119860593524899),(558,51177387458407621515406594586446168084),(559,28412966877254317213368342),(563,8560262140434176327816),(567,1153060606586691772),(571,131957302001805),(578,32038895677780574146494492),(580,15237582624165011775561),(581,61146779980866066734346384698002243612),(582,9445818439365111021737),(583,124825649582289029129879566),(602,12987016787981436035104),(608,2271892346101135253292025345753104),(630,983027757818548728225922727940),(634,614073574077502631812741111940),(640,76473450434700800018350225),(647,1121523314164293758),(665,1720444884831887425),(668,119311306506264),(676,42540326459839134726127979782523256977),(681,11363649248705133256724),(682,1071983720276877513),(692,262463237744553761983627837444),(708,9683608118112567831058002734686511118485280694278),(731,9445881506804203700414),(736,2865990164974727115780071646802448175365038102),(745,1013428126947221654),(762,464186359253862890693188512901901062447124),(765,1557201066345961140000309126055968286599905910285847961750),(770,11806425149670160703520),(777,68010194893611054185111712),(783,8781695141207319584934),(792,1121527164602982497),(815,29319919505400513385644052),(816,1144046262788087982),(820,586853704731496090487578239174),(821,22655773335708663184893144050569899276167847518273),(823,77380144830940816776732848),(830,1080994217999302828),(831,105015844151461),(835,108203030288100962167349295),(842,13503521126143398363182),(843,574473094970082794893888102536),(851,1144046262788341966),(852,1080995317645164718),(853,1144046262788145326),(854,1013428127551529110),(856,11806425167262682431505),(869,74960115867846837424103477),(872,8301940149613870915732),(882,28412966877252667945926678),(891,9187383865151929393300),(893,262463238002884740209226858500),(897,4169401061503622692881),(898,911158025127196121707256872997),(902,8762315419703491873508791253598240),(910,9482774990553374711958),(925,19647258394216945212899348),(937,1751936540138848260),(938,16913473636),(939,1769950938648330244),(940,492738522240456913618874048534),(941,1787965337157812228),(942,15237379929192538488851),(943,1823994134176776196),(944,1842008532686258180),(945,13134568226422340083780),(946,1751958533056086060),(947,250093207781356230902869655569),(948,103670074941846170930438166),(950,3514653),(951,3547445),(952,1860016886029533206),(953,1769972931565568044),(957,3481873),(958,126035017979635242799349786),(962,3449113),(964,3514649),(965,3547417),(968,3318043),(969,3350811),(970,1866192158128120523177374324523020),(971,16980574292),(972,3547421),(973,3383583),(975,3514655),(976,3547423),(978,3252517),(982,693321382816837225060522704916),(983,3350823),(985,14942340130748496445506),(986,1783483730447679532),(987,3187015),(988,1819512527466643500),(989,1842030525603495980),(990,3252551),(994,2531609),(995,56494218272293882079899336603882012676),(997,51177427936563469212387987540404125700),(998,72845455238512379174199438),(1000,3137847),(1003,3547447),(1004,1783483730917580844),(1005,3318087),(1007,77380587593330982452273328),(1008,80273342496875),(1014,3547457),(1015,3318109),(1017,2150183033198643116711202311913476),(1018,119860593524904),(1019,954843394345042004),(1021,138548264091780),(1022,1143994578694602878),(1026,1153058409375604889),(1027,3481929),(1028,31133566489239492302766102),(1030,981902380337037398),(1031,1153058409375408281),(1032,819735405523927094),(1033,1035947774888738918),(1034,684627416702812184),(1035,810728206269186100),(1036,1040453574210543817),(1038,2941269),(1039,25692699239112873404039188),(1041,3514709),(1043,2048756128993477216217928395104278),(1045,131404391702703),(1047,77380587521266241387438240),(1049,1567305453124837404),(1052,657604719426961424),(1054,9408978994412750372918),(1059,3514721),(1060,8892371098750474723463),(1063,3416421),(1064,3449189),(1065,3481957),(1068,3383655),(1069,1035927981732978822),(1070,3449191),(1071,3481959),(1076,849282180840613479260470698078),(1079,14610325770565971460142),(1080,1134992872366907445),(1084,279807698323500494243930701892),(1085,3481969),(1086,136354073264332),(1088,1391648023146627120),(1089,1116993323170717828),(1092,70126110063686956488917124),(1093,8892344063958369771673),(1094,77380661380311127124476073),(1095,14942340133497879494722),(1096,3137877),(1097,139650191073343),(1104,85771571437601),(1105,77380144799411771899838671),(1106,9408924968811891458255),(1111,9408924972107942928520),(1114,3210026235790281318420),(1115,119303454654488),(1118,8264952076524132671509),(1126,1148557009375518910),(1127,810733700538114069),(1128,9445881489758954578080),(1129,954848886466486293),(1133,19647258416744840498020384),(1134,77378373745326065200660625),(1136,77380587377132908953485472),(1139,9335065917328345809041),(1140,106389641527147772022104089),(1141,6493974569610130817105),(1142,15089819494550180372486),(1144,9445872508950931800237),(1146,7047444454062500708488),(1148,262468981064678267941168398340),(1151,13134568226422339821604),(1154,9445818464106941358256),(1155,102762421323924269040902169),(1156,9335137996365947764900),(1158,1135006072345108501),(1159,18740379517029239962648584),(1160,5172640914599883951850627909468308),(1161,99136086640987943144554504),(1162,954863182198022167),(1167,1265562078530797588),(1174,141303955308608),(1176,27808430103891370167140360),(1177,257520848017045989605989679112),(1178,15384967400829514850324),(1179,869296994543485073),(1182,136349240836228),(1184,5679589725277450111145773069705236),(1185,14647012062339038109700),(1186,119307279974472),(1187,118209782243481),(1195,981901280825409620),(1200,77380661164101506740494489),(1201,257520848090832965900827885576),(1204,13208364209916567248966),(1214,11363577184513824161817),(1221,77078356138407532741238946),(1223,1148557008301703358),(1231,1441187618913443869),(1232,12618036868861838114889),(1233,12618036870511105556559),(1234,1153058409375522969),(1235,2892057),(1236,1540282755446382614),(1237,1148524020670759074),(1238,1720444882952806462),(1239,11363577188362718978073),(1240,11363577188362450542617),(1241,1148536666665377990),(1242,3383639),(1243,31133566520765790011596820),(1244,3383607),(1245,77380661164111952100982929),(1246,18740379584583234373206036),(1247,25691961310803128658108438),(1248,5192928284428129117191315299475606),(1249,869298093987987519),(1250,10330568524683647590420),(1251,14093884496544566927422),(1252,26297272838392927807021076),(1253,13023973324872827199510),(1254,1540282755446104086),(1255,1396149973036736534),(1257,3383679),(1258,3210116313281057972274),(1260,136905372737737),(1261,2031797),(1262,181),(1263,141303955062848),(1264,13208364209916567396422),(1266,141304358969408),(1267,2892119),(1268,3137889),(1269,314473646385412920766806753312),(1270,1544781406935744532),(1272,77077323035185857238147232),(1273,15348127970173423058976),(1274,12581116359116990316576),(1275,1855536379099480096),(1276,1445708813008764960),(1278,17248010304),(1280,1720444883154198590),(1281,1153058408301666473),(1282,107598235323379625314820132),(1283,3416405),(1284,103065612104101949751353417),(1285,12654903335411828523040),(1286,14093884496544566927454),(1288,1589840494832894014),(1289,1044962120432017577),(1290,1044962121573015718),(1291,1445708812874547232),(1292,11400380605617169367072),(1293,14130642861308592652320),(1294,1040450275608436886),(1295,115465033918161135642271766),(1296,7933005284632488460420),(1297,38386973832971928358617110),(1298,14093884496543291547703),(1299,3137857),(1300,38387453479834795660148768),(1301,38387896273750158727315488),(1302,2398346975799809384470),(1303,1153058409979486409),(1304,869296994543542434),(1305,8117540287063462060180),(1306,11363577185613537116185),(1307,4685855830930679398425),(1308,314470926191642825358326612016),(1309,1474612),(1310,2039860),(1311,2072660),(1312,262470492037476332793191841836),(1313,2072628),(1315,12282150975),(1316,7748722306208515335563014614532116),(1317,1121514518205350023),(1318,140200686051478),(1319,855784545856987271),(1320,14093884491596093440062),(1321,13208332683068834390054),(1322,3416373),(1323,9445872508950931939516),(1324,9445872508949925167261),(1325,18135842874288826065534996),(1326,2793781),(1329,257522057164249056065618214932),(1330,855784546259771542),(1331,1148522920622260386),(1332,123314603042287727034376258),(1333,29319845709414273399390228),(1334,127554691555464),(1335,1153060607593250925),(1336,1585320401255964704),(1337,77380587521269540660576461),(1338,77380587593335931865440432),(1339,1531270607113969684),(1340,77380144857947019029061768),(1341,42374010718423070628583765729854226568),(1342,127005875314838),(1343,337592178876816052010961207455785266257973),(1344,42374010715938123606365895461245681800),(1345,999920078253432979),(1346,77380661380311127124451497),(1347,77380587593332631719485609),(1348,115465033918152339079282710),(1349,10939973686),(1351,8892235973167320187016),(1352,9445872482559699689625),(1353,38385793119740276106379296),(1354,7969952819276588228756),(1355,64987179116064012466552977),(1356,262466865186185465618499870747),(1357,7969898751338826875025),(1358,11437553318590417354790),(1359,3137895),(1360,117657945956485),(1361,972861642218995733),(1362,972861641278545941),(1363,7969714102104837128325),(1364,1013428677844263110),(1365,1387154318989631508),(1366,3449175),(1367,1724930340168548374),(1368,574473699433001609407595872390),(1369,1441221706257014832),(1370,3449161),(1371,972895730502393991),(1372,257520848090832965900962103304),(1373,1657386792460812336),(1374,3023129),(1375,1387141674270367780),(1376,138550679625751),(1377,12618144956902162448454),(1378,16711352344),(1381,8560081976655388745861),(1382,886458763938104537795170590758),(1383,1396149973036736550),(1384,1139514621251829917),(1385,38387896215219308503482400),(1386,3514711),(1387,2810167),(1388,11437553318590417379366),(1389,12544222866021097578525),(1390,1387199398496583700),(1391,77380144655275139454468253),(1392,1535780805556273184),(1393,1540282755446382662),(1394,19647332235247982129446932),(1395,12987016787981905764384),(1396,28412966863738020437475350),(1397,1013430327178879174),(1398,3514697),(1399,1950076232515354632),(1400,29319919496391666742566937),(1401,12544240884268099321929),(1402,3579060210200840708116),(1403,1153027620096827559),(1404,633900262407130738928445358104),(1405,9445881515598618747049),(1406,1040433780048076967),(1407,99136086640987943144570948),(1408,14610298737421724516418),(1409,3023201),(1410,13023869734385554604100),(1411,257520848017045989606124191776),(1412,279804977834523939713378205728),(1413,99136086627470547662479430),(1414,70126183859670450447646854),(1415,141303955308656),(1416,17047691390),(1417,2695449),(1418,1261083214357930004),(1419,18777394174305893411925937044559413268),(1420,15237582613718174720022),(1421,4685909890619016650777),(1422,66497856775238581375606917),(1423,1265547233580154912),(1424,29319845686869884097691656),(1425,972895730301067411),(1426,1720444882952634419),(1427,26297272829385728552280084),(1428,12544222866021097775172),(1429,29319919505400515398934548),(1430,27808430166941764950343700),(1431,2810165),(1432,38386973832974677137661972),(1434,881516070503235676836121051156),(1435,1153061708312879287),(1436,1396146124410372121),(1437,2629913),(1438,1445673074249875476),(1439,19647332181193240051105812),(1440,12618144956902162473030),(1441,10330415389651463372805),(1442,62870636653085369849487502),(1444,1873533183275270176),(1445,1544788004810915872),(1446,29319919505397767626555414),(1447,1396207697397170198),(1448,12752183319),(1449,39881383643390443131807643919503704200),(1451,2039976),(1452,1117010917370028164),(1453,1148541614467588279),(1455,1396151622304178214),(1456,3468402264857574031380),(1457,29319661241973536102719517),(1458,869298643609600157),(1459,12138101729434332725256),(1460,2109568691251538281200733216997384),(1461,8486475169635688054937),(1462,13356163207),(1463,314470321470415540720478142508),(1464,1116998822943662096),(1465,77378373691277921869865113),(1466,2109586025132282213268020843954183),(1467,77380144799408473029337248),(1468,972869339471618183),(1469,21103725755664602793293956060455157782),(1470,77378373722804218773110941),(1471,108203546882508916916019270),(1472,77379554476576516559077533),(1473,7969898751339095335045),(1474,61146779990769587196180854342714753090),(1475,31133566520768538924982345),(1476,127004733988935),(1477,139654889914463),(1478,12281241623),(1479,972865490711134341),(1480,1153058409979633880),(1481,1121528813870391512),(1482,9445602264932722991264),(1483,9445800424966467199136),(1484,9335137974922383736992),(1485,127558851551271),(1487,4685909893919564873760),(1489,140200686051494),(1490,1013431976379195542),(1491,15975623494759893843988),(1492,99136086640974748669059080),(1493,1531277205727518788),(1494,77380587521266241387331744),(1495,8302021240249378193558),(1496,1153027618216861757),(1497,1153027619761283232),(1498,140754602614959),(1500,13208364209916567396390),(1501,1148541614534877334),(1502,117659959222405),(1503,7748766888976957276835357435682910),(1504,12282282047),(1505,633901771793472790146952986774),(1506,1148518521837469846),(1507,12987079838376621940768),(1508,1261054627055607827),(1509,314470019275912684102266372134),(1510,1139516821281816738),(1511,1135011022027219100),(1512,9445881511752878506183),(1513,314466089898014508338383159316),(1515,1135032463845400645),(1516,9408956492909435797708),(1517,9445881519998141825214),(1518,27808430076882417256439828),(1519,1720444884026662967),(1520,1148536666665377993),(1521,13208440776058035019846),(1522,7261716721353962852079567725461605),(1523,1148557008100139198),(1524,210015244501051),(1525,1261025489527570439),(1526,1396149973036711961),(1527,1720444884831576111),(1528,1720444882952527919),(1529,33853944744784538091667500),(1530,1148557009375576286),(1531,1148557009375445182),(1532,631424684523288040274310537378),(1533,1135025315879510148),(1534,7261894951168312449307894763348000),(1535,886471457437845056170932953120),(1536,13134568226422474448964),(1537,214020291254243630300654520572190951057104303491694596),(1540,10551960975468025610262),(1541,881516070503235683983752314957),(1542,1071984270166909129),(1543,1148550411634532553),(1544,108312969494662),(1545,99135754568056224505602065),(1546,1040435979809579158),(1547,9408924972660920205478),(1548,972895727079120967),(1549,175926222905361),(1550,1720444884026376251),(1551,1153061708514468047),(1552,65894390187793823386845316),(1553,1071984270166646959),(1554,1085495069048758447),(1555,9445881505702342918306),(1556,19647332235236435579551764),(1557,1139547059999326365),(1558,9408924967160811716770),(1559,257515709381282286892631638024),(1560,9408924972108614082722),(1561,7261652348774667755357265938145318),(1562,72846304000439192561197192),(1563,1117025213370474697),(1564,139654888955999),(1565,1153061708514517214),(1566,2941239),(1567,122408425186410819356295234),(1568,119688342092277903713206338),(1569,1400689310483333182),(1570,1085473625552068770),(1571,122060220317767),(1572,122060219670551),(1573,29319919473846178935898120),(1574,138550679117847),(1575,1153058409174204585),(1576,38385793119740276307787798),(1577,8523395679932774949014),(1578,574473094970082794893887996036),(1579,373896278838049340145084588064),(1580,1589821251701473300),(1581,8560262142083443769477),(1582,574473094970082798742581878982),(1583,2048733844561317598386226358026257),(1584,29319919527918515347783700),(1585,1080995317645164735),(1586,9445881515601102094542),(1587,8191327264457543311495),(1588,38387896273767753061204000),(1589,572017632325673008),(1590,2941249),(1591,871608923411475773052359835680),(1592,1396198901975277618),(1593,1396151622304153625),(1594,11437445232199360462895),(1595,3456759802610970293228846808983953707041439748),(1596,13208337187768711651407),(1597,1585320400517718048),(1598,77380144799410672119685280),(1599,104465886994601),(1600,1148538315999994054),(1601,1148550411634417862),(1602,12544240884268098854917),(1603,1148554810150944999),(1604,1076486768202145926),(1605,1076488417469587590),(1606,122608969900183),(1607,1121528813937426625),(1608,77379554490087314904653984),(1609,77380661375804227284615342),(1610,35893456252259126297394106196317880464),(1611,136352931848208),(1612,15680241429891131244592),(1613,7969961814378463568020),(1614,1035941177416278153),(1615,69521536635570077278847113),(1616,1860069665540857938),(1617,29319919527919614859411478),(1618,999917878961954969),(1619,1148557009173881022),(1620,29319919505400513654079508),(1621,314466089897982970494594555924),(1622,314466089897982970496003866653),(1623,1860038328989687830),(1624,1535779155819012118),(1625,972895730301067417),(1626,1148554810352271576),(1627,111225344855152483302244369),(1628,1035950523265114246),(1629,8486475169636828758163),(1630,13208377720165357969481),(1631,14093884491596093464641),(1632,136349105791001),(1633,972865490711117959),(1634,3468402264857574301716),(1637,14093884491595489370191),(1638,33853944744784538091667493),(1639,9445881519996664537142),(1641,31133566480230643780583444),(1642,1148554809076883646),(1643,99136086640974748669124625),(1644,28412966877236173258014740),(1645,1035925232349929606),(1646,42041724001885539835292774635983650992),(1647,3136239256746529595414),(1648,12544240884268099248148),(1649,77380144799411771564171424),(1650,12617964804669589348377),(1651,1387141674270367764),(1652,75263934305763913476087968),(1653,27808430103891370167156756),(1654,67),(1655,7969754636151019479173),(1656,1261037034668236822),(1658,1585329197751713809),(1659,3579082729299630284829),(1660,77380144799411771899830473),(1661,1013431976378704022),(1663,11363577188362316300317),(1664,1139540463197888669),(1665,77379554490087314904318097),(1666,257522057164172478927826354196),(1667,118761685901462),(1668,9445818460804647592017),(1669,38386973864503722820165657),(1670,1396185707164639257),(1671,19647332235249081641074710),(1672,1585320401457348633),(1673,9187518998432538239112),(1674,15680200877151237996552),(1675,1121523865665151129),(1676,122060287959175),(1677,12101573076292473528387),(1679,1441205211435032624),(1681,9187518998432269648040),(1682,9187523510829600923783),(1683,118761685573767),(1684,12987016787982039588881),(1685,76472860125378542650794137),(1686,1441221704109490201),(1687,77380661308244735987212496),(1688,77379812613877415105822880),(1689,77380144857966262831538351),(1690,1139534415481462938),(1692,11437553318590417379350),(1693,111225344864159680946511889),(1694,1153058409979510953),(1695,15680241429891399680048),(1696,38387453493361538668937248),(1697,62871706577752443885592712),(1698,72845344589573134576918664),(1699,77380661380308926490812592),(1700,11806353092076257116189),(1701,8486502191785355886792),(1702,72846340934460285912645768),(1703,8560329682331811217544),(1704,8301940157310452310151),(1705,70125667467947571225632921),(1706,9445872506202152755387),(1707,7969961814377993674887),(1708,9187383865151929393302),(1709,8301940149613870915734),(1710,1153061708313141463),(1712,15237433991081509568537),(1713,1144046262788145329),(1714,5192923329041194566386265514852509),(1715,3579091735399373381661),(1716,2576128490155799620174094440783916),(1717,9445818463007429492817),(1718,1013429776953188487),(1719,9445881514498435940514),(1720,792726454291046533),(1721,1585320401457192977),(1722,76775645023141753464930473),(1725,3468379745758583644213),(1726,127006345191593),(1727,106115154436265),(1728,118209782292615),(1729,107598235323386772274618404),(1730,9297983264800424214660),(1731,1044931881915940873),(1732,1441187619047702557),(1733,65289927183388373549236359),(1734,57729602470344312693661716),(1735,4686022490505305563183),(1736,75264155630653002701127814),(1737,6752269527285920596103),(1738,140204444623079),(1739,5030592243528567645568295047970964),(1740,5030592243528567645568295047954455),(1741,2941237),(1742,122105418783589787358388268),(1743,5030594715478050810527864846721045),(1744,9445746396616225054880),(1745,1148557009173881015),(1746,1153058409375604951),(1747,7969754636150751002757),(1748,1040449724912705683),(1749,633902075796053850299794063534),(1751,77380587593332632860598448),(1752,1040449724912705686),(1753,1139543210634780829),(1754,123314344747336099095494722),(1755,594282856124500891624589729940),(1756,5192923328738667914020240177209492),(1757,11363649242107861958661),(1758,1148557009174143198),(1759,1044931881915957381),(1761,77380144848956864352297136),(1762,3210116310531607797785),(1763,9408979018054733668509),(1765,4868365156464516008258654713487513),(1766,954862087519248519),(1767,12618036865013211799574),(1768,107598567378292548068548676),(1769,9298172442926567243921),(1771,13577312602188096593959),(1773,8523409192380991725769),(1775,1013429776952729733),(1778,1121515609998917656),(1779,1116979029519540358),(1780,74961961145789340643000473),(1781,210469454010749894714980565017),(1783,6494015113553259995281),(1784,1135017066924613713),(1785,462801633109047799366691630839095225655302),(1787,38387564200851427920691238),(1788,1193490186344906756),(1790,32038674285319895036256262),(1791,2576145827361938038853907807453232),(1792,111225344864159682557190192),(1793,29319808824936074953621524),(1794,7969754636150751019143),(1795,614083548232077333611588821138),(1796,28412966877248818111520788),(1798,999917878961954963),(1799,4685855830930679373849),(1800,77379554481079565961142425),(1801,5172640916414822477991840629104788),(1802,3468379745758583398420),(1803,864795044384989340),(1804,1044962121572753543),(1805,13503521126143398363185),(1806,11363577191111095369757),(1807,2150158272886700121074969509773318),(1809,118209782268057),(1810,972865490711109768),(1811,1544748417559986184),(1812,70126220910802178286157993),(1813,99135754595085519656919108),(1814,6235720159176139391109),(1815,7969961814378463568008),(1816,4381493223491685054086858595696774),(1817,1441221704109391897),(1818,76169041687461466598809653),(1820,15089914069593136472110),(1821,17614238568164229386743457245607403566),(1822,11806353092076257017881),(1823,1148522920622301349),(1824,8486475169635620995239),(1825,18777597050402363529304283675741339692),(1826,1860022383923339302),(1827,106390158108042179981795401),(1828,15384967400829514850329),(1829,1720444884026638401),(1830,38387564200849227957936160),(1831,2292182188181463838263381710028846),(1832,12544240880419607224340),(1833,102762421292397422382063641),(1834,126034243319974085320417305),(1835,18610672720312785016853349397329739785),(1836,68010268698602296885641361),(1838,62267059304099828821311622),(1839,11806425149670295044141),(1840,4259615215139240465412616645302272453698240556),(1841,12986944723789992796192),(1842,32040297616812779986280454),(1843,1148557008100139191),(1844,12101532538946816909380),(1845,14905541226988472623148),(1846,7748766872050630666602952947974206),(1847,945894393560867997995703517246),(1848,13208422760010325221414),(1849,945894393560867997995703713830),(1850,77380144857966262361653417),(1851,119687567144360528807575596),(1852,13208337187768711503919),(1853,435579043897361968613270922097335309008913),(1854,7933005268139679883414),(1855,549710364806472507283817545862),(1856,812155769086973621072208404488),(1857,119989023840511190087385094),(1858,3579060210201981788189),(1859,262472305979671133941301526556),(1860,12752183459),(1861,111230030337156604477898832),(1863,9297848146915528572982),(1864,9335065917328211706009),(1866,106115154411670),(1867,123315119627687931564097602),(1870,869299743725289634),(1871,1040442028130230441),(1872,138553096519884),(1873,69823436013043914066395305),(1874,596741507091464576815783280772),(1875,77380661164111952772087968),(1876,8892344063958235553945),(1878,138553498263639),(1879,42374274372414038500186952163359170708),(1880,9408978994411810865312),(1881,77078356066349937293803673),(1884,59243416400319521383055493),(1885,14905446628856040955950),(1887,13134550211474074664996),(1888,5192928284428313670220789434302621),(1889,1085478022457639057),(1890,8301940149613401129108),(1892,262472306053471625982354407452),(1893,2150158270771006118245676999983148),(1894,1012737713966424133435226759174),(1895,1153061707239252167),(1896,9445881510102470025350),(1897,5172640919436952383953338451075222),(1898,631425893485956111452408717448),(1899,347125403320250879887809131271706008281224),(1900,138548666359831),(1901,2854842513307583069908455193471538873542910088),(1902,462800636086631481998646253099472864296966),(1903,77380587377136757714043042),(1904,11363649248705133297709),(1905,15089819494548301324294),(1906,3813890259492879036830220177704968389874860052),(1907,14093884496544566591535),(1908,519972560299795231398191772130995999916036),(1909,126034354081518715711144013),(1910,2576170584953502760916402861260828),(1911,76473450434700800018735264),(1912,111225861386506744799698991),(1914,257522661479593917990119702536),(1915,70126110063690805182537894),(1917,5172640914601322892468917567201433),(1918,77378373722800370482389145),(1920,76775645027646453677670566),(1921,1153058408905646249),(1922,9187491944945446731924),(1923,52),(1925,13023910283276955811888),(1926,136898996650116),(1927,1121496922798088324),(1929,462801633109047799366691617327193744621574),(1930,1148554809278275753),(1931,279803768798001342641057480721),(1932,1824030971037630470),(1933,614088384599438582077412876337),(1934,1085495069048692902),(1935,1117016417277452433),(1936,1116998822339616784),(1937,21103786620225480697436294949256937516),(1941,1153058409308422313),(1942,7121298999746992775313),(1943,1121528813937500376),(1944,1121528813467664553),(1945,1148554809680715945),(1946,1135000025098764425),(1947,12618707953585297743957),(1948,574473094970082798192624205956),(1949,1661864000788758560),(1950,13023856230184547663945),(1953,1139547611097399465),(1954,111225344864161882049978405),(1956,75264155630653003640766633),(1959,9335128966624020021405),(1960,1121528813467279513),(1961,77379554359464781218594973),(1962,1116998822339616880),(1963,9445881519999886803046),(1964,1153058407294771353),(1965,348491517981170608125211029232133218779293),(1966,72846340961465389056073890),(1967,1261043631469543444),(1968,10330505457795518857223),(1969,68627683403847410861092449757736149014),(1970,1135016517638963332),(1971,75264155630653003640676486),(1972,623987068029811007700732100742),(1973,2064613),(1974,886440028281417914967325859913),(1978,38386973832974677137858589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c27c8a5d08b9 0x49c22487610792 0x317c2ce85a3025a 0x7d446b88a90662) (w 0x24ec27281bd03d6 0x25bc0d5829a88e7 0xcd423983ef118e 0x3c1c4b7829b0086)) (q (w 0x164c463815d005e 0x5e419583888087 0x6e40da80c10aa2 0x1e3c038835f039a) (w 0xf943a980030eea 0x201c57984170842 0x20b43f687a1140e 0x266c4d488311052))) (q (q (w 0x3ac021893b09ca 0xf042f384a701f6 0xbc2be85e5116e 0x3c1c07c88d703d6) (w 0xe0ae896f118e 0x1b943ad820d1ced 0x26041718b751012 0x3abc709891b051e)) (q (w 0x22dc1e080031df6 0x23bc49d84e50bca 0x3ac071804302ba 0x7ac017857d01f6) (w 0x25bc78380f911ae 0x3bd44c04003918e 0x1882060c06714fa 0x2dbc23d89810802)))) (q (q (q (w 0x3b843408c0b1d0e 0x2c9438a86d90dfe 0x3c1c2818be90a66 0x13944a48af31276) (w 0x1b0430d41ab86be 0x35944418c8d1b7e 0xcd64778a7d0c76 0x1b444a48f6d0355)) (q (w 0x226c69c891b1b26 0x1dbc503884f10be 0x20a44168ad50fae 0x38c4cd89a91062) (w 0x3c1c07c88d703d6 0x2a444141ab92de 0x15f447789110266 0xb8c22f447383d6))) (q (q (w 0x21f4239845f9236 0xc0d585b10b56 0x3c1c07180f911ae 0x25bc02188c7005e) (w 0x6ae75483948007 0x246c1dd83c11292 0x1f5c5038d3909f2 0x266c4d488311052)) (q (w 0xde21cacf0709ca 0x70c1a68dbd104e 0x5743918efb11ae 0x25bc0018395005e) (w 0xde647788c70086 0x2dc3ce8aad1351 0xde40fa88a918be 0x299c19881c304d2))))) (q (q (q (q (w 0x3bec39188d7069a 0x23bc49d8f0709ca 0xc1ca802f02ba 0xde64b788c70086) (w 0x25bc4a488b7105d 0x13fe65884f888e7 0x13fa299c4e50782 0x373420244ff89ca)) (q (w 0x110c21d8ec50c82 0x7ac27f83bb1dae 0x22dc239808f0996 0x16ac43e85331292) (w 0x140c27783790b62 0x5740178f0705da 0x10c4b78003072a 0xe2c46b4003918e))) (q (q (w 0x3c1c001845e86f3 0xb6c6dc40038086 0x235c548857d068a 0xe2e0fb80e301f2) (w 0x2a4468082cd1b95 0x2ef40a2810d00c2 0x1b446ad8e2511c2 0x252457c88b7011e)) (q (w 0xe2c27c83bb0782 0x7dc4d48829140e 0x140c27780031252 0xbc78382ed09ca) (w 0x17bc463815d11de 0x592001c96f0086 0x10c27283ef0182 0x3e446b81eb01c6)))) (q (q (q (w 0x4446cf89490782 0x3c1c463896f0006 0xf8c53e89808183 0x13e440d89b50a0e) (w 0x3ba21c5c4e50782 0x274c22e8507041e 0x209440d876f136a 0x24ec78384e509f2)) (q (w 0xeec0d543959336 0x22a41988c5f072a 0xd7c096812711ae 0x356c0de81eb03ea) (w 0x3c1c272838b1292 0x231c1f7899b0222 0x304001896f0086 0x16ac33d887c8357))) (q (q (w 0x7ac0ab89c10b62 0x55e4778bc50afa 0x206c42c8f6d0629 0x356c4a483c109f2) (w 0xc08880c109ca 0x64a1cac96f118e 0x141c19c81770abe 0x83c18a82351302)) (q (w 0x1dbc3cc89b508ba 0x139427c88251036 0x3b4222ec93b1e0e 0x3aa476d8dcd1502) (w 0x252445b808f1d8a 0x317c22e83bb0782 0x70c1ca81f51152 0x49c0ab88d70662)))))) (q (q (q (q (q (w 0x140c2778bc504b6 0x23bc78382ed09ca 0x25bc02188c702ba 0xe0c06080030222) (w 0xc1f7802f0356 0x7dc5e183ee8183 0xc08880c11252 0x574477802f12de)) (q (w 0xcbc14f4003918e 0x55e49d80c181d2 0x55c4cd41ab9e0e 0x6ae0d5899a82af) (w 0x2604340833913c1 0x24ec76a88af1ade 0x15342db429f91de 0xc0476a829f14ce))) (q (q (w 0x20b4503885f1dd6 0x139428189a91052 0x3ac0ae88ef005e 0x3c1c07c88d701f6) (w 0xa7e45789810c9e 0xb144c988af1da2 0x381c04185430603 0x365c6c981331106)) (q (w 0x16ec0ae850309de 0x235c07181ab005e 0x105a1cacf0701f2 0x12ec2c48421008a) (w 0x117627283c115e6 0x201c22e83011291 0x26a4414882d140e 0x16ec0ae893b0a06)))) (q (q (q (w 0x79c45481ab005e 0x56478380f911ae 0x36d2180c137072a 0x109c543445f91da) (w 0x574017864f053e 0x264c040866a853f 0x2524047816b053e 0x20b4503880708ba)) (q (w 0x24ec01789a91052 0x79c45480e30b76 0x3c1c07c88d7072a 0x23bc0d58301178a) (w 0x35bc760843c8103 0x193c4578ed51da2 0x140c09b82c51326 0x13d214fc08f11de))) (q (q (w 0xeec14f8d971c5a 0x281c29984f91292 0x26a45b088290ab6 0x16ec272850309de) (w 0x22bc16289928603 0x220c70380830a86 0x16ec28184ef0266 0x109e15f8cb6872b)) (q (w 0x270476a86631326 0xeec047829f178a 0x21ec29984f91292 0x20a4416855b140e) (w 0x23bc27289a916c2 0x3c1c18081e71152 0x20401781ab02ba 0x158c0ee8ae08103))))) (q (q (q (q (w 0x139404088d715b6 0x20678386cb1e0e 0xb6c4548cf51325 0x2b6c46b8a9105b2) (w 0x20a44da8a07107e 0x24a40d5c4e51352 0x5740178f070102 0x2060018043118e)) (q (w 0x5e43f1879b036d 0x1ee43c680b51836 0xcac5cf875f0eb6 0x3a41af812d065e) (w 0x24ec0de81e71152 0x3ac4cd8f7511ae 0x38c14fcd9701f6 0x4442dd850309de))) (q (q (w 0x8c48d43019e0e 0x17bc176864f0bf6 0x1dc0b685430706 0x38b46cb80fd127a) (w 0x3c1c4cd8f7511ae 0x8e27785030b76 0x1ebc3318ef10455 0x13dc2ad8db50e12)) (q (w 0x22645688a0710f6 0x29446fb82af112a 0x10b41a689a300ca 0x17ec527823310d2) (w 0x24ec01784e505fe 0xfc1c1815d11de 0x5b42a181091302 0x365c07e893d00ee)))) (q (q (q (w 0x38b427785030b76 0xbb44cd8f7511ae 0x8c4c985ef1e0e 0x246c1ac841e80cb) (w 0x2604011899300ca 0x1dc0b685430212 0x365c71680fd127a 0x24ec176850309de)) (q (w 0x3dd446b85bb0bde 0x2f2a011cf071336 0x260411085ed16de 0x158449d8a7d062a) (w 0xcbc1958bd31236 0x380c074835f025e 0x266c1808023037a 0x8e0888f0709ca))) (q (q (w 0x3662032c34f1b39 0x13bc28185bb01c6 0x1a7c73a89488603 0x156c2b9887d0ece) (w 0x3b4c33a82d114b2 0x264a1a7c34711de 0x3e446b834f0e06 0x1d6c5e282690fb2)) (q (w 0x22a4097812d1236 0x235c18081bd03ce 0x139407580f901f6 0x23bc49d802f1e0e) (w 0xc06011811102ba 0x30dc5b1857311ad 0x193c76a8a87094e 0x26044db8949011e))))))) (q (q (q (q (q (q (w 0xd3e33a82d1111a 0x3f4703866b0a85 0x264c6b388d71c5a 0x246c5e28d97069e) (w 0x3c1c272850309de 0x16ec0ae88ef005e 0xc040118111025e 0x13dc40e8bb8869f)) (q (w 0x93c2ad86810442 0x23c3278ed514f2 0x2a144c089b71292 0x246c5e2867505a2) (w 0xbc09788ef09ca 0xc04011811102ba 0x156c33189c0883f 0x281c43d84f70d7a))) (q (q (w 0x12fc2e58841108a 0x235c0f388a9057e 0x6f44c988ef1ace 0xc0420f834f07de) (w 0xbc78384e50046 0x2602011c11102ba 0x88411a86811772 0xb6c547864f0daa)) (q (w 0x23c25384bf1326 0x216442089490b8a 0x22a440d8a0714fe 0x6f40f98adb0ac6) (w 0x246c77e8bc311ae 0x24a409788ef09ca 0xc04081110046 0x5740178f070086)))) (q (q (q (w 0xd5c1164003918e 0xc17740238b3a 0xd7c5284003805e 0x2060c8818e8087) (w 0x33120c7c12f0355 0x3852116c5630b26 0x3b2470a43018b4a 0x2cb43c18a0709f2)) (q (w 0x62c08e81c9029a 0xc07a893b09ca 0x3a7c4c0434f9e0e 0xf2428583dd0672) (w 0x24d44da875d1292 0x1e042b2855f1caa 0x47467880ef0f06 0x13941a788d70662))) (q (q (w 0xc07a81471276 0xc07a8af51e0e 0xbf2077c91b1e0e 0x295450389351dba) (w 0xbc07782ee869f 0xfbe21c84f881df 0x3c1c0018dc501dd 0x1694733899a81df)) (q (w 0x6f408e8cd90b0e 0x574477802f11c2 0x24a4783800301ea 0xccc4d8441f81de) (w 0x15246608b26885b 0x13bc0c581f11d92 0x25bc0a3893b0a06 0x1ee221cc55b0b0e))))) (q (q (q (q (w 0xd841b38a55085a 0x15944df8783111e 0x10e446b81bf19e2 0x48c07a893b035a) (w 0x10b61398484835b 0xa640c884398636 0x1dbc18389b1146a 0x2d8437288310fae)) (q (w 0x48c0d68e091352 0x57420f891b05c6 0x24a4783800301ea 0x3a741d3419181de) (w 0x10f616d8675083f 0x3c5c2ad89930e12 0xd140f688a916c2 0x164c47788e1037a))) (q (q (w 0x117465488d688bb 0x117607a8593023a 0x11ce2b181d71659 0x7841a68f210755) (w 0x164c70486e5037a 0x48c23988d7068a 0x64422e891b05c6 0xc07a80ef1252)) (q (w 0xbc78384e502ba 0x57622f84f28007 0x1243c981790375 0xc2c1018db50002) (w 0x2f7c1b58be90d12 0x33b478940018aba 0x210441f8a070912 0x139470184b90b96)))) (q (q (q (w 0x646550821e8093 0xbe01786e70005 0x17a20ddc4b31d0d 0x4747af42038a7e) (w 0x11764f389a08617 0x117e35a8b030b95 0x16440978aaf17bd 0x12ce79e85c288e7)) (q (w 0x13d62728a0909ed 0x13fe390849f0e45 0x141e07c856309e9 0x387a299ce271351) (w 0x6fc66c45478762 0x1b922a4c11d0b4a 0x1aa22afc5a506d6 0x19d44d54589855a))) (q (q (w 0x18c434084728b3b 0x28d42f984f888e7 0x20c4414876f140e 0x3d427281231352) (w 0x157e097855e8b43 0x29fc0f4856311ad 0x20fc65081688b47 0xb8c2af45b181c6)) (q (w 0x176e3458a408abf 0x13d22fdc1e907d5 0x13d62728e470b62 0x1b9c2d8c0031201) (w 0x231c0c789008c63 0x246a0c7c5910dce 0x63c480866b91c2 0x231c2c885fb11de)))))) (q (q (q (q (q (w 0x246a0c7c4e50dce 0x8d408746c18abe 0x188c480808f0d82 0x18c40c789491302) (w 0x4220c7c6e7118e 0x238471281450dde 0x7dc480808f1ab6 0x63c4b788b70e86)) (q (w 0x260447788c70a06 0x516373894905da 0x1a64466859d0d9d 0x12fc4f9418f9862) (w 0x22a42cec593140e 0x6f40f98adb0ac6 0x13944b08eb111ae 0x63c4c98901118e))) (q (q (w 0x1b06373862311de 0x1b0475881f712dd 0x5144fe899b1202 0x260447788c70c62) (w 0x4bc33541458dce 0x16442d189010356 0x20c2335c8ef09ca 0x26a407c8d31174e)) (q (w 0x4bc46b8329179a 0xa6c16d8a91075e 0x2e6448d82e31202 0x231c0fb88ef0c46) (w 0x18ac177429b8dce 0xa6c36ac9930d83 0x1b9c463866b12de 0x5b403b839a8537)))) (q (q (q (w 0x617180008737 0x226c00088831235 0x20c456a87d70f42 0x33bc1cd81111352) (w 0x141c48088d709ea 0x264c4b785430bf6 0xa6c3a087430252 0x33b4272850309de)) (q (w 0x620386e7118e 0xa6e4bc862b1325 0x27f44cd86ef031e 0x18c431181450002) (w 0x6373898111de 0x51674e8cf71235 0x2a1a000c0011485 0x3a74188418f894e))) (q (q (w 0x29b4518824e8737 0x141e3528ca689eb 0x22a1c2350735 0x16c2000c6e71312) (w 0xa9c35445b19312 0x171421e8d6a854f 0x281c09788411236 0x164c2728adb0356)) (q (w 0x158c1d781bd11de 0x17ee16d8a9111ae 0x139448582130289 0x235c2fd856311de) (w 0x2be416d8a91074e 0x5164638949011e 0x264c109c62505dd 0x16c43118901028a))))) (q (q (q (q (w 0x39ca0a2c6e70002 0x16c22fdc85913a6 0x5143a089930426 0x16c20a2c0010dce) (w 0x6ac4b742138dce 0xeb448d81f7025e 0x13d42d282a9045e 0x231c4808a31011e)) (q (w 0x6ae311894911de 0x8bc4b7822d1235 0x23c75884f503ee 0x188c0d5899b1202) (w 0x2524463833b0426 0x235c07c88ef179a 0x51419f890b068a 0x359c4b741ab8dce))) (q (q (w 0x242c0d587430252 0xd1437384e511ae 0x168a0a2c145067e 0x13940fb896f0b26) (w 0xebc3148f548357 0x40d589010006 0x1b9c4638989028a 0xac453a42139486)) (q (w 0x18a41d689791326 0xc51886230c4e 0x2f3448581ab1202 0x4109833b067e) (w 0x23bc4638989028a 0x18a41d041ab8dce 0x1d0c4fe899312de 0x1b9c27281ab0e82)))) (q (q (q (w 0x1872000c1450002 0x16440d641459e02 0x19c20541ab9312 0x48c0d585a10a66) (w 0x6ae4c4800301ea 0x19c188836f09e9 0x26a4418878b0296 0x8d40de811d0b4a)) (q (w 0x23bc0d5891b11c2 0x190400080f50dce 0x6b62c981ac8427 0x50c4bc891b0b42) (w 0xc109899b0dde 0x40a385031202 0x26044a488ef1312 0x141a109ca430dce))) (q (q (w 0x8b65e683431356 0x2bf40d5839b1235 0x242c116899b1202 0x84c1a1833b067e) (w 0x1b9c4c088ef0002 0x1d0c32f896e8357 0x29f448d421381ea 0x43a19dc1110246)) (q (w 0x168448d82350f5a 0x1d0c4b780f50b82 0x1e2c32089890006 0x240419d85091062) (w 0x276c485410f89ca 0x1b9c0948001021e 0x1b9c4a489810356 0x6ae0de8288821f)))))))) (q (q (q (q (q (q (q (w 0x238219dc5a105dd 0x23bc19d891b0356 0x3d437389890006 0x290c0d5c5a50002) (w 0xcea1cdc6e71202 0x6b64c48003035a 0x266c0a1891b1486 0x51c28189010736)) (q (w 0xe6e37388ef0002 0x318470185f507dd 0x84c31186250396 0x242c07a89010006) (w 0x27f44c4800109ca 0x25bc3a089930252 0x1b9c087839b0e86 0x135c3ef410f8de6))) (q (q (w 0x446785488427 0x1b9c19f834511ae 0x6f40888cd88737 0xcec48d88e114ca) (w 0xcee4c4800311de 0x26ac19d81ad199d 0x2f341a1839b1336 0x41a288cf11de)) (q (w 0x2404373833f1216 0x25ba19dc6e7021e 0xcec3a1812915e2 0xd1419f88d71216) (w 0x437384e5021e 0x33b417387c6821f 0xe6e2ab83268677 0x1b9c48581ab1201)))) (q (q (q (w 0x45c0e580488357 0xc31585c10242 0x264c4b780f51202 0x1b9c4c4890b0252) (w 0x1d0c3a0810f0002 0x246a024c6f30356 0x18a44c94117835a 0xdd4116898b1302)) (q (w 0x240400181170286 0x26240a385031216 0x27f44cd86f311de 0x12408780010dce) (w 0x142c1ee8a128003 0x1b9c00089288093 0x43e0bf85588003 0x35ba08bc2a10d9d))) (q (q (w 0x48656883470d42 0x2c9208bc2ad022d 0x1b9c4804129944e 0x20943c5830a8287) (w 0x6b63af8eba8357 0x2150c68b1e45 0x198c35c43018602 0xfbe56b89a08743)) (q (w 0xd22205c4ff1925 0xb8c70e43498642 0x142e15c8eba8a0f 0x11e2299c6851c85) (w 0xf3c2c084cf014a 0x184421d45498cee 0x16ac43e84cb0886 0x1ca439184ff0e42))))) (q (q (q (q (w 0x16860818b1c8ab3 0xbda094c12915c9 0x168e17183591102 0x376a2d8c67712f1) (w 0x16cc28e45c18a4e 0x18c62928ca48beb 0xefa32fc729183d 0x1cfc6d743bf8c56)) (q (w 0x3fe29280fe8cd7 0x23e2109c73f0425 0xbfc41e43b5876a 0x1b963988afa8d4b) (w 0x33d2138c53d04e1 0x1c9c09046ff8b32 0x1d760e88a228243 0x372a3b3c3b10fe5))) (q (q (w 0x1904714476b9116 0x1e3632c8e4e8eff 0x10f219cc3b30671 0xb6c5fc43b38e82) (w 0x1e3e08d8cde887b 0x3372299c65b0a65 0x13ac70142138426 0x1eae39a8f5a89d7)) (q (w 0x122a05bc1c1016d 0xd143d5448b9576 0x1eb6325880e8f57 0x1ebe0ef806f02a5) (w 0x231c0008af512dd 0xc0446347b18dce 0x161c70a43018dce 0xc044cd8a670e46)))) (q (q (q (w 0x188c26b8a8711de 0x1cfc6e2891b01de 0x50c3d889890002 0xc06373890b118e) (w 0x26d46e280491235 0x260408e830b0f02 0x264c37789790c4a 0x188c48584e50602)) (q (w 0x231c000814301de 0x3942024c6e71312 0x252437789790356 0x139446380010092) (w 0xf2419c40498dce 0x281c55684f91586 0x2dbc38a8895112e 0x4440938a7d1302))) (q (q (w 0xd7c4c4893b0182 0x3a4195832f09d6 0x13940e88c610ac2 0x242c4b7899b0b4a) (w 0x50c373891b0002 0x222c0bd8ea8824f 0x444657417b89ca 0x1394728838b1036)) (q (w 0xe3c04088d68357 0x6f40f587ed0f42 0x2d8428486d11062 0x3c6c0888883006e) (w 0x260411a8a7d1a9e 0x23c0bd89930c4a 0x246c09381ab1292 0x3bc311804909ca)))))) (q (q (q (q (q (w 0xd7c2d289890286 0xbbc00086e71336 0x1b9c485899b0abe 0x3b5434f8c2a8103) (w 0x16da093c72714f2 0x299c61382670736 0x23bc0908bb5024e 0x63c2e241278e4e)) (q (w 0x281c0888841178a 0x235c2b18adb16c2 0x1394281808f024e 0x3bc311890b11de) (w 0x25bc0e885931312 0x124373891b0002 0x5ee04087270286 0x8d461d8c8d182d))) (q (q (w 0x2524313898114fa 0x3bc311872702f6 0x246c04089890002 0x29f20bdc1430dce) (w 0x18ac4c08949058a 0x246c0bd89930c4a 0x50c07780491216 0x1b9c4b789890002)) (q (w 0x25bc2c98d7b05de 0x5ee37380011216 0x2a1c20280611789 0x23c26b888b115e) (w 0x37a20c7c65f0e52 0x23344418dbf1c7e 0x189c4c08a7d046a 0x1bbc4bc818f1292)))) (q (q (q (w 0x63e48d862311de 0x299c10f803b0ab1 0x8d46a7824f04fa 0x23bc2f786251302) (w 0x23c29e82ef0c46 0x6ae0c789931236 0x264c0d586c11291 0xde4011418f831e)) (q (w 0x4bc6bd83310b0e 0x16ec394818f116a 0x3bc0a3808102f6 0x140c48581430092) (w 0x4373893b1312 0x72446340238de6 0x132c261800a8093 0x3be3b887808103))) (q (q (w 0x1ac2094c1290719 0x79425f812f942e 0x63e03e816682f7 0x28a20d5c4c90bcd) (w 0x310c63a43018d16 0x22a2185c3590d22 0x23c093433982f6 0x50c00085030d96)) (q (w 0x231c07c88d712de 0x49e373802301ea 0x13bc2818111053d 0x3d4463898901c6) (w 0xa7e4b7899b0b22 0x49c060c99b0182 0x26240a180011276 0x8c485894912de))))) (q (q (q (q (w 0x29ec4c041278dce 0x25e46cb862503ce 0x13bc28186ef058a 0x188c000838301c6) (w 0x235c4b789890006 0x3d4463808f01f2 0x1b9c4c981430046 0x242c4b780010d96)) (q (w 0xa7c0ab42c58dce 0x8c4858127058a 0x25bc4c481430002 0x49e37986e71292) (w 0x1eea0abc67b0015 0x30214fc2bd0572 0x3064b7893b1312 0x29f445781590729))) (q (q (w 0x260407a88c712de 0x30437789790c4e 0x8c07c88d70002 0x49c4c481430006) (w 0x25bc00086cb0dce 0x1bcc48540c18dce 0x1b5437380c102b3 0x26240a18003024e)) (q (w 0x1b242f340c18dce 0x8d444183351b7e 0x7ac4778d6514fa 0xbba093c73f0afa) (w 0x188c09389810c4e 0x49e0f586d11292 0x266c2c383e31ead 0xb8c2af8d7b13aa)))) (q (q (q (w 0x439f81271236 0x1b444a489890006 0x30407c88d703d6 0x3d446380e30286) (w 0x252436a86e70046 0x235c46381eb0da2 0x38c48580f901ea 0x26240a180030046)) (q (w 0x637980c10dce 0xc42001c0fb0359 0x3732011c23514ce 0x44469c40c183d6) (w 0x6b60008a3e824f 0x23ea162c6e71235 0xc043dc43358002 0xc06195832f1cd6))) (q (q (w 0x154c17e820f0f95 0xc06285830086f3 0x13fa1c5cf0b0b95 0x269c0a6438f86ea) (w 0xe6e49b80cc872b 0x10161c6850b0721 0x18450944ff9cd6 0x87a285c63f1ece)) (q (w 0x15661248dbf050e 0x287a151c2a304cd 0x186c4da89d30d02 0x2d342e583dd107e) (w 0xae41bc45a58b22 0x1b061af81288b6f 0xde2365c2bd1cd5 0x1b2c1c943799d76))))))) (q (q (q (q (q (q (w 0xccc3dc46cb871a 0x94c75d4771865a 0x24f227fc4ff0d96 0x9ac1c946cb8202) (w 0x168a135c32f05fa 0x14023d8c32f057a 0x121c437450183de 0x13b62868a1f09da)) (q (w 0x287c284829d1359 0x1f4454444ed89da 0x16441ac8d390ed2 0x26d44e984ec8a13) (w 0x1da61718c7289db 0x2f323e3c12114b1 0x1f761d683af0552 0x15623efc0f71b75))) (q (q (w 0x18ec57e86cf0cda 0x22a403789488cdb 0x96c12f83808fe3 0xd0c4d5898a8703) (w 0x1ffe5a7861c8fe7 0x294a404c5ab1875 0x26d442c850d171a 0x7dc5cc43e387c6)) (q (w 0x207616e824e901f 0x9c2413c2cb1799 0xa0433e427183ee 0xe3415e80648503) (w 0xa7434a40658726 0xdb438a429d8e1e 0xeb41578bcc8d2b 0x2240f980cf075e)))) (q (q (q (w 0x31d41bc470f85b2 0x37bc41c483b8ebe 0x240078205040e 0x196c74542058026) (w 0x14143ff465b8cb2 0x3aec032450587ba 0x36ec3af40658f66 0x20f61988d888fff)) (q (w 0x215626284cd0015 0x24a2434c1ef1cb1 0x1efa437c7390e82 0x231a3b2c2c10eca) (w 0xcc407447bf8dce 0x1c0e1af87029103 0x3dc04b806b004d 0x36c2013c20f078a))) (q (q (w 0x149c28a406b8276 0x2d941d340f78b5e 0xfdc320861c878b 0x261c25c865a9107) (w 0x2216298851a8cb7 0x1aa2042c0850209 0xdec24d8c8b13b2 0x1c8c38f85151a32)) (q (w 0x14a42d7872f0dfa 0xd342c38714820b 0x14521bdc30f0a32 0x2622354c52707e6) (w 0x7c467448878dce 0x221e443898c9117 0x532446caab09ed 0x18f430b488f81ea))))) (q (q (q (q (w 0x8bc16d83c4915f 0x22c62cb85c8878b 0x22d64b887451329 0x27245bc0f915c9) (w 0x7942e5409d88ca 0x22ee373895c83cb 0x100246fc64d1969 0xc5434d851116da)) (q (w 0x3b92200c6190c3a 0x13943c4882315aa 0x242e1548b9491f3 0x60a488c72918c9) (w 0xc8e06f83230332 0xa2c14381970079 0x108c21583b904be 0x1bbc28a8d190cfa))) (q (q (w 0x65e06f83230e12 0x9940c1428b8a32 0x146406f819704cb 0x178426b844d1a6a) (w 0x65e2b685e503d6 0x99a211cd190805 0x100c30c8c25040e 0x146428a8d190282)) (q (w 0x1c2433a86c70d7e 0x114469a817f0332 0x15b454185e10bca 0xdbc36483a68333) (w 0xc8c0a081830e12 0x34d428c8d1901be 0x15b42f281f10bc2 0x1bbc33e84dd03f6)))) (q (q (q (w 0xc8c0c1870904be 0x1794226851901be 0x10ae69a856d0bc2 0x10ac0f7819909c1) (w 0x17842f2844d08a2 0x1b9c4b241998ada 0x66600081990857 0x23bc4b2828b1a69)) (q (w 0x11340cc84d70dce 0x42b685e10bca 0x1b9c0cb89648333 0x23f20cbc1990002) (w 0x34e2145c9651ea2 0xfa648d82e307d2 0x290c49488d71336 0x1464088813b1726))) (q (q (w 0x13841458d4b1876 0x34ac0f581f5032e 0x113422880010332 0x28fc2b685e10bca) (w 0x66605e80c6832f 0xa2e37182e7069d 0xe5c5e6832314c9 0x60c06f8e7e8647)) (q (w 0x1bbc6c0867d04be 0xc8e19187090766 0xc5a132c01304c9 0x87401e8453027e) (w 0xc9405686ef07ae 0x994226818304be 0x3a7460a8266807b 0x9941918900815b)))))) (q (q (q (q (q (w 0x15b4226845103e2 0x65c29385291a6a 0x1c220c1c7430b52 0xc5e33a821d8686) (w 0x60428e8403015a 0x24c01e800d01be 0x254226845109c2 0x14ac69a88e70de6)) (q (w 0x179c0cb85270a3e 0x1d0c47085a90ada 0x19d474e83aa801b 0x140cc403d988a) (w 0x24dc085802b06e6 0x36dc140867d0146 0x5fc377803d09c2 0x3454183451a02))) (q (q (w 0x34d4379844d08a2 0x65c293851f0a56 0x16a42b687430bce 0x6a428080aa801b) (w 0x1bbc13283451b72 0x97400980090216 0x15b4379844d001a 0x65c28f852b1a6a)) (q (w 0x360c187430b52 0x1b9c00681ad12c9 0x4e373899a801b 0x1aa201ec6e712b5) (w 0x31fc5e640938b5a 0xdbc0c340ab872e 0x2b609e831301c2 0x173c1dc81570e11)))) (q (q (q (w 0x149c35685190a36 0x26045f1899281bf 0x1e0442c89791336 0xa1c6c3415782a6) (w 0x19e41d9865302ae 0x16b428c85dd0e12 0x37c2e983dd00c6 0x6f43738b5b001a)) (q (w 0x1d0c7a988cf11c2 0x3a5418a83970732 0x23846c08a7d0626 0x343a18f53015a) (w 0xe9c1938a3081bf 0x854014828c82af 0x2ea2014c5150772 0x22a44c989490782))) (q (q (w 0x52c3c3880712f2 0x19c43e844f010e 0xa1c2ac82470c46 0x1b9c00683b30cf6) (w 0x233c47081bd11ce 0x5fe37787431ea6 0x1c242e785dd0051 0x3a741cc830d02fe)) (q (w 0x2b40c288e102ae 0x44400687431ea6 0x3002014c0df027e 0x2ac01440ad8782) (w 0x3d4c47086f3012a 0x23bc51f84ef0e86 0x10aa014c7bf0dce 0x2ae51f80958002))))) (q (q (q (q (w 0x447e40298052 0x69406e818881bf 0x1b9c014890081bb 0x13e433187628053) (w 0x55e503884f0e12 0x5fe29385ad1921 0x4320c0c82f0fea 0x5a45c78183802a)) (q (w 0x14f40fb813b02fe 0x61406f88fa830b 0x3429e882f0afa 0x7dc3a186f30aee) (w 0x447141858052 0x24086418791ca 0x1b4447086f31c4a 0x15dc2be8185011e))) (q (q (w 0xa429e81f70e86 0x4659880c8013 0x2c1dc86f112ae 0x246d08455002a) (w 0x1d0c29e8d51105e 0x2601481f7001a 0x23844738bb305bd 0xa40fb8743101e)) (q (w 0x6164a38186801b 0x363788029001a 0x15dc0c288e101bd 0xa40fb8743001a) (w 0x1d0c4708335129e 0x7dc0068577030a 0x4ec64a40df8052 0x239c37980df0a56)))) (q (q (q (w 0x15dc2be818511c2 0xa40fb8009001a 0x124428a40098e86 0x16b4681400d8bd2) (w 0x134c6b880ae8053 0x2f3438787dd11ea 0x814548816f0686 0xb6404483af075a)) (q (w 0x2fe0fb8743017e 0x5542018baf0029 0x3a943368dcd021a 0x96c379852b0de2) (w 0xac4548890b04c6 0x50c3a182c3075a 0x15b40c140df83ee 0x37c2708e110aee))) (q (q (w 0x2a4429580bf0de6 0x37e3a181430586 0x2a64095831f0ad1 0x1c5c10686890166) (w 0x1dbc01389d305f6 0x200c40088070f42 0x25e41e0841b1016 0x25244cd88d71326)) (q (w 0xd34171895b1312 0x4ac3ad4183894e 0xbec10680b30f6a 0x200c3d0876f004e) (w 0x1c041e0841b1016 0x25244cd88d712f2 0x60c171865d147e 0x188c454891b02b2))))))))) (q (q (q (q (q (q (q (q (w 0x327c1ee86ef0c32 0x4d471280670a36 0x13442c3810d01a6 0x38442f284a70de2) (w 0x38c06f84570af2 0x1bcc373800919da 0x242c147852b017e 0xca454882611d66)) (q (w 0xeb4158834d075e 0x7dc0a187430586 0x3e452a8ce6804f 0xb8c18287f70f9e) (w 0x204400b88170de2 0x5a46618111026a 0x1bcc2958009004e 0xd341d783291522))) (q (q (w 0x50c3a182c3075a 0x35c46d3402783ee 0x1d0c161890b004e 0x9e0a1852b03ee) (w 0x2f3205fc5a9032d 0x1b9c2958bad11de 0x9c43e81f70e86 0x14ac3a180bf0dce)) (q (w 0x16b40fb800c804f 0x363a1852b004e 0x1fd404782c3048d 0x14ac05f882f1216) (w 0x1d0c0fb800d02fe 0x2fc0c0800c804f 0x37e0fb87430a56 0xb34086876b1a01)))) (q (q (q (w 0xebc06f86d10de6 0xedc3788c21179a 0x2c008801508aa 0x5fc29580bf105e) (w 0x37e3a181f7001a 0x1bcc1618a910219 0x50e0fb87430da2 0x3a4419f867f0751)) (q (w 0x98c01381430436 0x5437880df04b6 0x20bc0bf80bf0016 0x14ac0fb8743001a) (w 0x9e0a08a1c801b 0x3400481410a35 0x1d0c29380bf1842 0x37c049801081bf))) (q (q (w 0x37e3a18527017e 0x3c22a81410d59 0x2fc006800901be 0x2402007c7430a4e) (w 0xe7c10f86e7048e 0x11bc1e78343067e 0x132c02a805f0876 0xfe42938743105e)) (q (w 0x37e29383f90a36 0x25f44d88273016d 0x1f3c3ea8a550f3e 0x1bcc40b82e31a1a) (w 0x20e400b811b06d6 0x20443f087fd0fee 0x7c42c380df102a 0x20bc26585e103f2))))) (q (q (q (q (w 0x3c22b85790de2 0x340048ced0e86 0x3e00a800b0a4e 0x185a00bc6291c55) (w 0x263a06fc6a307fa 0x841da41418b5e 0x54c27e84f70082 0xae42604143829a)) (q (w 0x4f40704159856e 0x5fe1dc851481c3 0x353a0c0c6ed1e91 0x1cb43d641838c7e) (w 0x23bc37388f2830b 0x66629585e8830f 0x146a102c5af1b79 0x149409d86311972))) (q (q (w 0x9761f084168437 0x3ac741426198f2 0x99627484f684c7 0x1eb2139c4910805) (w 0x16bc0cc42818e8e 0x3cec70041998e6e 0xb7e62c85c2856f 0x2e1218fc3631839)) (q (w 0xf2c303432390f6 0x23fc6dd43278c12 0xcd61078a55109e 0x33921a7c7491e05) (w 0x16bc5d24373965e 0x16a42b585e4872f 0xece26980d0873f 0x14521dbca6f0bed)))) (q (q (q (w 0x3cc3af43cb8a52 0x1edc1f640e781ce 0x185c15686aa879f 0x1ef4193441b8c3a) (w 0x223a227cb010857 0x3c3449e44538396 0x13062d68d1888df 0x30ea26ec1f713e1)) (q (w 0x1ca40cb453d8e66 0x293402f8ba28ab3 0x387407c8a768ad3 0x2ff22b5ca0714aa) (w 0x11ba2bbc5ed1cf2 0x35b400a85cf8016 0xdcc4d845d38996 0xfd462e437389ca))) (q (q (w 0x281427945dd8c7a 0x1bf22fbca07109e 0xa1c6d54609961e 0x31a32ec25b04fa) (w 0x2d9224bc0d1092e 0x3bc0a8466d8592 0x1452077c0690452 0x2faa24fc617093e)) (q (w 0x12c0a8467980d2 0x15c4005467f80d2 0xff455446a98afe 0x1b1e2dc85188d7f) (w 0x273a2bac57518f9 0xdc6d346c9869a 0xca436f83b68da3 0x281c4278e4909f2)))))) (q (q (q (q (q (w 0x6ee25581ba876f 0x922255c5a90a31 0x349c58646f385b6 0x1b9c177470f849a) (w 0x4145e885148e6f 0x4162d785290e5e 0x1d8e61083f30015 0x106c22584950bb9)) (q (w 0x2e6c28645dd915e 0x143609189b51ac2 0x2a6226857b0151 0x342159c2b30179) (w 0x3f4782476b8062 0x1ede4e585c88f3f 0x1ef62c389f90719 0x113e25a8bff089d))) (q (q (w 0x2b32215c42b0f69 0x39423f0c7d710ba 0x1fd6503884f04ea 0x13041e582730bd1) (w 0x3572139c5290b5a 0x71c61743cb8e92 0x3cac47b44c1897a 0x346464447498e5e)) (q (w 0xf2c2d787490a2a 0xd3c47b43cb8a52 0xb3410f43cb8796 0x1fde1f3841c8e93) (w 0xe9a3fec2d91595 0x2dca153c721054e 0x280a406c1e911a2 0x1f8444b480f8a5a)))) (q (q (q (w 0x2e42388c711113a 0x96c77b47e18e8e 0x20563a38d3c9023 0x19b65be866d11b9) (w 0x173240bc4cd0cdd 0x108c6404839872a 0x8ae33f822a8847 0x1d6a159c4a30565)) (q (w 0x329233fc06d00d2 0x12444d948cf8a5e 0x8e13e80228923 0x1a0c42c89d31cd9) (w 0x23466fc807084fb 0x392a46ec64f1aa5 0x1d8c28b48e18b32 0x18cc156861c91c7))) (q (q (w 0x1a9e35386ab07ee 0x10fa027c04f1bf9 0x16bc48848e59822 0x113e5e3844e91cf) (w 0x1a7e34f85b517e9 0x360c0568eeb1999 0xef459448f7909e 0xa7614e871291f7)) (q (w 0x56e28e815b0a29 0x105c210804507d9 0x165425485c287db 0x93c3a4824c8e27) (w 0x23f61b58d408e93 0xc5247fc3ff0a35 0x16428d4911827a 0x245e2cc8d1080b3))))) (q (q (q (q (w 0x290249bcb650749 0x312420e44838906 0x251e0f785e2883b 0x2b6a4a7c4a918f5) (w 0x212c3b780f91556 0x1aaa4abc841140e 0x40c05446ab8562 0x2f8a054c1eb000e)) (q (w 0x23924b0c043153e 0x23962978da907ee 0x9fe190827f0545 0x341c28d84311939) (w 0x10c6044881c8547 0x364400280771111 0x18fc2a085310dda 0x44c08c86fa903b))) (q (q (w 0x44c08c875a8df7 0x261e1a789029113 0x18624c5c6df1a09 0x90c611498f8d56) (w 0xffc11d42398472 0x256c00089648477 0x21629b80848487 0x2c8a10ec67b0439)) (q (w 0x14de6c0813d1cba 0x360453e84030a35 0xe3e395838e8cf7 0x156204ec2790139) (w 0x79c2d042798b56 0x14062be85008ab3 0x662138c74b04e1 0x4ec442419983ee)))) (q (q (q (w 0x16ae32188168b43 0x1f72218c64d0861 0xff424f4207840e 0x4de09b8d8a893f) (w 0x5622fbc3c10bed 0x1bc260415984ae 0x3be08f80ee84af 0xeda0acc1590575)) (q (w 0x40451942bb81ea 0x32415280bc876f 0x1ccc40440c981a2 0x129626384a4854b) (w 0x21d4224859b0539 0x166447e429d9d2e 0x131e2d785148983 0x54c0a8811f1dc5))) (q (q (w 0x12c62588e628b37 0xc6e18e831b0609 0x179218ec6331429 0x178a319c5af0e52) (w 0x10da321c4c90b5a 0x277c45a899d0662 0xbda21bc5bb0e5e 0x1f7617183051762)) (q (w 0x2572404c2e318e1 0x21d637588178f1e 0x322a442c6eb12b9 0x346438f86fd0852) (w 0x11a42488ea115d6 0x16bc39785e50406 0x2652101c8c90a52 0xe2415f89031ea2))))))) (q (q (q (q (q (q (w 0xd5c70e8a550fca 0x236449588ab10e2 0x6f40f581f703ea 0x2324375895d0406) (w 0x188c66b420385c6 0x237c37e8bd7132a 0x1e1c4038903189e 0x22ac4c3894b19e2)) (q (w 0x24ac08d872f0a52 0x3634391442990ea 0x10a40fc85e50ab6 0x1cbc29488d9037e) (w 0x3d443a892b0b5e 0x3a8424885e88853 0x222c2b7857b03e2 0x15be2d7872f0a52))) (q (q (w 0x24ac2b784291109 0x41437e442990ea 0x14a451e8203123a 0x21d451e42038e5e) (w 0x4143978da48adf 0x1bb421483ca820b 0x15bc49543cb8406 0x80c082891d0796)) (q (w 0x334c3718d04820b 0x335a101c0f50bda 0x33c21e5c06f16ce 0x24ac46c856b0f06) (w 0xf2c45581f903de 0x374a214c0f5037a 0x17946d085eb0b52 0x13f4272855b12ce)))) (q (q (q (w 0x19fc3fb456b9ca2 0x13a41308b01076a 0x284064478789ce 0x100c5758ddf1d42) (w 0x1e1c6e7896704e6 0x201c42980ad0cca 0x206c41089b510b2 0x24fc4c6807f0ad6)) (q (w 0x260c2f686f50df2 0x10a407a897b0c7e 0x1ba45eb864d132a 0x257431186511296) (w 0x2860028a3d0dd6 0x74c4958f5311b1 0x28445583cb03be 0x2f5c37a862311e6))) (q (q (w 0x3d432689950dd2 0x2574328894b147a 0x2c4c0a740a18dd6 0x24aa0e9c06f19ae) (w 0x1f740a689b1070a 0x1f5c3c5876f139e 0x74c455856b104a 0x3c320efc42901ea)) (q (w 0x1be41398d810a6e 0xf2e31f86510dea 0x14de27289ed1b9d 0x14dc05083cb12cd) (w 0x1be421481df123a 0x2654101820f01ea 0x2f5c31f89830c9a 0x188c37a86511296))))) (q (q (q (q (w 0x1ba44bd86eb12ba 0x19ec62640a1947a 0x44432886f91a0e 0x4744b341df8142) (w 0x28605081df0407 0x26340efc02f12cd 0xf2e375895d0c46 0x100c0b680c102d5)) (q (w 0xf2c28d8d070546 0x194437c86eb13ba 0x30605088c90c7e 0x24ac46c8871116d) (w 0xb8c0de81f703d6 0x70c43881288797 0x13a406c456b86d6 0x2cc3dc879d0ebe))) (q (q (w 0x2b4428827a8167 0x199c10680990666 0xb6418c88ab0166 0xad42b5892b1462) (w 0x88411482251ae2 0x236428a858716f6 0x5bc677840301c6 0xdac00c83cb04e6)) (q (w 0x2474786868305c6 0x4ec09c899d1e6a 0x24fc4c68105026a 0x1bac4ae8a3d11e6) (w 0x252c37a86f90c46 0x17b432689950ca2 0x1ba44bd863f1306 0x30408880a11192)))) (q (q (q (w 0x25744c6862303be 0x2e2c6bd40a18dd6 0x3c3c09a891d12ce 0x5bc67780b39e6a) (w 0x20140f5892b0e5e 0x243446c853f1a2e 0x28f44ee80e301f2 0x240c05086eb12ba)) (q (w 0x1cbc04180b28183 0x345c402892b02de 0x1bac4ae8a3d0a7e 0x34e448e40b38142) (w 0x1fec3c0813d1372 0x19c03a807f029e 0x1c3c1048d0481b3 0x17b430082ff05c6))) (q (q (w 0xca458e887083bf 0xd7c6758c290ab6 0x360409e8f0d0392 0x22ac06c81df123a) (w 0x16ec37e88b503a6 0x14a44bd86270142 0x14dc4b38105133a 0x25744a586e917ae)) (q (w 0x28f405988c90dd6 0x2cc4ef86fc8167 0x16ec29b89670a52 0x1ba45eb894b0142) (w 0x259a059c6eb12ba 0x252c29480d98a6e 0x1bac4ae86e917ae 0x252c06c895c83a7)))))) (q (q (q (q (q (w 0x22ac21b891c81b3 0x7ac0fa813b11b2 0x16ec45a84291192 0x1bf4375895d147a) (w 0x189c05981d301b2 0x1ba44bd894b17ae 0x2ce05086eb12ba 0x13fc60086650f65)) (q (w 0x169c2cf87e3109a 0xd7c312896104fa 0x14542ea8c5a84e7 0x3c340e4827307ba) (w 0x21d448e8d81027a 0x25ec51e893f131a 0x26741a7892b0dd2 0x28437e88b5020a))) (q (q (w 0x2472139c5bb0a76 0x232409d808f03be 0x22d43128a3d04e6 0x16ec29d80a10dfa) (w 0x110a0efc6e912f6 0x14ec04786f70bbe 0xafc3f18e3284e7 0x13641ee88ab04fa)) (q (w 0xd7c0438443087e 0x24746c0813d1e1a 0xeec13988c910ea 0x1bf445a862503be) (w 0x28f42dd8105133a 0x30405086e912f6 0x240c1a7892b0a76 0x189445a8a0283bf)))) (q (q (q (w 0x25ec2dd898d005e 0x14ec375895d0dd2 0x2cc0ef827392ce 0x2c32059c0c11206) (w 0xe401b8ab10276 0x36c34b80610ff6 0xdc387406182aa 0x36409d81391e1a)) (q (w 0x14fc0aa806117ae 0x1bac4ae86e91192 0x180406089030142 0x38ca030c0b301b6) (w 0xad43418bb918da 0x9444ef88b50442 0x26740aac6fd049a 0x74c31380d9020a))) (q (q (w 0x25ec2dd894b17ae 0x284375895d0dd2 0x2674312815481b3 0x9cc6a68105132a) (w 0xac01b80d90a76 0x1840a3810b0072 0x27742dd80b301b6 0x284374897b0dd6)) (q (w 0x263a015c0c11206 0x8d46be872f0e8a 0x273a030c53b1406 0xdcc41883850fae) (w 0x18448e8ce51392 0x1ba462a8f3907ba 0xd3c495853b0142 0x1bac4ae84e5147a))))) (q (q (q (q (w 0x2ce4b381471542 0x2734501872f1715 0x26d427c85f305f2 0x1e0c3c08a55140e) (w 0xbc0598067029e 0x25ec4c6896709ca 0x14ec375895d0dd2 0x18448e40b3947a)) (q (w 0x24ac059809310ea 0x2ce0508a3d069e 0x263a06cc9df1e55 0x247411a8d7d1e62) (w 0x41435f80d90ade 0x36e05085bb0a52 0x26d4286850519c9 0xb8c412881b0fae))) (q (q (w 0x142c272891d1ca2 0x2cc4a580db12ce 0x2574374897b147a 0x3942059c0a10dd6) (w 0x38943fd40db89ca 0x36c4a5808f0212 0x281c17b887119de 0xd643e783cb14aa)) (q (w 0x28f44ee82e31012 0x1bac4ae86e912f6 0x26742dd853f01b2 0x42605088050e5e) (w 0x284c28583f500c1 0x2844b38109123a 0x295443882f680c3 0x20241e587cf19de)))) (q (q (q (w 0x24743fd835f05c6 0x18409d8139026a 0x201406c872f133a 0x260c05988c90a7e) (w 0x28f42dd80c10056 0x240c05086eb12ba 0x1e7c41e88d88057 0x2e3c58c8f0d0fc6)) (q (w 0x201453e85d9123a 0x161c0508a3d1192 0x3641af88ff0a32 0x26742dd89030a52) (w 0x2472030c02b020a 0x36403088750cf6 0x28f448185bb143a 0x186294802b1a0e))) (q (q (w 0x8841a68df71169 0x2ce18a83130dfa 0x3064ef89611169 0x161c03089830dfa) (w 0x146c28c899d07ba 0x25ec2dd8529020a 0xac48180a10dd2 0x252c45a8f0280c3)) (q (w 0xbc2dd86270c4a 0x2574374897b131a 0x1844b389030dd6 0x26743ac85dc8213) (w 0x14ec78a89d901b2 0x28451e86e90b76 0x2474375895d09ca 0xba06cc96714fa)))))))) (q (q (q (q (q (q (w 0x25ec4c688b50c56 0x556375895d0dd2 0x36c3ea8f631035 0x2014464890d11f2) (w 0x24fc4c6894b02aa 0x1ba44bd89dd0b76 0x1bac4ae84e50142 0x3644b38a3d05c6)) (q (w 0x4244c18a7d123a 0xae481802b00c2 0x3c343cf856b11b1 0x23240b48b8f01c6) (w 0x349453e891d0236 0x17644ef80c11306 0x1bf44ce83dd0b0e 0x14a4082851b0a32))) (q (q (w 0x260a030c1110b76 0x2b045c58a7d0166 0x14fc402872f133a 0x1844b381110b76) (w 0x28f4374897b0142 0xac03089671db2 0x1ba451e897b0142 0xb8c572402b9206)) (q (w 0x281c4278b3480c3 0x207c3708a628143 0x3060f088aa8167 0x259a06cc52f18a5) (w 0x189c4d4894b101e 0x8d43bf8400820b 0x203c10188c88213 0x189c082894b0502)))) (q (q (q (w 0x1bac4ae81091306 0x1ba464782db12f6 0x1d52082c6230e8e 0x16920aac9950c4a) (w 0x22ac46481e1097e 0x252c4b3808d011e 0x13d46df862b17f6 0xdbc166811112f6)) (q (w 0x35f42a18a7d1aea 0x5544c182351afe 0x23cc4ca86e5133a 0x55601589710c46) (w 0x1bcc6df865d043d 0x361a0e9c2db1746 0x6f474e814b0cba 0x1e2c46c8adf078a))) (q (q (w 0x4145b088310ac6 0x25c4479899d0b22 0x1bac4ae890d0056 0x23242968967023a) (w 0x260c313894b0502 0x323c08481d312f6 0x1d1c37486ed05b6 0x2362082c62302aa)) (q (w 0x33541e285871952 0x4740e9810506ea 0x14b4464890d12ce 0x260c313894b0502) (w 0x25ec375810912ba 0x1ba43768c8f05b6 0x188c47981550e8e 0x259a082c02b12e2))))) (q (q (q (q (w 0x14b4464890d15ea 0x2574313894b030a 0x1ba437686eb12f6 0x556015897111be) (w 0x24720efc02b1331 0x3a1446c42038abe 0x9ee25c84b284e7 0x2b6a1a7cb3111b1)) (q (w 0x236445585630b3a 0x13940de81e903e6 0xa221b7c1df12e2 0x2634017428981ea) (w 0x18ac3aa43739206 0xe164648f591296 0x1224204815d09f1 0x4440988d591296))) (q (q (w 0x281c4da8ae31352 0x16442e58841107e 0x4141b7891d13fa 0x139449f898d0706) (w 0x240c4cc81df12e2 0xdbe7128f6882bb 0x106438d8d7d1c69 0x1ba44bd86251306)) (q (w 0x25c40ae874f1256 0x188c35788c903be 0x26644818373070a 0x13940f3827282bb) (w 0x3d92139c1df12e2 0x1bdc6ac8e250072 0x1504220844304e6 0x12e4455894b0112)))) (q (q (q (w 0x188c0ae84a7097e 0x23240ef897106e6 0x1fea0aec9991206 0x23747128b790072) (w 0x2242a086f709b6 0xd3a01cc8c90862 0x77c4b880e301fa 0x5940998202869f)) (q (w 0x27da1c2c8c9069e 0x189c08884a709da 0xcc4bd816501a2 0x24fc00c8219006e) (w 0x2c3c2c8898d005e 0xb7412881df12e2 0x252c32688c90112 0x266448189950072))) (q (q (w 0x260c1f78ad88797 0x1fec1198237123a 0xe44a583850796 0x139404484310442) (w 0x1d1c49588c91206 0x5745878591132a 0xe60ef89711332 0xf7c2048ecd0539)) (q (w 0x274c47d8b411342 0x210441f8a07136a 0x164427284bb0b96 0x4c46ac894b053b) (w 0x24fc4c685090222 0x240c4cc81df12e2 0x260c22e85ca870b 0x356453e894b1be2)))))) (w 0x26640ef897109ca 0x3cb9206 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,17613995112394178188941906138840055814),(4,139103321989303),(5,119860593524869),(6,1139534415212847257),(7,5152358504997523792227912499404993),(8,119860593524871),(9,17047724158),(10,119860593524883),(11,99136086636478846428848196),(17,77077544220450713630974114),(19,571993588077110152264798060678),(20,77379554463065167384281233),(21,16913473761),(23,761166618121920597),(28,5213203238280661862839435879776280),(30,16980279380),(33,14093884491596093440065),(35,10551960982613844508679),(36,136349642924065),(39,32039153918684608174850087),(40,128450951049373550557331463),(43,127558852092039),(44,972895727079465095),(45,13825794191),(48,19647332235249081842401300),(49,1035941177416278183),(50,3568273057008844520987282489614878585668354080),(53,1040449724912951449),(57,21763099804354644795244548),(60,7969898751338826875015),(61,1117003218305491076),(64,1013429776953188485),(66,959377231817392261),(73,123709488226505),(74,16980295765),(78,1207024624592855044),(80,126034354072502719557697556),(84,1013422626637553797),(85,2072790),(86,107598382910852910686052425),(89,257522056684620191652699734036),(91,47522051017484428944849675546773340177),(95,9445872500154771898583),(96,1134986277444395033),(100,62871743399174749788635270),(106,99135754568063921825587268),(108,8523395679382079217814),(109,12544240881519320178708),(110,544759510679549847462585999500),(111,1148545463832207567),(112,968374535534575763),(115,14942245541958624911366),(116,572010483352567861),(119,31132533327436932286980103),(123,1148541614467653830),(127,968391028141875336),(130,9298280515571983655017),(131,8117540287063193264261),(132,72846340961482432224559273),(135,999920078253678749),(139,9445818463007429484711),(144,77078356138405333248000157),(147,11437661439067005837365),(148,314465182133603519358027694100),(151,279803768724182830155724750865),(155,7969961814378463568007),(160,1148557008301646014),(161,56497869158019043824780075127055523860),(162,9372026980913873535142),(170,631425591549743670969892659265),(171,69291202203611432437664898824087830548),(172,152464114477142015958780081212701322723377),(173,999917328065110169),(174,76166495991742196747599896),(175,762659319474267695125717221380),(189,4169401060404111065105),(190,986374640124461203),(191,67103352950414751847989380),(192,9187518997882446733481),(193,9187518980837935972488),(194,1148554810352017561),(195,163),(198,1144037465621504206),(199,65287897906426778783719557),(200,68916667735239912647229591),(203,9445872500154973249752),(204,9408852905719489896601),(208,66498963579883003948712076),(213,77379554490089513927573649),(214,2072663),(221,2292174757518618429041629762961436),(233,42540184500305487861122878904303165606),(239,2064609),(242,12986944728737795022865),(256,30225580658762184805892100),(257,9297978738106622976053),(258,1148557009174143191),(259,9445872482559699771552),(264,1315106069726666756),(265,5132046386948807711423298992128176),(269,69521167687169556727668870),(270,9445872497405053116589),(271,1026919682631049348),(277,727993370600644480115771965465),(278,9408979015304142626978),(284,1044962119425319062),(285,1044962121572868231),(286,8560329690579020873862),(287,1035923583082487942),(288,1035927981531652230),(289,139104865665236),(299,34155991655680763643478033),(300,1806001728584532012),(302,99135754595081671299113028),(304,886464203882927368394676707396),(305,14647097636781151133702),(306,1531274456545263635),(307,102266259734690),(309,96725429056282854917668884),(312,8892344063958034227353),(313,76168267176443835901976629),(314,901327947130241644526205239364),(315,111225344837124888237309997),(316,1148557008301678808),(317,279804977834532950761729048649),(318,124826276857169123924820030),(319,105016045478050),(320,1121528811856863385),(321,1139547060267884750),(324,3468379745757778149401),(325,69288037731720674820661510648021286918),(333,1117024664284897353),(334,11601918232342331287669418702626336798561192255494),(335,15089945617330784911409),(336,2576145827664243249198766473297964),(337,8597218685024631701641),(338,1148550411634614491),(339,633902377990588229915770339516),(341,1144045712428351662),(345,16040190086),(347,2292184663456931848695686485114912),(349,69291202203611429338598374844767051801),(354,16980033590),(363,77380587593332631719485585),(367,29319919527918515213860884),(373,1396149973036507155),(375,16980574308),(377,1866130252360779871084523250941964),(384,8194407950801318875095517702299680),(388,19647332212727234408218646),(389,38387195225417763256680495),(395,9445872508950931841197),(397,1396149423549374486),(398,1040457422434017446),(399,1720444884026351671),(401,70617529460737112790620479647212208194),(403,7261909808262209505806627541467208),(410,126034501659974902866935813),(411,32038784983802034472189980),(412,74958713987360327564009534),(413,56494218272293882079840806851290644484),(420,7084410015749225414812),(423,623968026710223751050588495937),(439,623987068029811007700732018822),(441,138545445134421),(444,67132261031769992436841700808414363654),(445,945851479941213921694813511790),(446,9445881505702947012790),(447,139650863194285),(448,139650796011693),(450,23020435055851515733496653466320710328577551499281),(453,279807698175895012607363776544),(455,1148557007093506231),(458,1589788262325731348),(459,1148541614467752086),(461,515041393876433066745964642444),(462,1157531219388539030),(463,77379554476576516559511712),(464,13577871053491706396720),(473,68009641311114617072746632),(474,32039670540121858879045636),(475,66498890031623881197068435),(476,896305396087570564),(479,13134590742770001485897),(482,5192893603971444565228516766138525),(485,41874393944369377770751244421560967200),(486,77078171670978891817230471),(487,14352026303792258015238),(491,1026937276964864197),(492,1026937276696404100),(493,1026937276964839556),(497,124828342847467733249613897),(500,614073270296196918405652258838),(501,74959156637158852818255925),(502,6653437518339196800118881595760708),(504,7424129475846127265390361259204661),(512,72846340961482433365467302),(513,1035941177416278150),(514,1000352269977598010409617891360),(517,9445881515601101832366),(524,1121527164670107745),(525,9372026980913873797318),(526,812155769086766438446113415176),(527,77378373745326066140283042),(529,631418941461512557183219908808),(530,8707894637619850805385),(531,111225344855152483302383633),(533,3991983132392807325053002493891056829720805420),(534,32038895677780574146437148),(536,9187564009137426866321),(538,72544146368541726703468748),(540,32038895686789422668619804),(542,77078208514915346291171490),(548,15053020595190753755202),(551,2194797023792968557976298003006497447429821400384140754976),(553,10330613577174004998166),(554,119860593524899),(559,279807698323500492044639010848),(563,8560262140434176327816),(567,9798992004),(569,616563963479382917978406928439),(571,131957302001805),(577,2150158271677700482952799449350159),(578,32038895677780574146494492),(581,7464206540028306724690322772066332),(582,9445818439365111021737),(583,124825649582289029129879566),(584,1148536666665394383),(587,7637744768020833730696),(591,1044962121640239311),(594,72846562295392469364818062),(597,1013430327178879126),(600,12986944723789791436832),(602,12987016787981436035104),(608,4685968444012919971872),(611,1148541614534877382),(622,77077323035185857238147225),(629,3579078225700204052500),(639,1000352270494138392211066626080),(640,9335137992517186986129),(643,11363577191111229612061),(645,75264155630653003640676503),(647,1121523314164293758),(665,279808000370424893023302664236),(668,119311306506264),(670,1148550411634614494),(675,262470492295739760873408970758),(676,9335083938325132976273),(681,11363649248705133256724),(682,1071983720276877513),(684,8117414155484079988869),(692,140200686051463),(698,77380144799408472895103136),(699,886461786031288140784654999584),(708,1080995317645164711),(717,1012719580079057849254460727304),(720,1121514518004293785),(721,38385793119740276307787796),(725,9445818459157327061168),(728,1139547061073059940),(731,419246653542222150748269365000684769017862),(736,1040455223679312073),(743,981897982155833478),(745,1013429776953229513),(749,21103786620225480697445307646606786604),(762,1148538315932745878),(763,126034354072506568654004260),(765,124826276857169123925016614),(770,11806425149670160703520),(772,1121523865060622448),(777,68010194893611054185111712),(783,8781695141207319584934),(792,999917329071923353),(793,77078356066364783855329440),(801,68010194893611054184792209),(813,13577884560991651110985),(814,77380624486820780614983845),(815,1148557009375469775),(816,1144046262788087982),(820,586853704731496090487578239174),(821,9335137996365679403184),(822,77378373722796522057474193),(823,77380144830940816776732848),(828,1261048029985841159),(829,65289927286993157224734870),(830,1080994217999302828),(831,14647043593583743614985),(835,108203030288100962167349295),(842,1720444884026638383),(843,574473094970082794893888102536),(847,1148557009375387855),(850,1148557006153900192),(851,76775645059170552631640265),(852,995412629462950021),(853,1144046262788145343),(854,1013428127551529110),(856,11806425167262682431505),(864,38386863053417298377572372),(867,76775054668777454925627542),(868,1396220891536728086),(869,9150544413602230616196),(872,7969754638899999875205),(874,1139547061273567305),(882,9408961005853435420841),(891,9187383865151929393300),(893,262463238002884740209696759812),(895,1585336895406874641),(897,4685981954812741689361),(898,911158025127196121707256872997),(902,8762315419703491873508791253598240),(903,574473699433006102560051069064),(904,314473646274736963220564008998),(905,12987079838376689000521),(910,9482774990553374711958),(923,2072676),(925,19647258394216945212899348),(932,574473094121388434720839237764),(937,1751936540138848260),(939,1769950938648330244),(941,1787965337157812228),(942,4685909891720206098454),(943,1823994134176776196),(944,1842008532686258180),(945,8043748802220925706402),(946,33853833920188962826453008),(947,262473514794756239832910438404),(948,1396151622304178201),(949,62870636594532526574338181),(950,3514653),(951,3547445),(952,14905446626656480772125),(953,1769972931565568044),(957,3481873),(958,126035017979635242799349786),(959,8523373153686153199785),(962,3449113),(964,3514649),(965,3547417),(966,279807395833728110513388732462),(967,382841706145816601),(968,3318043),(969,3350811),(970,1866192158128120523177374324523020),(971,16980574292),(972,3547421),(973,3383583),(976,3547423),(978,3252517),(981,5172611206156221633643797888123037),(982,1153058409979388057),(983,10330505479785952739345),(984,38387564029689350561570836),(985,14942340130748496445506),(986,1783483730447679532),(987,2576106208444534829790038247866390),(988,1819512527466643500),(989,1842030525603495980),(990,67401193472189584621666336),(991,16979787800),(994,2531609),(995,633902378470253114877692625053),(997,51177427936563469212387987540404125700),(998,72845455238512379174199438),(1000,3137847),(1003,3547447),(1004,1783483730917580844),(1005,3318087),(1007,11363649242107862032389),(1008,1121528813870317761),(1014,3547457),(1015,3318109),(1016,1117002668414541833),(1017,9408979020801700765858),(1018,69293392354714473681005572396524535828),(1022,8560158537849054044293),(1023,8215138491070938470153360337158150),(1027,3481929),(1030,77380661164105355031191705),(1031,1153058408234557609),(1032,70126110063690805383864486),(1033,1035947774888738918),(1034,1121528812863496361),(1035,9298113812008435884057),(1036,1040453574210543817),(1038,75264155693712743333150873),(1039,25692699239112873404039188),(1041,3514709),(1043,9335137974922786513058),(1045,131404391702703),(1047,77380587521266241387438240),(1049,1567305453124837404),(1052,29319845686869884097708052),(1053,231997674965759239698600977497331906474287371810553860),(1059,3514721),(1060,8892371098750474723463),(1063,3416421),(1065,3481957),(1066,1085487370991116421),(1068,3383655),(1069,1035927981732978822),(1070,3449191),(1071,3481959),(1076,68010268698602296885616785),(1079,141304224686144),(1080,1134992872366907445),(1084,279807698323500494243930701892),(1085,3481969),(1086,136354073264332),(1088,572010483352510493),(1089,1040449724912836774),(1090,16913473620),(1091,107),(1092,1787965337627713540),(1094,102770058275970783923052564),(1095,10330559516384881221654),(1096,3137877),(1097,139650191073343),(1104,85771571437601),(1105,77380144799411771899838671),(1106,9408924968811891458255),(1111,1121527164602753222),(1112,12986944727638283509792),(1117,16711843924),(1118,8264952076524132671509),(1126,1148557009375518910),(1127,999917328266616985),(1128,19948161548430509430849540),(1129,954848886466486293),(1133,19647258416744840498020384),(1136,1720444884026662977),(1137,549711271869839665271319838870),(1138,574474001627504458328219648134),(1139,77078356133924276428005582),(1140,106389641527147772022104089),(1141,6493974569610130817105),(1142,15089819494550180372486),(1144,9445872508950931800237),(1146,7047444454062500708488),(1147,4649857837676068788928421260498629422343594050),(1149,12544222866021097775177),(1151,1040450275608019079),(1154,9445818464106941358256),(1155,102762421323924269040902169),(1156,9335137996365947764900),(1157,1153027619224346784),(1158,1135006072345108501),(1159,18740379517029239962648584),(1160,118209782268051),(1161,99136086640987943144554504),(1162,954863182198022167),(1163,1585336894333091865),(1167,1265562078530797588),(1174,141303955308608),(1176,27808430103891370167140360),(1177,257520848017045989605989679112),(1178,15384967400829514850324),(1179,58337681351883070110957725),(1182,136349240836228),(1184,5679589725277450111145773069705236),(1185,14647012062339038109700),(1186,119307279974472),(1187,68010268698602297355378833),(1191,1585320400450560032),(1195,13023838211936069525533),(1201,257520848090832965900827885576),(1204,13208364209916567248966),(1214,11363577184513824161817),(1221,257522056610770156716539805716),(1231,1441187618913443869),(1232,12618036868861838114889),(1234,1153058409375522969),(1236,1540282755446382614),(1237,1148524020670759074),(1238,1720444882952806462),(1239,11363577188362718978073),(1240,11363577188362450542617),(1242,3383639),(1244,3383607),(1245,77380661164111952100982929),(1246,18740379584583234373206036),(1247,25691961310803128658108438),(1249,869298093987987519),(1250,10330568524683647590420),(1251,14093884496544566927422),(1253,13023973324872827199510),(1254,1540282755446104086),(1257,3383679),(1262,181),(1263,141303955062848),(1264,13208364209916567396422),(1266,141304358969408),(1268,3137889),(1269,314473646385412920766806753312),(1274,12581116359116990316576),(1276,1445708813008764960),(1278,17248010304),(1280,1720444883154198590),(1281,1153058408301666473),(1283,3416405),(1285,12654903335411828523040),(1286,14093884496544566927454),(1288,1589840494832894014),(1289,1044962120432017577),(1292,11400380605617169367072),(1293,14130642861308592652320),(1294,1040450275608436886),(1296,7933005284632488460420),(1298,14093884496543291547703),(1300,38387453479834795660148768),(1301,38387896273750158727315488),(1302,2398346975799809384470),(1303,1153058409979486409),(1306,11363577185613537116185),(1307,4685855830930679398425),(1308,314470926191642825358326612016),(1309,1474612),(1310,2039860),(1311,2072660),(1312,262470492037476332793191841836),(1313,2072628),(1315,12282150975),(1316,7748722306208515335563014614532116),(1317,1121514518205350023),(1318,140200686051478),(1320,14093884491596093440062),(1322,3416373),(1323,9445872508950931939516),(1324,9445872508949925167261),(1325,18135842874288826065534996),(1326,2793781),(1331,1148522920622260386),(1332,123314603042287727034376258),(1333,29319845709414273399390228),(1335,1153060607593250925),(1336,1585320401255964704),(1337,77380587521269540660576461),(1339,1531270607113969684),(1340,77380144857947019029061768),(1342,127005875314838),(1345,999920078253432979),(1349,10939973686),(1352,9445872482559699689625),(1353,38385793119740276106379296),(1354,7969952819276588228756),(1355,64987179116064012466552977),(1357,7969898751338826875025),(1358,11437553318590417354790),(1361,972861642218995733),(1362,972861641278545941),(1363,7969714102104837128325),(1369,1441221706257014832),(1370,3449161),(1371,972895730502393991),(1372,257520848090832965900962103304),(1374,3023129),(1375,1387141674270367780),(1376,138550679625751),(1378,16711352344),(1383,1396149973036736550),(1384,1139514621251829917),(1385,38387896215219308503482400),(1388,11437553318590417379366),(1389,12544222866021097578525),(1390,1387199398496583700),(1391,77380144655275139454468253),(1394,19647332235247982129446932),(1395,12987016787981905764384),(1396,28412966863738020437475350),(1397,1013430327178879174),(1398,3514697),(1399,1950076232515354632),(1401,12544240884268099321929),(1403,1153027620096827559),(1407,99136086640987943144570948),(1408,14610298737421724516418),(1410,13023869734385554604100),(1411,257520848017045989606124191776),(1412,279804977834523939713378205728),(1413,99136086627470547662479430),(1415,141303955308656),(1416,17047691390),(1417,2695449),(1418,1261083214357930004),(1419,18777394174305893411925937044559413268),(1420,15237582613718174720022),(1421,4685909890619016650777),(1423,1265547233580154912),(1424,29319845686869884097691656),(1425,972895730301067411),(1429,29319919505400515398934548),(1430,27808430166941764950343700),(1432,38386973832974677137661972),(1435,1153061708312879287),(1436,1396146124410372121),(1437,2629913),(1438,1445673074249875476),(1439,19647332181193240051105812),(1440,12618144956902162473030),(1441,10330415389651463372805),(1442,62870636653085369849487502),(1444,1873533183275270176),(1445,1544788004810915872),(1448,12752183319),(1449,39881383643390443131807643919503704200),(1451,2039976),(1452,1117010917370028164),(1455,1396151622304178214),(1456,3468402264857574031380),(1458,869298643609600157),(1460,2109568691251538281200733216997384),(1461,8486475169635688054937),(1462,13356163207),(1463,314470321470415540720478142508),(1464,1116998822943662096),(1465,77378373691277921869865113),(1467,77380144799408473029337248),(1471,108203546882508916916019270),(1472,77379554476576516559077533),(1473,7969898751339095335045),(1475,31133566520768538924982345),(1476,127004733988935),(1479,972865490711134341),(1483,9445800424966467199136),(1484,9335137974922383736992),(1487,4685909893919564873760),(1489,140200686051494),(1493,1531277205727518788),(1498,140754602614959),(1500,13208364209916567396390),(1501,1148541614534877334),(1503,7748766888976957276835357435682910),(1504,12282282047),(1506,1148518521837469846),(1507,12987079838376621940768),(1508,1261054627055607827),(1510,1139516821281816738),(1511,1135011022027219100),(1513,314466089898014508338383159316),(1515,1135032463845400645),(1516,9408956492909435797708),(1517,9445881519998141825214),(1518,27808430076882417256439828),(1519,1720444884026662967),(1520,1148536666665377993),(1522,7261716721353962852079567725461605),(1523,1148557008100139198),(1524,210015244501051),(1526,1396149973036711961),(1527,1720444884831576111),(1528,1720444882952527919),(1529,33853944744784538091667500),(1530,1148557009375576286),(1531,1148557009375445182),(1536,13134568226422474448964),(1537,214020291254243630300654520572190951057104303491694596),(1540,10551960975468025610262),(1542,1071984270166909129),(1543,1148550411634532553),(1544,108312969494662),(1545,99135754568056224505602065),(1548,972895727079120967),(1549,175926222905361),(1555,9445881505702342918306),(1557,1139547059999326365),(1558,9408924967160811716770),(1559,257515709381282286892631638024),(1560,9408924972108614082722),(1561,7261652348774667755357265938145318),(1562,72846304000439192561197192),(1563,1117025213370474697),(1564,139654888955999),(1565,1153061708514517214),(1566,2941239),(1567,122408425186410819356295234),(1568,119688342092277903713206338),(1571,122060220317767),(1573,29319919473846178935898120),(1576,38385793119740276307787798),(1578,574473094970082794893887996036),(1579,373896278838049340145084588064),(1581,8560262142083443769477),(1582,574473094970082798742581878982),(1584,29319919527918515347783700),(1585,1080995317645164735),(1586,9445881515601102094542),(1587,8191327264457543311495),(1588,38387896273767753061204000),(1589,572017632325673008),(1591,871608923411475773052359835680),(1594,11437445232199360462895),(1595,3456759802610970293228846808983953707041439748),(1597,1585320400517718048),(1600,1148538315999994054),(1601,1148550411634417862),(1602,12544240884268098854917),(1603,1148554810150944999),(1606,122608969900183),(1607,1121528813937426625),(1611,136352931848208),(1612,15680241429891131244592),(1613,7969961814378463568020),(1617,29319919527919614859411478),(1619,1148557009173881022),(1621,314466089897982970494594555924),(1622,314466089897982970496003866653),(1625,972895730301067417),(1626,1148554810352271576),(1627,111225344855152483302244369),(1629,8486475169636828758163),(1630,13208377720165357969481),(1631,14093884491596093464641),(1637,14093884491595489370191),(1638,33853944744784538091667493),(1643,99136086640974748669124625),(1645,1035925232349929606),(1648,12544240884268099248148),(1649,77380144799411771564171424),(1651,1387141674270367764),(1653,27808430103891370167156756),(1654,67),(1655,7969754636151019479173),(1656,1261037034668236822),(1660,77380144799411771899830473),(1661,1013431976378704022),(1663,11363577188362316300317),(1664,1139540463197888669),(1666,257522057164172478927826354196),(1667,118761685901462),(1668,9445818460804647592017),(1669,38386973864503722820165657),(1670,1396185707164639257),(1671,19647332235249081641074710),(1673,9187518998432538239112),(1674,15680200877151237996552),(1677,12101573076292473528387),(1679,1441205211435032624),(1681,9187518998432269648040),(1684,12987016787982039588881),(1686,1441221704109490201),(1687,77380661308244735987212496),(1689,77380144857966262831538351),(1690,1139534415481462938),(1692,11437553318590417379350),(1693,111225344864159680946511889),(1695,15680241429891399680048),(1696,38387453493361538668937248),(1697,62871706577752443885592712),(1698,72845344589573134576918664),(1699,77380661380308926490812592),(1700,11806353092076257116189),(1701,8486502191785355886792),(1702,72846340934460285912645768),(1706,9445872506202152755387),(1707,7969961814377993674887),(1708,9187383865151929393302),(1713,1144046262788145329),(1716,2576128490155799620174094440783916),(1720,792726454291046533),(1721,1585320401457192977),(1727,106115154436265),(1728,118209782292615),(1729,107598235323386772274618404),(1730,9297983264800424214660),(1735,4686022490505305563183),(1738,140204444623079),(1741,2941237),(1745,1148557009173881015),(1748,1040449724912705683),(1749,633902075796053850299794063534),(1753,1139543210634780829),(1754,123314344747336099095494722),(1756,5192923328738667914020240177209492),(1757,11363649242107861958661),(1758,1148557009174143198),(1759,1044931881915957381),(1761,77380144848956864352297136),(1763,9408979018054733668509),(1766,954862087519248519),(1768,107598567378292548068548676),(1771,13577312602188096593959),(1778,1121515609998917656),(1779,1116979029519540358),(1781,210469454010749894714980565017),(1784,1135017066924613713),(1785,462801633109047799366691630839095225655302),(1787,38387564200851427920691238),(1791,2576145827361938038853907807453232),(1794,7969754636150751019143),(1796,28412966877248818111520788),(1798,999917878961954963),(1799,4685855830930679373849),(1803,864795044384989340),(1804,1044962121572753543),(1805,13503521126143398363185),(1806,11363577191111095369757),(1809,118209782268057),(1810,972865490711109768),(1814,6235720159176139391109),(1815,7969961814378463568008),(1816,4381493223491685054086858595696774),(1817,1441221704109391897),(1820,15089914069593136472110),(1821,17614238568164229386743457245607403566),(1822,11806353092076257017881),(1824,8486475169635620995239),(1826,1860022383923339302),(1830,38387564200849227957936160),(1832,12544240880419607224340),(1833,102762421292397422382063641),(1834,126034243319974085320417305),(1835,18610672720312785016853349397329739785),(1839,11806425149670295044141),(1840,4259615215139240465412616645302272453698240556),(1842,32040297616812779986280454),(1844,12101532538946816909380),(1847,945894393560867997995703517246),(1848,13208422760010325221414),(1853,435579043897361968613270922097335309008913),(1854,7933005268139679883414),(1856,812155769086973621072208404488),(1859,262472305979671133941301526556),(1860,12752183459),(1863,9297848146915528572982),(1866,106115154411670),(1870,869299743725289634),(1873,69823436013043914066395305),(1875,77380661164111952772087968),(1878,138553498263639),(1884,59243416400319521383055493),(1885,14905446628856040955950),(1887,13134550211474074664996),(1889,1085478022457639057),(1893,2150158270771006118245676999983148),(1895,1153061707239252167),(1903,77380587377136757714043042),(1905,15089819494548301324294),(1907,14093884496544566591535),(1910,2576170584953502760916402861260828),(1911,76473450434700800018735264),(1918,77378373722800370482389145),(1923,52),(1932,1824030971037630470),(1934,1085495069048692902),(1935,1117016417277452433),(1941,1153058409308422313),(1942,7121298999746992775313),(1943,1121528813937500376),(1945,1148554809680715945),(1946,1135000025098764425),(1947,12618707953585297743957),(1953,1139547611097399465),(1954,111225344864161882049978405),(1959,9335128966624020021405),(1966,72846340961465389056073890),(1968,10330505457795518857223),(1973,2064613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23646f8854119dd 0x3a3c65185630eba 0x24741e581110266 0x164401c88ab070a) (w 0x1d1c587802f1256 0x77c4b884e5131a 0x26544cc89031192 0x35447b403982ba)) (q (w 0x189c2ae88011052 0x17b45c383e31342 0x6044bd8bd71306 0x1394281893f0dd2) (w 0x266448181df12e2 0x10342e240d59296 0x281c4da88411682 0x2d020c0c5911036))) (q (q (w 0x13cc20484111416 0x6062c884e50302 0x23b4110813100a1 0x112427c84310162) (w 0x10542088df10f9a 0x26345a584a70952 0x15842ae84e5127e 0x35448e83730302)) (q (w 0xe43d6894b0b22 0x5744ca89991206 0x20b40ef89711192 0x37ca028c829140e) (w 0x1441f283df0812 0x24fc4c68829140e 0x6042b0855d09ca 0xe43d6894b06e6)))) (q (q (q (w 0x23240ae89951332 0x35479b81df12e2 0x1eb40ef89710b22 0x5744ca89990072) (w 0x189c01740519192 0x365406ac97b1306 0x252c028899d0dd2 0x23244c680390f5a)) (q (w 0x5744ca89991206 0x365406a894a8073 0x23244c681850dd2 0x5744ca89991206) (w 0x1d74096829c80a3 0x79c49588ab1be2 0x6042b188d903d2 0x25c449f898d1296))) (q (q (w 0x361456040d583be 0xd3c59888d90206 0x25c4088816b01c6 0x4b648188c903be) (w 0x3a40dc80b51d75 0x172c257835f0f66 0x15742b087a1107e 0x26a46518831136a)) (q (w 0x24ac13988ab025a 0x35404782810a82 0x1444ce859106e6 0x26340ae89950072) (w 0x77c4b884e5127e 0xe646489031332 0x73c49582d91155 0xdbc02f824f03a2))))) (q (q (q (q (w 0x22aa028c08f037a 0x76c01b892b0ffa 0x14446c810d03ba 0x150437b8d591c4a) (w 0x1460de808f0ca2 0x260c5eb84b9002d 0x193431f8647132a 0x240c4cc81df12e2)) (q (w 0x71401c40179296 0x25ea02fc1df12e2 0x18ac48e898308e6 0xbc4fe81050c52) (w 0x77c4b884e5131a 0x2d61c189031332 0x93c05a890b16e5 0x22448188f305b2))) (q (q (w 0x252c0de81cf1156 0x25c44cc890300a2 0x1464ca84ef03be 0x232402881d11255) (w 0xe2028c1df12e2 0x2d60ef897103a2 0x242c0e784311155 0x24ac3a382db16e6)) (q (w 0x25c44798051016a 0x240c46482ed03be 0x236401c81bd1332 0x188c1b9403980be) (w 0x281c06d40398072 0x5c4bd894b1006 0x240c4cc86470ca2 0x15843f58064802f)))) (q (q (q (w 0x2cb43c4858f06aa 0x48c4e28e09137e 0x3d40f184eb09ca 0x17e0ef8eac80a3) (w 0x80a032cf6b12f5 0x240c4c6802f020a 0x17c59540b59332 0x2d44ce86e5123a)) (q (w 0x240c4cc81df12e2 0x273205ac03901ea 0x13e42f9897d0b26 0x1e0452a8a07136a) (w 0x29f4088888f0f06 0x144312891d1306 0x2d4495802f03c6 0x24fc4c6899500ca))) (q (q (w 0x240c0ef897109ca 0x260a028c03901ea 0xa22032c1551b2a 0x78c032899d0b22) (w 0x77c4b8898d005e 0x14401c89031332 0x52c0338a78805f 0x2ee40de8e9d0d02)) (q (w 0x1e2c42f8adf078a 0x158c418882d11b2 0x25c44798b611352 0x88408e897b020a) (w 0x260c37482ed03a6 0x1bf42a282db0efe 0x3d400b80510e8e 0x2664481802f1256)))))) (q (q (q (q (q (w 0x51c277850303be 0x22aa032c05f0072 0x2ba40f082211d86 0xb8c091805f1c12) (w 0x1bf42a28065123a 0x144017892b0e8e 0xe40a380f5002e 0x25c427284ef0a06)) (q (w 0x5e481899903be 0x151a017c999147a 0x13f427b84e709d2 0x4e429780788073) (w 0x14ac09a8bba80a3 0x394423183b480bf 0x2a6a032c3c109fa 0x1664569407983e6))) (q (q (w 0x1d7a05ac35f03a2 0x22c71840d58256 0x2c1a045c51707f2 0x33ea06dc4a907c2) (w 0x46477141058276 0x2c0433f815302a2 0x22a086cbc90892 0x253c086408b8a5e)) (q (w 0x63a086ca710962 0xa5c306411d8206 0x72c08641238522 0x4b61ab86b0821b) (w 0x3192098c11f1ec1 0x11b4057415588a2 0x96c16488f5019e 0xcc450c82f6815f)))) (q (q (q (w 0x28ea0aec0f905c6 0x21ec65b4181867e 0x63e28f839e830b 0x1c0417483630ef9) (w 0x77e2b1895c83a7 0x2f620f0c73f14e5 0x2e2435d42038b6a 0x2dfc5064273882e)) (q (w 0xa2609c88fe8503 0x2652000c001005d 0xbc4ae429d8dce 0x16cc0aa402f92ce) (w 0xba616c82508593 0x28ba19fc6e71295 0xaa4120434f8e8e 0xd8e2cc8bd28553))) (q (q (w 0x192c647852d005d 0xcfc1a7833f0dce 0xdbe373802e869f 0x288214ec34f0539) (w 0x3da1a7c5b31506 0xa64216437387ee 0xa6618383050636 0x14621c2c29d1325)) (q (w 0x36a45b5439f8b66 0x14473e8b8f08de 0x11ba1e2c13b0a5e 0x316a09fc13f027a) (w 0x336a1e5c63907ee 0x3a241d3848d1862 0xe9a1efc5691746 0xad463542cb8596))))) (q (q (q (q (w 0xf9619589ae87c7 0x60a1f7c02b12e1 0x126c2178d630046 0x61c50986190efe) (w 0x1aaa011c2350c7e 0x8c24d8a030e36 0x18fc1888a130c32 0x1c6c37e4023846a)) (q (w 0x126c28586ab0a22 0xc44509861914fa 0x38f21fac2350c7e 0x8c1fa4409967a) (w 0x30fc27f4023923a 0x8e373802287eb 0x55a206c4d30bd5 0x54c49887830ab6))) (q (q (w 0x1046373802a82af 0x2aca011c02316ad 0x316a214c59913f2 0x1f94696442d894e) (w 0x10de37383ee8863 0x24720e4c1c90d81 0x6440c1445d8dce 0x29f41fb842f05a2)) (q (w 0x207430e81090802 0x1bb437482350dfa 0x2d5c011863708ba 0x1a6c1fe861a8213) (w 0x1b146df83b88307 0x18dc20c8a130476 0x244408484370046 0x259c481823508ba)))) (q (q (q (w 0x42439c845d11e6 0x1bac01741918046 0x1ce40c885030803 0x432011c0230212) (w 0x1b9c4954109908e 0x10be37384008323 0x22ea22ec3571a1d 0xcbc150446d8dd6)) (q (w 0x1c543e88d388543 0x145428d85870222 0x4ac001447386b2 0x1dbc69c82f505f2) (w 0xe1718ced0fae 0x6f40f3887111b5 0x85401b82e102de 0x36fc12682b50412))) (q (q (w 0x143c09a846f0106 0x3ccc38c85150a32 0xe0c5888d95190e 0x1bf4373802305c6) (w 0xb8631f8e190a62 0x19846b186151021 0x1236015874e8913 0x18fc37e86e70706)) (q (w 0x10641f744b38e16 0x16e226cc63f0dce 0xbe443880e302fa 0x1c5444e876f05ea) (w 0xee409a85190b0e 0x18541248dbf0412 0x136434086c508e6 0x1c2c1ac84b30e8a))))))) (q (q (q (q (q (q (w 0x1b9c70c849f05c2 0xb8c56285310dfa 0x18fc01186ed1476 0x24aa170c187085e) (w 0x2b1429886e70fc2 0x106a17ac2e1085e 0xbd44f283b98912 0x1ba437e86ed0832)) (q (w 0x2b14298849f05c2 0x1462170c42f0c7e 0xb841f742f5826a 0x4e423742e18dce) (w 0x2d5a17ac2f50a32 0x74421442e185c2 0x6862c081a08853 0x10fa040c08118b5))) (q (q (w 0x173a02bc3fb00ae 0x10321fdc0150022 0xa41fd440d83de 0xa60f7840d1702) (w 0x3502239c4d3128d 0x12a46a044898d12 0x24942948922893f 0x1a8c2da871e8967)) (q (w 0x139629a894a89b3 0x13ae017852d1295 0x171a276c7ed1c79 0x139427544f39422) (w 0x1f0c4dc8d0c89cb 0x2d0c3e28dba89d7 0x262c40f44f580da 0x14261df83b48a0b)))) (q (q (q (w 0x142e25486931a81 0x13d2286c20f0a09 0xcac57244f581e2 0x14667328ad88a1f) (w 0x317229acb1b1621 0x14de31e88af0d86 0x15e00283db00ad 0x23437e853709c5)) (q (w 0x8f44578c5d092a 0xbfc37486eb00ae 0xdba11ec63d0046 0x8f462a8007004e) (w 0xb840a3802305fe 0x18f437486eb00ae 0x1c1fb802e800f 0x2c42003c6e70dd6))) (q (q (w 0x243c37e83590e32 0x344c110811100ce 0x220c50e83f70a2a 0x8c375841906de) (w 0x24ac0f180070c7a 0x9e17086e707de 0xbfc0138d230801 0xee2013c6e70046)) (q (w 0x2d5c79584190e62 0xfbc013829d0d5e 0x101c3738a3d05da 0x1c22586e90c7a) (w 0x1b9c27286e70056 0x18fc1744007880e 0x19c03789031156 0x1b9c003894b05c2))))) (q (q (q (q (w 0xb843c78022804f 0xae373892b147a 0x14146178209004d 0x12e4315811b0396) (w 0x3d41718d95132a 0x8c51e80071296 0xac29a86e705c2 0x1c011897b17ae)) (q (w 0x28f417086e712ba 0x1eba003c6e90dd6 0x10da011c0f50f06 0x3b3c6a54007800e) (w 0x1f944cf40278a2a 0x17a40f585848057 0x15e228844b0bc2 0x8f6171835915c9))) (q (q (w 0xb865018b1b13bd 0x7b45b289c314a1 0x22ac46c889905b2 0x113c694856310be) (w 0x1a0c4c6893f122e 0x8845e042e98396 0x20fc4e985fb14a2 0x18946bf8c3905d2)) (q (w 0x260c48e80170bda 0x61c14e870b000e 0x280c17089df0e7a 0x1cf44ae8a3d0322) (w 0x1ba44bd81911406 0x5e0c88a030e7a 0xb86501873d12f5 0xba61e2813b0739)))) (q (q (q (w 0x1d2412783a30da1 0x1c3c1b58df70442 0x23c1748c39123a 0x260c01788c913ba) (w 0x1c2c328800705c2 0x280c39e829d0dd2 0x280c4ef80170322 0x1bf43748656802f)) (q (w 0x15ec206402f800e 0x22744318e6e85c3 0xdbe5b7871685d3 0xe765f085af18c9) (w 0x2ce21d1c7d7159d 0xee61128687187a 0xf6e1e4820f1a09 0x31a2200c6830981))) (q (q (w 0xf84247440d8db6 0x15fc29083b68833 0x113e09d8a4c876f 0x187a247cb571201) (w 0x209c1d444e38c72 0x170404043a9875a 0x199c7a285f88a6b 0x14ee26881e08a6f)) (q (w 0x14fe3508d330e41 0x4363c188410219 0x108e22885b30845 0x23ea2a0c4b91609) (w 0x2fbc35d4543940e 0x1d0418b45458d16 0x12462488198862f 0xd2a085c2ed0215)))))) (q (q (q (q (q (w 0xbb410f434b85da 0x157e1768bce843f 0x385a2b4c2ed1b99 0xbb445e456b85da) (w 0xd2617683488adf 0x36ea176c2ed1219 0x25f22c0c3c914ee 0x8400f84f90dc6)) (q (w 0x256c00389528b1f 0x164e29584228b23 0x123a2cec2e319fd 0x1a0c193427184e2) (w 0x40c75c43278bda 0x16e63f683f48b4b 0xe7639485270739 0x552261c4c30ba5))) (q (q (w 0x17a467184c30b82 0x8b438441558b5e 0x1c2c477899913fa 0x1bc44cc45cf8706) (w 0x1766234887c8ba7 0x2f822eec1070d95 0x1bac2e945df8a42 0xe161c289268be7)) (q (w 0x17e62b685790ec5 0x1c7a30fc3f918a9 0x10cc28a46378b66 0xdac6fb4425884a) (w 0x29c1cd44338b32 0x19ec43e809109a6 0x12ac0b68d07017a 0x96c47781f70a56)))) (q (q (q (w 0xe6e09d8e9504be 0x235c31ec1c51955 0xd340b480e31bce 0xe6c4b785990626) (w 0x18fe09d8a4d1336 0x18f62cc80f90c79 0x96c05e85d91689 0x124c2508b448bb3)) (q (w 0x6a42ec83fd0a3a 0x584048817d0146 0x592249c93d0276 0x235c1a084931bce) (w 0xd34526899b0c7a 0x18fc1cd896f0626 0x3a5412d8911047e 0xfaa11fc13b127a))) (q (q (w 0x5944e98de7135a 0xb4c6b98091107e 0x3a5412f823f16e2 0x25bc2cc8313069a) (w 0x29344cd84070736 0x1d044cc40918276 0x35043418993047f 0x22445484bb039e)) (q (w 0x235c77e8de702ca 0x24453e89810c7a 0x1664189834d11de 0x266c203839b12de) (w 0x235a048c13b149a 0x2440de81e9195a 0xd341cd896f0b32 0x101c52683131336))))) (q (q (q (q (w 0x360448040918276 0x38b448040918122 0xd06352899885a7 0xdb41de89d31cc1) (w 0xb7c41f84e706ca 0x12e42e58c6117a6 0x16644cc8b991326 0x3a5413483411336)) (q (w 0x235c07c81c50ac6 0x2e3c295896f05a6 0x24409d88ef1276 0x281c67087368123) (w 0x16642e289991082 0xb4e2b180f9037a 0x235c1698a4d1335 0x7cc45484bb03d2))) (q (q (w 0x4ec04881f712de 0x146c2e8851c8123 0x2954503888c85a7 0x246c04889648683) (w 0x2b3a048c9890002 0x6be1718307035e 0x16bc0cc846909b9 0x2ddc14185ea8333)) (q (w 0xd963a083a8860f 0xe3469c831b066d 0xc6e1ac87ed0fae 0x259a165c7350595) (w 0x217c73843378156 0x1a0c3e987110737 0x14221d4c35915b2 0x2c2457980db07ce)))) (q (q (q (w 0x214c75f40db8782 0x170c4f48bde87d7 0x1c8413f86ce8927 0x13765038ce08943) (w 0x394a1cdc39b0fa5 0x3044644509876a 0x176609f83128183 0x1d822f5c5a91a95)) (q (w 0x12ec0f2463d808a 0x546444815083cb 0x28b231fc59917d1 0x286c02146478222) (w 0x198625c8d408caf 0x198233dc4c30bc1 0x3d43d7466183c6 0x1a9629485ea8d43))) (q (q (w 0x1a92355cabd1a75 0xe2352c00708a2 0x4f428e403f807e 0xda41118ace827b) (w 0x1b063c581088d7f 0xe2361c34d17ed 0x11640a1403984c6 0x14fc568414389fa)) (q (w 0x13343398a5908b3 0x6ee25c81ba899b 0x1ddc73481e500e1 0x3ac13187571602) (w 0x31bc1c386ba83cb 0x281c0328935090e 0xe1e31584b9082e 0x2eac1c380f503c9)))))))) (q (q (q (q (q (q (q (w 0xe1e3328a070c56 0x8140a08f4f0e11 0xe1a332c57d0e52 0x18ac25c8417008a) (w 0x160607d8580870f 0x158420b804503c9 0x79625c8bab1226 0xae2ce8a550055)) (q (w 0x16bc39482790cf5 0x15e452b42798a4e 0x15e435183fa8b3b 0xe7613c8205073a) (w 0x1154008800b02fd 0x16bc34f81e1002a 0x149c05f84d70026 0x10444cd40118e86))) (q (q (w 0x149c05f8011073a 0x231a008c0ab0e86 0x56055800d0822 0x132c1fb8ea3091d) (w 0x19520bfc52708e2 0x1b241d341e18dce 0x5243c087071372 0x290c469851b0222)) (q (w 0x10ec03381e1048a 0x11c42f980150cd2 0x20bc0f881bd0996 0x5fc33987430a4e) (w 0x30f45f241e18cee 0x26041b58bed0c4a 0x104452182e312f2 0xe1433b80150022)))) (q (q (q (w 0x5fc1c184070ce6 0x2fc007417f83c2 0xe9a007c7430a4e 0x24c00741e18702) (w 0x5fe008870b02fe 0x60446984eb19cd 0x3c2bc87090652 0x17cc0bf8d010126)) (q (w 0x54008870b0e86 0x3c2088242801f 0xb0c247400f8de2 0x5fe00680aa8023) (w 0x235c454857d0355 0x28dc0de81bf038e 0x3bbc1df89928303 0x13e4098855b076a))) (q (q (w 0x213c3c4858109fa 0x1f3c3ea8a55140e 0xf0407a898908f6 0xd345f689bd037a) (w 0x46c0c0899b0e46 0x256c4a485ad01ea 0xb8c00787430486 0x1b9c39b80150de2)) (q (w 0x3c2088948802b 0x60637389488263 0x6ae43e80071025 0x3d740878e0f11ad) (w 0x231c4c08c3b1336 0x16a4352831711de 0x189c2c881ab0ada 0x4c4378800d0e86))))) (q (q (q (q (w 0xb6c335800f002a 0x6ae39b848f0c46 0x4c40d586e70da9 0x16a443e41318156) (w 0x22a46d985010357 0x28dc0df81c711ae 0x34463895b002a 0x26ac39141f18156)) (q (w 0x266a121c7430b5e 0xa0c18b824303e2 0x1bc405588ef002a 0x28dc4cd40ab8dce) (w 0x1b9c0de81f192b6 0x1d0c2bc821d0486 0xf044bc4245830e 0x256c08d86ef04ae))) (q (q (w 0x1a944a489931152 0x3c0fc824507f6 0x3e0558131002a 0x90c2e7822d172d) (w 0x2ac0c3874311ce 0x1bc400a8283001e 0x11dc1d9867c802b 0xeac03383810dde)) (q (w 0xb646808345029e 0x1f5445488d70f12 0x34340e381bf091e 0x46c00a899b03e2) (w 0x1d0c17f895b01ea 0x1b9c378800f0156 0x1bc401e80950f7e 0x264a007ca4302fe)))) (q (q (q (w 0xfac41040158dce 0xf667083c10c4e 0x2563118e19091d 0x72c08d836b1379) (w 0x114422684e08157 0x274c73889c68263 0x123a0a7c68310b2 0x8846fb417f842e)) (q (w 0x71e322848e837f 0x123a0f8c52710d1 0x16bc29e41f9846a 0x2b631380ac842f) (w 0x108420b801d0c79 0x77e0ef88d8803b 0x76e25f81db0b99 0x123a044c089091d))) (q (q (w 0x11442c1422d9e86 0x103463042358896 0x91607a8a5a8487 0x123a12bc63b091d) (w 0xcc409442c38c9e 0xe7642a843a870b 0x123a128c251091d 0x8dc247407780ee)) (q (w 0x11c4235843a846f 0x4d409c893c8757 0x91e123848e8767 0x2fd2118c231091d) (w 0x70445343bf8406 0x123a0e0c8a111aa 0x5c24743eb902a 0x4d41518e24802f)))))) (q (q (q (q (q (w 0x32ec5c7846e8547 0x14c4003813b026e 0x1c09a8cba881b 0x4e470244558a62) (w 0x13ae374897688e3 0x252a29eccef08dd 0x11c429e4017802e 0x10040e2848f11b2)) (q (w 0x12e422a840d123a 0x1c4c18531080e 0x419b86e707de 0x14c42778383002e) (w 0x5e00083370dce 0x77c61c80f90485 0x5c0de81e911b2 0x3c1c277870b0d06))) (q (q (w 0x1b9c1f780071306 0x33842c389f4802f 0x123c328894b004e 0x77c45580f9097e) (w 0x6f40f481f311b2 0xfbc27780071e0e 0x25ec1c1892d0dfa 0x14c400b899d0dd2)) (q (w 0x14f600083370dce 0xeb40b782a91ae1 0x11c421e8f3508de 0x1abc0c3840d005e) (w 0x24b437e853d0546 0x1b9c00b899d0706 0x1c00083370a62 0xa8e407848e805f)))) (q (q (q (w 0xe0c00b892d005e 0x265200bc001066e 0x14c4373801707d6 0x1b9c4428001066e) (w 0x5e328848e8003 0x123a017c0010ba5 0xb0c21f424d849a 0x10366d4846e866f)) (q (w 0x124216ac2d50519 0x18a44c0443d8a56 0x8ce119848e88e3 0x75646b81d5118d) (w 0x1292248c2330629 0x1cfc2ce44a58d36 0x16cc2da83fa8a7b 0x29045348c7a8b07))) (q (q (w 0x16460e8832f1c72 0x34ba0d0c44d0341 0x92c247459d8e66 0x173e326848e8497) (w 0x47231dc3c10575 0x15ec239411d83ce 0x15ee2da881888e7 0x55203ec07d0b49)) (q (w 0x14ac0cc41558a4e 0xb2e1bb82ca8333 0x84a1bbc1ed0cd9 0xabc05742138be6) (w 0xabe07d83da815f 0x1921edc7270941 0x78c20440658cb2 0x3ce079858e8813))))) (q (q (q (q (w 0x2f12193c625064d 0x123a250c2ff1516 0xb3c24742cd859a 0xb46168848e859f) (w 0x123a10ac215091d 0xb6c24742d985b2 0x163e31a848e85b7 0x123a2d2c649091d)) (q (w 0xb7424746358c82 0xb1e163848e85bb 0x123a046c08d091d 0x20c247408f811e) (w 0x1fe03f848e8107 0x123a03ac075091d 0x864247422f845e 0x21e043848e8433))) (q (q (w 0x123a124c249091d 0x123e16d824f849e 0x187231ec1130cfd 0x23c21f464183f2) (w 0x23c19b46458a5e 0x192674e8936866f 0x1082190c3210695 0x214c03380ad1a12)) (q (w 0x7e4187434b84a2 0x19361178b648843 0x2802327c5cf0df9 0x95c1254651913a) (w 0x2444237465583f2 0x1962016c02d0cb3 0x1b8c19d46598106 0xc4410a8e9c8677)))) (q (q (q (w 0x8cc2374311849a 0x39c132875e8467 0xd5458f859a81cf 0xbcc371879484cb) (w 0x7e00f80210036 0x3212010c29d0321 0x166e17187df14ba 0x36d2334c5991a15)) (q (w 0x19b62e685cb0b2a 0xb1e16882c704cd 0x27c03e81a107ad 0xf5e0f383b3026a) (w 0xa0644d88610501 0x23bc4a4894511c5 0x19de228844b0a06 0x266c2a482030115))) (q (q (w 0x32fc4cc88a90222 0x1f5c4e986b1060a 0x23bc43f88770fda 0xbe233dc35705c6) (w 0x92c3da820904c6 0xaf419582210452 0xe3463a8b5f056a 0x1fb43eb876f1a3e)) (q (w 0x1a6e1ab82e303a2 0xecc10c83d500f9 0x266c2a482030116 0x1a6c44e8cbf1332) (w 0x2624477808f0b4a 0x180c722407d9276 0x109c35886b90fc6 0x1f445484bf057e))))))) (q (q (q (q (q (q (w 0x32ca03ec3570cf6 0x4ec0b58de707f2 0x22c2045c08f0a5e 0xb0c2204427895a) (w 0x16b40d54549811e 0x4640898c028357 0x256c2c08bc7111e 0x281c4238ab30de2)) (q (w 0x1fb43c587a10ede 0x262444e88951136 0xcac4cc835f1276 0x180e44080e9065e) (w 0x2cfc2e58c090905 0x1f1a241c1b914e2 0x12b4765467b8e4e 0x1e043cd85cb0906))) (q (q (w 0x5343c5884b14e2 0x7e45d144838396 0x34402980cc8d47 0x8bc051864880a7) (w 0x33616c824701a2 0x11ba324c2190491 0x2e3c09b86a581fa 0x4ec0f481379936)) (q (w 0x1b261978e5e8d8b 0x1a92365c08902d9 0x4ec0b681691aae 0x41e35481068d9f) (w 0x41c6408571069d 0xd5c030434f8bbe 0x146c5b6840280c3 0x15c668380070276)))) (q (q (q (w 0x1622327c72d0c9d 0x1abc59b8ba317c2 0x101c003829d0e62 0x1aa626a80ca8b13) (w 0x30ca368c4e918ed 0x2efc1bd85870442 0xdee341885913a6 0x9341668311043d)) (q (w 0xc4631a81f9049e 0x274c5288c1904f9 0x18e24c806284fb 0x126611082b5049d) (w 0xf7462a803b087d 0x93c12882210c1e 0x10fe3a786fc8077 0x196202ac05500b1))) (q (q (w 0x216c126405983f2 0xb44128424d84a2 0x95c12746e18b9e 0x4cc52646e583f2) (w 0x1bb62c7861c8267 0xf7a379c2db1521 0x43c1be43df86ea 0x333237ac5b30ae6)) (q (w 0x17b40568ebf04c2 0x4ec20185f484c3 0x91a201c5b3119e 0xf0c10045f58412) (w 0x1bde08d89be8403 0x782165c55f0595 0x18c70641e18686 0x58c32c846f1646))))) (q (q (q (q (w 0x3c72031c0770106 0x370a0b1c2570462 0x15b41fd455f8586 0x16b4451456d8af2) (w 0xff429585148af3 0x11ac6aa46598b5a 0x2fc2f0800b06fa 0x14ac00682f5020a)) (q (w 0x16bc26c856d0282 0x9e42fc80f68017 0x23c461340f7830e 0x1614201824c88d7) (w 0x28846a68c1107a2 0xb0c2a4808f07f2 0x7ac02f84d70a4e 0x9360fb83ae80bf))) (q (q (w 0x66421e859307f5 0x63c2ba83fa8333 0x26720c7c51f16ee 0x20c23743f9946e) (w 0x16c063440380ee 0x9441278285092e 0x8ca063c089059e 0x311a119c315042a)) (q (w 0x1d7c20243158b0e 0x112226cc6fb087b 0x13c40f2429f853e 0x3ac278801c83cb) (w 0x10663428418803b 0x982136c26d04ed 0x12542f342619756 0x1ca447382050afa)))) (q (q (q (w 0x2e41fd42058b5e 0x14e02980cf014a 0x14c26984c907f5 0x2e629d83fa80a7) (w 0x151a13bc5af0209 0xd141534495997a 0xe3e1ba872b071e 0x8ce5e2823304a1)) (q (w 0x2a9a264c7f307bd 0x14423744d383d2 0xfea028cb831c4a 0x1c9c34f86f5099a) (w 0x3aec2c0875e899b 0x16162568c7a8aeb 0x22240398c1b0f69 0x1ce0798bc90232))) (q (q (w 0xfec2d9857308d5 0x1c9c34f867b0242 0xf9467680728243 0x15b2039c0f504d6) (w 0x15c02f446b8d3e 0x11ac29384d70bd2 0x15e2d7873319f2 0x374202fcbb50815)) (q (w 0x19c128446b878e 0x72c464456d856a 0x164e16c8f2c8ae7 0x2342c9864d049d) (w 0x1cac02f45e185b2 0x27844bd405f86ea 0x94421285fe8bd3 0x16cc616817f0ce2)))))) (q (q (q (q (q (w 0xb6c6a385ab07f6 0x114a0bfc7350586 0x4ec11944258236 0x92a099c08f0266) (w 0xffc159423380b6 0xace02d86190c3a 0x2a229c1f91c45 0xf54206400b8e52)) (q (w 0x8dc1fb86350c8a 0x119c1fd431d863a 0x23c2978c810af6 0xe92206c3f70c6a) (w 0x37c1fd43a583d2 0x241434c87350c6e 0xb6c39a869904ae 0x1ad415a88ea8af7))) (q (q (w 0xacc5a945ab8d6e 0x12c44a787b28567 0x65c05c44b194e2 0x2e62d787330cbe) (w 0x65e1a884b10f71 0x395a07fc0ff1441 0x1fc23745b380de 0x44c26c45f980ea)) (q (w 0x21407f851a89b3 0x216290813b011e 0x3a7207fc1c70cdd 0x3342c980d1050a) (w 0x35c0bc40cd85b2 0x2c406bc1b9036e 0x6de3a086f282f3 0x2f320dcc13b02c9)))) (q (q (q (w 0x1a545204285845e 0x10e417c461d96de 0x4ec3df42f785ee 0x62422684348873) (w 0x38bc068849701fa 0x22406381a9034a 0xafc45481e70146 0x172a063c25f056a)) (q (w 0x200c4208b0b062a 0x4ec2b841898972 0xe1c35e41a58a62 0x2ad443d88471226) (w 0x1f9c3f487eb0b02 0xe441e08a55140e 0x231c06389790312 0x2f141a386e70dde))) (q (q (w 0x33b425c85bb0872 0xc4c1a6818703a2 0xb9428740c78872 0x312c31e84828313) (w 0xae414f87b50b2e 0x78c25c85610aba 0x21ec0fc82728353 0x1f9c3f48981156a)) (q (w 0x6a415b8e3d0a66 0x9a437789790782 0x12e42b0855d178a 0x24ec07a81e30312) (w 0xaf40d4425f830e 0x24ec12f81110812 0x1b9c07a81e30312 0x1fac3c2810884bf))))) (q (q (q (q (w 0x1b240d441098fce 0x65a0d4c1090722 0x78c07a810904d6 0x212c3c18a5506b6) (w 0x78c4478ced0f16 0x97c1a68b51032f 0x31e00a855b018e 0x3d40f181890351)) (q (w 0xb1406380128353 0x9a437d4013910e 0x17640888019178a 0x61c0d4834d032e) (w 0x31c0d288c8818f 0x267449f8995123a 0x4e44380131332 0x31e2ca86890cc1))) (q (q (w 0xa020cbc5950911 0x16541f0866d108e 0x12e415e829f0f76 0x1c342dc838a834b) (w 0xd4c25c8683034a 0x2ad468d41a586ba 0x65c1958843053e 0x3a421481d10b96)) (q (w 0x157425c859906be 0xbfc00988870ac2 0x103c091425f880e 0x29043c5885d02a6) (w 0x1c54254889d112e 0xcbc5b78d411452 0x48e0f181890252 0x2174520857709d5)))) (q (q (q (w 0x227444b84a90fda 0xcac5b788e11a82 0xd7c07481d1065e 0x264c003897f0b32) (w 0x15842ae825f1272 0x101c17f8013110e 0x281c039888e84bf 0x21043f6878b0ede)) (q (w 0x3d42e58c4b1096 0x3cc0a9427383c6 0x222452a8a070f0a 0x101420487e50fce) (w 0x6243d98b01053e 0x9ca172c0f503c6 0xb9418ac597095a 0xd1e373893b110e))) (q (q (w 0xde4145820b05f5 0x1f9408c888914aa 0x290471c83930e76 0x29a43d98b01053e) (w 0x82e0f180f5095a 0x36d414f8e390e75 0x82c13985970366 0xd1c1a8835b0367)) (q (w 0x15842ae80f503c6 0x97c373893b110e 0x604373808b118e 0x12b414f418184be) (w 0x1fa212fcd411452 0x16f41fa829f1932 0xa8412f428b8b2a 0x231a150c1890252))))))))) (q (q (q (q (q (q (q (q (w 0x13a1a3c6e70116 0x60400a43539bae 0x1b9c4c481a88303 0x101c009835719da) (w 0x2ad442381e48353 0x1f943f387eb140e 0x1e840bc41e581f6 0x224425879116a6)) (q (w 0x16443dc847b0b2e 0xafc15c829f1152 0x26240c585bb056a 0xfc20bcc32f03a2) (w 0x211c258858510e6 0x1f8c3f585331372 0xcbc0bc8d1f056e 0xb8c203818915ca))) (q (q (w 0x5e21c3c1d11312 0x7941c8838d0656 0x15842ae81d1070e 0x4c37388c71312) (w 0xd5c0d48ced080e 0xada0bcc4070026 0x221c48c829f0d06 0x1a2c15b41a999da)) (q (w 0x6a215bc29f1482 0xadc3d8891b000e 0x78c67680c70312 0x246c0038918818f) (w 0x78c0638359034a 0x3502063cced01ea 0x2464341859903a2 0x1ec415b41a5800e)))) (q (q (q (w 0x1ecc27f81e50312 0x12e42b0855d032e 0x69448d41a983a2 0x31c25c8ced0352) (w 0x221c1af855d0ac2 0x31e00a818102f2 0x250c52a8a0701e5 0x101420482650fca)) (q (w 0x1ecc580829f1482 0x6242b0855d1b6a 0x78c6f5832f01ea 0x69618a817985c6) (w 0x1ffa0d4c78f0589 0x4944bc87b504c6 0xc142d2832b0452 0x1a6c202838d16be))) (q (q (w 0xae43f687d70ede 0x16141c5884b057a 0xb8c25686850b2e 0x7961ab81d11312) (w 0x8a471c826315c9 0x1f8c4dc8b5f18ea 0x36d43d98b01080a 0x74417185610aba)) (q (w 0x26040f2826586ae 0x2524463808f081a 0x6a4373899b1312 0x31c0c08ced058a) (w 0x62414582a0818f 0x1d9a0d4c5610aba 0x16542ed41e5804a 0x1ec40c482a10352))))) (q (q (q (q (w 0x6a61ac85610aba 0x1664074832b04bd 0x12c549425f9312 0x36d471c87611a1e) (w 0x3ec12f868b0d12 0x15842ae81a901d6 0x7441ac82e31312 0x33b406386e71236)) (q (w 0x12bc3b2404b8302 0x16546a0830b1452 0x12c00a40c786b2 0x1fb43b7826a802b) (w 0x6062ca850a8097 0xe8a0d4c3c90a19 0x1c54514889d0522 0x97e1ac85950d26))) (q (q (w 0x2ae43eb80410a31 0x2dbc243884b1396 0x30fc2548d410cda 0x62471c8ebb1482) (w 0xa2e11e832f06b2 0x31d4112839b1b1d 0x1d6a112c2e316de 0xb1649d82b7824a)) (q (w 0x1040268d150fa5 0xf04162804d8d7e 0x1f3a0d4c2e30352 0xf040d483050fea) (w 0x1cdc1ac82e30d5e 0x97c3d98b0110da 0x1b9c49d89890516 0x6a62ae8561002a)))) (q (q (q (w 0xc254884b0cd9 0xcac1978e391482 0x742de8bf08007 0x1f5c1848807113a) (w 0x1afc111804d0fa6 0xc12f8db511da 0x3ac27880e905e2 0x1b9c49d89890352)) (q (w 0x761ac855d0ac2 0x315a026cb6f018d 0x260461a8a1d094e 0x3aec5208c3f009a) (w 0xb8c49d89890d5e 0x31e197808f06b2 0xd40d385570a29 0xcdc62a8697186e))) (q (q (w 0xb0c1fb831d186a 0x8944c04035811e 0xcbc1958035018e 0x25144a480e90652) (w 0x2c6c46381d1003a 0x1b9c49d84ef0a06 0x156c2ae8561002a 0x7441ab87bc803b)) (q (w 0xcf429f837d094e 0x19cc52c832915a2 0x1c9c34f86f510fa 0xe0c48d801d1336) (w 0x760c380150dce 0xeec10481c71211 0x395449a82fd12f2 0x1f9401aca5501ea)))))) (q (q (q (q (q (w 0xb0427640c7871a 0x312c2e5806f1096 0x1dcc61f84a90f82 0x31c1978ebb1482) (w 0x2624357835f0312 0x226a0d3c0f51276 0x386c38a889d0d82 0x166409181090722)) (q (w 0x69c1ae80f50d5e 0x21cc00e81211336 0x1b9c4c4893b0f66 0x61c2ae8561002a) (w 0x266c0d3835d0302 0x1b9c4a4801d0242 0x61c2ae8561002a 0x2dbc22989808247))) (q (q (w 0x290461f84a91a82 0x2624074832f1d76 0x35a0c0c1891276 0x28a444e82950f42) (w 0x35e12986910c3a 0x36d40d4c7930b32 0x24ec4c4818b0447 0x6040c484531302)) (q (w 0x74090899b06be 0x15742b080150dce 0x165424f4225830e 0xd7c0c08691044a) (w 0x114c4c081211336 0x158400a86e7003a 0x3a20c0c1870aba 0x4844cd89891c72)))) (q (q (q (w 0x1a3c6a04225830e 0x1872145c5950952 0x183442f88990b32 0xf9c12a82530d22) (w 0x6044768225044e 0x114c4c0828b1b6a 0x74090899b06be 0x54373893b1312)) (q (w 0x231c0c3855d0ac2 0x48e37389490246 0x24d417e855303c9 0xd7c4cd418194aa) (w 0x5437381e58242 0x2d22112c187003a 0x36d45208e390302 0x6060c485610aba))) (q (q (w 0x120425782c118d5 0xcbc3b987c104e6 0x1abc0c085950252 0x4844cd893b1312) (w 0x3d41128189080e 0x1b9c0e88123068e 0x89e0c3801d002a 0x31ac0fc868109c5)) (q (w 0x9cc06b81591302 0x62c6da87930b32 0x262435785610aba 0x101c090899b1276) (w 0xd1c07a81d10312 0x180c39b4253830e 0x94c2ca86930e2a 0xd1c112822704a7))))) (q (q (q (q (w 0x4844cd81d10246 0x61c00a86e7003a 0xf6c34e8980802b 0x19cc52c862715a2) (w 0x1a7c37a897910fa 0x61c31186ef0e4e 0x274c4d68e50803b 0x18b4420883f140e)) (q (w 0x30fc254804d0b96 0x38e475d8a4110ce 0x262411e8189065e 0x48e1ac82e31276) (w 0x3ac07482f10005 0xe49d89890246 0x48e2608e1b0851 0x188c251849d0c2d))) (q (q (w 0x33c051821f0466 0x2240f3855901a2 0x129c25d88a905ba 0x18b44c085ef0246) (w 0x188c0c5859901ae 0x219412a83590d5e 0x266c12f87b310e6 0x28e4c4893b1236)) (q (w 0x28a067c6270e6d 0x97c5688db50f26 0x15744638003051e 0x1abc49d89890ac2) (w 0x5400e899b03a2 0x61c48d855b0706 0x219427a862c8007 0x33c6da87b30ec2)))) (q (q (q (w 0x69c08a811f04be 0x266c1ac8003137e 0x157448d82e3003a 0x1abc49d89890ac2) (w 0xe1c1801503a2 0x26041458e3b01d1 0x69c463845306be 0x24ec4c485610aba)) (q (w 0xc090899b03a2 0xa2c11140a3830e 0x62c46384531302 0x24ec4c485610aba) (w 0x28c1ae825503a2 0x61c00181211336 0x227420a8aee819f 0x38cc14b88e11a82))) (q (q (w 0x33c07a85990212 0xd740e8893b1312 0x28c00181211336 0x18ba001c187002a) (w 0x38e45208867009a 0x24ec4c485610aba 0xcac19782e30d5e 0x1664185404d81d2)) (q (w 0x97c3d988650c5e 0x1334171899b009a 0x26242b0855d1236 0x540e886af1276) (w 0x61c00189490706 0x12bc1978764809b 0x1a3c6a081291452 0x28e0c481810b2a))))))) (q (q (q (q (q (q (w 0x33e0c381e50099 0x18bc0948e3910cd 0x33c0c080a30b2a 0x744357893b1312) (w 0x3d4090899b002a 0xc4a4804d068e 0xd7412940cf830e 0x4841a3899b019e)) (q (w 0x7440018949009a 0x1b544a44003830e 0x1612026c003002a 0x231c047869b1096) (w 0x994256859704e6 0x101c49d89890c46 0xc4c98015009a 0x10340d288c6819f))) (q (q (w 0x24ec4c480cf1302 0x13420380031326 0x3d418a818081af 0x262406b891b068e) (w 0x101c00189931276 0x36ec4a140d7809a 0xb8c3c5876f111e 0xd440d9411f81ea)) (q (w 0xd1c07a85610aba 0x262406b83571236 0x101c00189931276 0x1a3435c40d7809a) (w 0x28d40bc85f1095a 0x295443d88c712f2 0x1f943f4840d0dde 0xd5406783911302)))) (q (q (q (w 0x13449d8989002a 0xc4c980d70572 0x1e8c0898752819f 0x3d449d833b02be) (w 0x26041fb86408247 0x3cc02081230c4a 0x2954503878502a6 0xe4420487e50fce)) (q (w 0xd1c07a84070c46 0xae4067891b06b6 0xc4c9801501ae 0x29a40cb4015809a) (w 0x15842ae8e391482 0x33e195832f06b2 0x28a43f485bd1a7d 0x33c15c868b0722))) (q (q (w 0x3a419487090cc6 0x24ec4c4855b06b2 0x2b4453786b8819f 0x1fa4147868b10f6) (w 0x16f41fa8181053e 0x156c15081890b2a 0xd7c0c385610aba 0x33c48d834701ea)) (q (w 0xe0c00a899b0ea2 0x264c49d89890b76 0x74402684070006 0x44c3af40038dce) (w 0x562028047036a 0x172a001c003147d 0x266a023c4b90a82 0x158c51f404d9102))))) (q (q (q (q (w 0x1b9c00180cf91ae 0x35e08d845c8007 0xd3c2ee8a9510f9 0x61c29083cd17c2) (w 0x48e001899881e7 0x4fc289808708cd 0x14b400b86fd0e3a 0x21642f4413f8b06)) (q (w 0xf84342883f0dd2 0x263449f82650b0a 0x74400389830c52 0x57c726801282bf) (w 0x1bac4ae81df03a2 0x26544a586290972 0xc09180071306 0x161476582e48027))) (q (q (w 0x1fac42583e504d6 0x1e0c3c4878b14aa 0x44446482ed029a 0x4fc37e871d119e) (w 0x26544c6893f123a 0x57e4ce852d002e 0x25742ae85610f1e 0x126435d41798dd6)) (q (w 0x1a14431887f1772 0x1894132869b095a 0x2324374808f12f6 0x263449f815f02f2) (w 0x15744ca80071306 0x5c375895d0ac2 0x57c385843e82bf 0x4c00b852d03a2)))) (q (q (q (w 0x48c00185bb0706 0x165c33f89628027 0x9d45f9886b0952 0x9ac27c80ad09d2) (w 0x43452a8a07109e 0x189c0f180f50212 0x19fc1f08b008213 0x200c5e48153082e)) (q (w 0x2f5c084410d8f06 0x263449f86e912f6 0x15744a580071306 0x1abc375895d0ac2) (w 0x4244d288c88213 0x4262e786af161e 0xa2c6da81a91481 0x3a41af832f0656))) (q (q (w 0x62c0e885610aba 0x42437581df12ba 0x260c4c6893f1296 0x1abc3044109800e) (w 0x57e084852d0b9e 0x17b423e885d0c1d 0x25ec0ac8291112e 0x2dbc3748c6b11c2)) (q (w 0x9cc197832b0146 0x24fc61c80e906be 0x15740f18407131a 0x260c38580f50ac2) (w 0x1bac4ae815f000e 0xea051c1090d5e 0x238444b885d07c6 0x3a4197832b16de)))))) (q (q (q (q (q (w 0x2c3c2ae85610bda 0x1bf4047895d12f6 0x28c46486eb0dd2 0x24fc4c181090a5a) (w 0x1c00986af0b9e 0x1332001c0030246 0x2a5a009c1870242 0xd4410540a383ce)) (q (w 0x42625682e506b6 0x1a82091c003086d 0x49c13e41598d56 0x1d7a093c3591372) (w 0x22741bc87d705d6 0xc2c52882290f86 0xd641d48127055e 0x57e31285ed05c6))) (q (q (w 0x1420bcc4631d0d 0x48c3cb4051811e 0x8a0c0c1231332 0x188c4bc89490c76) (w 0xb1c33580ff0abe 0x1344170833d1152 0x15e443e8a590ce6 0x8e0c3873f017e)) (q (w 0x6ac6a280491629 0x22a428081ef05ba 0x3fe46380f50d42 0xfec05d83fd0949) (w 0x2542808267021e 0x26040d5867502c6 0xca4313853d0e12 0x3fc3c180350576)))) (q (q (q (w 0x252437789790782 0x231c39f80230a4e 0x1e2c4a04095830e 0x2944514889d056a) (w 0x21f42f180a50b0e 0x7bc32185eb1e3e 0x1a0c31481591152 0x2ee4a480f50c02)) (q (w 0x51420d8c8d0471 0x52087c1f90b1e 0x209410787ed0f42 0xa6c1e08e510166) (w 0x139c2a8810f12f2 0x115c18087ef0ace 0x161c2d681ab0252 0x24ec4c4800312de))) (q (q (w 0xd7c4c9870b01ea 0x48c51b891b1292 0xf740888b16802b 0xfec2538aeb0956) (w 0x2ce0f784730bc6 0x43e3508b1319ad 0x22a40f786430165 0x25e414d83c1021e)) (q (w 0x2ec4c080150dde 0x12407a818b1292 0x60404a899306be 0x156c001896f118e) (w 0x7bc6a140b38246 0xad415f8c971152 0x16a40d58a290986 0x118c35c40bb8b0e))))) (q (q (q (q (w 0x169c43d8e8708b6 0x38cc51487e90a9e 0x2ec0f888a9057e 0x24ec4c4896f0ab6) (w 0x3032094c35f0316 0x1a0434189810c6a 0x231c02480b30252 0x25bc0c080951326)) (q (w 0x2ce091855b0006 0x2254384863b0b61 0x17440e480430652 0x260407a85870356) (w 0x4a6293894908e2 0x125c029809f08dd 0x21ec245405383de 0xd7c7198a290fd2))) (q (q (w 0x14e2fc8052828b 0xf740a9878b05d1 0x34e069813d0cfe 0x14c06880a507f5) (w 0x58e2fc81ef1e3e 0x21dc3c5822b029d 0x3a1c23186b510fe 0x34c0b1854d0376)) (q (w 0x1ed441b87a91066 0xaf415c82590ee6 0x62448d8145056a 0x4a4024835f146e) (w 0x11c434181591152 0x62c49d89891302 0x2544c988c701ea 0x149c4a4855b0302)))) (q (q (q (w 0x48c001896f0166 0x2cfc08882d281a7 0xff409e8053056a 0x7bc78f85e710fa) (w 0x324002810a80a7 0x29422585f90342 0x231c78f80531222 0x14e0f781f90092)) (q (w 0xcd43c588890299 0xfb43c6880b1006 0x1ed441b87f91066 0xaf415c82590ee6) (w 0x15d472a40c98376 0x4640898a55140e 0x51459f87e50d16 0xa6c1e080c91c66))) (q (q (w 0x140c2a686ef12f2 0x18044a4893b1312 0x3d41af81890316 0x149c06980491326) (w 0x25bc46380950166 0x48c0c0855b0006 0x1a8459d8e328193 0x32402988a9057e)) (q (w 0xd7c51b80151236 0x149c4a480d30092 0x156c04a89930166 0x13bc0c5800312de) (w 0x48c463818101ea 0x266200ac1231332 0x1e3c48d80538242 0xfb204ac187118e)))))))) (q (q (q (q (q (q (w 0x1fe441984a70c02 0x1d5c41a85e7040a 0x1b4034867f03de 0x43c0ab8bc91152) (w 0x18ec1e087831006 0x25244bc829b0e0e 0x9e433286ef0e52 0x3d40c5893b0a06)) (q (w 0x2544c985af118e 0x60400a899b0092 0x48c2ad800312de 0x560918999030e) (w 0xc1c2f284d10355 0x14ac4cc80958e7e 0xc4b7801503d6 0x1b2a059c1230ab6))) (q (q (w 0x2a41d981eb0a56 0x54001896f0356 0x3bb451240c98246 0x28a43f1868913a6) (w 0xafc367891b0722 0xd7c06488a9039a 0x6ac4cd84570152 0x24ec4c485870b5e)) (q (w 0x540f5852b0316 0x2cc4c9800312de 0x17bc10840c98246 0x1ed410487a507ae) (w 0xaf452a81d3157e 0x34e4628828f0f9e 0x1564088832915a2 0xbd400c8103023a)))) (q (q (q (w 0x34d471781711236 0x26244348f1f0112 0x1d3437885e31326 0x7ac2f283830e16) (w 0x4da069c1870a56 0x169c0bc410b8276 0x1a0c02186b90a9e 0x36405484e08087)) (q (w 0x184c021898105ea 0x21ec69c81110a2e 0x1f8c3f489b913a6 0x22a40e682bf0722) (w 0x24ec4c4835f01a6 0x129c05989930316 0x246c2ad80c90bc6 0x25bc29581eb0216))) (q (q (w 0x10e09180150006 0x10c4cd86331331 0x156c00a852b03d6 0x56001812312de) (w 0x266a021c37f0691 0xcc42c385af0392 0x2ce46b88c701da 0x14ec05f857907f5)) (q (w 0x2cc4cc80c98e7e 0x48c001896f002a 0xd421840b38ab6 0x31a01ac3311332) (w 0xd44cd8141069a 0x149c4ad89491332 0x75419880b30a3e 0x25bc00a88d7118e))))) (q (q (q (q (w 0xbba01ac1230006 0x1b747738a410aa6 0x256c2b28deb07ca 0x169c4e98a550de2) (w 0x7243f187e50a9e 0x24ec4c4835f1a5a 0x231c07681d50662 0xd44c9801511ae)) (q (w 0xd609189990246 0xd3439b8e551691 0x9e40a0895b1292 0x266c4cc83310de2) (w 0x156c46381d5006a 0x5446b800312de 0xad40ae40358246 0xaac48d86d30167))) (q (q (w 0x388c48d40d98626 0x1b3415a861502ba 0x146c06c82570dae 0x4ec1f440d98ce6) (w 0x28fc06c811d8222 0x14f41af856b0086 0x16b40d581bd0bae 0xe0c06480950e7e)) (q (w 0x10e385852b11ae 0xe12064c1f50d95 0x3661af81c30b0e 0x246a094c0f90f2d) (w 0x416198823d020a 0x178c45484ab1e3d 0x47408281bd03b2 0x156c09480d9147e)))) (q (q (q (w 0xd4295801511ae 0x2664001812312de 0xa9421140158246 0x229426b84d107f6) (w 0x126c63141298b3a 0x36f40a084c70016 0x266429581290b5e 0x25bc01a80151336)) (q (w 0xe2ad80030246 0xc37383eb1255 0x22244358274802b 0x2840a584f9041e) (w 0x200c3c58a07109e 0x22ac0378c131016 0x189c1fc891d06ee 0x260c4bd8bd70ae6))) (q (q (w 0x158417688c9127e 0x1abc14e800703be 0x52a01ac1870e8e 0x48e3c18803083a) (w 0x1ba44ae803507dd 0x5429686e71256 0x5638580030dd6 0x1b44208a070a11)) (q (w 0x258c2e583e107ce 0xd631484b9008e 0x1c2423b80dd1b71 0xf040378962808f) (w 0x4a6001892a81bb 0xa045768aff1295 0x252c5eb8034826f 0xd340df403592f6)))))) (q (q (q (q (w 0x23416c85e1049e 0x13c140413d830e 0x1c041b686670bf6 0x350422f883f108e) (w 0x12fc37f804f93d6 0xd400b813d1156 0x1ba44bd86250ae6 0x1a0c0ef895d0ac2)) (q (w 0x221c46480071306 0xd62cc899505fe 0x212c1b4876f05ed 0x4f617185cb1a82) (w 0x92412880750551 0x28d419482090b26 0x29420a2c2d91362 0x8346b480651122))) (q (q (w 0x141443c83e107ce 0x101c25c83c1026e 0xabc07a8ced0d06 0x1962f6862505c6) (w 0xb640a28d9b0075 0x12fc09e403b811a 0x5c01d88ab0182 0x17b4032894b09ca)) (q (w 0x158407a86e912f6 0x62c4ae898d0aba 0x1c4c1868303be 0xee4ca88c9123a) (w 0x14dc343831f0909 0x218c43f889d048a 0xabc08f894310ae 0x1ba44bd85ed0c4a)))) (q (w 0x25744c685611882 0x260c34181df0316 0xec2df82e3000e 0x232401a8ced123a) (w 0x4a437583ef132a 0x5600180150dce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711688345),(1,118203741642805),(3,2040039),(4,139103321989303),(5,9408979015306290323609),(6,1139534415212847257),(7,139103321989175),(8,12953460911),(9,77078356138419628107366557),(10,9187446906198648660021),(11,16712016073),(14,42374274429365022520571249348410417225),(15,1866192151478474986872263139205125),(16,136896714440768),(17,2821381867769666858300343538806740368316866585),(19,77380661330763833635692744),(20,77379554481080116186423441),(21,3136239259495443111965),(22,7932924201697455186054),(23,14295769241),(28,65969835572562788519445135619644628998),(30,31133566511757490439618580),(31,841840031871594702192673103892),(33,344406966280476911413578995436773035221045),(35,42540427909027167551788930915630317725),(36,136349642924065),(37,15975173130948329078804),(38,9372062935482716561437),(39,32245796124759061210837452867426015514377230663712),(40,7969961824274068250777),(41,77078171670978889803645085),(42,118761685328007),(43,5172611205551648142463878907052185),(44,8523364136589280223366),(45,13825794191),(47,9408979020254428012727),(48,2398346975800010735636),(49,69521167628613414246621321),(53,1040449724912951449),(57,31060478331787853088125497009392435595000760426505),(58,9731907719),(59,10268778631),(60,7969898769480768733329),(61,1117003218305491076),(62,185596552041516749444097203553291659402414203643289653),(63,9731907717),(64,70125999554385140944257157),(65,10268778629),(66,7933059328928937951385),(67,13490004101),(68,10268844169),(69,9150553444993023058073),(70,13490069641),(71,13490135177),(72,74960521948416937849962549),(73,123709488226505),(74,626472622171562600512727212192),(78,1207024624592855044),(80,126034354072502719557697556),(81,64987179102553213584441489),(84,1013422626637553797),(85,4685909874126207787028),(86,13134568225872584286281),(87,477902587829124472164515381380),(89,438256465979047411183517958173),(90,572024229395660865),(91,47522051017484428944849675546773340177),(92,9408979020803848470743),(93,2765598695804617712436211986414562544649224224),(95,9445872500154771898583),(99,344406966280130243769020771510569014657049),(100,1013428673683046545),(102,4219219099240977364856799338045576),(103,1139547055636357213),(105,2765619113079081991616726343023598069053136949),(106,14942159967518256676868),(107,2398346975799809409049),(108,8227819849764820983828),(109,32522202711121584364800029177627485836237991051268),(110,17282012708762655680893848207195578385),(111,1148545463832207567),(112,968374535534575763),(115,1002834193910409017964586123268),(116,572010483352567861),(119,31132533327436932286980103),(121,631424382328681600865206345885),(123,1148557008301646025),(127,3122448734760567716724900840051324761567404085),(130,337597497026179698988254943797784002928660),(131,7969952819826344042629),(132,1260136399559269761636000393126236992232136729),(133,7969961814378463600793),(134,311297840346509953200175324798720090731840996540358676),(135,2292169802433177314729362316271633),(139,9445818463007429484711),(142,5030569942169491067630837442191389),(144,77078356138419626899161245),(145,69124359008093287719386479119648849928),(147,68625776815223275156389486424987459637),(150,11806425167262682374161),(151,279803768724182830155724750865),(152,1080984321119551632),(153,5172588918096583639253396860715161),(159,9408960996509063127223),(160,1148557008301646014),(161,56497869158019043824793587025449263124),(168,119996218070688392208777220),(170,9445881507353758081184),(173,999917328065110169),(175,1324237041010294742129446020213265359497059597704791007252),(189,4169401060404111065105),(190,986374640124461203),(191,77077913362518663549690018),(193,8892375605649576943782),(194,128452537784660949041807377),(195,163),(196,2398355985198288732180),(198,1144037465621504206),(199,9445818456958974992544),(200,16711680064),(204,77077507516134643362963609),(208,76472121976357778191696012),(213,1117016417613045964),(214,2072663),(215,1396146124611698715),(219,1139543209829179545),(220,7932924198398115086472),(224,123155772473377),(227,16175145189),(228,38386863053417298377515028),(234,1116978479695929377),(237,12987016787981905403921),(239,1135023664799686749),(240,77380624540842532445487277),(252,15503646887),(256,2028451432237287712952379481669638),(257,1148554259388358860),(258,631425893449107672498221351069),(259,9445872482559699771552),(264,1315106069726666756),(265,626470506219336878835113705648),(266,11611185285),(267,1148550411634614487),(268,15369281669),(269,69521167687169556727668870),(270,9445872497405053116589),(271,1026915284114505781),(278,139104932995288),(279,12282355879),(280,15503581351),(282,1008927826794635420),(283,15503515783),(285,1044962121572868231),(286,38385793119740276307656724),(287,141303889141953),(288,1035927981531652230),(289,314470019017617731374547206164),(290,25691887514817985297719318),(291,96768164659336),(292,127555161342116),(293,1044931881714614408),(294,9445746381770938777753),(295,127555161342088),(296,127555161325704),(299,16175145191),(302,99135754595081671299113028),(304,267919926319208946711900419044006846665406520066867266),(305,14647097636781151133702),(307,102266259734690),(310,13577312602188096708653),(312,1085491218744877209),(315,1148541614467506329),(316,9408979012007419896009),(317,279804977834532950761729048649),(319,105016045478050),(320,129359748680723983330164806),(321,1139547060267884750),(322,9334921799941246738594),(324,1040450275608043655),(325,38387195238936259928244256),(332,6287809439765410196378455652925462),(333,1117024664284897353),(334,136902150586440),(337,140754200223945),(339,633902377990588229915770339516),(340,1035932929870848134),(343,31435797993682744155455493),(345,2676405244246179578295527960539914060791160968),(347,14647012062338903752708),(353,16175145161),(356,9445881515601102069975),(357,77078319244919384315232309),(358,12953460909),(359,11879686289),(360,16174686381),(362,72846488364282292471103628),(363,77380587593332631719485585),(364,12953460881),(365,16174817457),(366,16174686353),(367,29319919527918515213860884),(374,1134990674685763605),(375,16980574308),(377,1866130252360779871084523250941964),(378,999917878961709188),(379,6247244620558180633499657337798676),(384,8194407950801318875095517702299680),(387,5192923331156999191128809966010528),(389,38387195225417763256680495),(392,571997214338024133841862590517),(395,1139543211641413805),(397,71947041400341170785480792323603529750),(398,1040457422434017433),(400,9298019304593834606645),(401,70617529460737112790620479647212208194),(403,7261909813400476280563777573339208),(412,74958713987360327564009534),(415,16711745608),(416,15384998935372755279892),(421,38824794912303859213349429914801790344666483859524),(423,631415616694129672019758039197),(425,61146779980866066143942468705980874791),(433,38386973855492675073212436),(434,9335137974922853499040),(439,519972560624336073418192845337930704044076),(441,1148544913673740489),(443,9445602261083559796881),(445,8377170021391626157596037717229671),(446,9445881505702947012790),(448,139650796011693),(451,835857084840086867208604371783282214355297970665942309183286770311188),(455,77078356133924274280259741),(458,1589788262325731348),(459,1148541614467752086),(462,596752993362621062023832731781),(463,1148538315999994006),(464,13577871053491706396720),(466,7121298999746992775321),(469,8744729581171271843976),(473,1117010915356762244),(474,32039670540121858879045636),(475,7933059331129169125523),(476,279805884750276584673319968793),(479,77078356169959121633337548),(482,968384433085481113),(485,72846304000439192561197189),(486,77078171670978891817230471),(487,14352026303792258015238),(492,1026937276696404100),(495,9445881516148374601911),(501,136905372664001),(503,16913473632),(509,14631420108),(512,38387564200849227957854240),(513,10268852361),(514,1000352269977598010409617891360),(517,9445881515601101832366),(518,1148544913002537113),(520,2040033),(524,1022572628404580881875769827342),(527,77378373745326066140283042),(528,127006345191574),(530,10330613577174139445273),(531,12987016787981905813536),(533,3991983132392807325053002493891056829720805420),(534,8560262138234951213137),(535,2040022),(537,38387564200851428121960486),(539,2039904),(542,435580207154340540889419202633322809311236),(548,15053020595190753755202),(551,1148536115432972441),(553,127008022913177),(554,1121514518138265747),(556,5192928284428313656703392140247197),(565,107598567378292548068614221),(566,2039892),(567,9798992004),(568,1117019159009239113),(582,9482770506747238809792),(583,1085495066498482312),(584,12282151047),(585,38387453493361539474391095),(586,487303126926414804873430434729844025737222),(587,7637744768020833730696),(592,140200014872726),(597,1013430327178879126),(601,9187455935386055524416),(602,12987016787981436035104),(609,123709689569481),(612,77380661434357068881911970),(617,7969862720892540354693),(620,3568273057008357710963401692836658060894191620),(622,15385039471619370197012),(633,38387453493361539474243616),(634,30528070408622418444886021),(639,1000352270494138392211066626080),(643,11363577191111229612061),(644,462801633332154303797860385392543005720580),(666,574474001996506921287833665669),(667,911231467481445198121057140781),(668,119311306506264),(671,9445881516151260446895),(673,15385021453372368724041),(674,945897415875457571913156132911),(675,262470492295739760873408970758),(676,8892303535410215698585),(681,11363649248705133256724),(682,1071983720276877513),(684,8117414155484079988869),(692,954848892909838389),(694,127554355077129),(695,8264825944947502260245),(697,138548666441761),(701,1148550411634532545),(708,77078208451877047746699447),(711,15638257893),(717,250091696365692171649774985221),(720,1121514518004293785),(721,38385793119740276307787796),(722,15638241481),(725,7464322918785112699623181562773608),(729,2271810634803806764752606127603721),(731,419246653542222150748269365000684769017862),(736,1040455223679312073),(743,16712081641),(745,2031829),(748,118210252169348),(751,1148536116775346377),(761,213),(762,96768164429861),(763,126034354072506568654004260),(765,124826276857169123925016614),(770,11806425149670160703520),(783,4706083593995028985776417889378436),(792,999917329071923353),(794,15638257865),(797,69291202203611429338598374845102596121),(799,210015244525627),(800,127558852591799),(802,8560257634635324358809),(803,5571209477225103900701),(804,1044961019443855493),(807,140204444623064),(808,1945624864522723390),(810,8892371075659052908680),(811,2576145825246059586599376894042144),(812,1040455223410811033),(813,13577884560991651110985),(814,77380624486820780614983845),(818,77078356115907128467931293),(820,4685909894467978453017),(821,9335137996365679403184),(827,74961592138863465479716936),(828,1261048029985841159),(830,1080994217999302828),(831,14647043593583743614985),(835,108203030288100962167349295),(845,4828427140117550644139781243193580547194937397),(847,1148557009375387855),(849,140203236270263),(850,707149264137011332),(851,76775645059170552631640265),(852,72845344589564887233036424),(854,1013428127551529110),(856,11806425167262682431505),(865,1148557009375445055),(866,7969961819877565243545),(867,76775054668777454925627542),(868,11806425149670294986797),(872,28317776302992226065708179424734441930310205775876),(880,1121528809977577608),(882,1085494516071661704),(886,127008962560166),(890,633902378470154041184052756637),(891,3136225745947647541273),(895,1585336895406874641),(897,4685981954812741689361),(898,911158025127196121707256872997),(905,12987079838376689000521),(910,9482774990553374711958),(923,2072676),(941,1787965337157812228),(943,1823994134176776196),(944,1842008532686258180),(945,8043748802220925706402),(948,1396151622304178201),(949,62870636594532526574338181),(950,3514653),(951,3547445),(952,14905446626656480772125),(953,1769972931565568044),(957,3481873),(964,3514649),(965,3547417),(966,279807395833728110513388732462),(971,16980574292),(972,3547421),(973,3383583),(976,3547423),(981,5172611206156221633643797888123037),(985,14942340130748496445506),(986,1783483730447679532),(987,2576106208444534829790038247866390),(988,1819512527466643500),(997,51177427936563469212387987540404125700),(1003,3547447),(1004,1783483730917580844),(1005,3318087),(1014,3547457),(1016,1117002668414541833),(1017,9408979020801700765858),(1027,3481929),(1030,77380661164105355031191705),(1035,9298113812008435884057),(1041,3514709),(1045,131404391702703),(1052,29319845686869884097708052),(1053,231997674965759239698600977497331906474287371810553860),(1059,3514721),(1060,8892371098750474723463),(1063,3416421),(1065,3481957),(1068,3383655),(1070,3449191),(1071,3481959),(1076,68010268698602296885616785),(1079,141304224686144),(1080,1134992872366907445),(1085,3481969),(1086,136354073264332),(1088,572010483352510493),(1091,107),(1095,10330559516384881221654),(1097,139650191073343),(1117,16711843924),(1126,1148557009375518910),(1127,999917328266616985),(1128,19948161548430509430849540),(1138,574474001627504458328219648134),(1139,77078356133924276428005582),(1140,106389641527147772022104089),(1146,7047444454062500708488),(1151,1040450275608019079),(1154,9445818464106941358256),(1155,102762421323924269040902169),(1160,118209782268051),(1161,99136086640987943144554504),(1162,954863182198022167),(1163,1585336894333091865),(1167,1265562078530797588),(1176,27808430103891370167140360),(1177,257520848017045989605989679112),(1182,136349240836228),(1186,119307279974472),(1195,13023838211936069525533),(1201,257520848090832965900827885576),(1204,13208364209916567248966),(1214,11363577184513824161817),(1237,1148524020670759074),(1238,1720444882952806462),(1244,3383607),(1245,77380661164111952100982929),(1246,18740379584583234373206036),(1247,25691961310803128658108438),(1253,13023973324872827199510),(1257,3383679),(1266,141304358969408),(1278,17248010304),(1280,1720444883154198590),(1283,3416405),(1286,14093884496544566927454),(1294,1040450275608436886),(1296,7933005284632488460420),(1301,38387896273750158727315488),(1306,11363577185613537116185),(1308,314470926191642825358326612016),(1311,2072660),(1312,262470492037476332793191841836),(1315,12282150975),(1316,7748722306208515335563014614532116),(1317,1121514518205350023),(1322,3416373),(1324,9445872508949925167261),(1326,2793781),(1331,1148522920622260386),(1333,29319845709414273399390228),(1336,1585320401255964704),(1358,11437553318590417354790),(1361,972861642218995733),(1362,972861641278545941),(1370,3449161),(1371,972895730502393991),(1378,16711352344),(1384,1139514621251829917),(1389,12544222866021097578525),(1390,1387199398496583700),(1394,19647332235247982129446932),(1395,12987016787981905764384),(1403,1153027620096827559),(1412,279804977834523939713378205728),(1413,99136086627470547662479430),(1420,15237582613718174720022),(1421,4685909890619016650777),(1424,29319845686869884097691656),(1430,27808430166941764950343700),(1449,39881383643390443131807643919503704200),(1452,1117010917370028164),(1455,1396151622304178214),(1460,2109568691251538281200733216997384),(1484,9335137974922383736992),(1487,4685909893919564873760),(1503,7748766888976957276835357435682910),(1510,1139516821281816738),(1513,314466089898014508338383159316),(1515,1135032463845400645),(1517,9445881519998141825214),(1518,27808430076882417256439828),(1519,1720444884026662967),(1520,1148536666665377993),(1522,7261716721353962852079567725461605),(1523,1148557008100139198),(1529,33853944744784538091667500),(1536,13134568226422474448964),(1537,214020291254243630300654520572190951057104303491694596),(1543,1148550411634532553),(1557,1139547059999326365),(1558,9408924967160811716770),(1564,139654888955999),(1573,29319919473846178935898120),(1578,574473094970082794893887996036),(1584,29319919527918515347783700),(1586,9445881515601102094542),(1587,8191327264457543311495),(1589,572017632325673008),(1594,11437445232199360462895),(1595,3456759802610970293228846808983953707041439748),(1601,1148550411634417862),(1611,136352931848208),(1619,1148557009173881022),(1626,1148554810352271576),(1630,13208377720165357969481),(1631,14093884491596093464641),(1637,14093884491595489370191),(1643,99136086640974748669124625),(1648,12544240884268099248148),(1653,27808430103891370167156756),(1654,67),(1656,1261037034668236822),(1667,118761685901462),(1668,9445818460804647592017),(1671,19647332235249081641074710),(1679,1441205211435032624),(1686,1441221704109490201),(1693,111225344864159680946511889),(1700,11806353092076257116189),(1701,8486502191785355886792),(1713,1144046262788145329),(1729,107598235323386772274618404),(1745,1148557009173881015),(1748,1040449724912705683),(1749,633902075796053850299794063534),(1753,1139543210634780829),(1757,11363649242107861958661),(1758,1148557009174143198),(1763,9408979018054733668509),(1778,1121515609998917656),(1779,1116979029519540358),(1781,210469454010749894714980565017),(1791,2576145827361938038853907807453232),(1798,999917878961954963),(1806,11363577191111095369757),(1809,118209782268057),(1815,7969961814378463568008),(1817,1441221704109391897),(1824,8486475169635620995239),(1832,12544240880419607224340),(1834,126034243319974085320417305),(1853,435579043897361968613270922097335309008913),(1856,812155769086973621072208404488),(1866,106115154411670),(1870,869299743725289634),(1875,77380661164111952772087968),(1885,14905446628856040955950),(1887,13134550211474074664996),(1903,77380587377136757714043042),(1907,14093884496544566591535),(1923,52),(1932,1824030971037630470),(1935,1117016417277452433),(1943,1121528813937500376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd340de86f71175 0xf7c1d383af123a 0x173c16d86e90f56 0x61c4ce873103be) (w 0xee2968588806b 0x394408c8cbd0769 0x1e2c50388590296 0x335c40588031002)) (q (w 0x22ac2f6862500de 0x2f5c2b9897b1296 0xec4ae856101ea 0xdd444385d90032) (w 0x1c4c181df06ee 0x1cc43748035132a 0xee0c386eb133a 0x4344df8a5505ed))) (q (q (w 0x12e40e5811b0772 0x25ec4a585ed0c4a 0x158407a8bd7131a 0xb8c151895d0aba) (w 0x1ba401d8ced123a 0x62c3988035132a 0x1bac0ef8983133a 0x1b9c46480071256)) (q (w 0x5621b80150006 0x8840fc85fb1301 0x18fc29b8352806b 0x1a0c2f685fb0502) (w 0xe8201dc9d30b32 0x2c6c4b7406590f6 0x394466585088183 0x1b40348a0713a6)))) (q (q (q (w 0x172c6258841107e 0x2efa086c0f50972 0x223c4c081110c4a 0x1e2c42c89d30622) (w 0x312c425883f00ce 0x264c4ad80f50b96 0x33208fc18712f2 0x12fc4548c9703da)) (q (w 0x252408f80cd894e 0x264c4ad8989021a 0x16640e5818712f2 0xd142b080c11236) (w 0x25bc4ad856311ae 0x17d2060c0031252 0x19c16c80a1006a 0x258c4548841107e))) (q (q (w 0x12e41e080dd0b96 0xd64bc89930536 0x1ea01dc6250075 0x7e41888911010e) (w 0x13c2e5407b830e 0x260406686250d06 0x262401a894900f6 0x246c4bc899301ea)) (q (w 0x1bbc0604035830e 0x13e00a86f1118e 0xb6c58d841f1235 0x21bc0c38317068a) (w 0x235c463855b009e 0x25bc378895b0ac6 0x13e00180151252 0x29544dc82991469))))) (q (q (q (q (w 0x109412287830f02 0x2860e582e30236 0x246a060c6a3071d 0x235c4c480c10142) (w 0x30b2066c9290ac6 0x61c18b8db30406 0x235c027899b019a 0x156c378895b0ac6)) (q (w 0x231c001892912de 0x5600a8999002a 0x246a027c17d0ec5 0x1922004c00f0012) (w 0x18641fe846f1ac6 0x7e4320823b1222 0x244cc400f8b1e 0x5400189290013))) (q (q (w 0x266200ac0150822 0x22412740cd8dde 0x73c11082b51152 0xdac20084331bfe) (w 0x37625c86830b32 0x19f42258371054d 0x371c1648047059a 0x3744cd89fd101a)) (q (w 0x264c4c086530122 0x158c46b81e9068a 0x25bc2ad8999147e 0x25e429780031252) (w 0x140c4a280cd0536 0x91a023c187002a 0x379c0b0821f046e 0x1bfc454410d8206)))) (q (q (q (w 0x5944038089108a 0x18841ee85111616 0xc9413382310562 0x140c4a284b90346) (w 0xe941c0810d030e 0x158c46b81e90ab6 0x24a404882ff12f2 0x5428189450006)) (q (w 0x1e340c2410d8e16 0x1a2437f8319108a 0x28e445482670d16 0xad416c82cd0022) (w 0x33b42cc836b021a 0x264c25c83450aba 0x235c04889790536 0xc4948a3f0ac6))) (q (q (w 0x61c00a8503128a 0x20341668ea6821b 0x43408fc99b13fa 0x7a41a280cd008e) (w 0x266451f856311ae 0x54001892912de 0xd1408f4047830e 0x61c49481e91332)) (q (w 0x260432980dc821b 0x252414d89791326 0x47e1448de681bb 0x5a40b780830765) (w 0x33408680dd023e 0x11c36280511236 0x28fc2b188d703d2 0x25bc0018929002a)))))) (q (q (q (q (q (w 0x6dc06740479332 0x24a400a8999008e 0x2662023c96f0006 0x540238083801a) (w 0x642023c0031252 0x5402380010006 0x235c07680aa8007 0x12b42e24015918e)) (q (w 0xf1c42585870f66 0x1e2c391877109ce 0xd9c5968ceb048a 0x2f7408d8425069a) (w 0x27f4378895b0e6e 0x24ec4c480031336 0x3b40eb89930706 0x231c46b801505c6))) (q (q (w 0x28fa00ac99912de 0x25e44208a07120e 0x1bbc03d894915ce 0x231c46b81d70006) (w 0x25bc00a891b1326 0x9451a40159332 0xccc52a89b918ee 0x33ac3c1878109d2)) (q (w 0xd9c1b08b2d048a 0x28fc5ee811b19e2 0x24ec4c4800305c6 0x964c080ed03ae) (w 0x11e34185990485 0x3b40eb89930006 0x33e4ad88c712de 0x368c1ba882b0815)))) (q (q (q (w 0x1bc4067899b13fa 0x25bc46380251236 0x544c088d70706 0x1a1c21540159332) (w 0xe0c4c480a0804b 0x54378895b0316 0x2602050c8c712de 0x3c36d89d3141a)) (q (w 0x245c01a8c61107e 0x264c001870b0b32 0x3e48d81cb01ea 0x246c00780c11335) (w 0xd14378895b0142 0x266400a896f118e 0x26e43688b2c801f 0x166c1b383610666))) (q (q (w 0x256c4de82450f02 0x1bc408d8cf112f2 0x24ec4c480030dde 0xb8c46b80ed03ae) (w 0xa141d340159332 0x352a01ac187061e 0x3a7418b8235031a 0xf44bc40a1830e)) (q (w 0x93c12381c70412 0x2f345ac822f00fe 0x152c05083a7006a 0x1bc44ad89811292) (w 0xb6c1c1886f03fa 0x3b7a01ac1871732 0x123c16b822f1d3a 0xb6c16184db011a))))) (q (q (q (q (w 0x132401a407f830e 0x21bc5cc81fd00fe 0x246c4cc81870706 0x3b44b78981002a) (w 0xc00788c711ae 0x7f403a802c802b 0x7e43728b990492 0xb60c3825705b6)) (q (w 0x25bc01680ab1235 0x266c46388d701da 0x266400780150af6 0x266c1a68bda802b) (w 0x46c0e580ab137a 0xd607a8796805b 0x36cc1c1886f0059 0x25bc0078015006a))) (q (q (w 0x1244237402d918e 0xa34070821516b2 0x19d40ce819f0336 0x2e641d38e9d062e) (w 0xd14437802d1236 0x5400782db0706 0x12ec590400f830e 0x564a488a90fe2)) (q (w 0x177c1a7857f07f5 0xb60c3852101e6 0xf4c22883f30739 0x266201ac107010e) (w 0x174c4ad400f801e 0x10403684d880eb 0x78c41c804b02a6 0x23a442587ed0f16)))) (q (q (q (w 0x24a44a489930972 0xc4c4893b12de 0x1f6475d860480ff 0x1d7c3ad840506b6) (w 0x1fc07880e50cf2 0x212c3f6878b03c6 0x24a44a4899311d2 0xc4c4893b12de)) (q (w 0x2861af836280ff 0x12d42e68a710211 0x1cc0a940ab83c6 0x1e2c3b78a07111e) (w 0x2ac42588410fda 0x101c2e9895b01ea 0x2624001899300fe 0x3c49481e31276))) (q (q (w 0x1b0a039c96f118e 0x171c063899b0b0e 0x255c0f180031102 0x174c4ad89990662) (w 0x231c007892911ae 0x1fe4a4807312de 0x1162060c0030cd1 0x21f43398a5909aa)) (q (w 0x266c393869f0dea 0x3d400a89991636 0x78c00185d312b6 0x61c17f896f1252) (w 0xa5c08985b2802b 0x1e2c1c8814d02a6 0xcbc279884b0fda 0x3a41af8599122e))))))) (q (q (q (q (q (q (w 0x1abc49d800303c6 0x5443da40c79292 0x1e2c71982970b66 0xcac279884b0fda) (w 0xd7c2cc8917065e 0x3c407281e301d2 0x24ec4c48003018e 0x2524357896f1252)) (q (w 0x31c029899a818f 0x1fc0c380151236 0x56463800f00e6 0x7c3b7804b0f95) (w 0x54c41282930082 0x50c6a48393111e 0x17343f2878308fe 0x256c4ab83410b8e))) (q (q (w 0x24ec4c480030ba6 0x3b4494833103c6 0x1060608928803f 0x146c08083b7009d) (w 0x246c55b8b5908de 0x14844cd80350082 0x61c00f88d7005a 0x4c050899a805b)) (q (w 0xb44ad80f51332 0x235c49481e30006 0x231c0398015003e 0x2f4a007c00f12de) (w 0x24007401586be 0x12ac1fd40099252 0x26aa00fc5270d5a 0x61c568402d830e)))) (q (q (q (w 0x1060c38a66806b 0x26ea027c1871799 0x61c3b14053830e 0x1fe0c3827e80e7) (w 0x2882060c18706c9 0x61c33240c7830e 0x3760c38132819f 0x5fa02bc18700ad)) (q (w 0x61c09040e1830e 0x3c60c387f281cb 0x231a042c1870109 0x235c19881d501ae) (w 0x39a06bc2e30012 0xaf415c87cb14ba 0xd043f284ff0726 0xf04498806900da))) (q (q (w 0x24ec4c48003147e 0x231c07681d51292 0x25e400488d70662 0x1a42db838881e7) (w 0x209449887e50ede 0xd3448383c11caa 0x3cc4cd8141147e 0x3c49d89890006)) (q (w 0x231c07681d51292 0x25e400488d70662 0x3ce4c980cd1332 0x464089806d0879) (w 0xd7c67589310fda 0xf0427e8049104a 0xc378895b01ea 0x231c004893b1312))))) (q (q (q (q (w 0x1bbc4bc89931292 0x1854308824a8203 0x147410282cf050e 0x246c08881ef0082) (w 0x2f7467588a900ce 0x3d41e0810f0246 0x256c31d834d0092 0x1ca46de8141019e)) (q (w 0x4044cd85af0de2 0x15f437789790536 0x231c004800f0006 0x266407989931292) (w 0x2743138c00819f 0x19fc32a87791302 0xb7448d82e70412 0x141c70e82fd032a))) (q (q (w 0x19c3f8806d00de 0x24c43b7879910a6 0x241c1e088251042 0x231c07689491276) (w 0x3344bc80750662 0x2400188d703aa 0x247c07f406f819e 0x1bc44ad80f50782)) (q (w 0x2400788c70006 0x1bc06689791332 0x246a037c949019e 0xf1c520409d81ae) (w 0x281c773855309f6 0x1b7437189d314aa 0x1f8c3f2859f0b4e 0x34b40e481891bd6)))) (q (q (q (w 0xc066c0f506be 0x256c463893b1312 0x235c19881d50be6 0x1bbc4bc89930012) (w 0x2341868246819f 0x1ab423782cf042a 0x319c706804103f6 0x5041b9815511ce)) (q (w 0x33c4cd85af0e52 0x149c0048383013a 0x84a020c00f00de 0x1cfc05f866b00e6) (w 0xb740fd40738a4e 0x135c161830700e6 0x241c180410e7e 0x2664007806f0a4e))) (q (q (w 0x38cc104856c8083 0x1e243f1897d0292 0x1f3c3ea89b914aa 0x246c17187690236) (w 0x192039c8c701ea 0x110c2ff87e9094e 0x21c1ea82190722 0x3834454846f057e)) (q (w 0x1a0c05d886918ce 0x24c35385551302 0xd7c02485a500e6 0x149c2f9895b1326) (w 0x1042be82791336 0x196004806f001e 0x17b40af85a70049 0x1f4c4c0885f0d06)))))) (q (q (q (q (q (w 0x1cc3b486230c6a 0x149c20385031236 0xcbc07a835f0312 0x1bc2f9895b019a) (w 0x262449d88c7001e 0x13ea012c0090006 0x281c43d897d0e0a 0x1b6c3f287e914aa)) (q (w 0xafc51583910dba 0x1a0c05d88691152 0xc31186351302 0x17cc4ad80f50a4e) (w 0x104463800f00de 0x2f9421640738012 0x21e34186250d76 0x21c4c083f70a69))) (q (q (w 0x1f8c3f4885910f6 0x22a423782bf0722 0x149c4348c671c1a 0xfdc0fc861a810f) (w 0x2ec34086831302 0x25e40128073010e 0x266c024835f00ca 0x1bc004857d04f2)) (q (w 0x26644c98041001e 0x231c2be8022804b 0x17cc4ad85270012 0x94020800f00de) (w 0xbfc04840099332 0x18041e7400f8012 0x94403886530eea 0x1140338209041e)))) (q (q (q (w 0xcb42a2878c8047 0x360c17d85fd0db2 0x162c45482d90046 0x140c2e181db0e26) (w 0xb8c00481471276 0x206c4e988250ede 0x281c420887b10a6 0x201c48984b91616)) (q (w 0x3e40018ce11042 0x264c4bc83c10536 0x56c1d740239292 0x2f9c01682cd0686) (w 0x27f40e285c50b0e 0x2c2c1ee80231336 0x208450388071082 0x246c377897919c2))) (q (q (w 0xc51f80f9001e 0x12e449488d70012 0x26644b789931292 0x1a0c5ef803a8047) (w 0xdac524402593a6 0x1ec322891b0776 0x944c083f70c6a 0x274c43d86ef12f2)) (q (w 0x21144238a07109e 0xc2e48841107e 0x242cc8a3f1312 0x5bc01883b2804b) (w 0x7cc16c807901a2 0x14bc25384bf1152 0x2f846324031811e 0xe6456e82468077))))) (q (q (q (q (w 0x182c3408221194e 0x146c0b683dd0c0e 0x28fc07c852f011e 0xb8c425876f0012) (w 0x17d2020c83f10b2 0x1c8417d8011055a 0x1c240168329009e 0xeac21d8469043a)) (q (w 0x14bc1d9851307a2 0x1041018009011e 0x189451f80f905c6 0x1bbc4bc85ed1326) (w 0x1dbc004840d1302 0x113c48d85c91096 0x27f4206803b0b0e 0x3e401880251336))) (q (q (w 0x235c00181c5147e 0x14bc494896f1326 0x21da008c0090046 0x444cc402386f6) (w 0x28fc4ab85cc8023 0x12e419881dd0006 0x26644c9896f1292 0x182012c01111ae)) (q (w 0x7742e9895b01f2 0x16d433b40318662 0x29c26780ca8077 0xb3c01d887d017a) (w 0x12841cf825b03fe 0x5ac2b488811336 0xe0c04783c5010a 0x246c09d852f080e)))) (q (q (q (w 0x25bc00880250062 0x24a2008c00911ae 0x28fa012c0090106 0x49c4cc87c30a0e) (w 0x44295899311ae 0x191c1cb40318012 0xae015895a8083 0x9417183310082)) (q (w 0x4401280311336 0x2524238898111ae 0x8c35d40319326 0x9dc4cd40238d06) (w 0xafc23889810046 0x32445484bd004a 0x2524004852b0276 0x44018891b1326))) (q (q (w 0x3c7c3b582f48047 0x22a406c808902d2 0x12ac0de81d9056a 0x3e408e823d0b46) (w 0x2429585d312b6 0x2662018c91b0662 0x24018899b0016 0x240118453004a)) (q (w 0xaa011c8d70022 0x4401283310be6 0x6f4082402b91ae 0x14ac06c82830bc6) (w 0xc607c89990012 0xc44cd80f71331 0x1ab401285f312b6 0x2409d801f0996)))))))) (q (q (q (q (q (q (q (w 0x44011802b1236 0x1b6c1b7401191ae 0x5dc0ba84610132 0x64c0ca84fd15b6) (w 0x20fc3cc8a0713a6 0x12ec2e2884b1082 0x7e2cc81c501f2 0x91c0278037015d)) (q (w 0x81c06083af02ca 0x8e16d81f30112 0x91c027803311e9 0x81c06083af0766) (w 0xb6c0f980890046 0x8a409282008047 0xc1417c84fd19c2 0x1f5c3b78a070606))) (q (q (w 0x1714199884b1082 0x8c45484bb003e 0x21bc0e2859906d6 0x24a4008893b0006) (w 0x25bc46b80f905c6 0x252403a89990012 0x56a00fc9811236 0x11d420b820307ba)) (q (w 0x82441082d5100e 0xf0431383170cea 0xb425d803d19c2 0xe9c1d788a912f2) (w 0x1cd407880230dde 0x24001899905b6 0x3e449480111302 0x266c2e9895b11ae)))) (q (q (q (w 0x7e4b78949003e 0x17144bc84dd1081 0x12ec51f80f90dde 0x8c45481c10b32) (w 0x25bc46b800310de 0x442bd899b0012 0x252400f89991252 0xbc007895a803f)) (q (w 0x24a400f80091292 0x9341c08320803f 0x7dc00682db075a 0x664008800d8e96) (w 0x964948009003e 0x3c012857b0019 0x7dc3a5818f12b6 0x440048929003e))) (q (q (w 0x3384177400d9292 0x252428387c91046 0x174c4ad80f90006 0x3e4cc88d7001a) (w 0x7e006888111ad 0x7fc16880a70d51 0x9609d8e2f0942 0x17400f899b0406)) (q (w 0x86c318851b00aa 0x440a385030a72 0x246c09d800d0706 0x7e4b78009001e) (w 0x11945f984a904b9 0x64c0ca8c0102ee 0x20843cc880710a6 0x33841e08627104a))))) (q (q (q (q (w 0x1abc49d86ef12f2 0x1284134896f1292 0x260419889990276 0x1344ad80f903ba) (w 0x3c48d896f003e 0x2446b8011001a 0x341c141401f8006 0x4405c899b0086)) (q (w 0x7c295813b001a 0x2664004800f1236 0xae074899a801f 0xefc1a680b31209) (w 0x1bc434c88cd12b6 0xcc4008802b0e4e 0x235c4b781dd003e 0x246a015c999001a))) (q (q (w 0x2412b802b08a6 0x10a00fc01f0022 0x26640c1802b8506 0x1f0c4dc8a9d0442) (w 0xb8c2e9895b0a0e 0x95c10b891b1336 0x44004800f08a6 0x3600f88d7001a)) (q (w 0x15a43dc828f0481 0x4940ba816b0ebe 0x2dc0c981110256 0x26c04b879b0eda) (w 0xbcc3e187c90132 0xaa2007c2e305f6 0x1bbc1d3821f000a 0x3e4454800f0652)))) (q (q (q (w 0x28fc01181e109de 0x246c1b589990e82 0x93c4c4893b0006 0xb0c16d82510412) (w 0x166446b81c50022 0x34297808f1336 0x8fc32e400f8012 0x944007813b1d2a)) (q (w 0x23c00882c305b6 0x3902007c009001a 0x7e39a80f115ee 0x90400283cd0c3d) (w 0x38406e801f0596 0xb6c047824f001e 0x3429780110586 0x164b789290012))) (q (q (w 0xb02007c04d11ad 0x1ed43e0875b012e 0x8a41c4826f0ee6 0x6bc1ab817502e6) (w 0x6541718c750662 0x26e43b687e50326 0x141c3e187c914aa 0xc2e9895b01f2)) (q (w 0x4435789891276 0x7e46b81dd0662 0xe7c02d802510f9 0x246c09d8e230076) (w 0x101c008808f003e 0x2604004800d0a5e 0x25bc002800f0706 0x93c11b88e4800b)))))) (q (q (q (q (q (w 0x18e416d808f04a2 0x4400680051252 0x235c4cd88810012 0x141fb8c8312de) (w 0x42002c00d0022 0x34002800904e2 0x1ab40158010801f 0x256c46b8009023a)) (q (w 0x266400680050be6 0x15c4cd800f1252 0x142f980110012 0xf2c49e400f801a) (w 0x135c0078da91092 0x44006852f000a 0x166424940058012 0x25bc4a484b90006))) (q (q (w 0x26044c9899b0d06 0xbc048895a801b 0x24a44a48009001a 0x7442cc8656801b) (w 0xc4cd800d001f 0x25bc4c984b91302 0xfc6f3400d9292 0x3a02008c98901c6)) (q (w 0x16d4008816500ce 0x256c002800308f6 0x210450380090a4a 0x106200fc843156a) (w 0x2d4c00880b10b2e 0x210441f801f140e 0x12e431480050006 0x256c4a4896f1326)))) (q (q (q (w 0x2404481650a4a 0x1c2c0868004803f 0x3f420140238012 0x134a012c16d02d2) (w 0x9409a83b30806 0x8e011800c8057 0x98c2228447070d 0x8a419587b50072)) (q (w 0x2d7c364838d18ea 0x262449d82e306ae 0x212c3eb87ed0c52 0x7442e68841140e) (w 0x25a2016c9930972 0x4427b868507c2 0x4ba008c62901c6 0xb3c00f402f8972))) (q (q (w 0x7e004800503ce 0x264c0018a47005d 0x22a4004813b12de 0x246c09d84a1003e) (w 0x14942e6895b005a 0x260400280090006 0x1c2c4a489930972 0x8c4b7800d03a2)) (q (w 0x18c008816a803f 0x4ec0858a0710b2 0x173448d8841107e 0x74400f8075005a) (w 0x260400280090006 0x1c2c4a489930972 0x364b78023001a 0x2400281b71331))))) (q (q (q (q (w 0x140f4802a8023 0x44494401f8012 0x1a442a18a408023 0xcac14586db1082) (w 0x2e7c2e384f3065e 0x1664074835f016a 0x174c4ad802383a2 0x25244c4893b0006)) (q (w 0xae00889811336 0x213c42c8ab504c1 0x210441f8843140e 0xdf425385870b8a) (w 0xf0401a833d0a7e 0x25e422b8a590ce6 0x1bd400e86ef10fa 0x266434f872701ca))) (q (q (w 0x74403a86af1276 0x25244c080050006 0x3401580110706 0x7c494400d92de) (w 0x2400fc52f003b 0x1f419389788057 0x12b435987db10ba 0x3c6358301112e)) (q (w 0x7442cc80e9197e 0x246c4cc86f112b6 0x262400185030116 0x1a0c20380050012) (w 0x264c4b7899b0056 0x112400d8760801f 0x6c42c680c50186 0x109c2e48229024a)))) (q (q (q (w 0x1dec4238b5f060a 0x1f8c3f487eb1372 0xb8c15f86b1097e 0x14200dc35703a2) (w 0x6c454802b83ce 0xec1cf887d08ae 0x101c4c4893b0006 0x22c48d852f003a)) (q (w 0x2662016c009000a 0x27c2ac84971856 0x1ac415a88a903ce 0x26e419487e31a3e) (w 0x4441d983051a1e 0xb8c0e88357005a 0x23c045801d1236 0x264c004852f000a))) (q (q (w 0x344b78981001e 0x2400f800c801f 0x31c3778c54803f 0xb0c29780fd0206) (w 0x1522016c6f1011e 0xbe29784c507e6 0x39ea018c12b056d 0x2c642e487e3096e)) (q (w 0x16641ac81d11396 0x274c4118a488067 0x36ec1e487c30f92 0x4ac01882630e6e) (w 0x262449d854d0066 0xcbc2cc835905c6 0x1b1c4cc80e90656 0x14bc00180a31152))))))) (q (q (q (q (q (q (w 0xb4378895b1236 0x140458999005e 0xb64b7899b0012 0x22a425b8a011cf5) (w 0x15642e487e3113a 0xecc4e58b190636 0x1ed4615802d0222 0xca4197832b1332)) (q (w 0xd642cc80e90616 0x262449d80031336 0x74448d82e30316 0xbc4b780050116) (w 0x4c4cc402d8012 0x7c1c18005005a 0x364c0800d001e 0x198c23c86ef07b1))) (q (q (w 0x175405480a50b56 0x22406980290356 0x15f43788d3b1152 0x1a0c093899910ee) (w 0x14ac085891b003a 0x14004800d03d6 0x25244c089930c52 0x266c1028998801f)) (q (w 0x2400681eb001e 0x15f404a400f800a 0x14ac0f580139332 0x3a00fc0050012) (w 0x340f5852b0026 0x72007c009000a 0x7ac02840138a56 0x14006800f0a56)))) (q (q (q (w 0x9ec39b400d8012 0x20fc4cc89d3135a 0x166404885c306d6 0x24a44c984b90006) (w 0x2400e852512b6 0x25e2007c96f1336 0x1c2c08640298dda 0x25240028009001e)) (q (w 0x22a42cc8702801f 0xd640bd402d83ce 0x22402c88a91236 0x34004800300ee) (w 0x38c0e880a0805f 0xd6292895b1336 0xc0407d80eb01a9 0x3a42e68bd31396))) (q (q (w 0x246c44981d10b32 0x262449d80350372 0x256c01689490972 0xc00480050a4a) (w 0x264c007899b005e 0x47c0b3403592de 0xd4016802f006f 0x3400280091336)) (q (w 0xb64b7800f1326 0x74453583c10051 0x38c6f383ff046e 0x256c4b789930972) (w 0x79c19c40298a4a 0xbe00180050012 0xd341ab84211235 0xaca017c00d005e))))) (q (q (q (q (w 0x17da01ac58f01be 0x25e414d8ce105e2 0xe3415a88a9006a 0x246c1ab8d1f02f6) (w 0x281c42587ed0372 0xa40e885cd1082 0x14006852512b6 0x3c016802f0012)) (q (w 0x25244b789930972 0x4b448d40298006 0x1dc04480591152 0x173442587ed0052) (w 0x12e4006800303a2 0x25bc4c9800f0012 0x23fc6f340299292 0x16468f891a805b))) (q (q (w 0x1fb4016816b00ee 0x2400185cd1096 0xb60e8800d000a 0x22a404481e7006d) (w 0x24014802d057e 0x264c25c800d000a 0xa64b7800f1292 0x34424b81a109bd)) (q (w 0x27c68f82b51332 0xbe2cc87b6805b 0x22a43f681e70059 0xd5c2e6817b1096) (w 0x100c48d8de703a2 0x4d409d81390766 0x264c25c800f0052 0x252400280090006)))) (q (q (q (w 0x300c68f400f92de 0x3ac09587ed0f42 0xcbc195884b01f6 0x2e7c2e38bd31396) (w 0x24ec4cd859901d2 0xa61ab81d11312 0xefc52c807f1209 0xb634c88cd0e4e)) (q (w 0xc2e9802912b5 0x246c00880050316 0x46006800908a6 0x14008802d1331) (w 0x34007896f04ae 0x460048013001f 0x3c0f5852b0049 0x178a009c009000a))) (q (q (w 0x6ac43e80d30262 0x196400983b30152 0x342be800b1336 0x2400281eb0a56) (w 0x7c4cc800f0022 0x3c6462a4005801e 0xc04378812b024a 0x3a40e88999005e)) (q (w 0x262449d80030b32 0x242978441094e 0xd64002800d07ee 0x25bc2e084c28017) (w 0x11044cd891b0016 0xc74206806b003a 0x242978635011e 0x264c006800507ee)))))) (q (q (q (q (q (w 0x129c088802e8017 0x246c44981d1143a 0x1ac00e85491336 0xfdc2978003181e) (w 0x24002800d0016 0x20449e400f92de 0x18e400785c11092 0x14bc6d483f70016)) (q (w 0x16004800d000a 0xc8a004c1cb008d 0xef442285950b16 0x3d4004400b8782) (w 0x3e07588d0801b 0x29aa008c6e70009 0x12e457382430016 0x260a005c6290d06))) (q (q (w 0x3d40048013800e 0x2654291895d1192 0x22fa004c0050006 0x44004401d8dd2) (w 0x4640348b688013 0x244b8401f87ce 0x2600880050a52 0x139c274801f0929)) (q (w 0x281c42c84f70dbe 0x2b9c5358841107e 0x12e431480f51322 0x25344af81cb004b) (w 0x232c4c28973132e 0x148c00380030012 0x2452004c0050a52 0x1362014c00700be)))) (q (q (q (w 0x1fb401489210096 0x2c84425806900da 0x25544978ae71072 0x25740e589590972) (w 0x1e9c108897c8053 0x13dc073826d0dc6 0x1dbc503834110f6 0x210442280690826)) (q (w 0xec41e083c31096 0x12e45358ae71642 0xb2017c029005b 0x148c00480290396) (w 0x444ca8003000a 0xb407a88ba805b 0x72016c0050a46 0x140018a6b0782))) (q (q (w 0x14a01ac8c50972 0x71444f88ad068a 0xde39281bd039e 0xde01b81d11165) (w 0x1401a80399192 0x36c00e8004806b 0x17344208a07109e 0x230431488c30006)) (q (w 0x231425c8005000e 0xd407d8039003b 0x14281802d1bca 0x444a540098012) (w 0x25c2004c009005b 0x1429480090dce 0xe637380128013 0x2c012403b800a))))) (q (q (q (q (w 0x265449f81cb01ea 0x1b9c001846d0076 0x1437388c9000a 0x9637480048017) (w 0x32f42a381cb003d 0x1b7c27384e912ea 0xa416f84f719c2 0x21644208a07000e)) (q (w 0x211443d865b107e 0x257200fc4b90b86 0x161c00f802981ea 0x1bac37e80270c46) (w 0x1400380030e62 0x94008800b0012 0x18a431589748013 0x78c014802e803f))) (q (q (w 0xc00486eb1256 0x2654008800b000a 0x3ec00e40098022 0xdc37888b9006a) (w 0x2324004800b000a 0x3382004c02d0012 0xfba005c9510ade 0x2600480050022)) (q (w 0x465728aa51a1d 0x24cc0bd83e7001d 0x7441ab8b0914d6 0x17b44ae83c1055e) (w 0x51c67682e312f6 0x2a8c535400f8972 0xf0448e81d10276 0x260c007897b1176)))) (q (q (q (w 0x1c25c801f1256 0x422a84030dd2 0x1bac4ca85310dce 0xc37383ef0dce) (w 0x1419f8009000a 0x2674006895c8013 0x1b9c37580131192 0x3e3a782a2801b)) (q (w 0x1044373800d12e1 0x3a006c003000a 0x101c006829d0dce 0x1420880050012) (w 0x3e4f282a2801b 0x4e0028009001a 0x232437586e7102d 0x4e00280130dce))) (q (q (w 0x3d408883950155 0x78c151895d0e3a 0x24fc48e83ef0dd6 0x221c29686e7080e) (w 0x4c00786e71192 0x14004800d0006 0x3600286e7132a 0x1b9c15180010919)) (q (w 0x7609f88ce8027 0x42007c00f0025 0x21c2008c35705c6 0x6c45580110056) (w 0x74434d885708d6 0x257448e86250bda 0x260c4ca897b131a 0x23c676800707de))))))))) (q (q (q (q (q (w 0x5c37386eb0dd2 0x3c009801d0a5a 0x140018009001a 0x2b468485c48013) (w 0x208450388531082 0x3d467085731872 0x2b14375897b12ba 0x173c16d87470dce)) (q (w 0x1abc01080390322 0x824403834a801b 0xf04670803d1042 0x1ba4006400f81ea) (w 0x3600180050012 0x198c12481171b55 0x214c75f80ad0412 0x2c31383c11042))) (q (q (w 0x14a44b5896d12a2 0xfac14e87470dd6 0x173c357800705b6 0x12cc79789248017) (w 0x140c374800d0016 0x1400485cf0006 0x2574313800e8017 0x1ba437388c912f6)) (q (w 0x64439685cf05b6 0x1bac35780210072 0x2400280030016 0x26744c680228017) (w 0x1b9c676800d92ba 0x10dc19f86eb0072 0x3e00580050006 0x4543eb876f1075)))) (q (q (q (w 0x338427a8ceb104a 0x3d44bd898d17ae 0x25740f182e301de 0x464a58ced123a) (w 0x19c08886e10941 0xf44988ceb0412 0x257407a897b17ae 0x1b9c4a589830022)) (q (w 0x1bac0f180070dd2 0x14004800b001e 0x2b1400284370006 0x30e400a400f800a) (w 0x78c4ae899d05da 0x1b9c1f786e70dd6 0x232400280030016 0x14b465a80050dce))) (q (q (w 0x24002800f0c96 0x14c4116892a8017 0x344a540018002 0x1c11686eb1306) (w 0x60008ced0a62 0x4298822d07dd 0x31a000c5310c9e 0x82006c0fd0206)) (q (w 0x3e00084070d5e 0xca008c87101d1 0x4e1ac831b0ca2 0x292c0b580190d49) (w 0x1ed400981110062 0x22ac197832b0616 0x1440f380e91872 0x2634008818b03a2))))) (q (q (w 0x260c1718ced133a 0x1b9c298808f000e 0x2362003c00f0002 0x16840b58881001a) (w 0x14c44ce891d0276 0x3c003808f0dce 0x193c37383ef0002 0x14004800b0a62)) (w 0x6b44cc40018006 0x10ba001c00112ca 0x78380030002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z836 1) 21),Z1813,Z2594⟩,⟨⟨Z180,Z3833,Z180,Z180⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2806⟩,⟨⟨Z492,(R (R Z4031 u20 20) u60 60),Z492,Z492⟩,Z1358,(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨⟨Z663,(R Z4151 u60 60),Z663,Z663⟩,(R Z1605 u79 79),Z2375,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R Z1844 u44 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z286,Z3896,Z286,Z286⟩,(R u85 Z1156 85),(R u101 Z1999 101),Z2841⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,(R u85 Z1475 85),Z2251,(R (R Z3259 u123 123) u125 125)⟩,⟨Z719,Z1647,Z2399,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,Z1869,Z2683⟩,⟨⟨Z359,Z3933,Z359,Z359⟩,(R Z1205 u20 20),Z2034,Z2889⟩,⟨⟨(R Z559 u79 79),(R Z4100 u62 62),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1540,Z2269,Z3305⟩,⟨(R u15 Z779 15),Z1726,Z2450,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3992,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1232,Z2060,(R u57 Z2927 57)⟩,⟨⟨Z606,Z4124,Z606,Z606⟩,(R u15 Z1565 15),Z2340,Z3327⟩,⟨Z795,Z1771,Z2482,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,Z1821,(R Z2616 u59 59)⟩,⟨⟨Z184,Z3866,Z184,Z184⟩,(R u85 Z1111 85),(R u37 Z1971 37),Z2814⟩,⟨⟨Z508,Z4041,Z508,Z508⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R Z3208 u125 125)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4156 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1627 u28 28),Z2383,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,Z1850,Z2653⟩,⟨⟨Z291,(R Z3915 u60 60),Z291,Z291⟩,(R u85 Z1166 85),Z2016,Z2855⟩,⟨⟨Z528,(R Z4076 u60 60),Z528,Z528⟩,Z1500,Z2255,Z3293⟩,⟨Z723,(R Z1655 u92 92),Z2409,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),Z2689⟩,⟨⟨Z401,(R Z3938 u62 62),Z401,Z401⟩,Z1216,Z2046,Z2901⟩,⟨⟨(R Z586 u28 28),(R Z4111 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1547,Z2273,Z3309⟩,⟨(R u15 Z783 15),Z1732,(R Z2459 u64 64),Z3569⟩⟩,⟨⟨⟨Z150,Z3810,Z150,Z150⟩,Z1076,(R u101 Z1933 101),(R Z2777 u62 62)⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z614 u92 92),Z4132,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1571,(R Z2354 u62 62),Z3333⟩,⟨Z815,Z1782,Z2486,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u20 20),Z1830,Z2626⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2824⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,(R (R Z1631 u28 28) u64 64),Z2388,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z1854,Z2675⟩,⟨⟨Z300,Z3923,Z300,Z300⟩,(R u85 Z1170 85),Z2022,Z2862⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,Z1512,Z2259,Z3297⟩,⟨(R u15 Z742 15),(R u37 (R u1 Z1666 1) 37),Z2416,Z3517⟩⟩,⟨⟨⟨Z113,Z3778,Z113,Z113⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2693⟩,⟨⟨Z405,Z3948,Z405,Z405⟩,Z1221,Z2051,Z2908⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4115,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u15 Z1556 15),(R u37 Z2285 37),Z3315⟩,⟨(R u15 Z787 15),Z1751,Z2467,Z3575⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2792⟩,⟨⟨Z473,(R Z4013 u62 62),Z473,Z473⟩,Z1305,Z2135,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z618,(R Z4139 u62 62),Z618,Z618⟩,Z1583,Z2362,Z3341⟩,⟨Z819,Z1791,Z2554,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z925,(R Z1840 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z261,Z3884,Z261,Z261⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2837⟩,⟨⟨(R u15 Z517 15),Z4058,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1447,(R (R Z2219 u105 105) u123 123),Z3245⟩,⟨⟨Z700,(R (R Z4165 u60 60) u62 62),Z700,Z700⟩,Z1640,(R u15 Z2392 15),Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1865,Z2679⟩,⟨⟨Z333,Z3929,Z333,Z333⟩,Z1191,Z2028,(R Z2883 u64 64)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1529,Z2265,Z3301⟩,⟨(R u15 Z749 15),(R u101 (R u65 Z1698 65) 101),(R Z2432 u79 79),Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,(R Z3959 u62 62),Z429,Z429⟩,Z1225,Z2055,(R u57 Z2923 57)⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,Z1560,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨Z791,Z1762,Z2471,Z3591⟩⟩,⟨⟨⟨Z176,Z3827,Z176,Z176⟩,(R u21 Z1086 21),Z1957,Z2797⟩,⟨⟨Z478,(R Z4021 u20 20),Z478,Z478⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R u122 Z3092 122)⟩,⟨⟨(R Z643 u5 5),(R Z4145 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1592,Z2369,Z3375⟩,⟨Z823,Z1800,(R Z2563 u58 58),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),Z1814,Z2601⟩,⟨⟨Z181,Z3835,Z181,Z181⟩,(R u85 Z1107 85),(R u37 Z1962 37),Z2811⟩,⟨⟨Z496,(R (R Z4032 u20 20) u62 62),Z496,Z496⟩,(R (R Z1363 u28 28) u59 59),Z2170,(R u57 Z3124 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4152 u62 62),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1606,Z2377,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,Z953,Z1845,Z2647⟩,⟨⟨Z287,Z3899,Z287,Z287⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z2849⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,(R u85 Z1481 85),Z2252,(R (R Z3260 u123 123) u125 125)⟩,⟨Z720,Z1652,(R u15 Z2400 15),Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,Z1870,Z2685⟩,⟨⟨Z377,Z3934,Z377,Z377⟩,Z1213,Z2042,Z2893⟩,⟨⟨(R Z560 u79 79),Z4102,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1541,Z2270,Z3306⟩,⟨(R u15 Z780 15),Z1727,(R (R Z2456 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2753⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R u57 Z1239 57),Z2061,(R u57 Z2928 57)⟩,⟨⟨Z609,Z4128,Z609,Z609⟩,Z1566,Z2342,Z3328⟩,⟨Z796,Z1773,Z2483,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,Z900,Z1822,(R Z2618 u59 59)⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2815⟩,⟨⟨Z509,(R Z4047 u60 60),Z509,Z509⟩,(R Z1367 u59 59),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨Z671,(R Z4157 u60 60),Z671,Z671⟩,(R (R Z1628 u28 28) u64 64),Z2385,Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z957 u20 20),Z1851,Z2659⟩,⟨⟨(R Z296 u69 69),(R Z3916 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),Z2017,Z2856⟩,⟨⟨(R u15 Z529 15),(R Z4077 u62 62),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1501,Z2256,Z3294⟩,⟨(R u15 Z731 15),Z1656,Z2411,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u101 Z1889 101),Z2690⟩,⟨⟨Z402,Z3939,Z402,Z402⟩,Z1217,Z2048,Z2905⟩,⟨⟨(R Z587 u44 44),(R Z4112 u62 62),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1551,Z2275,Z3310⟩,⟨(R u15 Z784 15),Z1735,(R (R Z2460 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨Z154,Z3813,Z154,Z154⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R Z2778 u62 62)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,(R u57 Z1251 57),(R u57 Z2076 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z615 u92 92),Z4133,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u15 Z1572 15),Z2356,Z3335⟩,⟨Z816,Z1785,Z2487,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,Z1834,Z2630⟩,⟨⟨Z192,Z3881,Z192,Z192⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2826⟩,⟨⟨(R u15 Z513 15),Z4052,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2214,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z694,(R Z4162 u60 60),Z694,Z694⟩,(R (R Z1632 u28 28) u64 64),(R u15 Z2389 15),Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1859,Z2676⟩,⟨⟨(R u15 Z305 15),Z3925,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1171 85),Z2023,Z2875⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,Z1517,Z2261,Z3298⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1672 1) 37),Z2420,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3780,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2694⟩,⟨⟨Z406,Z3950,Z406,Z406⟩,Z1222,Z2052,Z2909⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4117,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1557,(R u37 Z2287 37),Z3317⟩,⟨Z788,Z1753,Z2468,Z3577⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1081 21),(R u101 Z1938 101),Z2793⟩,⟨⟨Z474,(R Z4014 u62 62),Z474,Z474⟩,(R Z1309 u28 28),(R (R Z2138 u44 44) u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u15 Z619 15),Z4140,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1584,Z2365,Z3345⟩,⟨Z820,Z1796,Z2557,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,Z930,Z1841,(R Z2643 u113 113)⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z2838⟩,⟨⟨(R u15 Z518 15),(R Z4062 u60 60),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u21 Z1449 21),(R (R Z2220 u105 105) u123 123),Z3246⟩,⟨⟨Z701,(R Z4166 u60 60),Z701,Z701⟩,Z1641,Z2394,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1866,Z2680⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3930,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1196,Z2029,(R Z2884 u64 64)⟩,⟨⟨Z548,(R Z4097 u60 60),Z548,Z548⟩,Z1530,Z2266,Z3302⟩,⟨(R u15 Z750 15),Z1712,Z2435,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),(R Z3982 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,Z2056,(R u57 Z2924 57)⟩,⟨⟨Z598,(R Z4121 u60 60),Z598,Z598⟩,(R u15 Z1561 15),Z2329,Z3322⟩,⟨Z792,Z1763,Z2472,Z3594⟩⟩,⟨⟨⟨Z177,Z3829,Z177,Z177⟩,Z1102,Z1958,Z2799⟩,⟨⟨Z479,(R Z4023 u20 20),Z479,Z479⟩,(R Z1313 u58 58),(R Z2142 u58 58),Z3095⟩,⟨⟨Z650,(R Z4146 u62 62),Z650,Z650⟩,Z1597,Z2370,Z3395⟩,⟨(R Z824 u79 79),Z1801,(R Z2565 u58 58),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),Z1817,Z2613⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2812⟩,⟨⟨Z500,(R Z4033 u20 20),Z500,Z500⟩,(R (R Z1364 u28 28) u59 59),Z2188,(R Z3129 u62 62)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4153,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1609,Z2380,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,Z1848,Z2648⟩,⟨⟨Z288,Z3905,Z288,Z288⟩,(R u85 Z1158 85),Z2009,Z2850⟩,⟨⟨(R u15 Z524 15),Z4070,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u85 Z1487 85),Z2253,Z3291⟩,⟨Z721,(R Z1653 u92 92),(R u15 Z2401 15),Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,(R u37 Z1873 37),Z2686⟩,⟨⟨Z378,Z3936,Z378,Z378⟩,Z1214,Z2043,Z2894⟩,⟨⟨(R Z564 u79 79),Z4104,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1542,Z2271,Z3307⟩,⟨(R u15 Z781 15),Z1728,(R Z2457 u44 44),Z3564⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,(R u85 Z1069 85),(R u37 Z1915 37),Z2765⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z612 u92 92),(R Z4130 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u15 Z1569 15),Z2347,Z3330⟩,⟨Z797,Z1774,Z2484,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1824,(R Z2619 u59 59)⟩,⟨⟨Z186,Z3870,Z186,Z186⟩,Z1128,(R u37 Z1974 37),Z2816⟩,⟨⟨Z510,(R Z4048 u62 62),Z510,Z510⟩,Z1384,(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨Z678,(R Z4158 u62 62),Z678,Z678⟩,(R (R Z1629 u28 28) u64 64),(R u15 Z2386 15),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z959 u20 20),Z1852,(R (R Z2669 u20 20) u60 60)⟩,⟨⟨(R Z297 u69 69),Z3918,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1168 85),Z2019,Z2858⟩,⟨⟨(R u15 Z530 15),Z4078,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1506,Z2257,Z3295⟩,⟨(R u15 Z734 15),(R Z1657 u92 92),Z2413,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3775,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1039 u92 92),(R u101 Z1891 101),Z2691⟩,⟨⟨Z403,Z3942,Z403,Z403⟩,Z1219,Z2049,Z2906⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4113,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1553,Z2276,Z3312⟩,⟨(R u15 Z785 15),Z1749,(R (R Z2461 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨Z156,Z3816,Z156,Z156⟩,(R u21 Z1078 21),(R u101 Z1935 101),Z2790⟩,⟨⟨Z471,(R Z4011 u60 60),Z471,Z471⟩,Z1288,(R u57 Z2080 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z616 u92 92),Z4134,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u15 Z1573 15),Z2358,Z3337⟩,⟨Z817,Z1787,(R u57 Z2490 57),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1837,Z2639⟩,⟨⟨Z193,Z3882,Z193,Z193⟩,(R u21 Z1132 21),(R u101 Z1987 101),Z2829⟩,⟨⟨Z515,Z4054,Z515,Z515⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z697,(R Z4163 u62 62),Z697,Z697⟩,Z1634,Z2390,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,Z1861,Z2677⟩,⟨⟨(R u15 Z308 15),Z3927,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1182,Z2025,(R Z2880 u64 64)⟩,⟨⟨Z542,Z4090,Z542,Z542⟩,(R Z1524 u62 62),Z2263,Z3299⟩,⟨(R u15 Z747 15),(R u37 (R u1 Z1677 1) 37),Z2425,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3782,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),Z2695⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2053,Z2910⟩,⟨⟨Z593,Z4118,Z593,Z593⟩,Z1558,(R u101 Z2304 101),Z3318⟩,⟨Z789,Z1754,Z2469,Z3578⟩⟩,⟨⟨⟨Z173,Z3825,Z173,Z173⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2794⟩,⟨⟨Z475,Z4016,Z475,Z475⟩,(R (R Z1310 u28 28) u58 58),(R Z2139 u44 44),(R u122 Z3089 122)⟩,⟨⟨(R u15 Z621 15),Z4141,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1586,Z2366,Z3351⟩,⟨Z821,Z1797,Z2560,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,Z931,(R Z1842 u44 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1997 101),Z2839⟩,⟨⟨(R u15 Z519 15),(R Z4063 u62 62),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1452 21),(R (R Z2222 u105 105) u123 123),Z3247⟩,⟨⟨Z710,(R Z4167 u62 62),Z710,Z710⟩,Z1642,(R u15 Z2395 15),Z3463⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,Z983,Z1867,Z2681⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3931,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1197,Z2030,(R Z2885 u64 64)⟩,⟨⟨Z554,(R Z4098 u60 60),Z554,Z554⟩,Z1536,Z2267,Z3303⟩,⟨Z777,Z1723,Z2437,Z3530⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2057,(R u57 Z2925 57)⟩,⟨⟨Z600,(R Z4122 u62 62),Z600,Z600⟩,Z1562,Z2330,Z3323⟩,⟨Z793,Z1765,Z2474,Z3598⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2802⟩,⟨⟨Z486,(R Z4024 u20 20),Z486,Z486⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,(R Z1600 u79 79),Z2371,Z3401⟩,⟨(R Z825 u79 79),Z1808,(R Z2567 u58 58),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),Z1818,(R Z2615 u59 59)⟩,⟨⟨Z183,Z3861,Z183,Z183⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2813⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R u122 Z3202 122)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4154,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1620,Z2382,Z3436⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z955,Z1849,Z2650⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,(R u85 Z1159 85),Z2011,Z2853⟩,⟨⟨(R u15 Z525 15),Z4075,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1496 u89 89) u125 125),Z2254,Z3292⟩,⟨Z722,(R Z1654 u92 92),(R u15 Z2402 15),Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1036 u92 92),(R u37 Z1879 37),Z2688⟩,⟨⟨Z400,(R Z3937 u60 60),Z400,Z400⟩,Z1215,Z2045,Z2897⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,Z1546,Z2272,Z3308⟩,⟨(R u15 Z782 15),Z1729,(R (R Z2458 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2766⟩,⟨⟨Z463,Z4004,Z463,Z463⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z613,(R Z4131 u62 62),Z613,Z613⟩,(R u15 Z1570 15),(R Z2353 u62 62),Z3331⟩,⟨Z814,Z1775,Z2485,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1825,(R Z2620 u59 59)⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,Z1129,Z1983,Z2823⟩,⟨⟨Z511,Z4049,Z511,Z511⟩,(R (R Z1388 u89 89) u92 92),Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z681,(R Z4159 u62 62),Z681,Z681⟩,(R Z1630 u64 64),Z2387,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,Z1853,(R (R Z2672 u20 20) u60 60)⟩,⟨⟨(R Z298 u69 69),Z3921,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2020,Z2859⟩,⟨⟨(R u15 Z531 15),Z4081,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1511,Z2258,Z3296⟩,⟨(R u15 Z736 15),(R Z1658 u92 92),Z2414,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u92 92),(R u101 Z1894 101),Z2692⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,Z1220,Z2050,Z2907⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4114,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1554,(R u37 Z2278 37),Z3314⟩,⟨(R u15 Z786 15),Z1750,Z2465,Z3574⟩⟩,⟨⟨⟨Z159,Z3821,Z159,Z159⟩,(R u21 Z1079 21),(R u101 Z1936 101),Z2791⟩,⟨⟨Z472,(R Z4012 u60 60),Z472,Z472⟩,Z1296,Z2117,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z617 u92 92),(R Z4138 u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1580,Z2359,Z3339⟩,⟨Z818,Z1788,Z2541,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3680,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,(R Z1839 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z258,Z3883,Z258,Z258⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2832⟩,⟨⟨Z516,Z4056,Z516,Z516⟩,(R (R Z1393 u89 89) u123 123),(R Z2218 u105 105),(R Z3237 u59 59)⟩,⟨⟨Z698,Z4164,Z698,Z698⟩,Z1635,(R u15 Z2391 15),Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,Z1862,Z2678⟩,⟨⟨(R u15 Z309 15),Z3928,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1190,Z2026,(R Z2881 u64 64)⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,(R Z1525 u62 62),Z2264,Z3300⟩,⟨(R u15 Z748 15),(R u101 (R u65 Z1692 65) 101),(R Z2430 u79 79),Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3783,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1052 21),Z1905,Z2696⟩,⟨⟨(R u1 Z417 1),(R Z3958 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,Z2054,Z2911⟩,⟨⟨Z595,Z4119,Z595,Z595⟩,(R u15 Z1559 15),(R u101 Z2317 101),Z3319⟩,⟨Z790,Z1759,Z2470,Z3579⟩⟩,⟨⟨⟨Z175,Z3826,Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z2796⟩,⟨⟨Z476,(R Z4017 u20 20),Z476,Z476⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),(R u122 Z3090 122)⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1588,Z2367,Z3352⟩,⟨Z822,Z1799,(R Z2562 u58 58),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,Z934,(R Z1843 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z284,Z3895,Z284,Z284⟩,(R u21 Z1145 21),(R u101 Z1998 101),Z2840⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,Z1470,Z2250,(R (R Z3258 u123 123) u125 125)⟩,⟨Z712,Z1646,(R u15 Z2398 15),Z3465⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,Z985,Z1868,Z2682⟩,⟨⟨Z353,Z3932,Z353,Z353⟩,Z1202,Z2031,Z2888⟩,⟨⟨Z558,(R Z4099 u62 62),Z558,Z558⟩,Z1539,Z2268,Z3304⟩,⟨(R u15 Z778 15),Z1724,Z2439,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3986,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,Z2058,(R u57 Z2926 57)⟩,⟨⟨Z604,Z4123,Z604,Z604⟩,(R u15 Z1563 15),Z2336,Z3325⟩,⟨Z794,Z1770,Z2481,Z3602⟩⟩,⟨⟨⟨Z179,Z3832,Z179,Z179⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z2804⟩,⟨⟨Z489,(R Z4025 u20 20),Z489,Z489⟩,Z1341,Z2161,(R u57 Z3117 57)⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R Z1603 u79 79),Z2373,Z3405⟩,⟨(R Z827 u79 79),Z1811,(R Z2590 u113 113),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
