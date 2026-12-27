import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002353) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 105565330604086) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 53332690051105)) (node (node (lf 918828891648401540) (lf 3211553) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 14832771277) (lf 9076843046387410583718)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 1531274456545771588) (lf 62129856946281)) (node (node (lf 10537361555) (lf 3219847) (lf 10537361555) (lf 10537361555)) (lf 35738222026781) (lf 51133398294557) (lf 16577781975))) (node (node (node (lf 4630814725) (lf 141303419248833) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 131954281152576) (lf 15369412773) (lf 15369412773)) (lf 869299194305052832) (lf 1859683)) (node (node (lf 82209907429036952849072140) (lf 3522863) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 5302181903) (lf 1941613)) (node (node (lf 47830433718291) (lf 3178845) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 52232641470535) (lf 141303419347177)) (node (node (lf 103914654638229) (lf 85771570872336) (lf 103914654638229) (lf 103914654638229)) (lf 95509714816837451367415836) (lf 105181121531399715324264476) (lf 8523833435))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 138552693194836) (lf 15503581351) (lf 15503581351)) (lf 125358017388676) (lf 13134550210374361710628)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 118207768879239) (lf 3342691) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711974) (lf 9076798001593970114710) (lf 2056437)) (node (node (lf 14966546583) (lf 1245208) (lf 14966546583) (lf 14966546583)) (lf 139100905906333) (lf 8265136760400524181660) (lf 14020088513050138345532))) (node (node (node (lf 84122371432583) (lf 3277079) (lf 84122371432583) (lf 84122371432583)) (node (lf 96768164659336) (lf 131956831289446) (lf 96768164659336) (lf 96768164659336)) (lf 181425459019852) (lf 57731273252903)) (node (node (lf 29139004497941) (lf 3260741) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 1728595) (lf 13503521126143398363182)) (node (node (lf 1261021641035644936) (lf 3211631) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124083) (lf 8255168603) (lf 2007269)) (node (node (lf 53330676293657) (lf 125354795368476) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 123710025162959) (lf 1720444884832075870)))) (node (node (node (node (lf 1106053) (lf 17249067233) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (lf 1441187619047702576) (lf 1585320401457250336)) (node (node (lf 96216999387271) (lf 3227941) (lf 96216999387271) (lf 96216999387271)) (lf 3020201997) (lf 15906480325) (lf 62129454243941)) (node (node (lf 99516071190661) (lf 3375445) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 1531274456545656852) (lf 62129722695761)) (node (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (lf 68723570860061) (lf 53332555767837) (lf 17248985305))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 1753174) (lf 125905692565637) (lf 125905692565637)) (lf 1153027620231053472) (lf 15436906723)) (node (node (lf 97317584773263) (lf 3326257) (lf 97317584773263) (lf 97317584773263)) (lf 4228259887) (lf 16040730831) (lf 68727060930637)) (node (node (lf 47832446984211) (lf 3342685) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136010772) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 8117288054694580748428) (lf 1179664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 121510733455517) (lf 16980599003))) (node (node (node (lf 11208302727) (lf 3293449) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 126458199326806) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883271) (lf 130307766132901)) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 12396716465226540220432) (lf 1135039063399170220)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 15101272279) (lf 2056439)) (node (node (lf 999903581619568782) (lf 125354526933016) (lf 999903581619568782) (lf 999903581619568782)) (lf 9298010295745849426076) (lf 53332690034775) (lf 139105067180221))) (node (node (node (lf 9731907717) (lf 3424537) (lf 9731907717) (lf 9731907717)) (node (lf 127555161342088) (lf 139654083887216) (lf 127555161342088) (lf 127555161342088)) (lf 14631420108) (lf 13208364209916567371814)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 6107619411) (lf 140203907735759)) (node (node (lf 119307817394327) (lf 3408241) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550665754) (lf 14967087323) (lf 16980549845)) (node (node (lf 10805813393) (lf 139648446742556) (lf 10805813393) (lf 10805813393)) (lf 140200686117047) (lf 15101321423) (lf 14093884496544365527102)))) (node (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (lf 1441187618913386528) (lf 141302345474265)) (node (node (lf 11745222791) (lf 3309863) (lf 11745222791) (lf 11745222791)) (lf 11879686309) (lf 15906480269) (lf 15638257893)) (node (node (lf 117108525670533) (lf 3490133) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 119311307415701) (lf 13577312605488510992432)) (node (node (lf 51129505521685) (lf 3359103) (lf 51129505521685) (lf 51129505521685)) (lf 35738221912093) (lf 68725718556749) (lf 140753999134936))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 1966192) (lf 30239724199943) (lf 30239724199943)) (lf 55531042021381) (lf 59930162520133)) (node (node (lf 7674638256168252850316) (lf 3424565) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 13893165199) (lf 13429788193594314162220)) (node (node (lf 10256777044238822162438) (lf 3408225) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1098981675319574692) (lf 135804250415303) (lf 1007715)) (node (node (lf 10805797015) (lf 125353990062096) (lf 10805797015) (lf 10805797015)) (lf 106115557138589) (lf 123709890928797) (lf 16846119099))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 11879637157) (lf 125359358771296) (lf 11879637157) (lf 11879637157)) (lf 118211393151111) (lf 9003074085041039229092)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 132506252353741) (lf 62129856897103)) (node (node (lf 118209782145159) (lf 3408231) (lf 118209782145159) (lf 118209782145159)) (lf 855784546461073558) (lf 123709622493337) (lf 2056419)) (node (node (lf 18143888220177) (lf 139648178307096) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 69825498701903) (lf 9445872513900345131228))) (node (node (node (lf 9887797121270329483268) (lf 3195163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483375) (lf 7315529805) (lf 128108608413863)) (node (node (lf 46732801122309) (lf 3342663) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 14295916691) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325107) (lf 14698569883) (lf 16443416757)) (node (node (lf 12953329817) (lf 116560312827956) (lf 12953329817) (lf 12953329817)) (lf 12819325111) (lf 17114587355) (lf 141304358756543)))) (node (node (node (node (lf 4630585349) (lf 141304224555201) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 117660629778496) (lf 12148121765) (lf 12148121765)) (lf 106115557105825) (lf 9445746397716005191840)) (node (node (lf 44531361882121) (lf 3244331) (lf 44531361882121) (lf 44531361882121)) (lf 12684992677) (lf 6376005711) (lf 16175145189)) (node (node (lf 7822122132367603810436) (lf 3424599) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834773) (lf 9002984002601856041108) (lf 132507192107241)) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 2056315))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368627269638) (lf 123159530176596) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 117111747289221) (lf 57731139018789)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 1712209) (lf 139104396091597)) (node (node (lf 10268893319) (lf 3514795) (lf 10268893319) (lf 10268893319)) (lf 1098981675319459988) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 14966595735) (lf 85772107743256) (lf 14966595735) (lf 14966595735)) (lf 139101174472861) (lf 139103053717709) (lf 68727731888189))) (node (node (node (lf 13745036271623) (lf 3522833) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637733513) (lf 126459138850916) (lf 15637733513) (lf 15637733513)) (lf 126458200121478) (lf 9003074085041038983332)) (node (node (lf 29139004465171) (lf 3522881) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 1080987069898670284) (lf 62129856700463)) (node (node (lf 18143619768329) (lf 3539303) (lf 18143619768329) (lf 18143619768329)) (lf 1107989974220062870) (lf 6376104027) (lf 1859763)) (node (node (lf 53328528777233) (lf 1277980) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672815) (lf 12913288357932669026382) (lf 9335178535360133824700))) (node (node (node (lf 112710479126669) (lf 3391773) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 5167947789) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 981902380739747986) (lf 1080995317645164718)) (node (node (lf 972865490711117960) (lf 3539315) (lf 972865490711117960) (lf 972865490711117960)) (lf 16845856923) (lf 53332555817045) (lf 2023607)) (node (node (lf 15101075617) (lf 126455917625396) (lf 15101075617) (lf 15101075617)) (lf 140200551833775) (lf 17114587343) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 1490998) (lf 123705863938193) (lf 123705863938193)) (lf 35738356260913) (lf 1585320401457348688)) (node (node (lf 918828892453707908) (lf 3293473) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702989) (lf 15906513101) (lf 9076870068535266164902)) (node (node (lf 86321931657349) (lf 3244369) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 1531274456545771540) (lf 62129856946257)) (node (node (lf 12550643867) (lf 3375485) (lf 12550643867) (lf 12550643867)) (lf 68723839311931) (lf 68725718605853) (lf 16577781943))) (node (node (node (lf 9463472261) (lf 9482770506746634698944) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 138551351017536) (lf 15369281669) (lf 15369281669)) (lf 1153027620231151792) (lf 6913040483)) (node (node (lf 82209907429036952849072136) (lf 3178801) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488437388) (lf 7449862223) (lf 68727060930661)) (node (node (lf 30238247673863) (lf 3195229) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 141303419347121)) (node (node (lf 121506840682645) (lf 98965710602256) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187765) (lf 123709890978005) (lf 8523833403))) (node (node (node (lf 4765048839) (lf 3178761) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 139652204838996) (lf 12282290311) (lf 12282290311)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 12013707411) (lf 3522871) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 3375461) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 123709622509781) (lf 2007267)) (node (node (lf 855771900466610318) (lf 116558433779736) (lf 855771900466610318) (lf 855771900466610318)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 1711436585126035516))) (node (node (node (lf 9731907719) (lf 3293463) (lf 9731907719) (lf 9731907719)) (node (lf 127555161342116) (lf 138553901154406) (lf 127555161342116) (lf 127555161342116)) (lf 1695949) (lf 61029808365639)) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 5839167571) (lf 140203907735783)) (node (node (lf 1261025489527685128) (lf 3285391) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8254890043) (lf 6376087579) (lf 2007253)) (node (node (lf 53330676293649) (lf 126454307012636) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 140202833862871) (lf 1720444884832075838)))) (node (node (node (node (lf 1204357) (lf 17249067201) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 125356540198966) (lf 123708011454609) (lf 123708011454609)) (lf 1441187619047702560) (lf 1585320401323032608)) (node (node (lf 113809185431687) (lf 3326245) (lf 113809185431687) (lf 113809185431687)) (lf 7315234853) (lf 13758931085) (lf 1621357445551800420)) (node (node (lf 117108257235077) (lf 3391829) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 119311307530389) (lf 62129722695729)) (node (node (lf 981886983818403986) (lf 3473789) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 68725987057741) (lf 17248887001))) (node (node (node (lf 10000375941) (lf 3227907) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1835104) (lf 125906229436549) (lf 125906229436549)) (lf 1153027620096835744) (lf 1876069)) (node (node (lf 114910844559503) (lf 3309875) (lf 114910844559503) (lf 114910844559503)) (lf 7449485359) (lf 14027448463) (lf 68727060930605)) (node (node (lf 47832446984199) (lf 3211615) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995733) (lf 119311441748167) (lf 9445818464107209818288)) (node (node (lf 8117414157133615939732) (lf 116557896908816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 139103053766813) (lf 16980598971))) (node (node (node (lf 13355786375) (lf 3326217) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 131955757547606) (lf 127005338427527) (lf 127005338427527)) (lf 1468220762757849094) (lf 128108474179749)) (node (node (lf 12013756563) (lf 3277119) (lf 12013756563) (lf 12013756563)) (lf 35737416622097) (lf 132506252353743) (lf 1135037413527748780)) (node (node (lf 12282159239) (lf 3506533) (lf 12282159239) (lf 12282159239)) (lf 105015642841255) (lf 123709622509721) (lf 2023651)) (node (node (lf 999903581619536014) (lf 126454038577176) (lf 999903581619536014) (lf 999903581619536014)) (lf 1564735) (lf 69825498701915) (lf 141304224653501))) (node (node (node (lf 10268778629) (lf 3490073) (lf 10268778629) (lf 10268778629)) (node (lf 127555161325704) (lf 139654889193596) (lf 127555161325704) (lf 127555161325704)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 29139004465157) (lf 3227975) (lf 29139004465157) (lf 29139004465157)) (lf 16174686381) (lf 5839151123) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 3457393) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 16846135515) (lf 16980549813)) (node (node (lf 12953329821) (lf 100067638165556) (lf 12953329821) (lf 12953329821)) (lf 12953575599) (lf 17114603743) (lf 141304358985919)))) (node (node (node (node (lf 872488965) (lf 17249050865) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 139650191573046) (lf 55528894275589) (lf 55528894275589)) (lf 106115691421857) (lf 123709890961569)) (node (node (lf 13892706439) (lf 3326247) (lf 13892706439) (lf 13892706439)) (lf 12685025453) (lf 8707854109071898083468) (lf 16175145191)) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (lf 837769598330101906) (lf 9003002018649834406084) (lf 13577312605488510795824)) (node (node (lf 51131384602653) (lf 3383707) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311917) (lf 68725718556701) (lf 135256306680024))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 2064508) (lf 56628540203047) (lf 56628540203047)) (lf 1459212463857246212) (lf 59930162520101)) (node (node (lf 7674638256168252850312) (lf 3473717) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 16040845519) (lf 139104396091621)) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (lf 1098981675319574676) (lf 119311441649815) (lf 1007699)) (node (node (lf 10805797007) (lf 126453501706256) (lf 10805797007) (lf 10805797007)) (lf 139101174472885) (lf 139103322218701) (lf 1144052860663316666))) (node (node (node (lf 13356032135) (lf 3293455) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 126458870415456) (lf 11208532105) (lf 11208532105)) (lf 127008023044231) (lf 8707908163813707907236)) (node (node (lf 15944596496403) (lf 3440961) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 7896026202252887867526) (lf 3424615) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1107989974220161190) (lf 14564368537) (lf 2056403)) (node (node (lf 35736342732825) (lf 98966515908636) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956087) (lf 69825364451415) (lf 9445872513900345131196))) (node (node (node (lf 86321394720901) (lf 3244315) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 5436448781) (lf 131407143526599)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16174817457) (lf 14698602707) (lf 131407143362735)) (node (node (lf 972865490711134356) (lf 3391859) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819325083) (lf 16846119067) (lf 2089207)) (node (node (lf 15100813465) (lf 117659824472116) (lf 15100813465) (lf 15100813465)) (lf 140200551866551) (lf 140202699579599) (lf 9445881521099734106334)))) (node (node (node (node (lf 2483134469) (lf 17248952545) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 123158187999296) (lf 11611185285) (lf 11611185285)) (lf 141300197728433) (lf 9445746397716005126304)) (node (node (lf 44533509398541) (lf 3260715) (lf 44533509398541) (lf 44533509398541)) (lf 11611185293) (lf 7449747535) (lf 16175145189)) (node (node (lf 7822230220957683957892) (lf 3473751) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 29140480991253) (lf 9003002017000365523092) (lf 141303419363565)) (node (node (lf 85837127663780156267462668) (lf 3506559) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723570810909) (lf 105181121531399715726983196) (lf 8523849851))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 125358553464916) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 125907840311429) (lf 59930162274341)) (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 12282175639) (lf 3539297) (lf 12282175639) (lf 12282175639)) (lf 1499191) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 14966841505) (lf 98966247473176) (lf 14966841505) (lf 14966841505)) (lf 103915996946589) (lf 121510330736797) (lf 1711436586065690716))) (node (node (node (lf 13745036271621) (lf 3391763) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879620745) (lf 131956697071716) (lf 11879620745) (lf 11879620745)) (lf 647245) (lf 1892455)) (node (node (lf 46731190509587) (lf 3547567) (lf 46731190509587) (lf 46731190509587)) (lf 12953460911) (lf 1080978823360118928) (lf 69826438291535)) (node (node (lf 10330320810210796666888) (lf 3211625) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653868811560468630) (lf 6241869907) (lf 1728691)) (node (node (lf 53330676293661) (lf 116558702215196) (lf 53330676293661) (lf 53330676293661)) (lf 11732696719620923932718) (lf 123710025195735) (lf 9445872510601273245884))) (node (node (node (lf 112711552868493) (lf 3440925) (lf 112711552868493) (lf 112711552868493)) (lf 12483674284) (lf 7315628109) (lf 9076870068535266394310)) (node (node (lf 117108257235091) (lf 3293515) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 1744981) (lf 1144046262788145326)) (node (node (lf 1270064574820999186) (lf 3252619) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 9224227824150620029082) (lf 68725987057755) (lf 17114783975)) (node (node (lf 88521223381137) (lf 131953475846196) (lf 88521223381137) (lf 88521223381137)) (lf 17114325175) (lf 9371954918371161194702) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 155655) (lf 141304359002305) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (lf 35738356260897) (lf 12986944728738600452128)) (node (node (lf 1216014783430647814) (lf 3178789) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7315267629) (lf 14027432077) (lf 9076870067985174806694)) (node (node (lf 99516339658901) (lf 3293521) (lf 99516339658901) (lf 99516339658901)) (lf 11289668611578937106450) (lf 1531270608053633044) (lf 62129856946225)) (node (node (lf 14698127515) (lf 3391869) (lf 14698127515) (lf 14698127515)) (lf 33539064504349) (lf 53332555767885) (lf 16577650871))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 139650862661696) (lf 99517413499013) (lf 99517413499013)) (lf 1153027620231151776) (lf 194620404039779)) (node (node (lf 82209907429036952849055752) (lf 3211569) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433647) (lf 14027448519) (lf 62129722662989)) (node (node (lf 47830433718279) (lf 3277149) (lf 47830433718279) (lf 47830433718279)) (lf 1387137825643986964) (lf 1540282755446358038) (lf 9445818464107210014928)) (node (node (lf 121508719730837) (lf 100065222246416) (lf 121508719730837) (lf 121508719730837)) (lf 106115557187741) (lf 123709890977949) (lf 8255135803))) (node (node (node (lf 9597689991) (lf 3211529) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (lf 56630687948871) (lf 13134568226422339960868)) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 62128917192721) (lf 1135039063399366860)) (node (node (lf 12282159251) (lf 3391845) (lf 12282159251) (lf 12282159251)) (lf 1396146124410372118) (lf 14564384981) (lf 2007251)) (node (node (lf 999887088542466190) (lf 117657945423896) (lf 999887088542466190) (lf 999887088542466190)) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 141304224768237))) (node (node (node (lf 10268778631) (lf 3375385) (lf 10268778631) (lf 10268778631)) (node (lf 1044931881714614408) (lf 139653412798566) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1794253) (lf 61029808136231)) (node (node (lf 29138736029701) (lf 3342661) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849681) (lf 6107603027) (lf 132507192058063)) (node (node (lf 1261025489527668744) (lf 3342703) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341787) (lf 6107586587) (lf 2007221)) (node (node (lf 10625612834976674545680) (lf 131951865233436) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 106115691372719) (lf 15101321431) (lf 1720444884831944766)))) (node (node (node (node (lf 1204359) (lf 141304358904033) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 126456051843126) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208975238779502624) (lf 141302345490649)) (node (node (lf 11745239183) (lf 3211559) (lf 11745239183) (lf 11745239183)) (lf 7315365933) (lf 15906611405) (lf 197919610052710)) (node (node (lf 117110136316053) (lf 3424597) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 121510599237829) (lf 62129454063665)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 53332555702301) (lf 1153056760913527000))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049348) (lf 1867876) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1613893) (lf 59930430972003)) (node (node (lf 6493974569610265067656) (lf 3375413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 14966972615) (lf 68726792429645)) (node (node (lf 10256632912558071889926) (lf 3318163) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103915996881045) (lf 122610110881991) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939724) (lf 117657408552976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 123709890928845) (lf 17114816731))) (node (node (node (lf 11208351879) (lf 3178765) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 138552827412566) (lf 127005875298439) (lf 127005875298439)) (lf 1468229558850871302) (lf 130307497435301)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 123709085573265) (lf 1957999)) (node (node (lf 14429642887) (lf 3539301) (lf 14429642887) (lf 14429642887)) (lf 100617327796375) (lf 14564384921) (lf 2023635)) (node (node (lf 999903581216882830) (lf 131951596797976) (lf 999903581216882830) (lf 999903581216882830)) (lf 35738356244535) (lf 53332690001999) (lf 141304224522429))) (node (node (node (lf 10268844169) (lf 3522841) (lf 10268844169) (lf 10268844169)) (lf 385069) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 46731190509573) (lf 3260743) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 14430150867) (lf 132507191861423)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (lf 12685107355) (lf 16846151899) (lf 16443547861)) (node (node (lf 15100813469) (lf 105565196386356) (lf 15100813469) (lf 15100813469)) (lf 140200686117039) (lf 140202699612375) (lf 141304358887647)))) (node (node (node (node (lf 1409359877) (lf 17249050849) (lf 1409359877) (lf 1409359877)) (node (lf 1315079681447600132) (lf 1572928) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 141300197744829) (lf 141302345441441)) (node (node (lf 13892968591) (lf 3162411) (lf 13892968591) (lf 13892968591)) (lf 11879686285) (lf 1695823) (lf 16175145191)) (node (node (lf 117110136283269) (lf 3359063) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 8117540287063797563540) (lf 13577312605488242360368)) (node (node (lf 51131384569877) (lf 3408255) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311901) (lf 68725718491165) (lf 140753999036632))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137479) (lf 2080894) (lf 56628540137479) (lf 56628540137479)) (lf 1459221259950268420) (lf 55531981545509)) (node (node (lf 7674638256168252833928) (lf 3506485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957943850287122137102) (lf 16040714383) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 3473761) (lf 100615582834835) (lf 100615582834835)) (lf 1098977826827436180) (lf 122609976533143) (lf 1007667)) (node (node (lf 10805764239) (lf 131951059927056) (lf 10805764239) (lf 10805764239)) (lf 106115557073053) (lf 123709890863261) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3326223) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637129) (lf 131956428636256) (lf 11879637129) (lf 11879637129)) (lf 117661570228358) (lf 9003056068993060733092)) (node (node (lf 29138736029715) (lf 3473729) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 132505178579089) (lf 69826572574799)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 1107989974220161174) (lf 15101272217) (lf 2056371)) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 69825364418639) (lf 9445872513900345000124))) (node (node (node (lf 95117487743109) (lf 3277083) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 6241755205) (lf 131407143526567)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686353) (lf 14430134419) (lf 140203773255855)) (node (node (lf 972861642219094152) (lf 3424627) (lf 972861642219094152) (lf 972861642219094152)) (lf 16845889723) (lf 9224371956933029675162) (lf 2023655)) (node (node (lf 12953329809) (lf 123157382692916) (lf 12953329809) (lf 12953329809)) (lf 17114325179) (lf 14967038159) (lf 9445881521099734106302)))) (node (node (node (node (lf 2483200005) (lf 17248952513) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 125357211287616) (lf 15369347237) (lf 15369347237)) (lf 141300197728417) (lf 9445746397715736690848)) (node (node (lf 44532435656713) (lf 3309867) (lf 44532435656713) (lf 44532435656713)) (lf 15906218149) (lf 6375989319) (lf 1908965)) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 9003002018649834291348) (lf 132507192107185)) (node (node (lf 85837127663781805736230924) (lf 3539327) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 105181121531399715726917660) (lf 8389615707))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 126458065109076) (lf 12282355879) (lf 12282355879)) (lf 125908377182341) (lf 13134568226422340206660)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 53331750412305) (lf 132507057627309)) (node (node (lf 14429659287) (lf 3195235) (lf 14429659287) (lf 14429659287)) (lf 34638307680295) (lf 9076770979996205891734) (lf 1666398938913718322)) (node (node (lf 10403111055) (lf 100065759117336) (lf 10403111055) (lf 10403111055)) (lf 139100905971885) (lf 139103053717661) (lf 1711436586065690684))) (node (node (node (lf 1188959098322862084) (lf 3522835) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815461) (lf 138553766936676) (lf 15637815461) (lf 15637815461)) (lf 745549) (lf 61029942616135)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (lf 11879702673) (lf 1080987069898670224) (lf 69826438291503)) (node (node (lf 10330320810210796666888) (lf 3228009) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 8255152219) (lf 9224480056518695862450)) (node (node (lf 35736342700049) (lf 117658213859356) (lf 35736342700049) (lf 35736342700049)) (lf 11732696719070832541742) (lf 140202833862875) (lf 2089087))) (node (node (node (lf 95118293049477) (lf 3490077) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 7315496973) (lf 9076870068535266394278)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 51132995624981) (lf 1144045712428351662)) (node (node (lf 1270064576834273307) (lf 3449251) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1548349) (lf 53332555816989) (lf 17114783959)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 17114325167) (lf 1843297) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 141838207991812) (lf 17249067249) (lf 141838207991812) (lf 141838207991812)) (node (lf 123705863905425) (lf 117659958689846) (lf 123705863905425) (lf 123705863905425)) (lf 35738356162593) (lf 1585320401457348640)) (node (node (lf 9731956871) (lf 3195173) (lf 9731956871) (lf 9731956871)) (lf 4094009381) (lf 14832738501) (lf 1908841)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 12544200348022960848916) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 68725987057749) (lf 16577798361))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595480224) (lf 15504023779)) (node (node (lf 88520417992841) (lf 3309873) (lf 88520417992841) (lf 88520417992841)) (lf 3288719399) (lf 14966989007) (lf 62129722662957)) (node (node (lf 47832447000599) (lf 3293533) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 9445818464107210014896)) (node (node (lf 6936696433977169445004) (lf 105562780467216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 139103053766869) (lf 17114833147))) (node (node (node (lf 10134560903) (lf 3227913) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 125358687682646) (lf 15503515783) (lf 15503515783)) (lf 47834057990151) (lf 130307766132933)) (node (node (lf 12013723795) (lf 3178813) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 1080994217999302828)) (node (node (lf 14429642899) (lf 3424613) (lf 14429642899) (lf 14429642899)) (lf 1396149973036613654) (lf 119311441764505) (lf 2007219)) (node (node (lf 999903581619568790) (lf 123155503644696) (lf 999903581619568790) (lf 999903581619568790)) (lf 9298023808194401632412) (lf 1826911) (lf 141304224768189))) (node (node (node (lf 84122371432581) (lf 3408153) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554490237064) (lf 138554572243056) (lf 127554490237064) (lf 127554490237064)) (lf 1794255) (lf 13208364209916567371846)) (node (node (lf 46730922074117) (lf 3162439) (lf 46730922074117) (lf 46730922074117)) (lf 12953460909) (lf 5704933395) (lf 132507192058031)) (node (node (lf 119307280507029) (lf 3375473) (lf 119307280507029) (lf 119307280507029)) (lf 8254873627) (lf 8255135771) (lf 16980549861)) (node (node (lf 10805813401) (lf 138548935098396) (lf 10805813401) (lf 10805813401)) (lf 12953575607) (lf 140202833862863) (lf 1720444884026638398)))) (node (node (node (node (lf 9798992004) (lf 141304358904001) (lf 9798992004) (lf 9798992004)) (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 1441187619047604256) (lf 123710025179297)) (node (node (lf 13892722831) (lf 3227943) (lf 13892722831) (lf 13892722831)) (lf 7315234829) (lf 14832738445) (lf 15638257893)) (node (node (lf 99516339626117) (lf 3473749) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 121510599237781) (lf 13577312605488510992464)) (node (node (lf 33537319477269) (lf 3539325) (lf 33537319477269) (lf 33537319477269)) (lf 68723839311925) (lf 68725987057693) (lf 140753999134952))) (node (node (node (lf 11074183301) (lf 3260675) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1884262) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 57731139264549)) (node (node (lf 7674566190327676371080) (lf 3391797) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 16040714439) (lf 68726792429613)) (node (node (lf 10256777027746147745798) (lf 3375457) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 846776247694688404) (lf 122610110881943) (lf 9445818463007429755056)) (node (node (lf 8117414157133615890572) (lf 123154966773776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138605) (lf 139103322218709) (lf 17114816699))) (node (node (node (lf 11208417415) (lf 3244301) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 139652339056726) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127008023109831) (lf 9003074085041039229124)) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 132505178595473) (lf 69826572574823)) (node (node (lf 14429905047) (lf 3359079) (lf 14429905047) (lf 14429905047)) (lf 105015642742935) (lf 15101272277) (lf 2023603)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 69825498701911) (lf 139104127525053))) (node (node (node (lf 684626317392527492) (lf 3162395) (lf 684626317392527492) (lf 684626317392527492)) (lf 483373) (lf 6241787981) (lf 131407277777095)) (node (node (lf 46732801187861) (lf 3293511) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 14698586323) (lf 140203773452495)) (node (node (lf 119307280490633) (lf 3539313) (lf 119307280490633) (lf 119307280490633)) (lf 16845873339) (lf 14967070875) (lf 16443547829)) (node (node (lf 10805780625) (lf 1474612) (lf 10805780625) (lf 10805780625)) (lf 17114341567) (lf 14967070935) (lf 141304358887615)))) (node (node (node (node (lf 2483101701) (lf 17249050817) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069726666756) (lf 116561118134336) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 141300197744817) (lf 9445746397716005191888)) (node (node (lf 927837190414786694) (lf 3195179) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 5436465223) (lf 1908967)) (node (node (lf 6641530511650192507012) (lf 3408215) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 9003002018649834406036) (lf 13577312604388730732592)) (node (node (lf 85837127537679366701088780) (lf 3441023) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33538661785629) (lf 105181121531399715726983244) (lf 140753864818904))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1324087980348203014) (lf 117661971955796) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 8781650092566125265038) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 3490145) (lf 118207768879251) (lf 118207768879251)) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 12819112087) (lf 139647641436176) (lf 12819112087) (lf 12819112087)) (lf 139101174472877) (lf 139103322218653) (lf 68727732019293))) (node (node (node (lf 1122313) (lf 3457297) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 139653010145376) (lf 15637815463) (lf 15637815463)) (lf 126457663250566) (lf 9003074083391570215076)) (node (node (lf 46730922074131) (lf 3506497) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (lf 1107986125593821334) (lf 1008925627905638552) (lf 1859795)) (node (node (lf 35736342732817) (lf 105563585773596) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705591) (lf 12913153249393756520526) (lf 9445872513899808129212))) (node (node (node (lf 95118293082253) (lf 3375389) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 7315497029) (lf 127008828350631)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 14698569875) (lf 1144046262788341966)) (node (node (lf 972865490711134344) (lf 3506547) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550824091) (lf 1810525) (lf 2023639)) (node (node (lf 15100813457) (lf 125356405981236) (lf 15100813457) (lf 15100813457)) (lf 12819292335) (lf 17114587351) (lf 9445881521099733975230)))) (node (node (node (node (lf 4630683653) (lf 17248821441) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 126456722931776) (lf 12148056197) (lf 12148056197)) (lf 141300197630113) (lf 9445746396616225063072)) (node (node (lf 44533509398537) (lf 3326251) (lf 44533509398537) (lf 44533509398537)) (lf 15906349229) (lf 7449731143) (lf 1974505)) (node (node (lf 30238247673875) (lf 3539287) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 1761367) (lf 141303419363505)) (node (node (lf 103914386186389) (lf 83572547584016) (lf 103914386186389) (lf 103914386186389)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 8389615675))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 131955623329876) (lf 11745419399) (lf 11745419399)) (lf 116561924366468) (lf 13134568226422340206628)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 62127843434513) (lf 139104127590605)) (node (node (lf 100615582834823) (lf 3309923) (lf 100615582834823) (lf 100615582834823)) (lf 30239992635415) (lf 9076798002144061472918) (lf 2023669)) (node (node (lf 12819062935) (lf 105563317338136) (lf 12819062935) (lf 12819062935)) (lf 139100905971869) (lf 139103053652125) (lf 1711436586065559612))) (node (node (node (lf 1188963496369373188) (lf 3178773) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637717129) (lf 139653278580836) (lf 15637717129) (lf 15637717129)) (lf 745551) (lf 61029942616103)) (node (node (lf 15944596496389) (lf 3227973) (lf 15944596496389) (lf 15944596496389)) (lf 16174686383) (lf 1080987069898653840) (lf 69826438094895)) (node (node (lf 1261025489527685140) (lf 3342701) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228358203) (lf 6376087635) (lf 2072821)) (node (node (lf 53328528744465) (lf 123155772080156) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405495) (lf 15101321435) (lf 69827243532351))) (node (node (node (lf 774704907479523460) (lf 3522845) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 14027432133) (lf 8781695141208057757862)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 51132995510293) (lf 1974385)) (node (node (lf 1270064576834265106) (lf 3187075) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738222026805) (lf 68725718605909) (lf 17114783927)) (node (node (lf 123705863938201) (lf 139650057355316) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751548590) (lf 53332690051153) (lf 17249067261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29b622285cd0a45 0xd461a8874f06b1 0xd66434897d1265 0xcbe19787470671) (w 0x89608782250776 0xcba499c30706a9 0x1f92537c10f043e 0x138c2924a718f36)) (q (w 0x1eec399850094e7 0xf8c1f6827a94eb 0x29de39987e487c7 0x25a453cc9871289) (w 0x210448a852894f7 0x29fe0b18a7d90ca 0x1f5e3ed87410fad 0xbec3edc0e90645))) (q (q (w 0x1df42f985369503 0x2a164c989149507 0x2194543c9931171 0xbec0af83431513) (w 0x2612546c0e91517 0x2a464988a8f930e 0x2a563038a938f76 0x196254bc6ad0b16)) (q (w 0x85a329c6530e86 0x1c4128827110a 0x1d3c3ac867c8cb3 0x2a6e093815e9533) (w 0x1fca54ec6cf0fc5 0x219254fc74d0ea6 0x1cd41a14aa1950a 0x2304552c7e51547)))) (q (q (q (w 0x247441d883d132e 0x1cec2924aa79232 0x2aae07f800e9553 0x2ab628985170062) (w 0x145628e87450a29 0x1da43e887530a2d 0x2abe17d83428a3b 0x1da4558c7a70fa1)) (q (w 0x2ad627185029567 0x2ade09e877d0a75 0x3e455cc109001d 0x2af64c989909577) (w 0x4e40074abf9306 0x1cc561c1331583 0x14e43a6853e958b 0x14fe39f83328a73))) (q (q (w 0x1eec563ca8f12d1 0x3841914ac98e1e 0x2b3639d838d1597 0x2ac63af87ff1561) (w 0x5da567c7490fa1 0xfac13d4ad183e6 0x7c40bb43eb87c2 0x2b56311866695a7)) (q (w 0x270456bc553144d 0x2b6e2aa8a2a95b3 0x261c43c4add9382 0x1f5256fc93110f3) (w 0x2422570c7a7100a 0x2b9648a8ae39326 0x2b9e458897d10f5 0x1cf218fc31f033a))))) (q (q (q (q (w 0x23424b8c84112e2 0x1ffc5114ae9930e 0x205c5124aeb9016 0x1e52575caeb14d6) (w 0x23d23cbc7970e7e 0x1e9c3ea4aed9302 0xecc3b58ae095df 0x2bce4c9892e95e3)) (q (w 0x2bde3048af59322 0x1e3257cc75f0f19 0xff413d4afb8ec6 0x2bfe4be88b095fb) (w 0x1822580c92f0c11 0x2c0e46b883d126e 0x5dc0f98ad31435 0x25544b6891a960b))) (q (q (w 0x2c2654388ac960f 0x2c2e1f783e71425 0xd52586c3fb06a1 0x242a587c77f07f6) (w 0x2c4e4988b11930e 0x245258ac69d1439 0x24c43054af395e6 0x148a58bc90b1072)) (q (w 0x26443f34b1995e6 0x2c764978b1b9082 0x235c58fc939126d 0x2c8e57488ae9643) (w 0xd9e2b3836702fd 0x159e5128b0f1401 0x1e42592c79b0fc1 0x25f44864b278ebe)))) (q (q (q (w 0x674283887b1653 0x20f445a83249657 0x179429d4b2d9222 0x2cc639987e0965f) (w 0x103a599c79b0fc5 0x1f4a59ac83d11ae 0x2cd449b4b378f4e 0x2c0c2084b358c16)) (q (w 0x2cee10c827a9673 0x1e6c59ec3d30fc9 0x2d061238054967f 0x21c25a1c993119d) (w 0x233c20748719302 0x2d1e4c88841168b 0x264c4c14b498fc6 0x2d3654388ce9697))) (q (q (w 0x276a5a7c1e70385 0x5c25a8c9d3021a 0xb9c13d4b5383ce 0x2d5e179842a96ab) (w 0xc925acc1e70389 0x1ffc51a4b5b85f6 0x27ba5afca3316bb 0x2d8e5138b61821a)) (q (w 0x253c5b2c99312cd 0x1d943af89fc96cf 0x2dae35987d696d3 0x103a431c83310c5) (w 0x20f443e4b6d969a 0x2dbe179872690fb 0x23ea5b8c2210661 0x9cc230889d125a)))))) (q (q (q (q (q (w 0x2dd63bb879096e7 0x90c1ab4b779452 0x2dee3bc879096f3 0xcca5bec76513dd) (w 0x2e060808b7f8616 0x108a5c1c101001d 0x8641974b8585e6 0x2e261d987d4970f)) (q (w 0xfbc2144b8b8ed6 0x20dc44f4b8d83e2 0x1d1429e489f84e6 0x2e462768516971f) (w 0x148a5c9c77f06a9 0x90c1a84b9594ee 0x90c02a4b9787ce 0xefc3b587d49733))) (q (q (w 0x2e763d5827a9737 0x27c255bc5f7156d 0x2d465a88105020e 0xd5a5cfc6cf0fcd) (w 0x1da428b4ba18e8e 0x16ec2344ba38b7a 0x9ea5d3c5a9174b 0x261c4574ba98522)) (q (w 0x2eb63a287d49757 0x2ebe2df86b90fad 0x24445d8c9391169 0x2cb659685049767) (w 0x15345144bb585f6 0x25244b6890e976f 0x2eee32085051773 0xc3c5dec181019d)))) (q (q (q (w 0x9143c18682977f 0x2f0e1df83329783 0x9ea5e2c23d06a1 0x2d0c4c843f387e6) (w 0x2d1e5a387e69687 0x14225e3cb230821 0x24e44884b17962e 0x1dcc3ff878e9793)) (q (w 0x2f362c389ce9797 0x9aa5e7c3e706a9 0x179429c4bd185e6 0x2f564c9894e97a7) (w 0xd5a5ebc7a10fc9 0x11a25ecc74d0eb6 0x1cec2824bdb8b56 0x227644e827297bb))) (q (q (w 0x1e42419c27d1066 0x2d944c84bdf8ee6 0x9a25f0c7e316cb 0x16dc5cd4be3848e) (w 0x2f9e243846897cb 0x61e27b81870ae9 0x1f9a27bc6cd0fcd 0x8641354be98cba)) (q (w 0xbcc2144beb85ce 0x2fbe53b852497db 0x2fc60a08137001d 0x6725f9c2db04d1) (w 0x1e141ab4bf58b1e 0xc1c3b58bc297ef 0x4fc09a800e97f3 0x2fee2278a28826b))))) (q (q (q (q (w 0x26225fecb4d0815 0x1efc1918bff95fe 0x3006070858f0736 0x28d2601cba71559) (w 0x25f44c44c058bee 0x30265ff87be980f 0x27bc5c1c1151705 0x30362c787be9817)) (q (w 0xe3452688171431 0x2c8c1914c0f8736 0x304e1228a069823 0xd0460aca871305) (w 0x305e3cd83d30f7e 0x28fa60cc3d30681 0x285c51d881d0d46 0x306e3df87bd0b0e))) (q (q (w 0x307615e82b70841 0x307e08180f7001d 0x30861e98bfd0681 0x102c611cae91309) (w 0x26ac16a8410984b 0x30a60818178984f 0x17ea615c4890d91 0x70c256856f8ade)) (q (w 0x304420845fb8396 0x1ec63d8875c985b 0x3082617c83f131d 0xc8a618c38d03b6) (w 0x2bb44b04c338e76 0x300a61ac6e108c2 0x300e029845509da 0x20f44cb891d1729)))) (q (q (q (w 0xd0445e88c11076 0x24625cac3d30b9e 0x148c4cb8c3792fa 0x1cd439d8b3d1873) (w 0x10425cac5cf172a 0x30bc3de4c3b871a 0x1e9c3f94c2f9186 0x265c4be88bc987b)) (q (w 0x30fe3f28341117b 0x1b22620c97b1055 0x310e3278655053a 0x311614b829d04d5) (w 0x1ecc3ae4c478d92 0x312e1de827a9893 0x310447b43ab8756 0x1eca620c461000e))) (q (q (w 0xc3c3ae835506ea 0x2a4e5498602989b 0x182c627ca910f7d 0x314e59d833498a3) (w 0x23da62ac2fb0641 0xc1c19a4c5792f6 0x316e2e7852298b3 0x15d262ec1e30c15)) (q (w 0x9ea62fc1850b56 0xf4c2074c618612 0x319635f865098c7 0xcca633c7ab0eb9) (w 0x1ce41a04c6986fa 0x31b617d834098d7 0x9ea637c1e90395 0x2f6a638c3ad0782))))))) (q (q (q (q (q (q (w 0xc42494c738b7e 0x11a413d800f0d86 0x6b40c281830182 0x31d66398c71035e) (w 0x11a400787a9030d 0x31cc63a807900e6 0x3c01782a2830f 0x6b43d580c104f6)) (q (w 0x121405587d9035e 0x31c40c384d90906 0x2ae63982bf012e 0xffa0c3caf50fc9) (w 0x31d60e581c506e6 0x20dc41a4c77823a 0xa5c3918c2a906b 0x884328826b0caa))) (q (q (w 0x1d741b78330906f 0x9ac175827b0612 0x140439d834098f3 0x140439b863c98f7) (w 0x251641c890b128a 0xccc1f8829904f5 0x31f61838933066a 0x31fe08780fd001d)) (q (w 0x266c640cb1f0c05 0x321649886069907 0x1f82643ca851305 0x265c30187bb0e06) (w 0x210441d892f1306 0x322629189151232 0x2304645c9391239 0x2dfe07e8b7e991b)))) (q (q (q (w 0x9ea647ca6f001e 0x10145384c91861a 0x260c4cb86070f7e 0x2464420883b125e) (w 0x1e6c2718523122a 0xf4c6364c938b0e 0x325e1e98c3e992b 0x32662c480ef0a05)) (q (w 0x1eac23486c304f5 0x31c43eb87d50f52 0x155c3c64c9b98e6 0x327e3cd87be993b) (w 0x1092548ca910c15 0x2c842054ca187be 0x2c643034ca38c0e 0x329646083469633))) (q (q (w 0x1152653cb130c0d 0x1d843c64ca9895a 0x14c2fb8ca89957 0x32be2718522995b) (w 0x102a612cc250f7d 0x32ce1918cb19646 0x260c42088b918d9 0x129435e8468996b)) (q (w 0x1e3a35ec72d0e4e 0x1dd465687f30e82 0x2872656c6790ce2 0x1a8c32789f7071e) (w 0x32de3dd87bf0d42 0x1c9265ccc4f0c0d 0x181a65dc72d052e 0x14b43f94cbd95e6))))) (q (q (q (q (w 0x1d8c2a2878c997f 0x1dd4338878e9983 0x33161228a049987 0x1c963928cbb0d95) (w 0x1e3c3cb87630aad 0x331e3d7827a9977 0x3082664cc230f79 0x332e17d81e1071e)) (q (w 0x14a4666cc8d0689 0x173c667c12705f6 0x334e35587bc99a3 0x1ef266ac2c90821) (w 0x2e545014cd78e0a 0x280466789ec99b3 0x21b266eccd919b7 0xbec610486d907e))) (q (q (w 0x7841c78245140a 0xed41f54cdf845e 0x33860f5842b0852 0x9ec1f583a50849) (w 0x7ac6708ce385ce 0x3004673c9db19cb 0x9141208a0505f6 0x4740b14ce98f36)) (q (w 0x33b6262860899d7 0x27c466f8ce9142d 0x1dd43c787630eca 0x1e3c3b18a430ce2) (w 0x32b44e086710eea 0x338e0f58ce299bf 0x182a674c0e313a5 0x1e3a677c9310972)))) (q (q (q (w 0x33c6338877516fa 0x1e3a679c7610f1d 0x2ca44c44cf58eca 0x10b43dd850919ef) (w 0x33e632886550d42 0x33ee3df87330a05 0x20ec41e89891222 0x1e3a67ec8b1116a)) (q (w 0x332c5014cff8eea 0x340644c82729997 0x340e003882b105a 0x32d41a283d90246) (w 0xe641c380211406 0x1cec2738323064a 0x22c448685090a06 0x2624420883b1172))) (q (q (w 0x28c265ac0e91306 0x19c43518a1516de 0x27825b7c6a10cf2 0x1a682ca1d19ca) (w 0x34264168d079056 0x332c1208b6f1a09 0x32d43dd87bf0736 0x1e6c2c3822f048a)) (q (w 0x332e1be8a8096df 0x1d846788b6f1469 0x1d8467c4b6f9986 0x20ec486850299e3) (w 0xc8c4c4873b1a0b 0x193a685ccfd0f7e 0x2b9462d4d0d8ec2 0x140a687c4e30a06)))))) (q (q (q (q (q (w 0x22bc48583250e76 0x1cb424186ca9a23 0x60c0e346cb8e4e 0x34562fe85569a27) (w 0x345e51686a31461 0x27046568b6f19bd 0x22e44868c7a96df 0x260c4c488411076)) (q (w 0xcc23f843e98f7 0x1ec266fc6510e52 0x1ad413d846909e6 0xe3c68546b58d6e) (w 0x227c4b247b181d2 0x3466350872892cb 0x346e30587bb0972 0x20e441d89311312))) (q (q (w 0x34762c3890b121a 0x161c49789831a35 0x25844c088289a37 0x48c2e886e1000e) (w 0x25861a38b3d0fc6 0x261468fc4770f75 0x234447b883908c2 0x20ac2e5840f105a)) (q (w 0x1f8c3f282ab0dbe 0x39c4c88961000e 0x347468d85031082 0x1bfc0f085870f36) (w 0x1cec1a3811f0246 0x34463449618682 0x27bc28187bf0eca 0x234441c890b130a)))) (q (q (q (w 0x1cec4b082c9081e 0x784117834105f2 0x1f743da84011046 0x1e6c2c387b10bfa) (w 0x346c164840e92c3 0x9145014c69919e 0x348e12289ea9a43 0x210445c89611a41)) (q (w 0x208c0f0865b18d2 0x17f43ee87b50802 0x32441aa49618f36 0x1e4a693c2491a4b) (w 0x280c3b289330a66 0x25841e583d313de 0x19e433887750f62 0x1ad24b0c5870f36))) (q (q (w 0x1adc1248d270696 0xc2407489ea9a53 0x1ad468e827b0a12 0x1ad62c387230d6e) (w 0x3434328825119bd 0x1dd412086b519bf 0x19e4338876109f6 0x1ad6227879b0cee)) (q (w 0x31ec3dd86a119bd 0x19c411786b507a6 0x13ec3cd86770cf2 0x100441181e10b0e) (w 0x1d842fe87dd0f6a 0x10fc2328c4c8d6b 0x34343288033001e 0x14cc29586b51a52))))) (q (q (q (q (w 0x14c3ba87610f26 0x13ec22786770ce2 0x1f743da84011046 0x142235ac9610bfa) (w 0xc1c1984c4d81a2 0x34a61ba875c99bf 0x92413d8d27061a 0x230e41f88c29a57)) (q (w 0x20e416488d1081d 0x1cec280890b1a3a 0x31a442088b90682 0x8bc12289eb07a6) (w 0x208c0f086790ce2 0x17f43ee87b50802 0x1e6c2c387b112c2 0x94412a8c789a5b))) (q (q (w 0x34be185800e98f3 0xdf4698c33314de 0x24c441c89850f7e 0x344071860b13aa) (w 0x347439485090972 0x347263cc58718f2 0x1cec198850104a2 0x22e41be834105f2)) (q (w 0x31a463d88410f7e 0x8bc1208c7907a6 0x9140f085870f36 0x34b43b287930a56) (w 0x19e433880530eea 0x1ed420088230cee 0x31e64b085fd0fba 0xea463dc24104f5)))) (q (q (q (w 0x83c19c8d2d8776 0x34ce50589d50c86 0x14cc699824918f9 0x19c43ba87650f26) (w 0x22e44a38c191a46 0x1cdc39d80d101c6 0x140428488411076 0x1eec68e8d1b1312)) (q (w 0x1ec463c86a10e46 0x78441189610d6a 0x19c411785fd0802 0x2dbc3da89c10cf2) (w 0x1ad62c3879b0fba 0x27b4351881d13f5 0x60c0d6496193ee 0x2d6e0748b5a835b))) (q (q (w 0x20ec4588a0313de 0x1a8410787bb1312 0x161c3cd8d0d0caa 0x20fc45b48b18ec2) (w 0x83c4898b5b18f3 0x27bc0748cf10a12 0x22c421685870f36 0x10c451648b19406)) (q (w 0x1a8c65a87ba99e3 0x8bc5168a31196b 0x28542c3881d0f36 0x19c412288b113de) (w 0x207450a48b18cee 0x270435a88b09a37 0x1a843dd48b196de 0x89e1138cde9a3b)))))))) (q (q (q (q (q (q (q (w 0xa4699c489087d 0x20dc32886551a6b 0x19c469bc7650442 0x2dbc3da84fb0cee) (w 0x1ed469b4d399162 0x34ee67e83229a6f 0xe3c0748d3d8e6a 0xbec69d47b18f62)) (q (w 0x3a450a8a03071e 0x28d269fc9ef0b0e 0x91469f8d419016 0x19dc3388d391a6e) (w 0x34de5b784fb1382 0x28d469cc80b1429 0xc543d888b11a7f 0x350e5b785871382))) (q (q (w 0x1e641a083cb0ff9 0x22e44c487bb0e6a 0x242448688411076 0x351e67b85029a8b) (w 0x1ccc3dd4d498f76 0x352e48489830a06 0x353639a873b1a91 0x181c2e38d451a41)) (q (w 0x1dd448588391262 0x31026a2c1e1045e 0x57c30580390976 0x20e4433893102ca) (w 0x139427387bb130a 0x140c678842f0e66 0x7842c38d450a12 0x28d45188a2d0d46)))) (q (q (q (w 0x9145094d458cf2 0x3546398863c9a9f 0x34fc6a288071469 0x354e47b84609a8b) (w 0x9ea6aac3b1191d 0x2fac2108d578746 0x5741a480570796 0x20b441580070246)) (q (w 0x26a447b82f103ea 0x13142e584e708c2 0x182c30385030976 0x20ec4338931121a) (w 0x26144c488b91072 0x352c6a687bb1082 0x28c468b81d5085e 0x8bc67889d9145a))) (q (q (w 0x208c6aa879b0b0e 0x1d942fe87dd0f6a 0x356668b87ba8693 0x1424486883b1312) (w 0x9141208a030692 0x1e6c35a88b11a36 0x270433880531a8a 0xd2669b8b6f0b0e)) (q (w 0x1ad61dd83a904f5 0x87c697483b9a62 0x1f0a458c3390666 0x1ad44ec490d9846) (w 0x1d541b78c529a37 0x90468d88b086df 0x1efa629c76500a6 0x26142808d1b8e66))))) (q (q (q (q (w 0x25aa698c8391216 0x34de49a896b92da 0x1ff26a2c60b0e2e 0x3446294d5b8b8e) (w 0x350c1a489ef01c6 0x201c53343499382 0x204c5344c538ffe 0x1e326a1cc5314d6)) (q (w 0x28cc3af87a7197e 0x6142ba4cbf946a 0x32fa6aec7ad0be2 0x2d7c33c86710eea) (w 0x22bc4c3886696bf 0x330e3af8cc2997f 0x25ba6afc0e313b1 0x20fe46c8717107e))) (q (q (w 0xcca6b0c02f0665 0x319c13d4d638532 0x3062633c2190616 0x27bc17d8b5b1612) (w 0x35961178a151406 0x14c3ba800f18ce 0x914107875f0cee 0x87c6b24c678482)) (q (w 0x1e4c295824518ce 0x1dd41078cc3102e 0x27041a48b5f0ce2 0x3a41924c678ebe) (w 0x359e409878e9acb 0x28c26b4c75f1442 0xb241354d6b9026 0x233c0b2840f00ae)))) (q (q (q (w 0x306445c884110ca 0x78407483d305f6 0x319c1178d691a42 0x19c44e0834916be) (w 0x1e3a6b4c9ef0eea 0x33d26b6c75f102e 0x19c46b68d691ad6 0x1f1c3ae4d698eea)) (q (w 0x2db460c4d6f8662 0x8bc5018b6d87a6 0xb24012826a9ae3 0x28546258d711162) (w 0x89413d4c4b80a6 0x312c0f081d513ae 0xbe41858309001e 0x31d2625c0531ade))) (q (q (w 0x7544eb80ab8156 0x35be2fe81cf03c2 0x9aa055c1e90155 0x27ba053c0a9014e) (w 0x210445c8a03192a 0x3a467440a990ca 0x33a4054816499d3 0xddc1b881c68153)) (q (w 0xba413d87ab0eba 0x29c054805704d6 0x8bc2fe80970156 0x1f7437f8d6f142a) (w 0xdc40e640a780a6 0x2a63d5875d06ee 0xa8a055c0cb0625 0x11a44d482e900f6)))))) (q (q (q (q (q (w 0x1d743e287c70f52 0xffc13d81cd0156 0x312c3ee80a70152 0x19c433b82450482) (w 0x2db417d89ee80f7 0x285403d82d51406 0x14cc2958c4b1ade 0x14c11787930a5a)) (q (w 0x1d7c3ee844f0cee 0x19c46b68241048a 0x17203dc6ff0eea 0x2094053c8271086) (w 0x1cd459e40a9800e 0x22e44c88c190197 0x26a2295c84107ff 0x319c03d47c5898a))) (q (q (w 0x27041a48b5f1ad2 0x27641c68c2080f7 0x280c4f78c9b05f6 0x14cc6b7822f142a) (w 0x1ec3c68cf50a5a 0x9046b68d690dfe 0x19c40298775048a 0xd245af87dd089e)) (q (w 0x103a03dc75f1382 0x60c1bd47c791a6 0x312e360865096bf 0x3a46368a8902c9) (w 0x7840ea89d698cf 0x35a639a87e49937 0x1a6b7cb1110cd 0x28426b8c827104a)))) (q (q (q (w 0xf9c2104d73848a 0xd2403d8a329aeb 0x288c6aa89e680f7 0x279a1a4c1e103aa) (w 0x34407183331a5a 0xd1417c834902be 0x210441e88651182 0x49c2938915123a)) (q (w 0x14c11784431422 0x29344e0824509c6 0x2a14456434980f6 0x2a6c55085269a5b) (w 0x35cc550c4e3024e 0x333c6b94d5583c2 0x1e3c1178aeb0b9e 0x27f40748d550eea))) (q (q (w 0x270433884430692 0x181a1a4c07b149a 0x7543034d558b12 0x35e666685269aef) (w 0x35f60938d7b85f6 0x35ca6bfc3e90fe9 0x138c1a48b691afa 0x27041178443149a)) (q (w 0x173c649434980f6 0x35ce08e85289927 0x293c525879b1969 0x1ec450c880b103a) (w 0x161c11789f3148e 0x32d612287610eca 0x343c500880b1425 0x161c07487b11afa))))) (q (q (q (q (w 0x201c4ff4d8189c6 0x25843518b9513f6 0x23041a287350f76 0x2474420883d1306) (w 0x27dc0938527122a 0x32d42718d8113d6 0x110c3b28761048a 0x356a4b0c587045e)) (q (w 0x24dc3df86070f32 0x235c41c883d130a 0x32da65ac41111a2 0x161c58c4cb7885a) (w 0x32dc2804d5b89c6 0x57a65bc90b130a 0x1e4a6c0c5031ade 0x19c42fe87750aae))) (q (q (w 0x25865b7896109f6 0xf4c60c8a8718d1 0x28642fe8a4f1046 0x1ec4b0834898d3) (w 0x171c64243499382 0x7d421049619072 0x38c41d89d6990b 0x2104484850301a2)) (q (w 0x28040938527122a 0x1d9427180530886 0x173c1178cdb0482 0xefc6474d838886) (w 0x360c2c489d7191f 0x1d7c029822f19b6 0x1ed457585cf1382 0xd2440b807b1432)))) (q (q (q (w 0x29a66dc2450886 0x9cc6888895002e 0xe2c16a82cd1072 0x2db445d812306fe) (w 0x30646338a8d1842 0x91450383d305f6 0x8bc2218d0f1496 0x344607481e11026)) (q (w 0x34445278aa11a9d 0x3a40f087ff0886 0x2a843ff8d4e9a23 0x360e22180e903c2) (w 0x23dc02e84bd08c1 0x20ac413882d1086 0x49400c8007104a 0x59428286090242))) (q (q (w 0x2194484892f02be 0x173c62d89151082 0x78422184e31b06 0x34442bc858501d2) (w 0x20b400b8d06904b 0x9cc456889916b6 0xdfc1c582cd1082 0x2db445c811f0246)) (q (w 0x30646338a8d1842 0x21a2413c3d305f6 0x20b6469882b92fa 0x209c609484382be) (w 0x8bc4128a4f1496 0x20960f088130ffe 0x209e4ff8b951a45 0x21a6117844313e6))))))) (q (q (q (q (q (q (w 0x22664ea8b9513d1 0x226247bc05719d5 0x8bc2218245191e 0x336c412886900a6) (w 0x1ec1a4875f0ffe 0x32f462d4c679382 0x138c6c04cbd8b9e 0x2a8465e8d4e99d7)) (q (w 0x138c633858901c6 0x1ffc66d81e10886 0x182a633c9c10692 0x2344498840f0e0e) (w 0x140c3f1890b1072 0x281c1e98c190e6a 0x336c0f0822f048a 0x319c52587ff149e))) (q (q (w 0x16241a4881300f6 0x264445c89c101c6 0x1cec60c8c129a0f 0x293c66d822f1a0e) (w 0xd2403d8c670ffe 0x29c4794c139172 0x130426280a788c2 0xe400c85d10b96)) (q (w 0x59428486070c16 0x2194484892f02be 0x16240718c131082 0x293c4e08cdb03c2) (w 0x1ec6338a4b0ffe 0x2772609c3491026 0x21a46338c13191e 0x14c3ff8cdb104a)))) (q (q (q (w 0x270403d83490ebe 0x21a63d387f4904b 0x242a609c4e318b5 0x209464e490b95d2) (w 0x13ec03d83490ebe 0x1ee33885fd0eea 0x23dc0594349944e 0x26b443281e918ea)) (q (w 0xb2416a884113ba 0x2db412088b9181e 0xf4c17d8c6d1842 0x292c0f084b1094a) (w 0x286422a89f3140e 0x173c2e38053045e 0x3442bb8516904b 0x2ba62d3846891ef))) (q (q (w 0x303e28c8517090e 0x144c574c5b915d1 0x303c05f800f0062 0x113c2a284ed0a76) (w 0x20943af80530eea 0x171c40987ff102e 0x1c1c3044825848a 0x102c1c689ee981f)) (q (w 0xf4c1ff8841119e 0x20944ec8c9b1406 0x205c50a822f102e 0x2ab42768a2887ff) (w 0x1d7c02983ff0b7a 0x2094117844319ba 0x330c40b82450692 0x2e5451443ff9382))))) (q (q (q (q (w 0x2862412c4431406 0x209450089ed19a2 0x110c12283ff0a8a 0x330c40b89c1045e) (w 0xffe6618b5d0692 0x1d7c12083ab1161 0xffc0298b83104b 0xa400743ff8692)) (q (w 0x9ac3ad830b0a36 0x22c410c8293066a 0x13c40074aad9706 0xcd43ae821f18cf) (w 0x170c5568c611706 0x115423184671076 0x22c43c9836f0a8a 0x19dc33887750482))) (q (q (w 0x2ab60298b830eca 0xd125c1c92f0c0d 0x2ab2630c5270e76 0x1952556c5fd07fe) (w 0x1cec2934c8f887a 0x22e448a8c60993b 0x1044416816298c3 0x330e0938c60905b)) (q (w 0x336e3cd83d31849 0x289a41ec83d1319 0x2e0a03dc07b155a 0x1ff2556c1d50b1e) (w 0x3940b24cdd87f6 0x34465fe8c6c9a0f 0x181c08e85c70a75 0x353e2a287929a47)))) (q (q (q (w 0xd243b186710eea 0x361602984549b07 0xd141e5811d0bf5 0x6040d54d878682) (w 0x33445fd8d849b13 0x110c11789c11b06 0x360e258845499a3 0x2c2668ccd11405)) (q (w 0x1cd43df4d8b80ee 0x20e445789850646 0x363e468840a9b1b 0x22bc3fe88390796) (w 0x78460083230f32 0x22ba6c8c0e1071e 0x7841918d9112c2 0x25862c780e1071e))) (q (q (w 0x300a437c97f10dd 0x300e3b18d850a8a 0x2fea688c38f1a21 0x1efc4c188411986) (w 0x20cc6634bfb8886 0x15ec230824111f6 0x1ff43cc8bfb0b16 0x34441e583d1079a)) (q (w 0x78433c822f0eea 0x12b424a838f1382 0x1ef41648d189067 0x210446789830822) (w 0x35f4093873318c2 0x113c4198a4f1046 0x17f42218c03094a 0xffc33c8671045e)))))) (q (q (q (q (q (w 0x7845018cd10692 0x20ce4ec838f1382 0x15142768d230689 0x20e452788b91262) (w 0x22b44578d7d1082 0x258460083230e66 0xe3c41980e10b1e 0x19e411787750886)) (q (w 0x280c17d8cd10692 0xc8a1a4c9c103c2 0x20ce0af886b1762 0x28541ff83491465) (w 0x17ea1a4ccd11a82 0x2bcc304483987ce 0x1fac3d948418a52 0x1d4c695835504ee))) (q (q (w 0xc3c3ae42778eaa 0x3fc5de47eb89e2 0x25861fa87fc915f 0x27ba5d8ccc704f6) (w 0x1ee03d82450692 0xffc03d8b6f1465 0xd26660845480f7 0x27b21ffcb210c15)) (q (w 0x27cc40b87ff104e 0x1534221822f13fa 0x2da433887750f26 0x2aec412482780f6) (w 0x209c519807b00a6 0x2da433887750f1e 0x209e06684f8904b 0x27f649c894b0c89)))) (q (q (q (w 0x1d725b4c067015d 0x1d8c3c94b6f89f2 0xbec64b4bfb8aa6 0x2b424284d89807) (w 0x15343c944858166 0x1ec3388775192f 0x292c5ca8a0e9987 0x1b456280ae99a3)) (q (w 0x8bc66c4ac598ea 0x2b144d64cd98886 0x10040ed81e313ba 0x26b403680b2958b) (w 0x2b1420782c905aa 0x27740fd89ac958b 0x3084207838d05aa 0x264c4678ac5039e))) (q (q (w 0xbec1e98c951172 0x12942568cd9140e 0x1f7402984550962 0x22e6117844319a2) (w 0x1dd4120878f1026 0x914412807b0ce2 0x204c3964ac59986 0x336640b8a1499a3)) (q (w 0x19c43ba8ac50f1e 0x346617d8d86958b 0x24e448e8c770a4d 0x284c2218d191182) (w 0x226248eca4f09c6 0x138c4888c9903ce 0x226416a8c3a98ef 0x235c0f781e7136e))))) (q (q (q (q (w 0x24740e78c771272 0x8bc1208bfb1486 0x17f433884430eea 0x293c122882500f6) (w 0x205c3ff8aeb1a86 0x14c22a84b1095a 0x1dd46618ac50f1e 0xbec61848258ce2)) (q (w 0x20964128a329133 0x2096412875f1465 0x2b0a48ec1ef02ed 0x29a2562c17900d6) (w 0x5ca618ca25103a 0x34ea61dcc1f03ce 0x27a263bc39b01de 0x73c0b94cc39876))) (q (q (w 0x330c6878cbd01a2 0x8bc6bc811d18ee 0x161c17d80530886 0x30ea661c78909c6) (w 0x307c0f38ac5958a 0x161c6618c7713ba 0x1e24412807b00a6 0x360c6c34cc385f6)) (q (w 0x8bc4c289871176 0x5e268cc1f100a6 0x10844ed8c1f04aa 0x346460d837d0736) (w 0x30fc50b83cb03e2 0x14c221822f172a 0xbec3c487610bfa 0x28dc52185cf0f36)))) (q (q (q (w 0x209403d8cc30ec6 0x2e563b18a2684ab 0x70c15f806d012d 0x261c4ca87e50796) (w 0x34fc00789850182 0x5cc1cd80251836 0x10040f88ad313b2 0x1e2461d87630ec2)) (q (w 0x31dc4f44c1b80a6 0x306c50a8c031987 0x30ec2c382fb045e 0x330a601c0530f12) (w 0x30ec2e38c030f36 0x1d14029813d0a76 0x2e542c382fb0f12 0x1ec3ba8255089e))) (q (q (w 0xc8212aca03104a 0x1a8c3dd4c039962 0x95612282549837 0x17ec0c0834b16dd) (w 0x1d721a5c1e716b2 0xdcc05587b3104e 0x31a2413c5fb038a 0x12c441381cf03e2)) (q (w 0x281c22a82fb08ce 0x17f4029822f0a9a 0x1e4c27d83150f6a 0x171c2e78245140f) (w 0x19e433b86710eea 0x20943cd825500f6 0x325c6548a0696df 0x1b82503c79b00a6))))))))) (q (q (q (q (q (q (q (q (w 0x126c15986e192ca 0x29c41468703070e 0x1eec3df86030fc2 0x25f44c1892f132e) (w 0x304c48a89191326 0x281a48cc5870f36 0x196c5b78919048a 0x19dc33884430eea)) (q (w 0x209412a807b0cf2 0x76c41c8a1692cb 0x163c1cd8cb9039e 0x12c413b834b13b6) (w 0x153422a8467095a 0x14c3ba8bfb0f26 0x1ec2fe86770ce2 0x9de12a88250f6a))) (q (q (w 0x79c50b889913b5 0x119c258882703e2 0x1e4c502854d08aa 0x17f4029822f17f6) (w 0x325c22a434b862a 0x9dc1a584ad00a6 0x1ec33b86710eea 0x20943cd82550f6a)) (q (w 0x13b429d427792ca 0x19c43ba8bfa8697 0x325c51b483980f6 0x259413b85cf1072) (w 0x95403d86710eea 0x22661898c4884ef 0xde61bc83770eb9 0xde40e483711a51)))) (q (q (q (w 0xdc609984f91132 0xdc244cc5cf1231 0x115423384b10276 0x20e43c9854d02d2) (w 0x19dc33880530eea 0xc5441287b500f6 0x32a21b8c27704aa 0x9dc1b880530a6a)) (q (w 0x1aac1cc87bc84ef 0x27a40f3882686e3 0x8bc6bc8c77023a 0x138c18a87b50886) (w 0x284c17d8a43149e 0x91452185870bfa 0x115423384ad0962 0x9dc5fd87930a9a))) (q (q (w 0x19c4029877504aa 0x956412807b0cee 0x9de2308aed1255 0xf1229ac07316d1) (w 0xa545d843c586da 0x1b405980af056e 0x2582413c1cf052b 0x1ac00748398f5e)) (q (w 0x25860b881811233 0xbec6bc811d038a 0x110c11783fb134a 0x26924b2c053183e) (w 0x72c08e813b1af6 0x12c441389a112ca 0x8bc22a84ad094a 0x28a427180530886))))) (q (q (q (q (w 0x209e0f181db039e 0x7124b2c2bf012d 0x14d40078ac30302 0x14d625684a50962) (w 0x1ec12a8679104d 0x7bc14a48278eea 0x115425684a50962 0x1ec12a867900a6)) (q (w 0xb5420642958eea 0x24e446b8410934b 0x1314503c60b126e 0xe3c2c389a905aa) (w 0x209c14a8a31104a 0x149a14ac255100e 0x307c4b04827991a 0x202c14a8a1492c3))) (q (q (w 0x2fec50b429584aa 0x202c03d86710eea 0x360a576c29504aa 0x14d44d54b6980a6) (w 0x73c0ed81e313b6 0xb542c78cb496df 0x7bc0f389ab13b6 0x14d44678c269763)) (q (w 0x4cc630818b1326 0x2ec40e581c9023a 0x119c5b78d110796 0x8bc5fd8a3f08aa) (w 0x20e41c780530886 0x19e4338877516d2 0xa5412a880700f6 0x3312576c82515da)))) (q (q (q (w 0x1ec338877517f6 0x28da576c29515da 0x19c43ba8aed17f6 0x14c654829500f6) (w 0x1e4c3a28ab6852b 0x1dd412a82950a9a 0x1e4a12ac07b0ce2 0x2bb64f782958eca)) (q (w 0x1ec33887750a9a 0x1e6465b4b6f84aa 0x24c42e389870ffa 0x13140f1860b1ab6) (w 0x11525d8c4e30b0e 0x274c4d185358a6a 0x14c0e781db03c6 0x14d60298534983f))) (q (q (w 0x72c0e481330315 0x12b42588839184f 0x14c29a845508ce 0x30ee4c68c1a8a6b) (w 0x268a29ac1ef0a69 0x1ff43a085351762 0x356c2e38c9313fe 0x2fec4f88401183e)) (q (w 0x258229ac9f30886 0x274c5ac896183ce 0x10342938395023a 0x24e44c988d7122a) (w 0x13143058937125e 0xa6c056493785aa 0x7bc174806d04d6 0x9ec5b489371346)))))) (q (q (q (q (q (w 0x171c29a88390796 0x27ec1208c1f1ab6 0x110c64989ff100e 0x161c33c867700a6) (w 0x2fec4f884e3104a 0x27cc3ba867100f6 0x322214dc25516de 0x27fc4fd879b0b9e)) (q (w 0xa6c4f6880b103a 0x27cc4f8858709c6 0x2dbc12a88250886 0x1dd4338807b17f6) (w 0x14c20a88b084ab 0xec460e883a8537 0x4cc27c83790316 0x7c414d81c90396))) (q (q (w 0x17f437f88230537 0x1d9455d8bfb0f6a 0x115425884ad08ce 0xdf445844f980a6) (w 0x24544c989830f7e 0x13e4618879b18b6 0x14c55d844309c6 0xa6a27cc5870eca)) (q (w 0xa6e3b280531576 0x286229ac3af1aad 0x2fec33b84f90536 0x115425884ad08ce) (w 0x1ec3ba867104aa 0xa6e412805316de 0x246227cc299078d 0xcd413588398616)))) (q (q (q (w 0xa6e69c829a9077 0x24560298abb1161 0xe8c20e8415184d 0xa6c50b89150762) (w 0x12b4233876517f6 0x19c412a84550962 0x14c5b7807b0eea 0x10565fd8a268537)) (q (w 0x24563ba867100f6 0xa52458c7651161 0x324c51a4919976e 0x20ea48cc8071232) (w 0xdac13d82990526 0xdbc48c88230ffa 0x100445889150482 0x1d9422a84ad0536))) (q (q (w 0x1dd45b782551576 0x19e433880530886 0x20943da807b0bfa 0x324c45c89f284ab) (w 0x286214dca350886 0xa6c4f68a251132 0x22e4521429b8886 0xa6e14d89f1142e)) (q (w 0x163c65c81cf0391 0x290c4ed85cf0f36 0x304c5db483b946e 0x1efc4c28987122e) (w 0x28d42c384430f36 0xdac1b6883b1163 0xdf425884ad074a 0x20ee0ec8cb88963))))) (q (q (q (q (w 0x26ac2e7879b0b1e 0x22c451b8a4313b6 0xa64149826b00da 0xdf4258827b076a) (w 0x7f4671842a8963 0x343c0c78cbc9173 0xe6c4f989ff09c6 0x22644ee49158b0e)) (q (w 0x22c448a89d313d2 0xa6c25888b9144e 0x12b425287f30e4a 0x1d842a6845508c6) (w 0x2fec3c787950e82 0x110c3ba865b19ea 0x1ec33c867100a6 0x1ee12a88250f6a))) (q (q (w 0x9563f08b650e21 0x1ee122824100f5 0xc8a14dc5550f2d 0x2d341a344b19612) (w 0x32b451a4671881e 0x209624486508f2b 0x140244cc5550529 0x22e63e188b199ee)) (q (w 0x146248ac8430821 0x74c208491989da 0x164c63b4937872a 0x28d44048a2a930b) (w 0xd523cac07b0f2a 0x164c68549938276 0x1ce431f49a38736 0x22dc4a3832513db)))) (q (q (q (w 0x263c4c488db12fa 0x2ad467b87be916f 0x27c61cd80ef0b26 0x155a4ffc7631a9d) (w 0x2f843884b4d889e 0x199c39887e896b3 0x2dbe39b866696d3 0x10a421282e10a69)) (q (w 0x38c2c98ab49763 0x10ac17683e297c3 0x15245ba4c1d884a 0x1d54148833096eb) (w 0x2ca60fc2970fa6 0x1b3c3f04c27811a 0x31862c985029863 0x265a634cb650e29))) (q (q (w 0x153c3c84c7792fa 0x206c3c74c898ec6 0x32a63ba8693192f 0x1dd434786270d01) (w 0x32c640f8b74995b 0x301c4a34cb58eca 0x32de2f08536980f 0x330e1838d6119bd)) (q (w 0x140a662c149001d 0x9ea572ca7315ca 0x1fda671c3a5076a 0x2d2c4a74d118bd6) (w 0x188c35186690f7a 0x2d2e6a387be929f 0x348e3cd8d198b26 0x19b4694cb070a4d))))))) (q (q (q (q (q (q (w 0x34ee08e85669a57 0x10aa69fc0e31a45 0x14c1ab4d43840a 0x83c1974d4780a2) (w 0x17162e286169a9f 0x2dca6abc4af0df5 0x19aa6adc6db0dba 0x1b3c4a74d618e6e)) (q (w 0x29ec3884d7b8f36 0x10ac1f28ce29afb 0x338c6504d838852 0x360c17782e304f6) (w 0x361639886669943 0x141c6c3ccf70f81 0x364e21786ad1b23 0x18f24a3c97d128d))) (q (q (w 0x31dc4a94bb99772 0x2646571899098ef 0x18724aac96d12a9 0x169430c4ae38bca) (w 0x1a8c3de4d958bb6 0x1a8c4fe89109b2f 0x25264b6894893fb 0x36660bb802502e5)) (q (w 0x1a3c6cdc7610f25 0x1a4c3cb4d9d8eea 0x13e26d0c81b1b3f 0x13e619a833306d6) (w 0x10a26d1c105065d 0xebc29a83eb056e 0x10ac17683ea9b4b 0x2341634da7884a)))) (q (q (q (w 0x14d46d283eb05c2 0xd526d2cda7075e 0xcca6d4c3cb023a 0xbbc13d4dab8eaa) (w 0x109421583df07ca 0x183e30784289b5b 0x9ea6b0cd610a4d 0xfa41a94daf87be)) (q (w 0x150c1a54db18efe 0x94013832e8697 0x36d635987d29b67 0x36de51e84e31491) (w 0x1a025d4c2b91751 0xc245d44db98096 0xce621583330672 0x309a6ddc10d0a31))) (q (q (w 0x33dc3dd4dbd8836 0x1d0c3ac83309b7f 0x1d0c3ac83349b83 0x371615d87f49b87) (w 0x14e241ac835000d 0xf2c2124dc78bc6 0xb8c29a4dc986fa 0x1d0439f8d7e9b97)) (q (w 0x10a41f285349aff 0xfe41f94dcd8856 0x373e2c987be87e7 0xcd26e8c279078d) (w 0x18726e9c76f0456 0xb041a94dd58972 0x1e9c1fc87f51baf 0xaf41ab4dd98efe))))) (q (q (q (q (w 0x1f9a6edc3071266 0x3776367840d1686 0x1d243d58ddb04f5 0x378631186689bbf) (w 0xd426b1cd630669 0x353a6f1c22f0796 0x236c46c4d4f86fa 0xd4415f81ca91b3)) (q (w 0x376c63e4de587ee 0xfa43bf893298fb 0xc1c6ec83aa9bcf 0x37a62718d3e9bb3) (w 0x37ae024804d0159 0x10a26f6c0c50eb9 0x4626f7c1f907d6 0xd4a6f8c00d0012))) (q (q (w 0x27f42824df3809e 0x254e4be895293fb 0x331a6fac5af0a2d 0xe9c13d4df78576) (w 0x3bc6304df9876e 0x9d413c83c89bf7 0x2b962718ae48793 0x20f6488883d0f85)) (q (w 0x2446508839513a9 0x1fec3fb86eb198d 0x298c1ca89e29bfb 0x28cc1ca89d89bff) (w 0xd0c1e587f69c03 0x237a701c7350f32 0x315e21a846118ae 0x2c3a702c6a30d52)))) (q (q (q (w 0x38261838e078276 0x37366e68dcb1b59 0x382e1d782ef0855 0x331c13d83f50fed) (w 0xecc19c84249c1b 0x1fe43a487fa8673 0x1fee02689648ff3 0x24ca4b2c76519bd)) (q (w 0x1ddc6604e0f8ef2 0x31663b28c589983 0x33d2055c3770155 0x1ddc4ff43778ef2) (w 0x14fe3a7853e93ff 0x31925cbc14b172d 0x1d9c6254c658ece 0x264e3bc89929897))) (q (q (w 0x36ea647c76d191d 0xef460f4dbb8ee2 0x349e3c18d26983f 0x34ea1b7c74106dd) (w 0x3bc4d14d3b824e 0x369e0fa8da69347 0x364a6bdc6891af5 0x7d46d24d938b22)) (q (w 0x20de3b288369b4b 0x1a4a7c689129d 0x20a400348319062 0x1e41780069053) (w 0x2f2417c85b0179 0x225413940bd90ba 0x217644b827290b7 0xad2139c89b04e5)))))) (q (q (q (q (q (w 0x22ac18242b59142 0xda64628368860b 0x118244ac8f308c1 0x23e4230489791ea) (w 0x228647d84609137 0x1892230c8fd08c1 0x24f431248ab9282 0x189649f8624918b)) (q (w 0x1cf2479c9730e79 0x25e439e48f592ea 0x1cf64bb873c91f3 0xda2417c987105d) (w 0x261c4794369930e 0x215e4b6885691e7 0x21aa47ac97d11e9 0x236c43f486b9272))) (q (q (w 0x216646d885890ff 0xad205ec8db0179 0x25fc47342b591b6 0x216e4bf885a91b7) (w 0x221a44ac97f1129 0x260449148879302 0x20a64c0882891cf 0x225a42ec98110b9)) (q (w 0x260446248979302 0x211e4bd8846918b 0x223a444c97b1111 0x25ec46f488f92f6) (w 0x23ae4bd88ea91bf 0x238247dc97b12b9 0x258c47648e192c6 0x1e4b1800691db)))) (q (q (q (w 0x226a139c96304e5 0x24b4424489b92c6 0x214e49688529093 0x238a441c92d1105) (w 0x24b447748e3925a 0x23f6496890491df 0x20c2482c92d124d 0x24b44504831925a)) (q (w 0x215646688549143 0x224a445c8cd1115 0x23344254893919a 0x22a646688a89097) (w 0x307a466c7651985 0x349c1a849238ed6 0x20de34e8836924f 0x24b61c6838f13cd))) (q (q (w 0x24e617f82fd1a05 0x24f612287830d01 0x267449fc8c30685 0x257614f87d49283) (w 0x12243a989638d8e 0x14743b485170a2a 0xf1c199496d8b5e 0x25ce3aa87af1ac6)) (q (w 0x25d6110830b0669 0xcd24bbc3f31725 0x25ee1838979843e 0x3a4b9c74112e5) (w 0x258c3e8497d8486 0x25fe5538a7292c7 0x18fa4c0c2931bed 0xc824c3c8b31292))))) (q (q (q (q (w 0xbb46d74bc7978e 0x307e215842505c2 0xcc2661c3e50851 0x23742194d27805e) (w 0x18fc39887ba9b5f 0x31026fbca79151e 0xd0a708c4e709ca 0x35bc2844e1393da)) (q (w 0x123414e86c69c2b 0x1f4c3ea83311c2f 0x150270cc7490e9e 0x2f741914e1b8b8e) (w 0x2e725eecbab1622 0x2e763eb87d5052e 0x1e42685cd3d1a15 0x34f63bb87630a8a))) (q (q (w 0x9ea70ec7a70fed 0x3422176c2ed05c2 0xf2c2104e1f823e 0x2f5e2e58bd69c43) (w 0x388e25d84c108c1 0x317a712c30916bd 0x317e3d485ef09e6 0xc2c27a8147019d)) (q (w 0x2182713c0fd0302 0x38ae0988e29800e 0x2f5c716caf50c0d 0xd0a717c5790b96) (w 0x38ce08f8e318606 0x14025e7c14f179d 0x172c3034e358af2 0x1df470e4e378af2)))) (q (q (q (w 0x2af453b85029c73 0x181c498892f1622 0x38f62f684689c77 0xe861d082731191) (w 0x38e2464c0870395 0x38fe40285f707de 0x145a720c48b0105 0x12343ea4e438226)) (q (w 0x391e08a85169c8b 0x199a724c0d31061 0x1c5a725c6230d9e 0x1cd41a04e4d8c76) (w 0x23260a688c89c9f 0x21c728c0770159 0x3956260860a9ca7 0x1c3a70fc1231c3d))) (q (q (w 0x2af45524e578d9e 0x2a9649d892f1186 0x365a72cc5870c15 0x290451d8e5b8f36) (w 0x216c463839e9cbb 0x1a8c2c38df6873f 0xf6c13988ca918f 0x1e7c3df43db86be)) (q (w 0x1ff2730c3891cbf 0x5340074e638efa 0xaac3f14e65828e 0x201459b4e678552) (w 0xa9c7278e669cd3 0x225447f4e4f8552 0xc1c1994e6b8992 0x39be4008c3c9cdb)))))))) (q (q (q (q (q (q (q (w 0xeaa738c3fb1c39 0xa9c1a34e738582 0xa043e14e758552 0x1ab421789449cef) (w 0x397e1c18e5e928b 0x378273cc5f71449 0x384273dc2ab054e 0x39f62818509085e)) (q (w 0x39fe24e84a30ccd 0xfec3be85f70fed 0x11b42194e818f4e 0x3a162fb8a6a9d07) (w 0x1322743c6230c79 0x167a744c45f08ba 0x342449280d701a6 0x18f2069cd531136))) (q (q (w 0x126c3f04e8b88f6 0x25c2746c5d10c12 0x1ef23dbc7b70c66 0xcc0074e8f9aa2) (w 0x35c05d85029d23 0xa161428e768177 0x14e273bc7311d19 0x240c2644e938b8e)) (q (w 0x3a4e2218e929d2b 0x1f8a74bc63b0f75 0x121c2e14e998f46 0x1aec59b4e9b8a32) (w 0x2bba74ec76b077a 0x92433e4e9f9002 0x232c1ee4ea18dce 0x20ac469840a87bb)))) (q (q (q (w 0x2af406583429197 0x44c73640cb950e 0x18f2751c7710762 0x11b43dd8ea5980e) (w 0x110c29c4ea78d5a 0x19ec160827a9d53 0x1aec3a887ab0d02 0x1102755c7d70faa)) (q (w 0x3ab628b8519090e 0x1f4a757c00b0202 0x18dc3dd4eb18f56 0x38b45384eb38a02) (w 0x3ad624c86069c5b 0x32e275bc6e70d05 0x2f9c28c4eb98f36 0x230c4ac4be78a2e))) (q (q (w 0x309275ec3411d77 0x102a612c58f072a 0x172c4504cc99992 0x172c6a94ebf8ba2) (w 0x139471a4ec18ba2 0x3b0e3ab85409c6b 0x145a762c5f71485 0x1f9a763c4ed0a8a)) (q (w 0x2c843034ec9933a 0x3b360a78b0e9d97 0x14d259bc7ff166d 0x369c6d28bb10586) (w 0x161c3034da583ea 0x3b3e261860a9b4f 0xf8a768c58f0c0d 0x1d5419a4e9d9d3a))))) (q (q (q (q (w 0x15043ab86809da7 0x3b5e1d8832e9dab 0xd0a6d2cda51351 0x1eea76cc8cf150e) (w 0x24342084edb8f3a 0x32a76ec3930d56 0x20ac3e340cb87a6 0xf4c0658b448f8f)) (q (w 0x2c4e5898502968b 0x349c1994edf8c0e 0x3b8616186f89a4f 0x2cda71cce39187a) (w 0x1b346f04e459c8a 0x3b9627a800e9dc7 0x3b9e3038af50fc1 0x2aca774c079035d))) (q (q (w 0x2c22dcc6b90b72 0xff43fa4eeb811a 0x1ad41994eed8dd6 0x201c3c64eef8226) (w 0x12a437d4ef18ee6 0x3bd60718c609de7 0x9ea73dce7b081d 0x110277bc2eb05be)) (q (w 0x39fc3044ef98912 0x3bee021844a9cff 0x3bf64a58bc90a01 0x1ab4753863d0e66) (w 0x10bc53a4eff88da 0x29d65478b110d5a 0xd0275aceb50c15 0xd12780c3d10466)))) (q (q (q (w 0x20c470f8f03846a 0x199a782c89d1a02 0x39fc24dc49b092e 0x3c1e039800e9cff) (w 0x3c260318069001d 0xd4a785c2d10821 0x17b429b4f0d847a 0x10c407385089e1f)) (q (w 0x1ff436686689e23 0x3c4e3df87990e62 0x1f7433d87950cf9 0xe3c3de4f158ee6) (w 0x3c6625784569e2f 0x168c234466f8cde 0x15343c845a38b5a 0x163c54a45ad8eee))) (q (q (w 0x21840964f1b83aa 0x76c6aa412d800e 0x3556082833290c3 0x95278ec8f31329) (w 0x1fd212ac6cf0f36 0x20545934f1f8df2 0x26545478d96964f 0x3c8e4048bde9e43)) (q (w 0x2d62792c7630a31 0xce25acc6a30f36 0x1dfc43443398ed6 0x3ca62d785149e4f) (w 0x1c3a795c6b30fa1 0x1c52796c91b12d6 0x15dc30c4f2f92d6 0x1cc439b8d909e63)))))) (q (q (q (q (q (w 0x252c5e485069b23 0x36443e0863d0e66 0x322c4cd87e28a0f 0x152c09e8b2e9b23) (w 0x36e60248db89e67 0x3cd62aa87611e45 0x14925efc80b17bd 0x5d279bc92f150a)) (q (w 0x149279cc3570092 0x3a943e14f3b8e66 0x181a752c38f0d46 0x1c747344f379e6e) (w 0x21a43758df90846 0xe6c3998cb88dd7 0x181c4988b111bf6 0x2014434471d8b0e))) (q (q (w 0x3cfe03381789e7b 0x3d063af88170f21 0x1c5a7a1ca8514e5 0x13146a24f45898a) (w 0x12b422b4f4785aa 0x3d2e29e8f498a76 0x5da7a6c77709ea 0x1840f78f4f8272)) (q (w 0x3d4e444884e9ea3 0x1f0a7aac3e30849 0x11c0bc4f57980e 0x1ccc79b4f5982e6) (w 0x10d27aeccb91eb7 0x1f0a46ecd7111ba 0x25c0e54a919522 0xbbe1778b8c812f)))) (q (q (q (w 0x10827afc7710665 0x1ec33e4f61876a 0x1a643c74f638cf6 0x34327b3c8071ecb) (w 0x2b27b4c68f0c4e 0x375a7b5c08d056e 0xe5464f4dd78586 0x3dbe276853c9edb)) (q (w 0xc1c3bc8df31c1d 0x3d964098f649be7 0x1baa7b8c4b30df1 0x12e439546eb9d3a) (w 0x61c303472b8d42 0x1a3c3138f62830f 0x205c69e4e9d8eea 0x3dd636a87e09ee7))) (q (q (w 0x3dde2948b070ccd 0x1d843598acf1ec9 0x3dee583866a9ef3 0x1c3a7bec4630b81) (w 0x1b3c6188b6596ca 0x1fe415d8ce29eff 0x33840f583ef084a 0x3e0e3b98e1c9f03)) (q (w 0x2e427c2c80b0fed 0x3d0c43245438a86 0x3e1e2d787d69e87 0x17127c4cc770fc5) (w 0x2ee428245c5840a 0x3e362e38a729f17 0x374a113c3bb044d 0xb5438a4f8f821e))))) (q (q (q (q (w 0x188c344863e9f23 0x6e40e081a89f27 0x3e562748f368383 0x10427cbc57b0b92) (w 0x140a142c393050a 0x149a2afc5590abe 0xbec1914f99824e 0x144c01885169f37)) (q (w 0x57a7cfc7631f3b 0x1ac6144e159c2a 0xccc1858e909853 0x3840af4e91865e) (w 0x3e8e0f0815e9f43 0x2a827d2ce910a35 0x16242844fa781c6 0xf4c5534fa981c6))) (q (q (w 0x335c3f14fab8b9e 0x2ca42804cd78812 0x21862e788609f5b 0xc8a5c4c8171711) (w 0x2a1462d4faf9766 0x3ece110832e9f63 0x3ed63bd86e30fe5 0x2ade2768547156d)) (q (w 0x25d27dbc0ef0645 0x1e0429e49758ede 0x3eee0f881729f73 0x146a7dec1f102f1) (w 0x17e43fc4fbf887a 0x222410b4fc18dd2 0x3f1649f891e9f87 0x2f92776c7a71dd9)))) (q (q (q (w 0x133430e4be5902a 0x3f260f884249f8f 0x3f2e29d84ad0a79 0x3f363bb85450a75) (w 0x3f3e4b888ad0645 0x5c2597c549165d 0x3e0a7e8c1ef00da 0x1dd43c64f838ffe)) (q (w 0x23445888fa89fa7 0x1d7c2a78df49fab 0x3f5e5ee89169beb 0x3f6628b84870a31) (w 0x102a74dce9b0a2d 0x3f761c78fdb9db2 0x1e5a7b3c7611ecd 0x3f862aa8fdf903e))) (q (q (w 0x3f8e3ba86930f19 0x14ea7f2c68f1fa5 0x15147f3c53700a2 0x2a027f4c77709da) (w 0x12cc37d4feb871e 0x92e340867b0496 0x1ddc2a4881b0f19 0x14e43a2824b1fdb)) (q (w 0x13c2a48dc70a7a 0x92e3bb84530d02 0x1c3a6e3c6b30ca1 0x186253dc63d14f6) (w 0x191c3c64fef83da 0x147628e8f290e9a 0x3b863f98ee10fed 0x1d941994f298ee6))))))) (q (q (q (q (q (q (w 0x3fce2e78b3e9fe3 0x33b27fac06504d1 0x11442a04ff783be 0x1eac2b9818a9ff3) (w 0x3fee1f584208ae7 0x3caa5d6c7531759 0x1d4c7f34f2b8ece 0xbec4794ffd8e92)) (q (w 0x40060e9840a9fff 0x1ba801c13902e1 0x13c428b50058092 0x98c15e8428a00f) (w 0x3ac63598eb0a013 0x1952805c2a10d91 0x1d9c6da500d8c4e 0x403e7d785049b6b))) (q (q (w 0x120c28987530fa1 0x187a808c76908fe 0xe4c669501383e6 0x40561e9834299a7) (w 0x4066093901785f6 0x3f9a80dc29f0d91 0x1a5c3c9501d89e6 0x83c5d58320a03f)) (q (w 0x3b264618ec8a043 0x10fc3e58031065d 0x27fc32a865118ca 0x1f9a811c75f0442) (w 0x1e405a502595ee 0x12a439344d589aa 0x200477650278e5e 0x40a610786529ddb)))) (q (q (q (w 0x102a376c6ed0e4d 0x151c5c8502b83b6 0x4f40ba4b91821a 0x3d963b08f64a05b) (w 0x17be27985ef0a75 0xd5a817c4f30a75 0x9141335031861e 0x3ce609f8f38a067)) (q (w 0x1e4266ec77f19b9 0x359a81ac75f0ffe 0x1da42894d678ebe 0x9141ab50378b5e) (w 0x4343b88334a073 0x40f60f98172a077 0x359a81fc77917f5 0x1dbc19a50418d26))) (q (q (w 0x3e419a5043860e 0xdea822c76f0442 0x88482141898312 0x41262888654a08f) (w 0x2a6a825c38f0815 0x2aa41a2504d81d2 0x38961fa8e24a09f 0x14e429d84531dc9)) (q (w 0x21c5a04ee58f02 0x180461f4b4188a6 0xf4c3cd8c21182e 0x414615d86fa8c03) (w 0x414e11083090661 0x1c9a5aac2db16a9 0x1f5c63886e705be 0x415e3c18352a0ab))))) (q (q (q (q (w 0x118282cc77b0cf5 0x2dca82dc47b0ab2 0x2bea82ec3d707b2 0x189c49e4afb8a9e) (w 0x161c3cd8ee6a0bf 0x3740788834a0c3 0x41962c38d30a0c7 0x3c9a1b9c3730315)) (q (w 0x2aa41a14f2787e6 0x419e5428a87024e 0x1f4414f836b04f5 0x9413050698faa) (w 0x24e4191506b805e 0x1df42798f0e9273 0xdce1b981c489e7 0x30363cd839b1819))) (q (q (w 0x2d52787c69120bd 0x3f0c680505f96be 0x41b614587c29f87 0x41be16284b50df1) (w 0x2eac1cc906d0641 0x125c226506d951e 0xf4c2e78beea0e3 0x23d44cb87e4a0e7)) (q (w 0x163c1ca8cb8a0eb 0xdd61ba8deca0ef 0x41aa465c8cb02bd 0x34a43354ded8526) (w 0x41ae1f28f0c9a53 0x264a83cc5551e45 0x154c6dd49938796 0x1dc408a89789b77)))) (q (q (q (w 0x2de60a88b7892f3 0xd4283dc745019d 0x149283ec23d07ee 0x1d6c19a4b319662) (w 0x16cc36387d2a0ff 0x333666685248b67 0x30625a0c0631681 0x2422050819186)) (q (w 0x42163b285aca107 0xf4c843c8bd0fc5 0x422e403878ea113 0x1524791508d8d3e) (w 0x1dcc404878ea11f 0x1e6c2e78c30a123 0x2fec3a7903aa127 0x1e6c2e787e0a12b))) (q (q (w 0x42664058cf4a12f 0x3ada55ac5871569 0x12246234eb78482 0x3fea84dc6510caa) (w 0xe8c829509d83e2 0x7440b2509f8ede 0x2fb61f48bec83a3 0x428633e84af08a9)) (q (w 0x428e09f806502e1 0xd4a852c6e31e29 0x260c6cb50a7861a 0x1e4a854c79b12e2) (w 0xa8436350ab8ef2 0x161472a50ad8922 0x42be2ab90aa9cab 0x309a858c7530a35)))))) (q (q (q (q (q (w 0x129c30f4c2785ba 0x42d6237859ea167 0x3cf25afc30d16bd 0x1b1a79ec77f07d2) (w 0x1d0c78a50b7852e 0x201c34986e30f1e 0x429634990a4a173 0x5e285dc5871a15)) (q (w 0x12a437e50bd80d6 0x10fa85fc7270e5e 0x61462450c18066 0x30c2055c3790156) (w 0x1244805437998ee 0x2cde3af8b369893 0x3f32763c7631d8d 0x1dcc81a4fcd89da))) (q (q (w 0x2e463b88b90a017 0x42e281ac7732131 0x1dd47b150998ef6 0x89e3b782269ec7) (w 0x2cba808c4812021 0x1dcc7c24b2f8eee 0x3ac63b38eb09f0b 0x3de285cc7651a4d)) (q (w 0x1d945c44f799026 0x391e3b88e469713 0x2d025bcc78516f1 0x1dbc8294b41829a) (w 0x3ade34a8eb6a0a7 0x25ca725c6891c95 0x1dc475749738f4e 0x29d62c88a749d5f)))) (q (q (q (w 0x39127a6c00d1e99 0x1cfc70c4e458f4e 0x30960ed8c249c33 0x3bba753c46f1d4d) (w 0x1df471c4eef8ee2 0x3e963b88fa49c73 0x3b72804c2db2011 0x164477f4edd85a6)) (q (w 0x408e34e90229dff 0x4152375c80f0dd5 0x118c26e50558d2a 0x1d2c34144dd89be) (w 0x1dcc7b344df8cfe 0x1a0e18590448cff 0x3912757c4f11d5d 0x16444a24e458ffe))) (q (q (w 0x1bae3b586ea928b 0x3d9e2bc858508c1 0x1fca724c0df1c91 0x1d0439f86ef0bce) (w 0x411610983248bcf 0x1e3a861c8031879 0x2ecc19450c58ef2 0x432634f8d66a18f)) (q (w 0x413a865c4890fad 0x4302827ca87150a 0x3de43278651090e 0x1a7c86250c18d66) (w 0x39c63bf8e70a19b 0x4d27a1cf4302bd 0x1a7413150cf8212 0x1efc67b8c60a1a3))))) (q (q (q (q (w 0xd02869c7350e76 0x19a286ac35f06c2 0x192c2204c6b98d6 0x3a325cfd90066) (w 0x48429250d780ca 0x1941218266a1b3 0x34004811aa1b7 0x43762228c408237)) (q (w 0x437e53985230242 0x176644b892b0bb1 0x72c0e681e70315 0x11842bf85009257) (w 0x438e41a88dd21c3 0x439609483030689 0x2c442c88d1f0a01 0x217c0794d1f951e))) (q (q (w 0x42479f40f39ae2 0x4dc07c81729e7f 0x4340358fbca1cf 0x43ae5aa8428a1d3) (w 0x43b62fc85f108d1 0x3a874c55321d1 0x1bc426f50ef8266 0x43ce11f8260a1e3)) (q (w 0x3ef27abcf571f25 0x3fd400750f584be 0x96c0bc50f7a1d2 0x3abc87b50f98832) (w 0x4342a990f90442 0x2d54879827aa1ef 0xe8c185800f00ca 0x1dc41978335075e)))) (q (q (q (w 0x3ef2879d0e9021a 0x43cc2a9810d04a6 0x3c0f88f5884a7 0x4343b883330616) (w 0x43da7dec55321d2 0x43cc1298fbd21ea 0x28c2129c10d0aa6 0xe3c3004fbd898a)) (q (w 0x42cc30c460185f6 0x43a63ff8c3ca167 0x161c3018af314e5 0x4a409580f295e7) (w 0x16d430d50f3824e 0xabc38a44d189a2 0x1ccc7ba50f5854e 0x43de1f78d109eeb))) (q (q (w 0x30c287cc2451b61 0x77478550fb95ee 0xbec76c84089e17 0xfc0974ed987a6) (w 0x3aba097c3430682 0x3b924bac10112ea 0x3abe00585e5028e 0x2dca634cc690fcd)) (q (w 0x190431f84770d4e 0x1e842e987e088ef 0x43fe478844ca1fb 0x44062e985d516e5) (w 0x440e4c788d90811 0x11a2882c2fd0fb5 0x39c2269c4d3099a 0x1d5c28d51079006)))))))))) (q (q (q (q (q (w 0x11bc30351098e86 0x204c57c510b8c12 0x1a748554af98eee 0x1941218268a21b) (w 0x1a5c34e8a58a21f 0x444e3ba8a0ca223 0x44565208813147d 0x445e4e68553147d)) (q (w 0x8e288cc8132199 0x197c88dc8311122 0x447e44d8924a23b 0xb445b950b5a16a) (w 0x1de46b351219cd6 0x28c2891c9bd139e 0x2a641ab51258d3e 0x44a60748cb2a24f))) (q (q (w 0x189c12286910cf9 0x44b60368260a257 0x102a394c6fd0e51 0x2a2897c99d11b2) (w 0x5c32c5131a08a 0x44c60748d652262 0x44ce0fd806d02ed 0x43143c787731425)) (q (w 0x34044478236a26b 0x43a63b990e8a26f 0x4462508ca131422 0x17543f351198ebe) (w 0x44ee2a48b26a273 0x44f62e485791dbd 0x44fe3b9877514c9 0x3ca8a0c1271e85)))) (q (q (q (w 0x2dc02088f30632 0x29cc00f818f0c62 0x14043df87bb0a46 0x2c445478c370a06) (w 0x418484b8995132e 0x18c62e784e30f36 0x2dc02084971881 0x29cc301801f085e)) (q (w 0x2c7c28185010a46 0x265c4cd8b11186e 0x450e2e784e3132a 0x350a768c1db1da1) (w 0x15a42344d4399c6 0xf648438c6ca28b 0x432a843c2330dba 0x9c1314487890e))) (q (q (w 0x3844ed50cb84d2 0x6ba8a4c0e9228f 0x62a8a5c2a1053e 0x1662066c0cd0ae2) (w 0x19622b8c8951242 0x16661908323003a 0xf0a490c31d0c89 0x1a028a6c27504f2)) (q (w 0x453e3c0824708a6 0x45462e685c91aa5 0xd548a9c23d1921 0x25da8aac77906a2) (w 0x374a4bbc35122a6 0xfcc3fe4dd38212 0x3ede1c68fb6a2af 0xdea81cc7832071))))) (q (q (q (q (w 0xd0a8acc7510eb2 0x11528adc2fb024e 0x23ac226515d8096 0xabc11c515f9aa6) (w 0x1a1622a8684a2c3 0x458e0bb80bf02f1 0x2d628b2c79b1539 0x3aa433651678d9e)) (q (w 0x3aa63558b728cdb 0x45a640587730fe9 0x14a28b5c77b0fe9 0x20d487f516d824e) (w 0xd6c2218d72a1ff 0xd1439d8f989ae7 0x45c60818170a2df 0x5da8b9c1290a49))) (q (q (w 0x7c87951758286 0x49c5a251778a02 0x14a25a2c5cf03c2 0x14ea8bcc5cf1f56) (w 0x10c410a517b97b2 0x7410a517d8c7e 0xdfc1c5889ea2ff 0x2c8e5918408a303)) (q (w 0xd5a8b3c68922cd 0x1d1c1a951838276 0x461e2c387b0a30b 0x3586224812b1ac1) (w 0x1eea8c4c1e1081d 0x3a0e741879d0afe 0x15028c5c3fb1a21 0xcc25ecc14f17b2)))) (q (q (q (w 0x115a8c6c73f0e9e 0x1b4c5b9405380a6 0x2ff65fe915aa31f 0x3eac55489410fcd) (w 0x46462e7812707a6 0x16628c9c2d316e5 0xbec1918343016e 0x32546698d97046a)) (q (w 0x31e4461879b071e 0x45944ca8a8f133a 0x199461f519587a6 0x173c7d591791552) (w 0x45e609383d32322 0x1f8a8cbc3cb22c9 0x3c86367879b1e42 0x2a728ccc5cf0c05))) (q (w 0x26646cb87110806 0x2f544aa8a8f12ce 0x1e6c36786a312a2 0x3b2e7658410a337) (w 0x25065538aa91281 0x2a9e1e98127167e 0x8cecc391861 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(41,126457663250599),(61,127006949040225),(75,549707644132965457773498335366),(83,27203708975687023498149892),(84,81073589989720068),(85,42208100642531451327920473807355355291),(93,12544200348019135275027),(94,130869245464505973024653331),(101,15237582613718174720022),(102,116010960257179),(105,2515249074903823188992562502352900),(121,15717068780756244143063044),(141,954862087519248519),(150,1992356458997280194564),(151,767606847874518221259964350482),(154,100615582834820),(195,38387896215219308503482400),(196,9224227824150620029075),(214,8117414171977224265868),(224,8228238735114278961292),(232,10330307299411780313096),(274,99517413433477),(275,1031424932129906845),(293,8560329705975069728903),(297,117110941851801),(298,314474553079800153585719427120),(313,220455974060076),(315,192970331111500),(322,114859759342597481028755488),(330,135255501242549),(333,140753059455129),(346,130870278536229392593764366),(374,106115355779217),(375,9445881516148374479001),(386,14905230450026009223186),(399,1866130252360779871084523250941964),(407,103366241058964),(412,9445872482560035258516),(420,77380329298372757644959878),(421,9076811516241478590614),(424,104465886920854),(428,2892057),(435,155039394127890),(436,126035017979635242799349786),(439,1130507422466949268),(440,14020088513050473570349),(441,549711270947254737214635131022),(442,609140252142192199291855085715),(443,140753059111093),(444,13245334269153927553118),(463,19345063877848428137775132),(464,37478951172067865758367772),(469,139100905971886),(482,9298023808193998979227),(484,1135011022027219100),(493,4648867771589669011500),(494,14757962747159199006766),(497,140200686117036),(501,12953575596),(505,140200551833772),(511,1445708812874547232),(522,135255500726356),(560,224306412503116),(571,59152937982236026147248892085931458596),(578,594278926303732231058777817224),(579,1153060606586691772),(589,13208337187768711651407),(600,1400652473018236948),(616,77380144799411770892746909),(617,123709689569425),(618,72845344589573134576918664),(622,131956429430928),(623,1071984270166769830),(633,1148538315999994054),(635,1720506457818644542),(636,623995531359238162279860240532),(643,63140865368410444705342629295335899156),(650,990910679573102740),(654,42540427918930990282003340103442391188),(661,15237582613718174720038),(666,106115557138606),(668,999917878962077846),(671,135802303979668),(673,9003024538847128756372),(687,1531276106215890964),(691,7084351447509968093238),(695,9371954918370892693659),(696,29017651170518961356374044),(697,1139548704904274066),(716,762601289559132622183368638470),(721,123709890928846),(726,140753864679577),(729,42540427933790804778689814218281549996),(732,9445881522748665798861),(738,348491018973000083529987739477332681302177),(748,4649011904371877331020),(755,9445881518349948297423),(759,1108005919353659542),(765,628941247698974383220416757902),(768,38388006895667805359087654),(775,77379554494591463348224176),(786,222108194734179),(792,2576175537922770207514964557209624),(805,604185167070210948325298184340),(809,1062977070777794724),(812,3689546993467687747588),(822,7261652348774667755357265938145318),(823,131407277514886),(824,19647332212727234408218646),(831,17114734821),(833,125906229338259),(834,609138438938087858917432672390),(858,103915996954781),(862,633898146676441616215547707565),(869,633901471333153050184327233708),(880,33854018585804027250196524),(885,9408979023553701093557),(886,77380144848956864486310063),(910,37782510954692559136620573),(914,633901471333153050184327495884),(916,5152328797761643523430703074508974),(917,9445818464103182475345),(926,1927607717301207090),(970,127006949040254),(971,17181769944),(984,4612100396326712680473),(987,1022576255403432186992226877477),(994,79172421296209),(995,1265547233580154912),(1003,1153060608667254972),(1005,11363577188362316300313),(1013,75566940623001156706558099),(1020,1153061708313116862),(1021,113260906021007),(1042,73753035317191154129739940),(1043,1400667318371532822),(1044,216055242866692),(1045,3449113),(1046,19647258394216945212899336),(1047,126033542186047456325828627),(1048,222652312633348),(1049,18135842874288826065534996),(1050,224851335888900),(1051,9482761486902056362120),(1052,815249949113524358),(1053,309521885637935054160797081617),(1054,1535796199658586172),(1055,11843318661460032880688),(1056,29319919505397767626555414),(1057,1445673074249875476),(1059,3252489),(1060,3318025),(1061,3350793),(1065,3318031),(1066,3350799),(1067,3481873),(1068,3547409),(1069,213858904293420),(1070,216057927548972),(1072,106390158035979087915786269),(1073,3318039),(1076,9445881522749001547966),(1077,3514649),(1078,3547417),(1079,3186971),(1080,3219739),(1084,3416349),(1086,3514653),(1087,3547421),(1089,3318049),(1091,3219749),(1092,3252517),(1093,3350821),(1095,3252519),(1097,3350823),(1098,213861052039244),(1099,216060075294796),(1100,1108013066782941337),(1101,220458121805900),(1102,222105241501740),(1103,224854020571180),(1104,222657145061452),(1108,3350833),(1109,224307217989731),(1111,7859258829189088985235),(1112,1715922041267961924),(1115,115154169283443240294711316),(1116,37782916774054983438467132),(1118,3137847),(1121,3547447),(1122,216060880781411),(1123,1032479775865302696979031826468),(1124,8191322747111268819079),(1125,19647332235236435579551764),(1126,103366375415941),(1132,3547457),(1133,3187015),(1134,3689691126247949647876),(1135,3252549),(1136,3285317),(1137,3318085),(1139,3219805),(1141,3252551),(1142,3285319),(1143,3318087),(1145,1878068121400131634),(1146,1896082519909613618),(1147,9002984002601855197205),(1148,1945622115810689074),(1149,3252585),(1150,3318097),(1154,3318109),(1157,2793793),(1158,1445724207111176252),(1160,9297978754048064987190),(1162,19647258394216945212899348),(1164,9002984003701568995476),(1166,972861642219069576),(1168,881445952805698018997334089749),(1169,1153060604975915181),(1171,1040435979809554582),(1173,549711270910478341008260219022),(1174,1134992872366907445),(1177,1107989974220185750),(1179,11806479192864883712025),(1180,762589200042650530362150666244),(1182,1044962122311188663),(1183,1950092727203282966),(1184,115759333124481663594061846),(1186,15385147564608570695757),(1187,3449189),(1188,3481957),(1191,309521886228302928163606331430),(1193,3449191),(1194,3481959),(1198,77380587633871627382128813),(1200,707150363917205638),(1201,633901773896676373164203933900),(1202,103366375415972),(1205,3481969),(1206,633901773527669425848832401556),(1208,1860053722890649650),(1209,9408969986663605567636),(1210,118761551470739),(1211,1148522370866446486),(1212,117110136520837),(1213,1098978926540259461),(1214,100616522317956),(1215,38386863152510234679238678),(1216,1148555909729329329),(1218,562996686222671901),(1219,11400574283493642354724),(1224,3137877),(1225,100617260572735),(1233,563017029335293981),(1234,96718234826099057001496593),(1270,13134568226422339821604),(1272,4612235505416387600413),(1278,2535581006341135234069834351542292),(1279,15571017941),(1283,29319845686888028388589600),(1288,8781650078267037679670),(1334,12618036870511105556559),(1335,103366241001605),(1336,1720444885033271358),(1337,1540282755446382614),(1338,1878069770868924493),(1339,1720444882952806462),(1340,3416421),(1341,279807698323500494243930701892),(1342,1265563178176659478),(1343,28412966809682178847457288),(1344,11363577188362450542617),(1345,9408812373322977894598),(1346,3383639),(1347,3383607),(1348,2547993),(1349,18740379584583234373206036),(1350,25691961310803128658108438),(1351,3416445),(1352,37782916796576829731733536),(1353,37783433354953239219109968),(1354,37783433354953239219109920),(1355,37783433323428041827393568),(1356,1071984270166614182),(1357,10330568524683647590420),(1358,14093884496544566927422),(1359,1153061708313116883),(1360,26297272838392927807021076),(1361,1396183508611162134),(1362,13023973324872827199510),(1363,38388006882169101775986713),(1364,1540282755446104086),(1365,959353042293014660),(1366,15200680120022714261529),(1367,1396149973036736534),(1368,140204713017564),(1369,9445881522748330311893),(1370,12544348973408069525524),(1371,140202162692249),(1372,815235655194001542),(1373,99516071190662),(1374,3383679),(1375,3137917),(1376,84122774159492),(1377,10268893316),(1378,7969714102104837226630),(1379,3121521),(1380,309521886228302930912586989648),(1381,11363464594523139842073),(1382,11363568183911840456729),(1383,9445872512251077689564),(1384,1013428673683046536),(1385,972883632652992648),(1386,13208364209916567396422),(1387,14563876948),(1388,14563311640),(1389,14563876960),(1390,14563409944),(1391,2892061),(1392,9408979022452780179644),(1393,9445746394417134698656),(1394,3468402264857574031380),(1395,2531613),(1396,139103053717710),(1397,141295700901952),(1398,135255501242420),(1399,9445881522748867182780),(1400,1148557007965921461),(1401,37782510954693660796125206),(1402,3137889),(1403,1724931989905735712),(1404,1139543212446908631),(1405,1153056760108163285),(1406,140200551858348),(1407,3449141),(1408,1855536379099480096),(1409,1445708813008764960),(1410,7969682573058013659200),(1411,2941271),(1412,2548021),(1413,106115690905654),(1414,140200014823574),(1415,140200014921878),(1416,3416405),(1417,1589821251701587988),(1418,128105990357056),(1419,29319845709414273399390228),(1420,29319919527919614859722784),(1421,1860056472475123774),(1422,1589840494832894014),(1423,3514721),(1424,2892097),(1425,1391648023146627120),(1426,1720444885033402462),(1427,139104731537624),(1428,3449173),(1429,1866192158128120523177374324523020),(1430,25692699239112873404039188),(1431,123709488251030),(1432,115465033918161135642271766),(1433,1720444885033402430),(1434,29319845686888028522807328),(1435,140204713017532),(1436,29319919473864323226796064),(1437,102266729513125),(1438,14093884496543291547703),(1439,14093884498192558989367),(1440,127008022601863),(1441,3137857),(1442,38386973832963681350451225),(1443,38387453479834795660148768),(1444,38387896273750158727315488),(1445,37783433282889047305846804),(1446,69823731201487537983512728),(1447,7010469897823791005838),(1448,689132662241525788),(1449,707149264204234888),(1450,12953534641),(1451,1153054008711544992),(1452,314474553079809160784839688240),(1453,11363577185613537116185),(1454,17249050750),(1455,9224227824150620070045),(1456,117108257234996),(1457,84122639433780),(1458,14130714927699797540944),(1459,3023207),(1460,7748766872050519959116362566647870),(1461,9445872508951536042172),(1462,38385793097219529056239648),(1463,13208364209916567248966),(1464,1099004215777730738),(1465,3320765255823988736044),(1466,140753864761559),(1467,140753864687702),(1468,118209782366343),(1469,140753864687799),(1470,2007092),(1471,1098981675319402643),(1472,1098995419684708499),(1473,1855536379099578400),(1474,1153054008711561404),(1475,103366241132692),(1476,1139548159443738805),(1477,9445872513898734166197),(1478,1153061705292841113),(1479,9076901584935490994326),(1480,990910129817165977),(1481,1148522370866495638),(1482,2007124),(1483,12953510023),(1484,7305734894393693896839),(1485,9445872513898734067869),(1486,77380587606836832189685934),(1487,14093884491596093440062),(1488,1108020210789826710),(1489,9335025395928627650708),(1490,995415378712182941),(1491,121510330744989),(1492,105015844151461),(1493,3416373),(1494,1153060607593439420),(1495,9445872508949925167261),(1496,9445602264933125587089),(1497,2793781),(1498,25692699239113973116993556),(1499,14563876950),(1500,12581165904211053658180),(1501,257522057164249056065618214932),(1502,7748434238013413949587),(1503,7748456756011550802067),(1504,1071984270166769847),(1505,9335151479123860496532),(1506,104465886994582),(1507,19647258416744840498020384),(1508,3514709),(1509,140204713083112),(1510,9297843613625530097688),(1511,1108003718786638002),(1512,1085495066498465928),(1513,1013428677844189334),(1514,3383655),(1515,1720444883154198590),(1516,9076798001593164685478),(1517,1139532215585702045),(1518,15384967400829514850324),(1519,140204108873921),(1520,12544348967910376710169),(1521,1044962118955237511),(1522,1139548159779184797),(1523,73752518749803148616515732),(1524,115457101719126400442097726),(1525,1044941228570157192),(1526,9445881516148374560928),(1527,115465033918152339079282710),(1528,118207768879236),(1529,1044941228167446664),(1530,703187724824897537175839735820),(1531,968374537145335958),(1532,1139511323186667668),(1533,135255501217945),(1534,215421214167891416914290016281),(1535,3121461),(1536,37783433305389451108917273),(1537,19647332235247982129479712),(1538,14967038078),(1539,3121509),(1540,1391681012522254396),(1541,117107988676660),(1542,14020097521897922011165),(1543,106389641590200916993515552),(1544,1445688469291941908),(1545,12618144956902162473030),(1546,3121463),(1547,314474552304843223513463930918),(1548,11437553318590417354790),(1549,14020088513050473963612),(1550,9445881489759759761553),(1551,9445602263833748177041),(1552,38385793119740276106379296),(1553,3121473),(1554,4612235510912603635741),(1555,936844940499099784),(1556,972865490979594373),(1557,1135039063399112876),(1558,19647258416744840497987604),(1559,1400688211777126460),(1560,14093884496544566927454),(1561,1387154318989631508),(1562,33854018585810625662386222),(1563,3449175),(1564,1724930340168548422),(1565,15790975944126590918748),(1566,9445881522749001547998),(1567,38387896201690914952200230),(1568,3320765255821304053764),(1569,623995533130310267332200071364),(1570,130307698565256),(1571,9298240007367881752712),(1572,138554573168781),(1573,9335097462319832473764),(1574,1531305793096949828),(1575,1589839396126556220),(1576,37783433305410893599178784),(1577,141304357945456),(1578,1387141674270367780),(1579,3689754181594427990020),(1580,100617461989524),(1581,12618144956902162448454),(1582,12986944727638283395089),(1583,139102919516317),(1584,12544348966810663755796),(1585,11806488200064608370720),(1586,9335097462319832735908),(1587,117112149426308),(1588,314470926191642825358326612016),(1589,886458763938104537795170590758),(1590,1396149973036736550),(1591,8191210138977971609742),(1592,139100905914525),(1593,139103053660317),(1594,628940642424331266672850813070),(1595,3137895),(1596,3547445),(1597,127006076666023),(1598,9076897063191639670932),(1599,99516339626118),(1600,1932097572764876880),(1601,1724931989905834064),(1602,869299194305052817),(1603,3121495),(1604,140753998979285),(1605,3514711),(1606,2810167),(1607,8560320698775009263749),(1608,100617327853740),(1609,38388006895679902000398401),(1610,11437553318590417379366),(1611,1108019664926867681),(1612,12544222866021097578525),(1613,864776896871931929),(1614,1540278906014556182),(1615,1711437685778513980),(1616,9445818439364641030301),(1617,29319919527907518889558048),(1618,1927574729066332182),(1619,1535780805556273184),(1620,134156593717473),(1621,1153056760108196056),(1622,127008962560166),(1623,1540282755446382662),(1624,134155519844545),(1625,19647332235247982129446932),(1626,123709488111797),(1627,74357239914028594649227462),(1628,37783433305411993916112928),(1629,9445840978806006530200),(1630,38386973855493775927328800),(1631,2531609),(1632,140753059373269),(1633,9445602261084499468448),(1634,968374535333134468),(1635,140204578291884),(1636,37783433354935644885319712),(1637,11364045576467592421401),(1638,28412966863738020437475350),(1639,28412966809694825110355993),(1640,9335137999664684073136),(1641,14020088513050473668653),(1642,1441249191900184608),(1643,63478344906699133715569547204308222012),(1644,17249050688),(1645,38388006873149807557795872),(1646,1148555359906676919),(1647,1098981675453816996),(1648,140750441808029),(1649,106115557081245),(1650,140750441791645),(1651,9445687834974842683420),(1652,810733700538114069),(1653,27808503967428858670661652),(1654,12987016787982039646225),(1655,1873612350461542432),(1656,125350030385157),(1657,140753999036645),(1658,140753999036597),(1659,3121493),(1660,40546159957512829663711936759556907028),(1661,114860497212360430753120276),(1662,11400650838089163833364),(1663,140753864818919),(1664,217707194990636),(1665,2140029502323630850052),(1666,1896066026362781716),(1667,10330415389651463372805),(1668,218254266122244),(1669,4612100396326377136148),(1670,1062977070778040516),(1671,38386973855493776128655380),(1672,9445881521099733999806),(1673,8191210155471317213334),(1674,977398781111894113),(1675,131956697178221),(1676,37783433251362199170162708),(1677,1711436584052219964),(1678,1711498158918287452),(1679,15385147574503101579341),(1680,15503515702),(1681,38388006841633956014825492),(1682,9076653868811292082326),(1683,1098981675319574661),(1684,257522661627167870579594543126),(1685,272378244514514778272773226518),(1686,2810165),(1687,99517815898244),(1688,15385147558010427047996),(1689,130306356584580),(1690,130306356584585),(1691,3023201),(1692,17249067072),(1693,58035006949893827085934615),(1694,17181630677),(1695,38388006841633956014825497),(1696,17248559230),(1697,9445746381770133455005),(1698,279807093712985204193264795680),(1699,1107994922022486151),(1700,37783433354950489835978772),(1701,15200680126069894455316),(1702,4612172457770383466516),(1703,99515734925349),(1704,13134635782615975370820),(1705,217709342736460),(1706,9002857884217955819673),(1707,1144046262788087982),(1708,14020606485282543321180),(1709,38387490413869084560539692),(1710,1148538865957093533),(1711,85767611424789),(1712,886468435123296013547863326727),(1713,1098977826827509908),(1714,11363577184513824161817),(1715,139104731668712),(1716,1720444882952634419),(1717,17249050736),(1718,139104731594945),(1719,2793753),(1720,213856219611140),(1721,6937193211099269804917620864696407),(1722,869298094457880736),(1723,12986944728738600034329),(1724,26297162157928486757777430),(1725,38388006967746293205008422),(1726,13171484235866900856880),(1727,9445881518350417797303),(1728,27808430166941764950343700),(1729,9445602261084499345565),(1730,13208422760010325221446),(1731,12581242475300793319484),(1732,8117414157133615890579),(1733,62870636653085369849487502),(1734,15385147558008749203476),(1735,1873533183275270176),(1736,1544804499364626494),(1737,309521885785468468857410125844),(1738,77379554476576516559077533),(1739,14020088513050473963580),(1740,972865490711134341),(1741,135255501349080),(1742,15504023768),(1743,140753663484120),(1744,132506655138008),(1745,846776246755106969),(1746,140750441848848),(1747,12987070831177568526368),(1748,1107986125592977431),(1749,1130537659506532500),(1750,9445818439364976763040),(1751,1747442840008957956),(1752,1148524020133937318),(1753,103366240837765),(1754,9445872513900143747260),(1755,1035945576267300947),(1756,9076843046387410083975),(1757,959382182505652377),(1758,636364051456599911014700556424),(1759,1535796200598241372),(1760,124807187701924),(1761,124806717800596),(1762,77380661420849018577494191),(1763,76473561187228334476247204),(1764,1153027618216861757),(1765,1085473625753428145),(1766,9445818439364641202336),(1767,14020088513048594579485),(1768,9298023808193663434908),(1769,1031423832416788613),(1770,9445746397715736297553),(1771,1108016912255041711),(1772,9445881522745175892149),(1773,1107986125795221654),(1774,2576145825245948775514051426254880),(1775,9335183005420965167254),(1776,13208364209916567396390),(1777,100615380787239),(1778,999899734335553686),(1779,1148524020133961878),(1780,38388006850642804537008153),(1781,6494006103054195196039),(1782,851275448470118533),(1783,1153045212618424492),(1784,954848893111279751),(1785,104465887043719),(1786,1139534415078768788),(1787,126035128867289459990429732),(1788,139101174472878),(1789,12544348966810663952413),(1790,77380661402831873436532908),(1791,9298194926832661831741),(1792,138548934615101),(1793,767600205018338591858888204310),(1794,37783101318059662709923844),(1795,140200014921881),(1796,140200014946457),(1797,9445818439364506919072),(1798,9445881518899099713708),(1799,104465887043734),(1800,3136320334185749331972),(1801,7221305374369186113955629134807062),(1802,27808430103891370167156756),(1803,1080994217999442085),(1804,77380587620358628872519861),(1805,9076766473646993752159),(1806,9445881522749001416894),(1807,1787959290313760772),(1808,869298093987987519),(1809,1837530776884428881),(1810,9408965480865357799581),(1811,118209647976595),(1812,153383080083460),(1813,3173083187703512612868),(1814,38388006895683750760792096),(1815,4685909893919564873760),(1816,1396149973036482579),(1817,1396149973036507155),(1818,1531277205727518788),(1819,12987079838376621940768),(1820,633902378470248625024578281678),(1821,314466089898014508338383159316),(1822,1148540514956067020),(1823,140204712845505),(1824,887303695062114436),(1825,73752592536779443454517405),(1826,1148557009576632508),(1827,8117540287063797440645),(1828,1823973793681547270),(1829,13208440776058035019846),(1830,911158024905821670478988050469),(1831,14094708658021262041135),(1832,53199119357155448965939336),(1833,53199119357155448965890183),(1834,12987016787981436035104),(1835,111225861386506744800010320),(1836,12987070831176964505632),(1837,14020097521898996146236),(1838,940910600596194861120471334972),(1839,1711436584052072507),(1840,1711436584052023325),(1841,9408965508355497582782),(1842,14429642884),(1843,1720444884831576111),(1844,9408979022453853921468),(1845,4132476041012858945552),(1846,1098981675453816980),(1847,9408979023553701462238),(1848,1153061709319749815),(1849,1139542110049312935),(1850,1396146124343336982),(1851,115465402853036562720612384),(1852,1004420927289540672),(1853,7261894951168312449307894763348000),(1854,841829755485587614731245502468),(1855,886471457437845056170932953120),(1856,1153061709319692471),(1857,940932357460450251106844975108),(1858,1135029716073300092),(1859,13134568226422474448964),(1860,1513271053555212304),(1861,107598235323386772811522116),(1862,115465402853049207104331808),(1863,940942028867007175288410374204),(1864,9002898420463094104198),(1865,972895727079120967),(1866,14610325754071686414352),(1867,114852565098902885035974693),(1868,1720444884026376251),(1869,5111771402567281864138860839272596),(1870,130857387728993),(1871,9408979022454189686972),(1872,74357830281905344559374511),(1873,959372835784401053),(1874,2535581006341135292622127065735221),(1875,37783433336941040001228877),(1876,309519165997544756920166334510),(1877,42540427923887284501318277863484997820),(1878,73752887684684622807072900),(1879,1040455223477985427),(1880,9445872508951535780027),(1881,7708157486397782161131526119137362),(1882,1585320401323024416),(1883,1108018014988058799),(1884,38388006895683750760775712),(1885,2941239),(1886,1616826354777866278),(1887,1824027674583752780),(1888,1783495277937418316),(1889,9076820523440733208726),(1890,1004420928631717972),(1891,120960709206164),(1892,1400689310483333182),(1893,29319919527907518755242016),(1894,140202162446514),(1895,12986944727638081798161),(1896,12987070831177568362525),(1897,1130537659036631188),(1898,609136625549340423124380074134),(1899,869294244891959444),(1900,38385793119740276307787798),(1901,1711436585126035547),(1902,4612194975767178092576),(1903,29319919527918515347783700),(1904,633902378359595187678180262094),(1905,13208945174268498190374),(1906,8523395679932774531204),(1907,38387896273767753061204000),(1908,66498484090639526938181777),(1909,7674638264415596716172),(1910,1148557009711145135),(1911,959366238379032733),(1912,1148552061573202136),(1913,1144046262788169902),(1914,12544348966810663755801),(1915,16174760113),(1916,130307430326404),(1917,1468220762757849127),(1918,1607835650211070020),(1919,37782769240641937435402317),(1920,11437445232199360462895),(1921,11437445226701466550279),(1922,51509674068472335329081600336944316420),(1923,707145415577936006),(1924,9799082121),(1925,11806208974138261053457),(1926,1107989974220161199),(1927,127008962560183),(1928,12544240884268098854917),(1929,4237628914444381568880963815269158409134899238),(1930,1148548762434330850),(1931,14020088513050138124341),(1932,131407076188294),(1933,37783433354953239218593817),(1934,1724945734069534770),(1935,5192928283521803777459651633201326),(1936,38388006967746293205024828),(1937,140204108947672),(1938,972894631594852500),(1939,9445881522748464226476),(1940,77380661420845722727334094),(1941,9445872513900143747292),(1942,12654975401803033411664),(1943,15680241429891131244592),(1944,9445746397715736297565),(1945,1108009217821393049),(1946,140203102314649),(1947,29319919527919614859411478),(1948,74356907723996135383269511),(1949,1540298698834763798),(1950,1148557009173881015),(1951,7969808679346279424133),(1952,139104731463873),(1953,28412966877236173258014740),(1954,111225344855152483302244369),(1955,279807093712985204192258031633),(1956,609136020532996765652402487430),(1957,74357424381469331744276614),(1958,1035946675980648595),(1959,972865490711019655),(1960,118757524643975),(1961,2400525),(1962,9445881489759759859872),(1963,309519165960709828213360525348),(1964,972865490711117959),(1965,37178048044889095121666070),(1966,309514329740872988338164072470),(1967,959370086871089300),(1968,7121298993149721706653),(1969,1071984270166999137),(1970,139104731668709),(1971,1837521980522930254),(1972,129757876101316),(1973,6457112614906776092808),(1974,14020097521897586565149),(1975,9076770979996407218326),(1976,1080995317645303982),(1977,139102651064513),(1978,14093884491595489370191),(1979,272378244514564324466885181462),(1980,139104396026076),(1981,12654934865557425012774),(1982,8265136760400524206236),(1983,314473646385435442613838397520),(1984,1153061707239137437),(1985,140204712902846),(1986,1148555358832697534),(1987,9445872506202488479932),(1988,1616862093402554430),(1989,267426484283635822124312592404),(1990,1540353673946374166),(1991,1031423832416821381),(1992,111225344864159681416273937),(1993,13134590746619634556964),(1994,29319919527921814218211350),(1995,4612122917624860639254),(1996,12617964804669589348377),(1997,1387141674270367764),(1998,9003002018649834406021),(1999,990910679573217413),(2000,10330415389651731947542),(2001,10330613566177009647636),(2002,66498779337639292866560134),(2003,26297272838392927807053849),(2004,12544222866020157857817),(2005,103670074941846170930438166),(2006,1896066026362781764),(2007,1535760461839351828),(2008,15237582615368918777926),(2009,125906699329684),(2010,9445881521099398504670),(2011,11363577191111095369757),(2012,8523368657784919343254),(2013,972883632652992660),(2014,131947905556497),(2015,73752924596187168735658117),(2016,1153061708514320574),(2017,3689610048812018343940),(2018,1544768760739938326),(2019,77379554490087314904318097),(2020,1153027620231151769),(2021,9076770979996205965462),(2022,122060220833942),(2023,36875853429412795251048468),(2024,84122707067025),(2025,1153055660596584664),(2026,11843246591219194896409),(2027,12654849277920501211156),(2028,9002984002601856114836),(2029,19647332235249081641074710),(2030,309504657153557798708773650454),(2031,127558450086081),(2032,127558449897625),(2033,1153055661200564440),(2034,1153055660529459416),(2035,9076798002144061571207),(2036,122060220833927),(2037,93091900179186579986096153),(2038,1099010815800647895),(2039,9445746397716005191837),(2040,103366241173652),(2041,115457101809195093984813111),(2042,1044931881714524295),(2043,12987016787982039588881),(2044,74357129229057803783684231),(2045,869298093988085920),(2046,1130525566757953671),(2047,15385134050509878386741),(2048,11806208975238779346969),(2049,720660062952030343),(2050,752184710319382660),(2051,9003002018649833898131),(2052,9445777906967457857696),(2053,17114833112),(2054,9003056070092773687460),(2055,25692699239116721896177684),(2056,9445872495206566863053),(2057,9445746396616225063065),(2058,11437553318590417354774),(2059,11437553318590417379350),(2060,93696436884977388666396697),(2061,1135039063399170237),(2062,9076798003793396162695),(2063,135256306671832),(2064,1878091758349754418),(2065,9482765990501684011189),(2066,38387453493361538668937248),(2067,9445818463007429746864),(2068,1062977070777794597),(2069,11806353092076257116189),(2070,972895727280881800),(2071,9076798003793396162710),(2072,1107986124788383891),(2073,1044962119425228936),(2074,140203303379125),(2075,9335065929974743187652),(2076,127005875388566),(2077,959366238378950809),(2078,1013428673683046548),(2079,127557644509337),(2080,139104731668711),(2081,1031424932129833108),(2082,11363649242107861958661),(2083,125906363785364),(2084,604184865318429941228973097109),(2085,11806479192865823432736),(2086,84628017489329076144701465),(2087,15237433991081509568534),(2088,1144046262788145329),(2089,125906699378869),(2090,77380587593334832286630045),(2091,1040435979809603750),(2092,9408911461862038323398),(2093,1837528577726980174),(2094,38386715538020300621275180),(2095,75564985024914070546292893),(2096,38388006954232195318456352),(2097,1842018980395655174),(2098,15385147560759206117436),(2099,15237433991081979469849),(2100,77380587633871626241040558),(2101,1107991623487602863),(2102,15385147558008279416877),(2103,131957436235919),(2104,1468229559052197894),(2105,945889557857517472536567668758),(2106,38387896219722907459764274),(2107,37783433305411992103944221),(2108,140204108947609),(2109,9039706321523815121043),(2110,12282355862),(2111,1098994319703179412),(2112,15975452360722967052326),(2113,125358017388679),(2114,140751918243993),(2115,4686022490505305563183),(2116,11474446838077608960055),(2117,1148553161286230248),(2118,140204243321073),(2119,140204108947671),(2120,140204109005025),(2121,115457101809203891151839319),(2122,1044952223686361241),(2123,14093884498193632993367),(2124,17114734823),(2125,623995533130310267332199743624),(2126,869298093988085913),(2127,125907034923189),(2128,609136625549358436973200851078),(2129,824246703007891591),(2130,140203907670242),(2131,1107989974488637606),(2132,314474553079768625088383385650),(2133,134155989614775),(2134,131957302001805),(2135,73753035294666559392768152),(2136,9261364524271848161428),(2137,9445746396616225054880),(2138,307037240588872628475169177628),(2139,1080994217999302833),(2140,103366241173637),(2141,4612122914324513988628),(2142,972865490711117957),(2143,633902075796053850299794063534),(2144,76473561187228334476247252),(2145,9408979023553500029150),(2146,140753864818871),(2147,1535760461839237140),(2148,16980558065),(2149,127555161342085),(2150,140753864892599),(2151,824258247880007829),(2152,125905893900452),(2153,37782326446705681365180436),(2154,1396149423549374502),(2155,84122438541444),(2156,12617996332616565071891),(2157,1044935729871003783),(2158,255042852133805447216663412740),(2159,465523393665058907057361380230751223595012),(2160,1010261835363606417278461640772),(2161,56494725369673081613575009960063975428),(2162,1396163716931960851),(2163,7969961813278951940243),(2164,140204713033950),(2165,1153027620231135392),(2166,17114587340),(2167,84122774061188),(2168,9408884439712303276198),(2169,26296165952668867930267652),(2170,13577312602188096593959),(2171,9445881521099733999809),(2172,1148544911525994674),(2173,314473646385412920766806753312),(2174,1720444884026613847),(2175,3763487110841554223108),(2176,38386900045993434027507756),(2177,1715907196317302832),(2178,11363577188362718978073),(2179,1148557008301703351),(2180,1022438075987951764),(2181,1585320401457225760),(2182,134155788288183),(2183,1044935730676310151),(2184,15637200996),(2185,135801900679222),(2186,1157541660789178452),(2187,1080983215097413656),(2188,16980517047),(2189,3763342978061292322820),(2190,33551565517748463147728900),(2191,191870819483724),(2192,2271852729299684337512623165022254),(2193,8892375562212759486488),(2194,1908848),(2195,74357719601440899416244374),(2196,210469454010749894714980565017),(2197,1108016365720871095),(2198,792724804889419921),(2199,1724914395572043808),(2200,51177001973772328859204177714946842630),(2201,972863841443692689),(2202,1153055660595724342),(2203,2140065532221906542598),(2204,14093884489945752133694),(2205,139104731537623),(2206,29319808824936074953621524),(2207,16576921702),(2208,28412966877248818111520788),(2209,948300457214053257685785829461),(2210,122610379243724),(2211,7822122094977765023765),(2212,954848886466486293),(2213,8744747577974843482260),(2214,864795044384989340),(2215,1044962122311327879),(2216,1783478785128718412),(2217,100617327837351),(2218,104465886970006),(2219,77078245480485829779841196),(2220,1022421581635739802),(2221,11437373172956055117849),(2222,117661570228361),(2223,3763541157889266212870),(2224,1324119320187691014),(2225,972865490711109768),(2226,14093884498193834369086),(2227,38388006967746293205024816),(2228,1148555359906439358),(2229,9445881521099197178046),(2230,12617996332615760011289),(2231,846844681832268992830538719254),(2232,5903665252851260653701),(2233,12617996332616565317651),(2234,7969961814378463568008),(2235,56494056017969720086927536568496480277),(2236,314473646016451012195346997273),(2237,74357129233564150579642518),(2238,59156568543459506915619028903290896428),(2239,1315079681447600149),(2240,1842007985816510510),(2241,1107986125593821337),(2242,1108020211259728038),(2243,4612122914324849532953),(2244,11806353092076257017881),(2245,9445881521099733999799),(2246,135802303979684),(2247,279808000370424894123485380652),(2248,38387453493357689371549721),(2249,279801652587471656092023791662),(2250,38388006967746290789048373),(2251,14094172729670303096935),(2252,12987079838376689066064),(2253,888879336213870784220666568769),(2254,314473646385412919117069566022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc09e8d991dc9 0x440e8818d96a33f 0x46868b28b430811 0x10a2782c0d51e09) (w 0xdf419151a387ce 0x45b62e7916ca34b 0x469e2e886db0fc1 0x13c41878145115d)) (q (w 0x46a61e78e98915f 0x3dd624b8f750a45 0x1eea8d5c0bb1c55 0x227c71151ad8b22) (w 0x46c60938a72a35f 0x46ce3ce85590f75 0x181c304857b1c45 0x4840928834a36b))) (q (q (w 0x1e7c1c387bca36f 0x46ee25d8b72a373 0x10228dec79b1861 0x18228dfc39305a6) (w 0x78482551c19c46 0x35de2c78d76a097 0x45ba8e1c2cd16e5 0x45be093803d0076)) (q (w 0x102a8e2c85d1119 0x53c1a551c78796 0x47168e28238a393 0x22728e4c7852391) (w 0x2a728e5c3d5079e 0x138c68f4a9d9b0a 0x36163a28f329a3f 0x30c4799c7310cd1)))) (q (q (q (w 0x1ac8b851cd8d9e 0x473e2e48b72a2e3 0x3422767c58b1d9d 0x8d46b051d18256) (w 0xab415986689ac3 0x4be714812ea3a7 0x3262714c029087d 0x31e45888fb70e76)) (q (w 0x475e0788d08a3ab 0x373a883c5eb220d 0x23742804dcf872a 0x20d42248526a3b3) (w 0x472c89c51dba36e 0x10bc7458500a3bb 0x239421a90e09d17 0x477e0ee805ca1c3))) (q (q (w 0x478644d89250b39 0x1ef28f1d0710a45 0x16d423451e58d5e 0x46dc7b345b58b4a) (w 0x47a63cc87e0a3cf 0x1e7c3de51eb8fb2 0x47be1e987e2a3db 0x58424e801918ad)) (q (w 0x11d4539855f0a4e 0x47c627185030a0a 0xc128f9c6650fcd 0x347c23043059062) (w 0x47d62e985d50f36 0x47de1c582110651 0x47928efc03d23bd 0x441c51a51e58726))))) (q (q (q (q (w 0x198c4b851079406 0x117c2ae90fd089a 0x4145fc455d957a 0x2fe61c191ec8cc7) (w 0x47b61d988190855 0x2e7a8fcc3e906a9 0x1a026f1d1cd1bc6 0xf9413d424d849a)) (q (w 0x47ee1aa83df87be 0x47f624b849f0e1d 0x1f9424f87a108c1 0xf9c212449f8fce) (w 0x48060438054a3ff 0x10d28fcc77f23f1 0x11d42ce892511c2 0x16442bf8d5291c3))) (q (q (w 0x28ac2db89d8a407 0x34043d28970a40b 0x481e332870e8f4b 0x140c282847511b9) (w 0xac61588084a413 0x1ff2905c7350f75 0x25c2906c1cb096a 0xfa43fb4317862e)) (q (w 0x1f7c4b8520f8efe 0x1dec37890c28fbf 0x38c60948e30a423 0x102a3efc3030fbe) (w 0x25c20c8c1950322 0x2dc09641958602 0x48568778172a427 0x271a0cac79f0329)))) (q (q (q (w 0xd4290bc1f103f2 0xf4444e52198296 0x353e6a787c2a437 0x279290ed05d0bb1) (w 0x2d5a90fca2103d6 0x338a910c3b1040a 0x382c6f7522385b6 0xf8a912c82105e6)) (q (w 0x10a42159227875e 0xb9c29a8f54a453 0x277a7aad22905b6 0xf8a914c1eb03f2) (w 0x48ae212842b05ce 0x1a6c10e86b70ca1 0x48be8368598a45b 0x402611090090a69))) (q (q (w 0x1fda4bbc3fb12ed 0x4ec1fd8b0f0eaa 0x2d5421052318efe 0x48d60fc8424a467) (w 0x43aa91bc30916a9 0x1eac2d9523987c6 0x248c5aa8b9d213e 0xecc8f68b5705b6)) (q (w 0x2d5466145b38ed6 0x248e8ff83a71bf2 0x72a661c6230c7d 0x24e09c809306e6) (w 0xdce4f580e91379 0x1f0a84fc0730069 0x1cd419051ed871e 0x48f603689a8a477)))))) (q (q (q (q (q (w 0x1a44806523f82e2 0x166413f8408a483 0xe2c44e52438642 0x514007524586fe) (w 0x27d2924c14b248f 0x27ba4fac9c701d2 0x48ec3df524b81d2 0x49360ee89a0a477)) (q (w 0xeac3a783fd1c39 0x3bc4dd524f866a 0x27224ddcce91372 0x2762928c9f701d2) (w 0x49564f7925381de 0x495e0f381f313bd 0x49660f381ef1341 0x191292dc06d02f1))) (q (q (w 0x88492046458d46 0x29bc007525d8ede 0x161c2c885d8a4bf 0x7b44dd52618ab2) (w 0xe941da9238a4c7 0x2b21d2c8112456 0x234056523985ba 0x499e02c8162a4cb)) (q (w 0x3a934c18304f5 0x119c495526b972e 0xe92495d06f0df2 0x88466f43a583da) (w 0xfc413d506f8ede 0x89e113926d87ee 0x3d820c1c1832465 0x3c49094f6185ce)))) (q (q (q (w 0x48ce10c8cdea427 0x49be11f809100a9 0x1d5412285f91e3d 0xfec5878b0d2462) (w 0x8e46364f1f8efe 0x33b60f18ceca4e3 0x1f52939c7551a21 0x26e293ac76b0756)) (q (w 0x84904527798fe 0x49ee1db8422a4f3 0x49f61c582110641 0x47469d8b0b1725) (w 0x4a062c489e8a4ff 0x40e2941c4311881 0xab411c5285860e 0x43968728e31250f))) (q (q (w 0x3a944c3eb0305 0x4a240d5528b817e 0x123c1788080a51b 0xfac94681a70842) (w 0x7e45044081a512 0x16ce40c85b2891f 0x248a90cc2432431 0x488240cc81903f2)) (q (w 0x19480148219042 0x488617383eaa007 0x37ba944cfc90856 0xedc1d3928d96aa) (w 0xcbc12d8420a51f 0x4a4e0a5800ea523 0x4a5606b80e71069 0x3a94bc6d70fc5))))) (q (q (q (q (w 0x188c7455299a006 0x403294dca791622 0x355c895500d8442 0x5c2895c7831e1e) (w 0x4a7606880ef24ae 0x270294fc28b0641 0x344c13d52a181d2 0x338c0c14d13a4da)) (q (w 0x4a8e73384088307 0x275a952c6d70e21 0x82450a52a783da 0x4aae8fe90fea553) (w 0x4ab6865822d04c5 0x354a957c3f11751 0x8da958c237111e 0xa1c10b4237855a))) (q (q (w 0x31b48b087e6a567 0x8431a88dca2c3 0x4ad6282832508ea 0x360e8ff92231b05) (w 0x37ec2c9839b1b0d 0x4ade09d903c9b0f 0x3c3295cc13b18f9 0xccc6b186b524da)) (q (w 0x4aee18387790eca 0x428634b90a10d01 0x492295ecd570cf9 0x1d9462c8c7d043e) (w 0x15540b952bf8ef2 0x1d8484852c183fe 0xfe483452c38d3a 0x194c6248034a58b)))) (q (q (q (w 0x4b2669b8714a58f 0x4b2e11e83f706a5 0x3a583cb071c95 0x326314875d0192) (w 0x360a95fc0d1257d 0xe7a6c1c1eb103e 0xd7c159828d851a 0x29c459287bf0f76)) (q (w 0x20ea966c79b0b0e 0x4afc4f7483b86fa 0x41ae8358534a57f 0x48ca967c47523c1) (w 0x48ce1fb926d0d6a 0x330e1078a791985 0x138c43085891625 0x1e6c1ca8d189627))) (q (q (w 0x29e48be85049a33 0x2634789517d9622 0x24245e485c717aa 0x3c4e2c98c6115ca) (w 0x4aec07e810f2525 0x4aec9198e0ea577 0x358c93652338eca 0x32295dc765060e)) (q (w 0x32611e824506de 0x87c95d8df306a6 0xc1c8238c590666 0x49b21b7c7650ef2) (w 0x27626f6c34f1bda 0x4aee51984e31a32 0x37b41a9823d0756 0x2fc8678119119a))))))) (q (q (q (q (q (q (w 0xc1c95f84fb06de 0x43321b7d2330ef2 0x377c3ae50cf9036 0x46410c8629018a) (w 0xeac466896520de 0x90c63e8abb2576 0xdbc9428ddb06ae 0x1de418392bf09f6)) (q (w 0x28d2062d2330eca 0x358c1a9836f87e6 0x3243bc8765060e 0x1d9419990470ef2) (w 0x32662c821f060e 0x358c064836f1be5 0x2ae2064c765060e 0x37b408c436f817e))) (q (q (w 0x3a1b7c0bf06de 0xd4c1b78ab9919a 0xdbe05f8779060e 0x138c5178f1313b1) (w 0xeac51a8a3306fa 0x8f4117811d0ef2 0x3241b7834f048a 0x13ec91980c5257e)) (q (w 0x31406480bf1572 0x2409f811886df 0x3241b7813f817e 0x326062923309f6) (w 0xdbe19983ab09f1 0x13e670783fb1469 0x18a413d8375001d 0x23344b2906f0432)))) (q (q (q (w 0x31406484f886eb 0x14d41ef8f0c818b 0x1de41838ff11ac6 0xc1c83540c98eca) (w 0x2fc09f8ab909f3 0x1de427d8a150192 0x1efc3cd85668193 0x164c6308bc9131a)) (q (w 0x138c1be83ab1446 0xcec4eb836f06ea 0x376c70792850eca 0xc1c3bc83570486) (w 0x47ec10c8964827f 0x1de4064813f09f2 0x4afc18380c52466 0x1ffc57740c593de))) (q (q (w 0x4fe40a85568193 0x9a21b7c1e72145 0x9ec1758375a2ba 0x24f41618d57095e) (w 0x1d641a886971532 0x159e3bc8357061a 0x33fa55cc27d16e5 0x8746254aef8d2e)) (q (w 0x2b1e5638d969bbf 0x1efc59f818f2599 0x245c6458a8f1336 0x161c5728a731e6e) (w 0x37b63cd84e30b9e 0xccc10780d11775 0x2e1c0404f138662 0x19f2040c3b114de))))) (q (q (q (q (w 0x331c7124b878dce 0x35bc54d4cc784f6 0x3e626b7c4e30a0a 0x127424c84a31e5a) (w 0xb7c1354e258bb2 0x3dee7bd8f989e5b 0x35246a58a871c05 0x411e8c6832f01a2)) (q (w 0x3f40c0907b0665 0x8cc5b9506b8616 0x428e21791e0a0f7 0x48ce13d82e90165) (w 0x32f4498929b093d 0x218471785cf2286 0x76c2c484e307a6 0x29e4745849ea50b))) (q (q (w 0x24c439888351622 0x450c65e87e501da 0x2c4c4308e2f0b9e 0x76c2c484e307a6) (w 0x173c7d58a72a577 0x21ac64591f0a57f 0x4b3645d88c11622 0x394a968c1050101)) (q (w 0xefc6d14e5380c6 0x4b4e360827a9b47 0x9ea96ac2b90395 0xeac8298dc11896) (w 0x312e133826b056e 0x1082829d24f065d 0x400c877524f8402 0x7cc08292d7a582)))) (q (q (q (w 0x4b662aa81f31852 0x30a419a8f591a5d 0x15543b281ff020a 0x19409c8ad09a5f) (w 0x4b7640d8796a5b7 0x3d6441c52df8d3e 0x3440f9833502f2 0x345c3cd85931a92)) (q (w 0x18ac2718a3513b2 0x155496f876520f2 0x4b6e96d800ea5c3 0x28ca971c0f90212) (w 0x43ba697cd2f25c2 0x3f22970c1731eb2 0x7cc9704fc987d6 0x1554697821f25c6))) (q (q (w 0x35466a88c1a9a5f 0x3cb2971c0c51405 0x2afc59f4f2d8d3e 0x161c2e787bf25cb) (w 0xdf41d88a2b142a 0x4b9e3cd8105065e 0xdf44d481e31971 0x3c50a906b1fa2)) (q (w 0x37b480192d1023a 0x28ac0f385870b9e 0x34bc3cd92e7043e 0x3c52835c10525c6) (w 0x1ff2968c6970de2 0x1c442e386cd07fa 0x2dcc87982d314e6 0x140c745863f003a)))))) (q (q (q (q (q (w 0x251c4b58a6d0f3a 0x2a144b881951652 0x188c4c189891316 0x28c468b8a2f0f86) (w 0x285484692d10b0e 0x1d541528a351456 0xec435a874f05f2 0xcbc6e1833506fa)) (q (w 0x4140c6862b09c6 0x1ad466350f38eca 0x28bc31092d1198f 0x26244a38f930c7e) (w 0x400a973c5871836 0xccc185800f03ce 0x25244c587c306fa 0x345c97387310c7e))) (q (q (w 0x1dcc84685871462 0x86410f8a351456 0x41483590f3041e 0x4b8c697862b0eca) (w 0x400c41c8170a0d7 0x1945e84839866a 0x3c3518d17224a 0x34407c81091a92)) (q (w 0x18ac3b284e31072 0x4a42879c1f10f36 0x3f440b889a91076 0x207468b483b83e2) (w 0x3441968d492512 0x43cc10c83eb1076 0x4ac95d8a1503e2 0x173c6f6811d0252)))) (q (q (q (w 0x1e6c4ec8a2b0b12 0x9aa41dc62b09c6 0x2b2414984c5247a 0x3d8c96886cd04f6) (w 0x25c43118a2f0d2e 0x43ce1be87c31306 0x29b42308d611069 0x9f425d91c2a24b)) (q (w 0x9ec50a870f0e22 0x3d8c96890350d9a 0x1e7c8928a2f0d2e 0x36c21790f30f3a) (w 0x25ac630850101da 0x262c5428bd51652 0xc243e189831312 0x370c19a837d05f2))) (q (q (w 0x28c42c484e3065e 0x1d943b9908d1a2e 0x5b47aa50f38c56 0x380450a880b17be) (w 0x31845e4898d0f86 0x470e4ec876501a2 0x12ec16982cd239d 0x2b24388835d1da2)) (q (w 0x40d4366827b142a 0x188434b8f6325a2 0x3e4c31f842f145e 0x262459489470a02) (w 0x24c42c484e31836 0x40d21aec8c712d2 0x449450a8a2f0d2e 0x3b406d842f1c02))))) (q (q (q (q (w 0x262c63085010f86 0x18fc4a589491792 0x25441ae87310f3a 0x83c10c88c7122e) (w 0x28c468b91c321e6 0x28ac3b9908d0b12 0x41ac41d8a3513b2 0x34bc315876509c6)) (q (w 0x1ac86b435da5c6 0x9ec1848d549077 0xd745194d2f8d6a 0x10b435088b886bb) (w 0x282432a86510b0e 0x3ecc96c8dc306fa 0x138c505869d0442 0x43ba45cc1050eca))) (q (q (w 0x4b047ac906b9852 0x20dc3c750f383fe 0xcd4007874f00d6 0x88434190031b86) (w 0x1d9452881e70d3a 0x79c41c51c3820a 0x37b4516811d0442 0x20e608287652386)) (q (w 0x30ae32a8c2b0ca1 0x30aa8e1c78b04d5 0x3ecc33f8dc30776 0x28b451a869d0442) (w 0x41445c92d91072 0x20e61ae8765018a 0x1e3c1e3881d0d91 0x1d3c184829f0912)))) (q (q (q (w 0x370c19a86550ca2 0x88434e87651f66 0x30ae55e91649173 0x22e45164fb39306) (w 0x346409c8b049173 0x27840078a5f00ca 0x34cc32851cf89c6 0x22643a586552523)) (q (w 0x155483c91cf0d3a 0x473e3b284fb0bfa 0x37040f8841b2011 0x19467c8a1b04d6) (w 0x277c00785931a32 0x14d450a50098f36 0x370468c806524de 0x2764007811d0886))) (q (q (w 0x161c6f68d0f19f2 0x343e271879b2012 0x10fc720847f015d 0x1f0c17b86a10ca6) (w 0x8fc026837d0526 0x9ac1338dc1001e 0x1e3c0b7816d106e 0x1dcc33f9035052a)) (q (w 0x1a7408480f90eca 0x140c5e4898d146a 0x1a746878a2b0b0e 0x3e408491cf145a) (w 0x138c27d88b901a2 0xd7441c8a030eca 0x8845164839818a 0xcba1aec35d1072)))))))) (q (q (q (q (q (q (q (w 0x28ca41cc1050d6a 0x1554593435d86ba 0x38bc8a18b9e9173 0x28bc2c481db07a6) (w 0x173c4ec8a151462 0x3e42687ca031456 0x21a44d486cd1f7a 0x24d44b583fd1fa2)) (q (w 0x171c79b8607023a 0x16240ed87ff20a6 0x276450a8a31146a 0x1a7c34b8d0f1456) (w 0xecc1d58da309c6 0xcd43a788b9065e 0x1948504f918eca 0x28d2804c24104ce))) (q (q (w 0x1e3c3ff90091a1e 0x1d3c45c8f911ace 0x370c19a83ab0766 0x368c3b2851f065e) (w 0x1f4424190129f23 0x155496d500992c6 0xc245aa842aa027 0x3d0440b833102da)) (q (w 0x3a8e7c7650766 0x5bc133926f848e 0x343c96cc697052a 0x3e46d190c9239e) (w 0x3cb41d552db8212 0x1a7c409879702de 0x1dd48c683b31a1e 0x24a96dcda325b6)))) (q (q (q (w 0x181c2e38f2908ce 0x140c0b68b111262 0x76c80587ff0f4e 0x28ac51a800f0b12) (w 0x34427189d9142a 0x368c86491cf25b2 0x28d2049c10901f2 0x404c96d80930ee6)) (q (w 0x24e7c880f90212 0x28b24b7c8d912dd 0xaec7fa40938126 0x9043ac867d2142) (w 0x3e461df8d2f1aaa 0x1e8c3d08a6d08ed 0x265c4798a79186e 0x1f9c15282f9132a))) (q (q (w 0xf4c1df8d2f1aaa 0x138c68785cf0d9e 0x343e3118219041e 0x34be72286c7166d) (w 0x28a6aacefd0c81 0x21402f8fbd05aa 0x3f4442888451352 0x4a4684882910b2)) (q (w 0x1124222893b023a 0x171c58c8f370c0e 0x355421883fd1f06 0x2764152858903b6) (w 0x28d469783bf0756 0x1d942718a151a1e 0x83c10c8a0302aa 0x28c445c8a2b0126))))) (q (q (q (q (w 0x17e51786232192 0x17c40b81f10671 0x3e4202fc0c506ba 0x21634b82190eca) (w 0x3cdc06d812b2575 0x16240ed8b130b9e 0x27645158a15146a 0x1e3c40b87ff010a)) (q (w 0x22e4501805f0d2e 0x24c3b284e30a3e 0x5e202fc0c506ba 0x20543cb825f03e6) (w 0x20d2051ca2b15b6 0x3b406d83398892 0x76c58992851632 0x276405185cf0b12))) (q (q (w 0x280c5178a15146a 0x1dd429f83b3077e 0x24c271805f0ee6 0x3f2202fc0c506ba) (w 0x28ac5898a15102e 0x34bc051ca3513b2 0x21463b290132192 0x404c42887730145)) (q (w 0x34408280f9065a 0x24c10f821900be 0x17e51680c506ba 0xcbc6e187cb0ca1) (w 0x28e1108c4a8127 0x1a74196c6831076 0x26a202fc35d00be 0x24fc4c7435da25a)))) (q (q (q (w 0x1e6c6cb83d3024e 0x298450f89cb0d07 0x42a4519485194c6 0xbe442886231462) (w 0x2146197833506fa 0xb4c8fa888b22f9 0x1f8c5ac8aa7132a 0x345c3cd86cf07a6)) (q (w 0x27045198a31142a 0x34445cca2f0c46 0x206c40f8a0310a2 0x4a3249fc76509c6) (w 0xc245018851075e 0x2146271832f066a 0xcc245cc4e31171 0x27641d88ce1246e))) (q (q (w 0x345c3cd8d490b26 0x34450188b91466 0x24fc67a869f10a2 0x17c3b280c509c6) (w 0xb741314851945a 0x1a0c50a493f8482 0xbe44e08a331462 0x1d94197833506fa)) (q (w 0x29860ee89a88d07 0x11341338aa100c6 0x3c4758037048e 0x175407e810f1aa6) (w 0x2a9c4ec85910afe 0x345c3cd8d191a92 0x3444e08a33142a 0x3142718a030d06)))))) (q (q (q (q (q (w 0x207c654865b00be 0x21443b2869719fe 0x1a7c64b4683945a 0x27645888ef490a3) (w 0xff41a186b51176 0xbe43aa8d110796 0x49c271832f066a 0x2a3c7018d9696b3)) (q (w 0x312e48f89171186 0x38942ac85611a91 0x138c2f58c4b14e6 0x38922b0c1270bfa) (w 0x138c2e390470afe 0x1ee44794c4b824e 0x312c5398ae5122e 0x15841be833105f2))) (q (q (w 0x2d640688f8b085e 0x158609385fd09c6 0x27642c9883d18c1 0x15823dcc37d0762) (w 0x28bc5188d170c46 0x28d440489c11466 0x15863b28a0310a2 0x1a5c5acd0911469)) (q (w 0x1a0c51687650ac2 0x37b22b0c05f018a 0x28cc341ca2b024e 0x2dca625ca031382) (w 0xa944c18eff032a 0xdf435a87c31522 0x344071832f13b2 0x3b746c08f970b9a)))) (q (q (q (w 0x188c2c381e11e6e 0x28ac50a81271a2e 0x27045198a2f1462 0x138c5018a3517be) (w 0x13ec28f85570eca 0x1a7c34b8a2d1896 0x13ec2b085570f26 0x17c3b280c50a3e)) (q (w 0x186c26b89a8832b 0x73c0ee85c7034a 0x34644658aa713b2 0x3441be84e307a6) (w 0xebc6f741a5824e 0x28d40d28a1505e6 0x206c50189c11466 0x1d3c19a918d0ee6))) (q (q (w 0x1ee445c41a58eca 0x280c5198a351a2e 0x17c06284e3034a 0x3448c687750ee6) (w 0x1d940ca874f066a 0x28cc3418a34834b 0x28b40d28a031382 0x17c06281950ee6)) (q (w 0x69694a8460832b 0x25c4334833d0fc5 0x3e4c4a18bd5157a 0x43fa2b0c6230d9e) (w 0xd1c7cc86838086 0x25344a188c3150a 0x22ec1a147b9824e 0x13fc39c8df71173))))) (q (q (q (q (w 0x39c3dc86450c7e 0x1ee609384e301ae 0x57c0b091df1f31 0x312e093886b1916) (w 0x312c460894b1c25 0x480c42389fd0862 0x2a9c2ea87b91a92 0x33fc40f8a1507a6)) (q (w 0x1e6c2b08a2f0d2e 0x35523dcc12709c6 0x34242309203085e 0x211e06b80e7252a) (w 0x46cc42392610a05 0x3e645398d61088a 0x2a145ea8bc91316 0x3e4c4a1894b1292))) (q (q (w 0x424434b8a2f0c46 0x49c68b87b9146a 0x280c4e08a331462 0x17c3b280c509c6) (w 0x2f23dcc195041e 0x1ee451640bd82fa 0x35824a5c76510a2 0x265c4238c3712a6)) (q (w 0x2a9c3f185d50ba6 0x285436583d30d9a 0x27641d483b11dee 0x138c06880e30a7e) (w 0x27f63118a330f36 0x318450a882113b1 0x25c439e89091896 0x118442591db0606)))) (q (q (q (w 0x3e6453984450ba6 0x1cf63cd812709c6 0x20846ad91ef1429 0xc044ec857f0d5e) (w 0x266c63085030c7e 0x322c5888a7911e6 0x10bc218873d122e 0x1e6c31189fd1776)) (q (w 0x27045198a35145e 0x1ee434f881b1406 0x83c02f80c509c6 0x1dd43b981950432) (w 0x211a39eca2d1296 0x3e5c3118a6d1ac2 0x28bc48b89511b02 0x285434b88c703c2))) (q (q (w 0x42345ef87931462 0x161c6f68a350ee6 0x27045198a2b024e 0x1d9406284e31406) (w 0x1cf42ab8195041e 0x28b402f84fb0a3e 0x1a7c4098796832b 0x38c0e98d6e8e7b)) (q (w 0x20860fc85b28f73 0x36aa423c775203d 0x38c4ec8be5077e 0x28524a5c76501a2) (w 0x138c78987b90766 0x2a1c3ef883493fb 0x1754432844908c2 0x2a6c5508d810ab2))))))) (q (q (q (q (q (q (w 0x49c27181d32282 0x16cc3098b888fbf 0x10bc21887df142a 0x28d45f289d913fa) (w 0x432484887490e9e 0x28bc311869f25be 0x252c3b2881515de 0x19a474c907a992f)) (q (w 0x33fe36785d320ba 0x2f9419589fd13b1 0x28d43d39053166e 0x29cc22285c719fe) (w 0x2a145ea8abd1f32 0x83c350828b0d4a 0x14145dd8f8b1212 0x280c093876509c6))) (q (q (w 0xa2e4a58623102a 0xcc4350820f0ac1 0xefc3aa87990fae 0x1d944ec920517ca) (w 0x2852195c8150bfa 0x138c19587df1042 0x20545778a2f0c46 0x325c518894b0eca)) (q (w 0x11142c085d88657 0x74c8a08aa11b02 0x2bc22b0c12709c6 0x158450a85b30c26) (w 0x402c3d38be513b2 0x10bc218832b146a 0x252c64b8a310516 0x17f440a8aef145e)))) (q (q (q (w 0x1c42145ca030eca 0x11dc353832b84fe 0x43f411983d720ba 0x25ac4cd8669173e) (w 0x111453c929b12aa 0x3ddc48b891b1916 0x173c367862314e6 0x211c51a8a31145e)) (q (w 0x155c515900b0e7a 0x280c4e081270516 0x314271851f09f6 0x28b40ca805f0eca) (w 0x20dc69a8650832b 0x1d94313900d15de 0x1b22145c2210d3a 0x1d3c14f848910a2))) (q (q (w 0xcd419786550ca2 0x88434e87651b86 0x19440188d328ac3 0x15c0b045818caa) (w 0x8bc16490d08b67 0x49c96683472342 0x27045198a3507a6 0x28bc5188a151406)) (q (w 0x214467a837d103e 0x3442c0874b1b82 0x18ac3b292c30ac2 0x13ec14582210d3a) (w 0x1d3c2c083348517 0x205414546138e96 0x184c3c98cf50aae 0x13ec0ca869d0442))))) (q (q (q (q (w 0x17c3b280c50a3e 0xc0478e8e9880bf 0xaec13140c58f46 0xcbc7b183ab1ce6) (w 0x1ffc67a41959b86 0xc2459d428b8ee6 0x1ad43efc333065e 0x312c4608e329043)) (q (w 0x45bc0b149fd906a 0x325e22288409677 0x4afa67fc5cd0976 0x1d243c74d0f824e) (w 0x2e263b288171712 0x34ce36982330cd1 0x8b269ac6a91d51 0x9a414890a10012))) (q (q (w 0x35563a1873f04ce 0x140202fc05f13dd 0x1cc461d4bb99772 0x1a8c2808bb91792) (w 0x35be1f78f849877 0x32925e5c75f1795 0x3e9c62589fd0086 0x11848f0884b03a6)) (q (w 0x138c217843109fe 0x45bc0b0484b824e 0x1cc44c687ba93fb 0x10bc2808bb91792) (w 0xb342074bb98d5a 0x1bd637a87fc9897 0x1e32652c03b2235 0x310a6d5c7731012)))) (q (q (q (w 0x1e9c6884c43887e 0x37be2db8fee9bdb 0x322c4aa899b16d1 0x175436d85231236) (w 0x15543c84b69888a 0x380e866877914aa 0x33d2709c55525bd 0x389634e82210c26)) (q (w 0x212a739c5690b81 0x1d94712484b8ba6 0x3aa63b9908c9c4b 0x108c3e986bb07d5) (w 0x285417987490766 0xfaa77ac7652192 0x4a3c3e984250d82 0xc6c3204efd83f2))) (q (q (w 0x2c4453c88f30a0a 0x3c4e1098bb49dff 0xbfc2ea91db20b5 0x242410987b714e6) (w 0x14145dd8f8b122e 0x188c3cd84e31dfe 0x18ec78b47b781d2 0x245c63c8a8f0652)) (q (w 0x457a77fc38f123e 0x29cc29385d5007a 0x138c433891702c2 0x3c761ea92a2807b) (w 0xca48fb82131272 0x23444ca891318f2 0x47b27c5c50517ba 0x37ec2c98bc9131a)))))) (q (q (q (q (q (w 0x29cc8fe92609f23 0x22cc542896b0a4e 0x4aaa7e4c323115a 0x188c02180dd01e2) (w 0x25ac1a283230a4e 0x230c63c8a8512e2 0x365c4c789831316 0x3fd617d86a309c6)) (q (w 0x149c53991fd2439 0x25a4806c34324fa 0x29e44618c79150a 0x18f42c8894d1286) (w 0xbec35184e31d4a 0xe3c7fa879d0e62 0x2a144b5900c8c7b 0x260c4c588c318f2))) (q (q (w 0x1cc617d84e3131e 0x149c53991fd0bb1 0x22cc806ca8512d6 0x47b427f8323115a) (w 0x1e7431e842f0e62 0x1a8c1c784e31fea 0x40344c5463d85f6 0x3f22398c4e31306)) (q (w 0x138c3988f170e6a 0x15fc2c880e9071e 0x1c42459c05f0f62 0x46dc16684610db2) (w 0x25ac10982111272 0x263c4c588b718f2 0x1947a746d9824a 0x30a496b80f7001e)))) (q (q (q (w 0x268c92b89e51e9f 0x280a4d1c5550bfa 0x4747fa8555256e 0x17f402f925702e6) (w 0x138c3518f910aaa 0x4a927c8c05f071e 0x111c2914fc9859a 0x3f2449c910116e6)) (q (w 0x28d4223c32305fa 0x22dc8fb857f0426 0x3e440688d0b1b26 0x262c63c8a8512d6) (w 0x1a8c6cb898f1306 0x17c1c784e31346 0x3e463cd8a349347 0x1edc01e49a39346))) (q (q (w 0x138c3cd8d9317ba 0x206c51847b78afe 0x4654095911aa01b 0x4a8402f501f9832) (w 0x274436c8730a08f 0x47dc2bf8431088e 0x411c6a48d930a0a 0x31e45428b2912d6)) (q (w 0x263c4c189891316 0x1a8c1c784e31b2e 0x40347c8873180be 0x206c40485fd1346) (w 0x2a04584915a9f23 0x27345078b0987a6 0x407c7fa500d94d2 0x374078837305f6))))) (q (q (q (q (w 0x3f244c788c3062a 0x1e6c6cb898b12d6 0x407e351805f071e 0x47dc2bf8213088d) (w 0x407c6858d93116e 0x262c63c8a8512d6 0x1e6c6cb898f1306 0x1a8c02f838f09c6)) (q (w 0x30a409a92c0a03f 0x3dc41d504783fe 0x7fc2aa81772582 0x3d3e0ff8f4ea0a7) (w 0x137a7c8cf911465 0x9142b3507b8d9a 0x2eec18b8908a153 0x11147bb43178a0a))) (q (q (w 0x15548234bbb8baa 0x344077925113c2 0x435c5684f77862a 0x4b8409d80f7208f) (w 0x27842aa81ff1852 0x4412868c4e31a32 0xb344ce8b7318f2 0x46848b28b6904fa)) (q (w 0xe3c27183cb24da 0x44163d8857f0b22 0x4b04801855520d5 0x44b60f680d124a2) (w 0x28b28bec7051e2d 0x2aa41914f919f22 0x46ce5d5922e9553 0xc8472f83d11f85)))) (q (q (q (w 0x31e4547906d0686 0xe3c48f89171186 0x31e49214fc385f6 0x358483151cf91b2) (w 0x322c45083230c4a 0x47d44798d1f12aa 0x23042ea85d31756 0xd0c4bf88bb117e)) (q (w 0xe3c271879b07a6 0x2f248f8462585f6 0x22b445a8a8510d6 0x42828f0ca8123bf) (w 0x1de431391f1848a 0x487656e90aaa3eb 0x34aa917c7610d3a 0x2eec11784610672))) (q (q (w 0xbe439c82ff06a6 0x1b3c88291df0646 0x3c8fa8011145e 0x147c51881450296) (w 0x138c08e838f0c56 0x15fc2c880e90ef2 0x17f4917805f0f62 0xce43128a028673)) (q (w 0xce608e862b00be 0x28d2695c5551b39 0x33dc78b43398672 0x194421686a10a0a) (w 0x219c0b051f58caa 0x48be010801717ba 0x48bc8ed8c571fad 0x28343678bbb08c2))))))))) (q (q (q (q (q (q (q (q (w 0xbfc10791f50c4e 0x15fc19183290e72 0xdcc3d891df0b22 0x49b48aa4fd7937a) (w 0xd543ac91f4a46f 0x138c6899105043a 0x379402f80e90f36 0x27646f2912b145e)) (q (w 0x138c5188add1a7e 0x42ac3bc805f071e 0x183451a87610d3a 0x20242fe90ab0c2a) (w 0x344e3b0869d1036 0x280c5189195145d 0x379602f85551b3a 0xc5427186251fad))) (q (q (w 0x3f5e3cd838f0c56 0x473c83188ab11f1 0xbec1e991950256 0xc5427180dd06e6) (w 0x335a1b9c79b071e 0x2eac4c7899d11a2 0x4ac0948323239e 0x1e6c1c782fb07a6)) (q (w 0x3f5c1b98a031157 0x1a743158de5201a 0x335e02f838f0ec2 0x3796074812723c1) (w 0x26144f4905313a2 0x344c66b8a1305f6 0x18ac02f838f0672 0xce640d88091f22)))) (q (q (q (w 0x7b42aa813920d5 0xce619c8a3299af 0x344e39f874b0ca9 0x4194190863b23d9) (w 0x161c1c78bab151e 0x78c2644f9185f6 0x181c30189070993 0x358453685c920c6)) (q (w 0x3c406e84e3224a 0xd1424e86829ac3 0x1a0e271852714e6 0x454465790710c05) (w 0x327c6438a729faf 0x22ec810826a990f 0x1ac76c83430592 0x295c00782fb07a6))) (q (q (w 0x173c643500d9412 0x3743414c878b0e 0x24c44a88d0b1ac2 0x4417d88bb122e) (w 0x3c5098bb91f22 0xe3c2718c8714be 0x4e4099900d0b0e 0x1bfc34f88070276)) (q (w 0x403608e805f071e 0x2952810c697145d 0x41ae5048a510c7a 0x280c341c2fb0d05) (w 0x454406e8d090892 0x2ca42938a730a06 0x260c4c488c3150a 0x30ec8f68431131e))))) (q (q (q (q (w 0x161c5dc8a310d46 0x47451684e300be 0x1f7409d906b1877 0x100408e900d1046) (w 0x3412806c05f0672 0x327c02089892426 0x161c1c784e31926 0xc8431987bc9a0b)) (q (w 0x18ce5d58a8f11e6 0x321c64f92e51a09 0x17c1c78a350b9e 0xce4515858702aa) (w 0xd443f78a98a0d7 0x3d1a882c2452072 0x3f444d44f4783c6 0x2ca428180d11e8e))) (q (q (w 0x28c435191ed1312 0x44ae2c3805f09c6 0x3ef40f182d5140d 0x3447e889b1140f) (w 0xe3c8958a5b1a16 0x28ac4d8c58700be 0xce4806906b100e 0x41ae19c8a2aa01b)) (q (w 0x356c7c4cf891bc1 0x478624e9260a257 0x34161c78d05190d 0x27028fac20f1f25) (w 0x4034835805f230e 0x484e6a3800ea01b 0x28ca921c0ef1625 0x1a5c882500da01a)))) (q (q (q (w 0x49865d98fb6a4a3 0x155a942c2fb1932 0x42ac28f84fb0276 0x42aa950c7610d3a) (w 0x155c3b0869d15b6 0x1a74855851f09f6 0x4a8e19c900d0ec2 0x311a952c1e722e1)) (q (w 0x1944007848900d6 0x436c3ac830f0caa 0x19fc4bb821d161e 0x4a843b0869d146a) (w 0xcec6828339201a 0x155c02f92a3230e 0x1a74855851f09f6 0x4a8619c900d0ec2))) (q (q (w 0x3cb438f8e9d049d 0x1ac111826b04ce 0x208c09c8133001e 0x93a796c69d0802) (w 0x4a8e1358267056e 0x4a8c955c2231585 0xa5c36452bb8272 0x189c955909a8d93)) (q (w 0x201c3c9816b2576 0x1a7419c8f2d0ee6 0x41ac950900d0ec2 0xd1435492068673) (w 0x22ec4b48e2308c2 0x161c22491b320c6 0x3cb602f80dd05f6 0x2a3c8328e0523d9)))))) (q (q (q (q (q (w 0x3c406e86831176 0x17342c3838f1a16 0x17247968a730b92 0x3f0c2938a730b9a) (w 0x201c68589cd01e2 0x321c19c89bd13a2 0xe3c806862b09c6 0x41ac8c385872542)) (q (w 0x284a19cc11d00be 0x473c4ce4c879a0a 0xf4c7f9803f1c0b 0x37417d8601257e) (w 0x18062c3838f1a16 0x3cb68c38c87146a 0x3f445188a071351 0x17c1c78d0b01a2))) (q (q (w 0x18ac79688070b0e 0x461c19c89c100be 0x403402f92a120d6 0x8462b43399466) (w 0x3edc5ff91ec940f 0x3dc4eb4f2d8b26 0x366403289f1001e 0x2b460f98ad1256e)) (q (w 0x477a7e1c6d516e5 0x3fd60748a811fea 0x40362c8857f16e5 0x1a8c3118d491776) (w 0x41ae367879b09c6 0x426e19c881f1429 0x41ae3cd908720d5 0x28aa8d9c69d1b35)))) (q (q (q (w 0xe6c69f509ba136 0x2d6c31a8504a39f 0xf45d58b1111e6 0x41ac6a485910afe) (w 0xbec07484e30d46 0x49c7fa8399070e 0xce450a403d8f36 0xf9c7b092368c6b)) (q (w 0x3fd61be8e209ec3 0xd141edc2ad07b5 0x3d844f889e4a0d7 0x202c534879b03e2) (w 0x17c4e6813b103a 0x4ec4e049f1903a 0x425c38187baa40f 0x173c51a52a18f36))) (q (q (w 0x272a95dc80b2557 0x2744854879b1862 0x73c262899b247e 0x3cdc57980d11916) (w 0x147c95d8ae514e6 0x4b0e2c3880b09c6 0xa6403591c31b31 0xb9c1878421001e)) (q (w 0x2e5c91b835503e2 0x202c2e78b0b13a2 0x348a14cc7790676 0xdf451a89d901de) (w 0x45547b082e70842 0x202c27183e703e2 0x425c3818d48972f 0x1c0e2c384e30f36))))) (q (q (q (q (w 0x2e5e31a8b9700bd 0x140c06e80f121c5 0x26540208b111a3e 0x30c48ce84450c62) (w 0x42a43cd89cb0d9e 0x4b0c14c8b9713a2 0x138c28f89f1240e 0x161c31a880b00be)) (q (w 0x4a8451a4299a136 0x245c6458a8f1336 0x161c9558a7315e6 0x220c44e49f1823a) (w 0x245c262906d03ca 0x3cdc57983d907ae 0x28c2441c97f14e6 0x18d4405881d13e2))) (q (q (w 0x131491f4b97a136 0x3cdc57980d1039e 0x2bce2c384e315ca 0x1aa43518b1123b1) (w 0x2a4e3018a931262 0x344078923f1f7a 0x1c0c301506d8b0e 0x24245888abd1262)) (q (w 0x1c0e2c384e30a06 0x7c4501812b20d9 0x1e6c38180dd09c6 0x4aec51a8af395e6) (w 0x18d440e880b00be 0x138c441506da136 0xbec4c285cf0b0e 0x418436790709107)))) (q (q (q (w 0x138c26281e5197a 0x220454985cf0b0e 0x4ac831882911e2 0x261406e80f11106) (w 0xbec3cd85cf0e06 0x2e5c83689bd13a2 0x138c2c382991462 0x202c84d833900be)) (q (w 0x7965198635103a 0x4740938f61141d 0x3034572921f13ca 0x2f244c68a690b9e) (w 0x138c07485870a06 0x1c0e2e787028533 0x22060ef84c50c15 0x297c34e8761215d))) (q (q (w 0x10841be87c30d46 0x2a02549c33b1616 0x2a4c509915b1fea 0x22044db82f103ea) (w 0x24c44c682990e06 0x2c445e488c318f2 0x13ec2c385031226 0x5542fe84e30a3e)) (q (w 0x794519829981d2 0x17c31a880b103a 0x378a0f2d09b0672 0x246c64589551336) (w 0x16240ea8ca68673 0x105c85346359932 0x18cc45d4a9396aa 0xe3c27186250686))))))) (q (q (q (q (q (q (w 0x18961e982fb0f36 0x37ea319c5eb2461 0x11a2585c2fb24c2 0x17ac7984b978996) (w 0x327c55f8ff2994f 0x34244748fd69e63 0x3584341812b1052 0x22ec48b893112a2)) (q (w 0x3742718f911772 0xe3c2c38d0b01e2 0x2ee68f186028d07 0x31e44b58211088d) (w 0x263c4c588b71dfe 0x138c3518d970f6e 0x16443cd80e9071e 0x22dc91787b10afe))) (q (q (w 0xe3c3518d970db2 0x15fc2c8879b01d2 0x7c48d144478f62 0x180c366872a8db3) (w 0x1e6c2e790970f76 0x22de3bc91f08e57 0xbfc6844d618296 0x11142248fcf2406)) (q (w 0x3bfc51785270c46 0x52c3db88b719e2 0x3a4271851f023a 0x1ec41c78a2d0f36) (w 0xbf489547b780be 0x28bc13e86231f9e 0x40e411783cb24da 0x15fc3db835706aa)))) (q (q (q (w 0x28b41c78d930f62 0x1de4271879b142a 0x4b7c56e80e90e8e 0x79486687430ec2) (w 0x1ede51a805f0bfa 0x280c6c9c1270c49 0x384c02f89c1142a 0x157c2ec4eff8f6e)) (q (w 0x2f247cc8a73093a 0x22d48ef842f150a 0x49c540900f115a 0x284c074838f05f6) (w 0x1edc77f89d1144a 0x384c2fe805f09c6 0xfec3a08d108f6f 0x2702688c773219a))) (q (q (w 0x47842814eff9c26 0x2a145e48f9914e6 0x2a047b0c8ad116a 0x138c1c78a03024e) (w 0x17c0748d110fba 0x1edc77f8a1503ca 0x34460938d808f6f 0x43123dbc7b71465)) (q (w 0x1cc27c8c69d0ec2 0x268c4e689d10f36 0x3ddc86847318bfa 0x17c39889c914be) (w 0x155409d8ad08e63 0x1cc451289bf0f36 0x1a5c3cb473180be 0x3e443db873095a3))))) (q (q (q (q (w 0x18cc4e0473183ca 0x3dde12c83568c67 0x18ce39881e50c65 0x297c50591952221) (w 0x1e5c34e89a314b6 0x1cc60f2805f0aaa 0x26f4312901f06e5 0xdce02f89cd13a2)) (q (w 0xdcc312901f1155 0x1cc44e689d1137a 0x47431e437380be 0x280c51889d92582) (w 0x189607780d10bfa 0xc54312912d13c1 0x329a312c05f01de 0x280c5858d0b24ae))) (q (q (w 0x18941c785fd09c6 0x17c0f285551e6a 0x28541b989c10fba 0x414a1b9c7b70c66) (w 0xdcc519462599ae 0xfec9398b0e86e7 0x111c4598a35023a 0x17f45188d17145a)) (q (w 0x7947c887790f6e 0x3552223c05f06e6 0x1de412288b71b72 0x18ce34b8aef0e86) (w 0x3fba223c4471429 0x49c501463d8bd6 0x407c35188b30e63 0x22ae0aa85fd1462)))) (q (q (q (w 0x280a459c1850351 0x17c1c788ab1bca 0x49c2718f609157 0xdcc4558a14916f) (w 0x18ca1b9c4470f6e 0xdcc51944479f22 0x34147038a3486e7 0x1de419d851f1976)) (q (w 0x2b7486687470d3e 0x79434f879700be 0x4ec5e28f1e8c67 0x34143dbca3507f6) (w 0x79402f8a2b1382 0xdcc50a86330676 0x17c8c38a2a8c67 0x18ce1b98633142a))) (q (q (w 0x1a0c37f8c3b1361 0x17c5158a031382 0x1a7467946838c56 0x282c4d1c7731157) (w 0x268c51a49b1990e 0x26c430089a3945a 0x17c0f286831456 0x1a0e3b08aee8c03)) (q (w 0x26c657787611459 0x28246c988b71501 0xe3c30080e9230e 0x2854319837300be) (w 0xf6e1cc83da86e7 0xdcc5194601868a 0x5dc3a38f7686e7 0x3f842aa82090f22)))))) (q (q (q (q (q (w 0x171c90746338ef2 0x164c6918ae5146a 0x5e44ec837d01a2 0x4d40358c2923fe) (w 0x1d041048633023a 0x2b743c88a2b1382 0x338209ac77909c6 0x1b2a319d2892446)) (q (w 0x7c431946cb8586 0x22de671922a8c67 0x296e56e90210f2d 0x260c944837d1b2d) (w 0x28c4271879b12e2 0x41e43a090f69617 0x188c5858a350ee6 0x1e5c34f820905f6))) (q (q (w 0x270402f837303ca 0x296c56e8a031456 0x4d61b981e5026a 0x4542104c1fd116d) (w 0x155c3cb48b7911e 0x18c62c3863094b7 0x3264585c39b1079 0x8244ec4c3b8b0e)) (q (w 0x42649688d171876 0x3d8c3668631146a 0x138c5178aef0e86 0x48aa643d0210c56) (w 0x30ec4dc8ce303d6 0x426496889cd0d46 0x3d8c366863113a2 0x321c4e58aef0e86)))) (q (q (q (w 0x1b62643c4e32042 0x26543954ca785e6 0x25c44798983125e 0x2e3451a49718f36) (w 0x329c50182fb12e2 0x188c2c384e305e6 0x1b3c3184971990e 0xfb416d84288c63)) (q (w 0x18c451a82098412 0x345c61d89d903fa 0x18ac27189711462 0x8f47b843ed990e) (w 0x1d046d8920f1afe 0x3dc47c246318e8e 0xb9c16d83e322d2 0x4d41f689c092e3))) (q (q (w 0x4d61b981e500be 0x350c21482750d95 0x3e3490743ed840a 0x432c11646cba4fe) (w 0x456c3008a80971b 0x31e446182fb024e 0x1dd485046019226 0x321e26586fc9877)) (q (w 0x1a84393872f1bae 0x329e3ee879b1b0e 0x1d1c65386cb1469 0x1de422390c50e82) (w 0x31e45428a811406 0x37ec1cd89131212 0x147c51583ed13b2 0xbcc200831509c6))))) (q (q (q (q (w 0x18ac1b981e50d3e 0x2f7a1f6c05f026a 0x483c1f489710c1e 0x361c51a87990c62) (w 0x183e6c189d9239e 0x183a01ec03d1461 0xc54271851f088e 0xe946fd89d88c1f)) (q (w 0x280c01e8a350c02 0x138c5158d170c1e 0xdcc20081e500be 0xf61f681350c56) (w 0x296a1f6d0f90c61 0x79428f84fb0d3e 0x4d401e85fd02aa 0xa6620082988c1f))) (q (q (w 0x2f7c30086311405 0x1e5c34b82990fba 0x79428f84fb0aae 0x17f40aa83730802) (w 0x3a401e85870a06 0x183c02f84e3026a 0x4d63ee8298807b 0xa66862874707d9)) (q (w 0xfb67c886d91391 0xbec4c28ce113b1 0xfb617983ed1406 0x17a307c67f1469) (w 0xf41b981e507da 0x1b2e34e879687db 0x79436ccadd145a 0x27c45794971807a)))) (q (q (q (w 0x43824f8c5cf0fba 0x11148318b111a3e 0x46f48ce812b132a 0x27c44de89cb1106) (w 0x2bbc518870301e2 0x173c51687611f22 0x79402f84e30f36 0xfb401e83730802)) (q (w 0xf40f289a312e2 0xf2c914842487db 0x4b341be839b22b6 0x3e4450181271bca) (w 0xf41b981e5145a 0x220e02f83ed01d2 0x2af409a82f30e55 0x263458889311212))) (q (q (w 0x3a42c385031792 0x18c45ef413589c6 0x1a5c34e8a5f1416 0x18042ab87970d3e) (w 0x17f42c38503026a 0xfb40aa80e91106 0x138c28f84fb007a 0xdcc20081e500be)) (q (w 0x7f4104403d9466 0x79622490dc826b 0x41ea104cc77173d 0xab495843738886) (w 0x47345dd90fd0892 0x1b3c94d8e4b173e 0x255448b84e30c46 0x29cc645899b1236)))))))) (q (q (q (q (q (q (w 0x2274108847687db 0x255445087a31a66 0x16142bc8a7911e6 0x2b945dd89171236) (w 0xbec2e784e314e6 0x449223bc6cf0c46 0x30dc4a990450f42 0x265c63c929b11e6)) (q (w 0x138c5cf899d132a 0x4a431182fb0b9e 0x131438a447788ee 0x482401085048c03) (w 0x18c65d58b11064a 0x1cae0f182d5081d 0x15e40be886f1109 0x20bc1c5837f042e))) (q (q (w 0xc9428180030252 0x2eac58886310646 0x5f6271928505f6 0x3edc28290a30a05) (w 0x4a0a10bcbab1622 0x84470482f885e 0x3edc19285050a06 0xd0c45d8bab1622)) (q (w 0x3c4a437c2fb09c6 0xb7413d48838862 0x3ec24b8c2e911c3 0x1f9c8b089090cca) (w 0x268e27191430a02 0x29e435889210811 0x265413682a711b2 0x2da48b0911b133a)))) (q (q (q (w 0x32544d185851ece 0xf4c01e87b509c6 0x20a4446906312be 0x37407892bf0256) (w 0x161424f46b180be 0x322c4ce85011826 0x22ec46088c31622 0x264471a492189c6)) (q (w 0xf4c49086b117ae 0x17c95f812b20c6 0x45846468c5a8d63 0x11848a18b69093e) (w 0x29ca490c05f09c6 0x2c0c395495f9f8a 0x8cc3d2499183c6 0xd0493e8bb90c46))) (q (q (w 0x230c63c8a851262 0xbec48989091622 0x1e9626289908683 0x45824c8cc272465) (w 0x2af460987e70cca 0x20a464a888d150a 0x244c48482131186 0xf4c2718505176a)) (q (w 0x268e95f81290256 0x47021a0c3410a05 0xe2c202889f227a 0x2f441449f189c6) (w 0x411402e884510e2 0x403c489837f18f2 0x10c405340bd8a0a 0x74c0ee80bd085e))))) (q (q (q (q (w 0x85c433815f02c2 0xc5c7c540a781d2 0x20bc05ec7390e6a 0x1a947e4431785fe) (w 0x20d468484611a02 0xe2c1bf8c79208a 0x20bc282900f1226 0x29c4b48121105f)) (q (w 0x1ed42718317042e 0x29e02f80e9007a 0x472a443c8871089 0x10c48f34a5b9062) (w 0x297e27185050a06 0x477238bc2cd0e2d 0x4b3c2ce86d5120a 0xca42638e4c95e7))) (q (q (w 0x472c202840711fa 0x2bcc22f87a10fca 0x266c8fb8505085e 0x77463c8b1112d6) (w 0x245c48d8c8b03a6 0x29cc5728f43123e 0x3a401e87b509c6 0x25a4417440780be)) (q (w 0x1042417c317042e 0x2eac8e588d105a6 0xe340e98fb71966 0x46dc41889290b3a) (w 0x138c28285030862 0x1676092812101d2 0x3dd489c84030e29 0x2a1455e896b0646)))) (q (q (q (w 0x244c484890f18f2 0x20bc36a845b0b3a 0x3a42038121024a 0x138c02f803d0f6a) (w 0x8ec16682b48b3b 0x437c44e91cb0942 0x30dc44691f70a46 0x265c414883118f2)) (q (w 0x2f43f08431133a 0x1b542ce873505fa 0x1ed4271882f08b6 0x49c02f80e9007a) (w 0x8ee20381250242 0x47dc95a91cb20e9 0x141421888310a06 0x2a142ae8522856b))) (q (q (w 0x46dc47882b5115a 0x138c28285030862 0x1e84092812101d2 0x411452d87e48943) (w 0x242463c8abd23ee 0x48407484a11226 0x131a250c7a1024a 0x1b5c5a38c6903ba)) (q (w 0x157644e91cb059a 0x47dc10886a7130d 0x46dc41889070aba 0x1ce417e80bd0862) (w 0x8ec22f845d0942 0x138c2038121024a 0x181a05ec05f01d2 0x31e4498904523ce)))))) (q (q (q (q (w 0x3a452f89131622 0x1c5c44e423b83c2 0x1414418837f0c76 0x47dc82283231aca) (w 0x24d463c8b1112d6 0x12ec304893b1262 0x78407484e30476 0x22e211dc1250242)) (q (w 0x17542e983d3042e 0x35e2203c2fb09c6 0x3d12250c2350892 0x3a24640455d85aa) (w 0x38bc5eb81e31336 0x1ac421784ff1242 0x2244831890707a6 0x17c06e80f11062))) (q (q (w 0x1ac61e6921a8b3b 0x1dec37883fd10d1 0x1c5e1f590ea8e2b 0x7c494483b7074e) (w 0x174c1e9886e9173 0x23c616a8ddc90df 0x1e641be8e051679 0xf4c17d8f2b16d6)) (q (w 0x31c477b86ec91fb 0x3bdc81343ad875a 0x1a6c35983ad1d62 0x12ec57b87e0875b) (w 0x8ec39a83170daa 0x3d0c09284e3227a 0x8ee07481e10b9e 0x2c445ee92790651)))) (q (q (w 0x127496743179756 0x247c63c8a808ddb 0x4504539895f080a 0x101609382fb01d2) (w 0x74c7db8cbf2099 0xe2c540490785f6 0xf341e88bab113e 0x2a346c088671ece)) (w 0x243e0f08fa30b9a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(30,138545445134421),(41,126457663250599),(47,57180443811892),(61,127006949040225),(64,869294244623523988),(66,626472017339668350684147982489),(73,636377653753832155583490588820),(75,549707644132965457773498335366),(81,1139538264442970248),(83,1416251145018555539958570305948700187052679174),(84,81073589989720068),(85,42208100642531451327920473807355355291),(93,12544200348019135275027),(94,21103786602892809211608458038692290585),(98,38387453497858540018556983),(100,1148557009576755388),(101,15237582613718174720022),(102,116010960257179),(105,2515249074903823188992562502352900),(121,15717068780756244143063044),(141,954862087519248519),(150,1992356458997280194564),(151,6287759921559154487898967522721796),(154,1153061705292685465),(159,9482765983903808913560),(190,69288037761435769936332986003751075846),(193,7121298992049337639067),(195,38387896215219308503482400),(196,9224227824150620029075),(200,11806335077677747380245),(202,76473118420306527264079969),(210,27203967239144241109311494),(214,8117414171977224265868),(224,8228238735114278961292),(232,10330307299411780313096),(242,31133160660864922755940356),(260,13245334264205454065726),(267,4649874170731078491449488320076337551983919124),(274,99517413433477),(275,1031429330310701213),(283,1324092928687398918),(285,21103786602892809248470419887865896985),(293,8560329705975069728903),(294,74357498236005667501957255),(297,117110941851801),(298,314474553079800153585719427120),(313,220455974060076),(315,192970331111500),(322,114859759342597481028755488),(325,140204712984757),(326,32945590042491546430193692),(330,135255501242549),(332,9445881515601236074679),(333,140753059455129),(344,1216014784571498502),(346,254446340349345594567235067831866782194040432517857286),(374,106115355779217),(375,9445881516148374479001),(386,17531416866987303042596868),(395,8458012418423302845925057982775302),(399,1866130252360779871084523250941964),(405,111225344864161882049978405),(406,1139538264442970265),(407,103366241058964),(412,849282180840613479260470698078),(416,19887856747476327850495313846035276288371557312557869739180038),(420,77380329298372757644959878),(421,9076811516241478590614),(424,104465886920854),(428,2892057),(430,792724804889419792),(435,155039394127890),(436,126035017979635242799349786),(439,824245053740449927),(440,14020088513050473570349),(441,1044962118283944007),(442,8560253133784543002790),(443,140753059111093),(444,13245334269153927553118),(463,19345063877848428137775132),(464,37478951172067865758367772),(466,140202833617053),(469,139100905971886),(470,9445872508951535935645),(482,9298023808193998979227),(484,1135011022027219100),(493,38085775292144261253210151),(494,14757962747159199006766),(495,106115691372716),(497,140200686117036),(501,12953575596),(502,21103786602893413858985706090375069718),(505,140200551833772),(511,1445708812874547232),(514,28412966877254317213392921),(515,1416266116944138148306814136927847346738479124),(522,135255500726356),(547,1153048512562651316),(560,224306412503116),(571,1416251145018596117159293622327667634838347796),(578,594278926303732231058777817224),(579,1153060606586691772),(583,869294794445946934),(589,13208337187768711651407),(591,123324527485173324740878398),(592,31133049957870936080433159),(600,1400652473018236948),(612,831929559901757939104627564577),(616,77380144799411770892746909),(617,123709689569425),(618,72845344589573134576918664),(622,131956429430928),(623,1071984270166769830),(633,1148538315999994054),(635,1720506457818644542),(636,1107991623890297013),(643,63140865368410444705342629295335899156),(650,990910679573102740),(654,42540427918930990282003340103442391188),(661,15237582613718174720038),(666,106115557138606),(668,999917878962077846),(671,135802303979668),(673,9003024538847128756372),(686,111225344855152483302383633),(687,1531276106215890964),(688,1135033015279722644),(691,9371986438618401259670),(695,9371954918370892693659),(696,29017651170518961356374044),(697,1139548704904274066),(704,73753035317191154599231637),(716,762601289559132622183368638470),(718,1416249783889087858681805456840638491456086022),(721,123709890928846),(726,140753864679577),(729,1261083213888143380),(730,123709890871453),(732,9445881522748665798861),(738,348491018973000083529987739477332681302177),(748,4649011904371877331020),(755,9445881518349948297423),(759,1108005919353659542),(765,628941247698974383220416757902),(768,111225344864159682556985361),(775,16175112318),(777,74660172417272343659192484),(786,15100780697),(792,8458012418423302814398211323740166),(793,140750441652377),(794,29319919496391666742566937),(798,9445881507354093748381),(802,107599010140684363212816420),(805,604185167070210948325298184340),(809,1062977070777794724),(812,3689546993467687747588),(817,1139511323186667673),(822,7261652348774667755357265938145318),(823,131407277514886),(824,19647332212727234408218646),(831,17114734821),(833,17181761765),(834,609138438938087858917432672390),(856,1819489987813892140),(858,103915996954781),(862,633898146676441616215547707565),(868,1135039063399170225),(869,17181745368),(876,140744200028184),(880,33854018585804027250196524),(885,9408979023553701093557),(886,307038147467745317528124563484),(890,77078245480477032680243375),(897,38388006967742993730805780),(906,1153061709319823535),(907,1153027619962585248),(910,37782510954692559136620573),(914,633901471333153050184327495884),(916,5152328797761643523430703074508974),(917,11806425167262682431505),(920,100061396803607),(926,16980517080),(970,127006949040254),(971,17181769944),(978,4169401061503622692881),(984,4612100396326712680473),(987,1153053458284355710),(988,26297272829391227653955609),(994,79172421296209),(995,1265547233580154912),(1003,1153060608667254972),(1005,11363577188362316300313),(1007,1098981675319541908),(1013,75566940623001156706558099),(1020,1153061708313116862),(1021,113260906021007),(1036,139103321989303),(1040,1098977826558943380),(1042,73753035317191154129739940),(1043,1400667318371532822),(1044,216055242866692),(1045,3449113),(1046,19647258394216945212899336),(1047,778600532898837494300365455187797695927924758687032426502),(1048,222652312633348),(1049,18135842874288826065534996),(1050,224851335888900),(1051,9482761486902056362120),(1052,815247201072816281),(1053,10268852361),(1054,1535796199658586172),(1055,11843318661460032880688),(1056,29319919505397767626555414),(1057,1445673074249875476),(1059,16376455384),(1060,3318025),(1061,95044010229812262592055519603795830289479995073421337),(1064,135256306753761),(1065,3318031),(1066,3350799),(1067,3481873),(1068,3547409),(1069,213858904293420),(1070,216057927548972),(1072,106390158035979087915786269),(1073,3318039),(1076,9445881522749001547966),(1077,3514649),(1078,3547417),(1079,1416266116777984648833699652814871464203436052),(1080,3219739),(1084,3416349),(1086,3514653),(1087,3547421),(1088,12987016787981905371153),(1089,30528513261087326856183813),(1091,2400521),(1092,3252517),(1093,3350821),(1095,3252519),(1097,3350823),(1098,213861052039244),(1099,216060075294796),(1100,1108013066782941337),(1101,220458121805900),(1102,222105241501740),(1103,224854020571180),(1104,222657145061452),(1108,3350833),(1109,17181884645),(1111,117110270566547),(1112,1715922041267961924),(1113,8117553768722064375948),(1115,1328615222764298316),(1116,140754468479129),(1118,3137847),(1121,3547447),(1122,216060880781411),(1123,1032479775865302696979031826468),(1124,8191322747111268819079),(1125,19647332235236435579551764),(1126,103366375415941),(1132,3547457),(1133,3187015),(1134,3689691126247949647876),(1135,3252549),(1136,102266461061265),(1137,3318085),(1139,3219805),(1141,3252551),(1142,3285319),(1143,3318087),(1144,2576145825245948775514051426123793),(1145,1878068121400131634),(1146,1896082519909613618),(1147,9002984002601855197205),(1148,1945622115810689074),(1149,3252585),(1150,23386847569632316140694963387336762247572837515270),(1154,3318109),(1155,26297272815874931079487513),(1157,2793793),(1158,1445724207111176252),(1159,132045344712554179809531548479109172740116),(1160,9297978754048064987190),(1162,19647258394216945212899348),(1164,9002984003701568995476),(1166,972861642219069576),(1169,1153060605781270688),(1171,1040435979809554582),(1173,39881687938962269401209586782362058898),(1174,1134992872366907445),(1177,1107989974220185750),(1179,11806479192864883712025),(1180,762589200042650530362150666244),(1182,1044962122311188663),(1183,1044962118888358033),(1184,115759333124481663594061846),(1186,15385147564608570695757),(1187,3449189),(1188,3481957),(1189,9335065910724698251285),(1191,309521886228302928163606331430),(1193,3449191),(1194,3481959),(1198,77380587633871627382128813),(1199,28412966877252667945926678),(1200,707150363917205638),(1201,633901773896676373164203933900),(1202,103366375415972),(1205,3481969),(1206,633901773527669425848832401556),(1207,3023169),(1208,12483698833),(1209,9408969986663605567636),(1210,118761551470739),(1211,140200014872726),(1212,117110136520837),(1213,1098978926540259461),(1214,100616522317956),(1215,38386863152510234679238678),(1216,1148555909729329329),(1218,562996686222671901),(1224,7674683292164526555272),(1225,100617260572735),(1233,172880225866910014581160223145266355019796),(1234,96718234826099057001496593),(1240,17181761636),(1245,810733705034899477),(1270,13134568226422339821604),(1272,32154296145428759739743264644879573253961833365524),(1274,8264952076524132671509),(1278,6937351691901245574964989965533191),(1279,15571017941),(1283,3689754181594427990053),(1288,8781650078267037679670),(1328,79169199546393),(1334,12618036870511105556559),(1335,103366241001605),(1336,1720444885033271358),(1337,1540282755446382614),(1338,1878069770868924493),(1339,1720444882952806462),(1340,3416421),(1341,279807698323500494243930701892),(1342,1265563178176659478),(1343,28412966809682178847457288),(1344,11363577188362450542617),(1345,9408812373322977894598),(1346,3383639),(1347,3383607),(1348,2547993),(1349,18740379584583234373206036),(1350,25691961310803128658108438),(1351,3416445),(1352,37782916796576829731733536),(1353,9482734445510197125286),(1354,37783433354953239219109920),(1355,37783433323428041827393568),(1356,1071984270166614182),(1357,10330568524683647590420),(1358,7748766872050630666602952947974206),(1359,1153061708313116883),(1360,26297272838392927807021076),(1361,1396183508611162134),(1362,13023973324872827199510),(1363,38388006882169101775986713),(1364,846844077627690166491336065044),(1365,959353042293014660),(1366,15200680120022714261529),(1367,1396149973036736534),(1368,140204713017564),(1369,9445881522748330311893),(1370,12544348973408069525524),(1371,140202162692249),(1372,6382978816356022435886),(1373,99516071190662),(1374,3383679),(1375,3137917),(1376,84122774159492),(1377,10268893316),(1378,7969714102104837226630),(1379,13614260143428863828028),(1380,309521886228302930912586989648),(1381,11363464594523139842073),(1382,11363568183911840456729),(1383,9445872512251077689564),(1384,17181761752),(1385,972883632652992648),(1386,13208364209916567396422),(1387,14563876948),(1388,14563311640),(1389,14563876960),(1390,14563409944),(1391,2892061),(1392,9408979022452780179644),(1393,9445746394417134698656),(1394,3468402264857574031380),(1395,2531613),(1396,139103053717710),(1397,141295700901952),(1398,135255501242420),(1399,17181868263),(1400,1148557007965921461),(1402,3137889),(1404,1139543212446908631),(1405,1153056760108163285),(1406,140200551858348),(1407,3449141),(1408,1855536379099480096),(1409,1445708813008764960),(1410,7969682573058013659200),(1411,12655038453846748471366),(1412,314463067251302467504370524185),(1413,12581242467603137863709),(1414,140200014823574),(1415,140200014921878),(1416,3416405),(1417,38386973832974677137661972),(1418,128105990357056),(1419,29319845709414273399390228),(1420,29319919527919614859722784),(1421,1860056472475123774),(1422,1589840494832894014),(1423,3514721),(1424,2892097),(1425,1391648023146627120),(1426,1720444885033402462),(1427,139104731537624),(1428,3449173),(1429,1866192158128120523177374324523020),(1430,25692699239112873404039188),(1431,123709488251030),(1432,115465033918161135642271766),(1433,1720444885033402430),(1434,29319845686888028522807328),(1435,140204713017532),(1436,29319919473864323226796064),(1437,6937351691901245574968838457573383),(1438,14093884496543291547703),(1439,14093884498192558989367),(1440,127008022601863),(1441,3137857),(1442,38386973832963681350451225),(1443,38387453479834795660148768),(1444,38387896273750158727315488),(1445,37783433282889047305846804),(1446,69823731201487537983512728),(1447,7010469897823791005838),(1448,689132662241525788),(1449,707149264204234888),(1450,12953534641),(1451,1153054008711544992),(1452,134155989688446),(1453,11363577185613537116185),(1454,17249050750),(1455,9224227824150620070045),(1456,117108257234996),(1457,84122639433780),(1458,14130714927699797540944),(1459,3023207),(1460,38387232159450403762200638),(1462,38385793097219529056239648),(1463,13208364209916567248966),(1464,1099004215777730738),(1465,3320765255823988736044),(1466,140753864761559),(1467,140753864687702),(1468,118209782366343),(1469,140753864687799),(1470,2007092),(1471,1098981675319402643),(1472,1098995419684708499),(1473,1855536379099578400),(1474,1153054008711561404),(1475,74357830281905344559308966),(1476,1139538263839088821),(1477,9445872513898734166197),(1478,70126110063690805182513317),(1479,9076901584935490994326),(1480,990910129817165977),(1481,1148522370866495638),(1482,2007124),(1483,1085491219885859020),(1484,7305734894393693896839),(1485,9445872513898734067869),(1486,77380587606836832189685934),(1487,14093884491596093440062),(1488,1108020210789826710),(1489,9335025395928627650708),(1490,995415378712182941),(1491,121510330744989),(1492,105015844151461),(1493,3416373),(1494,1153060607593439420),(1495,9445872508949925167261),(1496,9445602264933125587089),(1497,2793781),(1499,14563876950),(1502,7748434238013413949587),(1503,7748456756011550802067),(1504,1071984270166769847),(1505,9335151479123860496532),(1506,104465886994582),(1507,19647258416744840498020384),(1508,3514709),(1509,17114833128),(1510,9297843613625530097688),(1511,1108003718786638002),(1512,1085495066498465928),(1513,1013428677844189334),(1514,3383655),(1516,9076798001593164685478),(1517,1139532215585702045),(1518,15384967400829514850324),(1519,140204108873921),(1520,12544348967910376710169),(1521,1044962118955237511),(1522,1139548159779184797),(1523,73752518749803148616515732),(1524,115457101719126400442097726),(1525,1044941228570157192),(1526,9445881516148374560928),(1527,115465033918152339079282710),(1528,118207768879236),(1529,1044941228167446664),(1530,703187724824897537175839735820),(1531,968374537145335958),(1532,1711436585125814331),(1533,135255501217945),(1534,215421214167891416914290016281),(1535,3121461),(1536,37783433305389451108917273),(1537,19647332235247982129479712),(1538,14967038078),(1539,3121509),(1540,1391681012522254396),(1541,117107988676660),(1542,14020097521897922011165),(1543,106389641590200916993515552),(1544,1445688469291941908),(1545,12618144956902162473030),(1546,3121463),(1547,314474552304843223513463930918),(1548,11437553318590417354790),(1549,14020088513050473963612),(1550,9445881489759759761553),(1551,9445602263833748177041),(1552,38385793119740276106379296),(1553,3121473),(1554,4612235510912603635741),(1556,972865490979594373),(1557,15237582630763826569278),(1558,19647258416744840497987604),(1559,1400688211777126460),(1560,14093884496544566927454),(1561,1387154318989631508),(1562,33854018585810625662386222),(1563,3449175),(1564,1724930340168548422),(1565,1040455773099180166),(1566,9445881522749001547998),(1567,38387896201690914952200230),(1568,3320765255821304053764),(1569,5111771407403501709985383521550468),(1570,130307698565256),(1571,9298240007367881752712),(1572,138554573168781),(1573,11806425149670294937632),(1574,1531305793096949828),(1575,1589839396126556220),(1576,37783433305410893599178784),(1577,141304357945456),(1578,1387141674270367780),(1579,3689754181594427990020),(1580,100617461989524),(1581,12618144956902162448454),(1582,12986944727638283395089),(1583,139102919516317),(1584,12544348966810663755796),(1585,11806488200064608370720),(1586,9335097462319832735908),(1587,117112149426308),(1588,314470926191642825358326612016),(1589,886458763938104537795170590758),(1590,1396149973036736550),(1591,8191210138977971609742),(1592,139100905914525),(1593,139103053660317),(1594,628940642424331266672850813070),(1596,3547445),(1597,127006076666023),(1598,9076897063191639670932),(1599,99516339626118),(1601,1724931989905834064),(1602,869299194305052817),(1603,76775681952659250477670574),(1604,140753998979285),(1605,3514711),(1607,8560320698775009263749),(1608,100617327853740),(1609,38388006895679902000398401),(1610,11437553318590417379366),(1611,255044968012293734397450125334),(1612,12544222866021097578525),(1613,864776896871931929),(1614,1540278906014556182),(1615,1711437685778513980),(1616,9445818439364641030301),(1617,29319919527907518889558048),(1618,3763342978061292347396),(1620,134156593717473),(1621,1153056760108196056),(1622,127008962560166),(1623,1540282755446382662),(1624,134155519844545),(1625,19647332235247982129446932),(1626,123709488111797),(1627,74357239914028594649227462),(1628,37783433305411993916112928),(1629,9445840978806006530200),(1630,38386973855493775927328800),(1631,2531609),(1632,140753059373269),(1633,15385327710792890245221),(1634,968374535333134468),(1635,1148517422460141725),(1636,37783433354935644885319712),(1637,11364045576467592421401),(1638,28412966863738020437475350),(1639,28412966809694825110355993),(1640,9335137999664684073136),(1641,14020088513050473668653),(1642,1441249191900184608),(1644,17249050688),(1645,38388006873149807557795872),(1646,1148555359906676919),(1647,1098981675453816996),(1648,140750441808029),(1649,106115557081245),(1650,140750441791645),(1651,9445687834974842683420),(1652,810733700538114069),(1653,27808503967428858670661652),(1654,12987016787982039916561),(1655,1873612350461542432),(1656,125350030385157),(1657,140753999036645),(1658,140753999036597),(1659,3121493),(1660,40546159957512829663711936759556907028),(1661,114860497212360430753120276),(1662,11400650838089163833364),(1663,34155954870289456265691158),(1664,217707194990636),(1665,2140029502323630850052),(1667,10330415389651463372805),(1668,218254266122244),(1669,4612100396326377136148),(1670,1062977070778040516),(1671,38386973832974677137874969),(1672,227807264501402406704774324244),(1673,1112516666678870180),(1674,977398781111894113),(1675,131956697178221),(1676,38388006841633956350369812),(1677,1711436584052219964),(1678,1711498158918287452),(1679,15385147574503235821645),(1680,15503515702),(1681,38388006841633956014825492),(1682,9076653868811292082326),(1683,1098981675319574661),(1684,257522661627167870579594543126),(1685,127008962781337),(1686,2810165),(1687,77078356151944172696731820),(1688,15385147558010427047996),(1689,108203030288100962167349295),(1690,37783101318059662709833774),(1691,3023201),(1692,17249067072),(1693,58035006949893827085934615),(1694,17181630677),(1695,38388006841633956014825497),(1696,17248559230),(1698,279807093712985204193264795680),(1699,1107994922022486151),(1700,37783433354950489835978772),(1701,15200680126069894455316),(1702,4612172457770383466516),(1703,114854631251345926030852133),(1704,7708197100478707265419444872773700),(1705,217709342736460),(1707,1144046262788087982),(1708,14020606485282543321180),(1709,38387490413869084560539692),(1710,1148538865957093533),(1711,85767611424789),(1712,1040455773099319447),(1713,1098977826827509908),(1714,11363577184513824161817),(1715,139104731668712),(1716,1720444882952634419),(1717,17249050736),(1718,139104731594945),(1719,140204511576257),(1720,213856219611140),(1721,6937193211099269804917620864696407),(1722,869298094457880736),(1723,12987070831177568067609),(1724,26297162157928486757777430),(1725,38388006967746293205008422),(1726,13171484235866900856880),(1728,27808430166941764950343700),(1729,123708011634845),(1730,1108020213608800409),(1731,37783433354946641343717405),(1732,8117414157133615890579),(1733,62870636653085369849487502),(1734,15385147558008749203476),(1735,1873533183275270176),(1736,1544804499364626494),(1738,77379554476576516559077533),(1739,14020088513050473963580),(1740,972865490711134341),(1741,135255501349080),(1742,15504023768),(1743,140753663484120),(1744,132506655138008),(1745,1139510222534189209),(1746,140750441848848),(1747,12987070831177568526368),(1748,1107986125592977431),(1749,1148552060969165016),(1750,9445818439364976763040),(1751,1747442840008957956),(1752,1148524020133937318),(1753,103366240837765),(1754,9445872513900143747260),(1755,1035945576267300947),(1756,9076843046387410083975),(1757,959382182505652377),(1758,636364051456599911014700556424),(1759,1535796200598241372),(1760,124807187701924),(1761,124806717800596),(1762,77380661420849018577494191),(1763,76473561187228334476247204),(1764,1153027618216861757),(1765,1085473625753428145),(1766,9445818439364641202336),(1767,14020088513048594620445),(1768,9298023808193663434908),(1769,1031423832416788613),(1770,9445746397715736297553),(1771,1108016912255041711),(1772,9445881522745175892149),(1773,1107986125795221654),(1775,1139538264443338925),(1776,13208364209916567396390),(1777,7748766888976957276835357435682910),(1779,1148524020133961878),(1780,38388006850642804537008153),(1781,6494006103054195196039),(1782,9445881522749001441470),(1783,9445872500154973225117),(1784,954848893111279751),(1785,104465887043719),(1786,1139534415078768788),(1787,126035128867289459990429732),(1788,139101174472878),(1789,12544348966810663952413),(1790,77380661402831873436532908),(1791,9298194926832661831741),(1792,138548934615101),(1793,9445831944663951343712),(1795,140200014921881),(1796,140200014946457),(1797,9445818439364506919072),(1798,9445881518899099713708),(1799,104465887043734),(1800,3136320334185749331972),(1801,16175079577),(1802,27808430103891370167156756),(1803,1080994217999442085),(1804,77380587620358628872519861),(1805,9076766473646993752159),(1806,9445881522749001416894),(1807,1787959290313760772),(1808,869298093987987519),(1809,1837530776884428881),(1810,140752858022069),(1811,118209647976595),(1812,116561924366473),(1813,3173083187703512612868),(1814,38388006895683750760792096),(1815,4685909893919564873760),(1816,1396163717401862163),(1817,1396149973036507155),(1819,12987079838376621940768),(1820,633902378470248625024578281678),(1821,314466089898014508338383159316),(1822,1148540514956067020),(1823,140204712845505),(1824,887303695062114436),(1825,73752592536779443454517405),(1826,1148557009576632508),(1827,8117540287063797440645),(1828,1823973793681547270),(1829,13208440776058035019846),(1831,14094708658021262041135),(1832,53199119357155448965939336),(1833,6494033124652764766343),(1834,12987016787981436035104),(1835,111225861386506744800010320),(1836,12987070831176964505632),(1837,14020097521898996146236),(1838,940910600596194861120471334972),(1839,1711436584052072507),(1840,1711436584052023325),(1841,9408965508355497582782),(1842,14429642884),(1843,1720444884831576111),(1844,9408979022453853921468),(1845,4132476041012858945552),(1846,1098981675453816980),(1847,9408979023553701462238),(1848,1153061709319749815),(1849,8265145769249046364316),(1850,1396146124343336982),(1851,115465402853036562720612384),(1852,1004420927289540672),(1853,7261894951168312449307894763348000),(1854,841829755485587614731245502468),(1855,886471457437845056170932953120),(1856,1153061709319692471),(1857,940932357460450251106844975108),(1858,1135029716073300092),(1859,13134568226422474448964),(1861,881516070503235683983752314957),(1862,115465402853049207104331808),(1863,940942028867007175288410374204),(1864,9002898420463094104198),(1865,972895727079120967),(1866,14610325754071686414352),(1867,114852565098902885035974693),(1868,1720444884026376251),(1869,5111771402567281864138860839272596),(1870,130857387728993),(1871,9408979022454189686972),(1872,74357830281905344559374511),(1873,959372835784401053),(1874,2535581006341135292622127065735221),(1875,37783433336941040001228877),(1876,17114759409),(1877,42540427923887284501318277863484997820),(1878,73752887684684622807072900),(1879,1040455223477985427),(1881,7708157486397782161131526119137362),(1882,1585320401323024416),(1883,1108018014988058799),(1884,38388006895683750760775712),(1885,2941239),(1886,1616826354777866278),(1887,1824027674583752780),(1888,1783495277937418316),(1889,9076820523440733208726),(1890,1004420928631717972),(1891,120960709206164),(1892,1400689310483333182),(1893,29319919527907518755242016),(1894,140202162446514),(1895,12987070831176427241489),(1896,12987070831177568362525),(1897,1130537659036631188),(1898,609136625549340423124380074134),(1899,869294244891959444),(1900,38385793119740276307787798),(1901,1711436585126035547),(1902,4612194975767178092576),(1903,29319919527918515347783700),(1904,633902378359595187678180262094),(1905,13208945174268498190374),(1906,8523395679932774531204),(1907,38387896273767753061204000),(1908,66498484090639526938181777),(1909,7674638264415596716172),(1910,1148557009711145135),(1911,959366238379032733),(1912,1148552061573202136),(1913,1144046262788169902),(1914,1153060609002479680),(1915,16174760113),(1916,130307430326404),(1917,1468220762757849127),(1918,77380587633871626845298881),(1919,16175079448),(1920,11437445232199360462895),(1921,11437445226701466550279),(1922,421967249968925371922678417641454482661380),(1923,707145415577936006),(1924,9799082121),(1925,11806208974138261053457),(1926,1107989974220161199),(1927,127008962560183),(1928,12544240884268098854917),(1930,1148548762434330850),(1931,14020088513050138124341),(1932,131407076188294),(1933,37783433354953239218593817),(1934,115464222261428487545389103),(1936,38388006967746293205024828),(1937,140204108947672),(1938,972894631594852500),(1939,9445881522748464226476),(1940,77380661420845722727334094),(1941,9445872513900143747292),(1942,37782916742518788984291357),(1943,15680241429891131244592),(1944,314474552489432276284576596023),(1945,13208422760010325221414),(1947,29319919527919614859411478),(1948,74356907723996135383269511),(1949,1540298698834763798),(1950,1148557009173881015),(1951,7969808679346279424133),(1952,139104731463873),(1953,28412966877236173258014740),(1955,34156139369260889183625233),(1956,609136020532996765652402487430),(1957,74357424381469331744276614),(1958,1035946675980648595),(1959,123709554925721),(1960,118757524643975),(1961,2400525),(1962,1153061705292882080),(1963,309519165960709828213360525348),(1964,972865490711117959),(1965,37178048044889095121666070),(1966,309514329740872988338164072470),(1967,959370086871089300),(1969,1071984270166999137),(1970,139104731668709),(1971,1837521980522930254),(1972,129757876101316),(1973,6457112614906776092808),(1974,14020097521897586565149),(1975,9076770979996407218326),(1977,139102651064513),(1980,139104396026076),(1981,2109625644049759195788039638269977),(1982,8265136760400524206236),(1983,314473646385435442613838397520),(1984,1153061707239137437),(1985,140204712902846),(1986,1148555358832697534),(1987,9445872506202488479932),(1988,314473646274736963223181312038),(1991,1031423832416821381),(1992,17181745335),(1993,13134590746619634556964),(1994,29319919527921814218211350),(1995,4612122917624860639254),(1996,12617964804669589348377),(1997,1387141674270367764),(1998,9003002018649834406021),(1999,990910679573217413),(2000,10330415389651731947542),(2001,10330613566177009647636),(2002,66498779337639292866560134),(2003,26297272838392927807053849),(2004,12544222866020157857817),(2005,103670074941846170930438166),(2006,1896066026362781764),(2007,1535760461839351828),(2009,14056991010046415265854),(2010,9445881521099398504670),(2011,11363577191111095369757),(2012,8523368657784919343254),(2013,972883632652992660),(2014,131947905556497),(2015,73752924596187168735658117),(2016,1153061708514320574),(2017,314470926228473253213881352236),(2019,77379554490087314904318097),(2021,9076770979996205965462),(2022,122060220833942),(2023,36875853429412795251048468),(2024,84122707067025),(2025,1153055660596584664),(2026,11843246591219194896409),(2028,9002984002601856114836),(2029,19647332235249081641074710),(2030,309504657153557798708773650454),(2031,127558450086081),(2032,127558449897625),(2033,1153055661200564440),(2034,1153055660529459416),(2035,9076798002144061571207),(2036,122060220833927),(2037,93091900179186579986096153),(2038,1099010815800647895),(2040,103366241173652),(2041,115457101809195093984813111),(2043,12987016787982039588881),(2044,74357129229057803783684231),(2045,869298093988085920),(2046,1130525566757953671),(2047,15385134050509878386741),(2048,11806208975238779346969),(2049,87971199090823),(2050,752184710319382660),(2051,9003002018649833898131),(2052,42540427933790804778689814218214670489),(2053,17114833112),(2054,37782363340203724858834988),(2056,9445872495206566863053),(2057,123705326977156),(2058,11437553318590417354774),(2059,11437553318590417379350),(2060,93696436884977388666396697),(2061,1135039063399170237),(2062,9076798003793396162695),(2064,1908838),(2065,9482765990501684011189),(2066,38387453493361538668937248),(2068,1062977070777794597),(2069,11806353092076257116189),(2070,972895727280881800),(2071,9076798003793396162710),(2072,1107986124788383891),(2073,1044962119425228936),(2074,140203303379125),(2075,9335065929974743187652),(2076,127005875388566),(2077,959366238378950809),(2078,1013428673683046548),(2079,127557644509337),(2080,139104731668711),(2081,1031424932129833108),(2082,11363649242107861958661),(2083,8302007694811517304964),(2084,604184865318429941228973097109),(2085,96718677692073663508422681),(2087,15237433991081509568534),(2088,1144046262788145329),(2090,77380587593334832286630045),(2091,1040435979809603750),(2092,9408911461862038323398),(2093,1837528577726980174),(2094,38386715538020300621275180),(2095,75564985024914070546292893),(2096,38388006954232195318456352),(2097,1842018980395655174),(2098,15385147560759206117436),(2099,15237433991081979469849),(2100,77380587633871626241040558),(2101,6287858957367055425590093871939606),(2103,125906699346101),(2104,1468229559052197894),(2105,945889557857517472536567668758),(2107,37783433305411992103944221),(2108,140204108947609),(2110,12282355862),(2111,1098994319703179412),(2112,15975452360722967052326),(2113,125358017388679),(2114,140751918243993),(2115,4686022490505305563183),(2116,11474446838077608960055),(2117,1148553161286230248),(2118,140204243321073),(2119,140204108947671),(2120,140204109005025),(2121,115457101809203891151839319),(2122,1044952223686361241),(2123,14093884498193632993367),(2124,17114734823),(2126,869298093988085913),(2127,59243416400319521383055493),(2130,140203907670242),(2132,1144041313307910294),(2133,134155989614775),(2134,131957302001805),(2135,73753035294666559392768152),(2136,9261364524271848161428),(2137,9445746396616225054880),(2138,307037240588872628475169177628),(2139,1080994217999302833),(2140,103366241173637),(2141,4612122914324513988628),(2142,972865490711117957),(2143,633902075796053850299794063534),(2144,76473561187228334476247252),(2145,9408979023553500029150),(2146,140753864818871),(2147,1535760461839237140),(2148,16980558065),(2149,127555161342085),(2150,140753864892599),(2151,134156593668279),(2153,37782326446705681365180436),(2154,1396149423549374502),(2155,84122438541444),(2156,12617996332616565071891),(2157,1044935729871003783),(2161,56494725369673081613575009960063975428),(2162,93702598165064096694820870),(2163,7969961813278951940243),(2164,140204713033950),(2166,17114587340),(2167,84122774061188),(2168,9408884439712303276198),(2169,1013428673951506580),(2170,13577312602188096593959),(2171,9445881521099733999809),(2173,314473646385412920766806753312),(2174,1720444884026613847),(2175,3763487110841554223108),(2176,38386900045993434027507756),(2177,309521886228262374873621823536),(2178,9482774999350541475990),(2179,139103321440310),(2180,1022438075987951764),(2181,1585320401457225760),(2182,134155788288183),(2183,1044935730676310151),(2185,135801900679222),(2186,1157541660789178452),(2187,1080983215097413656),(2188,16980517047),(2189,3763342978061292322820),(2190,33551565517748463147728900),(2191,191870819483724),(2192,2271852729299684337512623165022254),(2193,8892375562212759486488),(2195,74357719601440899416244374),(2196,210469454010749894714980565017),(2199,1724914395572043808),(2200,51177001973772328859204177714946842630),(2201,972863841443692689),(2202,1153055660595724342),(2203,2140065532221906542598),(2205,139104731537623),(2206,29319808824936074953621524),(2207,16576921702),(2208,28412966877248818111520788),(2210,122610379243724),(2211,7822122094977765023765),(2212,954848886466486293),(2213,8744747577974843482260),(2214,864795044384989340),(2215,1044962122311327879),(2216,1783478785128718412),(2217,100617327837351),(2219,77078245480485829779841196),(2220,1022421581635739802),(2221,11437373172956055117849),(2222,117661570228361),(2223,3763541157889266212870),(2225,972865490711109768),(2226,14093884498193834369086),(2227,38388006967746293205024816),(2229,9445881521099197178046),(2230,103367843486942513972305945),(2231,103374594950219900188172295),(2232,720662262310944901),(2233,12617996332616565317651),(2234,7969961814378463568008),(2235,56494056017969720086927536568496480277),(2236,314473646016451012195346997273),(2237,74357129233564150579642518),(2238,940872213290266487855325290545),(2239,1315079681447600149),(2240,1842007985816510510),(2241,1107986125593821337),(2242,1108020211259728038),(2243,4612122914324849532953),(2244,11806353092076257017881),(2245,9445881521099733999799),(2246,135802303979684),(2247,279808000370424894123485380652),(2248,38387453493357689371549721),(2249,279801652587471656092023791662),(2250,38388006967746290789048373),(2251,14094172729670303096935),(2252,12987079838376689066064),(2253,888879336213870784220666568769),(2254,314473646385412919117069566022),(2255,8523409194030259167385),(2256,314474553079777614144354091056),(2258,1387212592636117012),(2259,14093884496543895789647),(2260,1720444884026400827),(2261,6896247072203837765527830072967172),(2262,14020088513050138288205),(2263,34155733477832074415423532),(2264,12617996332616766644249),(2265,16510656728),(2266,123323420671532149682978848),(2268,1711436585125765173),(2269,279803768650400363507559546924),(2270,14093884498193834369118),(2271,11806479219254303899693),(2274,3763397025106856566790),(2275,1441256888481579040),(2276,1013431976379195575),(2277,1819524072808636460),(2278,945894393560867997995703713830),(2280,14647106637931078631428),(2281,13208337187768711503919),(2282,130881604994736979389620253),(2283,14647097629632178044934),(2285,1012738319093439253095324467204),(2287,93393209305904744159690772),(2290,14020088513049668362285),(2292,1720513054888542302),(2293,7748506940007999354957400151801950),(2294,14020088505352482988085),(2295,14093884496544365289527),(2297,115457101710114251841454119),(2298,13134824936549372452965),(2299,11363649248705133256724),(2300,1148524020133937302),(2301,9076667379610442629270),(2302,13577312604388730724423),(2304,7305658333200229924999),(2305,1783494178157273166),(2306,139103052759068),(2308,841829452995864751357164568580),(2309,1711436585126035507),(2310,631424986976067851716553605270),(2311,9445881521098123124919),(2312,9408979015306290380975),(2313,9076694401208206639236),(2314,7969714099905478312068),(2315,106113677393944),(2316,12752183431),(2318,1099005864708931608),(2320,12953575601),(2321,106115557105821),(2322,1085491218207908000),(2323,1148524020670898357),(2325,1153061705292939424),(2326,1099010815599329453),(2330,1153045212618539196),(2331,12282331286),(2332,6457081081462845964424),(2333,114859316620739711664037924),(2334,10268778512),(2335,720660063086346256),(2336,1099005318040944804),(2337,38386973832974677137858589),(2338,1819489987679658030),(2339,100615448477828),(2340,12282159236),(2341,98961750958101),(2342,5756032705080064180249),(2343,7121298999746992775313),(2344,1157565307470405782),(2345,85767611654165),(2346,98966516178965),(2347,88520954478620),(2348,88520953921552),(2349,972865490711117969),(2350,127008962543797),(2351,846776246285254790),(2353,8301845569623112196117),(2354,6494042131851214160008),(2355,10330320810210796642311),(2356,95669055627419),(2357,106115154198660),(2358,12819292332),(2359,127004801384580),(2360,767611684168092490135570333702),(2362,9445872513898734067886),(2363,6678405983748827086872),(2365,9445872482560639369389),(2366,11363649248705133297709),(2368,9371648620262064889941),(2370,29319587441478195374104605),(2371,1324114369768120326),(2373,83023128215684),(2374,1153045212618506412),(2375,1153060607928836285),(2376,604184865318429938479120285828),(2377,100615448576132),(2378,1842018978516606982),(2379,14093884496544566591535),(2380,720660062952112260),(2382,46246947236024010383204373),(2383,11363685274753373192237),(2385,8560325178182092259462),(2386,86321931665541),(2387,1013415480079679516),(2388,123705863905344),(2390,8560316169884131492006),(2391,105015642824869),(2393,1315106070867517444),(2395,1013428675696337044),(2396,9076897063191639695508),(2398,5152341178370962201361576002699430),(2399,38386973832974677137874966),(2402,633902378470293668717298966711),(2403,5111761501465224958596606862622853),(2404,13023910283276955811888),(2405,135252212596911),(2406,93997672215712058747043860),(2408,140203236540591),(2409,1139541013222080686),(2410,8191151602079091572878),(2414,132506722246872),(2415,16175079640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24862c481d51b01 0xf4494c8151455 0x101e203886e92d3 0x173c5ae486f824e) (w 0x26ca4c3c969007a 0x4ec6f18fd12152 0x322c4cd891b12aa 0x296e6b5803c9237)) (q (w 0xce452fd0a9145d 0x280c4e0851f0276 0x29cc01e87ff14b6 0xa4486d4af3930e) (w 0x1940bb878b221e 0x1ffc28f8a5e95ef 0x264c6344a5f807a 0x3c26282d5061e))) (q (q (w 0x4a940f3836f247e 0x3dc57b800e86df 0x48dc0f392a506de 0x261c52f86cf13b2) (w 0xdbe02f89692486 0x131416a92c919d9 0x280c1b789c09327 0x47401e88131462)) (q (w 0xf440b8a1515e6 0xdbe01e87ff146a 0x247c46190171429 0x17c1b7898714e6) (w 0x48fa52fc03d102e 0x1e9492c811d01a2 0x490c1e9898714b6 0xdbc52f805f12d2)))) (q (q (q (w 0x8b46ab8e9c95e7 0x99c02a82e905ba 0x265257bc24704d2 0x138c5cf84770c62) (w 0x2bda23bc3d305f6 0x4a940078a2f010e 0x1b4899878b08ee 0x48fc4ec89a901ee)) (q (w 0x296c3d2925915e6 0xf440987ff062a 0x4a4095811d130e 0x17c4b4924314be) (w 0xdbe4e0836f07a6 0x18c474e899509ed 0xdbc50a44f79392 0x1ffc51a803d102e))) (q (q (w 0x8dc5cf436f807a 0x12ec449915f239a 0x304c304910b1c46 0x2a145ea8abd1262) (w 0x27c211bc9091622 0x24ec1bf8d6907aa 0x21b418b8631157a 0x640b2886710ca)) (q (w 0x8ec11b85052412 0x296c271913d080a 0x7847a18121024a 0x25a44c3836f01d2) (w 0xf43ff8a3500be 0x8dc66c803c846f 0x26f47098a0e846f 0x380c4e6423b9412))))) (q (q (q (q (w 0x3aaa18bc75f2232 0x405a1b7ceb718e2 0x37bc4dc48939186 0x1cf4518496993ea) (w 0x28ac9028618930f 0x173c56e896924ae 0x8dc01e83150b8e 0x25a602f80ef01d2)) (q (w 0x43243a6874f019d 0x3c52a89df0302 0x5cc03580650aaa 0x3bc0689257253a) (w 0xf4c4af811d1382 0xf418b823b05f6 0x25a402f80e9046e 0x18ac3a49008819f))) (q (q (w 0x1b643c88a2b240a 0x1bfc4e08add0ebe 0x3bc11b803d019e 0x328a067c05f01d2) (w 0x26a46da81e306fa 0x16747e88f67145a 0x2da408e812b20c6 0x280c3a483d3257e)) (q (w 0x28c451791192192 0xf43af84e315de 0x25a402f80d1046e 0x31cc47e423b819e) (w 0x4ac2ce8a2d075a 0x26e488c89bd257e 0x8dc01e823b139a 0x17c07480ef01ba)))) (q (q (q (w 0x280a11dc0cf12d2 0x247c46190171236 0x7ec91f811d14e6 0x28bc36789931352) (w 0x1d7c28f8aef13b2 0x3443ee8237007a 0x33c4b4805f01de 0x17c07489c10476)) (q (w 0x55456e8986819f 0x280a11dc9c1007a 0x44645184317a18a 0x21bc20243ad9406) (w 0x1ed402f823b075a 0xf211dc03d019e 0x2bbc51743ad875a 0x3d9c1a084608b3b))) (q (q (w 0x20d4684842f11d2 0x138c44189a31052 0x4a409583d30b9e 0x47cc6574341a57e) (w 0x22ec48b8995192a 0x138c5b4834102fa 0x4ac1e985cf019e 0xeb402f823b257e)) (q (w 0x8dc01e875f0b3a 0x2b745bd8a028477 0x21be8108316875b 0x4942248b070a4d) (w 0x138c7c88a2d014e 0x174c2ea823b046e 0xf541699136814f 0x29c50148fd879e)))))) (q (q (q (q (q (w 0x1d7c11b886f075a 0x2f451640a7807a 0x280c11d82371f22 0xf43af83ad014e) (w 0x21c5cc40a7846e 0x48fc8b880f7001e 0x304c03681fb0886 0x4744c983391352)) (q (w 0x155c1f689d90d9e 0x43143c88a2d2042 0x13ec50187791f22 0x8dc01e875f0a3e) (w 0x490c2e785fd0476 0x1b62053c05f014e 0x49c0958129105e 0x138c2ea85d3080e))) (q (q (w 0x33c11b803d0f6a 0x2f6053805f0476 0xfb68108fd3145d 0x18c415a87a1042d) (w 0x26744ca8c791622 0x4a41f68b9f16d2 0x10144af8add0256 0x1d7c3da84e3017a)) (q (w 0x8ec0678237007a 0x29c1e9805f05f6 0x4a423b859c817b 0x2f42e792bf0256) (w 0x17c067823b014e 0x29e11b803d0ebe 0x2dec2fe87b70aad 0x13ec50183ad2232)))) (q (q (q (w 0x8dc01e875f0a3e 0x441c2ab40bd814e 0x1d7c28f84fb16f6 0x1f52067ca0302aa) (w 0x29c067421798e2 0x2f605e803d046e 0x28d43b98add0f21 0x40843c740cf8ebe)) (q (w 0x8dc053875f227e 0x29c51a423b807a 0xa747a3835c856b 0x34bc2bb86a1052e) (w 0x31c412787d50fa6 0x423451888ab0f4e 0x25821aec75f0ee6 0x258c24881a90382))) (q (q (w 0x7060f390030fa2 0x17e40e085bf08d1 0xd741fe8f830be2 0x1d7c84687a72006) (w 0x7060f387731156 0xa5c7298f471351 0x1f4c69785770d42 0x28c43d3875f0faa)) (q (w 0xff40488b4e86bb 0x3c1ae8c71033e 0x7040b3810301ee 0x402c45589d903ce) (w 0x3de3b9875f211a 0x59e3878d370c11 0x196c15a80f71381 0x138c06792850476))))) (q (q (q (q (w 0xcec0538237007a 0x243a067c05f017a 0x49c20280e909c6 0x157c3768f9881ef) (w 0x2c4464585050a06 0xf2c8ad88bb1182 0x3dc51a87731c3a 0x3a420289070b8e)) (q (w 0x138c05380bd019e 0x8dc01e87b500be 0x29e45c8a14807b 0x109205ec2371382) (w 0x7ac67080cfa442 0x28540cfc3b901ef 0x138c093892113b2 0x138c31a41c181d2))) (q (q (w 0x67c4ec423b8b9e 0x284a0cfca150476 0x67c2ab900b16f6 0x1d7c28f84fb0382) (w 0x47a211dc5fd02aa 0xdf414387d51ab6 0x31e44cd8a8116b6 0x15e42c2891f1916)) (q (w 0x2b9429283d70aee 0x3a427185cf12be 0x31e466542b585f6 0x14942bb891f0faa) (w 0xd7607484e315ca 0x4a3c067c0cf0855 0x8dc1d6ca2b03f2 0x8dc05e823b142a)))) (q (q (q (w 0x7e406740bd80be 0x8ee09584a0819f 0x31d223bc2b91739 0x128637984b3096a) (w 0xb0c16285fb1959 0x378a2afc6fb0582 0x2f5455e8525023a 0x1de4501459d950a)) (q (w 0x18d61dc8ae08c63 0x1e9c3fa84b31c39 0x1286250855e8ddb 0x109a2afc92113a5) (w 0x278c4d983b905da 0x77c15a87ab0796 0xd744bf8921039e 0x173c27181272282))) (q (q (w 0xe9c17642b581d2 0xf9c0fa8c1f0852 0x109e160835086bb 0x285405e86871ad9) (w 0x1fd656e87968f6f 0x155a417c75f2181 0x1e5c2fe851f09f6 0x2f434380a7102e)) (q (w 0x2f434387f5102e 0x3bd470c40a7902e 0x1dd451747f58766 0x704509486f8f6e) (w 0x67e3bc8773033e 0x138c67089bb0abd 0x27ec179812702aa 0x1fd20e0c689102e))))))) (q (q (q (q (q (q (w 0x7044f5455f902e 0x205c3bc819f0abe 0x1edc053886f0c56 0x205c1d6419f817a) (w 0x2dc20cfc19f0383 0xad44fc83ad8766 0x44fc40b874f0ebe 0xad63ba8779141a)) (q (w 0x296415a8efd14a5 0x205c3ba87490ebe 0x10940e78aa0856b 0xd141be83cb0cc2) (w 0x4b348ef832322b6 0x280c074812705f6 0x67c40b82b50ef2 0x29e05e87b7014e))) (q (q (w 0x27ba05ec55f13ed 0x1d3c3af80bd075a 0x28543db819f014e 0x2f63b38dc6814f) (w 0x1a020cfc6f10cf9 0x1b1c3ec42b5a57a 0x2d6c9598a80875b 0xca23dbc8850abf)) (q (w 0x245c63c8bdd0c72 0x31ec0cf47f5923e 0x316a0cfc77b04f6 0x16ac3ea449f893e) (w 0x21be35d827a8b57 0x127a45cc783224d 0x20d44568a85157a 0xbec2718883064a)))) (q (q (q (w 0x173c1e9897f0252 0x220e5af827a893f 0x35a2483c6b908d1 0x1c64793490f9686) (w 0x246e0e989de8e33 0x1c621b9c22f06e5 0xfd457e46bb8d76 0x1c6655e8b3c87eb)) (q (w 0x3e4a490c6f910d1 0x171c738495f9afa 0x25a609d817692c3 0x4b4a4bfc6d71f85) (w 0x49b444149878f56 0x1f42441c7d90d82 0x2e7a35fc6bf0b7e 0x128474e49d3917a))) (q (q (w 0x1b3c74e8a0c8943 0x45143ea49eb8d9a 0x120c4b149f19c8a 0x1f544c387d693eb) (w 0x1bb4490498798e2 0x27de1b583c29243 0x3eda4fac9f50fa1 0xb3492249f985f6)) (q (w 0x296e2db898693f7 0x2ce252fc6d1231d 0x243c6594ae183c6 0xf4c5918322921f) (w 0xb143424af385f6 0x3902048c0950122 0x1d7c7224685805a 0x2bf6183897895ef))))) (q (q (q (q (w 0x374a583c7772275 0x1d847f24b23860e 0x204640890f69673 0x1afa59ec7831d41) (w 0x1a248cd46bf8ece 0x2d7e3bf9156969f 0x2f625b4c7811da9 0x1e148bd4b6b8f0a)) (q (w 0x203e4078bec96e3 0xa625ccc75f1a5d 0x1c8435d42999016 0x1c863b389868d77) (w 0x434a4c3c76714b5 0x17948cf4a5b8b26 0x184e39f8612976b 0x242417c699105d))) (q (q (w 0x7ac0c14091857e 0x2ee600290e48307 0x257a062c3d70189 0x1d9c441495f8d12) (w 0xdbe34a836e8ecf 0x2dfa441ce1121c5 0x3be25ddc76b077e 0x146c3268fa50012)) (q (w 0xccc3aa87d90eb6 0x44c197876b0b7a 0x3e7c2204bd7877e 0x144c24487970c8e) (w 0x16bc3e8854f0e9a 0x20543af8c890e92 0x2ed62a58bb497b3 0x2025f6c1f92449)))) (q (q (q (w 0x1a5c0ca408183d6 0x1d9e6388766832b 0x41a260fc7752081 0x4622613ce1d2422) (w 0x41429f4c698796 0x1d2c4174c77877e 0x2e6c4ec482f9eca 0x2762640c5770b12)) (q (w 0x7ec0bc4b139626 0x328e5e58a34991b 0x8da653c6890079 0x1a746514cad8d12) (w 0x332e343803c995f 0x21ba651c0a71946 0x31c43ea87d70f56 0x13ec8578a0290df))) (q (q (w 0x335e665875f0a3e 0x9ea66cc0a702aa 0x1d9c3a887ab1bbe 0x1d7c40a83169a0b) (w 0x29c6658cd91a5f 0x16fc21f865299b3 0x28b4682821d0d82 0x48dc51782750d12)) (q (w 0x28c409d92a52152 0x27044ec803d2232 0x1f74665851f09f6 0x280c053924319b2) (w 0x34de90e8a089a0b 0x336469b8d0513dd 0x29c665875f1a5e 0x101c2024d059946)))))) (q (q (q (q (q (w 0x1ed44f78127257e 0x116c24f4405814e 0x173c1a089a30c72 0x272a1a0d2bf0256) (w 0x13dc6368c5b0cc2 0xd040be88bb122e 0xbec1e984e3007a 0x4afc094812b0b9e)) (q (w 0x28c45cf8a2e880f 0x5f441784a1132a 0xf40f38341145a 0x474095840713b2) (w 0x17f42e792bf2486 0x1f74200851f09f6 0x5f6053833b07a6 0xd0656e89290f2d))) (q (q (w 0x10140538ccb02fa 0x5f64f78ca31a0a 0x29c665828b1469 0x27043318b12880b) (w 0x336469b8a351406 0x332c145875f1a5e 0x5f2203c17d014e 0x12744254405880a)) (q (w 0x1ee47d391411b02 0x1d245f289d903a6 0x205467a8e25145a 0x1ed409392bf1456) (w 0xf4c66584e309f6 0x1a24518445b814e 0x31dc04290c9145e 0x147c5898a2d1b46)))) (q (q (q (w 0x2704196831500be 0x116c1a080a71996 0x332c0be8407080a 0x5bc09f417d814e) (w 0x389430980930f26 0x24e3af80a30442 0x4fe3e990b70855 0x5be36a86cf21fd)) (q (w 0x49740518c651c51 0x19aa051c6270442 0x74c0af432d9d76 0x71e0c281c68683) (w 0x26e2202c90f0815 0x35e2203c1db03c2 0x116e0938f7b0e72 0x3443af87792571))) (q (q (w 0x13141ff872a893f 0xff437a43ff83c6 0x1bbc78a44a18bf2 0x270227bc6270d1e) (w 0x133430d46639abe 0x1bd636b8b46899b 0x2cea39cd2d518e9 0x234c5438a851056)) (q (w 0x3b2478047b9919e 0x27023e9c3d30dba 0x3f8a425c17d2496 0x1124096490f9026) (w 0x9a41868970825b 0x332c18b49a386a6 0x3a589c75f014e 0x1d3c8b89003177a))))) (q (q (q (q (w 0x1e3c0f3811d0e9a 0x28ac92a8ccb257e 0x1a1c3c74bbd81a2 0x5f45de8b1297cb) (w 0x328c053884b0ebe 0x79c08e923e9627 0x28c42e792bf0f4a 0xf4c0688a2b24aa)) (q (w 0x328c58988131a0a 0x1e96053884b02fa 0x1e9440a8ccb0535 0x29a3d2c84b014e) (w 0x5bc3f3484b99ae 0x3cdc65e8abd0256 0x21840ed8589125e 0x28ac6878ca29627))) (q (q (w 0x212e053884b1382 0x24bc65e8abd17d1 0x32044ec886103b6 0x359c517874918ee) (w 0x29c2718813183e 0x36c58948618b9e 0x65404289d901da 0x28c43448a2f0eea)) (q (w 0x28b450183d310c2 0x24c24f805f0b9e 0x147c6658a2b1946 0x34418a84e309f6) (w 0x212c05387a502fa 0x252c14d89c0810b 0x1e94053817d1996 0x227a042c085102a)))) (q (q (q (w 0x1f7a049c2d3059a 0x1d641aa40a78756 0x1af40cf40ed8e96 0xf2c3f3417d9dee) (w 0x137c3ac86cd06b6 0x1494221811d0d02 0x1e0c5428abd18b6 0x197429141958b9e)) (q (w 0x29e3b580a686b7 0x127e137837f0b31 0x28aa2ccc11d202d 0x227235eca2715f6) (w 0xdfc1c591cb0dea 0x1e9653e815e8deb 0x101237ac9fb0de9 0x472c205484ba396))) (q (q (w 0x252e40a8afa90c3 0x29f651588150d79 0x2e8a3d4c7a912c5 0x1bb2589c0ff09e2) (w 0xd640af4ba387d2 0x2ef6017851486b3 0x1da43d3895d1565 0x102c4fd840e92bb)) (q (w 0x6ba559d1cb13f7 0x2ba5f4c0730222 0x316e0c281bd09a6 0x23c0e584a70165) (w 0x109423b842a894f 0x147c34b90ae88ef 0x1a5c8624c658ebe 0x159a63bc75f18eb)))))))) (q (q (q (q (q (q (q (w 0x31dc2b3c24524a2 0x31da640c51f023a 0x24ec30385cf16ba 0x326c640815f10da) (w 0x8b25aec5770b7a 0x320613190cb053a 0xd4c640829724d9 0x1d443ac86270fb2)) (q (w 0x147c34b85671ac2 0xa5e12287830ebe 0x31da139c27307b9 0xa5e6328b5d052e) (w 0xdac15cc2b904f5 0x3584149875920ae 0x91434b856704c6 0xdf4194820f18ee))) (q (q (w 0x65214bc51f052e 0x2bac1e585cf14ee 0x57c3ac81e106a6 0x1a5c2b3811d1ac2) (w 0x2af412287830a3e 0x22b445a886b18ee 0x29f214bc7b5052e 0x21414b83dd8d2e)) (q (w 0xa5e50189ef0f06 0x1d7c53ec81518e9 0x1dd434b894a96bb 0xa5c5ae8a0518cb) (w 0x205c5774297810a 0xa5e3af829716bb 0x323a63bc2d32395 0x35ca651c6270446)))) (q (q (q (w 0xf2c36684df1532 0x6543998a770fc2 0x2af454287830b9e 0x16bc2db89da832b) (w 0x49b410d903294ef 0x335e0a58145001e 0x316a66cc08f08d1 0x227262dc07303da)) (q (w 0x10421c0c3810722 0x227263bc40b18ee 0x1102682c385072e 0x17ac6134d0f88fe) (w 0x1dee3d3877b1006 0x2acc63b826d2489 0xa5e14b89c084db 0x2cc2559c2fd0645))) (q (q (w 0xdce8b6904f06e6 0x252a613c0ff1b11 0x319450b4c778eea 0x31dc3bd8a429a5f) (w 0x1d7c1a08a770d2e 0x20546f6477b810a 0xf2c6328a430eea 0x1dec4328a8722b6)) (q (w 0x1dee04281271a5e 0x17c423491a515ed 0x295c3ff8f830dda 0xca413f841094ef) (w 0x1dd41ee4c658716 0xa5c0938fa3010a 0x49c80b8a3487bb 0x41c447689249a5f))))) (q (q (q (q (w 0x13a456680430b3e 0x14a4303910b0c12 0x34bc7c185c70a4a 0x1dec3ba8a7703c2) (w 0x456c1a290170796 0x2eac5438a851276 0xf74433886510da 0x49c32d80850f6a)) (q (w 0xdca14bc29705f6 0x173c0938a85157a 0xa5e14b8a1486e7 0xa5a1eed2690391) (w 0xa5e4f7875f16ba 0x2bca3bdc46b16e5 0x2702476c38b05a6 0x1bb45744297852e))) (q (q (w 0x20c44478bb8924b 0x16f410b4a779a02 0x10dc23442178ed2 0x34de12281949a5f) (w 0x289a6a1c0e113b1 0x49c8394d55810a 0x275469b89de9abf 0x415c0148cd69a6f)) (q (w 0x52c61d87592212 0x43142b382452492 0x31dc3af851f1412 0x348426f4c3b8d2e) (w 0x14a459884430d9a 0x2a1434b8c3b0b9e 0x159c8624c3b957a 0x47450185678d2e)))) (q (q (q (w 0x1d7c068851f1876 0x1a5c63b8a2a9877 0x15c66b90569ad3 0x7846b081630eb2) (w 0x147c50a82450ace 0x4743af8b5d0d2e 0x21946b48a030ace 0x1d7c14b851f1876)) (q (w 0x35a62e78b829877 0x16f44ef8c9b1a6e 0x241a44d378aee 0x334488484a50882) (w 0xb7c5c386b90d66 0x31dc69b8c3a8693 0x2d7434b829701c2 0xb2463446b98ebe))) (q (q (w 0x15c4d582691346 0x2194497816319da 0x4742e781e1119e 0x159c88a8a39032a) (w 0x285c8628a7d048a 0x1ed428f86b9140a 0x2d7434b8775010a 0x2ce44b641958ebe)) (q (w 0x34451588150a9e 0x22f45f746b9852e 0x173c1e990171f56 0x1d7c5ae8a149347) (w 0x1ae409389a314fb 0x9041a446b9832a 0x1a4c3ba905506de 0x204c2de886f0dce)))))) (q (q (q (q (q (w 0x153c4ef83498ebe 0x275a1b7c75f121e 0x268c3af8b5d0692 0x38406886b906de) (w 0x35540ca8127052e 0xd262d58468832b 0x28d40cac19513dd 0x1e9c38a821686df)) (q (w 0x1ae62fc90e88b57 0x16ac6a146e78dde 0xdbe14b836f0ffe 0x1b9c6388af70691) (w 0x1ffc3d3875f0e2a 0x2141b78a4313b6 0x65614b80e1032a 0x13a4292429793de))) (q (q (w 0xa5e14b89c08693 0x3d66b8885f01e9 0x411a1b7c4eb22e5 0x40f42a880fb0216) (w 0x3ec0858ac08b57 0x36407588308dcf 0x268e220903690bf 0x211a42fc85f1a09)) (q (w 0x1dfc5d14ac18aaa 0x2e8e0759044970f 0x2fbe0af8cbf1f35 0x49c0ea80e11065) (w 0x2a145544c3b85f6 0x57c43388651756 0x15bc0e54aa981c2 0x72e04684a70386)))) (q (q (q (w 0x1ae2253c2190661 0x30c189456f8dd2 0x444a189c75d0a36 0x143468646b98ef2) (w 0x31de3598f7918d3 0x35e41a287370659 0x144a196c45b0e76 0x49c5f7445b8ea6)) (q (w 0x1da47ce89a297df 0x49c19649a38b5e 0x334605f8116865b 0x1e5a258c4b122b5) (w 0x1d4c4d14ced8aa6 0x34de3a990369347 0x1da44fa90111345 0x1d244a54d438b5e))) (q (q (w 0x1da428e8df49297 0x34da28ec54f0b5e 0x1da47c387d50c8e 0x1da43ea894b0b5e) (w 0x47d2323c54f0b5e 0x182a4a5c26114f2 0xdb40e14d378b1a 0x34e06f80d28387)) (q (w 0x167206fc1d51535 0x1f521b6cc310e66 0x1ac222dc76908b6 0x1676208840b05a6) (w 0x167a69bc4c11a6d 0x1840b84d55a23e 0x1b442228ad480c3 0x133e26784689ad7))))) (q (q (q (q (w 0x3efa0e5c2e50395 0x15f471142e589c2 0x43f26b6c6090c0e 0xf446254d738d9e) (w 0x312e450859d0702 0x3422094c12923a1 0xe042ce4d798076 0x35fe0938fa09afb)) (q (w 0x20d26c4c1d51381 0x22426c9c0e501aa 0x1484333489191de 0x44400745218e6e) (w 0xdb655e836c8e6f 0x2a1482786610a51 0x36d611e82629b47 0x3c0a6aec4ef1ab9))) (q (q (w 0x1ac468088310252 0x11242944dc7879a 0x13ac86c4dd3824a 0xd047248d7c89d7) (w 0xbf424f4d7d83a6 0x2cee59d8d7c893f 0x228a642c2f11909 0x312a6bec2d910b6)) (q (w 0x3eac79d4ddd91ae 0x37962e7812722f2 0x26860ed81e31341 0x1f926f6c06721dd) (w 0xc823d1c7a307ae 0x2234109885d06fe 0x4ac93e82392236 0x31e46368e310686)))) (q (q (q (w 0x1be26fac2fb1186 0x2e8489a4e03895e 0x3816122869724a2 0x1e142a68b8f2155) (w 0x38d62a48796971f 0xd42720c5491b55 0x3f9c3374e4580a6 0x1d043a287f30a6e)) (q (w 0x178c4048f230f2e 0x1b1a724c7850a92 0x2bdc324829d0d76 0xddc6ec8965166e) (w 0x1aee2a6900a8c93 0x2dc41e585c70fcd 0x1d1429b4b3786a2 0x37663b28b7a96e3))) (q (q (w 0x57a726cc330a05 0xe6c65c4e5381d2 0x3a260ea8e718b1e 0x3d2750c6a11e2d) (w 0x34246a992030b06 0x263c8be87e281eb 0x2bcc4568c79157a 0x2bce3cd82fb0646)) (q (w 0x115223ec47d00e1 0xd5c37285331a8e 0x3e226a3c67d0d02 0x1f02755c3d90466) (w 0x3bc2c9832317fe 0x3ebc6fd4eb18736 0x200c71c4dfb81de 0x3ade7f384569007))))))) (q (q (q (q (q (q (w 0x46121dbc3b70fad 0x2f146fc47d78e7e 0x1bc1344ebb8826 0x1df48614ec9a196) (w 0x3bd62f08fc69dab 0x2dc2567c73f159d 0x1b543f34b718e7e 0x642844efd8ba2)) (q (w 0x24ec43680e702ca 0x3572781c9311622 0xe6c61d4d5d8b52 0x3c7e29984589e27) (w 0x3c9e0b1801502bd 0x3cd611a84490659 0x3cee1c983832201 0x20ac7198f271069))) (q (q (w 0x3d0e46788d3150e 0x24bc0b1809f0c11 0x3d16093906710ca 0xd1c7938d7902c5) (w 0x24ec461886d1c66 0x3d142e684611d9e 0xe0c1658d01113e 0x3e5c205840f0726)) (q (w 0xec6204d79824e 0x173479381631d9e 0x20ac58f8e33068e 0x234c46b8a8720ce) (w 0x49c7cb8d79119e 0x59401c8e7c9883 0x26a26bccf1102be 0x5e40b98f591bda)))) (q (q (q (w 0x1eac1d3818882e7 0x8ac6e18c8e9bdb 0x323e2bd84608457 0x140c01c80191c21) (w 0x3d160af81650a12 0x3d8616582cd1cd5 0x150e3b881130a85 0x3d961e9879b2205)) (q (w 0x3dc60b4816d18f9 0x22e27bacce313b5 0x9d412489270586 0x249e03d8ba08493) (w 0x32825d0c5551b41 0x462a0fec1fd103a 0x111a7bbc8090ef2 0x49b2223c69706ee))) (q (q (w 0x4b7a7bcd0cb05d6 0xa46234f7b8a92 0x1cd47508652988f 0xe3c1948323041e) (w 0x118c23f87289d43 0x12c617d84b088ff 0x3812394c59319d5 0x3e1e3c190a90fba)) (q (w 0x1f7a5e8c69f17a1 0x17cc71e47df8a6a 0x3e2640d8fe29c7b 0x1022679c69919e5) (w 0x1ffc4904f8b871e 0x11ec2b84f8d8ee6 0x9de13b85d68ae3 0x11022ebc5e31da9))))) (q (q (q (q (w 0x3c40974ed59fb2 0x475a097c2fb01ba 0x22a416b4fa181ba 0x1ece23387b285af) (w 0x199a454c3d71d31 0x3b6a74cc6691df6 0x27b48224edb8af6 0x27b61098bab14f2)) (q (w 0x1452696cd2d1f31 0x120430c4efb8b62 0x1e6c56387108903 0x2b1e35186890d9e) (w 0x3e9616a81dd0821 0x14da2a1c5b10a85 0x2f4a7d3c7770a92 0x1efa5e9c54b027a))) (q (q (w 0xbec7ee4fab8afe 0x35c07388309f5f 0x19ec16086fa9f63 0x14d47f84fb78d02) (w 0x23ac74c4fbf860e 0x3f164058d3c9f87 0x35ba7e3c7331835 0x3f5e3a08fc98bee)) (q (w 0x10927ecc5e31f4d 0x26063fc84291302 0x144a7eec077034d 0x2dca7f2c7630b62) (w 0x3f9e2c5857b0b9a 0x3bea7f7c54f1e45 0x5f482c4efb8aa2 0x1a543a887ad0f5e)))) (q (q (q (w 0x5f64068fb50dc6 0x36c234ac7330a4d 0x20361838de7009e 0x39ea7afc10d1ebd) (w 0x17273dc62323a6 0x140018215110e 0x18f6404863c800b 0x221e2718d2d1501)) (q (w 0xc9c39a873b1695 0x2a3c91d4b4b99fa 0xe6c6fd4cfd9756 0xaa41e68fe69a5b) (w 0x1044205860b0c12 0x2ee445b836e9bf7 0x2ee62c38a6a916f 0x14762a7851d12d9))) (q (q (w 0x154c3b18ed51b75 0x160c2ca8b7292db 0x48da1c4c389073a 0x18c5f14dbba492) (w 0x3b562c5860a97c7 0x9d4148829d217d 0x192e3258518853b 0x2b25dec0331779)) (q (w 0x804056c0b50956 0x315465f81628957 0xe3c6014fb5824e 0x338491180f69807) (w 0xc8439a8d969fcf 0x25344a48c791316 0x49224a6c6a31f26 0x32448fd4ff5a196)))))) (q (q (q (q (q (w 0x15a42568d2e9923 0x1e042768ee50a7a 0x19ec2598536895b 0x12cc29c45698f02) (w 0x12ac2344539895e 0x32da255c5bb0b52 0x457a33dc781089e 0x1aac3e14cb7893a)) (q (w 0x499c16c5009873a 0x217441888a5024a 0x104420582a9113a 0x6a41e281aea01f) (w 0x6be2ed902e8353 0xa521e2c7612481 0x16a428b42958a9a 0x407e21e909ea023))) (q (q (w 0x361a77dc1071df5 0x24c2810c7350e76 0x32ca813c93b23aa 0x40be17d81d301c2) (w 0x3d459f84a30fc5 0x7406c803f157a 0x32cc7ed8595119e 0x308466d840b1806)) (q (w 0xf4c817879b05f6 0x15542d540d9872a 0x3ec007813901eb 0x20ec0bc410b8216) (w 0x42c07a813303e6 0xa463340f58aaa 0x3bec7ac81790a2e 0x194a085c1ff0b62)))) (q (q (q (w 0x20e04186850922 0x124623184670b85 0x3b9a2d5c5cf1d71 0x1c345a346859eb6) (w 0x45745f9470da04a 0x3edc41186fb00f6 0x2fce25987750fda 0x15dc2c78b510a2d)) (q (w 0xf4c8d04b5189f6 0x2b1c6e491669807 0xf2c7d987bc98cf 0xb24215842906fa) (w 0x319e3cd86a318ce 0x3f6a6e4c69d0535 0x3bee6648eb98e6a 0x392a7adc6d52019))) (q (q (w 0xb0c13d4fb3969e 0x14e40db861ca067 0x3b043d08c308a73 0x40de47488eb112e) (w 0x211a7e1cfc31a01 0x355c45c503d8a9a 0x40e2124c5330492 0x39947725041829e)) (q (w 0x411e00481169ccb 0x31ae461895318d5 0x42927e9c6971fa5 0x3f627f1cfe30e86) (w 0x19be3a98ffd0cde 0x319a7ecc81f1155 0xa7c819504d83f2 0xa7e1b5872f0e5a))))) (q (q (q (q (w 0x311a819c2e70459 0x88c32886550912 0x2b962e78ae4988f 0x1a8c829c6891d0d) (w 0x161c2718edea0ab 0x161c6278602a0af 0x20463a08810989f 0x1f8c4ce8c6b132d)) (q (w 0x3d8c3a1879298d7 0x20746cf50598eea 0x2f3e3bc8bce9b3f 0x3a62836c2752559) (w 0x2f5455e9037a06e 0x25064a08a70a0e3 0x41ce5ab82e319c5 0x41d62e781271281))) (q (q (w 0x41ee40f854915a1 0x30c29d856d0eb9 0x31c3ae40bf817e 0x145c28c856b095a) (w 0x1e043b684ed017e 0xd6430540bf8c4e 0x31e017851a8187 0x12b6279901d08ad)) (q (w 0x145e0a787850a81 0x129428cca9f1505 0x784620456b8952 0x151427685368adb) (w 0x29b45b947818eee 0x2a7e5908fa49507 0x1b3c5ea8abd1539 0x1d6c1a68540953b)))) (q (q (q (w 0x2a8e55191ee869b 0x200a590c043226d 0x1df473748038bc6 0x99a620c6e90be6) (w 0x453a737c2692066 0x2dca7d2c6270d22 0x114c7dc501d9152 0xc3c0a483569f73)) (q (w 0x2d9c38750338f0a 0x2d9e34f8cc08e1f 0x2b565a7868915a9 0x3f32555c1111555) (w 0x3ee27f4cfe92516 0x348234fb9829a 0x16a62d488b2a08f 0x2c2459cebb0845))) (q (q (w 0x338c0d64ebb810e 0x3b820d6c2e105da 0x20042dc42e18f5a 0x41a41618c3c85db) (w 0x3b1a2dcc7a70fee 0x13b42a28f9f1fd2 0x3fe60a68ff8a0d3 0x3262738c79b1ce1)) (q (w 0x31e40778c339866 0x42364988b111276 0x14c629685310ff9 0x3a3e53c8a8f1d1d) (w 0x10fa84dc2c30df5 0x2702016c02d0916 0x10fe4f789d9020a 0x131c22588db11fd))))))))) (q (q (q (q (q (q (q (q (w 0x954021849705aa 0x2d3c3348ad51efe 0x1e6c31186cf0d12 0x1c6c364444b8d46) (w 0x2b4a245c67d04ca 0xa4c15c46c9827a 0x1c6e13082b986d6 0x27cc4e280e113b9)) (q (w 0x23fe0ed907691b7 0x19944f9cc1315b1 0xcfc1824ad5986e 0xc7400e80b706c2) (w 0x112428188f50f7e 0x199c2718a730b0e 0x2c442e7879b15b2 0x254c61b8995151e))) (q (q (w 0x27ca18ec99715aa 0xc6418249f38cc2 0x10c405b8361067e 0x190428188f50f7e) (w 0x138c53985870892 0x27cc56c8667063a 0x2c442e7879b15aa 0x30dc4ca8a8f14f2)) (q (w 0xc16311899712a6 0xc64218818f01e5 0x23d428087bf016e 0x29cc2c384490a06) (w 0x2b6433584e31b4e 0x30dc4ca8a8f1622 0x266c58f899712a6 0x161c75940b78c46)))) (q (q (q (w 0xc1405b8ad909c6 0x2a3c58885cf0f36 0x6421940b7932a 0x168422e859a81e7) (w 0x1e0c229824c831f 0x270c04289c4849b 0x26140778a5a860b 0xc76697864e8633)) (q (w 0x289c519898513b1 0xd862718d2c867f 0x3cea18ec76d0639 0x347c4cd8409252e) (w 0x247c48b8c8b11b2 0xc345d4459b8f36 0xaa42388b728b43 0x397c208840b0f86))) (q (q (w 0xd7c1464641850a 0x11344489286851b 0x82e1058ef486bf 0xeda0e8c0e103a1) (w 0x206c59c43b78d86 0x1d443d7819e889b 0x5ce56c8172833f 0x25a2030c13900c1)) (q (w 0x1412327c1f30aaa 0x209c1a3466ba18e 0x2d72413c4e3024e 0x1d7c48748918ebe) (w 0x20164028b86921f 0x3d02348c6911945 0xa3c23e49f38ef2 0x11f60288f1e851f))))) (q (q (q (q (w 0x3f8a14ac7770529 0x1dc45c04a5b900e 0x2d762f291c895ab 0x129a1f2c3e51789) (w 0x7c480144a7875e 0x191e40a86469703 0x2e3a115c1150455 0xf846f64b878286)) (q (w 0x2f162a78fe4971f 0x15aa28ec8150a39 0x1ffc324456b8be6 0x328e19d8f868c93) (w 0x15a26d3c111203d 0xae414f4569889e 0x14662f98518853f 0xd7a18cc39b0631))) (q (q (w 0x122423f435f8086 0x37b63ba8e0488ff 0x6b24b6c10d12d9 0x11bc85a41ad8402) (w 0x5ce0aa81729c0b 0x351a394c0e30e51 0x3d8489047838f06 0x33f435090289a8f)) (q (w 0x2a3c21684ff23da 0x452c0d444ff871e 0xbcc1314c499892 0x3bd601084349d67) (w 0x34b278fc2fb1a59 0xd6c5924f61a042 0x2c961c98f0a86b7 0x4a420bec5eb02f9)))) (q (q (q (w 0x189c3b7925d0442 0x3f8e0428a329f0f 0x33d26e8c2751ba1 0x400e34f8fe5903a) (w 0x265c0ab8c370a49 0x173c3678c311dce 0x58c0919294a03f 0xf7c1a9502182ca)) (q (w 0x40a63cd8c1a87bf 0x2b2a83bc1092179 0x153c31e4acb8736 0x25e44b650a18b62) (w 0x2ddc02f8dc9144e 0x1d943c8874f0e9a 0x27bc2aa87970d0e 0x3ecc2218bd292f3))) (q (q (w 0x28a414a869d145a 0x28cc40f8a1500be 0x15544238a2f102a 0x27bc3b29079146a) (w 0x184a5e9c81b1462 0x1a243c98a2d0442 0x28c45138bd30d0e 0x1d944238a2f1036)) (q (w 0x44da5e9c55513de 0x10c55e91a923de 0x3ecc4c182cd05a6 0x28b472d894f158e) (w 0x43408585611c02 0x211c51786cf17a6 0x28c440f8a150aaa 0x2054519879b1036)))))) (q (q (q (q (q (w 0x27bc3b29079146a 0x44bc8f7410d92f2 0x401a2b0c1d307a6 0x198c675494f81fe) (w 0x25e64e0818d0b26 0x49c7cc8cb70a49 0x14942e6835e97a7 0x211a1afc1271f32)) (q (w 0x140c0748cb796fa 0x28bc1af89171622 0x55428f855709c6 0x28cc515858709f6) (w 0xa146e3435f810a 0x27bc0408a1503c2 0x39c06b80e90cc6 0x2c44547850301a2))) (q (q (w 0x138c48f891711b2 0xd7c2c382ad02aa 0x28cc0938343068a 0xcfa040ca2b010a) (w 0x17c51a8a151f02 0x171c2e78237007a 0x2047cc85250cc2 0x28ac04284e309f6)) (q (w 0x49c1a1834506be 0x27bc0e78f548103 0xe944ec8d2d12f2 0xa160428a3309c6) (w 0x110c3308681145d 0x1d444f7838f110e 0x20243b987f719ea 0xf451a85eb0d0e)))) (q (q (q (w 0xf2c0428a3307a6 0x34fc4ec435f845e 0xdf421482db19c6 0xa1451a80cf03f2) (w 0x2041af8a15103e 0x138c1a183450796 0x49c0aa80851466 0x1a245f68a308103)) (q (w 0x2bbc7128a2f145a 0x3e621afc4fb103e 0x25e6330865f1b22 0x166c68f8e752325) (w 0x17541e98127122e 0x35322cdcaa70ba6 0x43fc354859101ce 0x166c7cc804322be))) (q (q (w 0x25e45178ca91462 0x2a9c1a385d50ba6 0x28d41af8a1507a6 0x138c02f86872122) (w 0x1cd409380851466 0x2df44f783030602 0x2b8a040c08105f6 0x1952181c5e50902)) (q (w 0x48b413d435fa212 0x1ad2240c759061a 0x41bc3098353047a 0x71a2cdc221060e) (w 0x38d20e3c5f103ce 0x3adc5b84ae39012 0x230c4cc8aa297db 0x2a8e1e9895912aa))))) (q (q (q (q (w 0x5da675c20724b5 0x1a7c7f64d3f827a 0x77416a8c629b23 0x6142d285749b8f) (w 0x9a45f58c7a8aeb 0x2fae40e90cc8b4b 0x8b23c1c2450f05 0x36c475990cb053a)) (q (w 0x17fc389429d85e6 0x115402885fa8e27 0x355c25780910586 0x11240958d288123) (w 0x1eb42f887f68257 0xb410e81a888ab 0x1d846248f690ca2 0x5542ab45f18c4e))) (q (q (w 0x31260f780608bf7 0x41fa694c7411da5 0xc1c5fb4db18e8a 0xdf41078f5697ef) (w 0x37263518333066a 0x17242308e231da9 0x10d271ad1b50b9a 0x22546d744359836)) (q (w 0x36be0f08e58912b 0x22745b988e31d05 0x3b6c71148e388da 0x173c5534e758d46) (w 0xe0c1808fda9d07 0x2c7c7a18e349d67 0x462433888d70462 0x8c60f08127059a)))) (q (q (q (w 0xd0a3dcc1270f71 0x32765438a85193a 0x230c32e899d23dd 0x138c4bc8347104e) (w 0x1c924bcc3d3024e 0x1d145f64725895e 0x26242708fac97db 0x15dc0d387bb0156)) (q (w 0xb421d86a12036 0xf1432885f1085a 0x7b473282230b02 0x1a7485587770f6a) (w 0xb631387610a92 0x13ca055cfb11139 0x13ce2338a5b08ae 0x3bc252dc7612219))) (q (q (w 0x79c0bc4eb78d3e 0x37b42998f0e9da7 0x1efa6f6c7dd0676 0x1d1c240428d851a) (w 0xe54320860a8903 0x11c43dd46418b1e 0x216a238c58b0c06 0x76c3204ed587a2)) (q (w 0x9ac024824e8c83 0x119c1704edb84c6 0x3d0e07d8fba85c3 0x10a26decdbd0a69) (w 0x109640e84251b96 0x27ba6e5c53513dd 0x7c44a4f558766 0x3704824832e9eaf))))))) (q (q (q (q (q (q (w 0x16245204fad8ee2 0x1d143a68c7c9fdb 0x338c0d69264a00f 0x25ce4b989ee835b) (w 0x37f281dc3072075 0x4952177c5c705de 0x10a421282e319c6 0xb8e40e81f116ae)) (q (w 0x37343b2816918f9 0x207456b80d124aa 0x3dc20b4c1fd0ef2 0x1de440e8dcd0eca) (w 0x47e417c8d2c9b9b 0xfa41778a73023a 0x37344f78c0d146a 0x24245e48a85131a))) (q (q (w 0x7f44ec81690a06 0x28c440e84e30ef2 0x2edc0428a330b0e 0x33820b4cad715b6) (w 0x18cc19f41fda0e6 0x154c4f782fb010a 0x2edc56b8a31103a 0x140a177ca312006)) (q (w 0x12e4594829f05c6 0xdf43df8c4f1312 0x173c3cd81f116ae 0xbbc3b98787146a) (w 0x161c518881d09c6 0x2b6c5db80851466 0x5a4501429f95ae 0x1a7c3cb4169853e)))) (q (q (q (w 0x28c4171c81d053f 0x1ddc801416982d2 0xfac21242ef8aae 0x45b217cc81d1c16) (w 0xbe451843e98cca 0x17b417042f993de 0x161c7888e7c884b 0x2b6e2c385028c67)) (q (w 0x41aa5abc0e92175 0x49c8ad839915ca 0x230c2c382fb1f36 0x3a455a891318f2) (w 0x10ac1be8d0a95cb 0x161c074881d05e6 0x1d8c513875f1466 0x373683a8a2899c3))) (q (q (w 0x7465658cbf03a1 0x28d41e587771b99 0x1a7c75484290f1e 0x2fac501881d05e6) (w 0x10a617c8a3119c2 0xee45148c3b13b1 0x4324215877706fa 0x3b0265fc81d05e6)) (q (w 0x32fc5194dcd9c3e 0x33845f58a030852 0x5a44e08a3105f2 0x28a409382848853) (w 0x4b7c51a881d0a92 0xbec4e08a271456 0x28d42a78eb697d7 0x10a45f587631456))))) (q (q (q (q (w 0x2fae0b482f91462 0x2fac51a880f1405 0x7f44ec480f9462 0x2142718a331a5a) (w 0x153c2a48a271452 0x28c496f82fb103a 0x7f62148a2b05f2 0x111c3978c870e4d)) (q (w 0x361c35082f30d3e 0x4b7c2a48a2909c6 0x27641e48a270f36 0x32846d68c891466) (w 0x7f450187791032 0x10a440787dd1456 0xbe418a8a31103a 0x7e45e78cba83fb))) (q (q (w 0x280c3bc90cd0e8e 0x207434f839b1f36 0xaf412742f981c2 0x98c21180490793) (w 0xc8c107837d17a2 0x224450182fb064a 0x207417c8a332232 0xbe6070869f05e6)) (q (w 0x280c3bb8d7f1451 0x10a634f91191ace 0x1d046068fc91469 0x1ddc7bd878f1456) (w 0x31e44c78d7f1452 0x22d443584291466 0x1c9a223c81d0d3e 0x1f0435086371dc6)))) (q (q (q (w 0x1424630822f0e66 0x289c517829d0b26 0x1d0c3a387630f06 0xe6c2238a03219a) (w 0x2f244c784291466 0x22d463c8bd510d6 0x73c31582f9115a 0x1a7c3cb82f3062a)) (q (w 0x31a214ec0e1103a 0x28cc795882f0d66 0x1d2c17d84471596 0x3e444558a030e92) (w 0x1e5c0e7829d145a 0x276214ec81d0d3e 0x7f40b4829d03d6 0xbe66ad86e0853b))) (q (q (w 0x340a214c5cf20ad 0xe641c382b30082 0x3cdc06e80f1030e 0x32f43cd85ab20c2) (w 0x161c27185cf0852 0x5a414e89c0888f 0x3cdc3998186853b 0x1a7c5c446378b9e)) (q (w 0x108c1e586370aee 0x1ace40e83b305e6 0xec4089853f2005 0x32e41be8b848a7f) (w 0x27642c781870796 0x1acc519879b0a7e 0x173c40e81cf024e 0x280a29fc54f1456)))))) (q (q (q (q (q (w 0x20743b2853f219a 0x14fc0fc85568a7f 0xb8e28f89c105c6 0x1d941718ea91469) (w 0x5a40fe829d13de 0x32d469e82ee83fb 0x20743b28a2916ee 0x5a414e89ef03fa)) (q (w 0x15d214eca3103fb 0x4a429342e38bbe 0x14fe75a8d7885df 0x15d63b88e911231) (w 0x39a45788e17065d 0x8f43eb43b38766 0x27bc67491468d67 0x12402383508dc3))) (q (q (w 0xf946718d748e4f 0x1cbe8dc8b7287cb 0x248a3e0cea313dd 0x163c4ed480f9166) (w 0x202c37d48198b0e 0x12d46c548b3903a 0x1bee13a8ef30df6 0x24667c58c231e2d)) (q (w 0x3e1a491c81719e9 0x12043c14b858d1e 0x1206313868f167a 0x9222b3cd610acd) (w 0x296c78785671bda 0x1a3c3138761048a 0x12062408a5a8493 0x1ef259ec54d2155)))) (q (q (q (w 0x3a43cd832917fe 0x28545138a35071e 0x10ee21d8468979f 0x2f4652282971045) (w 0x1a845f5c7351e2d 0x31e44c686510646 0x19ac4898bc9041e 0xe3c07484e30a0a)) (q (w 0x308e0428a448cd7 0x9225ffcbff1e2d 0x120650182498902 0x426c29987ef0f2d) (w 0x19f481c84af1ac2 0x1d0c3a387d7127a 0x12be12286970eea 0x1d6449e85330acd))) (q (q (w 0x44143f783530faf 0x431485582450eea 0x1f5c1a847ef8d2e 0x42ac122877506a6) (w 0x210c8c447d78d2e 0x12cc1228b6a9087 0x1f5c1618d572136 0x28a25b5c4af0fde)) (q (w 0x321e4118c69852e 0xcc428782910759 0x155c4118c87014e 0xae49578330814f) (w 0xb0c6ab893d0eb2 0x1a5c25787d70fde 0x274469189b88523 0xc6492688ca875b))))) (q (q (q (q (w 0x1a40d589bb075a 0x6fc66b800f004a 0xf2c271814b028a 0xae43ac9039023a) (w 0x42ac30886150fae 0x205451989ef071e 0x289c34b84af218a 0x1a5c25790ab0a9e)) (q (w 0x1a8c3cd89188357 0xf2c0d58a4b149e 0x205451982c90fae 0x27bc34b84af218a) (w 0xa4450a81ab945a 0x1dd454982b9014e 0x118c85590c5048a 0x24f43ac87512136))) (q (q (w 0x1fbc3eb82c31aae 0x2dac34b8481095e 0x1d6481c82451fea 0x1f5c1618d57127a) (w 0x4ec34b84af0fde 0x355c49e87592072 0x1f5c34b87ef0586 0x236c42140a7895e)) (q (w 0x2f4414b89a1138a 0x69c50a81ab1046 0x9403480231ac6 0x6dc66b926d2426) (w 0x2a4c15c8145037e 0xf2c86282450592 0x1f5c299813b023a 0x1dd434b84af2156)))) (q (q (q (w 0x6ac86592468357 0xfec0288697048a 0x2f0433e88b91532 0x91425787d7014e) (w 0x14634b84810eea 0x3a053c24121e1 0x24fa0d5cbe9184e 0xed46718241171a)) (q (w 0x208c1788be30356 0x202c57741ab8d2e 0x1460288a02837f 0xa465dd83bf24bd) (w 0x146214bcebf04d9 0x2a52161c6ef089e 0x227a1d6c79d0b92 0x2fac19143b58726))) (q (q (w 0x2f2463c898d0903 0x2772257c38f1226 0x38d228cc9db010a 0x16f47634611906a) (w 0x29cc020816e8c2b 0x1062e78c13212e 0x5be3eb8f792491 0x1e0e3a187470f05)) (q (w 0x4294371875122d5 0x15243a18d608dc7 0x1445018da11952 0x152465147d79456) (w 0x14451587d71b42 0x1e0c3cb47d79406 0x1443498a0318ea 0x1fbe6348a328f07)))))))) (q (q (q (q (q (q (q (w 0x42aa45ccba71f39 0x42a42ab8d610e86 0x280c3eb85fd0d26 0x232e0288783100e) (w 0x93438f90cb001d 0x1f5c02886931ec6 0x93650190330f06 0x2cf40a18927170d)) (q (w 0x1f5c02886930eea 0x1d642b347d79406 0x460a2b3ca030e8e 0x159c50187751a42) (w 0x13ec46545678fae 0x41043ac824c8faf 0x1f5c5018245049b 0x1d8c0b745678ace))) (q (q (w 0x201c3498a272152 0x280c12280510f06 0x159c5018245049a 0x5be63f89da80a3) (w 0x9168258b4314e1 0x2b42126d18715c9 0x27f45e94567903e 0x15fc5438a8510d6)) (q (w 0x1ec445688b50b22 0x138c09380e91502 0x1e0e0428a33071e 0x1f5e3ba86931fc9) (w 0x232e0428ab51465 0x20da46dc765108d 0x3e1c92e90230052 0x1a3c313877519ea)))) (q (q (q (w 0xd262e48348906f 0x246612082db04c5 0x113e22785f50f01 0x1a8c53c8a8f1aa1) (w 0x13b42a285128f03 0x44c76b49278ec6 0x370c968493d93de 0x27f63b281131042)) (q (w 0xf1421b901b1f59 0x29c63b286270ca2 0x29c25082dd06e9 0x864410819f0482) (w 0x1a5c3ba89fd0226 0x326c39443758ec6 0x1ca60428a3313ae 0x456c1a283db0645))) (q (q (w 0xbec09388c1116a 0x227c71a900e87b7 0x233c190841104fe 0x2a1c5d5886b163e) (w 0x3540f088bb1182 0x1efa4fec38f01ca 0x1a5444f8f1720b6 0x9fc2e68a8f150a)) (q (w 0x20b453f886710ca 0xec02181631f6a 0xf344fe83452236 0x49c1c78bfd07a2) (w 0x39406a82fb03c2 0xc540ca865b1466 0x10e50a805102aa 0x55418a81951465))))) (q (q (q (q (w 0x27f60478e508d2b 0x1a54549c38f1f35 0x10c7d188671756 0x10e50a8051024e) (w 0x228c71a8fbd05b1 0x24ec42d889f1bf6 0x102c1e683d110da 0x2454028886b11ae)) (q (w 0x1440938fa303c2 0x55428f8d148d2b 0x227c1e882309147 0x4b42118c1e11c6a) (w 0x44c41083330eb2 0x8c44f24a998eca 0xe541c188a31532 0x426446d869506fa))) (q (q (w 0x49c7d1886d1276 0xdd44f2469580a2 0xa0c51f89b517ea 0xe4c785891505a6) (w 0x2c4446b88cb0d2a 0x3e8c433886b10f2 0x78402881270a3e 0x42645184283a132)) (q (w 0x162c45b883486eb 0x2a3c58f87c31c6a 0x1ee400a8a87150a 0x20b446788d111ae) (w 0xdd416986ab0822 0x144093865b0726 0xf34759469583c2 0x15b471880a890f3)))) (q (q (q (w 0x21b40b1916f1e4e 0x24bc542893b1186 0x49c0f088790462 0xf4453b86b09147) (w 0x58c793916f1146 0x24bc461886d150a 0x78443c82311276 0x1a54028865b024e)) (q (w 0x27bc84c82831462 0x10c4f7828b1466 0x10e51a8697142a 0x3846bf886b07b5) (w 0x8c62008ae519ce 0x73c0ea8f752455 0xab61568ca48507 0x28cc57282830461))) (q (q (w 0x1d0c3b189ef25a2 0x6fc448880b206a 0x1a5c51a80430802 0x33944dc404380a2) (w 0x8c409a833e8463 0x2b6440587b50632 0x6fc3a192d10ec6 0x27bc17d880b15a2)) (q (w 0x8c60288697206a 0x2e12141cf591589 0x1e2434b8627188e 0x1a5616a8ae087b7) (w 0xdbc280801f0081 0x26245428abd1652 0x2e944a7401f9306 0x185458987368083)))))) (q (q (q (q (q (w 0x18562fb8e6486df 0x2af433e86cd23dd 0x327c60b8983045e 0x10544e047378f36) (w 0x1cba20ac7750d2e 0x161c00f472f86e2 0x7e2e7870309c6 0x1c048cc8af5212d)) (q (w 0x1eec4d882370e12 0x28d43cd801f1836 0x10542c380510462 0xa744488a331452) (w 0x27047f08a2a8463 0x142118c2310d2e 0x32a44e647019e3e 0x1a5c3ba87651132))) (q (q (w 0x27145d08a4a8f13 0x2e847a789e49133 0x3c746fa48a38aaa 0x3ffc47c88d1132a) (w 0x1e6c1c784e305f6 0x2ffc62a48b787a6 0x1e6c45b862f0c5a 0x265459f462d871e)) (q (w 0x23149018fff0baa 0x189c4ad88fb0e6e 0x18b44e4862f8d16 0xe3c0be8a350f36) (w 0x228c4df89cd007a 0x1a5c3ba865b0e02 0x1443c489ef05f6 0x8c444c841509c6)))) (q (q (q (w 0x18b43178a5082fb 0x196c17d838f007a 0x138c02886970eea 0x295484c8a350f36) (w 0x1a2e56e88da8c5f 0x291450d862f13de 0x5f6118841502fa 0x20243a187371469)) (q (w 0x1a5c3ba8797108e 0x18be1c7805105f6 0x179c380c5b50c79 0x196c4048add07da) (w 0x28d4316803c87db 0x105432d83ed0bcf 0x26b21f6c9ef00a2 0x2bcc16a80d119d6))) (q (q (w 0x202451a83d31eca 0x1a5c4e2829b0aaa 0x179a316c38f00a2 0xfb44dc829b1012) (w 0x196c3518f2d0c5a 0x5f451584150d2e 0xfb64f7805105f6 0x179e4dc8d2b13c1)) (q (w 0x17c2316c0d121e5 0x1cdc2bb8789a4c6 0x18b444cc9c90c4e 0x8c427d86970eea) (w 0xe3c02882fb0f6a 0x3bc2f380d1146a 0x2262316c41513de 0x1a5c3ba862d0aaa))))) (q (q (q (q (w 0xbec3da823109f6 0x34451a838f00a2 0x10544f780ef0bce 0x3bc1e98af281df) (w 0xe3c02886ff146a 0x8742c040ef93de 0x7b42f585f11c1a 0x1ed427d8d0b0aee)) (q (w 0x1a5c4f7838f082a 0x189c96887750ec2 0x16d43c445f19012 0x26142f385f101a2) (w 0x202414d89c909ee 0x27bc17d83ed01de 0x105427d869700a2 0x28ac37f87b50462))) (q (q (w 0x8c450a868b02fa 0xc145608a4481df 0x3bc519875f010a 0xa0a077c41509f6) (w 0x3444ec817d83ce 0xbec1c789851a16 0x27bc0288a150b0e 0x211c3af8a3311b6)) (q (w 0xa0e07784150462 0x342c69884ff1459 0x34d21f6c587071e 0x3e2c30183d10b9a) (w 0x1c241f688d11262 0xf43ce86a30e16 0x161c3df8e5f0f86 0xf1451643ed871e)))) (q (q (q (w 0x14041078639085a 0x31e45948321007a 0xdd41f6898f1312 0xbec1c78f31146a) (w 0x138c02885870d2e 0xc244b843ed882a 0x3c10f833504d6 0x7bc7e880610266)) (q (w 0x31744d4406180da 0x2ad406880610f8a 0x26244c68b29163e 0x345c3e140618b0e) (w 0x42641ba83db00c2 0x1ed427d8f31146a 0x1d9420a858700a2 0xa0c1f689ef19ea))) (q (q (w 0x18634b877501de 0x79c5378b7f2531 0xdf41ca843f1c02 0xfb44f7876500c2) (w 0x8c450a80ef0f6a 0x4ba030c283176e 0x405c64a8325007e 0xbec1e988c318f2)) (q (w 0x2145db8282807f 0x18620a80611466 0x2ad2097c38b12fd 0xe3c58892bf22ee) (w 0x138c7f98f31132a 0x155c46d42838b0e 0x3bc20a84fb0bfa 0xfb44f7437580c2))))))) (q (q (q (q (w 0x271411889bf06ea 0x13ec0308305139e 0x2da2030c0ef082a 0x3be229814d048e) (w 0x18434b82951381 0x1f9c45e90168463 0x14dc29e85c7023a 0xfc4ce430587a6)) (q (w 0xdd631e8a34807f 0x325408e822f16d1 0x24b45e343eda02e 0xbdc0bc81cf03f6) (w 0xb24107821b005e 0x3c03590cb04ce 0x14dc29d8795026e 0x429478a92d10fda))) (q (q (w 0xbec2008775146a 0x1e5c3af874500a2 0x40f43a1914f0a9a 0x19e483644f78d2e) (w 0x30d22f3cd5720a2 0x3c748f787050946 0x233c4ce8f170812 0x22ec54388c3151e)) (q (w 0x19f41178c95187e 0x1e6c2c8857f0bce 0x208c519838f0c5e 0x10043ba865b1f6e) (w 0x1d0c6ce89ef05f6 0x1f7434b87970ebe 0x14ea251c05107a6 0x73c2e38c2917e2)))) (q (q (q (w 0x1e6c6108c3f13be 0x28cc117838f130a 0xbec3ba8f630cfa 0x40f43af87450e86) (w 0x13dc1e9854d0d2e 0xfc3f345f180a2 0x3c09b8ee50b8e 0x19e413190cb041e)) (q (w 0x17c4366871f060a 0x13dc1e984a31036 0x1d0c3a2914f0ad2 0x27042a6903d0f2e) (w 0x1443ba823113de 0x18428f84150d2e 0x15346cf8a14807f 0x8c601f80611382))) (q (q (w 0x34e4182c5e71f6d 0xa543ba90590462 0x15a401f8d9d0f2e 0x40f43a1854d0e8a) (w 0x8c603086971382 0x8c401f8bb51435 0x28aa01fc0611382 0x8c401f8415a0f6)) (w 0x3f80c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1918659562391637983241),(3,220453289377796),(15,943348697942427512466863464503),(22,190087290032217032717753021638552471784044778459447381),(30,57180443811905),(31,1892376),(32,73752518749803148347678867),(33,1040400789665407001),(40,1892406),(41,126457663250599),(47,57180443811892),(61,127006949040225),(64,11437994683450540875801),(65,70126146921143557438939268),(66,16979255381),(72,42207978933217037973738369961749438624),(73,1842034374364053553),(75,549707644132965457773498335366),(81,9335097463419545747637),(83,1148545463832068271),(84,81073589989720068),(85,25691813696313194063241222),(86,7637744768020833730696),(91,7768700182563646550120300613918744),(93,12544200348019135275027),(94,9335137996365948010660),(95,571997517233665424539738333316),(97,29319845686869884097708052),(98,4685968444562810036279),(99,73752592523266994365309061),(100,1148557009576755388),(101,15237582613718174720022),(102,116010960257179),(103,140752589430972),(105,2515249074903823188994761794166790),(108,38388006751547119590703133),(111,84628386433217747979804692),(118,124807321936022),(119,1044962122042892423),(121,1459212463857246217),(122,15101239449),(123,140750441906333),(133,73752777004220176993034388),(134,15100747828),(141,954862087519248519),(148,1787976884513071108),(149,257522661627167870578587910151),(150,255041944849045820856086970372),(151,2576145827663652890331965334962229),(154,1153061705292685465),(159,42540427933790804778689802671530410144),(179,279807698323500492044639010848),(180,12953264240),(183,7822234720708013490204),(185,720660062951604240),(190,118757793144980),(193,869299193365373083),(195,38387896215219308503482400),(196,9224227824150620029075),(199,12839492374438441811996),(200,11806335077677747380245),(202,76473081297118850762317849),(207,1148555909259911340),(210,27203967239144241109311494),(212,5111711971772587458231506138464396),(213,23478202587312348894766368118408067362687892562065),(214,544751954929953648937278734472),(215,9076811514592278274198),(223,140204108996801),(224,16980123744),(225,7010614031154278482062),(227,9408825870374407446678),(229,42207877481547381159018757182532493448),(232,37780887443024900887027720),(242,31133160660864922755940356),(254,16174817392),(260,13245334264205454065726),(261,77379554463065167384551569),(267,9445872513898264248477),(274,99517413433477),(275,1031429330310701213),(277,1044961021927006341),(283,141294224203861),(285,3800421137435417001991),(290,314474552489441271389002047513),(292,15504023735),(293,8560329705975069728903),(294,37782510923167361879416857),(297,117110941851801),(298,314474553079800153585719427120),(310,122113314269304000203890720),(313,4648863265240792809516),(315,3542202753600629358668),(321,314474552489409757186928074780),(322,5192928275964061653601015667507222),(325,140204712984757),(326,63140865403074276630440289066939695132),(327,1207024624592855044),(328,139100368904326),(330,127557778710681),(331,6490685544094246522600269032103968),(332,1148549861945647287),(333,140753059455129),(334,1581168),(335,17181843672),(342,3763419539254957645828),(344,1216014784571498502),(346,628947897750361596845895303334),(348,12819341489),(353,9445881510652360188111),(363,15089724909611687182352),(368,77380661402831324217852123),(369,1126023616599310493),(370,73752924596187164574785619),(374,1148557009375371469),(375,119998505561556615178936324),(380,2576143351783574328584661903982636),(385,9445746394417134674080),(386,42207978933217038010654378307134013620),(393,340323245631276408314010312469946798882996),(395,140753864818742),(396,68725181423645),(398,71335183677961896652873934),(399,1866130252360779871084523250941964),(405,111225344864161882049978405),(406,31435871731111196889497625),(407,103366241058964),(412,849282180840613479260470698078),(415,1135023664799326258),(416,10330469431197724491796),(420,1540284404982276118),(421,9076811516241478590614),(422,74357129229051205103542439),(424,104465886920854),(428,1589788262325731348),(429,7748727257969816233773376708730962),(430,1153060605781270673),(431,604184865318402917431044767892),(432,4612077878327770497053),(435,155039394127890),(436,126035017979635242799349786),(438,1022593785491953435013056020567),(439,9335025397028340605062),(440,14020088513050473570349),(441,1022608598670229528097451335705),(442,1013430876934217854),(443,140753059111093),(444,13245334269153927553118),(448,1819489987679600669),(452,4612104896077780860957),(463,19345063877848428137775132),(464,37478951172067865758367772),(466,140202833617053),(469,139100905971886),(470,37782916796576830470152224),(473,631425893596726662731962687636),(474,15089999637986056552494),(475,9445872497405053116589),(482,127008962543780),(484,1035932929870848134),(493,636377351374798795739309441205),(494,67102393535080832726966414),(495,9076667379610442629286),(497,140200686117036),(498,7121267467951457673366),(500,6936898554770341732061924385153049),(501,12953575596),(502,51512290927688938728386912515430735925),(505,140200551833772),(506,17114325164),(511,4169401060404111065105),(514,314465182133603519358027694100),(515,702645111263600673),(522,127008022995040),(530,77380661402831324217827543),(531,1076464776828543126),(532,38388006895679902000087060),(538,7708117872316525064986577489928196),(541,1031444175261311109),(543,81917106159640),(547,38388006895679902000259104),(549,21104030014091578386176649453187465281),(550,1085494519159070936),(551,127008023158991),(554,1153061708849963198),(557,77380587498748243787415740),(560,224306412503116),(568,114860939934234693262360653),(571,77380587606836832525320352),(574,126458401448087),(575,628946386297930151885222052014),(576,940927521757171778295085572116),(578,594278926303732231058777817224),(579,1153060606586691772),(581,349852148866651581493498712239805612458120),(583,869294794445946934),(584,1135030266232430748),(589,13208337187768711651407),(591,93090977751907603291717638),(592,1148555360443424943),(595,1098984424098644141),(597,547233879785268492816664854664),(598,631423777459952433327488295118),(599,12581242467601325924372),(600,26296424243129542303227924),(612,831929559901757939104627564577),(614,77379554490089513927573649),(615,1085487370991141009),(616,77380144799411770892746909),(617,123709689569425),(618,72845344589573134576918664),(622,131956429430928),(623,1071984270166769830),(629,1540282755445891091),(633,9408924965513088131206),(636,1107991623890297013),(639,8458339278116590225033410459901973),(643,63140865368410444705342629295335899156),(650,990910679573102740),(651,999917328870719671),(652,1139528367697264668),(654,1139542662221308052),(656,108202919607636519708975187),(661,15237582613718174720038),(664,77078245444445487419154622),(666,106115557138606),(668,5192888661883874720889247201091775),(671,58492928527078490931552604244706271252),(673,1013428127954018461),(686,111225344855152483302383633),(687,762659319474357768217977626628),(688,314473646274561299195126587417),(691,127008694272193),(692,70126220951342823417462991),(693,9445881502405955821775),(694,309514329482496960372060397585),(695,140204713058511),(696,32946770778245046251143196),(697,1139548704904274066),(698,65289927318511757412171910),(704,73753035317191154599231637),(716,11437661439067005837365),(717,70126147101301837997187229),(718,122113314206227216806109216),(720,860288146155643045),(721,123709890928846),(722,70126220802707540757840008),(724,8080633258976881049740),(725,38388006895682650913603616),(726,140753864679577),(729,1261083213888143380),(730,123709890871453),(732,77380661434359821083853020),(738,348491018973000083529987739477332681302177),(747,1148557009174143191),(748,4649011904371877331020),(755,5152326322788259321895719901126836),(759,1108005919353659542),(765,1008925627905638425),(768,111225344864159682556985361),(775,16175112318),(776,7139717699650942798592492047482884),(777,9113736533434378395812),(778,1148544913069760644),(786,15100780697),(792,2023478),(793,6896328780780345285679327490506758),(794,9408979022452780179613),(795,38386973855493774584840214),(798,1148541614803320989),(800,7708187255893969360900892949749789),(802,107599010140684363212816420),(803,1139536614907355324),(804,140204712583349),(805,73753072152125359902728340),(807,123707340300424),(809,1062977070777794724),(812,3689546993467687747588),(817,85772108210197),(821,332154142371945088816699325495672108916761),(822,7261652348774667755357265938145318),(823,631425288949317887835567227095),(824,19647332212727234408218646),(829,8523409190731657134287),(831,17114734821),(833,17181761765),(834,314470019017617731374681423894),(840,127008962683013),(842,34155733495845923638968337),(856,1819489987813892140),(857,134702926586031),(858,103915996954781),(860,16576725046),(861,140204712845465),(862,1153056760107106388),(863,9445872513899338244253),(868,972895729965277320),(869,17181745368),(876,140744200028184),(880,954862087518232597),(881,1153061708514517182),(883,117108257251477),(885,9408979023553701093557),(886,9445881522749001294014),(890,1000293939306747561356342763552),(893,628946084324486453285314863249),(896,1148541614534803613),(897,38388006967742993730805780),(902,2576145827361974932342054689685536),(903,13245271212161739063376),(905,911158025127214133908488298544),(906,1153061709319823535),(907,1153027619962585248),(908,15237582629113283747895),(909,860291443818004616),(910,37782510954692559136620573),(912,9445872502353861918877),(914,5192920853160968408155732638793927),(915,104465886683271),(916,475416126771611206299850842134),(917,11806425167262682431505),(919,63140865403075486146672815893079564334),(920,100061396803607),(923,334876401347877416337574557083485059080242),(924,628940642424331268322118254734),(926,16980517080),(947,76473782494107423305220253),(957,7563570437072225681452),(960,126035128889807458127282244),(961,30830818516483575562805273),(971,17181769944),(977,1720444882952609847),(978,28412966809682178847457300),(980,633901773675297423283573186764),(984,4612100396326712680473),(985,1144052860663226554),(987,960734561463297070718536327172),(988,11843201538727830822919),(992,959372835784204340),(994,79172421296209),(995,1265547233580154912),(1001,38387195225417763256680495),(1003,132506654875829),(1005,11363577188362316300313),(1007,1098984424098611348),(1013,75566940623001156706558099),(1015,1040449173747597436),(1018,103669263303120226372460564),(1020,1153061708313116862),(1021,113260906021007),(1025,77078356133924276428005582),(1026,1148557007093506231),(1030,1148524020133961863),(1031,77380587377136758183821462),(1032,1148553161353208001),(1036,954848891298914397),(1040,1098977826558943380),(1042,73753035317191154129739940),(1043,26297272838396777641328665),(1044,216055242866692),(1045,3449113),(1046,19647258394216945212899336),(1047,139104396026068),(1048,222652312633348),(1049,18135842874288826065534996),(1050,224851335888900),(1051,1040457422434107573),(1052,815247201072816281),(1053,10268852361),(1054,1535796199658586172),(1055,11843318661460032880688),(1056,29319919505397767626555414),(1057,240180014953544966570481205268),(1059,16376455384),(1060,3318025),(1061,8194407945057408445782999397826580),(1064,135256306753761),(1065,3318031),(1066,3350799),(1067,3481873),(1068,3547409),(1069,213858904293420),(1070,216057927548972),(1071,2250741493063529701382),(1072,122113314269277611589206048),(1073,3318039),(1076,9445881522749001547966),(1077,3514649),(1078,3547417),(1079,77380587606848379209236637),(1080,3219739),(1084,4611978784842451255318),(1086,3514653),(1087,3547421),(1088,12987016787981905371153),(1089,6896328780477671077391603794493444),(1091,26297272838395678129823769),(1092,3252517),(1093,3350821),(1095,3252519),(1096,16980435137),(1097,15975452360722967076886),(1098,3320792278522472734724),(1099,216060075294796),(1101,220458121805900),(1102,222105241501740),(1103,224854020571180),(1104,222657145061452),(1108,1720444884026351671),(1109,17181884645),(1111,117110270566547),(1112,1715922041267961924),(1113,1157556509699743918),(1116,73752444949314405359919237),(1121,3547447),(1123,1032479775865302696979031826468),(1124,8191322747111268819079),(1125,1531277205459083284),(1126,103366375415941),(1132,3547457),(1134,3689691126247949647876),(1135,3252549),(1136,102266461061265),(1137,63140865368403492533226020150628941828),(1139,3219805),(1141,3252551),(1142,38387564029689350561570836),(1143,3318087),(1144,2576145825245948775514051426123793),(1145,1878068121400131634),(1146,1896082519909613618),(1147,9002984002601855197205),(1149,3252585),(1150,314470924531251189147431657478),(1151,4612235510914549817373),(1154,3318109),(1155,1139543212782469326),(1157,2793793),(1158,1445724207111176252),(1159,139104396042456),(1160,9297978754048064987190),(1162,19647258394216945212899348),(1164,1044962120096407716),(1165,8264843959344669401113),(1166,972861642219069576),(1168,633902378470275652120437309614),(1169,1139545961225789621),(1170,77380661434359819540275390),(1171,120960709206212),(1172,17249050720),(1173,39881687938962269401209586782362058898),(1177,1107989974220185750),(1179,11806479192864883712025),(1180,762589200042650530362150666244),(1182,959372834509135924),(1183,1044962118888358033),(1184,38388006882169101574660118),(1186,15385147564608570695757),(1187,3449189),(1188,3481957),(1189,1032495191625001777100105769061),(1190,37783101291044111051563044),(1191,9003002018649833971859),(1193,3449191),(1194,3481959),(1198,9445881522747256512685),(1199,34156213174254881670037540),(1200,1153061709319430239),(1201,633901773896676373164203933900),(1202,103366375415972),(1204,972878135564640392),(1205,3481969),(1206,8412674679793054326916),(1207,3023169),(1209,9408969986661927780404),(1210,118761551470739),(1211,140200014872726),(1212,2576168108771450962651477491245081),(1213,1098978926540259461),(1214,100616522317956),(1216,77380661425339424266764448),(1219,9445872502354197463197),(1224,7674683292164526555272),(1225,34156213156237184156049425),(1232,702640713217089569),(1233,76473819383094722090934476),(1234,96718234826099057001496593),(1245,810733705034899477),(1257,11474446833129337110590),(1269,69217718359799633061617718),(1270,126034501659974902866935813),(1272,633902378470293668717500416188),(1273,139102718009527),(1274,633901773896676373164203933905),(1275,7084410015749225414812),(1276,11363577191111229612061),(1277,122113314206227216940310560),(1278,62568405198181712555810952),(1279,15571017941),(1283,3689754181594427990053),(1288,8781650078267037679670),(1325,15369699511),(1327,34156250045217882449068076),(1328,79169199546393),(1334,12618036870511105556559),(1335,103366241001605),(1336,5111761501465298894220830824636580),(1337,1540282755446382614),(1338,1878069770868924493),(1340,3416421),(1341,279807698323500494243930701892),(1342,16980435008),(1343,28412966809682178847457288),(1344,11363577188362450542617),(1345,56826586148181901351099326660969087020),(1346,3383639),(1347,3383607),(1348,2547993),(1349,18740379584583234373206036),(1350,25691961310803128658108438),(1351,3416445),(1352,37782916796576829731733536),(1353,11363757335096324431892),(1354,37783433354953239219109920),(1355,37783433323428041827393568),(1357,10330568524683647590420),(1358,124826276857169123924820030),(1359,13023910258534990946321),(1360,26297272838392927807021076),(1361,13245334262553636167702),(1362,13023973324872827199510),(1363,38388006882169101775986713),(1364,232759023736076107085114449942),(1365,117108525670534),(1366,15200680120022714261529),(1367,1396149973036736534),(1368,140204713017564),(1369,1387141674538803220),(1371,140202162692249),(1372,6382978816356022435886),(1373,99516071190662),(1374,3383679),(1375,3137917),(1377,10268893316),(1379,38388006967746293205008432),(1380,309521886228302930912586989648),(1381,11363757328498918924313),(1382,11363568183911840456729),(1383,1153060609405583580),(1384,17181761752),(1385,972883632652992648),(1386,117110606307475),(1387,14563876948),(1388,14563311640),(1389,12544348973407935283220),(1390,14563409944),(1391,2892061),(1393,140203303641303),(1395,2531613),(1396,139103053717710),(1397,141295700901952),(1398,135255501242420),(1399,17181868263),(1400,1148557007965921461),(1401,2576175538828136249009048058765332),(1403,140204712763580),(1404,1139543212446908631),(1405,1153056760108163285),(1406,117110270763141),(1407,3449141),(1408,1855536379099480096),(1409,1445708813008764960),(1410,7969682573058013659200),(1411,16980386007),(1412,314463067251302467504370524185),(1413,12581242467603137863709),(1414,140200014823574),(1415,140200014921878),(1416,3416405),(1417,1139529467276009619),(1418,128105990357056),(1419,29319845709414273399390228),(1420,29319919527919614859722784),(1421,1860056472475123774),(1422,1589840494832894014),(1423,3514721),(1424,2619698896935045136423),(1425,1031424932129742981),(1426,11806479192864682352657),(1427,139104731537624),(1428,3449173),(1429,1866192158128120523177374324523020),(1430,25692699239112873404039188),(1431,123709488251030),(1432,115465033918161135642271766),(1433,1720444885033402430),(1434,29319845686888028522807328),(1435,945851479941213921694813511790),(1436,140752992379096),(1437,31243166039176475030250282190918651588369883275286),(1438,1099005866857128089),(1439,14093884498192558989367),(1440,127008022601863),(1442,38386973832963681350451225),(1443,38387453479834795660148768),(1444,38387896273750158727315488),(1445,37782326446705681499455508),(1446,69823731201487537983512728),(1447,108505778346419773397311553),(1448,4949442797771027083831316274978868),(1449,707149264204234888),(1450,12953534641),(1451,4612122914324513988633),(1452,134155989688446),(1453,11363577185613537116185),(1454,123709488275639),(1455,9408965508355497320620),(1456,117108257234996),(1457,84122639433780),(1458,14130714927699797540944),(1459,140753663353045),(1460,70126220933327874010955926),(1462,38385793097219529056239648),(1463,13208364209916567248966),(1464,1103503968993730758),(1465,3320765255823988736044),(1466,140753864761559),(1467,140753864687702),(1468,118209782366343),(1469,140753864687799),(1470,2007092),(1471,1098981675319402643),(1472,106113140949127),(1473,1855536379099578400),(1476,1139538263839088821),(1477,9445872513898734166197),(1478,70126110063690805182513317),(1479,1139516821147631763),(1480,990910129817165977),(1481,1148522370866495638),(1482,2007124),(1483,1085491219885859020),(1484,9408979020254293754028),(1485,9445872513898734067869),(1486,77380587606836832189685934),(1487,14093884491596093440062),(1489,11363649242107862032389),(1491,121510330744989),(1492,105015844151461),(1493,3416373),(1494,1153060607593439420),(1495,9445872508949925167261),(1496,9445602264933125587089),(1497,2793781),(1500,9372080965826292457557),(1501,139100368904339),(1502,990910679572848773),(1503,7748456756011550802067),(1505,9335151479123860496532),(1506,1013427028241186973),(1508,3514709),(1509,17114833128),(1510,9297843613625530097688),(1511,628937620109525488630088630297),(1514,3383655),(1515,139102516584605),(1516,16980386005),(1517,1139532215585702045),(1518,15384967400829514850324),(1519,140204108873921),(1520,12544348967910376710169),(1522,140753999134825),(1523,73752518749803148616515732),(1524,66498779238544706290983045),(1526,74357977846845786507894990),(1527,26296350433634148407255060),(1529,349852148744962075631745831228220643131489),(1530,703187724824897537175839735820),(1531,968374537346662550),(1532,1711436585125814331),(1533,135255501217945),(1534,215421214167891416914290016281),(1536,37783433305389451108917273),(1537,314474553079777614144219832368),(1538,14967038078),(1539,3121509),(1540,1391681012522254396),(1541,117107988676660),(1542,14020097521897922011165),(1543,106389641590200916993515552),(1544,1445688469291941908),(1546,3121463),(1548,11437553318590417354790),(1549,14020088513050473963612),(1550,9445881489759759761553),(1551,16980517095),(1553,1139533865389129813),(1554,4612235510912603635741),(1557,15237582630763826569278),(1558,19647258416744840497987604),(1559,1400688211777126460),(1560,14093884496544566927454),(1561,841892317581220102634742194196),(1563,3449175),(1564,1724930340168548422),(1565,29319661129369800717606937),(1566,9445881522749001547998),(1567,38387896201690914952200230),(1568,1148557009375387855),(1569,5111771407403501709985383521550468),(1570,130307698565256),(1571,76171329727821077555200133),(1572,84122572824711),(1573,6490650874821122007319212233850909),(1574,1531305793096949828),(1575,37783433305411993446514748),(1576,37783433305410893599178784),(1577,141304357945456),(1578,1387141674270367780),(1579,3689754181594427990020),(1580,100617461989524),(1581,68007870329103000978653317),(1583,139102919516317),(1584,12544348966810663755796),(1585,11806488200064608370720),(1586,96725429056282854917668884),(1587,633883636688441236072824627301),(1588,1139537713680515224),(1589,314473646274736963220564008998),(1590,1396149973036736550),(1591,8191210138977971609742),(1592,139100905914525),(1593,139103053660317),(1595,76473450466229846103761109),(1596,3547445),(1597,127006076666023),(1598,9076897063191639670932),(1599,99516339626118),(1600,8744801651408284024998),(1601,1724931989905834064),(1602,106115624304785),(1604,140753998979285),(1605,3514711),(1606,7969700589106596290696),(1607,15053106167432971141196),(1608,9076667379610174193814),(1609,38388006895679902000398401),(1610,11437553318590417379366),(1611,255044968012293734397450125334),(1612,12544222866021097578525),(1613,864776896871931929),(1614,15237402456538739040278),(1615,1711437685778513980),(1619,4169428086951154196545),(1620,134156593717473),(1621,1153056760108196056),(1622,9482135417276229935189),(1623,16980418686),(1624,134155519844545),(1625,19647332235247982129446932),(1626,123709488111797),(1627,15503917108),(1628,37783433305411993916112928),(1629,9445840978806006530200),(1630,38386973855493775927328800),(1632,140753059373269),(1633,15385327710792890245221),(1634,968374535333134468),(1635,1148517422460141725),(1636,37783433354935644885319712),(1637,128098943803457),(1638,28412966863738020437475350),(1639,28412966809694825110355993),(1640,6641530511650326749316),(1641,14020088513050473668653),(1642,1441249191900184608),(1644,119860458823823),(1645,38388006873149807557795872),(1646,1148555359906676919),(1647,1098981675453816996),(1649,106115557081245),(1654,140753059356825),(1655,1873612350461542432),(1656,125350030385157),(1657,140753999110373),(1658,140753999036597),(1659,3121493),(1660,40546159957512829663711936759556907028),(1661,114860497212360430753120276),(1662,15385147558008749203492),(1663,34155954870289456265691158),(1664,217707194990636),(1666,1819487788119474205),(1667,10330415389651463372805),(1668,218254266122244),(1669,4612100396326377136148),(1670,1062977070778040516),(1671,125358352932996),(1672,227807264501402406704774324244),(1673,1112516666678870180),(1675,131956697178221),(1676,38388006841633956350369812),(1677,1711436584052219964),(1678,1711498158918287452),(1679,15385147574503235821645),(1682,9076653868811292082326),(1683,1098981675319574661),(1684,138000857333908),(1686,4612068869479248314397),(1687,1031444175731146949),(1689,108203030288100962167349295),(1690,37783101318059662709833774),(1691,12987016787980898795549),(1693,58035006949893827085934615),(1694,17181630677),(1695,972895727750684808),(1696,17248559230),(1697,633901773527669425848832401617),(1698,279807093712985204193264795680),(1699,277325772619590373231521382449),(1700,37783433354950489835978772),(1701,15200680126069894455316),(1702,4612172457770383466516),(1703,114854631251345926030852133),(1705,217709342736460),(1706,37480131907821365579317276),(1708,14020606485282543321180),(1709,38387490413869084560539692),(1710,140202431127709),(1711,945889557857517472536567668761),(1713,1098977826827509908),(1714,11363577184513824161817),(1715,139104731668712),(1716,15200689127221835259936),(1717,108203030288100962368938063),(1718,123323420617480157859676189),(1719,140204511576257),(1720,213856219611140),(1721,14093884491596093415511),(1723,12987070831177568067609),(1724,6896712542192339286123809593303060),(1725,38388006967746293205008422),(1726,4132331908230449299472),(1727,84628017354219986402648089),(1728,27808430166941764950343700),(1729,123708011634845),(1730,1108020213608800409),(1732,83569393541149),(1733,62870636653085369849487502),(1734,15385147558008749203476),(1735,1873533183275270176),(1736,134156593668311),(1737,1842001386330562566),(1738,77379554476576516559077533),(1739,14020088513050473963580),(1740,972865490711134341),(1741,135255501349080),(1742,15504023768),(1743,132506655064257),(1745,124825465155388385798840342),(1746,140750441848848),(1747,69218862224589580804358277),(1748,1107986125592977431),(1749,1148552060969165016),(1751,106390084249001693230407705),(1752,116010624778388),(1753,103366240837765),(1754,1044935730676490404),(1755,1035945576267300947),(1756,9076843046387410083975),(1757,12282331268),(1758,636364051456599914313235439752),(1759,1535796200598241372),(1760,124807187701924),(1761,124806717800596),(1762,77380661420849018577494191),(1763,96718751551107551914565649),(1764,4949356131387888663211541839781980),(1765,106115557081140),(1766,314466089934835922396606816260),(1767,14020088513048594620445),(1768,1135012671898640540),(1769,12618036868861837647879),(1770,9445746397715736297553),(1771,1108016912255041711),(1772,140751985369269),(1773,1107986125795221654),(1774,8681151112015502413105515372740637),(1775,1139538264443338925),(1776,13208364209916567396390),(1777,7748766888976957276835357435682910),(1778,38387195238940657437827097),(1779,1148524020133961878),(1780,38388006850642804537008153),(1781,6494006103054195196039),(1783,9445872500154973225117),(1784,954848893111279751),(1785,104465887043719),(1787,126035128867289459990429732),(1788,139101174472878),(1790,77380661402831873436532908),(1791,9298194926832661831741),(1792,138548934615101),(1793,1080995317645107374),(1794,37480131907821365780660252),(1795,140200014921881),(1796,140200014946457),(1799,104465887043734),(1800,3136320334185749331972),(1801,16175079577),(1802,27808430103891370167156756),(1804,77380587620358628872519861),(1805,9076766473646993752159),(1806,9445881522749001416894),(1807,1787959290313760772),(1808,869298093987987519),(1809,1837530776884428881),(1810,140752858022069),(1811,118209647976595),(1812,116561924366473),(1813,3173083187703512612868),(1814,38388006895683750760792096),(1815,4685909893919564873760),(1816,1396163717401862163),(1817,1396149973036507155),(1818,123323420671532149682921504),(1819,12987079838376621940768),(1820,633902378470248625024578281678),(1821,314466089898014508338383159316),(1822,140202699579596),(1823,140204712845505),(1824,1148552060969165015),(1825,73752592536779443454517405),(1826,8486430124843791212694),(1827,8117540287063797440645),(1828,140202833797303),(1829,13208440776058035019846),(1830,102770058275970783923052564),(1831,14094708658021262041135),(1833,10330559516384881221654),(1834,12987016787981436035104),(1835,111225861386506744800010320),(1836,12987070831176964505632),(1837,14020097521898996146236),(1838,940910600596194861120471334972),(1840,1711436584052023325),(1841,9408965508355497582782),(1842,1040453574210543748),(1843,1720444884831576111),(1844,9408979022453853921468),(1845,4132476041012858945552),(1846,1098981675453816980),(1847,70126110122239798958686340),(1848,38388006895683748143300637),(1849,8265145769249046364316),(1850,123324453689200277686329425),(1851,115465402853036562720612384),(1852,1004420927289540672),(1853,886461786031288140784654999584),(1854,841829755485587614731245502468),(1855,886471457437845056170932953120),(1856,1153061709319692471),(1857,38388006895679900658098201),(1858,1135029716073300092),(1859,13134568226422474448964),(1860,37783433305411991298613273),(1861,881516070503235683983752314957),(1862,115465402853049207104331808),(1863,126035128867289459990233148),(1865,972895727079120967),(1866,14610325754071686414352),(1867,114852565098902885035974693),(1868,886463599641382996314285588558),(1869,5111771402567281864138860839272596),(1870,130857387728993),(1871,9408979022454189686972),(1872,7708078290577981584557795260669972),(1874,2535581006341135292622127065735221),(1875,37783433336941040001228877),(1876,17114759409),(1877,314473646274736963223181254703),(1878,73752887684684622807072900),(1879,1040455223477985427),(1880,37783433354946639397535773),(1884,37176867309135595300978710),(1885,7674638256168252833927),(1886,1616826354777866278),(1887,1824027674583752780),(1888,1783495277937418316),(1889,9076820523440733208726),(1890,1004420928631717972),(1891,120960709206164),(1892,8560081975005315989638),(1893,29319919527907518755242016),(1894,140202162446514),(1895,12987070831176427241489),(1896,12987070831177568362525),(1897,972863841443676296),(1898,14351859657960319279148),(1900,38385793119740276307787798),(1901,8560325178182897877156),(1902,4612194975767178092576),(1903,29319919527918515347783700),(1904,633902378359595187678180262094),(1907,38387896273767753061204000),(1908,66498484090639526938181777),(1909,7674638264415596716172),(1910,1148557009711145135),(1911,959366238379032733),(1912,1148552061573202136),(1914,1459221259950268453),(1915,16174760113),(1916,130307430326404),(1917,309517653216830649460676886550),(1918,14093884491595690663998),(1919,16175079448),(1920,11437445232199360462895),(1921,13023815693936053395461),(1922,421967249968925371922678417641454482661380),(1923,707145415577936006),(1924,9799082121),(1926,1107989974220161199),(1928,12544240884268098854917),(1929,37782510923150869070585881),(1932,131407076188294),(1933,37783433354953239218593817),(1936,38388006967746293205024828),(1937,140204108947672),(1938,972894631594852500),(1940,77380661420845722727334094),(1943,15680241429891131244592),(1945,13208422760010325221414),(1946,3837386685925652897799),(1947,29319919527919614859411478),(1948,74356907723996135383269511),(1949,314474552415622775944287592494),(1950,1148557009173881015),(1951,7969808679346279424133),(1952,139104731463873),(1953,7969952812676297179283),(1954,6896712539471997906047565113270292),(1955,34156139369260889183625233),(1956,609136020532996765652402487430),(1957,74357424381469331744276614),(1958,1035946675980648595),(1960,118757524643975),(1961,2400525),(1962,139101174472756),(1963,3320792278522472734741),(1965,2576175538829833489089161882615852),(1966,309514329740872988338164072470),(1967,959370086871089305),(1968,4612172453921891459101),(1969,1071984270166999137),(1970,314474553079768606944965091376),(1971,1837521980522930254),(1972,129757876101316),(1973,6457112614906776092808),(1974,14020097521897586565149),(1975,9076770979996407218326),(1977,139102651064513),(1979,140204511600823),(1981,16175079639),(1982,8265136760400524206236),(1983,314473646385435442613838397520),(1984,1153061707239137437),(1985,140204712902846),(1986,1148555358832697534),(1988,1099010815733539032),(1990,9408979020254427988142),(1991,1031423832416821381),(1992,17181745335),(1993,13134590746619634556964),(1994,29319919527921814218211350),(1995,4612122917624860639254),(1996,12617964804669589348377),(1997,1387141674270367764),(1998,9003002018649834406021),(1999,990910679573217413),(2000,1787975784867209222),(2001,10330613566177009647636),(2002,127008962699399),(2003,1013431976379171014),(2004,12544222866020157857817),(2005,14020088513048997437500),(2006,70126147123832480853303460),(2007,37781330218940160975044630),(2008,1824004580007124998),(2009,38388006967746293205090369),(2011,628947897750361596845895565510),(2012,1040450275608510599),(2013,972883632652992660),(2014,131947905556497),(2015,869295345544577172),(2016,1153061708514320574),(2017,59485184133954048623355364925325557804),(2018,140202162692289),(2019,14020088508101866258515),(2021,9076770979996205965462),(2022,122060220833942),(2023,36875853429412795251048468),(2024,84122707067025),(2025,140753864810712),(2026,11843246591219194896409),(2027,140204175974593),(2028,135255299989697),(2029,19647332235249081641074710),(2030,56825896815999337094086801),(2031,127558450086081),(2032,127558449897625),(2033,8322211925),(2035,17181450397),(2036,999917329071644804),(2037,93091900179186579986096153),(2038,9298113844446847803421),(2039,140204108947669),(2040,103366241173652),(2043,12987016787982039588881),(2044,9076798001593970188423),(2045,869298093988085920),(2046,1130525566757953671),(2048,11806208975238779346969),(2050,752184710319382660),(2051,950360138837049492),(2052,14020088508101261893661),(2053,17114833112),(2054,37782363340203724858834988),(2056,73752555643291296035217556),(2057,123705326977156),(2058,11437553318590417354774),(2059,11437553318590417379350),(2060,93696436884977388666396697),(2061,1135039063399170237),(2062,7748194938613697393195800460640300),(2063,21103969166862767283573406774688161813),(2064,123622995615113317506555912),(2066,38387453493361538668937248),(2067,13023838211936405069853),(2068,14020097521898996146268),(2069,11806353092076257116189),(2070,972895727280881800),(2071,19647332235249081842376729),(2072,1107986124788383891),(2074,140203303379125),(2075,4259929638372566421661998378183848577152434252),(2077,959367338091905177),(2079,127557644509337),(2081,1031424932129833108),(2082,11363649242107861958661),(2083,810733705035423879),(2085,96718677692073663508422681),(2086,633893309312483261971052683365),(2087,15237433991081509568534),(2088,1144046262788145329),(2089,13134590746619634556996),(2090,13134644792563942072388),(2092,1071984270166917217),(2094,38386715538020300621275180),(2095,75564985024914070546292893),(2097,1842018980395655174),(2098,15385147560759206117436),(2099,15237433991081979469849),(2100,122060556394709),(2103,125906699346101),(2104,562167573940008090638130521646518516695116),(2106,38388006895679900456771609),(2107,972877036053012613),(2108,140204108947609),(2109,127008694264001),(2110,12282355862),(2111,1098994319703179412),(2112,15975452360722967052326),(2113,125358017388679),(2114,140751918243993),(2115,4686022490505305563183),(2116,11474446838077608960055),(2117,1148553161286230248),(2118,13023838211936069525533),(2119,140204108947671),(2120,140204109005025),(2121,115457101809203891151839319),(2122,1044952223686361241),(2123,14093884498193632993367),(2124,17114734823),(2125,1144046262788145343),(2126,869298093988085913),(2127,59243416400319521383055493),(2128,140202833780893),(2133,134155989614775),(2134,131957302001805),(2136,9261364524271848161428),(2137,9445746396616225054880),(2140,103366241173637),(2146,140753864818871),(2148,16980558065),(2149,127555161342085),(2150,140753864892599),(2151,134156593668279),(2154,1396149423549374502),(2155,84122438541444),(2163,7969961813278951940243),(2164,140204713033950),(2166,17114587340),(2167,84122774061188),(2170,13577312602188096593959),(2173,314473646385412920766806753312),(2174,1720444884026613847),(2176,38386900045993434027507756),(2181,1585320401457225760),(2187,1080983215097413656),(2188,16980517047),(2189,3763342978061292322820),(2190,33551565517748463147728900),(2191,191870819483724),(2193,8892375562212759486488),(2196,210469454010749894714980565017),(2200,51177001973772328859204177714946842630),(2203,2140065532221906542598),(2207,16576921702),(2212,954848886466486293),(2213,8744747577974843482260),(2214,864795044384989340),(2215,1044962122311327879),(2216,1783478785128718412),(2217,100617327837351),(2220,1022421581635739802),(2222,117661570228361),(2223,3763541157889266212870),(2225,972865490711109768),(2226,14093884498193834369086),(2227,38388006967746293205024816),(2230,103367843486942513972305945),(2234,7969961814378463568008),(2239,1315079681447600149),(2240,1842007985816510510),(2243,4612122914324849532953),(2244,11806353092076257017881),(2246,135802303979684),(2248,38387453493357689371549721),(2250,38388006967746290789048373),(2251,14094172729670303096935),(2254,314473646385412919117069566022),(2259,14093884496543895789647),(2260,1720444884026400827),(2261,6896247072203837765527830072967172),(2262,14020088513050138288205),(2263,34155733477832074415423532),(2264,12617996332616766644249),(2265,16510656728),(2268,1711436585125765173),(2269,279803768650400363507559546924),(2270,14093884498193834369118),(2271,11806479219254303899693),(2274,3763397025106856566790),(2275,1441256888481579040),(2277,1819524072808636460),(2285,1012738319093439253095324467204),(2290,14020088513049668362285),(2293,7748506940007999354957400151801950),(2294,14020088505352482988085),(2295,14093884496544365289527),(2298,13134824936549372452965),(2299,11363649248705133256724),(2302,13577312604388730724423),(2304,7305658333200229924999),(2305,1783494178157273166),(2309,1711436585126035507),(2310,631424986976067851716553605270),(2311,9445881521098123124919),(2314,7969714099905478312068),(2315,106113677393944),(2316,12752183431),(2323,1148524020670898357),(2330,1153045212618539196),(2331,12282331286),(2332,6457081081462845964424),(2334,10268778512),(2338,1819489987679658030),(2339,100615448477828),(2340,12282159236),(2343,7121298999746992775313),(2345,85767611654165),(2347,88520954478620),(2348,88520953921552),(2357,106115154198660),(2358,12819292332),(2359,127004801384580),(2360,767611684168092490135570333702),(2362,9445872513898734067886),(2363,6678405983748827086872),(2365,9445872482560639369389),(2366,11363649248705133297709),(2368,9371648620262064889941),(2373,83023128215684),(2374,1153045212618506412),(2377,100615448576132),(2378,1842018978516606982),(2379,14093884496544566591535),(2383,11363685274753373192237),(2385,8560325178182092259462),(2387,1013415480079679516),(2388,123705863905344),(2395,1013428675696337044),(2402,633902378470293668717298966711),(2403,5111761501465224958596606862622853),(2405,135252212596911),(2406,93997672215712058747043860),(2414,132506722246872),(2415,16175079640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e42030cc231471 0x350c30f42318eca 0x15d44f744a38b5e 0x30749138bb089ef) (w 0x161c00f90288aeb 0x13be2779010803f 0x31522f8c8250789 0x3cfc90a462d841e)) (q (w 0x231a317c1ef1ea2 0x161c3518a8f1a9e 0x19e63ff85b88c73 0x722345caa5181d) (w 0x3f72384c08d07fa 0x6043848cc70d6a 0x38c6a4418181fa 0xe546f447098b26))) (q (q (w 0x1c7e1e986368e17 0x27623c4c3731ad1 0x137a3cacd171e36 0x2ef483f482588a6) (w 0x1c7a44cce47022a 0x187238fc12703c2 0x228e1018d9509a6 0x3b046a986d52049)) (q (w 0x27bc3b28ca8916f 0x32dc01f81550aae 0x1a3c31385f0917b 0x1a0c40a83da8be3) (w 0xfc0aa8557117a 0x27bc41b8cb713de 0x22f670d8c3e8d07 0x1cec39990890685)))) (q (q (q (w 0x1a5c67a48c587a6 0x208410f893e918f 0x389c5a08c7f001e 0x23e62a48a2a91b7) (w 0x22c460d492d996e 0xfa458c591085e 0x24fe4968cb70bf6 0x29cc48f88c30101)) (q (w 0x47945b9495b824e 0x17542e98bf9252e 0x29d44ce879b07a6 0x22ec4618a35151e) (w 0x345c34b80812122 0x256c4f787651462 0x1d946548051007e 0x256e5148a1513de))) (q (q (w 0x256c5198815118d 0x24fc51689ef0eea 0x28d2341c92d0d06 0x1441e583d30dc6) (w 0x1a0e3418a268dc7 0x17ce37785f31879 0x32dc341854f1455 0x1a04048867c8d07)) (q (w 0x454080926e8cfb 0x14d46e087df056a 0xe2481445359232 0x2bba1c4c79b1b2e) (w 0x1d943418a2b103e 0x417c210468393de 0x129c463c1eb07d6 0x129e8a787510eb2))))) (q (q (q (q (w 0xb6c3ac8db90b49 0x1f7c7f8800f04f2 0x87c1d8811316fe 0x1f5c34b81bf0a6a) (w 0x26d229ac7750eca 0x91c41247d79f7a 0x2c6a3efc697001e 0x5945b488650b8e)) (q (w 0x114c1348057008e 0x453c2ab4825848e 0x3a496c11318fe 0x457441184531776) (w 0x1bc4865868104d2 0x208412082bb0de6 0x15f47ca42bb925a 0x6440af457d8b92))) (q (q (w 0xf6a0c8c8cf10ca 0x33d465b822114e2 0xf6e34b877513de 0x15145198e831451) (w 0x1a0c65b803f00a2 0x42648648a35144e 0xa7450a8a310eea 0x24fe60f8a30925b)) (q (w 0x29bc5bf80ef001d 0x61c1be8e010b8e 0x28d41e9879b19b6 0x28c434985572132) (w 0xfc0aa805103c2 0x161c2fe89ef0eca 0x32dc27d893f1466 0xa7450a8683125a)))) (q (q (q (w 0x55429a855681df 0x1a0c2fe8cb7007e 0x1b5469a453593de 0x2a5477383d707b2) (w 0x7542be858f0c6e 0x1e6c411853513b2 0x33d402187dd0b9e 0x1dd428f81270d2e)) (q (w 0x17f44f7803f00a2 0x1a0c07787b50dfe 0x36f41f08c84925b 0xbc40fa80570b4a) (w 0x48c4d484b902ba 0x2c7c31988810c16 0x26244c6886d1652 0x1eec2e880e3131e))) (q (q (w 0x28b43ca8a2703aa 0x14440c89d91a2e 0x208c3cd83db007e 0x1dd44f78cf50fba) (w 0x1bfc34185fd0d2e 0x28a21f0c7b501de 0x129c00744b98a8a 0xec45bf853514de)) (q (w 0x1d943ee83e11046 0x24b425c86830bfa 0x1dd44f78cf5196e 0x3bc37f87b50d2e) (w 0x1fb40a68b6887c3 0x3c3ef824708a6 0x1dd467a8a6f16fe 0x17f40aa85570d2e)))))) (q (q (q (q (q (w 0x27bc3b283e1146a 0x32dc49684b9007e 0x23648e344a78d06 0x29c0cf898f0a62) (w 0x1ad41dd87c30de2 0x7842c384a706fa 0x155c50a8d17144e 0x1a0c2fe803f02aa)) (q (w 0x1a5c65b892d0972 0x3bc37f87b507b6 0x1d941f08a35037e 0x2ca47a240a793de) (w 0x262426084bb10da 0x38c3e18a91131e 0x276468b8a271c02 0x29c64d8819142a))) (q (q (w 0xf6c1f08a35037e 0x1bfc4f78765007e 0x12e434180ef0f6a 0x220a053ccb7125a) (w 0x289a0cfc0d701ce 0xa2c4f743bb8972 0x40721edc0a71466 0x3bf416982cd0e0e)) (q (w 0x38dc72a860b18c6 0x24c446881e107a6 0x248c50a43e1932a 0x1dd41ed8a3507c2) (w 0x1a0c4f7803f00a2 0xf6e0538a3301de 0x38ec2178dcd1189 0xaec33185090a06)))) (q (q (q (w 0x1d940aa8f630d9a 0x33d407786ff0bfa 0xf4c34181e10eea 0x28d40288891142a) (w 0xfc78889ef0516 0x28cc34b83db1622 0x140a15dccb7014e 0x387c46d88c50cc6)) (q (w 0x181a1f0c1551d82 0x83c6e144a7963a 0x10bc58b864301a2 0x14c631084c10d4a) (w 0x14d60688bc30cc5 0x387c4ec83811fb5 0x3b0475f88db0dae 0x140c71d873b07c2))) (q (q (w 0xaec3ac85310a6a 0xf4c78883ff1352 0x285451a8a2d03c2 0x29e4448828b106e) (w 0x55402883db1622 0x1a0c4f78765007e 0x13ec519869701de 0x214514428b814e)) (q (w 0x29c1c0ca330577 0x10c341428b8516 0xfc65b828b0776 0xf6c38f8a7c87b7) (w 0x14414583bb1466 0x29c3418cb7007e 0xf6e8c88a148517 0x7845a2892f181d))))) (q (q (q (q (w 0x173c1ed8a150196 0x118c82843db824e 0x86441286c707c3 0x1d646e087d90a6a) (w 0x29bc8a787df0ea2 0xf4c1df8bbb0522 0x155c50a89d903c2 0x1d9401f815500a2)) (q (w 0x1f742bb86ff0bfa 0xeec2c4889101de 0x12e4051828b0d06 0x28e4f78cb70d2e) (w 0x2eec53786cd0fbd 0x155c4ec80a3077e 0x55425c83bb0b12 0x1a0c2fe8cb7007e))) (q (q (w 0x22441ed89ef0516 0x3bc341803f00a2 0x1e9c38a92748147 0x28cc0518a350ffe) (w 0x27bc053828b0aee 0x2bdc5ed85188147 0xf2c894837d071a 0xfc3ba8f830b72)) (q (w 0x1d7c02880a305f6 0x1d7c4f840a78ffe 0x181a077c7a70ffe 0x31c428c8589204e) (w 0x1bbc05385c701de 0xfc0f080a30de2 0xdf42fc80ee814f 0x21a487483cb2252)))) (q (q (q (w 0x1dd450c81e1014e 0xc540ca805105f6 0x1ffc01f81550146 0x2bdc5ed89d8814f) (w 0xf2c894837d071a 0x7842fb8f830b72 0x224405385f3142a 0x1d7c02882fb0eea)) (q (w 0xc540ca83bb0972 0x1ffc01f81550146 0xc54634428b946a 0x23e401f81550146) (w 0x3b0c7b1428b8516 0x11a45a686e50bea 0xe344ec8c5f175e 0x2a34659811d06fa))) (q (q (w 0x204c50a81e10dc6 0x1dd437f869303fa 0xeec07484b905f6 0xfc0aa8315032a) (w 0x152451580510146 0xb54898816483fb 0x23045b68bab10d6 0x2da41f6822f1176)) (q (w 0x47407488ed05f6 0xf4c5468123023e 0x41143898e7c8523 0x25ac36b8efd0fce) (w 0x471455e8bab1622 0x2db446788d111aa 0x1a8464082c918c6 0x179c7b187510fb2))))))) (q (q (q (q (q (q (w 0x1d7c18a865b145a 0xdf407488ed0fba 0x28c417d912906fe 0x7841e98a8d0246) (w 0x1ec01f80510146 0xb146378ec887b7 0x3a7415a90512136 0x11a42df83db0c4e)) (q (w 0xa4403d8b4d08a6 0x4744ec8c5f0d2e 0xf4c8948a8d071a 0xbec3ba8a1503c2) (w 0xc540ca83bb0972 0x1f7401f81550146 0xa2c0fe8a3100a2 0x1ee44885491456))) (q (q (w 0x32cc25d88a10de9 0xf4c71b8e550c12 0xbec4488a1503c2 0x6541dd80e900a2) (w 0x28c01f8155062a 0x28ac14581fd1462 0x7f603d85c70a92 0x318c09182a72389)) (q (w 0x7847d182918a56 0x1e8c1438891142a 0x31e455e8a811aca 0x7f449d892f11b2) (w 0x3a402882fb0cb6 0x55418a81950776 0x28ac14580a3007e 0x7f603d85c70a92)))) (q (q (q (w 0x28540f082910195 0x35943d182871122 0x2eac55e88d71502 0x196c433886510d6) (w 0x28c01f805105f6 0xc540ca83bb03fa 0xa2c051803f02aa 0x1ec2e385491456)) (q (w 0x2a41658d0080f7 0x59408f81231c3e 0x7847d18c6306fe 0x411414388911432) (w 0x21ac4678a811aca 0x22ec4608a871756 0x291c074805105f6 0x5540518315032a))) (q (q (w 0x3d9c29f41fd807e 0x1744588882b163e 0x2d1c46888d311ae 0x20d415382af18c6) (w 0x306471981232236 0x28640f083d3202e 0xbec32d90451122 0x654523805101d2)) (q (w 0xfc0aa80a3062a 0xe2c72791c48517 0x3064205837f18c6 0xa4617d81e107a6) (w 0xc543da807b0fdd 0x1ee01f81550146 0x3a153c38d205d 0x13b47ce82b59f72))))) (q (q (q (q (w 0x654514807b0ebe 0xfc0aa80a3062a 0xb162de807b1626 0xf6e03d875f1fa5) (w 0x289a1f6c37f1965 0xa9c4ec42c5858a 0xf6c3ff8a3507a6 0x14401f80a3058a)) (q (w 0x3672162c891142a 0x2344148451980f6 0xa2c4568bab157a 0xf4c54681fd0246) (w 0x1464162865b03c2 0x28d401f80a300a2 0x6544488a19014e 0x13ec0aa80a3062a))) (q (q (w 0x22da053c03f058a 0x10bc70f88351c46 0x48c08f8e2f19e2 0x171c3998718832b) (w 0x41147328b2d115a 0x7f617d80110426 0x388c45b8585162d 0x6540fe8e1f106a)) (q (w 0x47c71780e9145a 0x7841e98a8d0246 0xf6c3ff8a351462 0x1ec48780a300a2) (w 0x29c28c803f058a 0x24a41ed407b94fa 0x74c06c407b80f6 0x1e6c8449016814f)))) (q (q (q (w 0x7f65478e5a832b 0x3002145c29d1429 0x4c003887506ce 0x2fd40cc811f0246) (w 0x21ac43e816502be 0x2b2c1cd858f116a 0x28c070805105f6 0x28ca148c03f03aa)) (q (w 0xa4451942c580f6 0x82c23443db80f6 0x15240d7881f0606 0x285c51c8a371356) (w 0x9c41b29270835f 0x2234147819b02fe 0x387c414884f10e6 0x3ac43508f6919e2))) (q (q (w 0x142439984e5085a 0x74c0d785931a5a 0x47408f8123039e 0x196c0e8816102ca) (w 0x2a1c1cd80e10eea 0x2f2443e886b115a 0xf6c5198acb116a 0x14405182fb00f6)) (q (w 0x446c636419b807e 0x21cc0bf827106ca 0x48c0ac8e1f0332 0x22b4543839b01c2) (w 0xbec56588b510fa 0xd141568aae82b3 0x1394273801902b2 0x196c2c98d2d0a12)))))) (q (q (q (q (q (w 0x2f244568a8701c2 0x28c17d8acb116a 0x36aa0acc03f00a2 0x36451a8b2f0e8a) (w 0x285c1a081d3023a 0x28dc2a4869720f6 0x3840cd81591472 0x28cc56588b510d6)) (q (w 0x28c17d807b07b6 0x41a206cc03f00a2 0x1794276867b0b46 0x66e34b8daa82b3) (w 0x2ce440f80a71431 0x5645258e5b148e 0xbec5658c79131e 0x28c1cd803f00a2))) (q (q (w 0x29e06c87631f12 0x1d8c053819b1469 0x1ec5198a2b01b2 0x153c2a28a44814f) (w 0x2932053c0d9014e 0x29e053807b0522 0x66e2a28763108d 0x22e2053c0d9014e)) (q (w 0x13b42a28763089e 0x6be2b4830481b3 0x28520e8c3591cb1 0xb14051803f230e) (w 0x3ab407f82b48417 0x151406c84ed0ec6 0x3c05f804081ff 0x189c34785691f4a)))) (q (q (q (w 0x151427680d901fe 0x82c50b89d70ec6 0xc7424689268083 0x3c05f8d2f08d2) (w 0x151427686910ad2 0x289c7d2868f0c4e 0x36430a40bf8416 0x1441e98a3513b2)) (q (w 0x13cc4f240ff8a8a 0x278474d8a350d46 0x2406c8cdb0f86 0x2a3c7638ead0aee) (w 0x412c65988d101a2 0x1d8c2a284ed01fe 0x7841c780bf144e 0x14417d820b0082))) (q (q (w 0xb142fe807b007e 0x6ba020c0a3014e 0x41643a187451016 0x1a5c4238ad11b3e) (w 0x2fe05183150eea 0x3a42c38d171a95 0x60c0f581c881b3 0xf2c06c80ff93b6)) (q (w 0x2a1c461899d0fc6 0x60c0e640d98f36 0xe64680418393b6 0x4470f818316ae) (w 0xf5c2a084f5001e 0x31b408e83cb07b2 0x1a0411780d9068a 0x2d3425984b50de6))))) (q (q (q (q (w 0xc540aa914f060a 0x60e36685fd05f6 0x157c5ad8e970a11 0x219c5d58b11151e) (w 0x2224000803b02c2 0xe640748d01238a 0x3fc3cd858716ae 0xd141e583d907ae)) (q (w 0x2da406c811d0686 0x196c25984b50de6 0x2462000c6cd05f6 0x414413a803b971a) (w 0x19cc33a80011166 0xfc02887750306 0x66c16280a3062a 0x634b8a35017e))) (q (q (w 0x9d412082db0075 0x31e44c78d588077 0x83c51385871aca 0x39bc03782f104c6) (w 0x1e6c17d831502aa 0x105c20f809681b3 0x114c06c90cb05e2 0xec26f85330a5a)) (q (w 0x12348a54097862a 0x9ac15180250d8a 0x31b203ec21b00fa 0x231c54382e71c42) (w 0xcfc68b8d4b03d6 0x3a42c38b5706fa 0x3663ac875105f6 0x3c1e581471179)))) (q (q (q (w 0x231c173807d0842 0x3644ed8ce303d6 0x25c1178677048e 0xc5401d879b05f6) (w 0x1f63ab87590ea2 0x5841518ce30dc1 0x86c13580570046 0x338c3708f9a8047)) (q (w 0x456202bc31506fa 0xfac02b84210362 0x2eac435802318f6 0xd1400788bb1182) (w 0x17d42a0811d028e 0x8bc3ab82fb062a 0x6f425b4023848e 0x2d5420d84dd22b2))) (q (q (w 0x8c2a082f1082e 0x2d3436284df0bea 0x3d8c3ab807d08c6 0x17f40aa87750002) (w 0xc5434b803b017e 0x28d416280510146 0x603d819b007e 0x2bbc3a181831ec5)) (q (w 0xfc02887750002 0x2fc0cd82c50146 0xa72000c697146a 0x6fa000c0010dfe) (w 0x1082000c0011fae 0x7ac62183eb07c2 0x1e6c67c8c47043a 0x189c3b0807b146a)))))))) (q (q (q (q (q (q (q (w 0xdf437f8e9d0d1e 0xa7401f80e91a16 0x6fc51385870146 0x66c000876113b2) (w 0x605382c50082 0x3ebc2bb81cf0c31 0xbec1c783d30e6e 0x16d495386188047)) (q (w 0x19ec29d811d0046 0x206c3a187450bca 0x1443ba86931f12 0x8e4ec85490146) (w 0xe3c0748af31461 0x55c449404187a6 0x2bcc72e8cc9131e 0x10451d8a3f0d46))) (q (q (w 0x8c50a838f07a6 0x28cc01f80510f36 0x8e20a80a300f6 0x1061c79129144d) (w 0x28d440482c30e01 0x5644ec85490046 0x3a011ca2b0a92 0x3a02bc691129e)) (q (w 0x1524313824b1d5e 0x42044c7407d8d1e 0x1a8424587bd045e 0xf142f886510052) (w 0x1dd41c7807d0446 0x28c03d805105f6 0x1e6c2a48b390c4e 0x1d843478e41146a)))) (q (q (q (w 0x11342f2802c80fb 0x1e6c05183150a92 0x1d843478e41146a 0x16c402b402d942e) (w 0x92c03e89d7005a 0x189c3478a2b0a92 0x28cc20a80230ec2 0x28a4053807b0002)) (q (w 0xe3c1e98fda8003 0x159c6d58a15146a 0x28c17d87630a9e 0x14401f8001024e) (w 0x2a2404040238d2e 0x8c51380e91536 0x401f80510146 0x7ac0d589a88047))) (q (q (w 0x27643b18ff715de 0xc541268291144e 0x173c3ee86ff00f6 0xdcc4978e83142a) (w 0x14405180010086 0xb601f8a2b0d2e 0x28ac02187890aee 0xfc02886970046)) (q (w 0x46ea02bc62b0002 0x24bc885860906e2 0x41d41ec83d71306 0x10c3cd83730b9e) (w 0x1a3c0118a2b1f2e 0x409380a3145a 0x8e02b8051007e 0xec40f8ce3019d))))) (q (q (q (q (w 0xee34b80a3062a 0x40640ca8705185d 0x1e6c093838f1db2 0x1f68508a3480af) (w 0x1bec12084b507b9 0x2447db83cb17e6 0x41d445582f10cfa 0x276450a89a90fba)) (q (w 0x7840ef80431d3a 0x1443ba85fd03aa 0x428f807b007e 0x2463138697039e) (w 0x15c513807d13b1 0x285403ec78303a6 0x196c0488a2b1fb2 0x28c01f80510eea))) (q (q (w 0x24601186ff0002 0xfc028865b00f9 0x8e01180010146 0x207c57d803b067d) (w 0xbec3ba8023142a 0x1a5c028807b0146 0x260c81440238122 0x10c01683730aee)) (q (w 0x24451680231456 0x401f80510d2e 0x1ef2011c07b1466 0x2852016c399253e) (w 0x14414e803b9d06 0xb140118001007e 0x2bec3c18a2680f7 0x28ac50a86931036)))) (q (q (q (w 0x196c03d829d1462 0x28c01f80510eea 0x1ee51a80230002 0x12c402180e90d79) (w 0x1a4c403838f0dc6 0x1f7414e8a31142a 0x401182c500f6 0x1dd4028803f0146)) (q (w 0x1dcc57d8a268003 0x198401e40239012 0x22b45438783068a 0xbec1c78a81110e) (w 0xfe0428a33024e 0x1bfc14e8023142a 0x20243b98cf513de 0x8c7bb8a028047))) (q (q (w 0x214456e8a290e82 0x1dcc2fe8f7b25be 0x28a46538a148047 0x3e445718299145a) (w 0x2bec5138001145e 0x8c51887731012 0x49c1428a148047 0x289c2a48a29007e)) (q (w 0x8c50182fb15f6 0x33d44f7829b1382 0x20243cb88090ee6 0x28a401e8a268047) (w 0x20243b98e491912 0x289a01fc0230d0e 0x20243b98ccb1912 0x19bc3fc40438046)))))) (q (q (q (q (q (w 0x152440487730fee 0x77402040518bc6 0x276485088a31352 0x178c2a48809054e) (w 0x15ac29c404185f6 0x1ee2f188030bae 0x16b203ecb7d16ed 0x28cc02089c11b0a)) (q (w 0x1a7c3b9800100f6 0x1441e5803f1406 0x10c514854900fa 0x3c8a01fc8090046) (w 0x1dcc01f8a151022 0x28cc68b8f608083 0x28a4271808500be 0x289c4ec80410a92))) (q (q (w 0xfc50a8c89074a 0x8c343869f0d3a 0x296a011c7731012 0x164c5168a270a9e) (w 0x1e6c1cd87bf1cb6 0x296a01fc023146a 0x1063bc88ab0c1a 0x1654021c0211129)) (q (w 0x414c31f805f0b06 0x1a2431190291ad6 0xfc0208a2d1a2e 0x254c4ca8a8f14f2) (w 0x28d43cd8c31132e 0x45178a310046 0x3aac1c4403f8b8e 0x1e6c36786891ad6)))) (q (q (q (w 0x1b2c2a78a2680a3 0x1efc50a8593103e 0x4517839b232a 0x17e0118a350f36) (w 0x463450a837d0ac1 0x153c3cb8793103e 0x27040938a73144e 0x17c4f7810d0442)) (q (w 0x14451687610d3a 0x2a3c367803f1406 0x265c4a98c37132a 0x8c51a879b1862) (w 0x171c0008a2f1462 0x160c8fe8042807f 0x392c829863f0b26 0x345c34486232052))) (q (q (w 0x11ac8d98a31145a 0x15242ed85e108d2 0x25ac01f8a290eee 0x266453c8a8f12a6) (w 0x1e6c6188995132e 0x28bc5188a3513b2 0xfe2e380230002 0x10e8de8abf1cb5)) (q (w 0x291a01fc03f1465 0x7f451640518bca 0x280c8de8041132a 0x8c0008a2f146a) (w 0x17e5188a330b8e 0x28b468b86871985 0x1048558965132a 0x28bc51a8a03237a))))) (q (q (q (q (w 0x1d942e380230002 0x17c1c789ef06fa 0x431203dca311466 0x280c5148a271996) (w 0x1ec2a4854f0c1a 0x17c1c789ef0eca 0x360c50a405f9466 0x17e01f805f1406)) (q (w 0x46e48fe821311c5 0x3e4c7558f7f20a6 0x29e436786a31c96 0x26644b5899712a6) (w 0x2654547879b06e2 0x264203dc689237a 0x9e4044879304be 0x1d346d8800f09a6))) (q (q (w 0x390c27788991042 0x153c4ba85b10226 0x112c51640898406 0x1e4c234869d08d6) (w 0x1ddc2a485db0bc2 0x22451380811452 0x371c4f78b7d1352 0x17c01f85fd232a)) (q (w 0x46f44ce88c311b2 0x8c51a8001145e 0x24651885c71466 0x153c51491b1144d) (w 0x28b43b086cb1962 0x285440f820518ce 0x30dc02f803f0122 0x451791bd132e)))) (q (q (q (w 0x171c5198023146a 0x319c36c40919462 0x7fc8ca8a15103e 0x28d404889c1021a) (w 0xfc518805f145e 0x8c2fe80011466 0x2c1c15d8a26807f 0xfe01f805f97b2)) (q (w 0x2461e989d32031 0x25e01f854f25bd 0x2f72051d2df007d 0xd6c0f2899519e2) (w 0x1fd42bf82ff0a46 0xe3c3d886231f9e 0x2df4516846b01d2 0x177c867804108d2))) (q (q (w 0x1e6c5538a030bd2 0x214271803d1466 0x289c05185491452 0x28d44e08a15012e) (w 0x1bfc709829d145e 0x8c00085c7007e 0x186c2688b96807f 0x27642bb81ed05c6)) (q (w 0x1d145be83190f62 0x25e450140418e82 0x285401e8041219a 0xfc37f881b053a) (w 0x17f456e8001145e 0x28a40428a330f36 0x28d42a78a270a92 0x10b475040418046))))))) (q (q (q (q (q (q (w 0x265463c8a8f17ba 0x141204bc38f133a 0x443558c57095e 0x3b40a2800f2202) (w 0x138c3108fcf05fa 0x28e2ea838f0f36 0x237c3358ef5179d 0x354c05191a91a6a)) (q (w 0xf5490c91bd0baa 0x164404b91650796 0x1b3c07487b10afe 0x1a2451686870802) (w 0x1e6c01e89791406 0x166a04bca35144e 0x25c4f740a3844e 0x1d844bc8a030146))) (q (q (w 0x1a1c34489d9145a 0x4517803d0e16 0xf651a879b144e 0x49c07492cd0101) (w 0x3e447128a0313de 0xf450a881f145a 0x21451980411462 0x2b742a48a29144e)) (q (w 0x206011854f0bfa 0x319c384820513b1 0x285440f80810d46 0x1e6c0208a31007a) (w 0x289c04284e31466 0x15242a78add1452 0x28d40008a2f0bfa 0x81463340418046)))) (q (q (q (w 0xf43848a1513b2 0x28bc96f8a311a2e 0x138c31580410002 0x289c0428a330f36) (w 0x28c2040c023146a 0x28bc96f8081195a 0x20651380410002 0x1c44477827f2395)) (q (w 0x25ac74c91651f26 0x262c24d8abd128e 0x40a456489831312 0x1a8c3678b4f0c46) (w 0x480a04bc79b0d12 0x112c24e8e9911d6 0x1b3c34480970b22 0x28c45198b4f1f66))) (q (q (w 0x207c40d8815142a 0x451786230bfa 0x10c24e82768147 0x3ecc1c7857f0b22) (w 0x2762053ca31012e 0x280c1e982a71bde 0x29c519875f16f6 0x4517803f0bfa)) (q (w 0x8c51a80a300fa 0x12942e2407d8082 0x2fb4633846308ce 0x3d046588a3316e2) (w 0xfc518807d142a 0x1ddc0208001145e 0x289c04080a31452 0x1c9203ec023146a))))) (q (q (q (q (w 0x2dc45f684630996 0x1f434f8d9115f2 0x20451487770146 0x8c51a803f0002) (w 0x1f63158a270082 0x12947d992a90c39 0x16b45b88bed0886 0x28bc51480a30eee)) (q (w 0x20602f8a330002 0x15dc2c992570c31 0x1e6c36785fd1592 0x2040f982371baa) (w 0x28c451986891a2e 0x1f44e08e1300be 0x4517803f0c56 0x289c0208023146a))) (q (q (w 0x28548ca8a32807f 0x384c7f0805f1462 0x28d40008a2f021a 0x296c501869d0046) (w 0xf450a407d8082 0x28cc3bb881f1452 0x17c3c987971462 0x1d84020802325be)) (q (w 0x28b403e89c10d3a 0x3804800403d807e 0x371c4d4808913b2 0x47bc1e9899d11b2) (w 0x4b7c51886cf0ec6 0x1e6c0008a2f0082 0x28d401e8bd91466 0xb244a5403f8046)))) (q (q (q (w 0x45948b38047132a 0x37cc12183cb06ae 0xc1c5168d17001e 0x280c3bc8a5b15fa) (w 0x45178975007e 0x4b7c5188023146a 0xf45ec8a330082 0x31e418d8938807f)) (q (w 0x84c13f82cd11ea 0x1124290898f1312 0x10c6cb894d158e 0x1a1c3118b4f1f66) (w 0x280c52d90ab145a 0x451786cf00ae 0x280a02bc38f0f36 0x15c8ca8a2916ba))) (q (q (w 0x4517803f13de 0x10496f8a310ec6 0x28d401e8bd91466 0x4134516403f8046) (w 0xfc50a881f0d96 0x4b7c5ec8a311466 0x8c51a8001145e 0x2702011c03d0082)) (q (w 0x8e01e802301ea 0x3a9201ecabd232d 0x3eba01fc6230d12 0xf4c659404187a6) (w 0x112447e405785f6 0x260c260907080bf 0x1a8c3448c1b1592 0x1f63cd86230d9e)))))) (q (q (q (q (q (w 0x162c2ff870f206d 0x188c8de91a700fa 0x1f6351879b0d12 0x161c271901f0e05) (w 0x1b3c03e40818f36 0x1f4c8d7902480fb 0x257a044c3d30d9e 0x28e16986a70422)) (q (w 0x29e27185870a01 0x27ba05fc3cd1da9 0x34bc28940cf8762 0x3d623287a881b3) (w 0x43b985dd05c1 0x51e64191bc81ff 0x1f603e8abf2051 0x3b9a07ac5a701e9))) (q (q (w 0x75434241578e66 0x27ba0acc5cf024e 0x17e490641839a4e 0x6ae11983468337) (w 0x2aa0d7c7412161 0x18fa055c233046a 0x3d120dec6a70656 0x150c4f741bf81d2)) (q (w 0x44e08989ee8393 0x2a0a0fecdc913dd 0x104439d82fd0552 0xc8c632857b2096) (w 0x2eac6c68a8511ae 0xe3c433886510d6 0x4144f741ff83c2 0x82e1c78d0a820b)))) (q (q (q (w 0x3632113ce0f13dd 0x7fe43381ff0b16 0x8de26086a91521 0x90623385ed0959) (w 0x32e2123c30b13dd 0x2a42125c79d0af6 0x2a42126c6ad0986 0x201c7e042718982)) (q (w 0xa1646689ee84ef 0x48c08f80131061 0x16740af8165033a 0x74c46c886d10fe) (w 0x244c4c78cfa851f 0xb341b282728523 0x3b7414789370816 0x74c43f819911b2))) (q (q (w 0x21fc0ce428f872a 0x27ba14cc5930522 0xcc44f742198432 0xa9e19a89ee8537) (w 0x27ba112c22513dd 0xccc4f742ad9266 0xaee1d189ee856b 0x27ba161c3af13dd)) (q (w 0xcbc4f742c5866e 0xb8e53789ee85c3 0x27ba08bc315022d 0x3f44f7410f821e) (w 0x3e607c89ee81fb 0x27ba080c10113dd 0x4544f741098212 0xbfe3b589ee822b))))) (q (q (q (q (w 0x27ba181c77113dd 0x87c4f743058ede 0xc1e18389ee843f 0x27ba185c3150785) (w 0xea44f743098612 0x88611089ee8637 0x27ba116c3150459 0xef44f7431d877e)) (q (w 0xcae5cd89ee8647 0x27ba197ccdf13dd 0x31f44f7433192ca 0xcd635a89ee8667) (w 0x27ba19bcc5913dd 0x379c4f7435986ee 0xd966d989ee86b7 0x27ba1b8ce0913dd))) (q (q (w 0xeac4f743739ac6 0xe266ed89ee86ef 0x27ba1d1cdc113dd 0x389c4f743a59b86) (w 0xeae70c89ee8753 0x27ba1d7ce6d13dd 0x3bbc4f743b195e2 0xefe37589ee877b)) (q (w 0x27ba1e1cdf313dd 0x42e44f743c59b4a 0xf6e5c589ee87af 0x27ba1eecf8f13dd) (w 0x2aec4f743e1a10a 0x105e82189ee882b 0x27ba210cb9113dd 0x94c4f7444ba12a)))) (q (q (q (w 0x113687389ee84a7 0x27ba227cf3f13dd 0xc5408d4453a06a 0x119657e89ee8237) (w 0x27ba245d18d13dd 0xc548a6449b9646 0x12b627c89ee893b 0x27ba257c3151375)) (q (w 0x331c4f744b3a4ee 0x132e83789ee896b 0x27ba268cb8913dd 0x184c4f744df9072) (w 0x13ce5bf89ee89df 0x27ba27acbd713dd 0xc5418944f99776 0x142618a89f68627))) (q (q (w 0x27ba115c22b13dd 0x37644f745138c92 0x14b618a8cd08a33 0x27ba14ac29513dd) (w 0x25b44f745319ebe 0x6a618a81a88a67 0x27ba29accb513dd 0x2b544f745399f7e)) (q (w 0x14fe40689ee8a77 0x411a2a1cc7f13dd 0x41dc4f74315862a 0x15a65fb89ee8acf) (w 0x27ba2b5cd2913dd 0x25ec4f745839b62 0x166e81d89ee8b2b 0x27ba2d1d00713dd))))))))) (q (q (q (q (q (q (q (q (w 0x5bc4f745a59f5a 0xece1d989ee82df 0x27ba118c23113dd 0x18bc4f745758aea) (w 0x16b631c89ee8b4f 0x27ba0c0c18113dd 0x248c4f745bf9132 0x175e72189ee8b8b)) (q (w 0x5c282873b1ac9 0x451e45058032 0x188c3678e988bb7 0x177e53a8b728bbb) (w 0x2db22f0c11f1061 0x39522f1c233059a 0x174475f8f671e06 0xdfc8c088310112))) (q (q (w 0x47c09188ed248a 0x2a3471780e92252 0x176c0428a488113 0x179e1d2865486ff) (w 0xed2085c5510215 0x8444a643b58706 0x162c11b42118732 0x3a1c6038506846f)) (q (w 0x154639988fe8a0f 0x12065d58a8f0901 0x113a0c7c193031d 0x1d3c1534193840e) (w 0x2c4472642078e7e 0x1d7c064444f9756 0xbec1c68fda8193 0x3f6c39a85608be3)))) (q (q (q (w 0x81c118456187a6 0x31ac4aa8f328be7 0xf4c64a86cf117e 0x17cc3a6864a8beb) (w 0x17e62c3807c8be7 0x82c1c784ff20c9 0x91c15a44ff8b0e 0x195c15080348c1b)) (q (w 0x163c6c642298452 0x2af459842a18736 0x2dbc2914613950a 0x1b442228a8517aa) (w 0x2b7c0cc46158b9a 0x173c59846198c0e 0x355230ecabd150a 0x322c885899b21fa))) (q (q (w 0x184c2928f37125e 0x188667f85cf0d9e 0x184e2e786cf0c25 0x189e3d387f12589) (w 0x3ba2317c73f17d9 0x1dcc33c45bb8b76 0x18e63bc8aec8c67 0x1cd41be87db0639)) (q (w 0xa42324c7e123d6 0xe3402b4655851e 0x195e1e9902a80af 0x39c62b465b9faa) (w 0x1406280850308da 0xb12141c2831fc5 0x18ec67e42c5989a 0x161c1c791ed20ca))))) (q (q (q (q (w 0x27c2084661951e 0x74c688409d813a 0x3f8c2c984e301c6 0x38e47be86328cd7) (w 0x43ff84250ebe 0x17a426644258eee 0x17a63af8d90899b 0x12be8a484af1385)) (q (w 0x268a337c21f05c1 0x16bc22d87d5090e 0x12743ea445b8ed2 0x392a24ec7a71242) (w 0x60c007437986f2 0x41f439f833509e6 0x16be90c8307055a 0xb8c2ca86b30669))) (q (q (w 0x16be2d79249021e 0x3eaa339c8f70f7d 0x48c6b846758f3a 0x3fb44f34677823e) (w 0x161c51346799032 0x19dc63c87b68cf7 0x3a430581d11276 0x13140ec860a83a3)) (q (w 0x125624a846883b3 0x119e23184670b81 0xc2a0abc1571dbd 0x9e407784690d7e) (w 0x1bb47c1845504ea 0x1dcc3d380011f1a 0x1a840b340ef8ffe 0x2d943f142799562)))) (q (q (q (w 0xf0c92382268617 0x19f607488328b83 0xbec2f183d30111 0x23491c408983c2) (w 0xbfc1df83b28bc7 0xbfc7aa82b48767 0xec42468e68877f 0xad2246c2ff1eaa)) (q (w 0xa9a340c7450eb6 0x1f5a341c0f9048e 0x16244ec46858f8a 0x366486b468f944e) (w 0x4f4364844d0d23 0x1a4e514854d03e2 0x153434bc7772365 0x183607c860c8d4b))) (q (q (w 0x5d402586810a79 0x29c7f1404b8282 0x1d043aa82b48d03 0x9ec6e284228d4f) (w 0x91c0c443e387c6 0xfac84e800f16aa 0x1a9c10c866f1702 0xb0c946418985c2)) (q (w 0x1ace40f81890576 0x62415d82c30e2d 0x159c87742c383e2 0x624161841d1f76) (w 0x87c13545679702 0x4ce099816b001e 0x3f443428c4f144d 0x2e042b3878b0266)))))) (q (q (q (q (q (w 0x1e6c2e7881d04a6 0x3d54519837d0d26 0x4ce0c482c30836 0x28ac0998d410585) (w 0x3e480941338d66 0x4ca0b5c1330212 0x24c40ec418996c6 0x31842ba8b111352)) (q (w 0x10fc51a8a2b0d1e 0x4cc5b0810501a2 0x6242718fe302aa 0x28aa0ecc16b0d26) (w 0x3440ec82538e06 0x1a4c0c48fe30266 0x94c7f141d982d6 0x762129c80b146a))) (q (q (w 0x4cc068825303e2 0x5a4349818902d6 0x5ae0008a2e8267 0x140a0c4c0231455) (w 0x494c4ec8d171616 0x202c09988ab026a 0x161c0b486ff0ee6 0x3e1209ac4e30312)) (q (w 0x29a0ecc80b1302 0x2c4454788e5086a 0x11244ca84c120c6 0x138c8ce8c31028e) (w 0x3c42e7879b0b0e 0x4cc51a816b0e06 0x29e0c48169026a 0x1a4209ac4452019)))) (q (q (q (w 0x7c409e86c91e9a 0x3d320a3c54d0002 0x4de2a68001026e 0x29c0a3c1471451) (w 0x29c7f18146814f 0x19cc7cd40a7944e 0x42a0a3cbab151e 0x163c3e1410b820e)) (q (w 0x1b9c56941698736 0x7c4053855302f2 0x3c5618f4283e3 0x154c0f8806500d6) (w 0x10743ec40a7814e 0x75462841f18fa2 0x8f419a42538b1e 0x12d2161c30706a6))) (q (q (w 0x5140078225047a 0xc1c58783530296 0x101c20ec3fb0efe 0x332c848443586e2) (w 0x11944e1456796fa 0x5144e2800f0ace 0x10d44e3814f0296 0xdc43bf83fb055a)) (q (w 0x10d61838b0e86e3 0x49241fd82c305c5 0x276a161c77f13be 0x3c23289dd0ace) (w 0x10740a7814b028a 0x7840e984350586 0x246c4e342c386e2 0x1de41ab42e3880e))))) (q (q (q (q (w 0xdc609d83070092 0x193a20ec4e31a31 0x155495b437186e2 0xdca1b8c371082a) (w 0x12493683570e7e 0x277a20ac3070e4e 0x137c4d089af03ae 0x19c01382070712)) (q (w 0xdc40e7810902e2 0x2efc00740678276 0x4140b885a3082a 0x2df43bc8332882b) (w 0x75c7e889ae886b 0x4ec033841513be 0x28ca232c371039e 0x28e40308a45083a))) (q (q (w 0x2d8407c800f16f2 0x10544ef846501a2 0xb0c0e7830714ae 0x186033813b06e2) (w 0x10fa033c30716f1 0x48f2161c1db02aa 0x4ec0e7817103c6 0x69a030c0610586)) (q (w 0x69e039836518b6 0xb0e4cf81e1135d 0xd960ee81e3138d 0x3c1988ba91bd5) (w 0x43c07e833500ee 0xd5c1c4926d07e2 0xc1c3bc8227086a 0x1841b282c3039e)))) (q (q (q (w 0x9c7b5835286e3 0xa9c039926d066a 0x1de40878373056a 0xb0c1b8924916fa) (w 0x1840e7830706ca 0xdce1fb85ae86e3 0xcd4924810f034d 0x69e1b881cf06e6)) (q (w 0x5142598595001d 0x6340308b7d0296 0x25f20a2c1a714c2 0x10d41ab810f01fa) (w 0x5160a283070ef2 0x27040a281d313b1 0x864197406180c2 0x69e34f8af8828b))) (q (q (w 0x2e3a1b8c81316cd 0x302c0b743118622 0x3fe40480fe82df 0xb0a1b9cbe11fc5) (w 0x324c7f142c386ca 0xe260008f8c86cb 0x3f8a1a6c74f0699 0xc0c2eb43f18852)) (q (w 0x3d63b480f4882b 0x16fa120c77d0481 0x1d7c31944298606 0x7de0fb84cc886b) (w 0x3ca2232cde91fc5 0x347c7f144cd8002 0xf7e18383de8acf 0x3ce200fc01f1fc5))))))) (q (q (q (q (q (q (w 0x1c2c7f145758ef2 0x168e18285e68b2b 0x2d422d7c6dd1d55 0x8d409545bf8606) (w 0x12ae03984aa8257 0x3f8a240c38f0901 0x15ec1d64447888e 0x6b60fa81ac875b)) (q (w 0x210a2bdc4c50d29 0x39c28245d783c2 0x141634485dc81cf 0x18820ffc38f03fd) (w 0x53c1f245dd9fc6 0x774592886087cb 0x18863b9908a8bcf 0xc92319ce671af9))) (q (q (w 0x5860728161002e 0x1d417480690169 0xd443f5897c8c9f 0x19ce3b1877901da) (w 0x8942b584a10969 0x1f1c8104225821e 0x39f446e44b587a2 0x1c43a817f08be)) (q (w 0x1c2348c0b90072 0x3b041378605097a 0x326423c8e110d22 0x213445a8bc91f52) (w 0x38ac6b88d091502 0x113c43381650072 0x9be05c80e9211a 0x38ac0ce8ae71501)))) (q (q (q (w 0x219c0b2803904de 0x2e605c80e9089e 0x4c18f873b1655 0x30ca009c0170032) (w 0x66443d8b2915fe 0x219c0b280130172 0x1fa205cc0e9089e 0x157c1578d790ba2)) (q (w 0x2af45948aff18da 0x3a443b887b150e 0x1b7c3f4426f87b2 0x3ea423c81bf1d82) (w 0x22ec4618b11133a 0x31b4119816a863f 0xe5c68083d9063e 0xabc3f4431f870a))) (q (q (w 0x24244618abd18da 0x11742b181bf1226 0xc7c0cb817f08be 0xf6443980e904de) (w 0x6fe1c283971a02 0x3b0403880990c09 0x11cc3054099909e 0x21fc49881970132)) (q (w 0xd9c28189131622 0x3a40b281bf0e66 0x1fa204cc873072e 0x10bc39982af1d82) (w 0x3ea464c8c6d0cb2 0x2c445438abd064a 0x26443388651756 0x19dc680888507b2))))) (q (q (q (q (w 0x47c09182fb1c3e 0x2661cb838501d2 0x3c420cbc56502fd 0x6fe17d8ba31766) (w 0x2660ea80990171 0x1ccc55e893b1d19 0x2194436839720ba 0x19f45468d81085e)) (q (w 0x6fc04c8e151ca6 0x2e60ea80e305f6 0x44e580a7143d 0xabe2c391ec84df) (w 0x3a18fcc110b39 0x1ac03282592062 0x9c012835e84b3 0xb7477540278eda))) (q (q (w 0x90c0a8835086bf 0x3dbc7e58e4482a3 0xa7a1b3c78509da 0x50c1b34385900e) (w 0x13c42ba800e872f 0x1dcc6cd445d8eb6 0x87c2cd445f8d3a 0x140e17a826a88e7)) (q (w 0x19b22afcf491edd 0x378c59b85c7045e 0x158e3678bd5157a 0x2af45cf8e931539) (w 0x2d842f987968acb 0x88422542318462 0x17ce084866e8aeb 0x2d842cd845d0c95)))) (q (q (q (w 0x392a22ec63916fa 0x3f3422185c70412 0x157a104c7771ede 0x1a742ba455f89da) (w 0xd5c2d082688aeb 0xc3c4be459b86a2 0x105a2d0cb0f161a 0xe1c55944178442)) (q (w 0x97c341800e8c0b 0xf0a12fc06500d6 0x87c10c800f07e6 0xd4c15c82628787) (w 0x140e03485028cb3 0x9aa336c0950399 0x8fc024827b0432 0x17cc306800e8093))) (q (q (w 0x1a6c11086528c1b 0x19de012806e8cdf 0xa8a024c04904c5 0x1a4610e807705d2) (w 0x166e2cd821b12f9 0x96609d825902ed 0x51617f83230289 0x14da049c09308c1)) (q (w 0x1fe43a98ffd1e32 0x26f2191c77d0fee 0x11a229bc1e100c2 0x3aec05980790116) (w 0xc041b4407989a6 0x21c442e817b0f3e 0x98a045c2d9114a 0x17dc191417b845e)))))) (q (q (q (q (q (w 0xb54300432387de 0x1806360869086d3 0x194421687590589 0x1f0a162c3050ca6) (w 0x480c33a8d530d52 0x2a3c68d8ada8ceb 0x1c6a348c5871622 0xbc4927434f869e)) (q (w 0xa8c24184d88d27 0x1de03b80b5015a 0x1da05ad1871465 0x20ec0bb407785d2) (w 0x120e184829a8547 0x2d7a34ac2e913f9 0x109e13a83f9084e 0x2e4c7318e030699))) (q (q (w 0xd363aa842706a2 0xab22c0c3a30b01 0x4cc4e442ad8286 0x3ec408f8fa28267) (w 0x4cc50e46a99062 0x1f3402584f68267 0x10862a3842116c2 0x12a41fa82e91b15)) (q (w 0x3b843fb87f3011e 0xcd410c8076811f 0xe5a03bc3fd07ea 0x1a6c13243978a8e) (w 0xd341aa43f58442 0x88c6d3434d8efa 0x365c24f44a9945a 0x13de9408a42893f)))) (q (q (q (w 0x2ca2a3c3e702a1 0x133c0f484d519b2 0x3242059c2f509aa 0xb9e17382db029e) (w 0x26f2267c1d513b1 0xe2226aca130d76 0xfb21c4c97704ea 0x14bc1c443ed85fa)) (q (w 0x9f48a943898c4e 0x1252297c35506a2 0x9f43ec8b730d86 0xc3411e827b18e2) (w 0xf541aa83510eaa 0x25a224ac3cb079e 0x153409b81e71076 0x1cac4b783688c4f))) (q (q (w 0x10d41c4900a8d67 0x15dc1c4ca350ebe 0x2d1c25d80928d6b 0x3cbc46a46bda04a) (w 0x17442ff82970126 0x28bc36786bd052f 0xfb42c285790002 0x1af2360c0e903c2)) (q (w 0x4be1f68405025e 0x1252202c6c10d69 0x1e143af814f18be 0x15e42bb8405092b) (w 0x2702202c6b50b0a 0x101651884050c4e 0x31e43548c650d61 0x34fa313c8d910da))))) (q (q (q (q (w 0x1aa60f3806d0a9a 0x10d235ac1e71a7d 0x39a35eca35180a 0x234470f8bab1622) (w 0x2dcc4fd85d7096a 0x3d9c4508d530126 0x3a41f685850af2 0xbec0f091290716)) (q (w 0x12d62bb86bc8717 0x15e41f68297025d 0x2af432442978b0a 0x24ec49786a118f2) (w 0x174425d860902ce 0x281c19445d78d9e 0x28c4688bab17ba 0x22845b9918104da))) (q (q (w 0xf3c1ea85d71ece 0x15dc50686cf052e 0x78407485850af2 0x4ba324c75f0002) (w 0x16142bc838b0ba2 0xe2e1e981e101d2 0x31468046498c92 0x13f47d080a30c46)) (q (w 0x8cc11a8297145a 0x27042fa86cf0d4a 0xa5e1e98001145e 0x13f64e086a91351) (w 0x1924501829703c6 0xa5e5188405096a 0x4322059c1e90165 0xa5e14b84058eee)))) (q (q (q (w 0x2f7419491f7140d 0x39dc73f44b59756 0x17d649d8959133a 0x2dcc8c084b51b1d) (w 0xfb42c285791ece 0x1ddc3438d66896b 0x27043528a2c8c93 0x28c4517838b0d12)) (q (w 0x280c00085770d7a 0x2d243cc87668717 0x174425a8093054a 0x15e42bb83ed025e) (w 0x3a451684950b0a 0x28bc4e086890d9e 0xe2c59e8a310712 0x19243af80010d0e))) (q (q (w 0x15dc2bc8585052e 0x78c0f084fc825f 0x2364136412f825e 0x35542cf85f5120a) (w 0x1a7c1dd878c852f 0x4bc3af851f1026 0x4bc51342a58eee 0x12245588a34825f)) (q (w 0xe2471e8a348713 0x280a1c4d069124e 0xf2c1e987990ce6 0x28bc516820906f2) (w 0x10dc0a6853d0886 0x151427687770002 0x1a744ff438b8b8e 0xe241c5844107db)))))))) (q (q (q (q (q (q (w 0x15147cf836f1462 0x4bc2769069124e 0x241a097c577054a 0x310455884350bda) (w 0x4f492c8176854b 0x127436185088713 0x10d406487ff1c7a 0x1d7c3bb80011562)) (q (w 0x1256097868e8717 0x2752152c2a50715 0x8241e583d3072e 0x3ec4f0800f0282) (w 0x44f185450d4a 0x14b418a855e8717 0x27a41c589e4896b 0xb5417d8c2c8717))) (q (q (w 0x135653489b709aa 0x135427ec0571405 0x6ec1cb838b071a 0x5040bb8f51039e) (w 0x55407d883b001e 0x34415281a7096a 0x41a42a28ec71f3e 0x43bb849509da)) (q (w 0x3ee2008577025e 0x17f42fb88231a79 0x4be2bb90690802 0xf34169801d1e09) (w 0x10447808c551526 0x23644618c792096 0x19ea00ec2fb071e 0xc7a097c0fb025e)))) (q (q (q (w 0x3a417d867d0bc2 0x3ec0978a3282ef 0x19f40918176825f 0x51c4ca417785f6) (w 0xa9634f89fe834f 0xe2e1e5852f2395 0x161c09782a5144d 0xe5e9368d24825f)) (q (w 0x3ee07d812f1465 0x15147638f9f0969 0x4be3bb800109da 0x159224ac5e91455) (w 0x12d61e98a870b32 0x378a1e0c3c10c01 0x3a26ac951132a 0x8f41cb4509a2c6))) (q (q (w 0x3b607683511bbe 0x3c1a07dc0fb0311 0x1e610180ad00f2 0x80e50d85871445) (w 0x3ec297c6ff0515 0x80e1018a168a7b 0x3ec2a28f411429 0x7ac23b455f8eee)) (q (w 0x147c1dd45798772 0xc2e367830a8b33 0x1d7c2bb85790d1d 0x3ec2af8a15102e) (w 0x415458a455f9456 0x10b4618899514f2 0x41a44938cc10b8e 0x287c10188230f36))))) (q (q (q (q (w 0x3ec2bb8a231442 0x28b22bcc7dd0002 0x28bc5198a0300f6 0x46cc2a380011462) (w 0x3b1c09785c71556 0x1ddc2bb90690a8a 0x1ee29e855f0af2 0xf22097cbcd1385)) (q (w 0x1a4c131826b00c6 0x2a045ad837d041e 0x19ec519453d85e2 0x1ee2af807b1456) (w 0x151e5128e790869 0x13da2afc6351469 0x151c69e855f1c7e 0x1ed4575875f0aee))) (q (q (w 0x39e483444f781f6 0x290a2a3c5770406 0x3f1451a455f9772 0x19e47628f808af3) (w 0x3a147c0459f8abe 0x157c405859f0b0e 0x13dc2a385790cf2 0x1ee515807b01f6)) (q (w 0x2fa403980690359 0x7ac1f241ad83d6 0x13de36b8f5a87cb 0x18ba2a3cdd70df9) (w 0x47d38617094a 0x2dd42f287450a92 0x28542bb807b103e 0x29c50a407b81f6)))) (q (q (q (w 0x360203dc0fb00f6 0x6fc05c809909ca 0x3f0a04cc0e103aa 0xb9c1f240b99a66) (w 0x3c0c0e840fb8f0a 0x172c75f8e231caa 0x203a0dfc79b1dce 0x3e6a0e8c14f07ce)) (q (w 0x4c68342e79812 0xe34227817710ce 0x48c313401381c2 0x2204061893b1e06) (w 0x3a40f083ff098a 0xb746388b9c82ef 0x395475f860687cb 0x21b446b893b04da))) (q (q (w 0x24c444043ff90d6 0xc05d805d1622 0xe442488630262 0x2c4407391aa8007) (w 0xc13688d11756 0xffc0b28e530072 0x362001c0e903c2 0x13b47e585ef15d2)) (q (w 0x12d446786568073 0x259c1b440bb871a 0xd3206cc6cf0ac6 0x2762073c5f707f6) (w 0x28b451389c10132 0xd4204cca351456 0xf9c0e8813184ae 0x147c04c8a03029e)))))) (q (q (q (q (w 0x1e3c45585450a92 0x28543af8777102e 0xee440b80f68133 0x26604c8a1503a3) (w 0xa12bd26d01d9 0x270451780038112 0x166451880010a3e 0x28d42a48a2b00f6)) (q (w 0x94a044c07b0132 0x315c7d440998736 0x172c2608b290036 0x26245a582990932) (w 0x7541cd8ee70132 0x1b3c03e879b181a 0x27045178a3313b2 0x28c4000807b0a3e))) (q (q (w 0x2662a28a27095e 0x14f41e58c2b1159 0x6fc0ef89a90d26 0xe1c1cc889d113e) (w 0x280c173908706fa 0x1e6c516869d01f6 0x28cc07485f90d9e 0x147c4e08a2f142a)) (q (w 0x28c40008545144e 0x28ca04cc07b0132 0x26451389c10f62 0x28ac044854500f6) (w 0x326a044ca350a92 0x38fc73c89a7011e 0x40e781df03c2 0x1ffc3d387dd0eee)))) (q (q (w 0x3ee40588aa8133 0x26a44ec81e9011d 0x1f740bb8013180a 0x3a0450140139462) (w 0x26471f8a150026 0x403d87a70ffe 0x151451380890eee 0xdf407b40139382)) (q (w 0x461c50a833f1a16 0x289c0748a331a9a 0x202c07d8d171382 0x4c5199187142a) (w 0x1ddc03d89c1144e 0x152451580890a8a 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,21103786600415720059608100372170055705),(2,1918659562391637983241),(3,220453289377796),(9,1080983222010183733),(14,71947000852864610377033683888094052377),(15,38387564191842029173121079),(17,225),(19,70126147137343280271925381),(22,114859316620756203868667949),(28,626472017819351269839816269974),(29,58033125377500208186187801),(30,15237870862240295297127),(31,309519165776233375327597371445),(32,38388006751547119590703126),(33,38388006967746293205286972),(36,8560127016499953066036),(37,609131789255612997773428842548),(40,1026944425064693846),(41,126457663250599),(43,38385793097221177249865748),(47,21103786600412696970201225015891206183),(48,100609676443681),(51,118209782014004),(59,5172608727856926215956153263783988),(60,557138911773334887366260826248),(61,14429167669),(62,314474553079777633937912463446),(64,314474553079777631738218061849),(65,70126146921143557438939268),(66,16979255381),(69,38091780371973020922820858725877978409103335243792),(71,42540468498610616544949474973264879761),(72,2576145825245948874594892160344089),(73,34155475169369098644045873),(75,314474553079777633937576869953),(78,11806281034482084618249),(81,34156213151735781605679149),(83,1581209),(84,81073589989720068),(85,255041339906525182220868722709),(86,7637744768020833730696),(89,1085487367500996744),(90,9297595909047075643417),(91,7768700182563646550120300613918744),(92,487303127007546920679568114115996318883884),(93,294039690598223377594952366563665268613149),(94,9335137996365948010660),(95,1751935993403334700),(97,29319845686869884097708052),(98,4685968444562810036279),(99,73752592523266994365309061),(100,140204712886460),(101,15237582613718174720022),(102,116010960257179),(103,106115556941876),(105,2515249074903823188994761794166790),(108,294039691734129929914045457656736752607249),(111,84628386433217747979804692),(115,9408920467960707342486),(118,76473634933670580783079574),(119,77078356133923724457394229),(121,1459212463857246217),(122,9445872508401713111253),(124,84122639949876),(125,140204243198145),(126,86321663205428),(127,140203840512219),(128,117107988783156),(130,86321931657268),(132,84122639835188),(133,1099002018432000153),(134,15100747828),(135,86321663090740),(137,117108525670452),(138,117107988668468),(139,5756068780064155664437),(141,954848892909838389),(148,1787976884513071108),(149,31435871780660140451487751),(150,255041944849045820856086970372),(151,9298113859840010592280),(152,1049443179064336534),(153,1026875694917255192),(154,2535556244215287013683994286211116),(155,14429659283),(159,42540427933790804778689802671530410144),(162,139100503253044),(163,69290958723086510902068671892070785077),(168,118210252169351),(171,314470019017617731374547206164),(172,314470019017608721424500105241),(176,93097618525725993520513029),(179,279807698323500492044639010848),(180,14020088505352818434077),(181,102),(183,671110017394835484),(185,720660062951604240),(189,127555161325607),(190,118757793144980),(192,77077212075463598836686900),(193,1098981675117879348),(195,38387896215219308503482400),(196,96),(199,105181121531399715324141601),(200,1020090702294815356998461366294),(201,8302007694811181654068),(202,38388006954214600514904086),(203,1270060728543567890),(205,77078245480468785201938582),(207,6896328780477671077391604264378374),(210,27203967239144241109311494),(211,63641739741000618442227491885879320629),(212,5111711971772292256281481385705525),(213,11437445230550092996630),(214,8117526765266241986693),(215,1130524467044843668),(222,911231467481445198121057140781),(224,16980123744),(225,7010614031154278482062),(227,9408825870374407446678),(228,1013428127953821748),(229,42207877481547381159018757182532493448),(232,16980123805),(236,1148539963723727008),(242,31133160660864922755940356),(248,76473782561670216291983521),(251,1153045214430617745),(254,4949348694679860699544089774489652),(255,5699666614769359649473808560234516),(257,9298167936027263213632),(259,135800693096500),(260,4381532852986488014811211315847230),(261,4612100396326712680468),(264,4612194981816908029997),(267,9445872513898264248477),(268,11611185204),(271,11074052148),(272,15369281588),(274,77078097730852168343265332),(275,104465886789684),(276,604183958513249633632395526277),(277,1044961021926613044),(278,1026915284114505781),(280,9445831962809920069684),(283,4612194978516762591264),(285,3800421137435417001991),(288,1148544363515281623),(290,314474552489441271389002047513),(291,12013690932),(292,15504023735),(293,4612122919274396745760),(294,309515538777373061912037949457),(297,37783433305404295186980889),(298,314474553079800153585719427120),(299,76473634933670580313227414),(300,9076847541737814753433),(303,1099006412451815476),(311,6845628440),(312,309519165960682801666787344416),(313,4648863265240792809516),(315,140203907473598),(316,42374274360001690820149666840782176288),(321,38386973832974677137874972),(322,103366375022644),(325,917568),(326,63140865403074276630440289066939695132),(327,8782595357054174450883156246732820),(328,15938549880221713530900),(330,127557778481204),(331,95044010363627624148289868763963297589846496537477148),(332,37782068079683264107937804),(333,1098981675118133300),(334,1581168),(335,17181843672),(336,15385147560757058314260),(337,972865490711134354),(338,16174997717),(339,1098976176620339252),(342,9076766462650870865972),(343,114852565035850290759737397),(344,1216014784571498502),(346,1098981675118002228),(348,12819341489),(349,106115557187636),(353,1008889889078911009),(354,6896603643066257636832965005320244),(363,15089724909611687182352),(368,103365100077108),(369,1008892088639037473),(370,73752924596187164574785619),(374,1148557009375371469),(375,119998505561556615178936324),(380,2576143351783574328584661903982636),(383,16980549684),(385,16443416628),(386,16443547700),(387,12282388532),(388,12550823988),(389,314473646385435442613838282814),(392,139101174456467),(393,340323245631276408314010312469946798882869),(394,702645114753835061),(395,140753864818742),(396,68725181423645),(397,103916399468596),(398,139100905775156),(399,8194373273971411772970505876013076),(401,9445881510102604374209),(405,9445872513898733871156),(406,31435871731111196889497625),(407,1098981675453677620),(408,103366375276596),(409,9076897063189559279668),(410,103915527053364),(411,100616321007668),(412,849282180840613479260470698078),(416,10330469431197724491796),(420,1540284404982276118),(421,9076811516241478590614),(423,7047507517102942773384),(428,140753059110964),(429,1148524020133707828),(430,1153060605781270673),(431,936844940499099788),(432,4612077878327770497053),(434,4685909891720541683777),(435,69521204589672050697101462),(436,111225344864159682557124625),(438,1022593785491953435013056020567),(439,9335025397028340605062),(440,139104395911381),(441,1531271707766267929),(442,1013430876934217854),(443,139100905914420),(444,38387896287281850947977286),(447,1139537163924963430),(448,14362312789),(450,17114734808),(452,7969961797884177514512),(453,122110584403403015448961087),(459,1107986125325435030),(463,19345063877848428137775132),(464,37478951172067865758367772),(465,124807187562548),(466,124805576818740),(468,118208037281844),(469,77380587620358628872519732),(470,4612172460519565484064),(471,1098981675453546548),(472,1148557007965921332),(473,77078356160944772532568116),(474,1842040971433844782),(475,9445872497405053116589),(477,14563328084),(478,959364588843016244),(479,1139516820543406132),(480,1139536611417235601),(481,1148518521367576628),(482,140750440792080),(484,1035932929870848134),(491,103366039478324),(493,9445872513898734166068),(494,1031422181739896884),(495,9076667379610039926836),(496,140751918014516),(497,633902378359595161836838142124),(498,77380587606836831451324561),(500,6936898554770341732061924385153049),(501,12953575596),(502,15369691349),(504,4685909891720541372436),(505,140200551833772),(506,8892362064610836152372),(514,16980517079),(515,702645111263600673),(522,8117540287063797243956),(523,125906363514932),(526,38388006850642804872552468),(528,77682819070744941636558900),(530,631425893449080649251190112412),(531,9408965499556786987158),(532,990910679572586548),(538,140204712902876),(541,1031444175261311109),(543,81917106159640),(547,4685909891720541544480),(549,1044952222545420340),(550,7969961801733610037300),(553,140203303378996),(554,1153061708849963198),(557,77380587534781988810170556),(558,7969952807178738892852),(559,17114636504),(560,224306412503116),(562,4685864854623078293529),(563,1008927826794635420),(568,114860939934234693262360653),(569,959367336212602932),(571,77380587606836832525320352),(574,126458401448087),(575,628946386297930151885222052014),(576,15385147566805177770004),(577,1098981675722113076),(578,594278926303732231058777817224),(579,1153060606586691772),(581,135802303840308),(582,1148557006959288372),(583,869294794445946934),(584,1135030266232430748),(586,139104395911264),(589,1031424930250530868),(590,2854842515468004562997050579441383273061908533),(591,517280375533267475706033386739863491067910),(592,1148555360443424943),(593,633901773527669425848832401568),(595,38387453493361539474243616),(596,7859020120265487065188),(597,547233879785268492816664821893),(598,1107991623890296884),(600,26296424243129542303227924),(601,5608481308422950846488),(604,14564368470),(612,831929559901757939104627564577),(613,125906699345972),(614,9445881521099331322062),(615,85768416796697),(616,1139538263839088692),(617,123709689569425),(618,1030021426576278999395742834782),(622,131956429430928),(623,783716505653289012),(629,1540282755445891091),(631,9113736533434378256436),(633,1098981673708707892),(634,139102516387892),(635,314474553079813658336079331372),(636,139098758209588),(638,55010810558223464660181012),(639,1032512118910716586802417246261),(640,6896266881058039668117837739311129),(641,1085495064552153221),(642,886463600268612827217258004558),(643,20771378191899166632398626289141383188),(644,7969714099904673005700),(649,140204712583220),(650,990910679573102740),(651,999917328870719671),(652,140751985369140),(654,1139542662221308052),(656,108202919607636519708975187),(661,15237582613718174720038),(662,5756068781163868618805),(663,1974336),(664,959370086669557812),(665,8412674679791175106612),(666,123709488111668),(667,5608247083309310836769),(668,869295345074602036),(669,117110606028852),(671,1148524020133584948),(673,86321663098932),(675,76775866420099986297905330),(680,4612122919273859915805),(686,111225344855152483302383633),(688,2576138386119663353243921593606166),(690,8377170021390408568896684271919166),(691,1878068120661958733),(692,968374536339898420),(693,137999716352052),(694,309514329482496960372060397585),(695,140204713058511),(696,32946770778245046251143196),(697,1139548704904274066),(698,125908376821812),(701,4169401061503622676497),(702,3579078225696647258134),(704,604184865318366874887982850100),(705,116009483796532),(714,4685864854623413837849),(717,609136623778232288175509880968),(718,122113314206227216806109216),(720,140200014692484),(721,8560320682279046381620),(722,70126147123832480853164084),(723,972861642084851764),(724,8080633258976881049740),(725,38388006895682650913603616),(726,8458131272757476334895087089262644),(727,38387896246749454301323311),(729,1261083213888143380),(730,123709890871453),(732,77380661434359821083853020),(733,64382863906313925882445969),(735,534854480019500388186961190964),(736,104465886642228),(738,1139545961225789492),(747,23112715630683694696107986145243296040796417163289),(748,4649011904371877331020),(749,14227914836),(750,21104009731681974586891733918919393302),(751,8458074320261265653906236120612908),(753,788217905451991176),(755,1000352270494192412866270928913),(760,19647332212729982784610326),(761,103364361756724),(764,314474553079777633937912414293),(765,1008925627905638425),(770,1387177408666705940),(774,1098981673440165940),(775,16175112318),(776,7139717699650942798592492047482884),(777,124826276857168573766492182),(778,124825760307802113252712527),(780,240188780772595860250367836180),(782,15237582622516415488022),(784,140204109078760),(786,15100780697),(790,1387199398966386741),(792,2023478),(793,945824577910313283531749818384),(795,38386973855493774584840214),(796,127557845835828),(798,1148541614803320989),(800,7708187255893969360900892949749789),(802,107599010140684363212816420),(803,1139536614907355324),(805,73753072152125359902728340),(807,936843840987472005),(809,1062977070777794724),(810,20937876514615138765624292697744547860),(811,96718751479049958212427805),(812,74357498046830842310082724),(813,2576106205723566224386490624090137),(816,126035128835760413234176053),(817,85772108210197),(821,3210116310531607601177),(822,8191286718315256561814),(823,1085497267937902644),(824,19647332212727234408218646),(825,9224331408041292513412),(826,119697676230356389088313404),(827,684629066641383558),(828,1135023664799686749),(831,17114734821),(832,1531277205459083332),(833,1098968479300739124),(834,131951059804241),(837,21103786620222760761853058180589027350),(839,116558702321757),(840,15385147560759206051860),(842,7637731257222756966536),(843,15369699543),(850,15369691289),(851,138001326964788),(856,1819489987813892140),(857,34156213156237182209867793),(858,972895727549358216),(860,16576725046),(861,140204712845465),(863,9445872513899338244253),(869,17181745368),(897,38388006967742993730805780),(900,37783433354946641343520793),(902,2576145827361974932342054689685536),(910,37782510954692559136620573),(912,9445872502353861918877),(915,104465886683271),(916,475416126771611206299850842134),(919,63140865403075486146672815893079564334),(920,100061396803607),(924,628940642424331268322118254734),(926,16980517080),(957,7563570437072225681452),(960,126035128889807458127282244),(961,30830818516483575562805273),(971,17181769944),(977,1720444882952609847),(978,28412966809682178847457300),(984,4612100396326712680473),(985,1144052860663226554),(988,11843201538727830822919),(992,959372835784204340),(1013,75566940623001156706558099),(1020,1153061708313116862),(1021,113260906021007),(1026,1148557007093506231),(1031,77380587377136758183821462),(1036,954848891298914397),(1043,26297272838396777641328665),(1044,216055242866692),(1045,3449113),(1046,19647258394216945212899336),(1047,139104396026068),(1048,222652312633348),(1053,10268852361),(1054,1535796199658586172),(1055,11843318661460032880688),(1056,29319919505397767626555414),(1061,8194407945057408445782999397826580),(1065,3318031),(1066,3350799),(1067,3481873),(1068,3547409),(1069,213858904293420),(1071,2250741493063529701382),(1077,3514649),(1078,3547417),(1079,77380587606848379209236637),(1084,4611978784842451255318),(1087,3547421),(1088,12987016787981905371153),(1091,26297272838395678129823769),(1093,3350821),(1095,3252519),(1098,3320792278522472734724),(1099,216060075294796),(1101,220458121805900),(1102,222105241501740),(1103,224854020571180),(1104,222657145061452),(1108,1720444884026351671),(1109,17181884645),(1111,117110270566547),(1112,37783433377473435775156301),(1121,3547447),(1124,8191322747111268819079),(1125,1531277205459083284),(1132,3547457),(1135,3252549),(1136,102266461061265),(1139,3219805),(1144,2576145825245948775514051426123793),(1145,1878068121400131634),(1146,1896082519909613618),(1149,3252585),(1151,4612235510914549817373),(1157,2793793),(1158,1445724207111176252),(1160,9297978754048064987190),(1162,19647258394216945212899348),(1166,972861642219069576),(1170,77380661434359819540275390),(1171,120960709206212),(1173,39881687938962269401209586782362058898),(1182,959372834509135924),(1184,38388006882169101574660118),(1186,15385147564608570695757),(1187,3449189),(1188,3481957),(1190,37783101291044111051563044),(1193,3449191),(1194,3481959),(1198,9445881522747256512685),(1199,34156213174254881670037540),(1200,1153061709319430239),(1201,633901773896676373164203933900),(1205,3481969),(1209,9408969986661927780404),(1211,140200014872726),(1219,9445872502354197463197),(1225,34156213156237184156049425),(1234,96718234826099057001496593),(1269,69217718359799633061617718),(1270,126034501659974902866935813),(1273,139102718009527),(1274,633901773896676373164203933905),(1276,11363577191111229612061),(1279,15571017941),(1288,8781650078267037679670),(1325,15369699511),(1327,34156250045217882449068076),(1334,12618036870511105556559),(1337,1540282755446382614),(1338,1878069770868924493),(1340,3416421),(1341,279807698323500494243930701892),(1343,28412966809682178847457288),(1346,3383639),(1347,3383607),(1349,18740379584583234373206036),(1351,3416445),(1352,37782916796576829731733536),(1353,11363757335096324431892),(1355,37783433323428041827393568),(1359,13023910258534990946321),(1360,26297272838392927807021076),(1361,13245334262553636167702),(1362,13023973324872827199510),(1363,38388006882169101775986713),(1364,232759023736076107085114449942),(1365,117108525670534),(1366,15200680120022714261529),(1368,140204713017564),(1371,140202162692249),(1372,6382978816356022435886),(1374,3383679),(1375,3137917),(1377,10268893316),(1379,38388006967746293205008432),(1382,11363568183911840456729),(1383,1153060609405583580),(1387,14563876948),(1388,14563311640),(1396,139103053717710),(1397,141295700901952),(1403,140204712763580),(1405,1153056760108163285),(1408,1855536379099480096),(1409,1445708813008764960),(1410,7969682573058013659200),(1411,16980386007),(1412,314463067251302467504370524185),(1416,3416405),(1417,1139529467276009619),(1420,29319919527919614859722784),(1423,3514721),(1424,2619698896935045136423),(1426,11806479192864682352657),(1427,139104731537624),(1428,3449173),(1433,1720444885033402430),(1434,29319845686888028522807328),(1437,31243166039176475030250282190918651588369883275286),(1439,14093884498192558989367),(1442,38386973832963681350451225),(1444,38387896273750158727315488),(1447,108505778346419773397311553),(1449,707149264204234888),(1450,12953534641),(1452,134155989688446),(1456,117108257234996),(1465,3320765255823988736044),(1470,2007092),(1473,1855536379099578400),(1482,2007124),(1484,9408979020254293754028),(1486,77380587606836832189685934),(1491,121510330744989),(1493,3416373),(1494,1153060607593439420),(1506,1013427028241186973),(1509,17114833128),(1514,3383655),(1516,16980386005),(1518,15384967400829514850324),(1519,140204108873921),(1522,140753999134825),(1523,73752518749803148616515732),(1527,26296350433634148407255060),(1532,1711436585125814331),(1533,135255501217945),(1534,215421214167891416914290016281),(1537,314474553079777614144219832368),(1538,14967038078),(1539,3121509),(1541,117107988676660),(1546,3121463),(1554,4612235510912603635741),(1563,3449175),(1564,1724930340168548422),(1565,29319661129369800717606937),(1570,130307698565256),(1572,84122572824711),(1573,6490650874821122007319212233850909),(1575,37783433305411993446514748),(1576,37783433305410893599178784),(1577,141304357945456),(1584,12544348966810663755796),(1585,11806488200064608370720),(1586,96725429056282854917668884),(1587,633883636688441236072824627301),(1589,314473646274736963220564008998),(1593,139103053660317),(1595,76473450466229846103761109),(1596,3547445),(1604,140753998979285),(1605,3514711),(1606,7969700589106596290696),(1607,15053106167432971141196),(1611,255044968012293734397450125334),(1613,864776896871931929),(1614,15237402456538739040278),(1615,1711437685778513980),(1621,1153056760108196056),(1623,16980418686),(1628,37783433305411993916112928),(1629,9445840978806006530200),(1630,38386973855493775927328800),(1634,968374535333134468),(1636,37783433354935644885319712),(1638,28412966863738020437475350),(1639,28412966809694825110355993),(1641,14020088513050473668653),(1642,1441249191900184608),(1645,38388006873149807557795872),(1646,1148555359906676919),(1654,140753059356825),(1655,1873612350461542432),(1657,140753999110373),(1659,3121493),(1663,34155954870289456265691158),(1664,217707194990636),(1666,1819487788119474205),(1667,10330415389651463372805),(1668,218254266122244),(1670,1062977070778040516),(1671,125358352932996),(1673,1112516666678870180),(1675,131956697178221),(1676,38388006841633956350369812),(1678,1711498158918287452),(1691,12987016787980898795549),(1693,58035006949893827085934615),(1694,17181630677),(1698,279807093712985204193264795680),(1699,277325772619590373231521382449),(1705,217709342736460),(1706,37480131907821365579317276),(1709,38387490413869084560539692),(1710,140202431127709),(1711,945889557857517472536567668761),(1718,123323420617480157859676189),(1719,140204511576257),(1720,213856219611140),(1721,14093884491596093415511),(1723,12987070831177568067609),(1725,38388006967746293205008422),(1726,4132331908230449299472),(1727,84628017354219986402648089),(1728,27808430166941764950343700),(1732,83569393541149),(1737,1842001386330562566),(1745,124825465155388385798840342),(1748,1107986125592977431),(1751,106390084249001693230407705),(1754,1044935730676490404),(1755,1035945576267300947),(1757,12282331268),(1759,1535796200598241372),(1765,106115557081140),(1767,14020088513048594620445),(1768,1135012671898640540),(1769,12618036868861837647879),(1774,8681151112015502413105515372740637),(1775,1139538264443338925),(1776,13208364209916567396390),(1778,38387195238940657437827097),(1784,954848893111279751),(1787,126035128867289459990429732),(1788,139101174472878),(1790,77380661402831873436532908),(1791,9298194926832661831741),(1792,138548934615101),(1794,37480131907821365780660252),(1795,140200014921881),(1801,16175079577),(1806,9445881522749001416894),(1809,1837530776884428881),(1812,116561924366473),(1814,38388006895683750760792096),(1815,4685909893919564873760),(1816,1396163717401862163),(1817,1396149973036507155),(1818,123323420671532149682921504),(1821,314466089898014508338383159316),(1822,140202699579596),(1828,140202833797303),(1831,14094708658021262041135),(1834,12987016787981436035104),(1835,111225861386506744800010320),(1837,14020097521898996146236),(1840,1711436584052023325),(1845,4132476041012858945552),(1848,38388006895683748143300637),(1849,8265145769249046364316),(1850,123324453689200277686329425),(1853,886461786031288140784654999584),(1854,841829755485587614731245502468),(1855,886471457437845056170932953120),(1857,38388006895679900658098201),(1859,13134568226422474448964),(1860,37783433305411991298613273),(1861,881516070503235683983752314957),(1862,115465402853049207104331808),(1863,126035128867289459990233148),(1866,14610325754071686414352),(1869,5111771402567281864138860839272596),(1871,9408979022454189686972),(1875,37783433336941040001228877),(1876,17114759409),(1878,73752887684684622807072900),(1884,37176867309135595300978710),(1886,1616826354777866278),(1887,1824027674583752780),(1888,1783495277937418316),(1891,120960709206164),(1893,29319919527907518755242016),(1894,140202162446514),(1895,12987070831176427241489),(1896,12987070831177568362525),(1897,972863841443676296),(1900,38385793119740276307787798),(1901,8560325178182897877156),(1902,4612194975767178092576),(1907,38387896273767753061204000),(1910,1148557009711145135),(1912,1148552061573202136),(1915,16174760113),(1916,130307430326404),(1917,309517653216830649460676886550),(1919,16175079448),(1921,13023815693936053395461),(1924,9799082121),(1926,1107989974220161199),(1929,37782510923150869070585881),(1933,37783433354953239218593817),(1936,38388006967746293205024828),(1937,140204108947672),(1938,972894631594852500),(1945,13208422760010325221414),(1946,3837386685925652897799),(1947,29319919527919614859411478),(1949,314474552415622775944287592494),(1950,1148557009173881015),(1952,139104731463873),(1955,34156139369260889183625233),(1957,74357424381469331744276614),(1960,118757524643975),(1961,2400525),(1962,139101174472756),(1963,3320792278522472734741),(1966,309514329740872988338164072470),(1970,314474553079768606944965091376),(1971,1837521980522930254),(1974,14020097521897586565149),(1977,139102651064513),(1979,140204511600823),(1981,16175079639),(1983,314473646385435442613838397520),(1985,140204712902846),(1992,17181745335),(1993,13134590746619634556964),(1995,4612122917624860639254),(1996,12617964804669589348377),(1998,9003002018649834406021),(2000,1787975784867209222),(2001,10330613566177009647636),(2004,12544222866020157857817),(2007,37781330218940160975044630),(2008,1824004580007124998),(2009,38388006967746293205090369),(2018,140202162692289),(2019,14020088508101866258515),(2029,19647332235249081641074710),(2031,127558450086081),(2033,8322211925),(2035,17181450397),(2036,999917329071644804),(2037,93091900179186579986096153),(2039,140204108947669),(2043,12987016787982039588881),(2044,9076798001593970188423),(2045,869298093988085920),(2050,752184710319382660),(2052,14020088508101261893661),(2053,17114833112),(2054,37782363340203724858834988),(2058,11437553318590417354774),(2060,93696436884977388666396697),(2061,1135039063399170237),(2064,123622995615113317506555912),(2068,14020097521898996146268),(2070,972895727280881800),(2079,127557644509337),(2085,96718677692073663508422681),(2086,633893309312483261971052683365),(2087,15237433991081509568534),(2090,13134644792563942072388),(2094,38386715538020300621275180),(2099,15237433991081979469849),(2106,38388006895679900456771609),(2108,140204108947609),(2113,125358017388679),(2119,140204108947671),(2120,140204109005025),(2121,115457101809203891151839319),(2123,14093884498193632993367),(2127,59243416400319521383055493),(2128,140202833780893),(2134,131957302001805),(2137,9445746396616225054880),(2148,16980558065),(2154,1396149423549374502),(2166,17114587340),(2167,84122774061188),(2170,13577312602188096593959),(2173,314473646385412920766806753312),(2176,38386900045993434027507756),(2181,1585320401457225760),(2187,1080983215097413656),(2188,16980517047),(2190,33551565517748463147728900),(2191,191870819483724),(2193,8892375562212759486488),(2203,2140065532221906542598),(2207,16576921702),(2212,954848886466486293),(2216,1783478785128718412),(2223,3763541157889266212870),(2226,14093884498193834369086),(2227,38388006967746293205024816),(2230,103367843486942513972305945),(2234,7969961814378463568008),(2239,1315079681447600149),(2243,4612122914324849532953),(2244,11806353092076257017881),(2248,38387453493357689371549721),(2250,38388006967746290789048373),(2259,14093884496543895789647),(2262,14020088513050138288205),(2265,16510656728),(2270,14093884498193834369118),(2271,11806479219254303899693),(2285,1012738319093439253095324467204),(2290,14020088513049668362285),(2294,14020088505352482988085),(2295,14093884496544365289527),(2298,13134824936549372452965),(2304,7305658333200229924999),(2309,1711436585126035507),(2311,9445881521098123124919),(2315,106113677393944),(2316,12752183431),(2330,1153045212618539196),(2331,12282331286),(2340,12282159236),(2357,106115154198660),(2358,12819292332),(2365,9445872482560639369389),(2366,11363649248705133297709),(2373,83023128215684),(2377,100615448576132),(2378,1842018978516606982),(2379,14093884496544566591535),(2385,8560325178182092259462),(2403,5111761501465224958596606862622853),(2405,135252212596911),(2406,93997672215712058747043860),(2414,132506722246872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2261b7814d0071 0x22204cc69d1955 0xc8a044c75f0eee 0x82207bc0011016) (w 0x1a5c1b78a2d029a 0x28bc1e980bb13b2 0x3dcc50a8a310002 0x8241e5836682ef)) (q (w 0x46cc516814f0002 0x6fe0008a2f0eee 0x22408e85f113b1 0x5dc3448a2d0072) (w 0x7840df8a0307a6 0x28bc3bb8f73142a 0xe63af8a310002 0x289c7a080031429))) (q (q (w 0x1ddc03d851f0072 0x451789c10026 0x46cc51640039462 0x28d40018a3300fa) (w 0x4c3bb807b0a3e 0xe5188001145e 0x2aac219846b0b85 0xb3444f815111ca)) (q (w 0x10443028a030796 0x31e400e80d12096 0x263c4938f2511b2 0x25343e1842d0426) (w 0x1a5c5168d17007e 0x28540f0838f1dba 0x17f427d84ed1f8a 0x41208a2f1382)))) (q (q (q (w 0xe68058a331462 0x289c3d880f71429 0xc8058a330072 0x6244e0801300f6) (w 0x2ec35983888007 0x39a009c6cf07a6 0x1a2400940398286 0x3640f789a88027)) (q (w 0x4c501814322ea 0x25c5198b271456 0x15343bb851f146a 0x29c50a81371076) (w 0x28c43528a2d0d12 0x3232009c001145e 0x27e454989d901a2 0x22401c8a028113))) (q (q (w 0x15744d48ab7144e 0x262c5158c7912d6 0x345c8f68023131e 0x1a24009900b1466) (w 0x28bc5188a15145a 0x403d86a51076 0xc09b80a70a9a 0x4e1c686568007)) (q (w 0x9ac329847f1c51 0x9d417586b7043a 0x22629780028073 0x101405ac0b5144d) (w 0x36624a80bb854a 0x1a7c51c854925b9 0xa9406c8a330f62 0xc03d89c10176))))) (q (q (q (q (w 0x46c0ba407b8112 0x1d1409e86b51e96 0x1a7c41d8bfb0f26 0x409b854d0eee) (w 0x29ea001c00300f6 0x3554702847b08ea 0x11d42378a7a80f7 0x11142ea83788113)) (q (w 0x447c2cb40bb8f36 0x22623d808881b3 0x3f8c2ac85cf01b1 0xe34070884a81cf) (w 0x1ec45080d903b6 0x239c480407b8112 0x10240ee84c7031e 0xb3473d90f52312))) (q (q (w 0xbf46f0913707aa 0x2364479895312d6 0x26544cb89990892 0x156c6b98379133a) (w 0x39c048807b0f42 0x188c04480a31fc6 0x1e7c397407b8d9e 0x25243698a5f1316)) (q (w 0x188c3518e8714f6 0x27b44338d068113 0x2247ab889501e6 0x57a044c6a30422) (w 0xe34554409183fe 0x12ec58040a383c2 0x20fc20840d98c2a 0x2a142ec8a7281cf)))) (q (q (q (w 0x3fac44388ad088a 0x24207bcfe3071e 0xb4045409183c2 0xaac5d58a8f01aa) (w 0x3b640ca88bb0962 0xbec093901907a6 0x1ef2016c79b071e 0x22e3cd8c9f0ae2)) (q (w 0x27208dc58b0499 0x10645ce409d91b2 0x1f820a1c41f05b6 0x2c0c00941519872) (w 0xfdc0e5401383b6 0x17c493e86b082ef 0x228446881291756 0xbec0ed8c4b22a2))) (q (q (w 0x13620c4c5cd0b92 0x86c05680350872 0xd6174864f00ea 0x387203ac6a11521) (w 0x154458c40ad9002 0xc7a0c7c1db0b1e 0xbec0c488a101d6 0x6262e685c9071a)) (q (w 0x2dcc358879f1849 0x4a468041959142 0x3b2c7ae879f059a 0x4052094cedd1972) (w 0x7320dfce5b182a 0x1bc0608269057e 0x344c017852d022e 0x98a060c3150a22)))))) (q (q (q (q (q (w 0x10f4326826b200a 0x37e420980c10a36 0x1d243a68acf0faa 0x1d8c40b81430f1e) (w 0x163c62840c18d3a 0x173c87d41178736 0x45c4ee89e513c6 0xc3428a330f36)) (q (w 0x73c51581cb8002 0x295c7898a1283ff 0x27445358a4f13d2 0xc920ffc00303fe) (w 0x283a109c32110be 0x84c4dc421b93d6 0x3b9c159821b024e 0x1cec3998c79030e))) (q (q (w 0x173c65e893b1082 0x110c51586850c16 0x6c40d9803700aa 0x9ec188837b001e) (w 0x108c16d825b04a2 0x83c1118a3507d6 0x34346898ddf0f9e 0x14343a4874b0e9e)) (q (w 0x1a7406088ab0aee 0xc5148557039e 0x15610681ff102e 0x1f24249802b00fd) (w 0x732015c50b0626 0x146c27880cd02a6 0xe9c6fc823f0056 0xedc3fd83eb0846)))) (q (q (q (w 0xb0425b402b88c6 0xc5422c824f012a 0xac4b18469035e 0x431487630006) (w 0x8b2015c81701ea 0x1f9401783cb24f6 0x2832017c799035e 0x1fe000826f024e)) (q (w 0x149403f8e571461 0xe9c350831309c2 0x25ac01787d50fa2 0x24bc49a8a85157a) (w 0x98451a85cf0c12 0x205c20087630056 0x431480031452 0xae3c386870d0a))) (q (q (w 0x54c12783c90cd9 0x1eac00580090316 0x2e4b184690882 0x41378d7f1419) (w 0xbc87d8a30805f 0x173c304893b10da 0x30ec4e8407f8802 0xdf43cc807f1422)) (q (w 0x122424386f703e2 0x73c000800b08c6 0x205c0018a290f6a 0x11041db822c8017) (w 0xac00582610066 0x50c40b80f5039e 0x8b2005c6850ec6 0x258c3618489018e))))) (q (q (q (q (w 0x9ac3a4874d159e 0x205c00587630f1e 0x2e4ec87630286 0x59a015c3150ced) (w 0x21b40178a310d9e 0x28a42e786091276 0x30ec50940338006 0xdf4350803313a2)) (q (w 0x146c0d78bad0fa2 0xce0018a290ec6 0x1141f585730399 0xedc0f8800d008e) (w 0xa42208ef900de 0xcc3a68be4801b 0x2c015800d0a36 0x1d8c0e7868513b2))) (q (q (w 0x283a005c8170802 0x2702006c9cd1afe 0x28d4015c6130e62 0x24bc436802f001a) (w 0x2a019c60b1276 0x15dc26e855700aa 0x28ac34289d90066 0x100400181ff1452)) (q (w 0x32005c1cf041a 0x24bc436802f0056 0x362e786091276 0x1bdc3aa846312c5) (w 0x6d411e82c706a6 0x50c211880f1bf2 0x4c4407402f87ce 0x1b3430e8a348067)))) (q (q (q (w 0x47423e81b5096e 0x2ba4305892f0066 0x4455802f0aee 0x205c3c783e7039e) (w 0xc51487630ef2 0x72c51a402f8d0a 0x28ac0e7802f008b 0x137410685570016)) (q (w 0x3451a400b8006 0x28a451589d90d0a 0xc1068401039e 0x205c019878e805f) (w 0x1de400185570ec6 0xcc0228a2a8067 0x2c0dc81bb005e 0x7d4005c1cf041a))) (q (q (w 0x270407084fc805f 0xce4ec8a35142a 0x2e0a017c1cf005e 0x11606c836d00f6) (w 0x1e3c4558687145a 0x451785cf0ef2 0x35b400b91da80ab 0x24bc1948acd02ca)) (q (w 0xce41b68bab10ca 0x474070838d09aa 0x5e2e780a30242 0x1a241e580ed1459) (w 0x1543c580170e1a 0x4745178a310d9e 0x1ed43bc80010146 0x15650a89c10b9e))))))) (q (q (q (q (q (q (w 0x73c4ec81f5146a 0xbc00585570ec6 0x2e51580031452 0xbe4ec8e711469) (w 0x1be51a85cf1451 0xbe0018a33005e 0x2e515800b039e 0x73c00681f50d09)) (q (w 0x10040018a2913b2 0x3651a800b13e6 0x270400b86870f25 0x450a8a2f1462) (w 0xcc51a80178ef2 0x2c0e789d9001a 0x28ac3af80031452 0x2c0178a2a8017))) (q (q (w 0x40fc501400b839e 0x1a144c980130d0e 0x289c36781ef1352 0x173c50a8a2f1462) (w 0x451589d9014e 0xc0058a29010a 0x73c515802f146a 0x280c4328d7e8017)) (q (w 0x364e081d50056 0x24bc7fb835d1351 0x205c3c7868706da 0x1de44e085cf0ebe) (w 0x45178a31001a 0x4c02a80168027 0x28c44e081d5001a 0x28a44ec875f145e)))) (q (q (q (w 0x28ac51a80010006 0x28ac4ec8d89005e 0x1de412c903e801b 0x34447881728027) (w 0x76c1c6805707a6 0x5e0018a290b9e 0x289c00b80131405 0x28bc5188a3515ae)) (q (w 0x27640538a15010a 0xbc00080031452 0x28ac4ec8a1503b6 0x2e005800d014e) (w 0x2ba4366868704f1 0x3cf42ab85c70f1e 0x1dcc5ef920f100a 0x363d387ff0ebe))) (q (q (w 0x4e1fd89250939 0x8cc4508d051875 0x2a1c49d83451a6e 0x2194436857d19fe) (w 0x75417d8d7f024e 0x341ae8684802f 0x5c50180130ffe 0x27044ec8a2703aa)) (q (w 0x1dcc0008a2f1462 0x21400587ff0ebe 0x1e42006c0031452 0x1d7c3b9800d15ae) (w 0x28a4042800b0ffe 0x3372006ca2b0006 0xc3418784271256 0x381c1fd813b0eaa))))) (q (q (q (q (w 0x2702009c0010b8e 0x62200bca291e26 0xe6c5168d1704e2 0x117c0ed8a310b1e) (w 0xa82015c0a7142a 0x3b44094893101d6 0x28a41b08ad70056 0xbec518858f0736)) (q (w 0x5c0538a1503b6 0x28cc4ec800b0006 0x1a1408b4017801a 0x35bc0ec879903ea) (w 0x263c320402b87f6 0xa8414788d11262 0x17242e6802b142a 0x28c42c787dd0b8e))) (q (q (w 0x1a015c1d501c2 0x21d4193819d0036 0x4940bf8c7910fe 0x24ec39a879f0242) (w 0x92c7448f5d0c32 0x3840ea802b1aee 0xe6c0018a291382 0x117c68b40078b1e)) (q (w 0x2b5c4988a8f02d2 0x76c2c7871d0c0e 0x1c00980a7142a 0x28cc4ec80171406) (w 0x1e515800d0016 0x319a005c0031451 0x1a74505800d891e 0x1d8c5ef87971426)))) (q (q (q (w 0x450685fd0a9e 0x29c4e04013903e 0x8c0034017942a 0x6e5618b04800f) (w 0x453181d1143d 0x1e6434290fa8057 0x11dc3ea81cf0402 0x173c1dc85bd102e)) (q (w 0x1d8c5148a2b1466 0xbc5758fe6805f 0xc0038a150056 0x29040e88a168057) (w 0x28a47f180070056 0x744533402b8006 0xae003802b1442 0x95a017c83b1da5))) (q (q (w 0xa5c27485dd023a 0x24bc1e086072216 0x6344c9836d1352 0x173c0f086cf1fc6) (w 0x3a019cde51406 0x52c2ee8aab05ca 0xf2c45780ed023a 0x16f40c680330e1a)) (q (w 0x280c2e781e10d9e 0x1a2402240339bca 0xca022c5cf03c2 0x1de40228a2d0d3a) (w 0x28ac3b18de51406 0xb74132403382d6 0x2c2022c69d0e42 0xf9404690ad13ea)))))) (q (q (q (q (q (w 0x26a41e580ef03d2 0xdf42e3857b1fb6 0x2ac417d8127042e 0x1e9c3ff80c9086a) (w 0x1d8c2008a351406 0x28a400380330b7a 0x15601581e10006 0x15ec0dc835f1351)) (q (w 0xdf4856897713ea 0x257410b88ab12c2 0x1ffc06484351562 0x1543bc8a350f4e) (w 0xac01985bd0ec6 0x28ac00380031452 0x1cc01a81a88057 0xac51940338222))) (q (q (w 0x2c4c083802e8057 0x28a47f18ad91382 0xbe001802b000e 0x273c083855302f9) (w 0xae003802b005e 0x28a4017cfe3144d 0xae518802b0006 0x128a01ac10702f9)) (q (w 0x11202ac45b0342 0x2f1426d864d1e12 0x2b3c859861f0d7e 0x68411f87490e9a) (w 0x15432389870132 0x153c58988150b6e 0x28cc003851d1556 0x28a47f18a270056)))) (q (q (q (w 0x202c7f3402b8006 0x10f401392c6808b 0x49aa013c1110446 0x3c242554055915e) (w 0x79202bc2f1035a 0x49c8b681610692 0x1ee2e784eb05f6 0x280c457805700a9)) (q (w 0x11c47fb89a900f6 0x31e45478c37163e 0x26544cb899b10da 0x173c50a9097133a) (w 0x5ac51586cf0f36 0x156015800b000e 0x15e50a80451469 0x364a02ac00700aa))) (q (q (w 0xe3c5f7859d0f72 0x1fe94985a080f7 0x10f42bb80750ca5 0x1a74013c0270446) (w 0x13ec3da8089145a 0xfc78484a880eb 0x28b2044c5ff0d0a 0x1d43438689004e)) (q (w 0x1fc00888950112 0x237c03d8a03115e 0x1c8a888a108c2 0xac1c784fb0f6a) (w 0x28d42e685c903c2 0x8dc005816b0b9e 0xac02a838f03c2 0x280c7c88a2c804f))))) (q (q (q (q (w 0x1f748ca80431046 0x1d61c784010f6a 0x39406a8dd30c21 0x745f7891f1276) (w 0x127a00ec1e1071e 0xaa416982730f3e 0x412c2088dd309d6 0x236463c8a8f150a)) (q (w 0x78449d8931125e 0xca03dc01d071e 0x7a4457807f1e12 0x15dc01587b5000e) (w 0x74501807b0c0e 0x5ac4d48075146a 0x100400580270af6 0x1540f0802b071e))) (q (q (w 0x2b6200eca311456 0x2702013c01d09f6 0x1c00e8027006a 0x2f147ce8d0e803b) (w 0x207c30f8c890e9a 0x16c42a78763040a 0x28542a7881f0d96 0x293a013c007003a)) (q (w 0xc52491952142 0xac003801d0002 0x406460a808a8067 0x299455385d30baa) (w 0x17f40c680010c7a 0x46541ba4055871e 0x16c42a784fb00aa 0x9c003801d0066)))) (q (q (q (w 0xf3c59040338056 0x3ecc7908d7b07aa 0x3c8c5168a350422 0x5ac1c78a0314b6) (w 0x153c3b1802b0066 0x42a013c027003a 0x1c01389c10ec6 0x774016401d803a)) (q (w 0x49c55380410ba6 0x7600e8a30804f 0xb65158081144d 0x40058057145e) (w 0x5c00e802b000e 0x15605a8a2a8067 0xac00e80330f6a 0x155c52d89c880af))) (q (q (w 0x18b49514075937a 0x263c0368c4918f2 0x29b40f186751352 0x234448b88310b3a) (w 0x34406e80f11f42 0xbec11d820b09fe 0x161c271838f0676 0x40c21d822880f7)) (q (w 0x25dc0e3819b00d6 0xfec2d087550eb2 0x208c0f38e070276 0x1ec50183170ef2) (w 0x28b44e087610d3a 0x1ed40038001144e 0xac0198401003a 0xc02b8a291456)))))))) (q (q (q (q (q (q (q (w 0x427c877407b82d6 0x34410781711892 0x1b40fd88cb1f26 0x10b44d48b29128e) (w 0xabc01f8f471312 0x1a2451389c10b0e 0x1c0b5807b0d46 0x28ac0158033003a)) (q (w 0x1e00180571452 0x148a00ec77301f5 0x28c2015c525025a 0x3da003c023000e) (w 0x1ec42bf8591024e 0x1cc2d480b28047 0x1de465d403380d2 0x15e0938a8a807f))) (q (q (w 0x2a1430e83e9209d 0x14bc00340698b9e 0x5dc2cd839680f7 0x1fe78482f504d6) (w 0x322c4ce8d5f1455 0x1ec80c88c11186 0x43b405640898016 0x16f474f408b8796)) (q (w 0x2ff44f1808d86fa 0x1d7c176808b0be2 0xdfc532913f03c2 0x40018a5314c6) (w 0x2560058127000e 0x9f43d6877b08d1 0x1fe46fe87f70dd2 0xf442e385c90b9a)))) (q (q (q (w 0x15c3d283cb079a 0x2c093800703c2 0x2ff404689d88133 0xbb40f0808b0be2) (w 0x28d43b98a331456 0x49c03d80070ec6 0x442c5b9408b8016 0x2b41a48c650b8e)) (q (w 0x2eac54288d71276 0x11141e583cd07a2 0x219c432886b10da 0x1c7d1809900ae) (w 0x1dcc0f0800b024e 0x3bb4639886e80af 0x45243b9875f0ade 0x290451c8a4300ae))) (q (q (w 0x1ec00380950116 0x16cc05940578112 0xb8c161886b1aba 0x5545498bef116a) (w 0x37f2045c38f024e 0x2362e385cd1572 0x8d448f809d0151 0x333c2948a7f1082)) (q (w 0x11a423581e5011a 0xf4413b8d5d011b 0x3ebc43c8f970796 0x28ac51789d903c2) (w 0x22c07280e101aa 0x40038a350ee6 0x1ec1c7800b024e 0x9dc22a808c8117))))) (q (q (q (q (w 0x39406a83cb07a2 0x1dcc7d788791f2e 0x28e452181e10122 0x15c1c7808b147a) (w 0x224093807b000e 0x15e50180010016 0x40643cd81471175 0x2f645194089871e)) (q (w 0x28d2045c057144e 0x2bec778874d0112 0x1a7c00587630a9e 0x22c513807b000e) (w 0x1e3a02bca0300ae 0x1a7c02b8779172a 0xe3c5844057800e 0x1ec0058a031fc6))) (q (q (w 0x8c3c1408980ae 0x15c5018fe3230e 0x8e044800b00f6 0x219c2058da902bd) (w 0x18ec516408991a2 0x2eac5ee84810652 0x3f8c1c780e90112 0x22ac03d800b00ae)) (q (w 0x1c34f878f0e8e 0x28d2045c0230ef2 0x1a7c01f408d9eee 0x7dc2a3872c807f) (w 0xfc4d484d705ea 0xc3ee87b10aee 0x15c7f181550002 0x1a7c3c787470016)))) (q (q (q (w 0x7740118779000e 0xfa02bc07b0116 0x1e3c3a08057011a 0x55400180230ef2) (w 0x102011c0070d3e 0x204c5198a03024e 0x1ec00580070046 0x74c0138a08807f)) (q (w 0x1bfc519803f03c2 0x8c40d881300f6 0x201c51a800b000e 0x28ca013c0070046) (w 0xfe00380231026 0x20c43aa80110ce5 0x351a020c38b06aa 0x23644cd8411234e))) (q (q (w 0x2104294891f1916 0x24407280d503ca 0x16ac2c5824b0f36 0x173c12283cf071e) (w 0x484092804080af 0x1de437f8057023a 0xf2c003802702d6 0x1ec01f85cf048a)) (q (w 0xfc8c38a270016 0x8c40d8a2b00f6 0x444019400b800e 0x154457807f2492) (w 0x2c0e782e30586 0x1ec34f81550006 0x8c40d8813100e 0x28d40138779000e)))))) (q (q (q (q (q (w 0x2e0038023100e 0x28cc5138bd91455 0x19fc51640239fc6 0x1b6c2228150804f) (w 0x31dc3cb40338baa 0x275201fccf30e96 0x40fc5094035806a 0x1e6c0d3404193a2)) (q (w 0x1ba02acb3f071e 0x1cf451940578006 0x2c4e0406f800e 0x1d3402a8a3480ff) (w 0x1d8c003869f0f26 0x2b6402b806f00f6 0x23fc01a40558016 0x1044e0879b207e))) (q (q (w 0x1ec02b806f00aa 0x2c003869f15b2 0x2b640038385144e 0x3bfc51540358016) (w 0xd601a80070016 0x454430384c90c05 0x33dc15740419206 0x3f8c21786ad0d02)) (q (w 0x173c48b802a80ab 0x28b451a84ff0506 0x5ac003869f09c6 0x82c07880dd0632) (w 0x2c5148fe30b0e 0x1c01380350006 0x3a52005ca2b00f6 0x313c10581e31f42)))) (q (q (q (w 0x173c01984470892 0x138c37f879b06ca 0x1547f1838f0b0e 0x2c0038a2b00f6) (w 0x28d40018a29006a 0xbbc501402782d6 0x1047d08e070892 0x245c49880f114da)) (q (w 0x138c37f86610416 0x1ec02a8fe30b0e 0x1d1c01a800b1456 0x9c517869f0c42) (w 0x28a4000807f000e 0x1c03f8e130006 0x1b542e887e08007 0x199c5908668800f))) (q (q (w 0x28cc0e08a148017 0xae2c58c8e804f 0xc1f087770841 0x1060018574806b) (w 0x18c1fa40559382 0x15e00182df047e 0x3772037c3711461 0x37c061886b0b1a)) (q (w 0x302a03dc1e1024e 0x132c20b86590486 0x1a741108779060e 0x204c01f407f8006) (w 0xaf432c403f8d3a 0xc1c26585c106ee 0xc34e82210ef2 0x28542bb84d08117))))) (q (q (q (q (w 0x1b3c5018de502b2 0x28c45178a2b13b2 0x8ac04580030002 0x15434e803f09ea) (w 0x28cc5ec83ed1452 0x3794501403f8006 0x32ba045ca2f1456 0x171201fca33007e)) (q (w 0x2360018f550916 0xa9a048c3a30ca1 0x24f204ac2470202 0xc04a40998006) (w 0x28ac0e48a28812b 0x1c9a04ec00313b2 0x90c13182670572 0x2b61f68a288147))) (q (q (w 0x374480d87231db5 0x344c3288113086e 0x122c3cb874b040e 0xc14110869d2366) (w 0xc000803f0f6a 0x10dc80d86508163 0x1ed418285a3074a 0x12205ac003007e)) (q (w 0x1e5c245841b0576 0x122060c0030f26 0x31e15d8dcb05b6 0x44c19a80570169) (w 0x3c02082e30586 0x8ac1828221012a 0x3352020c0030d3a 0x37444358edb11ae)))) (q (q (q (w 0x2d4068811302be 0x1ed4093808b0c1e 0xdf40568001007e 0x16942a7804100aa) (w 0x1a7420080b10442 0x1052020ca030006 0x2ab202bc0030b62 0x28d44ec80690b9e)) (q (w 0xfc50a801d127a 0x2b402a81270082 0x2c201fc0030442 0x88404a800f0182) (w 0xc34e822b060a 0x401f8a2e80ab 0x3c0638a1a807f 0x2542d2822b0a9e))) (q (q (w 0xc14110869d00aa 0x280c020803f0006 0x1ac951403f80fe 0x76c7164041801e) (w 0x161c2e783d30506 0x311404840559fc6 0x88413583050526 0xfc513407f8006)) (q (w 0x16c36782d88123 0x342445390210472 0x3b0475f8f67111e 0x1e8c45490d51d1a) (w 0x161c2c283a106c6 0xb1204ac0030502 0xc5888a8f1a3a 0x18cc26182f8815b))))))) (q (q (q (q (q (q (w 0x318c6d791ef1c9e 0x234445d8931132a 0x38b471785d1015a 0xf4c1be83830726) (w 0x1e6c11081e119b6 0x160417040ad8006 0x3ea44858c4a8163 0x2a478180191caa)) (q (w 0xd040b2811f0246 0x312a00cc58903c2 0x21b446b893b1caa 0x660f0801910d6) (w 0x5a054c72304d5 0x244307805580aa 0xc34c82951452 0x2d651889c11406))) (q (q (w 0x306001831b0905 0x3c08780290b45 0x30477b804904d6 0xc11083050752) (w 0xfc4178a328053 0x260c146920a8093 0x41d40348ccd07b2 0xc093879b0b9e)) (q (w 0xa461289da80d3 0x46cc3cd83d30aae 0x88475484ef1486 0x1a640aa85fd060a) (w 0x28d2014c003007e 0xc147548587015a 0xa2c00180290d32 0x28c450180b50092)))) (q (q (q (w 0xfc18280b08053 0x1a944e040498006 0x2447f18a29015b 0x1a4467780ae8163) (w 0xc2415380d102da 0x137c13d82f70106 0x1fc13382b7009a 0x104004806504d6)) (q (w 0x1bfc00083050d06 0x8842c380290802 0xdf44e080030d3a 0x1a7427780492366) (w 0x2c4001803f0442 0x1a7402440098122 0x9ea024c0030442 0xadc026804f0386))) (q (q (w 0x9ac03f82670572 0x124341804100ca 0x418282210d3a 0x1060048003039e) (w 0xb741d48f0904d5 0x13bc3c983350aae 0xc14110869d0092 0xb0c026c003007e)) (q (w 0x17f40048041080e 0x196c4ec4009802e 0x1f2c18e8653085a 0x1bfc2fe87dd1046) (w 0x106001837d0802 0xc024831d1465 0x26a454f8dae809f 0x17f4027804d0d0a))))) (q (q (q (q (w 0x2401481550dfe 0x136048804906fa 0xa9c06882911465 0x10441e388d90612) (w 0x374476d82c90526 0x13451a8bcb0cf2 0x1e3c1be80910082 0x88434e804909de)) (q (w 0x7842008001060a 0xc01f80090052 0xc7441140419406 0x65a026c003019e) (w 0x14040cc887509ce 0x31444ec86631136 0x263c43f8155046e 0x1e6c3df89891652))) (q (q (w 0x22a400385cb099e 0x1efc4c18abd237a 0x23433c8a330f36 0x1f74367804d142a) (w 0x24437f85fd0c56 0x13bc455804906fa 0xc01f869d0442 0x285400e8a34800f)) (q (w 0x1040008a2f000e 0x1e50180090052 0xa9a004c0030535 0xc15a401d8006) (w 0x10600182e08053 0x3e2026c0030225 0xc084404f8006 0x20e001811480ff)))) (q (q (q (w 0x852046c003048d 0xc5be40af8006 0x2d600182fe8163 0xc12060c0030605) (w 0xc18340c78006 0x33600183088193 0xc7206ac0031ea9 0xc19540d98006)) (q (w 0x37e001832e81bb 0x89a070c0030661 0xc19940e58006 0x3ae001833481d3) (w 0xa12076c003066d 0xc6e540ef8006 0x3d6001835881e3 0xdda07bc00306b5))) (q (q (w 0xc1d440f98006 0x40600183aa81f7 0xeba081c00312e5 0xc1d841078006) (w 0x42e00183bc8213 0x60a087c0030789 0xc1eb41118006 0x45600183da8227)) (q (w 0x112a08bc00307b9 0xc22641218006 0x4a60018452824b 0x126a096c0030915) (w 0xc25941318006 0x50e001839e8277 0x13ca0a3c00309dd 0xc27c414b8006)))))) (q (q (q (q (q (w 0x54e001851282a3 0x14620afc0030391 0xc14a41618006 0x59e001853082cb) (w 0x16fa0b4c0030a65 0xc29a416d8006 0x5de001853882e7 0x14fa0bec0030a75)) (q (w 0xc002417f8006 0x60e001843e800b 0xf7a0c4c0031815 0xc086418b8006) (w 0x65e0018568821b 0x15aa0ccc00303f9 0xc2c1419b8006 0x69e00186388343))) (q (q (w 0x1f020b7c00302dd 0xc27a41a98006 0x6be00185ac835b 0x169a07ec00301f9) (w 0xc08241b18006 0x6ce0018b60820b 0x33a0dac0030851 0xc0c040cf8006)) (q (w 0x70600185428303 0x8820c9c0030325 0xc1d941c38006 0x726001848c838f) (w 0x1a9a0e5c003077d 0xc02541cd8006 0x746001821e8097 0x862030c00300c1)))) (q (q (q (w 0xc22e41db8006 0x7c6001823083c7 0x97a0fac0030d05 0xc26541f78006) (w 0x7f6001841683f7 0x5120ffc0030be5 0xc30641458006 0x81600183c28403)) (q (w 0x45fa103c0030cdd 0xc112420b8006 0x19e0018066841b 0x11ca108c0030959) (w 0xc29b42138006 0x4ce0018132842b 0xab203bc00300ed 0x51c45540038006))) (q (q (w 0x1c51542179036 0x2c442b3819e800f 0xd1c22488bb259a 0x85a0cfc127104e) (w 0x85e34d81c3007e 0x40346c04219800e 0x287a10dc2330156 0x864518421d8002)) (q (w 0x1ddc2a491b28433 0x8860678028843f 0xfc2ab81472365 0x1a111c69d0386) (w 0x4344e04225843e 0x1cd475e8f32821b 0x434003422798d6 0x67c164817a8453))))) (q (q (q (q (w 0x207c50a83d31806 0x138c1be80331156 0x28a40248a2f028e 0xe043cd80010d3a) (w 0x18ac0e180910452 0x8940038219007e 0x20c402d815a8067 0x1cd4669889d0156)) (q (w 0x2a3c41583431c66 0x234c1198235150e 0x103c33888cf11a2 0x1260ee887905aa) (w 0x2ac10d84451541 0x16e09384e31fc6 0x15fc94a84bf08c1 0x3b7448a80e70b22))) (q (q (w 0xb540ee83930d56 0xcb409a8d808157 0x2ac358805b1f62 0x49c2718fe31e6a) (w 0x16e0ee83cd07a2 0x1ce03985e301d5 0x1a055c1d71349 0xcc063869d16b2)) (q (w 0xfbc0fc81d8800f 0x1c50140338bd6 0x1d2c11e8658800f 0x290434d80bd01f2) (w 0x70c064803f147e 0x39205ec00703f6 0x9ec1b580e7829e 0x8f407c8a670072)))) (q (q (q (w 0x1a7407a865918a6 0x924064803f0f0a 0xe0400381fb0386 0x7d400740bd817a) (w 0x1c0e180c70262 0x273410b80748263 0x2b434e80a30262 0x70c19d803f0c56)) (q (w 0xe5a03ac00703f6 0x1e1433f8039029e 0x6346e88249007e 0x70c34d80a302de) (w 0x100400381fb03fa 0x47407240ad8f6a 0x38b42a883cb1e6e 0x28e452188190b9e))) (q (q (w 0x2b451b82170cfe 0x1a6c051816f031a 0x7f40e1803f147e 0x2f4003806103f6) (w 0x940548206815b 0x3940a481190062 0x19fc01c827b06d6 0x196411e80eb01ea)) (q (w 0x924064803f0d36 0x5540fe81fb0386 0x96003878500ea 0x3d4018cecd1045) (w 0x100406480250d3a 0x87c00380bd0f6a 0x940aa8222804b 0x3f4007403980ea))))))))) (q (q (q (q (q (q (q (q (w 0x1c0fe80c9022e 0x138c68c89e480eb 0x28c5258a690382 0xe434e82172122) (w 0x31c05e80ad004a 0x7f406881fb0386 0x36d40784025800e 0x285c34d803985e6)) (q (w 0x7ec0e1803f147e 0x285201fc025000e 0x1c0fd87850422 0x2892056c0250153) (w 0x26fc64d867f07e2 0x1d401c8a191436 0x70c34d80a30262 0x1c0fe80d103f6))) (q (q (w 0x28c4056803f004a 0x1de41084039842e 0x7ec01280391442 0x3e40184025800e) (w 0x1a7407a8659047a 0x1bfc0fd81c30192 0x1c3c28401004a 0x2441c08025843e)) (q (w 0x4c401282228063 0x7ec0e1869d0146 0x10744e84039800e 0x7f40688a290276) (w 0x4c40188091004a 0x42440e181fb0146 0x1c34e80c70072 0x28d42ca89d88063)))) (q (q (q (w 0xe484880311452 0x24434e80a300ea 0x7ec0e180c7004a 0xc60548025800e) (w 0x34ec40487291435 0x26fc4eb8465144a 0x28c50c813100ea 0x1de434e80f50422)) (q (w 0xdf401280310122 0x1c06481c303f6 0x7140c280b2800f 0x7a40a6808700c6) (w 0xc60038a2c804b 0x304033818901d1 0x7201cc14f0f0a 0x76060808303a2))) (q (q (w 0x29405080590561 0x103c04f8162807f 0x2a9446788650c12 0x1660f083d30196) (w 0x2cd449882cb0bbd 0x4472031c1e11b5e 0x2af4295840f1c9e 0x35c09188d91186)) (q (w 0x16449d892f1e06 0xf4c30384a71c76 0x356c346405983c2 0x3b046a388fb1692) (w 0xe4c1c180630986 0x784717879b19b6 0x16602c85d107a6 0x3fea031c5871c59))))) (q (q (q (q (w 0x9ec16d80cf03d6 0x3c0e8804080eb 0x27e0be81890123 0x882048c1c10121) (w 0x462050c0c1009a 0x33418881cb0222 0x28e06a80b5014e 0x10bc3568dbf1f51)) (q (w 0x76c03a40a58b1e 0x7442814075819a 0x2702054c025001e 0x18a056c69f02ca) (w 0x29740f0806387a6 0x2ce0038a1d1476 0xeec14580631465 0x78414540638dfe))) (q (q (w 0x1ddc3c986ff00c6 0x18e05680b10d3e 0x3b407481d11989 0x1ddc05880670382) (w 0x19c0318a0280cf 0x3a9c4988dae80c7 0x1e6c2d78b73128a 0x9404840b58c46)) (q (w 0xe4c05a80591352 0x3ec66d837d0706 0xa2c5198a2f0b0e 0xc42e386ff0002) (w 0x18c2e585d10776 0x2c43bb8793015a 0x3ec05440258d3e 0x1660f081df134e)))) (q (q (q (w 0x171c02c80251405 0x1a7c056806700c6 0x48640e08028804b 0x61c65c83cb06fa) (w 0x166064879b0162 0x38407781db1b75 0x960128a2880c7 0x1e6c1e98c2513b1)) (q (w 0x9437f8a330516 0xdac3d980528153 0x145c3ae80e5032e 0x171c270814f00c6) (w 0x38c06488ff1a32 0x1f7451d8a0b13c2 0x1ddc00086290162 0x2762029c0070f36))) (q (q (w 0x26c206406391fe 0x39473588d90796 0x94c14c8291014a 0x380433189d9029e) (w 0x17441dd82151406 0x270402980630b96 0x28cc145879b0cf2 0x27fc0b287930152)) (q (w 0x1a7c37f80b10eee 0x28c2012ca29004a 0xeec2c38a2f012e 0x2882029c0010062) (w 0x287450f8a170bf2 0x1c0008a3300a6 0x2c43bb8d3d0f22 0x163c03e40539452)))))) (q (q (q (q (q (w 0x944118052812f 0x27a012ca2b0fba 0x4742b0837d029a 0x27641e986cf0412) (w 0x2704501806f145e 0xc420385450002 0x285451481ad006a 0xd60128a290072)) (q (w 0x1ddc2a681050095 0x318c04a840a8097 0x21b458f8999023e 0x255455188d91186) (w 0x23a4282895912ae 0x15dc2c285d7112e 0x1b3c1138233031a 0xf4c0f08e2f0d12))) (q (q (w 0x1ce4228848480a7 0x5340f480872402 0x3c2402984a70b8e 0x78401b8a271352) (w 0x1b3c113822f0d66 0x27041e98a310d12 0x3640a880910096 0x1f7401a803100ce)) (q (w 0x9451487772192 0x28a40338a030162 0x12e50a8001145e 0xda44d4813d1239) (w 0x1a240a0856512ce 0x1fc81640538d9e 0xc41e98053001e 0x5940fb81370a9a)))) (q (q (q (w 0xa029c0b11452 0x14c501814524da 0x1ddc8648a311382 0x451780251452) (w 0xf4c35980188007 0x5140a792368033 0x172c2e880191406 0x276434486cf02ae)) (q (w 0x289c3478a2f0cc6 0x43240f08a3102aa 0xc400180010eee 0x12c0128a29006a) (w 0xf2c0734003942a 0xe0018a2a8033 0x15dc513804d1d8d 0x28cc517807d0bf2))) (q (q (w 0x960038001145a 0xa7201ac04d1d59 0x2762012c003004a 0x28b45198a2f012e) (w 0xc14e8001000e 0x115a012ca2b004a 0x37c408a854108ce 0x2402087550eb6)) (q (w 0xfac0db81bb03b6 0x28c5aa84230856 0x29c05880011fce 0x3dcc40b80d50eee) (w 0xe5148003004a 0x8f412180f9013d 0x28c456c873c804b 0xc28f83811466))))) (q (q (q (q (w 0x40458a148097 0x12e02580030676 0x1a7c4098ced2245 0x84c0f140539466) (w 0x14c4e68a0f222e 0x1de40454053944e 0x451990c9142a 0x49b41a9406f8006)) (q (w 0x3243bc8025028a 0x1bc5338a0f00fb 0x147c1c0804b00a6 0x446450240538006) (w 0x12c0298a33147e 0x12e001851f0702 0xd6003801d0069 0x14e2c7816d1371))) (q (q (w 0x2a3c0b48f6d1371 0xc2e78b3f132a 0x1d3c01a8053003a 0x2c434f87930e9a) (w 0x2dc4e54035800e 0x2cfc01a85531392 0x1c00080030b9e 0x1d340e88eac806b)) (q (w 0x154c0d98bfb0242 0x2c434f8035137e 0x208c0f84035800e 0x1f7401a89cd222e) (w 0x13ec02587b50162 0xe7436d905c806b 0x163c2d581590c6e 0x326c4eb8f97152e)))) (q (q (q (w 0x2874093879b0b9e 0xd2029c0071d06 0xd602580030076 0xee0018055144d) (w 0x23cc4a0833d00d1 0x138c539818d122e 0x285c101862300a6 0x49c74180b3143e)) (q (w 0x1e6c3da80030b9e 0x401a803b8076 0x4b2c50140358096 0x32450140538216) (w 0x173c031863100a6 0x12c0018a150f36 0x1640314053806a 0x1e6c2e78a0300c2))) (q (q (w 0x5c02aca270b0e 0x15602a8002802f 0x1545008557034d 0x147c34f801702aa) (w 0xd40298a310006 0x1d6c75640358096 0x14e01780028097 0xd202ac1db0081)) (q (w 0x1a2c8c84035853a 0x173c0f08127168a 0x1661e980350006 0x27040d981b11351) (w 0x1a243678ad91326 0xd427d80030b9e 0x18e0188a1502d6 0x16603180591429))))))) (q (q (q (q (q (q (w 0x164519807d1405 0x2b640f889c080b3 0x280a031c4fb0162 0xe0c049406982c2) (w 0x10c34480bb04aa 0xeb451786a30b9e 0x1a8c50a81e1152e 0x1e6c00085cf0062)) (q (w 0x1643da882300c6 0xd437f80030fba 0xea037c05300b3 0xee03780590002) (w 0xec03485fb002d 0x208c02c80030a3e 0xd437f806f0f6a 0x205c03140178fba))) (q (q (w 0x205c087403b9466 0x184c4978ff71466 0x28bc01d81270b9e 0x5140c5403b8002) (w 0x205c0808a03004a 0xec0038a3301aa 0x5c01a86ff0006 0x39d414082d6804b)) (q (w 0x3dfc12a8983098a 0x10c34485af0c26 0x1e6c2e789e30077 0x1d405040598d46) (w 0x1a8c78d80590132 0x43cd85cf0062 0x100405389c1024e 0x27640d48a0280b3)))) (q (q (q (w 0x173c01886a31e36 0x16405389c10f36 0x5c01a8003004a 0x9ba029c053004b) (w 0x40a44c18abd2126 0x29c2008133025e 0x296202cc0070f6a 0x18e0038a3b0102)) (q (w 0x49c00f803b1479 0x18c351879b0b9e 0x14c0168058803f 0xc01a8017004a) (w 0x8440688106805b 0x176c35c8a0d0e06 0x400f80b1005a 0x1004012805300b2))) (q (q (w 0x28ac0018035002e 0x4f409282a28007 0x2704001854b03e6 0x17f401340179452) (w 0x3dec001401f8006 0x9e35691ac804b 0x9651880251451 0x2cca016c10d0005)) (q (w 0x2af464e83470cca 0x179c16c4035950e 0x3cec4508409114e 0x24244a191e51d16) (w 0x16bc01a88cf1306 0xf4c09380310c46 0x174c2ea84e30f36 0x209a01dc025154e))))) (q (q (q (q (w 0x6aa029c65f0cba 0x3144ce91011186 0x4794013805323de 0x49c31180351306) (w 0x138c018879b07a6 0x9e01d8025154e 0x28ba011c5fd0045 0x289c0008a03004e)) (q (w 0x1a7c07a829f0a9e 0x94011802d1036 0x96518828b0006 0xf4c8b28abf1b9d) (w 0x282c4f08a591476 0x9e003879b004a 0x334c8148bf909ed 0x234455e8a8f1666))) (q (q (w 0x94351879b119e 0xc5838a32806b 0xc2c24b80b88077 0x1b3c3118fb3169e) (w 0x14e01286a30f36 0x74c1ca811d0ac1 0x29644f0834b0d9e 0x5c0128a0b00a2)) (q (w 0x146003800302be 0x16600185fd0139 0x1b3c31181bd0015 0x28345ea894712d6) (w 0xf3c4c189891316 0x332472d83d307aa 0x1a8c02c81d3072a 0x1e6c000802500a2)))) (q (q (q (w 0x1e4c34380170076 0x1ddc05880030a92 0x3c841c180528017 0x46fc51783d3004a) (w 0x941e98a27006a 0x15243c986870002 0xec3bb80b10006 0x2e00580311406)) (q (w 0x373c0718a8f0111 0x32451d89e1072a 0x3322028c00700c2 0x1a8c3cd87b51c02) (w 0x19c0288019004a 0xec3cd87770072 0x28a400b800b00c2 0x2214057400b942a))) (q (q (w 0x5cc005401790b6 0xa005ca290006 0x84414401997b2 0x38c482a863f1202) (w 0x3a9c4618a79098e 0xc2c4ce899505aa 0x17f41e991ef22ce 0x2ec351879b0006)) (q (w 0x3ecc22486230d9e 0x396a01cc00b004a 0x1a1c1be8645180e 0x10b43c98029041e) (w 0x14543a6875b0342 0x942d8804d00ae 0xee001854f0182 0x278c6ff81d31df5)))))) (q (q (q (q (q (w 0xe6344803880a3 0x2c1e9812700a2 0x1460128a330d46 0x2b1c7d9805f1e41) (w 0x1444888a0d1af6 0x28cc01680010076 0xc400580250032 0xb6017800a8033)) (q (w 0x1c00186251391 0xee3128002805f 0xbc01d80391395 0xbe000802d004a) (w 0x64017803b1379 0xe601c8024805f 0x1b40c98f510a11 0x26cc4e5855503e6))) (q (q (w 0x278c6ff80350156 0xc1e98039147a 0x401687b5004a 0xf3c1698b20806b) (w 0x3c845638d7b07aa 0xd450689111f66 0x1ed4000802f004e 0xbe00c8025005a)) (q (w 0x265c61b915f1f31 0x52c0489297006e 0x1e6c012837d1e76 0x174c2ea803907a6) (w 0x24a01ac00b154e 0xd47b281bf0602 0x2a9c45885d50ba6 0xc401c8a3d1b6e)))) (q (q (q (w 0x94005851f024e 0x280c3cd80b10002 0xd600c802d005e 0x144502859513a9) (w 0xb43da8035004e 0x64005802f0002 0x2f5429088f48033 0x35ec4c18989067a)) (q (w 0x9e72d8f210086 0xb640f921718cd 0x1b3c3cd80270015 0x9e31180250d12) (w 0x250a017c0191429 0x9747c98423007a 0x9c1be812d041e 0x3f7c64480310d46))) (q (q (w 0x7c012802f103e 0x28bc00c80030a9e 0x4c500402f8002 0x7c0128003005e) (w 0x19400d40138032 0x26fc100855503fe 0xdf405880030bfa 0x7c1378133004e)) (q (w 0x4cc137802d000e 0x7c01280030bfa 0xa1c4af401b800e 0x31438481430502) (w 0x9c27186cf0b5e 0x87435186890c46 0x1e6c0058a1d142e 0xc2013c007004a))))) (q (q (q (q (w 0x28bc0128003209a 0xc00d8027103e 0x3200dc001003e 0x28045058a0d103e) (w 0x7c00080130036 0x6401280030bfa 0x8c001400d800e 0x47d4070400b8016)) (q (w 0x3c844ca837d14f2 0x8bc1a983cb22ca 0x1b3c3448b4f1bc2 0x1a8c00687790192) (w 0x1c516800b004a 0x48d2005c001145e 0xc40f821107ce 0x2c50a800d0ef2))) (q (q (w 0x59c0ff804a8007 0x11140c7400b800e 0x82c6fb400d8b9a 0x3b3c26189310186) (w 0x2dcc01588850d5a 0x7841c983b5017e 0x12f464b401387a2 0x3cc74740198b9a)) (q (w 0xb4446f88d1105a 0x2dcc6a986af164a 0xf440f080130236 0xfc23c86428027) (w 0x30c42c8a790416 0x3b3c261893b1262 0xac42988850d5a 0xed435880bf16e6)))) (q (q (q (w 0xf440f083930806 0xfc14486428037 0x29e442b80f30bfe 0x234446a882d1b46) (w 0x2c9416888df119e 0x2dcc6a988550d5e 0xf44311858b0056 0x49c0f080190ada)) (q (w 0x1abc4868b24803f 0x6c00f824d16e6 0x15b41e880190026 0x4e0f081270c46) (w 0x661ca8eb91849 0x65473586af1521 0x35f200dc58f072a 0x251c208864304fe))) (q (q (w 0x11b44c7898911b2 0x6c3568a910f86 0x65200dc58f072a 0xf4400d82371dba) (w 0x3e5c43c80130032 0x49c311858f001a 0x16c024400d872a 0x40c3f54019824e)) (q (w 0x3c3200dc189001e 0x7e3bf80c907f2 0x6a011c0031469 0x37a00dc77f0182) (w 0x11c1f981db069e 0x6c121835706a6 0x324060801d0216 0x24c200dc01f0efe)))))))) (q (q (q (q (q (w 0x64200ece5514ea 0x2cea012c12720ce 0x2364461886d150a 0x9e093893b125e) (w 0x2454015c7b901a5 0x227c0498c4b0722 0x9c3048d6d0976 0x15f401283d1079a)) (q (w 0x962c681e1024e 0x1734625802b00f5 0x15f42c680250bfe 0x419a012c1e1024e) (w 0x181c497802707a2 0x4145a9402783c2 0x6cc2a981748057 0x119c73984cc805b))) (q (q (w 0x1e9c05887d515ee 0xb4513402f8ffe 0x1ff424886f8806b 0x6e40818dd1036a) (w 0x6cc0f38ac3036e 0x154c005900b02f2 0x1dcc00084010366 0x2c401190791d52)) (q (w 0x39fc73e400b805a 0x26345ea8b29163e 0x1f0c21889831312 0x345c51585930a0e) (w 0x59434381831c02 0x4dc03f800f006e 0x34408280310c46 0x41e451486bb1466)))) (q (q (q (w 0x1c05880231d52 0xa8c0ba8a2f039e 0x4514854d026e 0x2ca4465402d806a) (w 0x5c43e180d11312 0x26a401581ef1c02 0x28c468b86891e8e 0x3f8c2c38085145e)) (q (w 0xb45158031000e 0x41e47548001006a 0x289a015c0230162 0x4f4015400b8016) (w 0x276406d81e4805b 0x251c04788cb1d16 0x149c4c485c71652 0x245c3e18a730692))) (q (q (w 0xdf4951819b0f16 0x7440f781b1035e 0x26a4008807f03fe 0x1a247a38ac30272) (w 0x28bc5188d170c46 0x42c38773145a 0x138c0588ea9023a 0x28a45158381000e)) (q (w 0x41e4015800b005a 0x28c2005c0230162 0x1c5168a2f0332 0x28cc51385870023) (w 0x2f2c046804f1456 0x1940fb800f17f6 0x483c800b00d6 0x2c40118ea90ee6))))) (q (q (w 0x3aa402a8b988017 0x2f9a015c0070162 0x192c7568e9b041a 0x146c2508ba6805b) (w 0x76c3ad80cd04f6 0x2c40e680410052 0x2c4e040298ee6 0x143c07c802a8017)) (q (w 0x171c7c185b907fa 0x276425c8025004e 0x6b480587ff1456 0x280c5188a3317b2) (w 0x1dcc0588ea90016 0x258046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,231),(1,127),(2,198178725844615177),(3,229),(4,134153036513444),(5,12214345752),(6,170158299319678519157226939210570276249625),(8,73753330469573541005074524),(9,1393936788026806436364550717111309416945360913),(11,261234070108020740),(12,20771479603947184374210375768149794833),(13,1148542164089176247),(14,37783101282034714451484704),(15,17114259631),(17,254),(18,117110203187265),(20,9408798852077258514580),(22,2843688058317221111795404604570958015451775124),(23,77078356133920977020485788),(24,100),(25,17114603713),(32,12617810068),(34,17114341533),(38,14295474325),(48,12281454625),(57,6973589922123984470149),(59,631421963849722438471210115208),(60,557138911773334887366260826248),(65,14295408773),(71,42540468498610616544949474973264879761),(72,103364630298758),(73,34155475169369098644045873),(76,117110941712541),(79,14295728262),(80,117110941827229),(83,1581209),(87,160531650748420),(88,245),(100,1499315),(102,1532083),(103,12953559197),(106,16980123837),(108,16980091037),(110,1153060609606779037),(112,12617965732),(117,12685000861),(123,140200686051478),(125,14429692051),(127,140203840512219),(132,140204712886465),(134,1843224),(135,17181450256),(137,12617924741),(148,17114661057),(149,31435871780660140451487751),(159,42540427933790804778689802671530410144),(165,134153036341395),(168,16979828883),(169,17114833079),(187,106115154428052),(191,140200686051463),(192,9408839364680615092369),(210,27203967239144241109311494),(227,9408979023552828678292),(228,140204712763585),(237,1417381),(258,140200014815378),(264,135252883775671),(283,4612194978516762591264),(288,1148544363515281623),(441,1531271707766267929),(448,14362312789),(470,4612172460519565484064),(497,633902378359595161836838142124),(530,631425893449080649251190112412),(617,123709689569425),(643,20771378191899166632398626289141383188),(686,111225344855152483302383633),(730,123709890871453),(733,64382863906313925882445969),(810,20937876514615138765624292697744547860),(817,85772108210197),(821,3210116310531607601177),(828,1135023664799686749),(842,7637731257222756966536),(960,126035128889807458127282244),(1046,19647258394216945212899336),(1054,1535796199658586172),(1078,3547417),(1084,4611978784842451255318),(1087,3547421),(1088,12987016787981905371153),(1093,3350821),(1099,216060075294796),(1124,8191322747111268819079),(1136,102266461061265),(1162,19647258394216945212899348),(1187,3449189),(1205,3481969),(1279,15571017941),(1351,3416445),(1403,140204712763580),(1411,16980386007),(1416,3416405),(1484,9408979020254293754028),(1519,140204108873921),(1538,14967038078),(1584,12544348966810663755796),(1593,139103053660317),(1663,34155954870289456265691158),(1675,131956697178221),(1698,279807093712985204193264795680),(1720,213856219611140),(1728,27808430166941764950343700),(1787,126035128867289459990429732),(1792,138548934615101),(1809,1837530776884428881),(1818,123323420671532149682921504),(1822,140202699579596),(1828,140202833797303),(1840,1711436584052023325),(1876,17114759409),(1924,9799082121),(1946,3837386685925652897799),(1955,34156139369260889183625233),(1961,2400525),(1993,13134590746619634556964),(2018,140202162692289),(2019,14020088508101866258515),(2036,999917329071644804),(2039,140204108947669),(2044,9076798001593970188423),(2052,14020088508101261893661),(2113,125358017388679),(2119,140204108947671),(2148,16980558065),(2373,83023128215684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2722680 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x13b43b980b10059 0x42a2824113fe 0x945134027800e 0x20c6028fe8804b) (w 0xc2fe87b5004e 0x16ec8418028804f 0x1c0f4804d013e 0x245400a805c8053)) (q (w 0x225c0498845105a 0x26a4014837d046e 0x21e4006801313b2 0x3cd409383ad19fe) (w 0x345c0f080271452 0x45178a2d0d12 0x3aa4518800b1406 0x1c01280b10046))) (q (q (w 0x347f78a2a801b 0x3651380230162 0x38f4004875b1ff1 0x2bdc0488c7303b6) (w 0x3640a880dd1732 0x1e9c0588ea90eee 0x1092004c0070ffe 0x28cc7548009180a)) (q (w 0x17f427d80b1146a 0x4e001800d0702 0x2600485f70849 0x2c40118ea91461) (w 0x3c0398090802b 0x7a478480771192 0x3d1c4d48c0501f6 0x28b45178d170d12)))) (q (q (q (w 0x4c2c385fd0002 0x2c40118ea9001a 0x3e0038003002a 0x4ac6c08cff0349) (w 0x1a242718127075a 0x745178a290c46 0x400780310d46 0x4c006858703c2)) (q (w 0x1952007c0150016 0x5544ec8e010cc6 0x5400780030f6a 0x4c00685870016) (w 0x2452b400f9406 0x28cc3bb8b072192 0x3c00684fb0702 0x1a5447040098006))) (q (q (w 0x16d478480790f5e 0x134c30d8181011e 0x27644d481ed0bd6 0x1a24514866b0032) (w 0x1dcc847880901fe 0x28d45158a2d145e 0x2c00680b10002 0x2400780150dfe)) (q (w 0x265018003000e 0x3ac070814b0409 0x2e004801f0162 0x1004011801b144d) (w 0x1c00480010c52 0x3e41e8372801b 0xa240578f5300e1 0x25ac0ce8f930aba))))) (q (q (q (q (w 0x10bc218887f128e 0x141c4c789891316 0x380434480d10f86 0x28bc0088d1713b2) (w 0x2c33c8a33145a 0x3427d802302a6 0x2c400080150dfe 0x1c00480610192)) (q (w 0x164c0078a288003 0x345c4ec8e011c92 0x3aa40068a2b021a 0x54c519800b0162) (w 0x1c00080090046 0x140ae4001942a 0x35146b8886d059e 0x388c01b80d11276))) (q (q (w 0x222c04f80411c6a 0x2bc00b837d110a 0x40243e18021041e 0x2a3c3c08df71cc2) (w 0x1a8c0ea83ad0b1e 0x1d540ed83e2800b 0x2605080cf0132 0x2c445478fc718c1)) (q (w 0x42428781c68017 0x40588bdf0ee6 0x334004400d800e 0x440587730142) (w 0x24c4440810e8013 0x2764093858f000a 0x27045158a291466 0x1a1c40580a71406)))) (q (q (q (w 0x340008fc50252 0x1601880230012 0x71c01781a3027d 0x3543d381c90212) (w 0x202c0588ea90ee6 0x2600380010046 0x1600a8005144d 0x844089928b02ed)) (q (w 0x32400f80f702fe 0x24c2006c7730002 0x220433189d90016 0x2704405810f008a) (w 0x161c5168001014e 0x1427d80091466 0x545158023001a 0xcc51a4005800e))) (w 0x18001000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3292,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,Z4050,Z817,Z817⟩,Z1606,Z2439⟩,⟨⟨(R Z296 u69 69),Z3470,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2644⟩,⟨⟨Z495,Z3690,Z495,Z495⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),Z2860⟩,⟨⟨(R u79 Z645 79),Z3868,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1503,Z2336,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3310,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z924 84),Z4075,(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1653 u92 92),Z2488⟩,⟨⟨Z377,Z3543,Z377,Z377⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2753⟩,⟨⟨Z516,Z3742,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),Z2181,Z2896⟩,⟨⟨Z709,Z3896,Z709,Z709⟩,Z1525,Z2355,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z969 84),Z4122,(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z1761 u97 97) u100 100),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z437 65),Z3578,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),Z2025,Z2797⟩,⟨⟨Z547,Z3774,Z547,Z547⟩,(R (R Z1363 u28 28) u59 59),Z2222,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z763 79),(R (R Z3928 u36 36) u100 100),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1546,Z2377,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z172,Z3427,Z172,Z172⟩,⟨(R (R u84 Z1036 84) u92 92),Z4150,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2604⟩,⟨⟨Z471,Z3637,Z471,Z471⟩,Z1216,Z2064,(R Z2829 u53 53)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3820,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1452 21),(R u37 Z2290 37),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z796,Z3953,Z796,Z796⟩,(R u79 Z1582 79),Z2413,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3296 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z4056,Z822,Z822⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z332,Z3491,Z332,Z332⟩,(R u21 Z1082 21),(R u101 Z1937 101),Z2648⟩,⟨⟨Z499,Z3707,Z499,Z499⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z2871⟩,⟨⟨(R u79 Z656 79),Z3876,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1510,Z2342,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R (R Z4104 u36 36) u100 100),Z928,Z928⟩,(R Z1657 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z387,Z3551,Z387,Z387⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2767⟩,⟨⟨Z528,Z3749,Z528,Z528⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨Z719,(R (R Z3906 u36 36) u100 100),Z719,Z719⟩,Z1532,Z2362,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z4126,Z980,Z980⟩,Z1785,Z2580⟩,⟨⟨(R u65 Z447 65),Z3602,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,(R Z2034 u36 36),(R Z2803 u117 117)⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,(R Z1367 u59 59),(R u124 Z2255 124),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z774 79),Z3932,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1551,Z2383,Z3193⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3434,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4164,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2616 u59 59)⟩,⟨⟨Z475,Z3644,Z475,Z475⟩,(R u84 Z1220 84),(R u57 Z2076 57),Z2840⟩,⟨⟨Z598,Z3827,Z598,Z598⟩,Z1470,(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨⟨(R u79 Z805 79),Z3960,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1586,(R u79 Z2417 79),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3300,Z35,Z35⟩,⟨Z901,Z4063,Z901,Z901⟩,(R (R Z1632 u28 28) u64 64),Z2473⟩,⟨⟨(R u79 Z343 79),Z3505,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u84 Z2677 84)⟩,⟨⟨Z503,Z3713,Z503,Z503⟩,(R u121 Z1280 121),Z2158,(R Z2881 u64 64)⟩,⟨⟨Z684,Z3880,Z684,Z684⟩,Z1514,Z2346,(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,(R (R Z4110 u36 36) u100 100),Z953,Z953⟩,Z1732,Z2547⟩,⟨⟨Z403,Z3566,Z403,Z403⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R Z2777 u53 53)⟩,⟨⟨(R Z538 u15 15),Z3759,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1336 u92 92),Z2204,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z751 79),Z3910,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1538,Z2368,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1016 84),Z4133,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1809,Z2589⟩,⟨⟨Z459,Z3615,Z459,Z459⟩,Z1196,Z2051,Z2812⟩,⟨⟨Z558,Z3786,Z558,Z558⟩,(R Z1388 u92 92),Z2262,(R u121 Z2939 121)⟩,⟨⟨Z788,Z3939,Z788,Z788⟩,Z1558,Z2390,Z3205⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3443,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1050 21),(R u37 Z1908 37),Z2630⟩,⟨⟨Z479,Z3651,Z479,Z479⟩,(R u84 Z1225 84),(R u121 Z2100 121),Z2850⟩,⟨⟨(R Z612 u92 92),Z3833,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1484 85),(R u101 Z2320 101),(R u121 Z2982 121)⟩,⟨⟨(R u79 Z809 79),Z4039,(R u79 Z809 79),(R u79 Z809 79)⟩,(R u79 Z1591 79),(R u79 Z2424 79),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),Z4069,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1646,Z2484⟩,⟨⟨Z366,Z3521,Z366,Z366⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u124 Z2684 124)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,Z1294,Z2167,Z2886⟩,⟨⟨Z694,Z3884,Z694,Z694⟩,Z1518,Z2351,Z3105⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3331,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z4115,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1756,Z2557⟩,⟨⟨(R u1 Z417 1),Z3572,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),Z2011,Z2793⟩,⟨⟨(R u79 Z543 79),Z3763,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1340 u92 92),Z2218,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z757 79),Z3918,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1542,Z2372,Z3168⟩⟩,⟨⟨⟨Z146,Z3399,Z146,Z146⟩,⟨(R u84 Z1025 84),Z4141,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R Z1815 u97 97) u100 100),Z2593⟩,⟨⟨Z465,Z3619,Z465,Z465⟩,(R Z1205 u20 20),(R Z2058 u100 100),Z2816⟩,⟨⟨Z570,Z3792,Z570,Z570⟩,(R Z1392 u92 92),(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨⟨Z792,(R (R Z3949 u36 36) u100 100),Z792,Z792⟩,Z1571,(R Z2406 u15 15),Z3209⟩⟩,⟨⟨⟨Z288,Z3452,Z288,Z288⟩,(R u85 Z1066 85),(R u37 Z1912 37),Z2639⟩,⟨⟨Z488,Z3666,Z488,Z488⟩,Z1235,(R Z2112 u97 97),(R Z2855 u117 117)⟩,⟨⟨(R Z617 u92 92),Z3841,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1493 85),Z2330,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u79 Z813 79),Z4043,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1597,(R u79 Z2428 79),Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,(R (R Z4053 u36 36) u100 100),Z818,Z818⟩,Z1608,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z298 u69 69),Z3473,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1934 101),Z2645⟩,⟨⟨Z496,Z3691,Z496,Z496⟩,(R u57 Z1251 57),(R (R Z2140 u44 44) u58 58),Z2862⟩,⟨⟨(R u79 Z647 79),Z3873,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1504,Z2339,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z925 84),Z4077,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1654 u92 92),(R u57 Z2490 57)⟩,⟨⟨Z378,Z3545,Z378,Z378⟩,Z1128,(R u37 Z1972 37),Z2764⟩,⟨⟨Z520,Z3743,Z520,Z520⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z2900⟩,⟨⟨Z710,Z3901,Z710,Z710⟩,Z1527,Z2356,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4123,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1765,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z440 65),Z3579,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1170 85),Z2026,Z2799⟩,⟨⟨Z548,Z3775,Z548,Z548⟩,(R (R Z1364 u28 28) u59 59),Z2250,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z771 79),Z3929,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1547,Z2379,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3428,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4152,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u101 Z1889 101),Z2606⟩,⟨⟨Z472,Z3639,Z472,Z472⟩,Z1217,(R u57 Z2067 57),Z2837⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3823,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1456 21),(R u37 Z2291 37),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z797,Z3954,Z797,Z797⟩,Z1583,Z2414,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3297 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z4057,Z823,Z823⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z333,Z3496,Z333,Z333⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R (R Z2669 u20 20) u60 60)⟩,⟨⟨Z500,Z3708,Z500,Z500⟩,(R u121 Z1271 121),Z2147,Z2872⟩,⟨⟨(R Z669 u69 69),Z3877,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2343,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R (R Z4105 u36 36) u100 100),Z929,Z929⟩,(R Z1658 u92 92),Z2541⟩,⟨⟨Z389,Z3560,Z389,Z389⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2768⟩,⟨⟨Z532,Z3752,Z532,Z532⟩,Z1320,Z2198,Z2909⟩,⟨⟨Z720,Z3907,Z720,Z720⟩,Z1533,Z2365,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,Z4129,Z981,Z981⟩,(R (R Z1787 u33 33) u36 36),Z2583⟩,⟨⟨(R u65 Z449 65),Z3610,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1190,Z2045,(R Z2804 u117 117)⟩,⟨⟨(R u79 Z555 79),Z3782,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1378,Z2256,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z775 79),Z3933,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1553,Z2385,Z3199⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3437,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4167,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨Z476,Z3645,Z476,Z476⟩,(R u84 Z1221 84),(R u57 Z2080 57),Z2841⟩,⟨⟨Z600,Z3829,Z600,Z600⟩,(R u85 Z1475 85),(R u101 Z2310 101),(R u121 Z2979 121)⟩,⟨⟨(R u79 Z806 79),Z4034,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u79 Z1587 79),(R u79 Z2418 79),Z3241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z3301 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z903,Z4064,Z903,Z903⟩,Z1635,Z2474⟩,⟨⟨(R u79 Z344 79),Z3506,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1104 85),Z1957,(R u124 Z2678 124)⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,(R Z1282 u81 81),Z2164,(R Z2883 u64 64)⟩,⟨⟨Z687,Z3881,Z687,Z687⟩,Z1515,Z2348,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R Z4112 u36 36) u100 100),Z954,Z954⟩,(R (R Z1734 u33 33) u36 36),Z2548⟩,⟨⟨Z404,Z3568,Z404,Z404⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z2790⟩,⟨⟨(R u79 Z539 79),Z3760,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1337 u92 92),Z2205,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z752 79),Z3911,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1539,Z2369,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),Z4134,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1811,Z2590⟩,⟨⟨Z460,Z3616,Z460,Z460⟩,Z1197,Z2052,Z2813⟩,⟨⟨Z562,Z3787,Z562,Z562⟩,(R Z1389 u92 92),(R u124 Z2265 124),(R u121 Z2940 121)⟩,⟨⟨Z789,Z3944,Z789,Z789⟩,Z1560,Z2394,Z3206⟩⟩,⟨⟨⟨Z284,Z3445,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1909 37),Z2632⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,(R u84 Z1226 84),(R u121 Z2102 121),Z2851⟩,⟨⟨(R Z614 u92 92),Z3835,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1487 85),(R u101 Z2322 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u79 Z810 79),Z4040,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1592,Z2425,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u124 Z3307 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z4070,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1647,Z2485⟩,⟨⟨Z369,Z3522,Z369,Z369⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u84 Z2686 84)⟩,⟨⟨Z510,Z3721,Z510,Z510⟩,Z1296,Z2168,Z2887⟩,⟨⟨Z696,Z3885,Z696,Z696⟩,Z1519,Z2352,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3333,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z4116,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1757,Z2560⟩,⟨⟨(R u1 Z421 1),Z3574,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1159 85),Z2019,Z2794⟩,⟨⟨(R u79 Z544 79),Z3764,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1341,Z2219,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z760 79),Z3923,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1543,Z2373,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z152,Z3403,Z152,Z152⟩,⟨(R u84 Z1027 84),Z4144,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u37 Z1873 37),Z2594⟩,⟨⟨Z466,Z3620,Z466,Z466⟩,(R u84 Z1213 84),(R Z2060 u100 100),Z2823⟩,⟨⟨(R Z586 u28 28),Z3794,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1393,(R u37 Z2281 37),(R u121 Z2944 121)⟩,⟨⟨Z793,Z3950,Z793,Z793⟩,(R Z1577 u15 15),Z2409,Z3210⟩⟩,⟨⟨⟨Z289,Z3454,Z289,Z289⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),Z2641⟩,⟨⟨Z489,Z3668,Z489,Z489⟩,(R u57 Z1239 57),Z2117,(R Z2856 u117 117)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z3854,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1496,Z2332,(R u121 Z3036 121)⟩,⟨⟨Z814,Z4046,Z814,Z814⟩,(R u79 Z1598 79),Z2429,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3294,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,Z4054,Z819,Z819⟩,Z1609,(R Z2457 u44 44)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3488,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2646⟩,⟨⟨Z497,Z3694,Z497,Z497⟩,(R Z1256 u17 17),(R (R Z2141 u44 44) u58 58),Z2863⟩,⟨⟨(R u79 Z648 79),Z3874,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1506,Z2340,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z4078,Z926,Z926⟩,(R Z1655 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z379,Z3546,Z379,Z379⟩,Z1129,(R u101 Z1985 101),Z2765⟩,⟨⟨Z521,Z3746,Z521,Z521⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z2906⟩,⟨⟨Z716,Z3902,Z716,Z716⟩,Z1529,Z2359,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z971 84),Z4124,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1782,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z441 65),Z3591,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),Z2031,(R Z2800 u117 117)⟩,⟨⟨(R u79 Z550 79),Z3776,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1365 u28 28) u59 59),(R u124 Z2252 124),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z772 79),Z3930,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1548,Z2380,Z3186⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3432,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),Z4153,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u101 Z1891 101),Z2613⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,Z1218,(R u57 Z2070 57),Z2838⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3825,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1461 21),(R u37 Z2294 37),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R Z798 u15 15),Z3957,(R Z798 u15 15),(R Z798 u15 15)⟩,Z1584,(R u79 Z2415 79),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z829,Z4058,Z829,Z829⟩,(R Z1630 u64 64),Z2467⟩,⟨⟨(R u79 Z334 79),Z3500,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨Z501,Z3710,Z501,Z501⟩,(R u121 Z1274 121),Z2154,Z2878⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,Z1512,Z2344,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z934 u81 81),(R (R Z4106 u36 36) u100 100),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1712,Z2542⟩,⟨⟨Z400,Z3563,Z400,Z400⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2770⟩,⟨⟨(R Z533 u15 15),Z3756,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1331,Z2201,Z2910⟩,⟨⟨Z721,Z3908,Z721,Z721⟩,Z1536,Z2366,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,Z4131,Z982,Z982⟩,(R (R Z1788 u33 33) u36 36),Z2586⟩,⟨⟨(R u65 Z450 65),Z3613,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1191,Z2046,Z2806⟩,⟨⟨(R u79 Z556 79),Z3783,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1381,(R u124 Z2259 124),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z776 79),Z3936,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1554,Z2387,Z3200⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3439,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R Z2619 u59 59)⟩,⟨⟨Z477,Z3647,Z477,Z477⟩,Z1222,(R u121 Z2093 121),Z2842⟩,⟨⟨Z604,Z3830,Z604,Z604⟩,(R u85 Z1481 85),(R u101 Z2316 101),(R u121 Z2980 121)⟩,⟨⟨(R u79 Z807 79),Z4035,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1588,Z2420,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u124 Z3302 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4067 u36 36) u100 100),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1636,Z2480⟩,⟨⟨(R u79 Z346 79),Z3517,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1105 85),Z1958,(R u84 Z2680 84)⟩,⟨⟨Z505,Z3716,Z505,Z505⟩,Z1288,Z2165,(R Z2884 u64 64)⟩,⟨⟨Z690,Z3882,Z690,Z690⟩,Z1516,Z2349,(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨⟨Z87,Z3327,Z87,Z87⟩,⟨Z956,(R (R Z4113 u36 36) u100 100),Z956,Z956⟩,(R (R Z1735 u33 33) u36 36),Z2551⟩,⟨⟨Z405,Z3569,Z405,Z405⟩,Z1154,(R u101 Z2000 101),Z2791⟩,⟨⟨Z541,Z3761,Z541,Z541⟩,(R Z1338 u92 92),Z2214,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z755 79),Z3914,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1540,Z2370,Z3158⟩⟩,⟨⟨⟨Z139,Z3390,Z139,Z139⟩,⟨(R u84 Z1021 84),Z4137,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R (R Z1813 u97 97) u100 100),Z2591⟩,⟨⟨Z462,Z3617,Z462,Z462⟩,Z1202,Z2053,Z2814⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,(R Z1390 u92 92),(R u124 Z2268 124),(R u121 Z2941 121)⟩,⟨⟨Z790,Z3945,Z790,Z790⟩,Z1562,Z2399,Z3207⟩⟩,⟨⟨⟨Z285,Z3446,Z285,Z285⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2633⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,(R u84 Z1227 84),(R u121 Z2106 121),Z2852⟩,⟨⟨(R Z615 u92 92),Z3837,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1488 85),Z2325,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u79 Z811 79),Z4041,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u79 Z1595 79),(R u79 Z2426 79),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u124 Z3308 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z922 84),Z4071,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1648,Z2486⟩,⟨⟨Z371,Z3524,Z371,Z371⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,Z1305,Z2169,Z2889⟩,⟨⟨Z697,Z3886,Z697,Z697⟩,Z1520,Z2353,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z967 84),Z4117,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1758,(R Z2562 u58 58)⟩,⟨⟨Z429,Z3575,Z429,Z429⟩,(R u85 Z1166 85),Z2020,Z2795⟩,⟨⟨(R u79 Z545 79),Z3767,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1352,Z2220,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z761 79),Z3924,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1544,Z2374,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3410,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1028 84),Z4146,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u37 Z1875 37),Z2600⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,(R u84 Z1214 84),(R Z2062 u100 100),Z2824⟩,⟨⟨(R Z587 u44 44),Z3795,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1447,(R u37 Z2284 37),(R u121 Z2945 121)⟩,⟨⟨Z794,Z3951,Z794,Z794⟩,(R Z1579 u15 15),Z2411,Z3211⟩⟩,⟨⟨⟨Z290,Z3456,Z290,Z290⟩,Z1076,(R u37 Z1915 37),Z2642⟩,⟨⟨Z491,Z3670,Z491,Z491⟩,(R u57 Z1242 57),Z2124,(R Z2858 u117 117)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z3861,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1500,Z2333,(R u121 Z3037 121)⟩,⟨⟨Z815,Z4048,Z815,Z815⟩,(R u79 Z1599 79),Z2435,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u124 Z3295 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z821,Z4055,Z821,Z821⟩,Z1614,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u79 Z331 79),Z3489,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z2647⟩,⟨⟨Z498,Z3696,Z498,Z498⟩,(R u121 Z1265 121),(R Z2142 u58 58),Z2869⟩,⟨⟨Z651,Z3875,Z651,Z651⟩,Z1507,Z2341,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R (R Z4103 u36 36) u100 100),Z927,Z927⟩,Z1656,(R u121 Z2516 121)⟩,⟨⟨Z384,Z3550,Z384,Z384⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2766⟩,⟨⟨Z522,Z3747,Z522,Z522⟩,(R Z1313 u58 58),(R (R Z2194 u44 44) u59 59),Z2907⟩,⟨⟨Z718,Z3903,Z718,Z718⟩,Z1530,Z2361,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z972 84),Z4125,(R u84 Z972 84),(R u84 Z972 84)⟩,Z1783,Z2579⟩,⟨⟨(R u65 Z446 65),Z3598,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1180,(R Z2033 u36 36),(R Z2802 u117 117)⟩,⟨⟨(R u79 Z551 79),Z3778,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1366 u28 28) u59 59),Z2253,(R u121 Z2934 121)⟩,⟨⟨(R u79 Z773 79),Z3931,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1550,Z2382,Z3188⟩⟩,⟨⟨⟨Z178,Z3433,Z178,Z178⟩,⟨(R (R u84 Z1039 84) u92 92),Z4163,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R u101 Z1895 101),(R Z2615 u59 59)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,(R u84 Z1219 84),(R u57 Z2074 57),Z2839⟩,⟨⟨Z595,Z3826,Z595,Z595⟩,(R u21 Z1467 21),(R u37 Z2296 37),(R u121 Z2977 121)⟩,⟨⟨(R u79 Z804 79),Z3959,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u79 Z1585 79),Z2416,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3299,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z883,Z4061,Z883,Z883⟩,(R (R Z1631 u28 28) u64 64),Z2468⟩,⟨⟨(R u79 Z335 79),Z3501,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1086 21),(R u101 Z1940 101),(R u124 Z2675 124)⟩,⟨⟨Z502,Z3712,Z502,Z502⟩,(R u121 Z1277 121),Z2156,(R Z2880 u64 64)⟩,⟨⟨Z683,Z3879,Z683,Z683⟩,Z1513,Z2345,(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4107 u36 36) u100 100),Z936,Z936⟩,Z1729,Z2545⟩,⟨⟨Z401,Z3564,Z401,Z401⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z2771⟩,⟨⟨(R Z534 u15 15),Z3758,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1335 u92 92),Z2203,Z2911⟩,⟨⟨Z723,Z3909,Z723,Z723⟩,Z1537,Z2367,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),Z4132,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1808,Z2588⟩,⟨⟨Z455,Z3614,Z455,Z455⟩,Z1192,Z2047,Z2811⟩,⟨⟨(R u79 Z557 79),Z3784,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1384,(R u124 Z2261 124),(R u121 Z2938 121)⟩,⟨⟨Z777,Z3938,Z777,Z777⟩,Z1557,Z2388,Z3204⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3441,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2626⟩,⟨⟨Z478,Z3649,Z478,Z478⟩,Z1223,(R u121 Z2096 121),Z2849⟩,⟨⟨Z606,Z3832,Z606,Z606⟩,(R u85 Z1482 85),(R u101 Z2317 101),(R u121 Z2981 121)⟩,⟨⟨(R u79 Z808 79),(R (R Z4038 u36 36) u100 100),(R u79 Z808 79),(R u79 Z808 79)⟩,(R u79 Z1589 79),(R u79 Z2421 79),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u124 Z3303 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z4068,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1641,Z2482⟩,⟨⟨(R Z349 u69 69),Z3519,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨Z506,Z3718,Z506,Z506⟩,Z1293,Z2166,(R Z2885 u64 64)⟩,⟨⟨Z693,Z3883,Z693,Z693⟩,Z1517,Z2350,(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R (R Z957 u17 17) u20 20),Z4114,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1755,Z2553⟩,⟨⟨(R u1 Z408 1),Z3570,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),Z2009,Z2792⟩,⟨⟨Z542,Z3762,Z542,Z542⟩,Z1339,Z2217,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z756 79),Z3917,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1541,Z2371,Z3166⟩⟩,⟨⟨⟨Z141,Z3395,Z141,Z141⟩,⟨(R u84 Z1022 84),Z4140,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R (R Z1814 u97 97) u100 100),Z2592⟩,⟨⟨Z463,Z3618,Z463,Z463⟩,(R Z1203 u20 20),Z2057,Z2815⟩,⟨⟨Z566,Z3791,Z566,Z566⟩,(R Z1391 u92 92),(R Z2271 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z791,Z3946,Z791,Z791⟩,Z1566,(R Z2404 u15 15),Z3208⟩⟩,⟨⟨⟨Z287,Z3451,Z287,Z287⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2636⟩,⟨⟨Z486,Z3665,Z486,Z486⟩,Z1232,(R u121 Z2109 121),(R Z2853 u117 117)⟩,⟨⟨(R Z616 u92 92),Z3840,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1490 85),Z2329,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u79 Z812 79),Z4042,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u79 Z1596 79),(R u79 Z2427 79),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u124 Z3309 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z923 84),Z4072,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1652,Z2487⟩,⟨⟨Z372,Z3525,Z372,Z372⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R u124 (R u84 Z2691 84) 124)⟩,⟨⟨Z515,Z3724,Z515,Z515⟩,(R Z1309 u28 28),Z2170,Z2894⟩,⟨⟨Z703,Z3895,Z703,Z703⟩,Z1521,Z2354,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z968 84),Z4120,(R u84 Z968 84),(R u84 Z968 84)⟩,(R (R Z1760 u97 97) u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z434 65),Z3577,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),Z2021,Z2796⟩,⟨⟨Z546,Z3773,Z546,Z546⟩,Z1355,Z2221,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z762 79),Z3925,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1545,Z2375,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3412,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1031 84),Z4147,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u37 Z1879 37),Z2601⟩,⟨⟨Z470,Z3635,Z470,Z470⟩,(R u84 Z1215 84),(R Z2063 u100 100),Z2826⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3817,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1449 21),(R u37 Z2287 37),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z795,Z3952,Z795,Z795⟩,Z1580,(R u79 Z2412 79),Z3227⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3458,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2643⟩,⟨⟨Z492,Z3689,Z492,Z492⟩,(R u57 Z1245 57),Z2135,Z2859⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z3866,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1501,Z2335,(R u121 Z3038 121)⟩,⟨⟨Z816,Z4049,Z816,Z816⟩,Z1601,Z2437,(R u124 Z3291 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
