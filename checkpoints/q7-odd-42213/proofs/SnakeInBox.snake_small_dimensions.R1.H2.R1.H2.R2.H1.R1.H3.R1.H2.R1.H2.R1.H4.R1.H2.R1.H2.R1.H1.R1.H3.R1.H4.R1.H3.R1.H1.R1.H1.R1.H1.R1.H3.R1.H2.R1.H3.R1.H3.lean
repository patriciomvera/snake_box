import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2601695 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (lf 96218610196615) (lf 12175328519692063703106) (lf 2097401)) (node (node (lf 110510650499205) (lf 131953610063926) (lf 110510650499205) (lf 110510650499205)) (lf 12819226767) (lf 14295916691) (lf 3416479)) (node (node (lf 99516339658901) (lf 16107044971) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 123710025195735) (lf 3473749)) (node (lf 86322065875085) (lf 1597507) (lf 68727060930637) (lf 136349106503696))) (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 13758931085) (lf 17249050861)) (node (node (lf 95118293049477) (lf 1597547) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 1540282755446259734) (lf 3227941)) (node (lf 47832447000599) (lf 12550824091) (lf 9371954918371161194702) (lf 3424615)) (node (lf 2080579601) (lf 14295867589) (lf 69826572574767) (lf 126454038577176))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 16040845519) (lf 141304358887615)) (node (node (lf 7674638247921714299016) (lf 138551887888456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 14967070875) (lf 3473717)) (node (lf 118208171532435) (lf 139100906021021) (lf 1892455) (lf 3375481)) (node (lf 10625756948515482959888) (lf 118210990497927) (lf 9372026984762365821102) (lf 116558702215196))) (node (node (node (lf 40134925950983) (lf 126455917625396) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 132506252353743) (lf 141304224686305)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170427993604118) (lf 14295867549) (lf 3162439)) (node (lf 828746454143238280) (lf 8523341855) (lf 62129454243881) (lf 83572547584016)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 1153054011597390000) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 1695939) (lf 17181909176)) (node (node (lf 92919001391241) (lf 13422362691) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 117110136316053) (lf 16912449643) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 140202833862871) (lf 3473751)) (node (lf 12684861581) (lf 1630403) (lf 16175177933) (lf 86871619387416))) (node (node (node (lf 9463472261) (lf 16643981347) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 1695823) (lf 1153060609606910140)) (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 122060220809366) (lf 3408169)) (node (lf 84022336846697872777953286) (lf 4094124085) (lf 193520556818512) (lf 3178857)) (node (lf 6509813777) (lf 7822338331541218279556) (lf 140203907735783) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 62127843434569) (lf 1153061709118554302)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 16980386011) (lf 3424567)) (node (lf 118209782210711) (lf 139100905906333) (lf 1612345848116068390) (lf 3506553)) (node (lf 1351843) (lf 127007486173319) (lf 13577312605488510992432) (lf 10469859356))) (node (node (node (lf 40134926016521) (lf 136351522422836) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 132505178579145) (lf 1157564759124345056)) (node (node (lf 46731190542357) (lf 15033262176) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091751) (lf 1008926177527169180) (lf 3457353)) (node (lf 87421711769747) (lf 105015911309471) (lf 66528037642313) (lf 10939924496)) (node (lf 12148121765) (lf 114912455614661) (lf 1859795) (lf 123155906297886)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 7315529805) (lf 17114816731)) (node (node (lf 6198790635083801870468) (lf 14362001475) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 117112149942421) (lf 3326217)) (node (node (lf 117110136283269) (lf 136355548954736) (lf 117110136283269) (lf 117110136283269)) (lf 1116994424628641944) (lf 140202833862815) (lf 3440987)) (node (lf 105014032031895) (lf 46734412161093) (lf 16980484301) (lf 98966247473176))) (node (node (node (lf 10000375941) (lf 17046683683) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 100949364644900102929432590) (lf 210015244632126)) (node (node (lf 113810124955783) (lf 17047249022) (lf 113810124955783) (lf 113810124955783)) (lf 1080961228892078224) (lf 1794139) (lf 3522857)) (node (lf 118207768879251) (lf 4094074909) (lf 1892579) (lf 3342703)) (node (lf 6509797401) (lf 47833655336967) (lf 140203907735727) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 62128917192781) (lf 141304359002361)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 16980336797) (lf 3277117)) (node (lf 1261021641035644936) (lf 1135011022027194524) (lf 131407143297191) (lf 3416479)) (node (lf 1351717) (lf 8486430125394151096454) (lf 141303419363537) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 132506252353737) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 138553498501216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552530086) (lf 53332690001999) (lf 3195211)) (node (lf 120407194820755) (lf 140200551833775) (lf 13282196226605860044872) (lf 9664225296)) (node (lf 1368103) (lf 936859236700815496) (lf 1024121) (lf 136350046027806)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 15906513101) (lf 2072701)) (node (node (lf 112709673787525) (lf 15435874371) (lf 112709673787525) (lf 112709673787525)) (lf 62125695639569) (lf 52232641372183) (lf 3293463)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 12685107355) (lf 140202699579599) (lf 3490145)) (node (lf 999903581552459918) (lf 13758963909) (lf 1957999) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 385059) (lf 14027448463) (lf 141304358985967)) (node (node (lf 79724190736521) (lf 126457259802696) (lf 79724190736521) (lf 79724190736521)) (lf 12550856883) (lf 2056411) (lf 3309867)) (node (lf 100615582834823) (lf 8389107741) (lf 15839543460) (lf 3482023)) (node (lf 204817) (lf 118211393167559) (lf 131407143362735) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 62128917192721) (lf 141304358969569)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 16980385997) (lf 3506497)) (node (lf 101715094446217) (lf 4228309039) (lf 130857387475110) (lf 3441023)) (node (lf 10773096719422698307588) (lf 40136939708425) (lf 1153054011731837104) (lf 92369580261406))) (node (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 8855446076609906966728) (lf 3293443)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 855784546461073558) (lf 69825364451415) (lf 3342667)) (node (lf 981886983952621714) (lf 1144019321196298414) (lf 1958123) (lf 117657408552976)) (node (lf 56628540203047) (lf 114362699776136) (lf 1024053) (lf 11275624488))))) (node (node (node (node (node (lf 286727) (lf 548899) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 1695949) (lf 17181909176)) (node (node (lf 92919001325701) (lf 136351656640566) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 14698602707) (lf 3449251)) (node (node (lf 117108525703317) (lf 16108052592) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 140202833862875) (lf 3539285)) (node (lf 10537361549) (lf 565315) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 1941709) (lf 141304224653501)) (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 1540282755446259734) (lf 3309861)) (node (lf 47832446984211) (lf 16845856923) (lf 9371954918371161129118) (lf 3457383)) (node (lf 253977) (lf 117111747289221) (lf 110620845065368920025317422) (lf 10201423896))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 16040714383) (lf 141304358756543)) (node (node (lf 936845489248256140) (lf 139651399532616) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094074917) (lf 14698569883) (lf 3522869)) (node (lf 118209782145171) (lf 103915996946589) (lf 61029942616135) (lf 3424633)) (node (lf 1335331) (lf 127007083520135) (lf 9372022478413690945710) (lf 117658213859356))) (node (node (node (lf 40134925950981) (lf 12080472116) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 123709085573265) (lf 141303956250849)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 16980287645) (lf 3375433)) (node (lf 101165338640520) (lf 69823216705591) (lf 66527500755017) (lf 85771570872336)) (node (lf 12148088997) (lf 12101532526851584983048) (lf 2056419) (lf 109961766567966)))) (node (node (node (node (lf 1335429) (lf 13422362659) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 1794255) (lf 17114833147)) (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (lf 3288719401) (lf 1744981) (lf 3383707)) (node (node (lf 99516339626117) (lf 16913358972) (lf 99516339626117) (lf 99516339626117)) (lf 136901614280857) (lf 123710025162911) (lf 3490135)) (node (lf 846763051944411276) (lf 1728707) (lf 16175177901) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 16644333688) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 6376005711) (lf 2089087)) (node (node (lf 96217938927759) (lf 16912449603) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328744) (lf 118211594469526) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 4094124061) (lf 141302345490641) (lf 3309933)) (node (lf 794655) (lf 1630279) (lf 132507192058063) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 62128917192783) (lf 1153061709118423230)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 15101288605) (lf 3473719)) (node (lf 118209782145159) (lf 851282596235411612) (lf 13208364209916567142438) (lf 3539321)) (node (lf 1368227) (lf 127008023044231) (lf 13577312605488242360368) (lf 15771861020))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 132506252353741) (lf 1157564758855909600)) (node (node (lf 46730922074117) (lf 15772418144) (lf 46730922074117) (lf 46730922074117)) (lf 105015777091735) (lf 1135030266031079580) (lf 3490121)) (node (lf 102815008792731) (lf 140200551866551) (lf 66528037642281) (lf 92368640737296)) (node (lf 11611185285) (lf 110514274869385) (lf 1859763) (lf 126454441230366)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 7315497029) (lf 17114816699)) (node (node (lf 7379454317793297612932) (lf 14362894422) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7583703085) (lf 14295802005) (lf 3490067)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228358203) (lf 140202699612375) (lf 3211615)) (node (lf 855771350710796430) (lf 46734143692805) (lf 16980484269) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 828755251310133384) (lf 14027448519) (lf 210015244501054)) (node (node (lf 113811198828687) (lf 116561655005256) (lf 113811198828687) (lf 113811198828687)) (lf 12282405043) (lf 190221820583962) (lf 3195179)) (node (lf 87421443301511) (lf 8389107765) (lf 15235326117) (lf 3375473)) (node (lf 237585) (lf 56630687948871) (lf 132507191861423) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 62128917192777) (lf 141304359002353)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 15101239501) (lf 3350935)) (node (lf 84122774184073) (lf 1564735) (lf 130857387704518) (lf 3359103)) (node (lf 29140078370853) (lf 8486466154191170060422) (lf 141303419347153) (lf 139648446742556))) (node (node (node (lf 92918464454791) (lf 109963377180726) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 123709085524113) (lf 3195139)) (node (node (lf 86321931657363) (lf 139653010145376) (lf 86321931657363) (lf 86321931657363)) (lf 855785096552530070) (lf 69825498701911) (lf 3244363)) (node (lf 120409073901723) (lf 140200551833759) (lf 893035) (lf 13087408144)) (node (lf 30239724216359) (lf 936859236700815496) (lf 991317) (lf 138549069316126)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 14027432077) (lf 17249050875)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 188022797295686) (lf 3375385)) (node (node (lf 30238650343447) (lf 139654889193596) (lf 30238650343447) (lf 30238650343447)) (lf 16845873339) (lf 122609976598687) (lf 3514795)) (node (lf 999903581552427150) (lf 14295834821) (lf 69826572574823) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 14966972615) (lf 141304358985951)) (node (node (lf 114908697059465) (lf 13422649416) (lf 114908697059465) (lf 114908697059465)) (lf 12282388627) (lf 1794203) (lf 3326251)) (node (lf 118207768879239) (lf 95509714816837451367415836) (lf 15168209060) (lf 3506545)) (node (lf 6509764625) (lf 127007486189767) (lf 140203773255855) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 123709085573321) (lf 141304358904033)) (node (node (lf 14161207443) (lf 14362173526) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 15101173917) (lf 3522881)) (node (lf 828746454143238280) (lf 4228309023) (lf 1071983720075411622) (lf 3473791)) (node (lf 10773132750418740527108) (lf 44535120453641) (lf 1085498367919390896) (lf 98966650126366))) (node (node (node (lf 110512261111943) (lf 126456051843126) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 8855446076609906966672) (lf 3318163)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974313) (lf 69825364418639) (lf 3359055)) (node (lf 1286173) (lf 1144019321196232862) (lf 1925347) (lf 123154966773776)) (node (lf 56628540137479) (lf 647235) (lf 696373) (lf 12080021539))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 1679555) (lf 17181909176)) (node (node (lf 110511187370117) (lf 138550679928886) (lf 110511187370117) (lf 110511187370117)) (lf 16040452239) (lf 14430134419) (lf 3482023)) (node (node (lf 99516071190661) (lf 16643981419) (lf 99516071190661) (lf 99516071190661)) (lf 136901614297241) (lf 123710025195679) (lf 3359063)) (node (lf 12684861595) (lf 581699) (lf 13429788191944845393964) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 1679501) (lf 17249050813)) (node (node (lf 918828892453707908) (lf 16107724912) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 118211661586583) (lf 3326247)) (node (lf 47832447049751) (lf 9224227824150620029082) (lf 1843297) (lf 3506535)) (node (lf 6509813785) (lf 13758931077) (lf 110621361578709332567638062) (lf 15771828248))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 8781650092566125265038) (lf 140204578824383)) (node (node (lf 936845489248256136) (lf 117661971955796) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136010772) (lf 16846119067) (lf 3359031)) (node (lf 100615985488007) (lf 139100905971885) (lf 1612349146718330950) (lf 3449251)) (node (lf 303139) (lf 127008023109831) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 15772057652) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 132505178595473) (lf 1157564759124410608)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 101717107957927) (lf 16980222109) (lf 3408201)) (node (lf 101165338624136) (lf 69823216672815) (lf 66527500754985) (lf 86871082516496)) (node (lf 11342749829) (lf 12101532530700077023240) (lf 2056403) (lf 116558836432926)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 1794243) (lf 16980599003)) (node (node (lf 110512261177481) (lf 14227767363) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 186922681532436) (lf 3178761)) (node (node (lf 117108525670533) (lf 17046683755) (lf 117108525670533) (lf 117108525670533)) (lf 136901614182553) (lf 140202833862863) (lf 3539287)) (node (lf 1302559) (lf 1859779) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 16912449571) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 5302181903) (lf 69826438225983)) (node (node (lf 113810124972175) (lf 16913031292) (lf 113810124972175) (lf 113810124972175)) (lf 1080961229026328720) (lf 122060220711062) (lf 3457321)) (node (lf 87421443301523) (lf 8389107771) (lf 17248821457) (lf 3211631)) (node (lf 1946361873) (lf 47834058006599) (lf 132507192058031) (lf 139648178307096))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 53331750395977) (lf 1153061708313116862)) (node (node (lf 1234000593027235859) (lf 15772319828) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103915996881045) (lf 16980336853) (lf 3506487)) (node (lf 7896026202252887867526) (lf 1135011022429913244) (lf 1612349146650951718) (lf 3187075)) (node (lf 1466531) (lf 8486466157489772093634) (lf 13577312604388730732592) (lf 131951865233436))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488437388) (lf 123709085556881) (lf 1157563659344281824)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 1826911) (lf 3539273)) (node (lf 120407194837147) (lf 140200551866527) (lf 62129453998121) (lf 98965710602256)) (node (lf 12148056197) (lf 114912455614601) (lf 1728691) (lf 10604077086)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 14027432133) (lf 16846119099)) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 117112082825364) (lf 3178773)) (node (node (lf 7822122132367603810436) (lf 139654083887216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094124059) (lf 122610245099679) (lf 3318163)) (node (lf 999886538786652302) (lf 11953868503918561476612) (lf 15906480301) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 828759099802157192) (lf 14966989007) (lf 1720444884026638398)) (node (node (lf 927837190414786694) (lf 117661166649416) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840499) (lf 1827035) (lf 3244331)) (node (lf 100615985504407) (lf 4094009373) (lf 15906414757) (lf 3441009)) (node (lf 6509797393) (lf 56630687883271) (lf 140203773452495) (lf 92369446043676))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 53331750363153) (lf 141304359002337)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 846776247694688404) (lf 16980386005) (lf 3375425)) (node (lf 101715094462613) (lf 4228341815) (lf 130857387704486) (lf 3383707)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 141303419347121) (lf 10603487262))) (node (node (node (lf 110510650499207) (lf 116560447045686) (lf 110510650499207) (lf 110510650499207)) (lf 12819243183) (lf 132505178546321) (lf 3227907)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 828762948696850582) (lf 53332690001951) (lf 3260747)) (node (lf 981871590655615122) (lf 140200551768223) (lf 909419) (lf 109960827043856)) (node (lf 30239321546759) (lf 110514207752328) (lf 991285) (lf 139648580960286)))) (node (node (node (node (lf 1409359877) (lf 15436374118) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929636) (lf 1679557) (lf 141304224768189)) (node (node (lf 112710479126669) (lf 876611) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 188022797295638) (lf 3277083)) (node (lf 47830836387863) (lf 12819325083) (lf 140202699579551) (lf 3359079)) (node (lf 253981) (lf 117111478853765) (lf 62129856897071) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 16040714439) (lf 141304358985919)) (node (node (lf 792713258540826760) (lf 131954818023496) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550824083) (lf 14967070931) (lf 3375413)) (node (lf 118209782161559) (lf 103916399665309) (lf 129757540286628) (lf 3539313)) (node (lf 794649) (lf 113812943986823) (lf 9372026984762366017742) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 132505178595529) (lf 141304224751857)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 170428463505446) (lf 16980385949) (lf 3547567)) (node (lf 84122707067016) (lf 8523341879) (lf 66528037642343) (lf 3506559)) (node (lf 99517413531813) (lf 44535120437257) (lf 9445818464107209818288) (lf 100066161770526))) (node (node (node (lf 84122371432581) (lf 12214689846) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 14430150867) (lf 3326211)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974297) (lf 69825364418591) (lf 3375445)) (node (lf 4093878299) (lf 516145) (lf 2056427) (lf 126453501706256)) (node (lf 88859811120685952352403462) (lf 745551) (lf 2039929) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1794253) (lf 2039992)) (node (node (lf 110512261111941) (lf 139650191573046) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715618958) (lf 14698569875) (lf 3514795)) (node (node (lf 117108257235077) (lf 16644923512) (lf 117108257235077) (lf 117108257235077)) (lf 101716973658265) (lf 123710025162959) (lf 3424599)) (node (lf 10537312397) (lf 1614019) (lf 16980517101) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 15906480269) (lf 16980484285)) (node (node (lf 87420906365063) (lf 16643981379) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 122060220809414) (lf 3375401)) (node (lf 47832446984199) (lf 1548349) (lf 6510338129) (lf 3539303)) (node (lf 253969) (lf 14295801989) (lf 110621361574202983892762670) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 1712209) (lf 1153061709118554334)) (node (node (lf 936845489248239752) (lf 123159530176596) (lf 936845489248239752) (lf 936845489248239752)) (lf 101716973740197) (lf 15101288661) (lf 3408183)) (node (lf 118208171532423) (lf 139100905971869) (lf 1612349146718330918) (lf 3473785)) (node (lf 319523) (lf 118211393151111) (lf 13577312605488510992464) (lf 126454307012636))) (node (node (node (lf 40133852274697) (lf 131953475846196) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 123709085556937) (lf 1157564759124410592)) (node (node (lf 46731190509587) (lf 126458870415456) (lf 46731190509587) (lf 46731190509587)) (lf 101717107957911) (lf 1135030266031145164) (lf 3424585)) (node (lf 10404369013426501156891) (lf 69823216672799) (lf 57731273269289) (lf 9663963152)) (node (lf 99517413499013) (lf 12101532530700077006856) (lf 2056371) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1053962173398220994) (lf 16980598971)) (node (node (lf 110512261243017) (lf 14228676692) (lf 110512261243017) (lf 110512261243017)) (lf 7583703087) (lf 14295916741) (lf 3211529)) (node (node (lf 117110136348821) (lf 17047576702) (lf 117110136348821) (lf 117110136348821)) (lf 833265998702641304) (lf 123710025097375) (lf 3391835)) (node (lf 87421577519247) (lf 1613893) (lf 139104396091565) (lf 92369177608216))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (lf 828759099802173604) (lf 7449862223) (lf 210015244632158)) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (lf 1080961229026295952) (lf 999917328870719638) (lf 3506473)) (node (lf 100615582834835) (lf 4094074925) (lf 140752589668560) (lf 3285391)) (node (lf 237593) (lf 56630687899719) (lf 140203907735759) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 62127843418185) (lf 1148555359906676926)) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 14698586269) (lf 3522871)) (node (lf 1253401) (lf 1135011022429847708) (lf 127008828350631) (lf 3219847)) (node (lf 1859747) (lf 7896134315035445444742) (lf 141303419363565) (lf 136349911810076))) (node (node (node (lf 79791760533807327459983364) (lf 12214362166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 132505178579089) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 136354475212896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 53332690034775) (lf 3162443)) (node (lf 102815008776339) (lf 105015642808479) (lf 66527500509225) (lf 100065222246416)) (node (lf 6641602578041397330052) (lf 114362699792580) (lf 137454121795762) (lf 131951999451166)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1712333) (lf 9372081034554964132026)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 7583703081) (lf 1761367) (lf 3211543)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 140202699612319) (lf 3375457)) (node (lf 999903581552459926) (lf 117111747322053) (lf 9298240007368015970476) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 16040730831) (lf 1720444884026638398)) (node (node (lf 927837191354310790) (lf 123158724870216) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 1794259) (lf 3260715)) (node (lf 118208171548823) (lf 8389107757) (lf 15839543492) (lf 3457393)) (node (lf 794653) (lf 98531217785703672605851654) (lf 140203773452463) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 62127843385361) (lf 141304358969585)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 15101239453) (lf 3440961)) (node (lf 101715094462601) (lf 8523341883) (lf 127008761233574) (lf 3408255)) (node (lf 29139809902597) (lf 1646665) (lf 1153054011731837136) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 132506252353681) (lf 3252619)) (node (node (lf 117108257235091) (lf 15772467302) (lf 117108257235091) (lf 117108257235091)) (lf 855785096552431766) (lf 69825498701855) (lf 3293515)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 1941739) (lf 116557896908816)) (node (lf 56628540153895) (lf 114362699792520) (lf 1024085) (lf 11274616867)))) (node (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 15906480325) (lf 139105067180221)) (node (node (lf 112711552868493) (lf 1925187) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 188022327394326) (lf 3244321)) (node (lf 30238247673863) (lf 16845889723) (lf 140202699514015) (lf 3408231)) (node (lf 6509813789) (lf 13490495621) (lf 69826572574799) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 13893165199) (lf 141304358887647)) (node (node (lf 936828446616682632) (lf 136352864600136) (lf 936828446616682632) (lf 936828446616682632)) (lf 6863008549520194945170) (lf 16846151899) (lf 3391797)) (node (lf 100615985488019) (lf 139100906021045) (lf 15839297700) (lf 3252619)) (node (lf 794641) (lf 127008023060679) (lf 8855513644349823500462) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 114912858284177) (lf 141304224751841)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 170428463505430) (lf 16980287693) (lf 3178821)) (node (lf 101165338640532) (lf 8523341871) (lf 62129454243913) (lf 3539327)) (node (lf 11611218085) (lf 12101532530700077023300) (lf 1153054011731607728) (lf 10603749406))) (node (node (node (lf 92918464454789) (lf 15772074038) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 14698586323) (lf 3350935)) (node (node (lf 86321931657349) (lf 139653412798566) (lf 86321931657349) (lf 86321931657349)) (lf 136901614297269) (lf 105784551419033653416149022) (lf 3391829)) (node (lf 4093878293) (lf 175926021685296) (lf 1941613) (lf 131951059927056)) (node (lf 100617059377319) (lf 745539) (lf 25233924200) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6248ec3af0935 0xb5a48fc07100fa 0x248608581e70686 0xb5a491c2b305e5) (w 0x18ca492c10b03c2 0x98c0c5492786ce 0x21400c492984c2 0x1464253492b80f2)) (q (w 0x24be3aa8704925b 0x1c8c2a449318dc6 0x1284342c7090d0a 0x24ce1d7856703ee) (w 0x1a6c49ac7550d89 0x13dc493469b85be 0x24e62cd8630926f 0x17b424881e305a9))) (q (q (w 0x24f62f286469277 0x1c1c34187590c65 0x143c282840e927f 0x250e09282de9283) (w 0x1d4a4a2c1370951 0x3e40c549478eaa 0x4cc00c494982d2 0x253604a894b825a)) (q (w 0x13f449fc93f0939 0xee4256494f824a 0xe7424a49518a0e 0x161c46949538222) (w 0xc243034955919e 0xe6c0f1853e92af 0x1d4c3aa874092b3 0x1c143aa86fc92b7)))) (q (q (q (w 0x1bc237ec49b091a 0xc2c426495d8e9e 0x1944300495f860e 0x1c8c39c870892c3) (w 0x25961b982f292c7 0x14da4b3c7510dfd 0x25ae1cd89698b0e 0xefc4b6c2070aad)) (q (w 0x25c61df855692df 0x12aa38cc71b0e31 0x142c2544973877e 0x20d4186886892eb) (w 0x182c314497792be 0x25ee1e084ac92f3 0xd74319497d8a3a 0x26063aa86d492ff))) (q (q (w 0x1b52094c6970251 0x4243e04697926a 0x42442c49838f6e 0x1d5439949859166) (w 0x23424c4c71d130f 0x1a624c5c8690212 0x179c314467b8cf6 0x21b408488d48d33)) (q (w 0x1ae438a86f6931b 0x9324c7c23b0802 0xadc16849918b62 0x126a4cac0fd1327) (w 0xf0400c442d885a 0x26660ee82d6932f 0x1aee11d867f0d75 0x25124cdc20500b9))))) (q (q (q (q (w 0x40c42d49458a3a 0x103a4c1c9830202 0xfda4cec4cf09c2 0x9324cfc3f5082a) (w 0x1d4435f49a184b2 0x20ac45480188d7f 0x268e1e084aa9153 0xbda4d2c34705a1)) (q (w 0xdac12649a783fe 0x26064c087529353 0x180a4d5c6510c05 0xe244cb49ad8612) (w 0x7240e58232932f 0x1d0e3a28742935f 0x14044bd49b18dae 0x26d628584ac9367))) (q (q (w 0x175a4dbc7550e39 0x17b417a49b98b0e 0x26f6268840e9377 0x14ba35cc6b90475) (w 0x261c3a949bf8a22 0x103a4c3c6310ea7 0x624e0c4b5083a 0x624e1c13b0262)) (q (w 0x4c43f0c7d70fc2 0x1f9a4e2c1370276 0x271440a88931296 0x20444a587e4938b) (w 0xbd4400494b911e 0x26924e3c1cb039a 0x105c1fc49a58566 0x103c49583971393)))) (q (q (q (w 0x12524e5c47f0902 0xe244e589cd8736 0x41c07b80189397 0x272e1c489cb139f) (w 0x58a4e8c08b02b9 0x55c0cd49d38116 0x6ac3bc87e7018a 0xe9c24a49d5837e)) (q (w 0xe8c25c84ea93af 0x12524ecc495133a 0x185a4e0c9cf1382 0x92412384bf0c76) (w 0x247e0b4891e8c77 0x273e23e89c10951 0x276e3cd830b10b5 0x11f40aa89d91385))) (q (q (w 0x1e4417f87929387 0xc14185885293b3 0x17e43d549d993b2 0xafc30d85ee93bb) (w 0x277e23e89cf0262 0x624f0c35d05b9 0x14e24f1c0ff01e6 0x6dc3c349e58afe)) (q (w 0x27a620f859693cf 0x64c21d84c10a41 0x1a2438645218336 0x272a4f5c6cf0946) (w 0x272e02d81cb0776 0x17ba4f6c39b0a75 0x26744f349ef8c2a 0x27c63d283890776)))))) (q (q (q (q (q (w 0x8742e681d113c9 0x27d60d5878893e7 0x1e1c3c884e313b9 0x74410e49f7836e) (w 0x26761c4899c93f3 0x126a4fdc30f0c0d 0xb7436686870e16 0x14e24fec35d09e6)) (q (w 0x15b414b821d03a2 0xe3c165849493ff 0x1bac2e683df13ca 0x1abc34186870e6a) (w 0x193c2f289ff0d56 0xeac201843b0b2e 0x15b414b84530f4a 0x26744f349e58f4e))) (q (q (w 0x194432b89e5133b 0x18043cc87a503e2 0x84413d823d0f1e 0x72c303830905fe) (w 0x1e944ce49e580b6 0x27fe3a28706933b 0x280e24d8a018eb2 0x27f43ce83c51339)) (q (w 0xb044ec89e50f5a 0x7c41d5860713ee 0x26764f8854f0aa2 0x1b9a4f2c19b13e9) (w 0x182c32349f18e8a 0x1d643a286c893ef 0x18cc502c2dd0d93 0x28260348760940f)))) (q (q (q (w 0x14dc29d82650b2d 0x28361a2824c9417 0x2832355c7450d55 0x1c1c24d4a0d867e) (w 0x1b141704a0f8d06 0xe9c5054a118d16 0x285615982d29427 0x1eaa50bc4f30935)) (q (w 0x286e3cd8a198bee 0x1e4c17682e913c9 0x286c32887ad13fa 0x125c1e7843f0c0e) (w 0x16c0f883ab0712 0x3124f2c3d7133a 0x13443c34a1d80be 0x1e941c4840f036e))) (q (q (w 0x27964f2879d078a 0xe3c50fc5910a6d 0x1cd435789f29443 0x1b9c37586830d0e) (w 0x27ce2b6829707be 0x894511c5910a71 0xeac30389f30f1e 0x17ba4f9c54f03e2)) (q (w 0x27ca512c2bd0c1e 0x114c2a789e51442 0x14da4f2c65d0f4e 0x11e420a89f38832) (w 0xd041a4824c9443 0x26f627289bc8693 0x66c0ca831d06f1 0x19f633f867c944f))))) (q (q (q (q (w 0x27a233fc2b701c1 0x8d429d825f0baa 0x27a618481e30a72 0xb441b482610499) (w 0x28a6159892305a6 0x14a2515c2b90bdd 0x2862516c75d0e32 0x27964ce879b13ca)) (q (w 0x286a50cc71b0e15 0x26f43c34a2f933a 0x26f63d28389036e 0x18ca4c9c0f91325) (w 0x2762518c2f306a6 0xae41264a338bf6 0x28de08589a4946b 0x1e641dd89bd145d))) (q (q (w 0xd7450349bd93ca 0x1eb430389d913cb 0x17ec2fb87ab0ca2 0x1e6c0f889bd09da) (w 0x18342f7499d933a 0x28be2fd879a937b 0x180251cc5f70f35 0xd9c503499d933a)) (q (w 0x97c2eb4a3b89ee 0x1c2c24f4a3d8bbe 0x28fe17186cd0d0e 0x1c2c34386cd05c1) (w 0x9cc11382108e17 0x2906309824c844f 0x1a1c35782970441 0x15b422983e50dd6)))) (q (q (q (w 0x290e4fe88808d0f 0x1abc522c71b0dd5 0x292611083e5148f 0x19d633b86750009) (w 0x27ba33bc16b032d 0xec0f74a4b8906 0x1aee35d8730949b 0xbca527c38f0a75)) (q (w 0x28d60e5820b146a 0x1ac2528c2b3059d 0x1a2436746b18d12 0x294e101824c8d9f) (w 0x2956229856d07c9 0x1a243614a5780d6 0x1b0e0f48a508d13 0x293a52cc2ff1429))) (q (q (w 0x114c1ef4a4f83a2 0x1ad635a823a94b7 0xb7452ec3530c9d 0x298603583e294bf) (w 0x932379c6f30801 0x1cda531c343067a 0x195c48947378e72 0x197448a4a658ca2)) (q (w 0x2892532ca651236 0x17ec4364a25890a 0x26760de899c94cf 0xb42534c02d0125) (w 0x19743004a6b84c2 0x1a2c36289e094db 0x1ba639c86e88d17 0x1dd2537c0dd057d))))))) (q (q (q (q (q (q (w 0x123222cc45308b2 0x2942340c6810dfe 0xbfc49146ff85fe 0x29ce2c9853894e3) (w 0x19be338866f0009 0x127a338c5fb10d5 0x29de0908a758e16 0x1ab253cc2ff0c0d)) (q (w 0x15f452046ad8e72 0x29ee0b6840e9483 0x29f63dc89fd0fa5 0x192253fc35b05c5) (w 0x72c1134a818c16 0x2a0e1a982e2844f 0x9c42d183570d75 0x285a138c62f0c66))) (q (q (w 0x11f425446bb8756 0x1a0c3ac897e950b 0xe9c29d46838e0e 0x2a1e33486008e0f) (w 0x2212544c3730c9d 0x45c2904a8b8bf2 0x2a3e04d80c2951b 0x2a46254811705c1)) (q (w 0xfe2549c2a70185 0xaec2f74a958736 0x5a40704a978902 0x2a6e1b6864e9533) (w 0x11e254ec1b10f6d 0x2a7e05e80c5013a 0x2a7c550c1b70f6d 0x1a1c02f80690eda)))) (q (q (q (w 0x21741df83c510b2 0x9f4433886d13fa 0x21ac108865d0ca2 0xc2c1868977044e) (w 0x72c0f8830513b2 0x149402d83ab0bfa 0x1e12551c99d029e 0x1a1c02f8069018a)) (q (w 0x18045518606954b 0x2a9e2fd88d29547 0x2674554c3050c0d 0x2ab603e80be9557) (w 0x14da557c0690d0d 0x29362c88a23149a 0x240f783a90a75 0x103c30685ef057e))) (q (q (w 0x120c2074ab1949a 0x1a9a526ca4d1562 0x1b163628ab18eaa 0x91c12489df1499) (w 0x18041868211047a 0xe240e583c50c0e 0xb044ce854f00b6 0x21024efcaab1546)) (q (w 0x237a526c83713fa 0x253405f4a439486 0x1dbc4a6ca270112 0x6dc0df87dd14fa) (w 0x72c0f889fd0356 0x29f631583890756 0x1f9c3e1894d0ef1 0x29f40d581b7037e))))) (q (q (q (q (w 0x10fc219843b0396 0x18ac02d8389079e 0x277c555899d0406 0x1a4062876e929b) (w 0x27f4439868700be 0x1dbc4ea86068edf 0x10cc21d83ab1486 0x19742ef476f887e)) (q (w 0x2934139827b0ede 0x72c0f8894d0422 0x2aac4ce85510756 0xe244ef83cf0866) (w 0xd9c4a7476f80b6 0x253e2fd88d4929b 0x26744eac30d0c0d 0x21441398aa49487))) (q (q (w 0x29944618a430422 0xeac0e581f10ca2 0xf3c21f84331556 0x1dbc300805b0712) (w 0x17ec43a476f93be 0x2312521c9fd13bf 0xefc5518a4d8bf6 0xc3410882491396)) (q (w 0x181c02d81cb1556 0x253c1d58a43133a 0x72c10882491396 0x181c186865100b6) (w 0x2a8c555876f0c02 0x5723b7c1f1133a 0x1e0c09b8193123e 0x278c0d581bf0fe6)))) (q (q (q (w 0x238c02d83890396 0x1f440f883ab13fa 0x84413e827b036e 0x16c0e58607061a) (w 0x2a7c3c1491f910a 0x9f4343805f00d2 0xc341138211109e 0xefc1e288c10c0e)) (q (w 0x16c1d581cb03e2 0x246c32b8a650a4a 0x2aac3b7899d123e 0x24ac0b481929487) (w 0x45c092815d0fe6 0x278c1d581f114ea 0x24ae0e5838900b6 0x10cc02f80c50f05))) (q (q (w 0x23041e78687155e 0x213c13e827b1256 0x181c18682270422 0xe241d581cb03e2) (w 0x267448f8a6500b6 0x290c4718aab110a 0x6dc3e8491f8ede 0x18043b7891f1257)) (q (w 0x247e1ad82dc8edf 0x1dba4f1c3610c65 0xf144e74a438bf2 0xc842f749cf8712) (w 0x17dc43a4a7d8646 0x10044ae8712953f 0x2a8e13e80bc92bb 0x2a6a552c0951559)))))) (q (q (q (q (q (w 0x270c3274a9b8c26 0x92413d89cf1382 0x11f4182830d0422 0x16c1c481cb0c0e) (w 0x1dbc30c85250aa2 0x181a4e0c3c5133a 0x28ec3ed49c38616 0x273c4ec886d026e)) (q (w 0x17dc42d86071382 0x72c0f889c310ca 0x1dbc4ce814f00b6 0x28743b649c19486) (w 0x21642198aaf0d0e 0xeac0f889cb079e 0x272e432805b0712 0x272c4e7c5f710b5))) (q (q (w 0x27f4436865710ce 0x89c42e821104fa 0x2764185830d12ee 0x17f40e581f1060a) (w 0x26740a7805b0756 0x181c4e08a430ede 0x2676130834e8edf 0xd361a6824106a1)) (q (w 0xd4631787530b91 0x18024e0c4f312fd 0x29dc46b476f8ede 0x28ee2fc885e9397) (w 0x23c2521c5fb118d 0x2aae42f8a778bf2 0x29ea557c2ff0c05 0x25040cd8197087e)))) (q (q (q (w 0x107c29c49418712 0x17e448d4a7b8a76 0x23cc55ac65f1567 0x1f4a55bc6010ede) (w 0x1eb455cc1af09ae 0x23cc55b886d1386 0x17dc48d4ab78ede 0x197c55b88d51577)) (q (w 0x2ade3b788f30c02 0x2aaa55ec5f7118d 0x19643b786511386 0x2aaa55fc601156e) (w 0x180455b86590ca2 0x29da555ca790ede 0x302560c6590ca2 0x272a534ca69084e))) (q (q (w 0x21e455f879f0756 0x2adc32c81f11556 0x14da4e5c76f0c02 0x29a6505853b14d2) (w 0x1dea561c47d0929 0xe3c223845714d2 0x1c6c37583e307ca 0x1ac2b682210d5e)) (q (w 0xeac4e583bf116e 0x1e7c14b88eb0a9e 0x84413e8273157e 0x195c47686511556) (w 0x16c0e5821903e2 0x1dbc3008ab70cb2 0x153c4ab88428a9f 0x1dbc3008ab70cb2))))) (q (q (q (q (w 0x196432888f11476 0x153e3b78601156e 0x2da375c4fd13c5 0x1ac11040b784fa) (w 0xb3a4f1c56d1397 0x97c31485e704b2 0x29a605981989477 0x18ba555c0ab0189)) (q (w 0x1d4c2e54ab78b36 0x2afe3a287588ea7 0xaaa562c6630c05 0x2b1e13a837b0482) (w 0x129a564c5310aad 0x14042534acb8a0e 0x12142554acd8906 0x2ac43824acf8286))) (q (q (w 0x1ac03287748e0b 0x2b4608e87e49563 0x127a569c5110c95 0xbd24b1c54b12c6) (w 0x170256ac05900b6 0x24c41f14ad7887a 0x2b6e298855495b3 0x172456ec7450e69)) (q (w 0x13e44c74adf8e42 0x10442c1836306ca 0x1724318862f0856 0x1d1439987590b96) (w 0x152c38e87210eaa 0x172a1b2c59b03ee 0x12ec0bb45838e66 0x2b7e56f85468e3b)))) (q (q (q (w 0xb4a570c04d02c5 0x2b8e0828165005a 0x18da493c4fd124d 0x18de39087450eb2) (w 0x1c8a55fcabf0e41 0x118429747238e72 0x2b96285852e8e73 0x2b9e23085070a5d)) (q (w 0x72c13981390429 0x156a574c2f105e6 0xac0af4aeb8756 0xc5c4ce4aed82c6) (w 0xb5a4cec2d305a2 0x2b743734aef8202 0x115c1f385cd0dcf 0x2ac1434add80d2))) (q (q (w 0x2bc60b58324850f 0xb5a579ca010939 0x22e257ac02b005a 0x234a57bc56f0aca) (w 0x2bee2f88af98be6 0x232257ec5870c51 0x268257fc8cf0b36 0x13c2ab49a184ea)) (q (w 0x2c0e276819a9603 0xb3a582c1090929 0x115c1f34b078bd6 0x2c2e2f582d29613) (w 0x292586c47d1609 0x19f40024b0f884e 0x2c4628484ac8cfb 0xbd2589c06907cd)))))))) (q (q (q (q (q (q (q (w 0x11cc0624b15841e 0x220409287ee962f 0x2c6e055819a9633 0xdea58ec0a70189) (w 0xdc44d44b1f862e 0x2c860f682d29353 0x1924591c27f05e1 0xbd2592c60b06e2)) (q (w 0x2c9e159892304f6 0x2c7a594c60f049a 0xfda58fc923164e 0x29ac1694b2b8786) (w 0x2cb628484a894d7 0x193a597c59b0b91 0xc6c2f74b318b32 0x1b6e36e86da9667))) (q (q (w 0xdbc17b827d0335 0x2cd64d489228dbb 0x1baa59bc3af0a91 0xaaa579c4fd15e6) (w 0x28a458f4b3984b2 0x28a615982d1164e 0x2c7e3b082990f4d 0x258a59dc0ad0889)) (q (w 0x28324b1c59b075e 0x2f2592c2b3164a 0x45259ec04d00a6 0xbc259fc00f000e) (w 0x1d143904b4180ae 0x16241cc85368e43 0x2d0e29885528e8b 0x283a5a2c02f0929)))) (q (q (q (w 0x57a507c75909fa 0x16c45204b47826a 0x22f25a4c64d0c96 0x25925a5c56f0ad6) (w 0x192a5a6c2b3026a 0x2d3e520824d06da 0x84a05bc053016d 0x73415f42138396)) (q (w 0x15f62be8616857f 0x16f22e1c5790b85 0xe241ea45bd8af2 0x16fe2bc85be87ab) (w 0xf421e6c3890799 0xe241e743d18712 0x12261c58488879f 0x8421d4c3870751))) (q (q (w 0x72c10b42118396 0x8560e58214842f 0x17021e9c38907a5 0x15dc2cb45c18af2) (w 0x7be0e481ee8b2f 0x2d3230bc32114dd 0x7244d04a6f85fa 0x2b5e2bc8ad69343)) (q (w 0x7f22c2c5730b09 0xe0c1ca41fd838e 0xede1c283b6872b 0x169a2d2c5750b49) (w 0x15d42d145a78aea 0x7660e281d88b47 0x25f20edc1c503b5 0xc0c303497d828e))))) (q (q (q (q (w 0x29fe0928a7e969b 0x10b251dc3451475 0xa6456e442d89f6 0x258e2af896295bb) (w 0x121b2c56106c9 0x19cc00246798cf2 0x33634980cc800b 0x8ea339c6b30475)) (q (w 0x1bbc200423b8d6e 0x1ace37884008d27 0x100235bc6f50801 0x1be420046ef8dee) (w 0x10c637d84308803 0x12ca378c70f0965 0x1d5421844b38e22 0x1bc63a886f08863))) (q (q (w 0x1b82066c71b0199 0x1d3434946e18e9a 0x163a780048d27 0x1aca339c74f0ce5) (w 0x1cfc35046b38e9e 0x8ee397823a8d43 0x19e235bc72f0d6d 0x1c5437746798e2a)) (q (w 0x1a9636986a48ddf 0x62348c6d30d21 0xe2c00c44098812 0xe1e1c380188717) (w 0x62369c8050031 0xe0400c46f59142 0xe261c480188703 0x621c6c38d0031)))) (q (q (q (w 0x103400c4405880a 0x1bde41d8018881b 0x6237cc88b0031 0x22b400c46fb911e) (w 0x1c4645880188e1f 0x6238ac8a50031 0x21c400c471b9126 0x1cfe44d80188e5f)) (q (w 0x623a6c7970031 0x215c00c474f912e 0x1d563b980188ea3 0x103a00cc7bd0031) (w 0x20242074017802e 0x36006840e8ee7 0x1dca009c013081d 0x73430b440f9046))) (q (q (w 0x1b4e0e186d28c2f 0xe0237ac8210de9 0x73c1c64381900e 0x1bde3fc86f6871b) (w 0x1bea37cc80d0df1 0x20bc38746fb9022 0x1c4641987108e1f 0x1c6a38ac8270e29)) (q (w 0x2004397471b902a 0x1cfe40e873e8e5f 0x1d3a3a6c78d0e99 0x1ff43a8474f9032) (w 0x1d563b487548ea3 0xbda00cc7b30031 0x15b456e4769946a 0xcc419987d08ee7)))))) (q (q (q (q (q (w 0x1ef62388a948f2f 0x3400980171151 0x4bc1c347f9920e 0x4bc45448058272) (w 0xd6c4a148098272 0x208e36782de901b 0x1434009483b8ebe 0xadc16948578a06)) (q (w 0x26a4179487183c6 0x21641d788609117 0x192c1418376911f 0x2182449c60b13ee) (w 0xb4a44bc8670b36 0x8141c5489b83c2 0x4bc3a848a19376 0x2cf417a48a58272))) (q (q (w 0x166431848ad8296 0x9d414080bc9163 0x2b7601b82ce946b 0x192a5a8c45307cd) (w 0x7c410e4b538c16 0x2d5e08c867496ab 0x166c5acc1f70a8d 0x112c228840096b7)) (q (w 0x114607c86fa8897 0x2bc25aec5e50955 0x15d42e44af1856a 0x71410e4b5f8ae6) (w 0x5040704b61838e 0x3e40b482b7090a 0x1bbc395858496c7 0x46608c82de8b0b)))) (q (q (q (w 0x2d4a395c6ad0e8d 0x144c3fc4b658a3a 0x2da613c8b3896cf 0x8ee19d823b0da1) (w 0xfc219dc1f70a91 0xee449646d1877a 0x146c28a87f896d7 0x2dbe0fa82e096db)) (q (w 0x243c00680130e21 0x25404080c696e3 0x2c7603a8b1c96e7 0x2a4208fc11f16ad) (w 0x25ea548c47d038e 0x51c4d1497b828e 0x2d5e28d84ac9347 0x2c765b98b1d1151))) (q (q (w 0xa1a5b9c3bf094d 0x194c4fb428786de 0x2dde1b98b5296eb 0x72c2bc827f1419) (w 0x10c022854896f3 0x246c28e87f296f7 0x2dfe2d485de96fb 0x18ba5c0c06b043d)) (q (w 0xd5c3194b838aea 0x2e161df855286af 0xf9a5c3c03b070d 0x11f44b94b8988aa) (w 0x1ab43a385fe9717 0x2e3e5228748971b 0x17fa5c3c1c9170d 0x13b425649b19362))))) (q (q (q (q (w 0x46c1704b918756 0x125420e84ea9727 0x2e5e2d789f6972b 0x2e661a2858f12f1) (w 0x2e6e05684650185 0x2e763b184e30f05 0xe225cfc1f105f1 0xa4435c4ba1802e)) (q (w 0x82c2aa428b8516 0x194c5cc4ba38b5a 0x34009871a974b 0x273246ec8dd002e) (w 0x26a43254ba781fa 0x2ea630586531732 0x1fe25d5c94712fd 0x2d625d6c4e509a2))) (q (q (w 0xf142ad4baf8c6e 0x2ece49a82de9763 0x18ba5b9c47d16e5 0xeac2564bb58b32) (w 0xfda5dcc117176f 0x11a43fc4bbb877e 0x119405f4bbd88ba 0x183c3144bbf815a)) (q (w 0x27dc1418b4e9783 0x18a25cccb9916a6 0x2f0e1268a0d0b1e 0x18125e2c38f07c5) (w 0x4c5c34bc78cae 0x2f2e1ae82de9793 0x2d225e6c6cf0e4d 0x1b3c16e4bcf86ea)))) (q (q (q (w 0x2f4e3af863097a3 0x2dc25eac9470c61 0x1f925b8c90f002e 0x1f8a5ebc8d50a3a) (w 0x18025ecc8c30a3a 0x14743ef4bdb8cae 0x5244b24bdd915e 0x2f86328897897bf)) (q (w 0x193a5f1c65116a5 0x10cc23c4be5887a 0x7340e482ce97cf 0x2fae2f382d297d3) (w 0x2fb625785e90aad 0x625f7c3cb0955 0x2e825f8c10f0222 0x30a5d0c3b90782))) (q (q (w 0x4c38a4bf38542 0x1b525fac903002e 0x3f41c44bb39766 0x2fe623e895297ef) (w 0x2fc25fdc07507ed 0x9fc1084bf181fa 0xfba5fec5570aa6 0x12525ffc3f7005e)) (q (w 0x17dc3f24c0181fa 0xb42602c7f31807 0x1b3c4f04add95ba 0x7dc5ad8727180f) (w 0x2d6e14185be8e4f 0x2f82604cb5313ee 0x12e42be4be18846 0x3036242838a9817))))))) (q (q (q (q (q (q (w 0x19225efc2b317bd 0xb42607c5b106ea 0x1812608c10f14c6 0x17b416a4c138cba) (w 0x305e0c180be982b 0x1702249c49305a9 0x19c5c44c19886e 0x46c1ad82de80cf)) (q (w 0xd640fc82dc9713 0x306e1b882f083f3 0xe141c183df1111 0x31401480c2983b) (w 0x308628984a6983f 0x308e2a9854f0aa9 0x10f41e84c258c56 0x30a618f857c984f))) (q (q (w 0xa40524c2b8c7a 0x14ba616c0c3018a 0x2d2617c50f08b6 0x14140cb81950502) (w 0x166c1a840b58816 0xd4632f86048503 0x292618c6590c09 0x9740188425030e)) (q (w 0xf52018c0bf018a 0xefc56741878876 0x2140828164884b 0x4b409986f69867) (w 0x30de1328978986b 0xf4261cc75d0c69 0x4dc4ba4c3b809e 0x2c060268b00987b)))) (q (q (q (w 0x59261fc13d0951 0x24bc48e4c4180fa 0x4f44dd84aa9887 0x311e03c838a988b) (w 0x12a4624c43b07a1 0x313624284ab1897 0x1c4627c13302c5 0x314e2cd863498a3)) (q (w 0x59262ac36109ee 0x14ea62bc15f0096 0x26c0634c599616 0x31764c4854a98b7) (w 0x317e2c581e90a71 0x1552630c5691095 0x30e23b7c5530ede 0x247461cc59b1432))) (q (q (w 0x3196298853898c7 0x319e07f807d02b5 0x2f2634c5310a6d 0x2c8a635c0ab04e6) (w 0x11f42554b238506 0x31be1078ac898db 0x2d061598b4114e1 0x852638cabf0a8d)) (q (w 0x7c417b4c7380ae 0x31de298876e98eb 0x167c1d6842d0861 0x100c274442d925e) (w 0x31e6497849e8863 0xf9263dc2730429 0x14c0cd4c7d8dc6 0x2afc3184c7f85ee))))) (q (q (q (q (w 0x32061a186c2957f 0x31b2641c10b1641 0x71c16e4c858296 0x3226090849e990f) (w 0x17ba645c9350e81 0x17e44554c8d8a62 0x17dc4464c8f8cbe 0x22aa649c8ab1923)) (q (w 0x17ec42a4c958bee 0xb4415b8b86992f 0x3441c04c9985ae 0x1a0e27986829937) (w 0xc2c64ec5f910a9 0x32863418a16993f 0x3222651c59918ed 0x208c3864ca5870a))) (q (q (w 0x32a62d8864c994f 0x32ae32682850335 0xe0264dc1071935 0xb4416b82b703da) (w 0xe142b48a5a995b 0x17cc4464caf8706 0x32ce0f682d49963 0x16d465ac3bb0aa5)) (q (w 0x6dc27187ba996f 0x32ee0f182d69973 0x16a43234cbd860e 0x330665c8cb0997f) (w 0x3304661c5f11155 0x33160d587de9983 0x572663c47d1289 0x332e07f8cc980fa)))) (q (q (q (w 0x127a660ccc11129 0x2e3c1f14ccd870a 0x16bc286864c999f 0x5c006838099a3) (w 0x227c20b846119a7 0x22ac26a888c99ab 0x330466bc5f10be6 0xe142b783e29983)) (q (w 0x9940f74cd98706 0x3376047816099b7 0xcea66fc1690f75 0x2e3c2ff4ce1870a) (w 0x1ac2b78cd9171f 0x338e288864c99b3 0x1932672c3bf07e9 0x3222673c5af0a3e))) (q (q (w 0xe02674c741125e 0x1512068c0d1021a 0x27b2675c59b157e 0x337c3ef4ced8a62) (w 0x33be0de889499bf 0x2252678c1b70f75 0x1e5265cc4d51972 0x215456e830b0362)) (q (w 0x1eec0bb83190bf6 0xd1c0858cb299e7 0x33de3058c0e99eb 0xe046798cf5192d) (w 0x33044538cb9111a 0xd1c64b4cf38976 0x20e264bc31902ee 0x215456e83090ee6)))))) (q (q (q (q (q (w 0x118c45187710bf6 0x30bc297888919aa 0x15fc006850f0706 0x5d4191862909b2) (w 0x197c64b84dd02ee 0x32e44468cf3112a 0x330445384bb113e 0xc2c6564c978702)) (q (w 0x42c1a381bd0f2a 0xc840bb84dd112a 0x229c25d8c970c2e 0x14ba190c3811982) (w 0x10ec2554c9788c6 0x33c444a4cad8952 0xb4265cc4d909ca 0x6dc66f4cf18616))) (q (q (w 0x143c64b4cdf8356 0x6cc3ef877119e7 0x197c26e87bb033a 0x32e400b8cdf112a) (w 0x2240ad4cb9913e 0x12ec65c832099bf 0x1252190ccc1114e 0x6c444a4cb9883a)) (q (w 0x33c464e4cf58f76 0x17b406f81770632 0x33d43ca8c9b172a 0x6fc3b84c9b9156) (w 0x327c0b2477180fa 0x34419088ab0ee2 0x1dc666088a70702 0x1dc464fc1bd0f29)))) (q (q (q (w 0x330445383211936 0x24b23b8c8950976 0x14642544cf5878a 0x33c40d2879499f3) (w 0x1f7c0c285f910aa 0x3443b880dd02d2 0x330445384bb1936 0x34644a83211156)) (q (w 0x324206ec56719c1 0x34619088ab01a2 0x192a3b8c30d1071 0x215264dc323063a) (w 0x22ac67dc5f91386 0x33fe32c860099fb 0xd6c09289eb1285 0x33ae1c28cea93d7))) (q (q (w 0x3304453832119f9 0x1c8c3ad897e9a03 0x341633186009a07 0x18c2683c6630a5d) (w 0x1c1c6484d0986ba 0x1f7c0b4838103da 0xdfc19c81a30f76 0x5321c0c35d0db6)) (q (w 0x1c4c0cd84ff092e 0x1eec33987df02d2 0xce419b832d0346 0x227440183fb06fe) (w 0x149419088ab07fe 0x536680879501a2 0x48444483bf1121 0x24d435582e313c6))))) (q (q (q (q (w 0x9ec0a686d50dae 0x15540f8821104fa 0x25fc31885990b42 0x14c45fe83810ebe) (w 0x22641848839052e 0xd742fc8ceb10aa 0x1e5468288a30c0e 0xc8445580d11a02)) (q (w 0x5364378cc1114e 0x142c44881210945 0x1d644ff81a30fbe 0xcb6276838512fe) (w 0x34043ca80d1029a 0x3294448414d90de 0x22642988380866f 0x20e41c0c2970ac2))) (q (q (w 0x25fc42a875f0612 0xfee30384ed0bf2 0xfee1fd8d051145 0x24e21ffccd51a0d) (w 0xe0445144a386ba 0x181c18483ff1072 0xfec38685f910aa 0x2ff41df83368703)) (q (w 0x15b444c88890a62 0xffc41c88a30ac2 0x5341c083fb0612 0x1e5425d83211156) (w 0x229c43780d11a02 0x330445386071982 0x53619088ab193a 0x3440a68cff115d)))) (q (q (q (w 0x12a2068ccc1114e 0x296a0a6c4a700b2 0x12b2190c383070a 0xe060a38337878e) (w 0x1f7a1fdc35d18a5 0xc8462a888912f6 0x197c32e88951146 0x1c8c3ad8725148a)) (q (w 0xffe4ab88548643 0x11f40a646738bf6 0x1584190854c8e27 0x194445188af0b36) (w 0x7dc30083850cba 0x1c4c44686731072 0x19ce2b08cea8643 0x1c4c44683211929))) (q (q (w 0x340c06e88888643 0x68c3ef8bdd1346 0x223423e8cfb0f2a 0xffa06ec4ed0bee) (w 0x37441c83ff8bf2 0x18dc2a240dd8642 0x228c457859b06ba 0xfd2401c65d0ca2)) (q (w 0x22341e0839b00f6 0xc3c2af85fb1112 0x1804303865d1146 0xd74675489d90aa) (w 0x194444e88a3115e 0x53c43786010cba 0x228c2b08838913b 0x181c32e83091347))))))))) (q (q (q (q (q (q (q (q (w 0xe144014bdd8c02 0x22745ee86011007 0x268a44ec4ed10de 0x181c32e8803061a) (w 0x22ac44e87950c02 0x21bc19084ed01ba 0x11042e040dd81a2 0xc862ab8553041a)) (q (w 0x4a401c63f0c01 0x12ac25684350906 0x13402b83f7133e 0x268e0a384ae913b) (w 0x156431f84410a45 0x5340a380570982 0x17a41e586010956 0x22bc196879497bb))) (q (q (w 0x12ac0a686590276 0xf2c2f48bdd0c02 0x12b46828320865b 0xf2c2ab80571622) (w 0x223432e8c9497bb 0x3256255847d0c02 0x14ea660c5870a71 0x200c1904cd58752)) (q (w 0x154c02b8c95095a 0x22641e5832d0aae 0x376068886f01ba 0x7ba196c39b1921) (w 0x325629d88038b2a 0x122400983a10a6e 0x270c30b85ef0986 0x18e40de8795061a)))) (q (q (q (w 0x181c2988c770b6a 0x344003800f113e 0x180467f889501ba 0x33ae2cc85588c2f) (w 0xfda650c3851941 0x2c042a9820d1832 0x34061e185311592 0x24c61f189311911)) (q (w 0x20e43ca856d00d6 0xe0c1c283090616 0x340444486071a07 0x22ac45185f910aa) (w 0x328444a865f0cc6 0x21bc30b8601115e 0x185e06e889101a2 0x1c34680c6cf1795))) (q (q (w 0x14e2386ca170242 0x2d6c3254d078592 0x255c41c4d0b8c8e 0xd7442a8d0d8ce6) (w 0x22bc45588a30bf2 0x343e32c865f0cc6 0x1802339c35d0ce5 0x226443788951a1e)) (q (w 0x7dc4fe4d0f8c2e 0x344665088ae93fb 0x22ba689c1f714e9 0x285c50086571382) (w 0x34561c28657115e 0x22aa1fdc4f307f5 0xfea68bc65107fe 0x345c4578a171402))))) (q (q (q (q (w 0xfee1c28d151146 0x1e54457865119f9 0x1c9450c8ca5142e 0x3454451856119c2) (w 0x343c30083fb1072 0x37444886171132 0x2e3a06ec86f070a 0x330a1fdccaf0ad2)) (q (w 0x22241fd88a30ca6 0x188429b46179a22 0x327c58285e91403 0x22ac44688550736) (w 0x185c2f885f30bea 0x185e43780dd114e 0x4a5c7c39b1585 0x17cc4534caf8a36))) (q (q (w 0x34461e384ae9a1f 0x131630784c502ed 0x5d400983c716ad 0x21540848cb90976) (w 0x223423e84e30bea 0x4ec007889f0be6 0x149445386671122 0x130465781749a2b)) (q (w 0x3c1e084df095a 0x330a657c13b09c6 0x12a4260817509c6 0x4ec007847d198e) (w 0x224464f8d151962 0x37445380d10c2e 0xc6618c871c82eb 0x185e44f8caf1985)))) (q (q (q (w 0x13142c383190c51 0x228c2f888ab09c6 0x3c30b888907f6 0x37445380d11962) (w 0x137c009431982ea 0x22bc64d84c10a3e 0x3c44f81771942 0x138c25d85f11156)) (q (w 0x331444685f11156 0x34418c88911a1e 0x5d443780dd114e 0x5d63a085fe81a3) (w 0x2252068c0d1193d 0xfd2068c0d109aa 0x34465843198786 0x532068c0dd114e))) (q (q (w 0x142c4bd43fb8bca 0x229c0688cc2898b 0xe641f840d181ba 0x121407040dd88ce) (w 0x38609880f5056e 0x185e4a889b30025 0x2f0238ec01319a5 0x227c38e49b38b0e)) (q (w 0x2f0613a85dc8e3b 0x185a19bc13b066d 0x1e409d83c101ba 0x185e135859681bb) (w 0x14ea64dc4811399 0x17c0ae4caf8a62 0x334e1ae837e998b 0x345621a84370c99)))))) (q (q (q (q (q (w 0x324a68bc3bb07dd 0x1812649c4d309b2 0x4845e54d198616 0x335c30088a69a37) (w 0xa6c22b85ca9a3b 0x348613485969a3f 0x2222686cd0d1145 0x14c45058d03065a)) (q (w 0x228c4558607113e 0x21541ae8d0d1132 0x198c32c88af191e 0x347432f886f1926) (w 0x3242196ccd7114e 0x2ff41e2871d098e 0x14c4196889117ba 0x343444c86070612))) (q (q (w 0x22bc455885506ba 0x196432f8663191e 0x229c4378c931a3a 0x120c0a6432d99ae) (w 0x323e32f86008e3b 0x15143928a451839 0x15846704c918abe 0x335e14b85ca9927)) (q (w 0x21bc1968ca11129 0x340e14b88389943 0xe6c63484231415 0x171444f85f7111a) (w 0x22bc32885311156 0x1dc2686c6011942 0x6f460e87950ada 0x1ba4686888908a6)))) (q (q (q (w 0xcb444a86070e12 0x324a3b8c3850936 0xffc38488390e46 0x22ac43783850936) (w 0x180465088af0ca2 0x1e523b8c7711132 0x1c9450c8ca519fa 0xffc41c856119c2)) (q (w 0x180432888ab10de 0x22621ffcca1115e 0x65a1ffc3ff1a1a 0x1bb436d837f06a6) (w 0x20e4199856d183a 0x181c4e1830d10aa 0x181c1868d031112 0x32946668795022e))) (q (q (w 0x1f7c27688ab01a2 0x2224229877109ea 0x19441ff832d112a 0x21bc3008ca1115e) (w 0x14c44f48c9c81a3 0x15b402f88991072 0x1ba41ef83e10abe 0x222422980d10e12)) (q (w 0x22bc32888ab07fe 0xe0c44f83851942 0x346300832d112a 0x1e521f0c32d19dd) (w 0x15221ffc3e119f6 0x12144b946e9936e 0x2ff444e85568e13 0x1dc62988725877e))))) (q (q (q (q (w 0x227c1f0879513aa 0x327a068c0d11122 0xcb444a87df93aa 0x34444c86731072) (w 0x22ac3008651115e 0x3242068c86f07fe 0xe1644483850b36 0x251c6518d0910dd)) (q (w 0xe1444c8c1d0dc6 0xcb444a888908a6 0x22ac32888af01a2 0xb7a1c2c60107fe) (w 0x1f7c41c43ff822e 0x34444483850ada 0x33f2068c32d112a 0x180406888a30cba))) (q (q (w 0x11bc04e80c681a3 0x182c1a38afc870b 0x3441f0879488df 0x178421b85d881a3) (w 0x19ce3298cf687c3 0x31a2371c6531731 0xe6c1f747df8736 0x176241cc3b908ba)) (q (w 0x6dc44a486f8b66 0xcb627187bb065a 0x330a3ddc07902b9 0xcb606888a7065a) (w 0x32c2444c3d1094d 0x34606888a7065a 0x882196c5f5114d 0x120c254489183e2)))) (q (q (q (w 0x22762f485369133 0x228e29d8cdb0a6d 0xcb442a48af8bd2 0xcb606882fd060a) (w 0x58a4f4c0f71935 0x22725ccc13900f2 0x4241688b050c4e 0x22ac44688550566)) (q (w 0x3442f885f30bea 0x181c4534c1d865a 0x58a196c32d183a 0x307609c8c85009e) (w 0xb4a642c20705e9 0x2cd45144c918212 0x1340278c449927 0x4245358c92988b))) (q (q (w 0x17d442a82b305fa 0x227e068889f100e 0x229c649caa901a1 0xe9c402489f913e) (w 0xcb40688807113e 0x78c07a82d2865b 0x201e0478162900b 0xcb44468c931a1d)) (q (w 0x227e2868b96865b 0xbe25cbc26303dd 0x78c50a4c9386e6 0x33643ca4a1585f6) (w 0x5c37d4c9b865a 0x32764668013001a 0x298c578c36d15e1 0xa9c150824d1482))))))) (q (q (q (q (q (q (w 0x3d408286fa993f 0x12a41e58c0c9943 0x3fc37d4c0d895a 0xad41674ca581e6) (w 0xec0f74cb183c6 0x8d413982329987 0x25b2166ca0d059a 0x117c59d496d8a62)) (q (w 0x6fc0d587649677 0x33660de89f4999b 0x1d3266dc5690bfd 0x1e940068013002e) (w 0xc7618e817699c3 0x4a569c65515a5 0x23e2677c45b08ce 0x2a0267bc5630ad2))) (q (q (w 0x48416f4cfb9352 0x345fa4cfd926a 0xa41164bf59206 0x120c61040298066) (w 0x340e099815c9843 0x762686c31d0329 0x19e4350812716de 0x16fa0ecc6b90d6a)) (q (w 0x1272350c2850886 0x286424e4b6f89e6 0x250e4a181250d9a 0x28a2687c5f7101d) (w 0x1fea68ec81f0386 0xc1468e8d238bf2 0x12a423e8d0e9a3b 0x281c27684f31026)))) (q (q (q (w 0x71c68e87ff06ba 0x331410d4d0f8c56 0xa5c4f086cb0d5a 0xc3418287f70ffe) (w 0x33160af81c5038e 0x20b432e882501c6 0x57a687c0e31a1e 0xc2c6914d1d81c6)) (q (w 0x20c4328882d1a3a 0x33144184d0f9a1e 0x205c3318659104a 0xdfa662c0e31a1e) (w 0x1d7c49c4d0f8daa 0x181a692c6cf1a3b 0x6ac40b4d2782ae 0x1fec18581649a53))) (q (q (w 0x34b641685f91a57 0x28645b788310ca2 0x34be0e382e10d9a 0x34bc40b865f1a59) (w 0x4d409b87ff1026 0x34a2696cd27022e 0x34a62fc882d0cbe 0x1f52697c5f91059)) (q (w 0x349c6958d2d1a52 0x1baa662c0e3198a 0xa5c5b04d27928e 0x4bc57186d29a53) (w 0x205a695c2b30272 0x71c59b4d2d837a 0x34c64e1878a966f 0x2e060e281c71701))))) (q (q (q (q (w 0x20a244dc1111135 0x6dc3d84d338be2 0x34de2f9880e9a6b 0x34e653c85f31051) (w 0x34da69dc4d51a6d 0x29e44148d3d8212 0x20a407e8d369a7f 0x34e44074d4194f2)) (q (w 0x8146a086d31136 0x34e617d82b305ea 0x35060f0802b0465 0x7744d48af31061) (w 0x51440982330faa 0x3504369814b0096 0xbec40f81c305de 0x34da6a1c0cf022e))) (q (q (w 0xbc402b86d31136 0xacc69c80cf1a86 0x34e617d8a791052 0x2bca6a1c5f11059) (w 0x34e450a4d45823a 0x351e23a83f89a73 0x2e0256dc20b15b5 0x161c6a14b81971a)) (q (w 0x1d9c23a85db1a93 0xa5c14a8599104a 0x26dc5b085470512 0x71c3a587410d62) (w 0x25ac4074d4b9052 0x14c42f885f3105a 0x202c2b2881b12d7 0x15ac412856f1a9b)))) (q (q (q (w 0x29e44148d390fee 0x354623b80c49a9f 0x87c02f8d3f02b5 0x20a42ff874b0d62) (w 0x353c0e281c714f2 0x34ac17e8d390fee 0x13cc3174d2b85fa 0x16643a08947102e)) (q (w 0x11d42ed85a91062 0x71c10f80650ece 0xa5c4128289038a 0x206c3a586b116c2) (w 0x2e0440585ff1a96 0x34ac4148d4f0f16 0x34fe53c8d390fee 0x178469f86611a85))) (q (q (w 0xa2414b882508ea 0x1d9c5c0880b16c2 0x87c695878b00ca 0x71c2ff874b0d62) (w 0x34e43fb8d4f038a 0x209269fca791052 0x34fc6a1c2971a92 0x17fc3a586b116c2)) (q (w 0x1fdc6a78a791052 0x350c5b04d3f9a72 0x20a42ff874b0d62 0x34e43fb8d4f14f2) (w 0x2eec2a3881a9a87 0x209423a85db0b32 0x1fdc14481c7052e 0x204c6a18d4f1a72)))))) (q (q (q (q (q (w 0x19440587671a7e 0x17c695878b1702 0x1ac44db8b61043e 0x71c2ff874b0e82) (w 0x1fdc53c8829038a 0x27825c0cd4f1a72 0x15ac6944bbb8d8a 0x34e62c38c649a57)) (q (w 0x158c40d8d3f83c6 0x1b2c39185469a87 0x352e2f682d28e47 0x2c2c583808f0599) (w 0x161c6a185391016 0x70e0f1881f0386 0x20944188bbb1a55 0xb360e386610caa))) (q (q (w 0x350e2b48d431049 0x5d64f0893502e9 0x27b469b4d4f838e 0x34de40d853103c6) (w 0x15a46a9c55d1016 0x20c416687f71a9e 0x198432a8829104a 0xb365c087ff0cbe)) (q (w 0x350e6a1856f0fed 0x34ec41482cd0c01 0x1c2e385849c859b 0x1e2a69dc1e914e5) (w 0x205c302830b037a 0x8641884d4f859a 0x2e041ae87fe8623 0x1f541a98b649aab)))) (q (q (q (w 0x2e4e0e38b93190e 0x203c27181b10f61 0x1e2c16688170be6 0x35326abcd4f1052) (w 0x20946a6c5ff1a86 0x24d435687411a56 0x15ac4124d598d96 0x2a026a6c5ff1a9a)) (q (w 0x1a440374d5b8b52 0x2d842d282950e62 0x151c2a483b3043e 0x206c1d9c565166e) (w 0x26dc69588251ab6 0x35343a587410d62 0x20c43ea8b651026 0x321c4f0835306b6))) (q (q (w 0x53c18387f71ab2 0xc00081c71aae 0x353c4148239038a 0xeca2d2cb810ffe) (w 0x7140018001038e 0x26dc3a586b10472 0x6fc3b340018e82 0x35242eb400388ea)) (q (w 0x2cdc2cc880b0006 0x1d044db81c70a8e 0x1e2c00087f70386 0x1f545b288130242) (w 0x1694166881706b6 0xb841a988310b8a 0x353c414874b0d9e 0x60e38b810ffe))))) (q (q (q (q (w 0x1fdc4058959101d 0x35346a185f31a92 0x20a400080038bfe 0x322c64340019a9e) (w 0x353c41480010006 0x202a000cb810ffe 0x1d042ff8d4312d6 0x356c1a98c87126a)) (q (w 0x20a441880011036 0x65c087ff1a9e 0xa0e1c1c713c1 0x40e189350e82) (w 0x353c4148b810ffe 0x202c69b87f68003 0x350c2b581c38aba 0x20a400088250bfe))) (q (q (w 0x34ac41242399a9e 0x8e43a586b10002 0x34d211ccd4f1052 0xb3440b83b3868e) (w 0x169469e8cbc8b4b 0x353c41482390fee 0x4845c988128b4b 0x71c4f082e11062)) (q (w 0x17fc6a18d5292b3 0x1fdc4ac89350e82 0x1ffc2d2878b0472 0x20a400088251702) (w 0x34a43fb40019a9e 0x20a432e8309104a 0x24d435687410bfe 0x2e1211cc0010d96)))) (q (q (q (w 0x166c63845a58a62 0x25ae0e389599272 0x1b3c3af8ca30c61 0x205c5c087ff190e) (w 0xd744b5881b059a 0x2e043ff88310cd6 0x2cde2e28001059a 0x29c409851d0335)) (q (w 0x3f43c586d30242 0x78c16b81090222 0x45c3fb87670faa 0x34ac0df835306b6) (w 0x1b3c3588c8705c2 0x17cc2ff880f0e96 0x71c59b86511052 0xb3440b8b810ffe))) (q (q (w 0xb3440b83b30002 0x204c28e8a908767 0x1fdc183878b0242 0x203c3a586b11a56) (w 0xd6c2f985ff0faa 0x355441886511052 0xecc11c8c8705c2 0x45c087ff038e)) (q (w 0x20a40ba88308473 0x8e4412865d0ca6 0x45c087ff038e 0x20a4001866a82eb) (w 0x34c2001c001059a 0x1d040018239837a 0x205c0e389e1126a 0x20c45c087ff059a)))))))) (q (q (q (q (q (q (q (w 0x15ac2b481c28007 0x194c32888251052 0x600081750006 0x278a001c6370a8d) (w 0x1dc4365880b0d5a 0x2094418829713c2 0x71c3008d050cb2 0x1fdc5c087ff103e)) (q (w 0x5d6185878b0612 0x20941ae856112d5 0x1ffc32c86631062 0x70e18487f71702) (w 0x5d60ba881b0c02 0xd74166c6c90c61 0x2e043ff81c713c2 0x1e2c0ba8d2c8767))) (q (q (w 0xea20bac6070616 0x17942574637883e 0x13b455b46c98c9e 0x89c0558b168da7) (w 0x202c02d87670422 0x15542a9805f00ca 0x1f542cc821b13c6 0x14c449383b3052e)) (q (w 0x198c40d8831104a 0x1fdc0e281c30cb2 0x1d7c36586ad0612 0x1e2c09082e10d9e) (w 0x181c0ba88130616 0x18040e38b810ffe 0x5d60e389e480cb 0x205a0e1c4f313c9)))) (q (q (q (w 0x87a032c0650472 0x19469941c78e56 0x2e9a000c001105a 0x10f41e740658902) (w 0x348a1d9c5550473 0x10641fc472b8002 0x16a461247678a6e 0x1cac647882c8fab)) (q (w 0x2dba4b5cd2d124f 0x2a4609086838d06 0x1e2c0ba8aa90ffd 0x194441884f312d6) (w 0x205c395882d0c02 0x17d44144175924e 0x43fd81750fff 0x1fec32e8d2e82eb))) (q (q (w 0xfd240bc6010002 0x138c3d848298756 0x1cac162882d0662 0x71600087fb038a) (w 0x158440587711035 0x1b043568b610ada 0x33143fb8297038a 0x1804303830d060a)) (q (w 0x204c40f896b0f16 0x5d640b882502ea 0x1fec0ba85fb101d 0x14c44b741758002) (w 0x1c260988708838b 0x14ba395c03b0751 0x5d43ff478b88ee 0x1e52000c0010ff6))))) (q (q (q (q (w 0x109c30b4175865a 0x185e17f8b40865b 0x32823cac6531ab5 0x11f467c47b18212) (w 0x11be329846e8fef 0x31323fdc3071009 0x15cc2c247ff801e 0x10b627d842c8ae7)) (q (w 0xabe157823d0561 0x10b2158c2b70ff5 0x1ec454442d8892 0x271c45044fb909a) (w 0x2f222c2cacf0956 0x28243cc47fb802e 0x19544fb48059562 0x203e18186029017))) (q (q (w 0x204e2c782a70bc1 0xb72395c41d0e55 0xebc2a248178626 0x54609081509037) (w 0x1c4240fc60b0bdd 0x127a412c13b0262 0x4445fb482d875e 0x228609182e09063)) (q (w 0x4337869501dd 0x249e0828c4081df 0x25ae09880f502bd 0x25be27b84f511c9) (w 0x25bc3f384f30fe9 0x282631c85ee92df 0x1eba558c5b70c9d 0x1d8a567c765036a)))) (q (q (q (w 0x2b3e567819f0352 0x15ca58bc65113ed 0x9462e385cb04a2 0xdfa534c37514d1) (w 0x12b259bc35d1766 0x18d25a0c04b009e 0xefc56647538ea6 0xd9c09282e296c3)) (q (w 0x2e0627c862e96cb 0x2e4e23684630019 0x9c25d3c65516ed 0x41b242718002) (w 0x19be000866e86cb 0x19f2002c0010009 0x433a467d8002 0x19e600086788ceb))) (q (q (w 0x1ad235cc0010d71 0x44c746b58002 0xa2e000828a931f 0x47a11dc0010475) (w 0x40ec411f8002 0x234c32e88ce8003 0x2ece32e880e83b3 0x98c2ed84430181)) (q (w 0x9642ed4bc98b1e 0x19bc3464bf784ca 0x310604481628d1b 0x172a626c4530ea5) (w 0x1dc0b14c7188a6 0x1d3a645c8a9190f 0x23ac00b800d0026 0x163423485d69943)))))) (q (q (q (q (q (w 0x33e633e8400998b 0x348e24281430951 0x6860d081ad0f5d 0x2c9a0d6c1cb14a5) (w 0x130c0bb4a5385fa 0x2d040ae4d2981be 0x4f45424d2b8276 0x30341e884ac9a5b)) (q (w 0x4a600281289a5f 0x34c611e82470695 0x155a699c2fb14a1 0x3ba69ac2090796) (w 0x13bc3794d378196 0xbf459046f389e2 0xe4467c4d3d820a 0x226e17d889a9a87))) (q (q (w 0x18c410e86ab0eb1 0x35262cd856103ee 0xf3a575c1f115d5 0x16c2a94d4d809e) (w 0x15ec2bc8d4f8aaa 0x268e1e589a29aa7 0x5926aac125147d 0xb726abc163019e)) (q (w 0xe3c2464d5983ee 0x23362f988cc9ab7 0x8825dbcbb70a95 0x31cc1794d5d83ee) (w 0xebc1ef4c7385e2 0x14e466185369abf 0x15ec2bb82431987 0x3d4096815e8487)))) (q (q (q (w 0x2b8602b8ae09ac3 0x1e926b1c5f11215 0x3cc1c447a5837a 0x88a6b2c15d01fe) (w 0x301c3a54b8d971a 0x2f465e8874a980f 0xd3a4ddc9bb0951 0x359e16782d30202)) (q (w 0x27826b4c08b07ed 0x35b63678d6b83ee 0x45c5b74d6f8e96 0x1a36346806e9ae3) (w 0x35ce1da8127093d 0x24e26bac3050c09 0x1ac1114d77928e 0x12ac61d815c9af3))) (q (q (w 0x35ee3a185fe9877 0x1d026becd6f0bfd 0xe6c1f846e98dd2 0x360602d83d09aff) (w 0x15de2bd85770a71 0x354e2aa8d530421 0x343e49a82971a1d 0x15ec12485791aa5)) (q (w 0x15e62fc88648493 0x181c186830b0485 0x15ee47582438f4a 0x206a3d2c6010cbe) (w 0x19642bd4865936e 0xa5c6a4457b8c02 0x924424835d11ee 0x181c17f830910fe))))) (q (q (q (q (w 0x198c481857b121e 0x744300824311d6 0x1e9448585790aee 0x7dc09089628487) (w 0x114c27985288493 0x15e64c4881a8aef 0x15ee24a810309d5 0x25fa3d2cae10429)) (q (w 0x21fe09088499076 0x23de1d78a03156d 0x240e49c898106fd 0x1ad2487c05507a1) (w 0x1354466411f823e 0x262603583e69303 0x280e35a81f50ce9 0xdfa6a4c2970b99))) (q (q (w 0x26044834d53852e 0xbec49149818486 0x361602c83ce9b07 0x242a6c3c66d0c99) (w 0x90c48385f11302 0x1c468148eb91d6 0xbdc0f8854a9217 0x36265d587409303)) (q (w 0x23326c5c947156d 0x241c0db87cb09c6 0x241c6b188eb0486 0xbc1d442438486) (w 0x233602a81948f97 0x172a475cb9f0439 0x2e9a215c42f0856 0x5fc1bf442f8a22)))) (q (q (q (w 0x241e32a8b5282ff 0x8525cfc2530d71 0xdcc0cd805304fa 0x324c3d74ba79926) (w 0x2e9a649c7b90fa6 0x11c10f4ba78a22 0x358e53787e8808f 0x1c3a6c6c47107dd)) (q (w 0x161c2f04d8f80f2 0x40417e89a49b23 0x358e6b188789b27 0x8726cac2fd05e9) (w 0x90c5944d9783b6 0x366610785569653 0x366e00e80230445 0x36763d582fd1109))) (q (q (w 0xb126cfc2b31b29 0x1726d0c1d3065e 0x16a45a14da3814e 0x22dc26e87be9b4b) (w 0x36a62c3853e9b4f 0x36ae3f984dd0f5d 0x1f226d6c0530429 0x26423e4c8e909ba)) (q (w 0x9845a489f7062e 0x182c57e8da90392 0x10402342618486 0x10c01f821e8083) (w 0x173201fc041093e 0xcc5cb40418826 0x112c02084008087 0x7340e582f08083))))))) (q (q (q (q (q (q (w 0x112e091849e808f 0x14c44c8c5a90aa9 0xec403083e29693 0x36be0fb854a972f) (w 0xb7a6b1cd630f3d 0x164c0f74db18246 0x936121824c9b67 0x1da2509c2431425)) (q (w 0x90c1a447698486 0x298e1218a628693 0x2502505c2431415 0x90c4d049418486) (w 0x26a612189a89343 0x2d3a506c2431419 0x90c5144b4f8486 0x2c961218b249453))) (q (q (w 0x222a59ac2431669 0x90c006488b8486 0x4e1218012801b 0x215a00bc243002d) (w 0x90c5d448578486 0x1b8e12186e29753 0x30425e1c2431785 0x90c5d04c118486)) (q (w 0x37612180dc9743 0x33ea392c2430e49 0x90c3b84cfb8486 0x327e1218c9e8ee3) (w 0x2e4a677c24319dd 0x90c3fd4b938486 0x6b612181ac8ff7 0x90e0ba80cb0251)))) (q (q (q (w 0x171c2d3828d0b99 0x36d6096870e8b8f 0x358e42f8d6311e5 0xbda6dbc00d0ea1) (w 0x29bc3e94db9828a 0xb426ddc7b90f5e 0x36f643c82b305fa 0x1cba1acc3590d71)) (q (w 0x335a6dfc00d002e 0x5c3874dc18b36 0x5c009873e9b87 0x78c62c4dc5801a) (w 0x5c0098db698b3 0x7340e482d29b6f 0x372608b815e9b8f 0x372e00680170ded))) (q (q (w 0x32a2607cc0f169d 0x37365068ca986ea 0x224a6e7c3750499 0x34340cd4dd1856a) (w 0xf2058c1330162 0x4c6e14d0d812a 0xcbc35c4dc3801a 0x3b442f43298652)) (q (w 0x16c4506432f8f3e 0x37561d8849e9ba7 0x37446ebc37516a5 0x371c65e82d3141a) (w 0xdd46554cbd83c6 0x2d3c2c986289957 0x19543058cab141a 0x376e1ba864c9bb3))))) (q (q (q (q (w 0x127a130c65304c1 0x2ac26eec1171052 0x32ac5a74ab186ea 0x37560938dd49bbf) (w 0x26626f0c1e3195d 0x26661b889a914c6 0x9326cac2051b29 0x34ca6f1c29f054a)) (q (w 0xda41264de583c6 0xd1c65d4de786de 0x178413c8a0c9977 0x16342348cc50c52) (w 0x378c2d885dc998b 0x18a420b833f141a 0x626f4c60b0b1a 0x37ae00680170026))) (q (q (w 0x1e1c07c810b0e99 0x36561598d949bdb 0x22404182b10ea9 0x147c6504def80ee) (w 0x11b46e14df18a2e 0x372e0098dca9be7 0x172a6dfc0131b7d 0xacc642459d8b3a)) (q (w 0x36e61028db8990b 0x9326fac3530335 0x379c4d34df7864a 0x56a6fcc345141a) (w 0x350a6fdc0770266 0x5143a74d438726 0x3ac33e4dfd827e 0x7746f3467d81ca)))) (q (q (q (w 0x9326ffca0d1a66 0x2602700cde70cee 0x16842e4498186a6 0x95612a85cc8b43) (w 0x380e0a2813f1151 0x15521d9c3b30aad 0x3a43d44e0595ae 0xcb401e4e078f9e)) (q (w 0x26a2705c53f1c13 0x3836178822d04b6 0x45c09a8af30fe1 0x1f14074879e9c1f) (w 0x38464048b3481d3 0x203a598c4ed1661 0x4e408a4e138cc6 0x1baa70ac0cf000e))) (q (q (w 0x350408a4a0f941e 0x7fc50a8e0f019e 0x1fc41d78a0e9c1f 0x383c6428df911f6) (w 0x20ac6f28a0d068e 0x13ec06782f6941f 0x3504117823304ea 0x7fc0f18a150432)) (q (w 0x283c60d891889f7 0x28340ff84fb117e 0xacc41589171bca 0x122c2f985f70c0e) (w 0x283e2cd800289f7 0x2adc3178ca310c1 0x32160ef8a729837 0xbd417b8de70bd6)))))) (q (q (q (q (q (w 0x151c08e81f10fb6 0x275443088970f22 0x12741d5811712da 0x1d644ff87210936) (w 0x217c43684f31836 0x219c407865f0ca2 0x21a43fe886b1766 0x13ee2f985f709f6)) (q (w 0x13ec18182fb10d1 0x4cc45444fb8be6 0x16b42aa480f825a 0x2ece26587f892db) (w 0x306e13e827b0335 0x3506231846d0ff1 0x2bc61268a4115e1 0x203a644c6851911))) (q (q (w 0x37e645f87a91866 0x292707c19f0fe1 0x31405e802908da 0xd14055829d0406) (w 0x37e44034029941a 0x143c3fc4807917e 0x2d60b880b49bf3 0x1fe2403c14f100d)) (q (w 0xa741164e178a2e 0x38660f187811bde 0x37ec0ad80831151 0x10b41d68c7c9bf7) (w 0x7c44b188fa98fb 0x28343c08e190052 0x1fe2014c8071056 0x1434281880789b2)))) (q (q (q (w 0x2bba65ec655197a 0x9d40cd4aef868e 0x37ec0828c8a9c33 0x29cc1264c8b8562) (w 0x386e20e83a89bf7 0x330448881b30051 0x41404182d71616 0x1f3c6458117101e)) (q (w 0x1fc2014c1e315de 0x322a014c029129a 0xcfc4494c8b901e 0x215c6458dd1059e) (w 0x32f408288a909b2 0x220c01489190caa 0x37ea014c2b103c6 0x9cc5068cb1160e))) (q (q (w 0x23c42bc233046a 0x203c6434c8b83c6 0x20c0b24c879152 0x383c1588c87020a) (w 0x2bbc3e7802911de 0x6bc3e7402983c6 0x32c63d48347190f 0xb3c15b84dd0229)) (q (w 0x245c2458cb105ae 0x283208ac1e30bee 0x14ea65ec2d71bae 0x32c416b8b070072) (w 0x245c08a85f303c6 0x1f3a08ac5f30bee 0x1ea2658c4dd033a 0x6f44774dd1837a))))) (q (q (q (q (w 0x245c01487a9022a 0xa627d85f30bee 0x14e208ac12d0e5d 0x37ee29d8dd78c6e) (w 0x383e0808a6305ad 0xcfc6e38cbd1125 0x16642aa4cbd85ae 0x78c4d788569c3b)) (q (w 0x1c0c3678d1a90af 0x26be27988f68e07 0x14ec29c80390c6d 0xa630380288c6f) (w 0x346e1da81fb147d 0xb5c15a81dd0499 0x17dc4784e1f85a2 0x388e09687509c43))) (q (q (w 0x389626584db002d 0x289a713c5f710d5 0x21a2714c4410886 0xa601485f30c0e) (w 0x2332715ca9110a5 0x137470348cd80b2 0x2b4e3058ad29c5b 0x38be3d484dd190d)) (q (w 0x17cc4778e31922e 0x38d62dd864e9c67 0x17ac5a986210a71 0x38c703834705aa) (w 0x17dc0de8e329c6f 0xa44bb83090f52 0x2b62719c2190be6 0x24c256ccdd50762)))) (q (q (q (w 0x2b6433e8401075a 0x10061d48a0a875b 0x17dc33ecc8f10d5 0x17cc719886910be) (w 0x18043288e2695b3 0x2b64090868310da 0x86401489770f22 0x38cc43484fb10a6)) (q (w 0x2f3c5a740298be6 0x2b6607a88a889f7 0x330404180770719 0x2f3e0f182b110ae) (w 0x2eca713c5b51015 0xe6429f4bb389b6 0x14343fc4e338b12 0xad41264e398a06))) (q (q (w 0x385e28f8e169c77 0x38f64768c311229 0x36da653cca71059 0xa271fc4c909b2) (w 0x45c5794e418bf6 0x391609687149c87 0x36d2147c28f0b41 0x10cc1ea45a18266)) (q (w 0x193a6dac3f507f2 0x22a2723c19b0d42 0x4cc08a4e4982d2 0x4cc0968710822b) (w 0x2afe55f85469c97 0x8cc10bc273042d 0x7c41704e4d846a 0x4fc0a2870e9c9f)))))))))) (q (q (q (q (q (q (w 0x250e1ad89429ca3 0xdb433b4e5389ea 0x395623087f88cef 0x206a72bc36f05f1) (w 0xeac675481b8b36 0x201e264880699d7 0x136461784c90ff1 0xed453a4e59917e)) (q (w 0xf3c2ad41fb83f6 0xd661aa8358876b 0x396e2db83751501 0x25e272cce5911dd) (w 0x378c4374e5d8b26 0xf821a0c3410692 0x161c1a089b31bc6 0xf8656b8c768683))) (q (q (w 0x29d272fc3511085 0x29d21d8c1f50762 0x15542a981f10756 0x38a62dc8e289cc3) (w 0xa0c14285211591 0x2c22731c5c104fe 0x11045a94b0980d2 0x219a732c60b0c92)) (q (w 0x399e430885f135e 0x2ff2731ce291cc5 0x2e1c29b42398472 0x38040b4859314e6) (w 0x16e42218441032a 0x2b22539c1350a62 0x17041e78e6984fe 0xdbc56b4a7394e6)))) (q (q (q (w 0x29cc1078c6f05ee 0xe0c6a14a73826a 0x283472e8b4e98df 0x15625a7cb5306ea) (w 0x2bc1264b538b56 0x397625a87f89a87 0x39ae09381f50e15 0x14ea736c20f1151)) (q (w 0x14ea6d9c5371b66 0x155a737c39f03da 0x7b470d4e7180ae 0x14c42c385390a6e) (w 0xf5c2b689111ce7 0x7240e78cc09ceb 0x39e65a5883c9cef 0x39ee428856b1229))) (q (q (w 0x20d273ec5b70aa9 0x23e273fc8670ad6 0x32ba740c8450ad6 0x1fc2741c39f03ca) (w 0x9e456d4e859cb2 0x3a2670285569d0f 0xb82745c0cf0ed1 0x11c46c847238e46)) (q (w 0x39de73b88269b23 0x5c00680130df1 0x159c73a88fa9d1b 0x2d4e1dd8b529ceb) (w 0x39f612681ad1cf9 0x93250fc399143d 0xa845554e8f86da 0x3a462fd88689557))))) (q (q (q (q (w 0x175a65ac5ab1969 0x397432545b38b66 0x163467d89a90b5e 0x182c41589790b1e) (w 0x379c63a458f8ca6 0x6bc3e24c75843a 0x3a4e00381ee9cbb 0x96666182590a71)) (q (w 0x33aa74aca6d1d21 0xdb46e74ceb83e2 0x3a5e1d789fc9b9f 0x178c29b872b0a71) (w 0x3a662c3865d15fa 0x314e6b6875f18a5 0x2a026b6c45f017d 0x9dc1554a818b7e))) (q (q (w 0x1da213bc0c7017e 0x4d40b14e9b9bce 0xc145a34e9d860a 0x166c63b87a09d3f) (w 0x1c1410d4ea18b32 0x1c167318c768437 0x14ea208c4110ae5 0x2ff2751c02f005a)) (q (w 0xd745d74ea58756 0x30bc71f4baf90a6 0x38fe0de885e985f 0x45c3824ea78cbe) (w 0x27644a686830fb6 0x217c24b86071552 0x2eba754c79110da 0x6fc3b6808b1d3a)))) (q (q (q (w 0x21840d585610fb6 0x3a9c3c88ea9112e 0x217c279886710b2 0x1804328886d0cbe) (w 0x2ebe74a85fb106a 0x2a02753c0070471 0x82c72b4a819cca 0x3aa61d48db29caf)) (q (w 0x15d45af857911e9 0x3aae1828a728af3 0x1c1444081170d05 0x31dc41384971d56) (w 0x167c2c14eab91da 0x2b222c1c449085a 0x335c1d583db1122 0x1ac44ff87370936))) (q (q (w 0x2e043af87590eb6 0x21b22cfc2970ada 0x1eda448c5fb12c2 0x214c4ec81b714e6) (w 0x6ac62687db06ba 0x6f43c88c770b32 0xa5c3fe83d7092e 0x149473384f30c56)) (q (w 0x2d42539c8670ada 0x323c42f4b81948e 0x17ec41a8a731ccf 0x224674a8baf1122) (w 0x23ba539c5b715b5 0x22447484e959962 0x3abe0df87809d5b 0x14f2758c4e51c2d)))))) (q (q (q (w 0x28c13180a10752 0x37c26184888147 0xae4515832501bf 0x130e03888a884c7) (w 0x2cc05782850769 0xed60818ca4815f 0x34f244dc2b31135 0x4d408a4ca58566)) (q (w 0x227e32a889e822b 0x3642534c51f14d1 0x14743714d3d8cc2 0x3be0ba80ee8dc7) (w 0x35726c8c55d165d 0x5d43464d5d8aca 0x4a60ba81288d1b 0x2bc269bc1751a6d))) (q (w 0x194c6f44af194c6 0x2d600780b49bd3 0x2c22645c3071915 0xc1c5e74b098ada) (w 0x387e5f48e1e9d67 0x2c22c2c2d90b09 0xbec4cc40b1801e 0x1333)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964235219188644524998660),(1,38387453524891684802379814),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,761165517469425716),(24,936830645841281160),(31,103374078517964623246032903),(32,555401969594952438438998576675246869856304),(33,98967322140813),(35,104465954168995),(50,117111478722707),(51,99135754568056224505602065),(81,71334962240457521801437325),(87,571996610354761193243337285775),(88,67103426701360601071034503),(90,8302021208908934307984),(91,113260906135695),(102,1932058535269662739),(104,1491011),(110,1013428127148482695),(111,117661972979867),(112,968373436022988947),(116,8264843990133075779605),(119,15717068780756244143063044),(138,716156463525953590),(140,1396149973036507155),(143,2150098843603716468584700197396484),(148,16321605477540953080250372),(166,122060220809351),(168,10330568524683177787400),(186,548888),(191,1441185968840482837),(195,1035950524204638342),(208,86871887781905),(214,1040433780048076967),(225,572010484828921894),(226,1040449724912951465),(227,13909313428480787251208),(236,9482747966750479745108),(237,1315079681447600132),(247,810742502202318980),(252,170431214968879),(253,463918594066137095),(254,10847144912193109417990),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981732978822),(269,12654682629889404993544),(275,833265998501306502),(284,591805162583386717836973244550),(285,307041168527758110209454997532),(289,16321605477540953281576964),(292,314470925933311835586177605657),(294,102266259734690),(296,61147003104704681136571173945312116802),(298,111225344837124887364870181),(300,1062973768954421416),(304,1148557009375445188),(305,619038331847659695132846284983),(312,945824577541351404652070551596),(315,72543223797123918272233608),(320,38387564223371075929227312),(323,71937838568131166416920721),(325,1819512527466668073),(327,13577375657532561621039),(343,131953274978448),(344,99517144965267),(351,837769598330101906),(358,170982581846078),(392,1116994424628510761),(396,1040442027995627655),(398,981889732597473426),(400,76775645023140106882039943),(404,1819512527668027438),(406,138554573168781),(407,8264952076524132671509),(411,999917328669024391),(413,13208337187766832390185),(416,77380587593318885206802589),(420,1139514621251829917),(422,138551150149788),(424,139104932864184),(427,210015244501051),(428,1819512527802261548),(434,172884213875445638383925584918761343156265),(448,999917328669073543),(450,8892253978219175354504),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,1459212463857246212),(468,954875284611965060),(470,9683608108583664595687784942796866563357586661384),(472,3210062261837581434887),(473,8523413693230765883526),(474,707149264137011284),(475,12027736546106405347334),(486,1035945575865450695),(487,963883583378350214),(488,1035941177416278150),(489,1035945575462789254),(490,1035945575865442438),(496,76775977105068577468563553),(509,138003609215111),(511,170434436251703),(512,76171182090807096301387908),(514,923326993851793540),(516,932334193106534532),(518,986377388634980484),(519,119860593524899),(520,37480722203630075017445420),(530,1040449724912951443),(533,13577312602189103489072),(534,15237582624165011775561),(535,1148557008301383839),(536,1008926177527193756),(549,1540278906014588947),(552,64079746868077093224218708),(556,900799097895395409),(567,1148557009375109277),(580,981902380739747986),(585,7859200287893102149796),(593,1720444884228038711),(601,230903750811674),(609,74959046177398833338679416),(610,1013428127148531847),(637,77380661380303426583543967),(656,628941247698974383220349649038),(679,1121523314164293758),(697,37480722203628425615786028),(699,12987079847173117632585),(700,69517404073944176476626992),(701,623989487689469876103349305497),(702,1144052860663316666),(705,38387564205347329960124464),(706,64987068543702455215636612),(711,77078356169959118277632120),(715,1135039063399170220),(718,111225344837137533896097839),(719,4685551089369727465719528302387241),(720,9297875169613139968124),(721,13503521126143398363182),(722,130857387614409),(723,13503584176538181550126),(729,9445818463005819134127),(734,1144046262788341966),(735,1080995317645164718),(736,1144046262788145326),(737,1144045712428351662),(739,61151911480016112704235382378603331625),(779,1121500773102297223),(795,1017930077441392789),(797,1157563659545469103),(823,1751936540138848260),(824,138550545711189),(825,1148557009375060127),(826,1787965337157812228),(827,9408839379524156366998),(828,1823994134176776196),(829,3318039),(830,1121520014353989684),(831,7748447747163028619411),(832,229253879201812),(833,572010484828921878),(834,1544791853705510950),(835,34155733401264832295256072),(836,3547445),(837,227057674412070),(838,21761550277852453192908804),(840,3350793),(841,14352044320389790793794),(843,2629943),(844,1153060608666992819),(845,154485544902678),(848,131957436235919),(850,3350823),(853,3449129),(854,3481897),(856,3547433),(857,14499618272979467206722),(858,1783483730447679532),(859,14794766178158820032578),(860,1819512527466643500),(861,1540340482491293783),(863,3416373),(865,846777897297813677),(866,2548009),(868,77077802650529023699435670),(871,3547447),(872,7674777890300112208007),(873,1720497661725778023),(877,3547457),(878,8191183131675536384150),(880,3187015),(881,77078356138419626764943519),(883,3023177),(884,1697914241036107814),(885,210015244443679),(887,14942340130748496445506),(888,229254483370010),(889,119687567288493311217205314),(890,80273342496875),(891,756685010740740136),(892,900800198816596040),(893,954843394345042004),(894,3468379745758919294996),(895,1121499673590669476),(897,1535797297760624665),(898,42208039780443430818801929224256143457),(899,124259109470341),(900,1040449724912705683),(901,423386197419933718),(902,4685909891719534927897),(903,1134987379439861884),(904,1143994578694602878),(905,122060220833927),(906,1080944183911415920),(908,3514721),(909,963850593599782998),(910,122060489285767),(912,3449191),(913,4058752127205888016406),(914,8523413693780588937384),(915,4685981958661636284457),(917,116561655931045),(919,819735405523927094),(923,3481969),(924,1153054010859307215),(927,1035908187637710950),(929,3449209),(930,132506319429833),(934,684627416702812184),(935,1008886589873487968),(936,810728206269186100),(937,314470926191642825358326612016),(938,657604719426961424),(947,1017926229218066568),(948,8523251547150365327510),(951,1121527164602957921),(952,1040449724912943272),(953,4169450589554852831249),(965,1153054010859307153),(970,1148557009375518910),(971,138548934582325),(978,8486331031906617188505),(984,815235655193903188),(989,905307647808536711),(990,1085491219550249096),(996,139095402348572),(997,954875284611965065),(1002,1148554810352263394),(1007,129757875970249),(1008,711649014467035166),(1019,1148536116775346326),(1020,1117012568181407864),(1021,981897982156251301),(1023,1035946125218201747),(1025,8744680027829260558468),(1026,900803498021822473),(1027,1139547060267761784),(1028,9150409303414520447096),(1029,1148557009174143198),(1030,170430141227039),(1031,9150301217023463555192),(1033,9445872508950126370961),(1035,1396149423549374502),(1037,108203546837467972772749385),(1039,1148557008368713906),(1041,238048428613654),(1042,9371914347487110922366),(1044,110514073043015),(1046,1540287703248609302),(1048,7859209291242790887558),(1052,1085485721992159433),(1053,210560637919254),(1060,572008833883758614),(1067,1139511872942579848),(1074,15237506058024617959497),(1079,9445818463005751771311),(1080,828761848581095571),(1087,4685896380920115945497),(1092,69521425950599287018160262),(1093,77075810226508334890238102),(1095,8486403092793753395252),(1096,76473745379914302614069333),(1097,77380661434346623051677854),(1099,8855473082259450224692),(1100,122060489285782),(1101,959367338091946117),(1102,15839420612),(1103,1148557009375469775),(1104,1396163716931960851),(1105,1017921280006226052),(1106,6752319063033396625460),(1108,1116972980930379896),(1110,532369834232725859626782916743),(1111,950367285595668612),(1112,210022760964158),(1126,999908529354784903),(1134,981902380337037398),(1141,6004063715210746853849495322828836),(1147,4685981958111276752969),(1153,4685981958109129048112),(1155,1148557008301703358),(1157,716156463324733575),(1159,1035941177416278159),(1166,1540287703718486089),(1167,170427993604127),(1168,828761848849604741),(1169,855785096552554646),(1170,6936804533563372576901),(1171,828761847507329157),(1172,779213455781740692),(1173,138548935098465),(1174,1148536116574019782),(1175,3383639),(1176,257517825001475639486164705288),(1177,31133308234815862091358230),(1178,3383607),(1179,1720444883153903647),(1180,1720444884228038718),(1181,7859263343236157448361),(1182,1153061708313116883),(1183,572008835561537558),(1184,68009604521225754697244822),(1185,51682885427231),(1186,1148536116573626521),(1187,3383679),(1188,6936791010669057171596),(1189,7822108621017824526366),(1190,69824827285535),(1191,139652204838965),(1192,1013428127551529110),(1193,959382182841196677),(1194,1067469668241768532),(1195,16711590057),(1196,4685981958661636341798),(1197,3137913),(1198,12950091770787864870978),(1199,833265447134494760),(1200,17114833145),(1201,38387564200843729929814038),(1202,9408668240540568117398),(1203,3416405),(1204,139104396001476),(1205,968375087102369939),(1206,1085494518957334694),(1207,1144031963700273247),(1208,1040455773166575782),(1209,1040449725517078678),(1210,1013428127752511638),(1211,833250051756556328),(1212,1153061709319864508),(1213,999917328266420359),(1214,1148536115969646727),(1215,210015244501047),(1216,7261558255355645797758816974585919),(1217,689132662241525788),(1218,7379386762146062336052),(1219,202868419051582),(1220,99135754491495030840434713),(1221,9150274193224595308596),(1222,9371635122109512581172),(1223,262470492037476332793191841836),(1224,1148550411634622630),(1225,846777897163399315),(1226,959370087072440467),(1227,7933005284632488460420),(1228,631407152995754114171500994708),(1229,59848580340445931772117127),(1230,76169374120719644240347284),(1231,112713432350856),(1232,105015844151461),(1233,8523395679382683246727),(1234,9334881264245931221140),(1235,7010591510958125162646),(1236,1148522920622260386),(1237,140204713124024),(1238,140754199945385),(1239,4685981958111478079561),(1240,21542936680),(1241,1153060609002537147),(1242,1013428126947205270),(1243,3383655),(1244,1153060609002946768),(1245,8191322743814277611670),(1246,1139534965237235890),(1247,1153061707440586911),(1248,1720444883154165815),(1249,16711590041),(1250,689133764974657566),(1251,101166009729078),(1252,112713432334472),(1253,89464347903039054343880729),(1254,117112082866324),(1255,116560313163828),(1256,905307647808536721),(1257,905324690440110225),(1258,16711491737),(1259,117112082432133),(1260,1121498015665127448),(1261,9187433413538822389784),(1262,138548666081304),(1263,116560446799925),(1264,170432825581606),(1265,89464679944432381115809817),(1266,69825297047590),(1267,85772108308504),(1268,117111478493331),(1269,423386198426705951),(1270,124259109773476),(1271,1017933926403367090),(1272,3449161),(1273,124258841370820),(1274,86871619936280),(1275,1153061709319880926),(1276,10921215642752396894246),(1277,1121496374854353048),(1278,38387195238940657773371433),(1279,3449175),(1280,141304224563396),(1281,17613609726801645310645872814238875652),(1282,210560637919270),(1283,572008833883758630),(1284,9482775003198496850098),(1285,1135039062660972740),(1286,1139514621721690274),(1287,38387564205356127059689510),(1288,227052842434582),(1289,9298240001319292731525),(1290,100617462030484),(1291,1540300898059345990),(1292,3514711),(1293,138552693424152),(1294,936845489248256009),(1295,139103389196489),(1296,8855455092055700259016),(1297,139103389196452),(1298,1139534964968611987),(1299,76774980719648479999344782),(1300,76773578771606326192816276),(1301,1126024165750956215),(1302,210562987049040),(1303,116558433525784),(1304,115459204999272809710477406),(1305,1121498017745518616),(1306,860283745827127432),(1307,9334881264245931221125),(1308,116558434115608),(1309,9445872477612233072813),(1310,1153054011731607725),(1311,3210048754887929675798),(1312,1148555905367113890),(1313,123159530176565),(1314,3514697),(1315,2695465),(1316,257515709381291302889053274120),(1317,1017933926738911410),(1318,117661971955765),(1319,15167168549),(1320,846777897297813668),(1321,824258249356419222),(1322,99136086609449551411879944),(1323,99136086609449551411879961),(1324,1121496924677243028),(1325,99136086640987943144570948),(1326,1148555359906676799),(1327,93701159985642116536000550),(1328,99135754459968184181399577),(1329,851279847053607069),(1330,1157562001888608368),(1331,139650057355349),(1332,1148531716178305178),(1333,828761849185280148),(1334,16980582641),(1335,1148518522441425049),(1336,1121500773102297238),(1337,140203236188335),(1338,391851654179504150),(1339,138553498271797),(1340,16711606453),(1341,15168282788),(1342,124258908332187),(1343,1396163716931960863),(1344,77380661434356521609183406),(1345,1396220891536605206),(1346,122060220833942),(1347,1144052860529279200),(1348,9408965508355497320607),(1349,138550679355445),(1350,628941247698974383220349583383),(1351,7674638263315883761806),(1352,572010484828921881),(1353,8892267487367984693388),(1354,117111948648584),(1355,1126024165952250003),(1356,63475173286816934754680979),(1357,1148548761762881695),(1358,810733701343641625),(1359,116560447381558),(1360,98966516277300),(1361,6494042135699504857224),(1362,7674552683927042113669),(1363,138552693194805),(1364,16711606425),(1365,8892267488468435869832),(1366,7674534665130284777605),(1367,140754199961781),(1368,9408965504507206557855),(1369,139654889193525),(1370,9482770505096359821365),(1371,1720444884228038750),(1372,1144038014705451033),(1373,139654889193557),(1374,123159530414176),(1375,4685968447862754230310),(1376,1157565308677652533),(1377,118211795779732),(1378,136905372737720),(1379,9372026958370261237918),(1380,15503769766),(1381,1013428127752904902),(1382,123709756727494),(1383,86871888756833),(1384,7822131103828367581207),(1385,1148557008301441183),(1386,896317493198864519),(1387,1144046262788087982),(1388,74960079226594357287092344),(1389,130857387352239),(1390,846777897163571333),(1391,34156213174255431560069158),(1392,101166278189191),(1393,828761849185116293),(1394,1153045214095081631),(1395,1153054010859249871),(1396,569509848836932697064733999257),(1397,1071983720074371111),(1398,101165338640517),(1399,9334881263145278742681),(1400,77075699505508196780597405),(1401,69824827088918),(1402,846777897163235461),(1403,1035937873579024425),(1404,138552693194873),(1405,16913170553),(1406,1153060609606951100),(1407,8855473099851636269140),(1408,127008760733831),(1409,855771350442295391),(1410,959382182505652377),(1411,1022420481855627428),(1412,12101573059248096878609),(1413,1022418282630906004),(1414,968391031027835033),(1415,1067447680156934276),(1416,1148541614467629206),(1417,99135754491495030840434705),(1418,8523224525002509566087),(1419,1148557009912447198),(1420,8855256897381701705751),(1421,8191210148874180280465),(1422,5030552625516973389041000359534712),(1423,8855121781692070961176),(1424,828761849185075333),(1425,1076461478293684399),(1426,633902378470018916152197423266),(1427,828762948898250902),(1428,626473526762809314453939830934),(1429,1040445876621869191),(1430,1148541614467727510),(1431,111225861386506744800010288),(1432,1148555356684542047),(1433,1017928977191755954),(1434,77075810226509984157679766),(1435,571990141716267030),(1436,1080961229026295973),(1437,71939277553794800009076881),(1438,792725353370058887),(1439,954848893111279751),(1440,122060220211335),(1441,15973802182),(1442,959382179284066437),(1443,828762947421675668),(1444,140203907670182),(1445,1080973869852729385),(1446,16711606441),(1447,77380661434346622715969695),(1448,99136086640987943144554504),(1449,1085494517682479270),(1450,10921224649951651635236),(1451,968387732626989206),(1452,13208364209916567019561),(1453,1080995317645164735),(1454,138003139313814),(1455,1657386792460812336),(1456,1040455223679312073),(1457,968373436358566035),(1458,11437553330685045162015),(1459,77078171589914098054824056),(1460,1080995314088083621),(1461,1148536116574019785),(1462,9150589481488032718968),(1463,1540300898059345942),(1464,1144034165945630846),(1465,1040453574143418569),(1466,1148557009375576286),(1467,9445881522747390484639),(1468,1139542110049312935),(1469,1612345848115683335),(1470,9298163434072474353694),(1471,9445881516150924902576),(1472,89766911538974567040581640),(1473,210015244607582),(1474,1071983720075550921),(1475,108312969494662),(1476,170427993546777),(1477,1040449725718405270),(1478,4464580466589988847624),(1479,118211795820692),(1480,118207567093831),(1481,1013429776952729733),(1482,76170591758968490734878868),(1483,99135754523020228232028167),(1484,905324692453400711),(1485,8892262985418564313228),(1486,959345893788844048),(1487,14905446626656816316453),(1488,65894390187793823386845316),(1489,1085494518957400239),(1490,1148557009375109293),(1491,631418941572030871145016451222),(1492,77078356138423475190014114),(1493,227057674731575),(1494,1139547058992291960),(1495,626472922152257967014455976008),(1496,8781690634858913194150),(1497,1117016416471720056),(1498,210022760964190),(1499,886432171444096440866301599782),(1500,122060219670551),(1501,163286000001062),(1502,9150670547930928717944),(1503,8892262976071775912072),(1504,77380144857966262831538351),(1505,633901773896662832675353378978),(1506,12101951378659562012680),(1507,140204444623032),(1508,5132046379694588535287042039488648),(1509,170432825581590),(1510,2941239),(1511,9335137969974447251609),(1512,207262103035942),(1513,237503035326526),(1514,227057674862654),(1515,8228216247351033626654),(1516,8228216240753963761694),(1517,17114800369),(1518,9187519004481194483847),(1519,9408807852679108141215),(1520,1148557009912176828),(1521,1148557009912316094),(1522,9408965499558397796542),(1523,8855446076609772716231),(1524,103366442524835),(1525,1130504673687797908),(1526,8523395679381877997718),(1527,1040449725516660871),(1528,959366236432547868),(1529,8892267488467496321164),(1530,1080983771162443888),(1531,1085498366040055973),(1532,968391031363379333),(1533,936859236700397703),(1534,8523413684433464918150),(1535,114362699792517),(1536,959382182505652371),(1537,116558836768798),(1538,138552693473310),(1539,207266465112102),(1540,77380661434356521609445582),(1541,139654890217658),(1542,8523395679379461947524),(1543,633902378359572659780545953951),(1544,64382089111547529435299997),(1545,139104932995256),(1546,950362887616233620),(1547,7674552685026553741448),(1548,1144046262788169902),(1549,999895335752163478),(1550,7933059319583089041543),(1551,936845489248256133),(1552,140202431144134),(1553,1121527164602957950),(1554,1148554810150936802),(1555,1076486768202145926),(1556,1144052860663316671),(1557,1157563659545428159),(1558,62871669684270893469147278),(1559,77380587521257993372164148),(1560,140204444491960),(1561,905324692319182981),(1562,6198822165229935296552),(1563,9445881522745108701349),(1564,12655038453846748414014),(1565,569517405582639575214419263636),(1566,1013428127752511641),(1567,999917328870596761),(1568,828755250437603473),(1569,1860043277261791305),(1570,7932928714642126086279),(1571,63778253305456582278062212),(1572,1035950523265114246),(1573,69521167673658758919274630),(1574,2576145827361938038853907807453232),(1575,828749752879349895),(1576,828749752879423623),(1577,38387564200847577482453033),(1578,14093884491596093464607),(1579,101165338624135),(1580,882806694182461588),(1581,7674638263315883761800),(1582,13614192579538177277990),(1583,132506319233197),(1584,8855193826645483528232),(1585,38387564200847579160322110),(1586,15839584420),(1587,6789108968389319204997),(1588,15839584452),(1589,6457112614357020278920),(1590,118211795796118),(1591,262470492295739760873408970758),(1592,111225344864159682557190192),(1593,69520245219352135872135336),(1594,402924898390401051614844615763555439157284),(1595,136905171460193),(1596,227054990180374),(1597,1035925232349929606),(1598,314470925970205327583498280968),(1599,67102393580122876247457927),(1600,828762948898234525),(1601,828761849185149061),(1602,139103388934313),(1603,136349911810073),(1604,31435871731111196889497625),(1605,9334957824339279626393),(1606,137454457340082),(1607,16980582625),(1608,7859141737249454194841),(1609,440756830163169145189180882972),(1610,71637193663833783150116996),(1611,1153045214564835473),(1612,7268863942938726662278),(1613,66525352976425),(1614,981901280825409620),(1615,631422264494694302494345109649),(1616,1008926177124515936),(1617,136904700715105),(1618,100617461899397),(1619,3800421132488084480022),(1620,9445881516150320652447),(1621,9445881505701805940886),(1622,118211594543254),(1623,15503753380),(1624,1139547060267057183),(1625,846776247694557317),(1626,1085494518957596873),(1627,1148544913740783817),(1628,117112082899092),(1629,9334881263145614286996),(1630,5192928284427612446227116366004372),(1631,9445881521099398504670),(1632,139104396001444),(1633,1062973768954380456),(1634,633901773896662843122056077474),(1635,1148536116774953113),(1636,689133216293068933),(1637,707149264204210309),(1638,10604380257),(1639,13909313446075121041416),(1640,9445881516150522241214),(1641,1441221703773904944),(1642,8338883196601329025156),(1643,13577312605488242360361),(1644,10604445793),(1645,206716307120201),(1646,7416419872881677353108),(1647,6789163011584847675537),(1648,981897982155882520),(1649,9445881514501254660255),(1650,1040449724913057928),(1651,9445881516149314142367),(1652,1697904892972556313),(1653,127001042673703),(1654,127007888842916),(1655,1013429776953188487),(1656,9187325324955051303060),(1657,1153045213557809297),(1658,1148544913002610895),(1659,1080990362527146057),(1660,262470492037476332790507159556),(1661,77380661434355418943291554),(1662,1860034479021023257),(1663,17114800353),(1664,238052790689814),(1665,716156463324659847),(1666,16712081633),(1667,1062973769558466741),(1668,210015244632119),(1669,77380661420845722727334094),(1670,59243416400319521383055493),(1671,1400681610680434729),(1672,8191322758109539254407),(1673,3800421130838347161622),(1674,1153061706366836926),(1675,1040445877025054916),(1676,140754199945369),(1677,3800421126440300494855),(1678,1945624865596563518),(1679,13577312605488242302993),(1680,1135039063399170237),(1681,122060220588179),(1682,1400689310684733502),(1683,227057674674207),(1684,116010960257179),(1685,999917325045104775),(1686,999917329071923353),(1687,549710364806472495737670254724),(1688,103915929854108),(1689,846777347407683748),(1690,1040455773166313607),(1691,15717068780757343856017412),(1692,139104396042404),(1693,139103388999853),(1694,1139543211977023664),(1695,1139543212379513001),(1696,9150598490336890331256),(1697,6862963503626974257287),(1698,69824827088921),(1699,1085478024269406344),(1700,13577312604388730732585),(1701,950360688592978068),(1702,963883583378350217),(1703,130857387704455),(1704,8892344050210917433480),(1705,1441214007326769193),(1706,3210048754887929675807),(1707,101165338615944),(1708,1396172513494884393),(1709,186930197864468),(1710,89464975227449398050234376),(1711,99135754595085519656919108),(1712,828761847910047891),(1713,67704494910301063121977368),(1714,60150036978056947540492422),(1715,623978001639660807331530440857),(1716,936859236700463249),(1717,1396185710385881129),(1718,7637857349764979458184),(1719,1697926885419704361),(1720,1540314094212227159),(1721,1540287703248461831),(1722,140754199961753),(1723,1860056472676524094),(1724,89464347903039054343864345),(1725,28253823080),(1726,4686017987458655248425),(1727,959381083329708168),(1728,1035941177416278183),(1729,855784546662424726),(1730,963883583378350231),(1731,631425591512845717163984273598),(1732,207266465431607),(1733,1860056472676524126),(1734,1085491218744918212),(1735,76169742915970285777748092),(1736,111225861422538290866479152),(1737,1139511323186667673),(1738,6752323575429251383431),(1739,6004316231097827095129925926305796),(1740,1040455772025577607),(1741,10920940892388331790341),(1742,9297992278594801811480),(1743,824258248752439446),(1744,1387137825308483604),(1745,59847953106111429574983815),(1746,140203907670214),(1747,1139520663330553884),(1748,139104395755684),(1749,1013396785898700828),(1750,1035923583082487951),(1751,108202919607636518030991401),(1752,1396163717401862163),(1753,9335070422577039343748),(1754,8486466154740724072582),(1755,981897982156111924),(1756,7010591510957722427527),(1757,54709649410832983379918876),(1758,67706782689426603701436470),(1759,981897982156128310),(1760,111225861386504545709457449),(1761,1135026966690889852),(1762,1035947774888738918),(1763,101167217795220),(1764,101165338624023),(1765,981897982156013608),(1766,5192928284428313593642551459725471),(1767,1148522919883980959),(1768,136349643374689),(1769,77078356138432821441503394),(1770,1540278906215915527),(1771,8338883194402104443012),(1772,631425892895669297297103249558),(1773,9445881514501053210783),(1774,12618478277704708849751),(1775,77380661294707545201696918),(1776,127006747828393),(1777,1085469776657326242),(1778,103366375415977),(1779,860288145685758111),(1780,77078356138414129206861986),(1781,981897982155915292),(1782,6678405983748827086872),(1783,815244451555385360),(1784,9408848406517640323168),(1785,76170628652454438862200956),(1786,999886538518151231),(1787,619027450555899340452879679642),(1788,74961702855362755492569208),(1789,1017930077441392772),(1790,8264965591174996852832),(1791,626455392838612595821153370271),(1792,549700692219197857197899096214),(1793,9150409306713055330424),(1794,76775645023140105271230630),(1795,9150287705672744869909),(1796,623994324093648022934819766405),(1797,76171181955672715442585733),(1798,42372976196676532995588376372647837832),(1799,55617266207344130883035289),(1800,42374172858843148554837362301851435128),(1801,1121528813467394217),(1802,7822243731756700311687),(1803,9408956492908697215096),(1804,8191151602079024464014),(1805,116561655931012),(1806,127008760971375),(1807,6936804533563708219540),(1808,138553498271829),(1809,54407528636407517608443956),(1810,123708883837075),(1811,9408979015306290381007),(1812,76775608129641511350689942),(1813,55012766192342647716610073),(1814,76473708689079342333599765),(1815,1139547060267319416),(1816,1117016412847571064),(1817,132504910110884),(1818,9408965499558397722799),(1819,347130056125311215210834548183136954130453),(1820,9408956494009484279928),(1821,815249950523097250),(1822,9187559513781452013664),(1823,123157382332441),(1824,92915712581717),(1825,83021651435551),(1826,72541415930626955229036656),(1827,631424986754742959875395149974),(1828,74959267587872811111186552),(1829,9371662145907978174590),(1830,69520023849408354581545094),(1831,170435509936150),(1832,9297983259302731743356),(1833,53332152868895),(1834,74962293160180313788874872),(1835,8523220018653901873302),(1836,77380587624817691030454344),(1837,9445881522747994398879),(1838,123155772080153),(1839,9335173998770593202216),(1840,8781690634850322014230),(1841,5152326322788222396874676898095254),(1842,1153061709319626942),(1843,1139547607002775604),(1844,131407143289007),(1845,423386197419958279),(1846,74961924036119613473325176),(1847,124258304303237),(1848,1040455772025315463),(1849,9335137995815051133109),(1850,626472621101453230870937280553),(1851,16979878000),(1852,8855337967673156640840),(1853,9372026945722454581353),(1854,77077544414110445611589794),(1855,8855247895680609230900),(1856,8855473075661977755750),(1857,127007083274373),(1858,77380587624796248942903326),(1859,127005875380399),(1860,9372026980363782176934),(1861,69822476674255792762953875),(1862,981897982156275784),(1863,9408699760789754757279),(1864,136351522422869),(1865,810742502202318983),(1866,1139547053220429855),(1867,38387195238940657974698025),(1868,9335174030109628235964),(1869,69822255308817260636004502),(1870,1121496923200757896),(1871,1121496923200757908),(1872,75261240653228356362051608),(1873,15167725701),(1874,8523413675636432093255),(1875,591805162583386717836973244549),(1876,626465972009548977187404972164),(1877,23204159875856816929230434106734176959748872470615),(1878,9334863241596990316629),(1879,136349106503777),(1880,77078356169949220726612088),(1881,1139543209023971481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346a714c5b51c51 0x9f40574d1b824e 0x3ad66e38a28815f 0x28c25e4c2a71791) (w 0x112463e4a318bce 0x31f62888dd88893 0x102138cb8304e1 0x55c6ee40418706)) (q (w 0x37665f18e368707 0x2c24c9c3471325 0x11945e440b18816 0x1065af80409793) (w 0x1eb26eeca791121 0x270c4798e37837a 0x54275bc961191e 0x3adc448415180d6))) (q (q (w 0x3ae617f89aa9d6f 0x1f4a75dc1bd11e5 0x6dc3e94ebd835e 0x3b060de88e69d7f) (w 0x1efa761cb4f1125 0xdb45e14ec5835e 0x3b2618589aa9d8f 0x1f1a765c511169d)) (q (w 0xd6c6aa4ecd836e 0x3b3e0db87be9aab 0x32046fe8de714e1 0x397440c82ff146e) (w 0x270c3c94a378fd2 0x341c57e4ed1837a 0x323c43c4d078b0e 0xe643fd4ed19da2)))) (q (q (q (w 0x32d46348c650c1a 0x197460985871a0e 0x15c7314d078a62 0xeec59d8ac917fa) (w 0x13446504ed38a62 0x3b4e64784e51da6 0x24fc3bd84ed1cba 0x323c3f48d070372)) (q (w 0x68c1ae862b092e 0x3b5676881210d06 0x17842eb82790499 0x11d440983471366) (w 0x1dec3e2865d0b0e 0x24e40dc81af11da 0x7dc17186cf0ebe 0x1a0c1ae88e71032))) (q (q (w 0x3b4476a8c8f0242 0x4843418da69027 0x204e7688813035e 0x1e2463b8d071cc5) (w 0x1e7c3418117024a 0x18ac24b8c8f1386 0x158427980029a0f 0x15fc56f40038b36)) (q (w 0x45c4e9877c95bf 0x1e8434181bf0616 0xc3cf4da791ce 0x369c0fb89c30f4e) (w 0x341c53686010cbe 0x37744098ed106ba 0x304a683c8911d6e 0x204c68387990616))))) (q (q (q (q (w 0x3b564488eb71bba 0x37744098d190f31 0x204e68388911d6e 0x45c31584970e09) (w 0x1f8c32f88b70d06 0x7dc0014ed7929a 0x197c45b8ed71172 0x341c76a88bd1026)) (q (w 0x22446ee8ed106ba 0x6f442140039d6e 0x341e17f83511027 0x13746eec1af0f69) (w 0x1a0c76ac8431da3 0x341e68388370242 0x1daa76bcaa9106d 0x1a0c0df811713a6))) (q (q (w 0x3b5c68c865f1086 0x20f4683878f0616 0xe75b88910006 0x161c74c82c918c9) (w 0x274e0de88788ed7 0x68c4e981bd146d 0x28dc32f8aae946f 0x13740d787b89a0f)) (q (w 0x28de51b8d071daf 0xd74090869b02a1 0x6dc3e64151946e 0x26bc3d3469b91da) (w 0x1b0e50686c2946f 0xb04683c9d90c0d 0x6dc3dc4ed982a2 0xa5c75087529db7)))) (q (q (q (w 0x1e9c27984530ada 0x33e276ec35d0f3e 0x1fba67cc44f00c6 0x3132755c62b1d56) (w 0x56a76fc4f31946 0x1fa43a781331602 0x3aac2b682971dbe 0x404577899303da)) (q (w 0x3aae298830b07ae 0x1d7c2aa86b116a9 0x167c0e8897f0b32 0x14c41c78c6f0a76) (w 0x49c14b856d0b06 0x167e1ae893f0246 0x2d5631a86810ead 0x16642a983ab0df9))) (q (q (w 0x14c41ae859f16aa 0x36c401f8c6e8b3f 0x1ccc36786b1125e 0x3754637403f8e7a) (w 0x1a9c49a892f1b62 0xfc6a483dd0446 0x14dc29d857f03a2 0xfe14b856d071e)) (q (w 0x1cdc2e484110b95 0xdfc19a848d0e02 0xf745ea86d487bb 0x1b3c54682e287bb) (w 0xf8c50e877a8823 0x9ec20886ed1612 0x844219843f04e6 0xeac0f8805b079e)))))) (q (q (q (q (q (w 0xf742cc85530aaa 0x1f142cf84f9007e 0x160c76f88e90fd2 0x3aac34d856d052e) (w 0xf5c24b86190a62 0x25341ae82d902ea 0x3b645368edd0c56 0x3a5c47c441182a2)) (q (w 0x1c439f469b91da 0x2bbc4c9815b03da 0x45c3be8ecd0202 0x1bf674b8683037e) (w 0x48c38f8c6f0d01 0x166c4b1854b09f2 0x7dc1d78d1b18c6 0x15e437e88e70e03))) (q (q (w 0x1a6c14b856d0b06 0x29b476e830b0822 0x104676c835d02a2 0xf5c245876b1825) (w 0x1a6e18583508af3 0xe3c2a486810e3d 0x14fc0fb83af0ace 0x3a6418582c90f42)) (q (w 0x122c2bc8c130b0e 0x15e676c815107ae 0x167e4e187a30b3d 0x1ac41108c2d1009) (w 0x2c2461687608dfb 0x10cc05986fd0dda 0xf3c11382110806 0x15542a981f100b6)))) (q (q (q (w 0x13743c383dd0b32 0x1e242cf84f9007e 0x15b414b8583129a 0x270c69d87a30f4e) (w 0x125c30c85310c06 0xb640a8817507ae 0x104432f8ed906ba 0x160c38043dd8af2)) (q (w 0x1e9c3d0856d052e 0xf7468c835d0f46 0x3b64208865f0af2 0x159c47c415182a2) (w 0x29e441b43dd8ada 0x304c425441182a2 0x1c122bcc4f311ee 0x1e3c3ec830b1826))) (q (q (w 0x1a0c0de8117024a 0x54431584971086 0x3b44208c41105b2 0xc2c72f459f82a2) (w 0x1044292859f0f1e 0xc2c3c7441182a2 0x10444228579037a 0x54476a841182a2)) (q (w 0x15e434d878e8af3 0xc0a884111086 0x299a001c8911d6e 0x17ec42f41519356) (w 0x17ec3c84411837a 0xc18684110af3 0x104467f8a668823 0x3214126415182a2))))) (q (q (q (q (w 0x17ec5a688528823 0x30ba34dc0030b3f 0x217c42c87db0cbe 0x48434181a30bf6) (w 0x17ec4ea87908dfb 0xc0a8869b0dfa 0x1eda34dc00312ae 0xc342bc46fd835e)) (q (w 0x1c7e0908ca68e03 0x3984367859917a5 0x1c7c430853105be 0x167c09085fb06ba) (w 0xc34d81510e02 0xe00189570c0e 0x45c0f88e630aa9 0x14c43158bcb13c2))) (q (q (w 0x167e2f382f882a3 0x3a4234dc5051bf1 0xd045d647018006 0x36121a0c82b0ca6) (w 0x6dc3e7471f887a 0x1c044b1cd930ed7 0x23bc0018dd10006 0x39b250ec0031106)) (q (w 0x3ad417a8add01ea 0x45c47d8a53141a 0xacc415849d123a 0x38bc50e4a6785fa) (w 0x7a45944a8d8006 0x2c261598afd059e 0x20245848a531419 0x198454682fd194a)))) (q (q (q (w 0xc44187011056 0x2c6c7004a1d943a 0x2e6456c4b099bce 0xbf409a8b4715da) (w 0x2c6e0ce87f095b3 0x2a346c987cf15b2 0x2ca600187011106 0x17bc07a820f0715)) (q (w 0x20245188eb505ea 0x23ec3ae8ca50a62 0x20ac53388f71432 0x246450e89110566) (w 0x1c044418a8d05fa 0x28760018b29117e 0x22a40f48de718fd 0xb3c1688add01ea))) (q (q (w 0x1fc409a86dd141a 0xbf450e84ed09fa 0x20ac44182b3151a 0x287600189190e02) (w 0x4843418e2f11dd 0xc50e87a91232 0x22a405380309463 0x274423980f5020a)) (q (w 0x38a43fc4a678116 0x1f3c2ac84d109ca 0x23ec24d81b70756 0x1d640f881f713fe) (w 0x1a0c08b897f140e 0x1fc41ae88ef09e6 0x1c04645884d129a 0x246416c8a311056))))))) (q (q (q (q (q (q (w 0x1e02546c003143a 0x1f3c5338b298366 0x28641c14a6789ba 0xb7c1cf8c330d9a) (w 0x2a345338117101e 0x1c04518894d0fe2 0xc48c8a1d06ba 0x215c51187ca8707)) (q (w 0x1f2e29881e31bc2 0xb74533cbcd0a91 0xebc2b38a8d83ee 0x3acc739884d11f6) (w 0x1c0424589111462 0x22fc48c8a1d06ba 0x2e7a518c0030706 0x1bc433c8223062a))) (q (q (w 0x12341c98c6f07b2 0x259c4ff837f0936 0x1d640f986db0d62 0x281c091875f0eae) (w 0x241449f8e6b12fe 0x160c50e835d114e 0x22fc518856d052e 0xe4e00189190706)) (q (w 0xf8a1ecc6810d8d 0x1bc62b683df19f2 0x31bc37886810dc9 0x1a0609181270932) (w 0x1a740be831502cd 0x31bc1bf86b7019a 0x24d41ec86d50722 0x1a0416f83b10d9a)))) (q (q (q (w 0xa5c2c1839309f2 0xd7445389050ada 0x22fc50e8a31129a 0x33600189190706) (w 0x257c3d487030919 0xe3c1d4802f10ae 0x23ec2988de11446 0x213472081e30abe)) (q (w 0x1c042458a31019a 0xe0c45f8919143a 0x374c67d40cd8006 0x2e94329882b0b1e) (w 0xc5670b8c0e82cf 0x20ac3298cc5174a 0x250c3f843838c16 0x59c44188bf0706))) (q (q (w 0xe460018701019a 0x1b1c13089671ab5 0x32fc47d81f714fe 0xe0c3f8839109da) (w 0x59c44186530c16 0xc45f8701019a 0xe0e0928e8484c3 0x98600182611221)) (q (w 0x182c72d8ec70f29 0x1a1448e43918ca6 0xe4447d83af03ee 0x220c415848b1cea) (w 0xc38080cd02ce 0x24cc73988fa8727 0x122c1c987f1024a 0x1c0406681671106))))) (q (q (q (q (w 0x2bf21c9c3d70006 0x7dc6aa87f11b9a 0x13b465f88fb075e 0x182c41582610726) (w 0x24440b388830ca6 0x9860018701019a 0x2e94329860b0629 0x2f3a18ac82b1bd2)) (q (w 0x1fc40d187a912be 0x2444130884d062a 0x9860018701019a 0x374218ac42312f1) (w 0x10bc477870114de 0xe4e00180cd1106 0x2cd450681e9059d 0x4743d482fd14a6))) (q (q (w 0x220c15983930fe2 0x33438080031056 0x16d459d43b1822e 0x19541c143d98a3e) (w 0x5cc192438391de 0xdb61b682b50b1f 0x1fe45588a0d049a 0x32dc69d8a1f1c2e)) (q (w 0x20ac2b088fb0a62 0x3ac43b546818c16 0xc06681250fe2 0x9341b687f88d0b) (w 0x32dc69d8a1f141a 0x182c41585311562 0x117c60b819486db 0x1e040458bad015a)))) (q (q (q (w 0x1a140db87cf037e 0x1ea409287f1022e 0x22fc1d883830242 0x1ea21c1c003019a) (w 0x1f3a1d8c0030346 0x1c041d88d93033e 0xc1c987f11106 0xb3c0f48b34833f)) (q (w 0xbf46528b251012 0xacc001882b0762 0x23bc06686550e02 0x220c1c987f1033e) (w 0xdb447d419f8006 0x1f3c3858eb103ee 0xc0668701036e 0xec60d587f08727))) (q (q (w 0x8721c9c0030726 0x6fc03746858ac2 0x874020801f0d22 0x1ab439b848d0442) (w 0x7ec36386cb12ce 0xdb447d81f705c2 0x13bc3f881bd0d02 0xe4c27684f509e2)) (q (w 0xa5c45f80cd0e02 0xe0c1308003109a 0x195472c4041833e 0xc066804111de) (w 0x1bc74a87f080df 0x1ea2020c0030082 0x20ac0de806f9916 0x1040018701117e)))))) (q (q (q (q (q (w 0x20ac0d7806e833f 0x13743e78041117e 0xc380819f11de 0x294c3618b348083) (w 0xc6e8882b05fa 0x1be08b80cd0e02 0x2cd45928c3714a1 0x1fc408e87a905fa)) (q (w 0x1bc477842f0caa 0x33438080031056 0x385c0ca406f822e 0x25240b4809d0172) (w 0x574038807d1152 0x1f3c3c083470202 0x45c05cc1b7037e 0x4843d481250fe2))) (q (q (w 0x47463e88ee823b 0x1bc44181250fe2 0x1c04001882b022e 0x1c5c294406f819a) (w 0x67e229849d125e 0x64405f84370c9d 0x2545d6818b015a 0x203c1a3810100fa)) (q (w 0x6fc05c87cf0f02 0x13b427a87f1036e 0x1c040de87a9033e 0x98402080cd0c16) (w 0x3b2a020c00300de 0x2c6c037c6551056 0x10447784dd0f9e 0xe06687010006)))) (q (q (q (w 0x23ea020c2b51cf9 0x2e61eb855f0f96 0x1e1a066c16d032d 0x3a40fdc1b7037a) (w 0x98607182ff134a 0xe0e1eb8baf0006 0xe4e1e1820d1591 0x1ac46d385611b35)) (q (w 0x6dc3af870501de 0xb0424b8ea10c6a 0xd7427987a7052e 0x1a0c09380cb022e) (w 0x1e4c3d6894d0f12 0xdfc12981da81df 0x1a8c35686d5043a 0xb8c33c86cb126a))) (q (q (w 0x239c0fb85611a36 0x1e3c53680ee83b7 0x3b4c0ed40ef837a 0x1fa427681b90ef6) (w 0x23b44a6893f052e 0x3941ae812114da 0x210c479887901d6 0x344077879f01d2)) (q (w 0xf5c5d783830582 0x3a62072c003092e 0x15b476f40eb8916 0x1e8453687a7052e) (w 0x1eb43c98e9706ba 0x9840de87990f1e 0x262441186ec81df 0x14c401f83ad089e))))) (q (q (q (q (w 0x92422484f911ce 0x3ac476893f0ada 0x1ac1a3835d0242 0x3a442188f310f2) (w 0x3bc3cf88b711d2 0x394448826101a2 0x270c448403f8006 0x7dc343403f807e)) (q (w 0x285c144821a81cb 0x2d4c1db85db03e2 0x1fe437084291c52 0x14c42b88a1f0e52) (w 0xf5c2c385c50a82 0x281431a40e9977a 0x23ec0fb89fd0a86 0x24fc093811701d2))) (q (q (w 0x25343f884f306ba 0x281a074c4d11106 0x287c3fc8b5303e2 0x13441ae84f30a62) (w 0x7dc5dd821e81d7 0x7407480eb11f6 0xc0bd8d370046 0x24fc09382c1029e)) (q (w 0x258c44184f306ba 0x14dc27283a88047 0x22fc74b88fb0a62 0x1f3c24585870046) (w 0x53c0db8d370036 0x24fc00181270582 0x258c279888306ba 0x64c02e8e488047)))) (q (q (q (w 0xaac13a82730a42 0x117c05f80c50136 0x22c27287f9015a 0xf9c5238d9a80bb) (w 0x17445f84530ada 0xa5c0df84d10f02 0x9400e80231222 0x6dc3e78d370036)) (q (w 0x253408b81270fe2 0x258c441835d127e 0x37440a78ead0582 0x2134477891909e6) (w 0x760018497007e 0x6ac3c4851f169d 0x13940de878d19c2 0x3ab40fd865109a2))) (q (q (w 0x19447614023803a 0x3ab47648022804b 0x2e041114023803a 0x1760118dd0807f) (w 0x20ac5788e171bb5 0x147c1ba8e3481d3 0x1e5413d8b4881d7 0x9d425a864c81df)) (q (w 0x161c66285d909d2 0x2bf450685b108de 0x1fc20c9c6530c16 0x22fc1d78d550ce6) (w 0x3bc47d81f70326 0x59c57e8883141a 0x20ac305848b0ca6 0x32945358e1081df)))))))) (q (q (q (q (q (q (q (w 0x59e41582fd0566 0x33220edceb106d9 0x193c1d482af0322 0x16d429e826d0316) (w 0x139431081e90146 0x2d3c5588af1175a 0x22fc08e819f09da 0x20ac305848b03b6)) (q (w 0x59c44180ef1222 0x213400180e300ba 0x7475683470046 0x2b46b640a38a62) (w 0x3432077cbad0136 0x66c407839f03da 0x3bc57883750156 0x3ac40df87810116))) (q (q (w 0x220c72987f11056 0xc0718ead02ce 0xebc08e8a7481df 0x3bc45f411d83ee) (w 0x1fc405188fb023a 0x1740b388831ca6 0x3ab4426800301c6 0x8c3b58023003a)) (q (w 0x14c42da8c248047 0x8c4b088ee80bb 0x31bc378401d803a 0x7dc1d78c888047) (w 0x3be647801c8147 0x34c4540831706ed 0x59e1ae8c52823b 0x1ce20cfce19144d)))) (q (q (q (w 0x76e26c88070d36 0x3bc00e8e2d0005 0x7dc53389e08437 0x3bc0ed801c8493) (w 0x3bc037801c83b7 0x1b7427688f680df 0xb4474d8a0d11f6 0xbf4159813514d6)) (q (w 0x126401142619056 0x375416f863309f2 0x24d4497894713e2 0xd740bf86d50dae) (w 0x39c011c2611106 0x24642c184dd0f9e 0xa5c2b68ead00de 0x38c72c81db1222))) (q (q (w 0x241400e85250006 0x86c077884d114e 0x76e13a864c80df 0x1bc3f88cb10039) (w 0x1cdc365406f81de 0x9b626e801c84c3 0x11142ac80b30421 0x5c22d8e290776)) (q (w 0x27443dd88a9016a 0x39bc50f880f0d36 0x23ea05acad90a62 0x1b544a380b51272) (w 0x2b64441835d02fe 0x2d6426829701c6 0x22fc2b685830045 0x229c48280e3016a))))) (q (q (q (q (w 0x213414b86551232 0x7403786611222 0x1f3c073821b1d5a 0x8e00180ef04da) (w 0xbf465288091d69 0x8c3f8894d1106 0x246400180e30436 0x3bc00e806f0caa)) (q (w 0x3b4715401d9d5a 0x25842bc80ed10da 0xc197801d169a 0x30e424e4023991e) (w 0x8a037c4f306ba 0xe1a011c01d13aa 0x21c442b839f00f6 0x255c01140b598b2))) (q (q (w 0x39e7488023803a 0x220c548846f1231 0x257c17d87a91c0e 0x23bc00e82190006) (w 0x220a076c0e70046 0x1ea47038a91134a 0x3be011800301c6 0x17ac15a83750821)) (q (w 0x78c75882d51bb2 0x2a4448c8e530fe2 0x1ea47038883068e 0xc071895f05f6) (w 0x8c00e882b0432 0x86e5068e1e82ff 0x22fc073817f0169 0x74415800301c6)))) (q (q (q (w 0x3ba05ac02311de 0x21a4477801d1d66 0x3b607680230bf6 0x246475983411c0d) (w 0xc2fd886901da 0xb52076c023003a 0x2a441a389190082 0x257c44187a91c0e)) (q (w 0x39c05c81e3142a 0x157c47d8531190a 0x23bc05a80ed1222 0x86400180e30916) (w 0x8c00e8e411056 0x2d62dc83ce8083 0x864001895f1c59 0x39c0208023003a))) (q (q (w 0xc0718cba8083 0x3b602080e7003a 0x3b47038eb30039 0x3be01180e70006) (w 0x244405c8c8b117d 0x1040768e0701de 0xc2458e4101ce 0xe011882b003a)) (q (w 0x76421856511cd 0x8e2ae85651095 0x106421856b11d9 0x2e65a58c611cf1) (w 0x285c6038ceb0c69 0x1d044a3892f09e6 0xfa420a83a881cf 0x28342d885d681db)))))) (q (q (q (q (q (w 0x194c0c98afd08e2 0x2402077c5870c16 0xa0bfc8470ad6 0xd7407340038be6) (w 0x9b61e183888327 0x166417c83530c69 0x45c2ab85590bd6 0x251c50b849d0756)) (q (w 0x4a2157c4f3125e 0x64c50b849d008a 0x4a63a0892f09e6 0x20ca197c0170fc1) (w 0xd060e581cf1322 0x4c00b800d0719 0x219c2ae886086db 0xe0e0998e2286ef))) (q (q (w 0xeb645e855d1171 0x2a621dbc4e30f89 0x68c3f843e98902 0x213464788428823) (w 0xe6c50086008893 0x12361d58bc488df 0x231c2a1c4dd0f81 0x323c00181af076e)) (q (w 0x13544774571837a 0xc46881bd0af3 0x137c6e545718ae2 0x6f422445d9899a) (w 0x19ce6478e3e8893 0x1e1c00184e30f35 0x1ea4647879f036e 0x138c37d45718ae2)))) (q (q (q (w 0x5400580110f66 0x1a462fa885a8d03 0x1a760e681cb05e9 0x15c40de85f50f21) (w 0x198432988f28d6f 0x15c62fa85708d87 0x216c363c4d510bd 0x1ade00186b70ae2)) (q (w 0x5b40c78b93017d 0x1b76056819a8d97 0x136464e46e18a1e 0x137c6f546e58992) (w 0x6f43e246ed899a 0x79438346f189c6 0x13542a147018a62 0x1b2e04a86ca8a87))) (q (q (w 0x1ae619583350d71 0x3272259c4f90965 0x6bc2a1470388c6 0x27fc35d8ac88e0b) (w 0x1b3c4f081f10eb2 0x1eb235dc9c10ebe 0x17d4477470b92c2 0x4c00b83868e2f)) (q (w 0x1ca61d383a1081e 0x2dba05ac0b50aad 0x138c3e747578242 0x60e980008f77) (w 0x23e5c3ab1591 0x1fd2000c2d901a2 0x147c58b4809834a 0x21c60d187e89047))))) (q (q (q (q (w 0x36da1d9c0110765 0x2fa448c4cd09be 0x3c2453c035005e 0x3c60ba866f0d2a) (w 0x279a121c2430939 0x138c3c3466f89c6 0x252623f8c8c8d2b 0x1b1e36384d50e2d)) (q (w 0x22a238bc0a7017d 0xcc41db495f8bea 0x1fa449a815092c7 0x2cdc1bf81250daa) (w 0x258c554887906ba 0x27544218297092e 0x217c4798a6d11da 0x54635b86c7191e))) (q (q (w 0xc0a8869111a1 0xc0a888c7191e 0xe6c44e89cc82a3 0x3dc38a46c78b0e) (w 0x124e249853c913b 0x17ba4b1c9351019 0x4843c4496788fe 0x178c57e4125824a)) (q (w 0x264672785569313 0x33824d2c3af1a25 0x140c65f49fd899a 0x28562fa886c93ff) (w 0x1dea50bc51f1951 0x17d442f4a1d88ca 0x133426f8ca09463 0x378c437824c948f)))) (q (q (q (w 0x161c2f1860f190a 0x299e0fb8c8890df 0x16e410683c90ab5 0xeb667b83ac94eb) (w 0x22e254cc40f0715 0x2b661ee88bd0ac2 0x212c41e855f1089 0x1434713483d95b2)) (q (w 0x212e2b380a2908b 0x2c6e6738a171d1d 0x8f45a7c2a11859 0x1f1c0d887a096ab) (w 0x2e060568c2c96df 0x182c6738a171d8d 0x90e6cd8242942f 0x2e7e06182671859))) (q (q (w 0x138c5d6c1b70f69 0x11941508b9e975f 0x1ebc5ce8a0d0166 0x6fc3db86810dda) (w 0xc30c81ab036e 0x9325cfc4df09c6 0x119405681e916aa 0x1bb43d78b9d0926)) (q (w 0x6dc0df87b70d02 0x26cc2f185e70356 0x137c2fa8b9f15fa 0x161c001861909c6) (w 0x2e7e0ce87e88d03 0x1f145188819142e 0x285e34084e3148e 0x22da5ddc2a10499))))))) (q (q (q (q (q (q (w 0x2ef62b785d708ba 0x6cc3bd846516a9 0x28340ce87e90166 0x137c52387c51462) (w 0x2f16340881909c6 0x210c00e85ab1779 0x1dec2328b4e977b 0x1bac3f480b30366)) (q (w 0x17fc1268741128e 0x17d442f849303d2 0x137c52387c5177a 0x26cc2f185e709c6) (w 0x285c4798bc515fa 0x1a062c386811032 0x57250bc4e30f69 0x111c04580311ae2))) (q (q (w 0x1ebc3df8787015a 0x2e7437685770a52 0x22c1f84b4f89c6 0x2f165f487fc977b) (w 0x2f3650685bb1bb5 0x1f32391c1f70e45 0x1a040db8bcf89c6 0x17d427187b697a7)) (q (w 0x2fa627187d297ab 0x9525eac1b717a9 0x19d434686b508a6 0x35cc10e88a1003e) (w 0xd543e381f71aba 0x9346dd826f1cb6 0x1f4c3c387b30f5e 0x2f542718345067e)))) (q (q (q (w 0x5d40df81b70356 0x24bc35886cf037a 0x1d2c36d837f0e82 0x1d1c39b8b5f064e) (w 0x9562b582970bfe 0x4d472b8d8b0f8d 0x1ebc3dc8a0d0566 0x1d045ea84e30f66)) (q (w 0x1b6c12a8cd309e6 0xa5c2b585ff0e96 0xc9c0d581b7142e 0x6f40db869517a6) (w 0xaac13c81da84ab 0x35242238c2c83b7 0x147c2bf859303b6 0x1f4c3d780ad12f2))) (q (q (w 0x138c26f86ed173a 0x6ac0db81bf0c32 0x17fc3a38737175e 0x76e5e982550d02) (w 0x3a042988cb70bb1 0x15ac73d80230172 0x76e5e9868103b6 0x6fc0de81b7169d)) (q (w 0x1d2449787190356 0x2ebc2b585ff0e82 0x18645e981db09e6 0x147c5e68a3083b7) (w 0x291c3e2819d0fd2 0x76c40c88f309c6 0x9be0ed8a3084ab 0x1fa43cf813514a5))))) (q (q (q (q (w 0xdfc43c8361035e 0x9bc50689b119a6 0x95419380411032 0x210c34088ed052e) (w 0x9560ed83b703b6 0x16644fb851f173d 0xa5c3a387370b92 0x23b402088430bfe)) (q (w 0x291c4bc857f0d02 0x95447984e30f8a 0x166c391426f83b6 0xb8457584a08bb3) (w 0x33f2250c5310242 0x17242cc84a10c5a 0x24bc3a586cf0afe 0x17fc3a387370e82))) (q (q (w 0x128609085d911ce 0x42417e81351451 0xe6c1dd8bbc8bb3 0x12cc4c7844f116e) (w 0xcac0d9817d0ef6 0x1d0c36d837f066a 0x10a447488950e96 0x364447385ff088e)) (q (w 0x18b614b828f1a92 0x1e7c3168d7b0e69 0x15fc14b835d0942 0x18b60848dbc8943) (w 0x18b435ac1af0f3d 0x4b40cd44a18942 0x10243bd8a350166 0x6cc02f87e909da)))) (q (q (q (w 0x88c375897f14ea 0x35bc358894711ce 0x17fc40c874b0e82 0x1ac447540b38d6a) (w 0x1fa43a58de71bfa 0x18b43cf8d450bfe 0x93405280b310f2 0x124c0e881e903da)) (q (w 0x18a42f185e70c1e 0x217c26f8a470942 0x10440c817b0bea 0x23b414b826f04aa) (w 0xedc0ed88430d02 0x1c40ad404183b6 0x76e5c1890c8167 0xe5212ac0ab16a9))) (q (q (w 0x114c52a83df00c6 0x169c11b857284df 0x1cb413783af0b8e 0x15d434986b30dbe) (w 0x291464d845304a2 0x17fc3a387370e92 0x9462988a00846f 0x9be05c8e810736)) (q (w 0xe3c2bf81d10a7d 0x1a458985cd0446 0x74463242998532 0xabc1078018872b) (w 0x4a43dc83a70192 0x1f1c29881930a6e 0x3261d787410fa6 0xf6c3e383950445)))))) (q (q (q (q (q (w 0xd5c145849b075e 0x24bc3a586b10fa6 0x17fc3a0894703b6 0xdf40ea82228253) (w 0x324319827100c6 0x251c3a586b10fa6 0xff40db81ab037a 0x1d04497891d0936)) (q (w 0x364c44740c98bfe 0x8740e88c6510f6 0x368439886a503fa 0xd7c1be82430b46) (w 0x18cc317897f04e2 0x1d2c34486b10192 0x161c0d581bd128e 0x1274022891d07fa))) (q (q (w 0x17fc3a0892f0936 0x1143778128808b 0x14a43e98429089a 0x1d2438c84e30dda) (w 0x2ebc0de8175036e 0x10432981db0b0e 0x17fc3a089470a4a 0x32603e86f8808b)) (q (w 0x6dc02284e30f7d 0x1e45e48012808b 0xe340f7876309be 0x14dc08481070206) (w 0x27a46d486c7099a 0x6dc2c380450736 0x1160db8bcf037e 0xaaa094c4530a51)))) (q (q (q (w 0x31405f825d01d6 0x1efc056845f0116 0x138c3768b9d0f5e 0x1714335860b0252) (w 0x1042fe8619008a 0x17fc3a487190a4a 0x1160df81b70356 0x1a52094c1bd0cdd)) (q (w 0x1160db81bd008a 0x64e279865317d1 0x156c32781f11505 0x12641d787c70a62) (w 0x2a241ef87b90756 0x352411b85990826 0x1ed43d787cd19ae 0x1d24522874b0d9e))) (q (q (w 0x13b42ff87470e6e 0x75627784f109e6 0x7520edc59914b9 0x182c001861909c6) (w 0x11429381930cd6 0x1042fe81ab036e 0x228434641d58a4a 0x1f1c6b98d5d03ee)) (q (w 0x10241dd87b90036 0x1bb459d8a890162 0xa5c66b89e90b32 0x1ebc3e687bf0ec6) (w 0x1ac436787b50f66 0x1cdc3a0892f0e96 0x138c30585ff0e8e 0x17f40c9866b03aa))))) (q (q (q (q (w 0x6ac0de85250082 0x149c27681bf036e 0x6f40db8695008a 0x1f1c3ef87be808b) (w 0x2eb42b2856f036e 0x64e2718587008a 0x1040c9802304dd 0x2272022c0450a4a)) (q (w 0x36242ff4193820e 0x224183885683ab 0xfe20fec7630f6e 0x1211bc39b011e) (w 0x16036868f0896 0x1b61d584991321 0xf7c1f280210009 0x160ba83af1ae6))) (q (q (w 0x6dc0df84e303f9 0x8609480450bea 0x27a41cd826d07e9 0x230a022c701011e) (w 0x72402241fd8ad2 0x24ec2f7404599da 0x182c73e833f056a 0xf5426f80128487)) (q (w 0x8dc26683f50866 0x245211bc39b011e 0x158c46141fd83fa 0x73c4f6426d91fe) (w 0x78c35b426f8392 0x1b0a022cced008a 0x210c00e88791afa 0x9c601088e70082)))) (q (q (q (w 0x9c2145c3af14c1 0x84518427189aa 0x194c40c85d8855f 0x1bc21abc0210082) (w 0xd5c1afc79f035e 0x17fc3a08d270fd2 0xabc01080410d86 0xe5633c86b886af)) (q (w 0x9c4010801d06ad 0xebc19d427189aa 0x364c0ce87c486af 0x1e7c1ab88791ac6) (w 0x17fc3a089b70042 0x188429f43578582 0xa2c111838f03a2 0x2914157835700d6))) (q (q (w 0x18ac3a587490d62 0x22dc14b866b0bfe 0x239c020884311da 0x17f413880b90042) (w 0xa2e2cd88648173 0x210a05cc4d50171 0x297a1abc02109aa 0x24d41f88435086e)) (q (w 0x1d3c3538079077a 0x124c0e881ed043a 0x2c140fb85ed0bd2 0xa5c3358a310c5a) (w 0x291c31086250c36 0x17f43cf839b13d2 0x1041ab80230172 0x8e010827111da))))))))) (q (q (q (q (q (q (q (q (w 0x8c05cc4e31cb9 0x13c1f740238042 0x17d44c6427187f2 0x1f321dbc7ad06af) (w 0x135401143db835e 0xf9626a88e68047 0x2eaa011c0210046 0x4443a643fd89fa)) (q (w 0x269c07e821a8853 0x226c6dc8dfd0e9e 0x32225c81905f6 0x37fa226c45d08d2) (w 0x112e40c844b06de 0x152a24cc3a70e9d 0x126e4db8c7905b6 0x135445b82370f3d))) (q (q (w 0x3ac52344a18ac6 0x13bc40d88f289df 0x1d044db819d0fd2 0x86c3e285e70bfe) (w 0x22dc47684e305a6 0x3acc0f18109060e 0x20643cf885f046e 0x8401184a10bea)) (q (w 0x2e2011c4d5092e 0x112c43c40b98042 0x8ac1fc421b8fd2 0x8c26a80b8846f) (w 0x33f2011c02107ca 0x18c1ca40b986ba 0x4e41c5439583e6 0x28342f78a97164e)))) (q (q (q (w 0x329415982fd0c3a 0x206429888790c5a 0x8741ca822287cb 0x176a1cac56f19a6) (w 0xe541448295143a 0x7446d8838f172e 0x16ac632835d0a6e 0x23a444a85310d86)) (q (w 0x1d2c35886cf0db6 0x15bc2ff8749148a 0x2c415b8498872b 0x9340f484930a7a) (w 0x1fa46f880eb1536 0xe5433585b5101a 0x1884312861b0f8a 0xf9427184df148e))) (q (q (w 0x206401185310bfa 0x1d2c36782af0082 0x22dc421856f0bfe 0xd7e010835f0042) (w 0xac442b80770e9d 0x2e410d4395860e 0x1d0412188f31a8a 0x15a41ca879f0bfe)) (q (w 0xabc69f8de111da 0x22dc1af8701190a 0x8c29880211032 0x7b41d3853c8043) (w 0x8626a80208437 0x14dc26a86210081 0x8c02285310736 0x6fc3b140218042))))) (q (q (q (q (w 0x17c0b24023836e 0x57c03e8e448083 0x116628819302ca 0x9fc2a8843d0b7d) (w 0x19342f2859f095e 0x2a8c11641938c96 0x2540f08e0f053a 0x90e18380890016)) (q (w 0x5fc2b481c51175 0x17e4484417f9202 0x232a157c9ab038b 0x6f43d1435f8bee) (w 0xf962f88908872b 0x712225c5f510c5 0x142459682eb17c6 0x2c820e2c2ff10c6))) (q (q (w 0x232c43182b30222 0x52c37a85f30bea 0x124e46d887d0286 0x7a42f78345160d) (w 0x182c23e82b3166a 0x17d448488cb10c6 0x126641085f10be6 0x236c43e8493121a)) (q (w 0x12862fb89088927 0x1fb2157c2af1219 0x13be46d8bdf034a 0x218a278c6510941) (w 0x30c447482af09de 0x243443e8493120a 0x4c00686f4855f 0x1424691889909b2)))) (q (q (q (w 0x2c44284880b087a 0x142454288cb0942 0x2412249c87d11d2 0x71625281c50be2) (w 0xd7c250c47d094d 0x71643e8509038a 0xbac0e289071211 0xe5447485090926)) (q (w 0x236c43e87a3055e 0x112c48241c5921a 0xabe43e830505fa 0xabc1afc13d0931) (w 0x26ac482887d121a 0x248a1cac90d055e 0x17e430288630c86 0x13c43024493827a))) (q (q (w 0x24142498d2d1196 0xabc1ca890906be 0x236c43e890d038a 0x4f4491844a838b) (w 0x161401c83f4855f 0x211c45d8cdd011e 0x151c1d585650ac6 0xd7e09e85750a9a)) (q (w 0xe5617a82b30895 0xd7e09e835f03e2 0x120c37a8cb50019 0x25cc3848531143e) (w 0x4f42b7817f1176 0x81c10788470bfe 0x1c841af88f5072a 0xd4c31887590e86)))))) (q (q (q (q (q (w 0xf9409e8575055e 0x5fc17e844a82ff 0x13b431a417f90fa 0xabe17b89bb06a6) (w 0x21f4554817f1209 0x14940d787c882ff 0x236c0e2817f0f46 0xe562d58b4286bf)) (q (w 0xbfc4188b210de9 0x218c25087130566 0x348c2fb85f91196 0xd7c48483e5120a) (w 0xd7e43e88db1042 0x142c3f681a30f45 0x236c0e2817f06be 0x1e8c0de88e886bf))) (q (q (w 0x236c0e2817f06be 0x11a42e18bf682ff 0x1fca0e2c23d0806 0xf962fc835f8356) (w 0x1f44225c19d0fe5 0x84408b8c1a8927 0x15540f8805b05c6 0x13b42cc85310aa6)) (q (w 0x24d44a3897f0c62 0x240c1bf88610daa 0x21b4433835d052e 0x6dc42f86590cc6) (w 0x276419c819d0fb6 0x53c3db886b106a 0x12661858305061a 0x2c0a277c1f31405)))) (q (q (q (w 0x2b5c31a8283050a 0x7c456485550b32 0x246c5e589e1022e 0x1fcc47e85310cb2) (w 0x251c2e285f911e2 0xdfc36a89351ab2 0x13c624c8797052e 0x17e4293c19d0fa1)) (q (w 0x244a278c49909e2 0x17e42a3c8f10cc6 0x213a278c49909e2 0x126418684f10bf2) (w 0x126467f8a7689e3 0x1264278835d1566 0x13c624c83051516 0x124a2a6c56d18e1))) (q (q (w 0xbd2249c4990bf2 0x16c108455b8566 0x30222c2c5550aa6 0xbb42aa459f8caa) (w 0x6e40d187648b47 0x216c001885c8b4f 0x8400186fa8b7f 0x141c1dc84a68b8f)) (q (w 0x186e5ff838a8b9b 0x2fd41c38ba11b19 0x18760098017001a 0x18b646e80031939) (w 0x18be219801307a1 0x1a42340c507192d 0x12f429146898be6 0x14fa25ec4ad0956))))) (q (q (q (q (w 0x157c6af468f8736 0x16d41e285528d23 0x52c0a183868d27 0x1ace2fc89168d4b) (w 0x216235ac509120d 0x1d52361c76d0116 0x22c0428765025a 0x1dd409680c88dbf)) (q (w 0x57c62b86df0fc6 0x16c5a440c982ca 0xe2c25346df9b4a 0x34fc37b46eb8712) (w 0x15bc38a870f0e7e 0x336c2f887510ac6 0x65a376c5f50bfe 0xde40bb840f0a36))) (q (q (w 0x17cc37d8cc7099a 0x92c122823f069e 0x5de09b841d070e 0xd1c377c5f10e1d) (w 0x1c6c0d587e102ee 0x21dc001887482ef 0xa6622b82988de3 0xbd222bc663155d)) (q (w 0x76237ace1515c2 0xccc1bf41d98bf2 0x158462e854c8e5b 0x1dd60d587e48e63) (w 0x231a3cbc2971205 0x155a3d1c0030042 0xefc3d9c1cb039e 0x842df47c9902a)))) (q (q (q (w 0x132c20747df90ba 0x206e2fc87508fdb 0x5400580111386 0x1c54536882f1043) (w 0x4400580150b36 0x215e2fc882e908f 0xc2c3a8886592c2 0x21f6008800b002a)) (q (w 0x7240e6823f1acd 0x20bc40d889d8496 0x5443ec87d1356 0x1cfa45dc0110016) (w 0xc341828725108e 0x73c008800b002a 0x211e45d88330c0e 0x1cfc1ae82cd1ab1))) (q (q (w 0xc1437b87250e5e 0x540e78607061a 0x20cc42380110016 0x44005801510fa) (w 0x393404482ac859b 0x724008823f045e 0x271a156c2450396 0x2c00a872f060a)) (q (w 0x54397813d0022 0x2b22423c0110016 0xf8612281cb07c2 0x166c6ac826119ad) (w 0x5422983e10e7e 0x20cc1ae80110016 0x2062130c8270ada 0x1bdc4238261191e))))))) (q (q (q (q (q (q (w 0x54008800b061a 0x2084417860714da 0x5416686f91176 0xdea130c0110016) (w 0xc14023869d022a 0x4400580150e5e 0x1ec208ac24b048a 0xc2c169889d0006)) (q (w 0x20540e48011039a 0x161c42b426184c2 0x1d440e781c90a72 0x2c008882b04c2) (w 0xc3415642cd802a 0x18ac08a82d90a82 0x3562156c2cd1056 0xd7415686f71a4a))) (q (q (w 0x2c008862b022a 0x20ac1668827002a 0x4544328710822b 0x5441582610ea2) (w 0x2a0208ac0110016 0x4543c642ad8ca2 0x2b244b08e04822b 0x45440e85f9105e)) (q (w 0x20ac1308751059a 0x1e3412281cf0396 0x456008800b002a 0xeca122c4db0fd9) (w 0x2042130c1cf0396 0x17c441742cd8be6 0x13fa1d9c5c706f7 0x142440543e192ba)))) (q (q (q (w 0x5400883b289ff 0x72429c43b38016 0xecc08a47ed839e 0x34b462484aa8767) (w 0xd3a40ac47d027a 0x5dc40c84d509ae 0x324458282d505fa 0x11f42fa87fd0f62)) (q (w 0x7240e6823f0df6 0x2c00a871b0496 0x164429e41778022 0x182c3298afc8a7b) (w 0x10fc22186c8903b 0x17cc0bb46c98336 0x4563c681150766 0x29ea0bbc43307a1))) (q (q (w 0x165c1d9c1cf0392 0x6f408a48218a72 0x72411f8820908f 0xd8c31841cf839e) (w 0x155467f8ad686c7 0x43c1a748219592 0x73411f8bc505a6 0x7363fe824b0392)) (q (w 0x73a11fc6111a15 0x211c40c8c8f0b8a 0x640d78114839f 0x215e00580150022) (w 0x2c0e782cd1151 0x206426b8011002a 0x2c220e7c857108e 0x4dc4da48478292))))) (q (q (q (q (w 0x21960e786ea90af 0x1bea43ec5f11151 0x34043af489d8bee 0x45c09e872f12fe) (w 0x1f840d18ce10956 0x13b4284850b0e22 0x10241c4840d10ca 0x21960e7838b080a)) (q (w 0x73c1c583890955 0x6f40d58ce1138a 0x102420688651942 0x219624b81cf080a) (w 0x1c3a45dc51d095d 0x9fc2e048db913a 0x62a474c5570aa6 0x17e438748eb8136))) (q (q (w 0x24066d9870e91eb 0xb041c3838d0bf2 0x11ea482c1cf0432 0x17141f783f5011a) (w 0x10347468389070e 0x1bdc0e784050812 0x135447a4905920a 0x18b446d48f5920a)) (q (w 0x103443288f5120b 0x23d60e78409080a 0x1bba483c5f70e1d 0x282a2e3c8a90b8e) (w 0x10141c3838d0b8a 0x247630c86ef839e 0x2fc43a681b11941 0x18b424a8b0509aa)))) (q (q (q (w 0xe2c1c3891d0e1e 0x1014204840d10ca 0x23d647a8751039e 0x15b439f8de10ded) (w 0x23d40e783870abe 0x32840d880189277 0xc24377835109c6 0xa437d8b050e9a)) (q (w 0xe1c1c5893b0582 0x1014204886511ba 0x31ca014c1cf081a 0x17bc615857d048e) (w 0xbfc1598aaf1862 0xe342a080a30e5e 0x29e45fe40a38dee 0xe3426a80a30e7e))) (q (q (w 0x1d34014893b0712 0x23d41c3838b160a 0x1014204886511ba 0x3282014c1cf081a) (w 0x2c143a68029037a 0x1014204838b070e 0x219448281cf081a 0x73c20684050812)) (q (w 0x28e4ea86b68053 0x102443288dd0052 0x1c3c0e7840d080a 0xa440d46ef923a) (w 0xe3401486ef1202 0x23742e381cf070e 0x1034204840510ca 0x143c05845c7839e)))))) (q (q (q (q (q (w 0x206e283814c8ddf 0x245a47ac5010299 0x241600189018bee 0x234248ec61112cd) (w 0x27cc505493b920a 0x259e2f887aa92bb 0x1c6a4b9c1070929 0x36524bfc0f5020a)) (q (w 0x4e438d498d8272 0x1c438d4991825e 0x20c38d49a780fa 0x1d438b49b180ee) (w 0x27ce4e1886c936b 0x230a500c3c50729 0x27cc71b4a039096 0x2ae44794a179232))) (q (q (w 0x24644f987ad142e 0x2ad430049f391aa 0x285e48c87ad1d76 0x2f250ec39b115d) (w 0x14da514c0c70872 0x17e45324a318b12 0x287650e89cc948f 0xebc0954a5d9186)) (q (w 0xb14065854916f6 0x4ae14b86848197 0xb1406580e314b9 0x32e42881f70582) (w 0x19ec065833117d1 0xb74170891f06b2 0x1a9c35f8935136e 0xa5c2b0821d0d52)))) (q (q (q (w 0x53c48689150cd2 0x291a065c85103ee 0x149406580e38b8a 0xb1628a88988197) (w 0x38a45fe87291a9a 0x15261cd85311602 0xc1471480e30b81 0x6ac3fa8e4b18ee)) (q (w 0x93c30080cb11fe 0xb040e881ef047a 0x32e3038305110e 0x13843348bbf0019) (w 0x6fc3e9878509c6 0x125423f8525036e 0x1f4a071c601020e 0x17e448d84e3033a))) (q (q (w 0xec01980e30fea 0x23ca019c0cb005a 0xce5598033191e 0x285a065c2970e59) (w 0x2462019c9190066 0x1c42019c03313aa 0x1252071c141028e 0x19ee23e803b006e)) (q (w 0x23544f98033142d 0x131c2e68b708067 0x2142342c47d09a6 0x9b42b785311a6a) (w 0x135448d46a99186 0x79438846bf8be2 0x230c2b786a910a2 0x1cb62f8891a8d53))))) (q (q (q (q (w 0x15bc42881e31429 0x20e473d49f39186 0x133426f81e316e2 0x17c42fa891b10da) (w 0xcc46a85ff13e6 0x2e3c1db803293e7 0x6c43e943b791aa 0x17d4436810f142f)) (q (w 0xcc1db868511e6 0x3af21dbc8d5171e 0x1eb450a88d5021e 0x134c31746858066) (w 0x1a1250ac52f098e 0xca1abc03306ae 0x572342c8d50d7e 0x11f424a803b104a))) (q (q (w 0x1fea523c8d506ae 0x176c2568441096a 0xa2448a84470756 0x88c5a883e707c6) (w 0x1d2c3a486b1148a 0x32e40e8885113e6 0xec4128535071e 0xd5c461847d092a)) (q (w 0x1a1447988d5076e 0x57a342ca4700be 0xec41286850456 0x23541ab847d092a) (w 0x10ec3944685948e 0x291e60684ab096a 0xec412868504da 0x11f40198833092a)))) (q (q (q (w 0x1a161ab83b711aa 0x1ca2523c47d148d 0x3642f784b91402 0x9b40fe86a9148e) (w 0x14cc01d847d1066 0x154c22084a683fb 0xec071880884db 0x23541ab847d092a)) (q (w 0x1afc47986850f5a 0x285a071c8d50066 0x199c2eb453389c6 0x10f422084ac8d53) (w 0xf7c5c885289013 0x2945a080c087bf 0x8f415082851a5e 0x1fec2e184cf096a))) (q (q (w 0x114c48a86a91012 0x1e1429983df088e 0x1d24522871900ce 0x230c2fe852513e6) (w 0xe3c65c86850f5a 0xcc1db81fd0a6a 0x125401d80e3148e 0x20cc46a835708fa)) (q (w 0x38c35f88f281c7 0x2ff2071c03311aa 0x133c00641fd9ce2 0xf1456542a189c2) (w 0x33c06b818a86af 0x5e625d8178876f 0xfca299c4811801 0xfce23a83c300ea)))))))) (q (q (q (q (q (q (w 0x1cb229ac56f1af1 0x235407188e50042 0x140444c40338066 0x170e28a872881c7) (w 0x25ca342c3bf1b19 0x17a429d46a9873a 0x343235fc39b139a 0xc140af472d874e)) (q (w 0x27ce2988c228ff7 0x34ba52ec08507f1 0x24a40f74a5f8a16 0x26ac61888f09253) (w 0x29d66ac88fc94c3 0x21aa53dc65b16fd 0x2a0e3ef8a818be2 0x13aa544c1310955))) (q (q (w 0x1e42559c4030816 0x2ad60df81bd0d86 0x2ae65d083b90019 0x11f426f84a7099a) (w 0x1d4451281ac9597 0x3a0c69a8c8512e2 0x6b673f83770a62 0x10dc02b80db0c35)) (q (w 0x2b24474880904da 0x1ff41df8c770a62 0x1e421bbc8690b8a 0x15844bb861b837a) (w 0x197c42f837710c2 0x21a4303860112c2 0x6b62e285bf035a 0x12d421a84171b6d)))) (q (q (q (w 0x28961ae890286ef 0x2bae23684631b6d 0x181a11fc40b047d 0x1d7c3678d6b12ee) (w 0x219c2fe835d1272 0x180432c886d0cc6 0x2c0c55488529607 0x2c2626d8db69607)) (q (w 0xf1426d84cb1b6d 0x14c44ea8bdd17fa 0x218430384991552 0x2c46300865f1606) (w 0x10f42cb823d0b09 0xe7c5c383cf0a72 0x14c40fe80591416 0xeda589c4db0012))) (q (q (w 0x14e420f832d1a42 0x1d4406b8929195e 0x7f40aa80591626 0x2aa429889d50cc6) (w 0x2c0c43086070932 0x55658886010cbe 0x2ff41f584d70751 0x10dc47449299602)) (q (w 0xe4c1e1858507ee 0x40c07983a90ea2 0x198c505892902ba 0x2aa429889d50cb2) (w 0x2c0c43086070932 0x24a60aa86010cbe 0x330c02d823d1041 0x14c41cc841f079e))))) (q (q (q (q (w 0x32546344b138806 0x24a420188e91626 0x275430086590cc6 0x2c4458188610a62) (w 0x3fc751815c9253 0x181c24c81551252 0x197c58188610a62 0x3fc0ae41558c02)) (q (w 0x4ec09887508933 0x7f402c87509253 0x1c7a581c5e90902 0x14c458181fd139a) (w 0x217c452892918ee 0x275c38fc9d502aa 0xf3c1d189c8914b 0x7f43b7843d1b6e))) (q (q (w 0x22942f4847d08fe 0x217c3038aa902ae 0x1c7c00389d502aa 0x1c7e4b0886a8747) (w 0x217c452c1ab0fb5 0x17a409b84aa9393 0xefc3038725061e 0x25ec2768a0e93af)) (q (w 0xd74430886503ee 0x275c41a80f301fe 0x275409b89d110a6 0x1edc3c88e9d0eda) (w 0x6dc0de8ab5037e 0x1c7c43381ad10da 0x216424585bf14da 0x399c0d587db10d6)))) (q (q (q (w 0x19cc43540ff90d6 0x138c55041ad8f22 0x3fc0aa885f10b6 0x219a07fc1ad10d6) (w 0x1c7c43689af14da 0x31320d6c0ff10d6 0xd74433856d052e 0x53c2cc865d13b2)) (q (w 0x218435b8c770c02 0x13cc07f8835035a 0x181c435871f10da 0x3102051c86b0146) (w 0x1f6c3b6830d026e 0x6f40d581bf0f22 0x1baa0d6c0a310ba 0x16fe60681470282))) (q (q (w 0x1d4a339c0070225 0x114c66b49d7852e 0x21842b38867112e 0x9461288600941f) (w 0x27c438c83df071e 0x328c66b87350e76 0x6ac3c887db026e 0x28c42e886b037a)) (q (w 0x219c07f84530ada 0x21ac53681ad106a 0x4dc0a4830e87bf 0x295c6d789d88e77) (w 0x181439d84ad0756 0x21842b380a310ba 0x3fc0d6883507be 0x1cec27681668e77)))))) (q (q (q (q (w 0x26dc4f887db13b2 0x1ccc39a81ab029e 0x219c44b8a0f0c36 0x6b441a860514da) (w 0xf7c430886b01fe 0x26ea39dc71f10da 0x36bc0f8885313b2 0x13b425683ab0a96)) (q (w 0x31543ed8137156e 0x1ccc0a789b7128e 0x219c44b8a0f0c36 0x28c42e873b0cba) (w 0x159c38f886d10d6 0x6b441a83df10c2 0x19f442f40a381fe 0x1a0458440a38146))) (q (q (w 0x6e43b640ff8996 0x1e4437e80ff035b 0x7ac29c40ff82aa 0x17a41e38de70dd6) (w 0x12a425689411b6e 0x52426d80e303d7 0x6bc3db81a30fb6 0xa04429857f1a46)) (q (w 0x5543c887fd02ce 0x20d414b88610ac2 0x136c25881ea8503 0x16041f08d230292) (w 0x172421588530afe 0x1ff43ad87371ad6 0x28c292886310aa 0x15842e28897092e)))) (w 0xa0441a829710c2 0x1eb8fb6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,16979255381),(2,465560778405296640293640415946263891214352),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,8486511172590022500448),(16,139102516093015),(17,10470162529),(18,631425893781113015585283154082),(20,9187293780513253261425),(24,936830645841281160),(25,139649050722388),(31,2292169806059954773563903186337800),(32,101165338624009),(33,98967322140813),(34,72543408318602903630782576),(35,104465954168995),(46,140204444541135),(50,117111478722707),(51,99135754568056224505602065),(54,93700274433761563279679543),(55,38387564200849228427616278),(81,136901278269492),(87,69823804974946434722029711),(88,8191286701271551254663),(89,6789090952341408063623),(90,591805162583386717836503466118),(91,113260906135695),(92,1860056470931300377),(100,6789090951236795219984),(101,11806479219254102499369),(102,8191340761509711290518),(104,1491011),(110,1013428127148482695),(111,117661972979867),(112,968373436022988947),(113,123709756727446),(114,279805582297348170387500113928),(115,113949781466451338357882935),(116,42540468493656437207782447438632296568),(117,1148555357825917087),(118,954878033323925636),(119,77078356138417978839834786),(120,25388475337673277540712452),(127,9445854485755993686068),(138,1335320),(140,1396149973036507155),(142,42540468506036443022812783631093973148),(143,2150098843603716468584700197396484),(146,711652309847171095),(148,139102516346977),(149,10920981455021548027940),(166,122060220809351),(168,9372085527155850346583),(170,1121520014354227252),(179,4685981958111276490793),(186,548888),(187,1035942826683719814),(188,102265185853586),(191,7181353014),(195,1035950524204638342),(201,633902377990552206066352316566),(207,76774980719650129266786446),(208,86871887781905),(214,98965710602265),(225,572010484828921894),(226,76775681912113108325081253),(227,13909313428480787251208),(230,1135024216435089460),(231,1335409),(234,572023680109625399),(236,9482747966749674209333),(237,1148555358832025663),(245,286622944445019899275780430608943692252523930023526430),(247,810742502202318980),(252,170431214968879),(253,10470228065),(254,8523413684433464918167),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981732978822),(269,1062973771169046661),(275,833265998501306502),(283,7674750865952830988453),(284,591805162583386717836973244550),(285,307041168527758110209454997532),(287,9445881515601102094555),(289,6678482549341814923397),(290,123708883886237),(292,4685941425713019543593),(294,102266259734690),(296,139104932913348),(298,72845455396146612872118417),(300,1062973768954421416),(304,127007955943587),(305,619038331847659695132846284983),(310,8523413693781193121990),(311,14295834787),(312,114362699776135),(315,72543223797123918272233608),(323,71937838568131166416920721),(325,124826276857169123924959305),(327,13577375657532561621039),(332,911223011752229737491532685329),(336,117111814070405),(342,77078356174462170967818414),(343,945851176566060885467527635054),(344,99517144965267),(351,837769598330101906),(354,120410952949910),(358,14228414585),(392,1116994424628510761),(394,1153061709319610556),(396,1040442027995627655),(398,981889732597473426),(400,76775645023140106882039943),(404,1819512527668027438),(406,138554573168781),(407,65894058146376852752597022),(411,999917328669024391),(413,13208337187766832390185),(416,132506654630014),(420,1139514621251829917),(422,138551150149788),(424,139104932864184),(427,1040455223410835663),(428,1819512527802261548),(431,138549069316193),(433,1720444884026351671),(434,172884213875445638383925584918761343156265),(438,124809201172684),(443,122609573724212),(445,16912769145),(448,999917328669073543),(449,6641544022998964535348),(450,8892253978219175354504),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(456,77078356138428422857965727),(457,127007083323527),(458,132506654990534),(465,616563962889325829190572998708),(468,954875284611965060),(470,1080990367828877417),(472,136350046027873),(473,1679523),(474,707149264137011284),(475,846763051743076492),(486,1035945575865450695),(487,963883583378350214),(488,1035941177416278150),(489,1035945575462789254),(490,1035945575865442438),(492,77077544328550300773507217),(493,131951865233433),(494,1080990361453142057),(498,138549069094965),(500,64381867651527906635710611),(505,8892371085555999580295),(509,138003609215111),(510,1860056470931300383),(511,170434436251703),(512,76171182090807096301387908),(514,923326993851793540),(516,932334193106534532),(518,986377388634980484),(519,119860593524899),(520,136350046027801),(530,1040449724912951443),(532,64381978300462753186365464),(534,15237582624165011775561),(535,1148557008301383839),(536,1008926177527193756),(548,1139503072754860057),(549,138549069316125),(550,1085487370991116421),(552,64079746868077093224218708),(555,1121528813467394229),(556,900799097895395409),(567,1139547610090741961),(580,981902380739747986),(582,12101960436988187844616),(585,77682782190751096734187673),(588,707149264204136581),(589,1022571721747150195295640870967),(592,122060220833990),(593,1720444884228038711),(601,1891581668591591450),(606,76775054655261157344133270),(609,74959046177398833338679416),(610,1013428127148531847),(631,2150098843603716459575852614696964),(632,77682782190751096599945312),(637,77380661380303426583543967),(639,1148557009174143191),(656,628941247698974383220349649038),(659,138548935098399),(665,117111143178387),(666,89464975092337560468619289),(670,1139534964297597092),(673,139103321096220),(675,9482761497890326970464),(676,4848067887953467808401943398891657),(678,111225344864155832655675433),(679,1121523314164293758),(685,828762948898177174),(696,139098422173749),(697,37480722203628425615786028),(699,12987079847173117632585),(700,1139547059461750880),(701,623989487689469876103349305497),(702,1144052860663316666),(705,38387564205347329960124464),(706,8781690634856698331304),(711,75565944255605904046964895),(715,1135039063399170220),(718,111225344837137533896097839),(719,77078356133924276428062926),(720,9297875169613139968124),(721,8781690634856899731607),(722,130857387614409),(723,10604380185),(729,9445818463005819134127),(734,1144046262788341966),(735,8523395679379462021252),(736,1144046262788145326),(737,8228216247906159075487),(739,80273342496881),(742,1013428127752904905),(748,76774648682762601346883737),(779,1121500773102297223),(782,557138912068617926376649146480),(790,9335034403677772824780),(791,8486484173537817460935),(795,1017930077441392789),(797,1157563659545469103),(823,1139527813914435608),(824,138550545711189),(825,6641530511650192507015),(826,1787965337157812228),(827,9408839379524156366998),(828,1823994134176776196),(829,118211795525765),(831,7748447747163028619411),(833,572010484828921878),(834,8892371098751414640836),(835,34155733401264832295256072),(836,14228553849),(837,227057674412070),(838,21761550277852453192908804),(839,129756667912356),(840,99136086636478846428848196),(841,1148544913740849359),(842,1139527813913870360),(843,2629943),(844,1153060608666992819),(845,9150598493085333971064),(846,101167352012950),(848,131957436235919),(850,7932987261437885997188),(852,959382182840967301),(853,3449129),(854,3481897),(856,3547433),(857,138555109081141),(858,1148557008301646014),(859,139100301754455),(860,1819512527667970077),(861,1040401339421220919),(863,117111478583444),(865,6641516992599805034512),(866,2548009),(867,1139543211171717268),(868,77077212323189069018554518),(869,557121078272726585324201902213),(871,3547447),(872,7674777890300112208007),(873,1720497661725778023),(877,3547457),(878,8191286718314182787217),(879,140203907670151),(880,8301967182756440096913),(881,77078356138419626764943519),(882,1139534415011627092),(883,3023177),(884,1697914241036107814),(885,8191322731717166416004),(886,13872609142651317329993),(887,8301967165713808564359),(888,1139528367697477686),(889,119687567288493311217205314),(890,524942193997013566982808838279),(891,756685010740740136),(892,900800198816596040),(893,954843394345042004),(894,98966515908633),(895,1121499673590669476),(896,127007888580741),(897,68010121088617062100770900),(898,139103321096217),(899,124259109470341),(900,1040449724912705683),(901,1139547605123973144),(902,4685909891719534927897),(903,1134987379439861884),(904,1143994578694602878),(905,122060220833927),(906,1080944183911415920),(907,7674561686727914750087),(908,3514721),(909,963850593599782998),(910,122060489285767),(912,3449191),(913,4058752127205888040982),(914,8523413693780588937384),(915,4685981958661636284457),(916,119861063303365),(917,116561655931045),(918,64381351133681695375556741),(919,819735405523927094),(920,2292184663154700393794777030926374),(923,3481969),(924,1153054010859307215),(927,1035908187637710950),(929,3449209),(930,132506319429833),(934,684627416702812184),(935,1008886589873487968),(936,810728206269186100),(937,314470926191642825358326612016),(938,657604719426961424),(939,12618144956902162227225),(947,1017926229218066568),(948,8523251547150365327510),(949,136349911810145),(951,1121527164602957921),(952,1040449724912943272),(953,4169450589554852831249),(954,116558836539476),(965,1153054010859307153),(970,1148557009375518910),(971,4685981958109129048105),(977,1139533859148005463),(978,8486331031906617188505),(984,815235655193903188),(985,15503769763),(989,1139547059461750812),(990,1085491219550249096),(996,127007083225174),(997,15503507527),(1002,1148554810352263394),(1007,1139528365549494324),(1008,711649014467035166),(1014,1933475),(1019,1148536116775346326),(1020,1117012568181407864),(1021,1121496922798080148),(1023,1035946125218201747),(1025,8744680027829260558468),(1026,900803498021822473),(1027,1139547060267761784),(1028,131406069620886),(1029,1148557009174143198),(1030,170430141227039),(1031,9150301217023463555192),(1033,123156576927769),(1034,69521167687169556727668870),(1035,1396149423549374502),(1037,1013428127752904839),(1038,140204713058492),(1039,1148557008368713906),(1040,75264487748621820547678374),(1041,9408979025202767323295),(1042,9371914347487110922366),(1044,110514073043015),(1046,1540287703248609302),(1048,7859209291242790887558),(1052,1085485721992159433),(1053,210560637919254),(1054,1080990367829262441),(1058,1148557008704381135),(1059,549710363957796167558068674705),(1060,572008833883758614),(1061,3800421132487614603289),(1067,1013428126947205273),(1074,968354193227153521),(1079,77380587638373575728373922),(1080,123155906297881),(1086,1116972980930379901),(1087,4685896380920115945497),(1092,69521425950599287018160262),(1093,77075810226508334890238102),(1095,8486403092793753395252),(1096,1139527817538994228),(1097,77380661434346623051677854),(1099,8855473082259450224692),(1100,122060489285782),(1101,959367338091946117),(1102,954843394345042045),(1103,1148557009375469775),(1104,1396163716931960851),(1105,1017921280006226052),(1106,98966650495028),(1107,936857034120347781),(1108,1116972980930379896),(1110,532369834232725859626782916743),(1111,950367285595668612),(1112,210022760964158),(1117,9408807866973765755030),(1126,999908529354784903),(1133,1135023664128901252),(1134,981902380337037398),(1140,9372026980363782439110),(1141,6936754980772325261457),(1146,1013430327111729287),(1147,4685981958111276752969),(1152,138555109081173),(1153,4685981958109129048112),(1154,136347495620693),(1155,1134987379439861845),(1157,716156463324733575),(1159,1035941177416278159),(1166,1148542164492001458),(1167,170427993604127),(1168,828761848849604741),(1169,855785096552554646),(1170,6936804533563372576901),(1171,828761847507329157),(1172,7932910683750807928884),(1173,138548935098465),(1174,1148536116574019782),(1175,3383639),(1176,257517825001475639486164705288),(1177,31133308234815862091358230),(1178,3383607),(1179,1720444883153903647),(1180,1720444884228038718),(1181,136353669906519),(1182,1153061708313116883),(1183,572008835561537558),(1184,68009604521225754697244822),(1185,51682885427231),(1186,1148536116573626521),(1187,3383679),(1188,1126026915134218418),(1189,7822108621017824526366),(1190,69824827285535),(1191,139652204838965),(1192,1013428127551529110),(1193,959382182841196677),(1194,1067469668241768532),(1195,16711590057),(1196,4685981958661636341798),(1197,3137913),(1198,1135039062661013700),(1199,1116972980930379829),(1200,17114833145),(1201,227054990057503),(1202,9408668240540568117398),(1203,138548666638360),(1204,139104396001476),(1205,968375087102369939),(1206,1085494518957334694),(1207,1144031963700273247),(1208,1040455773166575782),(1209,959382182505422981),(1210,1013428127752511638),(1211,833250051756556328),(1212,1153061709319864508),(1213,999917328266420359),(1214,1148536115969646727),(1215,7896021699202881994838),(1216,7261558255355645797758816974585919),(1217,689132662241525788),(1218,7379386762146062336052),(1219,202868419051582),(1220,1153060609002856636),(1221,9150274193224595308596),(1222,824258248953766023),(1223,262470492037476332793191841836),(1224,7896030706402270937174),(1225,1139511872942481555),(1226,959370087072440467),(1227,7933005284632488460420),(1228,631407152995754114171500994708),(1229,59848580340445931772117127),(1230,76169374120719644240347284),(1231,112713432350856),(1232,105015844151461),(1233,8523395679382683246727),(1234,3800421132487614603286),(1235,7895895594564756512854),(1236,1148522920622260386),(1237,140204713124024),(1238,140754199945385),(1239,4685981958111478079561),(1240,7895967656007152246870),(1241,1153060609002537147),(1242,7674750845609181282439),(1243,3383655),(1244,1153060609002946768),(1246,1139534965237235890),(1247,1153061707440586911),(1248,1720444883154165815),(1249,16711590041),(1250,689133764974657566),(1251,101166009729078),(1252,123157383200820),(1253,89464347903039054343880729),(1254,117112082866324),(1255,116560313163828),(1256,905307647808536721),(1257,123157516566553),(1258,16711491737),(1259,314470926191642825358326612009),(1260,1121498015665127448),(1261,9187433413538822389784),(1262,138548666081304),(1263,116560446799925),(1264,170432825581606),(1265,89464679944432381115809817),(1266,69825297047590),(1267,85772108308504),(1268,117111478493331),(1269,423386198426705951),(1270,124259109773476),(1271,1017933926403367090),(1272,3449161),(1273,136905171460222),(1274,86871619936280),(1275,1153061709319880926),(1276,10921215642752396894246),(1277,1121496374854353048),(1278,9335011881281052147736),(1279,77380661420846272550281435),(1280,132506655056079),(1281,628933990896997336276363714585),(1282,210560637919270),(1283,572008833883758630),(1284,9482775003198496850098),(1285,1135039062660972740),(1286,1139514621721690274),(1288,227052842434582),(1289,9298240001319292731525),(1290,77379738971042149819809991),(1291,1144000075715584025),(1292,3514711),(1293,138552693424152),(1294,7859218297892692459652),(1295,139103389196489),(1296,8855455092055700259016),(1297,139103389196452),(1298,4685981958108994789424),(1299,76774980719648479999344782),(1300,932341889620869256),(1301,1126024165750956215),(1302,210562987049040),(1303,116558433525784),(1304,132506319429828),(1305,1121498017745518616),(1306,860283745827127432),(1307,594257162724064806676216750104),(1308,116558434115608),(1309,9445872477612233072813),(1310,1153054011731607725),(1311,3210048754887929675798),(1312,1148555905367113890),(1313,123159530176565),(1314,3514697),(1315,69823399142071563344593028),(1316,257515709381291302889053274120),(1317,1017933926738911410),(1318,117661971955765),(1319,15167168549),(1320,846777897297813668),(1321,824258249356419222),(1322,99136086609449551411879944),(1324,1121496924677243028),(1325,99136086640987943144570948),(1326,936859236566245509),(1327,4564074537305577696359785356640388),(1328,1148554806526181472),(1329,851279847053607069),(1330,1157562001888608368),(1331,31435871731111196889522201),(1332,1148531716178305178),(1333,828761849185280148),(1334,16980582641),(1335,1148518522441425049),(1336,1121500773102297238),(1337,140203236188335),(1338,93701049215042998831079465),(1339,138553498271797),(1340,16711606453),(1341,9408924972110761820336),(1342,124258908332187),(1343,1396163716931960863),(1344,138550545686580),(1345,117659824758836),(1346,122060220833942),(1347,1144052860529279200),(1348,968389381894381715),(1349,138550679355445),(1350,3837386676580274069545),(1351,7674638263315883761806),(1352,572010484828921881),(1353,8892267487367984693388),(1354,117111948648584),(1355,1126024165952250003),(1356,65894242622850078675615876),(1357,1148548761762881695),(1358,810733701343641625),(1359,116560447381558),(1360,98966516277300),(1361,6494042135699504857224),(1362,7674552683927042113669),(1363,138552693194805),(1364,16711606425),(1365,8892267488468435869832),(1366,7674534665130284777605),(1367,140754199961781),(1368,9408965504507206557855),(1369,138553499181212),(1370,810723255983341620),(1371,1720444884228038750),(1372,8043748802220925706402),(1373,139654889193557),(1374,123159530414176),(1375,4685968447862754230310),(1376,1157565308677652533),(1377,118211795779732),(1378,136905372737720),(1379,9372026958370261237918),(1380,15503769766),(1381,9335052418626105188514),(1382,123709756727494),(1383,86871888756833),(1384,7822131103828367581207),(1385,1148557008301441183),(1386,896317493198864519),(1387,1144046262788087982),(1388,1080990367828746281),(1389,130857387352239),(1390,846777897163571333),(1391,71633024271780577488011302),(1392,101166278189191),(1393,828761849185116293),(1394,1153045214095081631),(1395,1153054010859249871),(1396,569509848836932697064733999257),(1397,8302016732799110881332),(1398,101165338640517),(1399,9334881263145278742681),(1400,77075699505508196780597405),(1401,69824827088918),(1402,846777897163235461),(1403,1035937873579024425),(1404,138552693194873),(1405,16913170553),(1406,1153060609606951100),(1407,8855473099851636269140),(1408,127008760733831),(1410,959382182505652377),(1411,1022420481855627428),(1413,1022418282630906004),(1414,968391031027835033),(1415,1067447680156934276),(1418,8523224525002509566087),(1419,1148557009912447198),(1420,8855256897381701705751),(1421,77380661380295180246335647),(1422,5030552625516973389041000359534712),(1423,8855121781692070961176),(1424,828761849185075333),(1425,1076461478293684399),(1426,633902378470018916152197423266),(1427,828762948898250902),(1428,136349106503709),(1429,1040445876621869191),(1430,1148541614467727510),(1431,111225861386506744800010288),(1432,1148555356684542047),(1433,1017928977191755954),(1434,77075810226509984157679766),(1435,571990141716267030),(1436,1080961229026295973),(1438,792725353370058887),(1439,954848893111279751),(1440,122060220211335),(1441,15973802182),(1442,959382179284066437),(1443,828762947421675668),(1444,140203907670182),(1445,1080973869852729385),(1446,16711606441),(1448,99136086640987943144554504),(1449,1085494517682479270),(1451,968387732626989206),(1452,13208364209916567019561),(1453,1080995317645164735),(1454,138003139313814),(1456,1040455223679312073),(1457,968373436358566035),(1458,11437553330685045162015),(1459,77078171589914098054824056),(1460,1080995314088083621),(1461,1148536116574019785),(1462,9150589481488032718968),(1463,1035913686403563617),(1465,1040453574143418569),(1466,1148557009375576286),(1467,9445881522747390484639),(1468,1139542110049312935),(1470,9298163434072474353694),(1472,515045625780947561594412564625),(1474,1071983720075550921),(1475,108312969494662),(1476,170427993546777),(1477,1040449725718405270),(1478,4464580466589988847624),(1479,118211795820692),(1481,1013429776952729733),(1482,76170591758968490734878868),(1484,905324692453400711),(1485,8892262985418564313228),(1487,123155906297885),(1489,1085494518957400239),(1490,1148557009375109293),(1491,631418941572030871145016451222),(1492,77078356138423475190014114),(1494,92369446510632),(1496,8781690634858913194150),(1497,1117016416471720056),(1498,210022760964190),(1499,886432171444096440866301599782),(1500,122060219670551),(1501,8892168410377017901201),(1504,77380144857966262831538351),(1505,633901773896662832675353378978),(1507,140204444623032),(1509,170432825581590),(1512,207262103035942),(1515,8228216247351033626654),(1516,8228216240753963761694),(1517,17114800369),(1518,9187519004481194483847),(1520,1148557009912176828),(1521,1148557009912316094),(1522,9408965499558397796542),(1523,8855446076609772716231),(1525,1130504673687797908),(1526,8523395679381877997718),(1527,1040449725516660871),(1528,959366236432547868),(1529,8892267488467496321164),(1532,968391031363379333),(1533,936859236700397703),(1534,8523413684433464918150),(1535,114362699792517),(1537,116558836768798),(1538,138552693473310),(1540,77380661434356521609445582),(1541,139654890217658),(1542,8523395679379461947524),(1544,64382089111547529435299997),(1545,139104932995256),(1546,950362887616233620),(1548,1144046262788169902),(1550,7933059319583089041543),(1551,936845489248256133),(1552,140202431144134),(1554,1148554810150936802),(1555,1076486768202145926),(1556,1144052860663316671),(1557,1157563659545428159),(1560,140204444491960),(1561,905324692319182981),(1562,6198822165229935296552),(1565,569517405582639575214419263636),(1566,1013428127752511641),(1567,999917328870596761),(1569,1860043277261791305),(1570,7932928714642126086279),(1571,63778253305456582278062212),(1573,69521167673658758919274630),(1575,828749752879349895),(1576,828749752879423623),(1579,101165338624135),(1580,882806694182461588),(1581,7674638263315883761800),(1583,132506319233197),(1586,15839584420),(1587,6789108968389319204997),(1588,15839584452),(1589,6457112614357020278920),(1590,118211795796118),(1592,111225344864159682557190192),(1593,69520245219352135872135336),(1594,402924898390401051614844615763555439157284),(1595,136905171460193),(1596,227054990180374),(1597,1035925232349929606),(1600,828762948898234525),(1601,828761849185149061),(1602,139103388934313),(1603,136349911810073),(1606,137454457340082),(1607,16980582625),(1609,440756830163169145189180882972),(1612,7268863942938726662278),(1614,981901280825409620),(1615,631422264494694302494345109649),(1616,1008926177124515936),(1618,100617461899397),(1619,3800421132488084480022),(1620,9445881516150320652447),(1621,9445881505701805940886),(1622,118211594543254),(1623,15503753380),(1624,1139547060267057183),(1625,846776247694557317),(1626,1085494518957596873),(1627,1148544913740783817),(1628,117112082899092),(1630,5192928284427612446227116366004372),(1631,9445881521099398504670),(1632,139104396001444),(1633,1062973768954380456),(1635,1148536116774953113),(1636,689133216293068933),(1637,707149264204210309),(1638,10604380257),(1639,13909313446075121041416),(1640,9445881516150522241214),(1642,8338883196601329025156),(1643,13577312605488242360361),(1644,10604445793),(1645,206716307120201),(1647,6789163011584847675537),(1648,981897982155882520),(1649,9445881514501254660255),(1650,1040449724913057928),(1652,1697904892972556313),(1654,127007888842916),(1655,1013429776953188487),(1656,9187325324955051303060),(1657,1153045213557809297),(1658,1148544913002610895),(1663,17114800353),(1664,238052790689814),(1665,716156463324659847),(1666,16712081633),(1667,136892821962776),(1668,210015244632119),(1669,77380661420845722727334094),(1671,1400681610680434729),(1672,8191322758109539254407),(1673,3800421130838347161622),(1674,1153061706366836926),(1675,1040445877025054916),(1676,140754199945369),(1678,1945624865596563518),(1679,13577312605488242302993),(1681,122060220588179),(1684,116010960257179),(1685,999917325045104775),(1687,549710364806472495737670254724),(1689,846777347407683748),(1690,1040455773166313607),(1692,139104396042404),(1693,139103388999853),(1694,1139543211977023664),(1696,9150598490336890331256),(1697,6862963503626974257287),(1699,1085478024269406344),(1700,13577312604388730732585),(1701,950360688592978068),(1703,130857387704455),(1704,8892344050210917433480),(1705,1441214007326769193),(1707,101165338615944),(1710,89464975227449398050234376),(1712,828761847910047891),(1714,60150036978056947540492422),(1716,936859236700463249),(1719,1697926885419704361),(1721,1540287703248461831),(1722,140754199961753),(1723,1860056472676524094),(1724,89464347903039054343864345),(1725,28253823080),(1726,4686017987458655248425),(1727,959381083329708168),(1728,1035941177416278183),(1729,855784546662424726),(1731,631425591512845717163984273598),(1734,1085491218744918212),(1735,76169742915970285777748092),(1739,6004316231097827095129925926305796),(1740,1040455772025577607),(1742,9297992278594801811480),(1743,824258248752439446),(1744,1387137825308483604),(1745,59847953106111429574983815),(1746,140203907670214),(1748,139104395755684),(1749,1013396785898700828),(1750,1035923583082487951),(1752,1396163717401862163),(1754,8486466154740724072582),(1755,981897982156111924),(1757,54709649410832983379918876),(1759,981897982156128310),(1760,111225861386504545709457449),(1761,1135026966690889852),(1762,1035947774888738918),(1763,101167217795220),(1764,101165338624023),(1767,1148522919883980959),(1771,8338883194402104443012),(1774,92369446043673),(1775,77380661294707545201696918),(1776,127006747828393),(1778,103366375415977),(1779,860288145685758111),(1781,981897982155915292),(1782,6678405983748827086872),(1783,815244451555385360),(1785,76170628652454438862200956),(1786,999886538518151231),(1787,619027450555899340452879679642),(1789,1017930077441392772),(1790,8264965591174996852832),(1793,9150409306713055330424),(1796,623994324093648022934819766405),(1797,76171181955672715442585733),(1798,42372976196676532995588376372647837832),(1799,55617266207344130883035289),(1801,1121528813467394217),(1805,116561655931012),(1806,127008760971375),(1808,138553498271829),(1810,123708883837075),(1812,8818584112558756847766),(1816,1117016412847571064),(1817,132504910110884),(1819,139648178307169),(1820,9408956494009484279928),(1821,815249950523097250),(1822,9187559513781452013664),(1823,123157382332441),(1825,83021651435551),(1827,631424986754742959875395149974),(1832,9297983259302731743356),(1833,53332152868895),(1834,74962293160180313788874872),(1838,123155772080153),(1842,1153061709319626942),(1844,131407143289007),(1847,124258304303237),(1851,16979878000),(1859,127005875380399),(1860,9372026980363782176934),(1861,69822476674255792762953875),(1865,810742502202318983),(1867,38387195238940657974698025),(1868,9335174030109628235964),(1870,1121496923200757896),(1871,1121496923200757908),(1874,8523413675636432093255),(1875,591805162583386717836973244549),(1876,626465972009548977187404972164),(1879,136349106503777),(1881,1139543209023971481),(1882,9371774752393350267028),(1884,1148557009911996597),(1886,139648446742553),(1887,139648446742625),(1888,126458870415385),(1890,109961632350233),(1893,77380661434348271983411359),(1894,126454307012705),(1895,109961632555080),(1899,1139534412997115929),(1901,100066027905078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52425684db1281 0xa061a9835d10a6 0x24e43af86cf03d5 0x1bf43ed88610502) (w 0x1e440d181550f22 0x52454241eb82aa 0x5b60b681988503 0x89a1efc4f310fd)) (q (w 0x89e2a9855500b6 0x17ba1f0c4d31b6d 0x33c06984a9097e 0x291c06c85ee81a7) (w 0x11f406984950972 0x162463440d38a62 0x2a02215c72901b3 0x131c1f044b19122))) (q (q (w 0x34a25fc47d06ae 0x1c741e8454b8012 0x5a427545819842 0x1d441c1819502e2) (w 0xddc05d807d00e2 0x17a42bd40bb882e 0x217c0df876c8c37 0x19f405d89c88cfb)) (q (w 0xe9c23e89728cfb 0x12b449486890d03 0x1e4421987df06ee 0x13543db885f0362) (w 0x1a2238fc68909c6 0xf3a38fc71f1122 0x65239dcda50dbe 0x60e04a81830706)))) (q (q (q (w 0x2a023efc93d1259 0x131c4e7471f8e3e 0x1c7c434885f0146 0x1ff457581ac8ffb) (w 0x21a442f81550f22 0x10cc3ef41ad8e3e 0x133c4e747df886e 0x21fe0de81ac8ffb)) (q (w 0x1eda448c1371131 0x6b43dbc1b70ffa 0x250638f88690146 0xe9c436893d0af5) (w 0xa24430888f06ca 0x2f44bb83830746 0x60c433816502ba 0x215423280bb08be))) (q (q (w 0x10e421b837710c6 0x35d442981031b6e 0x14944a084eb09ce 0x28c30c8417035a) (w 0x6b205dc71f10d2 0x2ec4524183837e 0x6b43c881830eda 0x2ec250885c8177)) (q (w 0x6b429284e706ee 0x1c7c43480a30c32 0x105c4a08db70866 0x31a205dc1ad037a) (w 0x2aa443441838b16 0x214c43f87910e3e 0x13cc51689c086cb 0x117e6e781988873))))) (q (q (q (q (w 0x21a405187fd1b6d 0x6b455084170e3e 0x195c21c886c8ffb 0x1c7c43481ad088e) (w 0x186a05dc3650176 0x5741c18a13074e 0x1e443ed81030cfa 0x139c05d81bd0356)) (q (w 0x105c3fe840b1566 0x1c7c43480a30c32 0x139a05dc1ad0a4a 0x105c20584330942) (w 0xd943db8db686cb 0xddc05d885d082e 0x1c7c43480a30c32 0x28a05dc1ad0a4a))) (q (q (w 0x2ae41f741ad8bee 0x21a21b2c4df0736 0xefc73443778d12 0x167a1c1c5bd0b82) (w 0x21462344398a12 0x16bc28c8b7489cf 0x16f603887168b3f 0x35fa30dc5311a69)) (q (w 0x2a0233ec07b077a 0x41c5a2468989aa 0x54c0178ac28e3f 0x12d439441539252) (w 0x13c3a880f71586 0x2a1438f84ab195a 0x2b0a0a9c15308fa 0x1a0449447b7874e)))) (q (q (q (w 0x18cc4ad85fe8d03 0x11f465684b08ffb 0x260c0ae44b18d02 0x20d64ea883490ab) (w 0x217c0db848b10a9 0x1a04258886902aa 0x3fc71f415382a6 0x19a2258c1530f22)) (q (w 0x18ac30c84b1097e 0x20ec68444bf8146 0x2d34429835d0d03 0x219c54281eb022e) (w 0x28c30c84b10cd2 0x7ae25f88970c56 0x7ac280850707c1 0x28c30c862b0cd2))) (q (q (w 0x33c1c441eb8962 0xf862508713150a 0x12c40f586631c7d 0x2a720f5c1530f22) (w 0x1e442f8886b09c6 0x217c0f5886902a6 0x7ae0f588690d12 0x1d2a258c00f0ce5)) (q (w 0x196407f44bf9a02 0x54c3c888691c7e 0x256207fc1eb10da 0xa0c2e041eb86ba) (w 0x20ee2988c848ce7 0xd601a84210751 0x214e427830d0f55 0x8ac2ab83eb195d)))))) (q (q (q (q (q (w 0x1bea1f5c5310452 0x234a42ac139025e 0x15bc2ff48638be2 0xf3c21d8be490ff) (w 0x225e1e18d988877 0x165c25c8cb51b85 0x2a5c29b81e90846 0x39bc387839b19da)) (q (w 0x245a25cc531112e 0x9a437f88a58be6 0x234c29881e90a72 0x121c4f749298972) (w 0x2e8c6e1824d1283 0x256e4178597196a 0xba44d486730aa9 0x25ce159826305a2))) (q (q (w 0x25cc16483170ed1 0x17bc24280d501b6 0xbb433f47698566 0x3a2a4ddc2b305a2) (w 0x17042aa89bb0596 0xc6c18f8a410646 0xc8e12687690bca 0xa0c2f780db05f1)) (q (w 0x82c5398adb0afa 0x162429d8323048e 0x256c20184070732 0x1c3c25c82b3105e) (w 0x24a429888971cde 0x7a44948dfa8647 0xa0c17c44b98a62 0x25ca3b4c20b15b6)))) (q (q (q (w 0xc5c00b83cf0e8a 0x14c42ab82f9087a 0x90400a800f0566 0x35424284810bca) (w 0xb42494c48701b6 0xc5e159831705d2 0x256e2cb8cb5002d 0x14ec29c841f0752)) (q (w 0x98c491833f0592 0x179412080090a62 0x121c06d84850902 0xc5c494855484c7) (w 0x98e29880d504c6 0x50c00b8745079d 0x155417c843d15ae 0xc7c30a800f0aae))) (q (q (w 0xacc13185ef1482 0x90412380150a62 0x14e420f895a862f 0x248c16586370a76) (w 0xc5c4dd80fd019e 0x183c18d8615063e 0x90413185ef14fa 0x1f02131c2b30a62)) (q (w 0x6bc3d443178672 0x256e2f889298f9e 0x3d407c80fd0972 0x14e413482d50dfe) (w 0x82c12681e91a76 0x5400482b30a62 0x162c33944b984c6 0x93416586450a72))))) (q (q (q (q (w 0x1da417c82f50bde 0x5415980cf01aa 0x15542ab843d04c6 0xb5206ac5310972) (w 0x9a60f4853904d2 0x25ce50f860d002d 0x17c44ddc5f711a1 0x17bc4b98c0a9393)) (q (w 0x1da40a180db079e 0x354134824d14e6 0x12e42ab8555087a 0x14c4007801504c6) (w 0x122459940d58566 0x162c20582d5049a 0x39bc29c83cf0c6e 0x14da06dc00703da))) (q (q (w 0x1da42e085871c36 0x155c2aa80590792 0x14c41598897041e 0x1bec001871a84c7) (w 0x209a131c0d504c6 0x12e60e481cf1a72 0x25ce46285f711c5 0x1c3a4f7c5f111c5)) (q (w 0x12e44174a0f90fa 0x82c05a8ada945b 0x39bc31b82d5141a 0x14c4131800703da) (w 0xcfc12640b58566 0xe9413482d50b2e 0x36c29d85390c6e 0x83c1c481ed1cde)))) (q (q (q (w 0x15542a98adb0396 0x36e06a82b30a62 0x26a406f8a0d1bed 0x2d440f860b0b6e) (w 0x36c15985311a76 0x18dc44b8386816b 0x7a4134853b0072 0x37e06a82b30a62)) (q (w 0xc7c2f784b70911 0x83c2ab805905f2 0x236c06a82b30a62 0x37c12680b501aa) (w 0x17bc25b800c84c7 0xb542cb831b0b56 0x14ec29c8637074a 0x93413181ed1cde))) (q (q (w 0x2d406d82b30a62 0x39bc1e740b581be 0x1da42ab80590712 0x14c405a820b0b72) (w 0x2d606d80d50566 0x173c55785f11055 0x73c4138a2d0a72 0x14c406d80b50392)) (q (w 0x36e1378260816b 0x11fc3948a310025 0x16417c831f0bde 0x9341598551079e) (w 0x36c2988ba318be 0x283a130c5ab016a 0xe1a131c20f03da 0x98a18fc53b0e0e))))))) (q (q (q (q (q (q (w 0xc7c2c385cf155e 0x3541308557041e 0x14dc05a80db0a62 0x155c107831f170e) (w 0x36c06a853104c2 0x7b418f4261816a 0x15542a9820f0712 0x2d406d80d50a62)) (q (w 0x12262e3871484c7 0x14ea2a8c31f03da 0x17bc0f482690922 0xbe456b86451352) (w 0x83c2ab80590ed2 0x35415985310aa2 0x36e13180b501b6 0x173c1918aaf10f9))) (q (q (w 0x39bc1cd85370b0e 0x98c06d8261112e 0x2d606a8531016a 0x36940a48d8d0a45) (w 0x2dcc2a8840d0812 0xefc1cd87c91716 0x35429888971cde 0x1bb206dc0b5092e)) (q (w 0x2abc454856f038e 0x1d342e781f100d6 0x2c3429b8ac90aa6 0x2e1c37b83890df2) (w 0x15440e881e303da 0x14c405a80d5063e 0x333c43f40db81b6 0x302a0e3c06b0ade)))) (q (q (q (w 0x73c41384b91692 0x17bc06d81cb0496 0x14c415980b508fa 0x72e1e58d9881b7) (w 0x3419f85ab0b2d 0x2e1c1d282d50a72 0xe629883870072 0x1bec38a8587120d)) (q (w 0x14ec29b81ed10ca 0x37c1268a4b0072 0x155c2a987b30416 0x72c06d80d50566) (w 0x165a01cc531016a 0x17bc105896d0c3e 0x345258483049a 0x14e431b83a505aa))) (q (q (w 0x37c1c481ed0a76 0x72c06d80d50566 0xe41e283bf0a62 0xecc66a40d5816a) (w 0xefc06a800b0392 0x2d40e580db0072 0x73c41340398a62 0x35624189bc816b)) (q (w 0x7b400683a50a79 0x37e20887a881b7 0x7260f4834505a9 0x82e0dc81af0ec5) (w 0x1eba125c5f10fe5 0x247400942618346 0x222c75a42638b6a 0x2302134c2b314d6))))) (q (q (q (q (w 0x17cc41f431f8be2 0x3e408584888647 0x1e6c001879c8767 0x20fc00188408923) (w 0x2b423180c08973 0x1dec0d387e88a47 0x187e39485368a7b 0x233a322c5f911c5)) (q (w 0x241447046ed8bf6 0x17cc43446f791a2 0x234400188e08e2b 0x207e0de88c68f93) (w 0x11fc24a84cf0961 0x187c4018cae904f 0x31a2401c5310e52 0x1532210c4270842))) (q (q (w 0x201458f8a550dce 0x302213c7990f4e 0x16643c7842716d2 0x2b5c123857c884f) (w 0x201632c8aae8dcf 0x1762214c0fd0851 0xe6c0c145d994de 0x21f652e81ee8307)) (q (w 0x34e246dc46907f1 0x1cae2c38c690e56 0x171a059c1330165 0xb5c0f682d1056e) (w 0x73e0e78e76920f 0x20640d784d70031 0x4542f98811037a 0x247600a800b0022)))) (q (q (q (w 0x26f626384d30ff1 0x662516c121147d 0xd0405a4a3182d6 0x24162f989048683) (w 0x2642372c4d50dc9 0x142c1404991827a 0x224628a88908503 0x23d2214c1090851)) (q (w 0x121454448f58906 0x1f7e28c87de947f 0x1b22437c1cf10dd 0x43439646c98a3e) (w 0x9b61e2826c8e5b 0xa2a523c0b51bbd 0x14c4410428b8abe 0x103e207861c9043))) (q (q (w 0x30ea134cdc704d1 0x4741a6461d995a 0x23042b188fc823b 0x213c2b58912869b) (w 0x295e2fe890494ab 0x36252ec94d0fe5 0x9cc2c240d98732 0x27fa53ec5db0aaa)) (q (w 0x26a24ffc65b0c22 0x9cc2aa491d923a 0x1112540c5e31482 0x342444a8988c2) (w 0x37840f18dd6952f 0x15bc4274a9d8a62 0xe642074aa19182 0x17143428a0116c2)))))) (q (q (q (q (q (w 0x23242b2883e881f 0x2abe32d89be8d0b 0xeec2dc8c1907dd 0xe7c29d4aeb8ede) (w 0xc4e18982de9607 0x22da4b8c53112e1 0x1afc46b88e71096 0xe9c0888ac3195e)) (q (w 0xf241ca46bf83da 0x11fc1c580131416 0x14c424a85330846 0x2c262fb88b2872b) (w 0x29f2588c5090299 0x154c0f681e301da 0x29f66348c650a62 0x297a589c41715c9))) (q (q (w 0x215c5768163009e 0x11dc5f94a5f826e 0xc01088c8963f 0x90412382aa9667) (w 0x33628b80cc8557 0x1fca293c4d70a4d 0x2d162858b3b8346 0x1fca5a7c7df0a5d)) (q (w 0xd746534b5592ea 0x2d860d787d096bf 0x181c4298b6989ae 0x181c184886b154e) (w 0x135c3e8486b909e 0x2dce67f891a96e3 0x14945bdc5470c01 0x14444a187f296ff)))) (q (q (q (w 0x297448d494389da 0x270c05149439286 0x134c4694a5d8bf6 0x14142878dc314ba) (w 0x136c3e849439286 0x143c0d78dc31707 0x1eac0d187f30a0a 0x6e43c145059286)) (q (w 0x2e462118c689287 0x21ac42588fd083a 0x35840144b978f56 0x151c4a687f318a2) (w 0x149423689270a5e 0xa61858c311236 0xa43c181b31705 0x1eaa014c505172e))) (q (q (w 0x1c752450596d2 0x282c1c783a91262 0x3414489856d0a62 0xb6410c80a30052) (w 0x23f4035848b07ae 0xa62fd886b1096 0x19c22a3cb011a05 0xa4498c7ab1386)) (q (w 0x2da62b087268053 0x13c224cc0850931 0x2974469860709ae 0x1414278c5250c02) (w 0x45c08d8b5494bb 0x129a5aac4f10f56 0x1c941df85e9168a 0x13c43d5886b0432))))) (q (q (q (q (w 0x35c0cc472585b2 0x2ac141870f0336 0x155c41085550786 0x7f471440d78a62) (w 0xeac4748553168b 0x39bc06b81f1145a 0x1eac43582190a62 0x1e0c27682d909e2)) (q (w 0x25340dc893f0fe6 0x1c9418788e30242 0xd745b488fd0c0e 0x13c43d582190c56) (w 0x2dcc43585c505b2 0x7b418740d796fe 0x1c9630385bf195e 0x1c9447e81f712b1))) (q (q (w 0x12b41d583e3071e 0x45c08d87f30a16 0x1ac16c8219105e 0x1eac5bf856d06ba) (w 0x246c522886b09e2 0x230401488e319fe 0xf8e52e88d301ae 0x1b164f186c505c5)) (q (w 0x23f4392848d1591 0x142c36281f103ee 0x15b41f181a30fe6 0x20bc5228b7f052e) (w 0xd7403582d90432 0xa44718cff1236 0x297446980d71182 0xf8e43584f10f56)))) (q (q (q (w 0x28c5aa83b31829 0x19e427783290626 0x16fc3e880070036 0x1fcc0d783270a16) (w 0x7d40f981d104a6 0x278c6bc81a306fe 0x341448982970ada 0x1b6441788ab1212)) (q (w 0xf8c36681190d5e 0x238c67f891b06ba 0x234c06b88c10052 0x13c43d5886b14ba) (w 0xd741f186cd14ea 0xa64358cff1236 0x7c414586a713c5 0x208206bc29705ea))) (q (q (w 0x1c5a08cc769041e 0x142c5a083c71be6 0x282c05688a683eb 0x1c3c5c984db1b86) (w 0x211c2f4809b03ea 0x25d407184ad1a46 0x1e0c3f981490a16 0x1eac41781b90346)) (q (w 0x2d84014888509e2 0x7d627887ab0b8a 0x297446982b30ce1 0x23a2107c029110a) (w 0x208417486e1079e 0x14c430387690232 0x17ec17f80a28233 0x246c08c88fd01ae)))))))) (q (q (q (q (q (q (q (w 0x238c2e288c110d6 0x1e0c52e88d303ea 0x1eac01488850372 0x2cec67f820f09e2) (w 0x1eaa06bc4f10f56 0x2d8208cc4f10346 0x19c417f82b31906 0x35c08c87f31ca2)) (q (w 0x13c43d58a5d11a6 0x14945bd8029110a 0x4662b08b2e81af 0x28a0faca5d154d) (w 0xa444281f514f2 0x1b6298806c8053 0x1b447e41f59666 0x127424f882d03ea))) (q (q (w 0x2292036c1210be2 0x3d438741f58052 0x6f43d5420f820a 0x24140de893084a7) (w 0x1eaa174c1f511e2 0x7d44788a911386 0x1642904313920a 0x10f40578283079e)) (q (w 0x1c20040af95ae 0x14c44748bfd0806 0xf1e3998cd68653 0x246a1f1c3cf17f9) (w 0x19c41858bc70626 0x2a445324313920a 0x171448281f511e2 0x241418987ab0c02)))) (q (q (q (w 0x6f468c87aa8627 0x7d447889050ce2 0x2bc40f48e0e893b 0x394c2db87f31256) (w 0x31dc24e882f0cd2 0x241433888fd0616 0x94c18981f511e2 0x363a0fac1f511e2)) (q (w 0x45c4d24313810a 0x184428b864a893b 0x23f44d788c0893f 0x13c60dd878289df) (w 0x148638f85ed15c5 0x16841af46718b42 0x1abe0af81650a42 0x1b1603e80710e1d))) (q (q (w 0x204387806503dd 0xe6c1f9818319da 0x159447e8a551542 0x11d41cd83f9109e) (w 0x19657c8a551542 0x1c3c23f80371399 0xfd422e83c31b86 0x33b44f4831307f2)) (q (w 0x23c2189c0d90736 0x1943c184710376 0xba446983130f56 0x2a84427856511fa) (w 0x18544a441bb94aa 0x32d41268dc30572 0x60c298882f1746 0x194278418381b2))))) (q (q (q (q (w 0xba446983130f56 0x2a84427856511fa 0x345c6e1406594aa 0x6ec03288f1098e) (w 0xba4469839b01b2 0x159447e8aa114aa 0x60c0fe4065909e 0x2be41df85311716)) (q (w 0x159447e806511c6 0x1965508a55109e 0x60e09d81310e1d 0x5bc12a83790dc1) (w 0x120433f84d31b86 0x11dc3628aaf098e 0x2dc20b7c15d05fa 0x7a416a41bb8366))) (q (q (w 0x19941bf8dcf064e 0x143c370852f06a6 0x19fc0b8872908c6 0x1b1424082b70a66) (w 0x35ec36b81bb0f06 0x213c4178913052e 0x245c0ae830700ca 0x5ba189c1090616)) (q (w 0x1e0a0b7c10909ae 0x246a0b7c16f0376 0x1e0c23b8aaf1796 0x17fc3a586cf0376) (w 0x53c6ce816f022e 0xc2c48b830700ca 0x1ac4522829882df 0x17fc39a874b0e92)))) (q (q (q (w 0x6ee48989171af6 0x17a40f68e090435 0x1684084839d12a6 0xa660b7831302ae) (w 0x25c24a8d2908bd 0x2ab445386650556 0x143c056852f018a 0x135c2638dc31726)) (q (w 0x23040dd878309a6 0xc4c2d081570532 0x194427882f02de 0xc2c48b8109060e) (w 0x23c426b87d10896 0x25e29388f080cb 0x4240b2867102bd 0x25c3f9406580ca))) (q (q (w 0x424357406580ca 0x6ac032409780ca 0x6ee1d385a082df 0x6ec24a85ed1965) (w 0x5bc3f985a10212 0x62404c84ea8377 0xe9c24a803d08fe 0x6ec16481bf0f06)) (q (w 0x149408481570b42 0x5bc3f9809700ca 0x5c40b48b94807b 0x1e0a04bc4810cfe) (w 0x25c3628099837e 0x5bc3f9803d02ba 0xf603285250212 0x1214596406595f2)))))) (q (q (q (q (q (w 0x6d43c140978262 0x40410780710fa2 0xa4478815f02c6 0x5be03289170616) (w 0x1fcc49381a90f05 0x23c40b781370306 0x19448b80290616 0xf446982e911c6)) (q (w 0x5be2fb82e880cb 0x1c642948b310b95 0x5c63a387370e92 0x2afa0c4c3c317f5) (w 0x135c37e41a983ee 0x2b242468cae836b 0x8846bc81f103a2 0x6ee03589f10d56))) (q (q (w 0x6d4107c1ad10b5 0x31ca0aac1550f22 0xa9c5dd41b59646 0x3fe07f89ce8533) (w 0xaae1e0808b1ac9 0x55471f42c9895a 0x17f407f80a28627 0x22bc01689ec81ff)) (q (w 0x2ec1fc43798bd2 0x2ee107805f0736 0xe7618988350f21 0x17c0db898302c9) (w 0x1e440aa885f035a 0x269443043f38626 0x260c0ae81170746 0xe741f989d9036e)))) (q (q (q (w 0x2ec42c81ad10b6 0x21740aa885f00be 0x2ee189879101fe 0x217c430888f01c9) (w 0x2ec07f885d02aa 0x27642fe879112ee 0x2d42072c3d70626 0x1ac44f88223149e)) (q (w 0x16642a6873d0e6a 0x15b4072853118ee 0xa5c05d815510be 0xc4c3c885fd12ee) (w 0x6b61cd820e81cb 0x282c132841910f9 0x6b4107ccaf18d2 0xc3405186190a62))) (q (q (w 0xe7618987910b8a 0x26dc19d8ab51051 0x27640fb82210d4e 0x21842b080bb052e) (w 0x217c0728859073a 0xc4c3c8897702aa 0x39442c81ad0bfa 0x1db43618d468177)) (q (w 0x55442f81bf035a 0x219c189879110b2 0x2f6c43340e58176 0xe8c0ae41ad8176) (w 0x3a5c42d898310c2 0x217c0d6886d0bee 0x3fc42e80a302aa 0x27642fe879112ee))))) (q (q (q (q (w 0x31da0d6c0e50626 0x1d4424084950a92 0x1f6c3b6807d00e2 0x25340df885b10c2) (w 0x55442f85f71d2e 0xc3407f885d0146 0x276418285fd12ee 0xc4c3c8815902ae)) (q (w 0x28c5ed886c8147 0x2ec43380e5035a 0x55442f81b70c0e 0x335c0dd87348147) (w 0xa5c2298c770b32 0x26c54940bb8ada 0x3fe051837681cb 0x21a407f81531505))) (q (q (w 0x28aa07fc7910146 0x1c520a9c24d1482 0x6f407f41558146 0x1a2442d40ff90be) (w 0x28c43480ff02aa 0x27604e80c28147 0x243a07fc26b161d 0x10d40584155887e)) (q (w 0x31405e841b08f2 0x26e2058c0a700e2 0xd740d441598cc2 0x23d440d80128353) (w 0xc4e2988c5e835b 0xf2c19081fd095d 0x14c405a847d0aa2 0xdde17e82688643)))) (q (q (q (w 0x2fba1cec51916cd 0x1e462743a38276 0x106e096848887e7 0xba446943f387e6) (w 0x144c11f443f91c6 0x27b401b88a28897 0x27ca22fc39b139a 0xc46744798b52)) (q (w 0x1e4244448d8042 0x2262278c49902ba 0xef41f745278a26 0x14a664c8ac2877b) (w 0x15260a581430911 0x15363cd8a570f39 0x1f022d0c5f311a9 0x12c17b46718be6))) (q (q (w 0x17cc4644689809a 0x1b0e5e180a28d5f 0x231a362c0650f55 0x2ccc46c46d98be6) (w 0x1c563d188d68dfb 0x28a38fca8b0145 0x321454547258bf2 0x181c18480a30a62)) (q (w 0x14e41d085968e6b 0x1c923a8c531195e 0x22143b4c6070612 0x36fc211861e8edb) (w 0x21dc69a85c701a6 0x155421e876d0d6e 0x200429882251592 0x22043038309061a))))))) (q (q (q (q (q (q (w 0x18843a8476d8e02 0x1804298876d0a72 0xc2405189df0e6a 0x197454547358c0e) (w 0x180418480a30e6a 0x7bc3a847358c0e 0x1e4654f88848edb 0x39bc165839518d1)) (q (w 0x181c2988ced0736 0x6bc26b87b8872b 0x276405d87a390f2 0x1cd441b86070582) (w 0x22043c8839510e6 0x274a3c8c71f1002 0xb044ec87910cc6 0x1c7e30086070e3e))) (q (q (w 0x1e461e581fd17dd 0x36fc39485331005 0x9b4400872f01a6 0x14c439a847d0f22) (w 0x1f6c33d87068fb7 0x2ec519467b8a62 0x122c378877110e6 0x19744408735106e)) (q (w 0x1804303865f10f2 0x40c2a346f18e3e 0x6dc05787b917fa 0x14c43b7879308de) (w 0x197439a81ab0fba 0x21e437888750cf6 0x1c7c4b086010cbe 0x2bac2668dbe815f)))) (q (q (q (w 0x1974298839b143e 0x1c7c32f887912c2 0x151e37888750c02 0x151c43980bb015d) (w 0x197432f888110f2 0x180439a88370e3e 0x170411e8cc2815f 0x19ee2fd80a28a8f)) (q (w 0x330a113c2270bbd 0x165c1d4853903da 0x8341e784031416 0x16142aa8553047a) (w 0x2aa4129420d8a62 0x1c7e01c87248de3 0x1bc239ac941002d 0x2ec42046f18e3e))) (q (q (w 0x284c1d38b908e3f 0x2aa43d547db8a62 0x121e2438c8c9003 0x233a40dc5971985) (w 0x339452648218bee 0x1adc1cf8b03005a 0xe405185310de2 0x28c35b8a4c9053)) (q (w 0x20a424484250072 0x109629888970de2 0x23a4414c2ed1011 0x14c4303876f0aae) (w 0xb9c1628cd8905f 0x1644754800d01aa 0xf1456b823d1986 0x1bc4298876f105e))))) (q (q (q (q (w 0x20be3038039169a 0x12e424880bb1169 0x20d44b0882e906b 0x1bc435b8425169a) (w 0xe433d44258072 0x2aa40578425119e 0x1c7c45a4425815e 0x1884661471f969a)) (q (w 0x11f413685c1047a 0x14c401c8b4d0c02 0x1e7438f88de905f 0x1c7e01c86f10d6e) (w 0x11bc38f8961105d 0x14c43b784251552 0x1bc453680af0de2 0x12146464425815e))) (q (q (w 0x14c40e58b870576 0x19a42fc80d68de3 0xb467280a30c02 0xe4634826503de) (w 0x6e43bd40d7995e 0x1e7c51080c10e3f 0x3a1c56d82850992 0x18342418a2b049a)) (q (w 0x2d42988591001a 0xb467280431552 0xe4634826503de 0xbe23b7c3c5195e) (w 0x26a42a785ed094a 0x35c3158a7302a6 0x99405a85310ede 0x12b206bcc69195e)))) (q (q (q (w 0x1804303863f05da 0x54e29885530aae 0x54c47488290c0d 0x14c406b85570aa6) (w 0x2b5c11e881a81af 0x12940068a0901aa 0xb9c1768ac9078a 0xe429886010c0e)) (q (w 0xe9430385a30a92 0x54e06b85310a92 0x35606a80e30cd1 0x1c7a173c3a50019) (w 0x15f432f879f018e 0x17bc12c8cc30482 0x24c0768485083e 0xd417384890752))) (q (q (w 0x181c17280d50e52 0xe455481cb0c02 0x15545c2815301ae 0x14c42a983c5184a) (w 0x2d7431c8ad681ab 0x14e466186f1047a 0x3b630080390a62 0x1e7c65082c510e1)) (q (w 0x23a411e8ad68397 0x72c32f8cff1036 0x180440480ed083e 0x2aa406b815301aa) (w 0x2bc21280390a62 0x197c392802881ab 0x19a206bc6010072 0x180406b88d70d6e)))))) (q (q (q (q (q (w 0x28c56080391552 0x235a06bc6010072 0x23c2076c6b70cbe 0x1dcc3bd41538052) (w 0x96600188d68397 0x2bc21280d501ad 0x185425b8c8c81ab 0xb962fc815281af)) (q (w 0x28c06a82f994da 0x2d3421280af0072 0x17e401440af815e 0x21921d2c65f01ab) (w 0xc244c98347124a 0x12b42f481fc884b 0x12de1e2850706ae 0x5ba2a4c2c1061d))) (q (q (w 0x17dc41f416f8006 0x1f0400187c28a9f 0xf1428d84ae8aaf 0x4bc03e85c68b47) (w 0x40c3fd816518ae 0x18560bc818a8b8f 0x18e626d84cb0019 0x1bc626884e51939)) (q (w 0x11423b7c5fb1165 0x2992228c7c10216 0x30623b9c5c50bee 0x13440dc3f70ba2) (w 0xb645648bfd04fe 0x2392414c531015e 0x6e43c2482f82de 0x20de6478aba906b)))) (q (q (q (w 0x17ec42cc9c30145 0x23cc05d891490b7 0x298c74c8aba90bb 0x122c419885d0b5a) (w 0x216c3d689f31186 0x20ce41b85fb0146 0x2454334861b0849 0x17ec05189ad105e)) (q (w 0x1dcc41b883310a2 0x21442fd80a3135a 0x20dc4798a171066 0x206a212c85b0f5a) (w 0x1dc44b883eb0406 0xefc4f986010c0e 0x2bc16c882f084a 0xadc07e82d4884b))) (q (q (w 0x332c038838a8c37 0x6e43d6415d82ba 0xafc060830b0f0a 0xb645fe800f1602) (w 0x30441a4773815e 0x1dcc4ea82290f5a 0x302c5648443191a 0x97c60c8ad70b82)) (q (w 0xcb42cb823d0482 0x27cc30385390c42 0x235424780330a62 0x306300841d084a) (w 0x17e4051830b1c6d 0x180430388f314ca 0x30606085c51a0a 0x10940608033195d))))) (q (q (q (q (w 0x8a620d815e8183 0x16fa20dc1290f35 0x17e442944258a3a 0x28c186841b0ee7) (w 0xb9220dc2190612 0x1e7c40dc6010cbe 0xc3418480a30836 0x251c684441b8c0e)) (q (w 0x183c15e8c8c905f 0x45c0f88bec8c1f 0x19ea419cbcb13c2 0x122220dc41b12ae) (w 0x964463467b8276 0x7c44fc875084b3 0x16642c28555047a 0x1b5c4a386ab0c62))) (q (q (w 0x2bc29882d90daa 0xce426b87868d57 0x1e642b686ab06fe 0xc3c060839506ba) (w 0x323c3d5860719fe 0xb6468287a7052e 0x106c3c78115015e 0x161456b88288d57)) (q (w 0x180429880af05b2 0x1e7c3558a1a8daf 0x1612355c79f191e 0x3023a8c23d0b82) (w 0x54a41ac0af06ba 0x231c00188378bee 0x2b0442c485191ae 0x1aac41a885d8c02)))) (q (q (q (w 0x217e42e86aa906b 0x1aac430c9c30e49 0x1f142718a4290cf 0x21a64e180a30662) (w 0xb9c650859118d1 0xffc1e28899181a 0x18d21ffc0af1066 0x54231ac1f11c3a)) (q (w 0x18d44f048339386 0x20cc46b83ff09da 0x251c49a80c10a62 0x23b414b837f0daa) (w 0x2bc421886914da 0x106c42f886702a6 0xffe41a86ab022a 0x4c00b88650c59))) (q (q (w 0x18d626c84d5001a 0x30321ffc81b07fd 0xffc42c467b8cf6 0x346439243ff8d56) (w 0x14a405146ab8cb2 0x14c44e1820e8a53 0x90415f420f8736 0x270c2ca8e929037)) (q (w 0x31a46578a0b07c6 0x2bc16c853100ba 0x19ec0988c0c9067 0x20d609b8b568cf7) (w 0x2bc16c82c113f5 0x133c670485f8836 0x32bc29c85950752 0x16d42db8af103d2))))))))) (q (q (q (q (q (q (q (q (w 0x1e244a389c10182 0x6dc0d587330f0e 0x8e42b68c71000e 0x2bc16c81150f32) (w 0x106c3c782970f3a 0xffc63b85990a62 0x28e22cac85f0146 0x217c0518595072a)) (q (w 0xf622cac619022a 0x1aec06043d98776 0x16543d385310faa 0x21841ff80af0f3a) (w 0x98e40d82628b2b 0x18042e786690eda 0x32bc29c83a91386 0x149420d80af05b2))) (q (q (w 0x3c1ff8c770a62 0x16dc71d8a088d77 0x206e5808b2a8fab 0x2bc16c82391849) (w 0x219e67880a290bf 0x8a662889270451 0x4044938c5710c9 0x1c94432c30b12d6)) (q (w 0x1e243f787af199a 0x21a61ff81b70b2a 0x28e419087db0849 0x45420d80af05b2) (w 0x7ec5b185950c32 0xc86392859507fe 0x346457684250cd1 0x1c9419081370616)))) (q (q (q (w 0x186408a83ff0a4a 0x2082190c8690b2a 0x6ac1904425998e 0x10ac51c432187fe) (w 0x93415a8a4b19c2 0x28040518c5f0b5a 0x21842fc853118ee 0xc842ca83ff022a)) (q (w 0x19ec3ed8aa68643 0x270c4b0863f0146 0xffc5ed8c770c02 0x98a215c321022a) (w 0x217c3b683a1001e 0x10fc10787db1066 0x2bc16c89c312c2 0x31dc29883210836))) (q (q (w 0x10ac315847907fe 0xad406b8ce0841f 0x34ec506824d17c2 0x1744d585b7061e) (w 0x83c3d5853118ee 0xffc20d80af05b2 0x109a107c321022a 0xe3c2b6803f00be)) (q (w 0x28840e882850756 0x17044748c690f32 0x164450f8a230842 0x31dc29885250806) (w 0x19743d3829707fe 0x1e3c19087ab0c02 0x1dc41d4403f8836 0x106c05782d90922))))) (q (q (q (q (w 0xec33783210f56 0x98e1ff83210f56 0x2bc16c843d1689 0x31dc213c5310836) (w 0x13b40b6442b87fe 0x114c2b6875303f6 0x27b4248416d852e 0xa140b687990ee2)) (q (w 0x10ac67085c10ce6 0x14c41ae82d904c6 0x19743d381ab0f12 0x1e3c19087ab0c02) (w 0x1664057841b0182 0x94401f83ff18ee 0xfe10783210f56 0xd742b6898718e1))) (q (q (w 0x83c06083ff052e 0x2d120b6c599015e 0x6ac0b687e30a62 0xffc057841b05b2) (w 0x6ac3ec416d887a 0xffc20d816d084e 0x6ac71487ee82db 0x10f40b6853103fa)) (q (w 0x2bc20d82d90b56 0x5b61ff8c7707fe 0x11f431084230af5 0xffc29287290c3e) (w 0x151a128c6010a62 0x234c2c8826394da 0x106c4e18251193a 0x5b401f820f0642)))) (q (q (q (w 0x9461ff8c770a62 0x1f942de81bf0eed 0x1644634894d082a 0x304190843f118a) (w 0xf8c1ff803f041e 0xb640b6841b0a62 0x200a142c421015e 0x1c00982851386)) (q (w 0x2bc16c825107c6 0x14c40b6803f0836 0x14c44e1826282db 0x5b442d803e84a3) (w 0x370c237862c82db 0x287c06c866884c7 0x1804414843d04c6 0xb642988c770ee2))) (q (q (w 0xffc292841b015e 0x5b6107816d0642 0x942131c47f08bd 0x180420582518c42) (w 0x14c44e18263087e 0xfc107832102da 0x98e1ff8c770836 0x3232142c5fb0fc9)) (q (w 0x170423f8247057e 0xb64536860d1d52 0x14c4203840b015e 0x6fc2de8782882b) (w 0x1744021894d0fe6 0x105447186690d76 0xc8429286011386 0x101c01f820f0182)))))) (q (q (q (q (q (w 0x1c00783ff18ee 0x102c298826307c6 0x2bc16c841b02da 0x102c10782508087) (w 0x106c1ff8c7702da 0xea201fc03f0c02 0x31a401d8b8701a6 0xfc33485cf0a72)) (q (w 0x1dc424186010f22 0x101c2988c770086 0x2bc16c820f02da 0x4541ff85250836) (w 0xfe43280a28077 0x255c05782d90ee1 0x183415b84868087 0xe4c2dc862d0912))) (q (q (w 0x31dc73786d7143e 0x258453689570a62 0x180432f804304b2 0x2ac1ba819881a7) (w 0x2bc453188ea82db 0x66607c816902da 0x5b40c5809b15e1 0x9460de803a841f)) (q (w 0x25ca131c8291685 0x38941c4432181a6 0xeec1e183938c72 0x19a44ab8263016a) (w 0xf8e05180d30c02 0xf8c59b85f7062d 0x484069843f052e 0x2bc01d80a30642)))) (q (q (q (w 0xeec13143218182 0x98c1c983da87c7 0x1dfc239818907c6 0xec4ab83210372) (w 0x34c3008669016a 0x10fc4ab854f0146 0x2af2190c0a301a6 0x10fc30083210cc6)) (q (w 0xc86051825101a6 0x94419086591579 0x28c0698601087e 0x354a021c0a30086) (w 0x323c1ca40d38672 0x28c0218d05016a 0xf0c58083f48643 0xf8e0068a988727))) (q (q (w 0xf8c27082511cb9 0x123c1c98bfd0776 0xb642f4847f0902 0xe4e4ab803b015e) (w 0x1d3c38d870d0681 0xeac24a85331062 0x2bc1df83c30736 0xe4e1c989530076)) (q (w 0xfd420b807508f5 0x19441ca43bb87de 0x18044ab82630c02 0x10c19083930f66) (w 0xce43e140438146 0x32341238c0a84c7 0x122411c82b70b0a 0x8e629880af05b2))))) (q (q (q (q (w 0xec05282770b4d 0x169a13bc5311602 0x7a429c826b017e 0x110c0fe8e2904ee) (w 0x8e46a78b010792 0x282c247872906ae 0x196429685310fb6 0x255c01d80af05b2)) (q (w 0x135c26984c71a0a 0x974052423989aa 0x2a5a052c0c5017e 0x8e4300425d8026) (w 0x94401d8e5d0473 0x93416380d684d7 0x173c3f68c650c3e 0x35e18985310b5a))) (q (q (w 0x9ae051804304d5 0xadc2408c0b1919 0x353c2c2874f048e 0x210c35f8ca10b56) (w 0x14c401d80af05b2 0x31dc2d580d684ef 0x180432b860704ee 0x1ca206bc23912ae)) (q (w 0x1804505866900ba 0x133c27080d70a62 0x28c11c826b09c6 0x2af40a940d78086) (w 0x7d62fb81f48473 0x136c71284cb04b9 0x97600b825c84d7 0x14c41068ea70801)))) (q (q (q (w 0x20fc0fa8840841b 0x7d625c8541015e 0x35c13bc5f7087d 0xb1c05d88c6858f) (w 0x255c06b81f50076 0x5bc46f42c78146 0x2c2406b82c7119e 0xb1e02180d7087e)) (q (w 0x237a190ca911169 0x233a1abc03b0176 0xc841ab80030176 0xb1c12c89610182) (w 0x35c0fa80af0076 0x2ee05189570086 0x6bc10684db0f81 0x10c05782d90076))) (q (q (w 0x2ec06b8c8f12ae 0x323c13b41f58146 0x2ee05d81f501ae 0x32ba0fac1fd0959) (w 0x30340fec1ed05ce 0x2c24460420d8a4e 0x83602e820c84ef 0x6f442181cb11d9)) (q (w 0x97c1c7802f018e 0x32bc375857f065a 0x28240f482b70a72 0x8341e584a50faa) (w 0x3094510863f03ea 0xec05a865900ba 0x180405782d912ae 0x161202ec53104ee))))))) (q (q (q (q (q (q (w 0x1214646863b0dce 0x7f42448d2f056e 0x12dc30080b501c6 0x2f744ab80af05b2) (w 0x91c2c240e38a62 0x101c64686e70afa 0x14c42448401056e 0x72e05782d90652)) (q (w 0x14e420387510b2d 0x12940e581ed03fa 0xca425b8bdd01c6 0xb64298805d0cd2) (w 0x2ec3008957015e 0x176051804301ae 0x38e01d81bd116d 0x353c1e280db0911))) (q (q (w 0x134445885311686 0x1fa40d787c516c6 0xa5c0dd87590346 0xec12888ed0ada) (w 0x180432f80e30176 0x2bc1ae80a30086 0x204c02e89610182 0x180402e865f0076)) (q (w 0x8e2021c0a312ae 0xec0de8a6d1a0a 0x1b92021c04301ae 0x14644fb405d8b56) (w 0x205c11d40bb8b6a 0x35e2fb89128183 0x10a071c01307c5 0x12d412e41bb8bf6)))) (q (q (q (w 0x3a4c10841cb97c2 0x10f42dc8ac9044a 0x10c16080af05b2 0x11fc3068c8c83eb) (w 0x187c2c888dc83fb 0x183a0fec2bf03fa 0x139412e420d8902 0x137c12e422589a2)) (q (w 0x8ee1368239899a 0x1804076847d0a62 0x10c160803b029e 0x339446e40ed94da) (w 0x287c1f581f5099a 0xb0435b8ced0736 0x14c401d814f0086 0x7f20fac83b0c0e))) (q (q (w 0x17041e78247001e 0x1c6a0fec53111d2 0x3a241268209041a 0x2bc16c81fd0b72) (w 0x53c02182c10d6e 0x14c453680b50076 0x7d60fa87011076 0xc3c0fa847d0475)) (q (w 0x1944298860718ee 0x2bc16c80ed0c02 0x10c160803b029e 0x323c40f40af94da) (w 0xee0dd803b015e 0x10a057c2bd0e69 0x119c12e40438bf2 0x10c128815281db))))) (q (q (q (q (w 0x2d3c21c403b8076 0xc2405140438a12 0x323c3b480288377 0x7f61d2860083eb) (w 0x12a2106c5f71191 0x38ca0a0c4850282 0x8de2348399046e 0x307a095c1f70255)) (q (w 0xc6c2be423b8532 0xec50a84a084a3 0x9de46683d484db 0x8fa15ec47d0b99) (w 0x28a11fc03b0a06 0x10f44fb42bf9a32 0x28a163c519125a 0x147c36e42e795ba))) (q (q (w 0xc3e1dc88348613 0xc6e0ce84d70f69 0x31a2087c10f0145 0x1922190c5870e52) (w 0x13ea194c5b11782 0x270c3c743578a3a 0x213c2fc80a3037a 0x40608080a28727)) (q (w 0x16021caca710145 0x28a1d2c40b0a26 0x148461a42b7856e 0x28c4bb816502be) (w 0x242401088ca8773 0x1d5c38287148793 0xd7416f86cd1432 0xf2e0018121092e)))) (q (q (q (w 0x1c0a1e7c4db1939 0x5ec2a143eb88da 0xd0e1a180a287ff 0x28a0f3c1e70145) (w 0xc2c05141dd83ba 0xb3e16780a28617 0x28a169c2d30145 0x248c05144019242)) (q (w 0xb4616880a2882b 0x28a17fc2ff0145 0xb5405141098212 0xb5e16b80a285ab) (w 0x28a089c2c10225 0x3e4051410b8216 0x3d607a80a281f3 0x28a07ec0fd0145))) (q (q (w 0x4440514105820a 0xb2e16580a28223 0x28a183c3070145 0xbec05141e183c2) (w 0xbf617e80a285f7 0xd2a159c2b30145 0xad4051434b8582 0xcf619e80a2856b)) (q (w 0x28a19fc33f0145 0x7a405141e383c6 0x7b60f680a283d3 0x28a0f7c2c103dd) (w 0xd140514347868e 0x106e52880a2868b 0x28a210c6ff0145 0x2964051442394c6)))))) (q (q (q (q (q (w 0x10ae57a80a2884f 0x28a221ca6f0145 0x2c34051445f960a 0x11be51d80a288cf) (w 0x28a23cca6b0145 0x2834051447b933a 0x121e75a80a28907 0x28a247cb250145)) (q (w 0x2c9c05144a5966a 0x12e657180a2896f 0x28a27dcb210145 0x2c2c051452d960e) (w 0x16065b180a28a8f 0x28a2c2cba90145 0x1b8c0514595974a 0x16ae4a980a28b2f))) (q (q (w 0x28a2dbcb790145 0x2fc405145b99822 0x170630b80a28b7b 0x28a2e8cc330145) (w 0x384051460d9902 0x183e64180a281c3 0x28a30bc7b10145 0xb0445746218cfe)) (q (w 0x18fe5fc80a28c77 0x28a158c2b10145 0x249c0514649993e 0x19ee41880a28ce7) (w 0x28a33fc89b0145 0x294c05146b79a66 0x1afe65280a28d77 0x28a366cd830145)))) (q (q (q (w 0x37b405146d79b3e 0x1b9e6f080a28dc7 0x28a375cc590145 0x379405146ff95e2) (w 0x1c0e4cc80a28e03 0x28a386cdbb0145 0x383c05147259bde 0x1d4665e80a28e6b)) (q (w 0x28a3a9caef0145 0x3b2c05147579d66 0x9601280a28ed3 0x28a3b6cd3b0145) (w 0x3a405147719326 0xe461c880a281d3 0x4723c8ce6f0145 0x3bc051411d8582))) (q (q (w 0x546160815081df 0x28a10dc21b0145 0x3ae405142438486 0x1ece16088a28f63) (w 0x28a22bc4570145 0x14cc05147d5931a 0x1f6e4ca80a28a67 0x28a3f6c8050145)) (q (w 0x1764051426984d2 0x15462a880a28bb3 0x28a06dc0db0145 0x7240514803953a) (w 0x201616088268393 0x28a214c4290145 0xb0425843b38766 0x204e48380a28963))))) (q (q (q (q (w 0x28a01cc0390145 0x156c051481794fa 0x19603280a28ab7 0x28a01ec03d0145) (w 0xb041bc482197d6 0x209e6a580a286f3 0x28a290c5210145 0x1b14051482994f2)) (q (w 0x20c64bf80a28d8b 0x28a1bbc3770145 0x1144051461b8c36 0xb061608a1c88a3) (w 0x28a189c3130145 0x66405142298452 0x28e10780a28333 0x83e468803b1191))) (q (q (w 0x972419c5311605 0x1c6a41dc4cf09c2 0x34197485f95c2 0xc3f3432f8026) (w 0xc46c48618fca 0x19540214865841e 0x184c15a85ee8087 0x3b622d80ec90d3)) (q (w 0xcf615a833d05a9 0x19ec2a885e91399 0x14cc1f783f9009e 0x129c2f48cb688b7) (w 0x5b42114551877e 0x12c63640a38146 0x21ae23e8b6a82db 0x972436c5f50d65)))) (q (q (q (w 0x134c263847d0b9a 0x26f42f88dc290fb 0x134c43e8d05057a 0x218a15ec4d5098e) (w 0xad42c7487d8796 0x15945e885fe8b1f 0x2b4c3f2488f83ee 0xd4c1ae835b11aa)) (q (w 0x41418382d6912f 0xf3e26583ce9133 0x226e30885130c8d 0xba2451c5630bfd) (w 0xe0c2d242e98006 0x229e0fb8bd0914b 0x269a455c6710f9d 0x22be0af816301e6))) (q (q (w 0x1912403cae7100d 0xfe2458c6010cba 0x69c3f3444d889a 0x2392466c305168e) (w 0x1a9c49a89e10d56 0x233443b81f70442 0x236414a8c8f11c6 0x159c420805f0076)) (q (w 0x269c42088b50ef2 0x235c0158083010a 0x26004803b11b2 0x2160838a4d1061) (w 0x238c2fc830b02c9 0x240038085191e 0x323c32240098a4a 0x121a042c6090616)))))))) (q (q (q (q (q (q (q (w 0xccc13186ab8202 0xbdc15d885e84c7 0x98c481835305e6 0x6a443b8991060a) (w 0x237c2b082970b36 0x196433188e311ca 0x236442080850cbe 0x275447080090076)) (q (w 0x2754470400991c2 0x8940758348810b 0xafa131c60b0c52 0x4d445742bb8cba) (w 0x6ac3e187790fce 0x2446b81b7037e 0x2382004c8e1060a 0x238447286510c02))) (q (q (w 0xd2645888de85e7 0x21dc0fb82f303d6 0x238401d88d90012 0x2632280851082) (w 0x236400485610691 0x21442088e10076 0x2442c88e08013 0x2160db87c28013)) (q (w 0x27140f5c2b707d1 0xbce3f381090e36 0xbcc0f6807d0e59 0x6ac3bc87e70166) (w 0x42426b88d7037e 0x2e32179c19d0f86 0x1de42b7829500d2 0x1c6c4e680b3116a)))) (q (q (q (w 0x1f6c0e881ed0bda 0x2408482d705a2 0x2714084815e8693 0x27140af43e983da) (w 0x86c31389ee8fb7 0xd241f485470fb6 0xd263f381090012 0x5821f4c3a70dd5)) (q (w 0xac44d883e9138a 0xbcc08483491082 0xbce08081648563 0xac41a4c5f31189) (w 0x40c4e642b18012 0x1bae3b588ee87d3 0x27a413784e71529 0x20c620b84ea8fb7))) (q (q (w 0x38a146c28d0b39 0x14dc1fa84190866 0x139c23f85e90736 0x10663ed89e904de) (w 0x134c67786d104b9 0x122403c839b098e 0x167620c86a913d2 0xe6c20c85f508bd)) (q (w 0x1f6e30086b28da3 0x6543ed84930d65 0x181c33687da9083 0x97425a84bb1082) (w 0x10cc02c80550472 0x27a4244859d08be 0x1b441cd83e90d52 0x1e41fa8419082e))))) (q (q (q (q (w 0x106435489e90912 0x122403c83f90736 0x1064354839b13d2 0xfbc03c838880ab) (w 0x23c3d9405987f2 0x9bc1c4838d07ea 0x1aa41cd845f13d2 0x9dc249459d8832)) (q (w 0xc641f486010c0e 0x4c26684bb096a 0x1aa402c845d082e 0xf0420c826f13d2) (w 0xe6c02a807907ea 0x167400984cd0d66 0x16422e841708be 0xe6c4f484190d52))) (q (q (w 0x117c2fa805504de 0x187a02ac39b0832 0x166275836d0b0e 0x1aca03cc5d30fb5) (w 0x1e4347822b0c0e 0x273401580910bea 0x117402c847f099a 0xfbc20b847108ea)) (q (w 0xc6602a839b07ea 0x20e426f84cd00b1 0xfa626a871486db 0x21c01583791399) (w 0x1e429f40878736 0xe6c015803707f2 0x2e3c13783e1171e 0x71411b81ee8057)))) (q (q (q (w 0x1acc7198bdb0c0e 0x20c471983f9005a 0xdb401584b509d6 0xc641cd82bd077e) (w 0x15c4436402b8bea 0xac2fa88e100aa 0x161c32e85d6806f 0xfb421e8d051566)) (q (w 0xdc01d8db507aa 0xae1cd83190056 0x1ec3a287bd09d5 0x273436382c10bd2) (w 0xac00384b1100a 0x19f2015c0550736 0x38c31d838b08ba 0xde1cd826f0902))) (q (q (w 0x1e6009845d0779 0x244115860912bd 0x27b429b84750ba6 0xe241c683f507de) (w 0x9bc01b89cd01f6 0x1384267807900aa 0x113201bc39b0056 0xac2678037010e)) (q (w 0x1e44204402b8736 0x133c2f480e300f2 0x9bc08784e1139a 0xde1cd802b0a66) (w 0x10241f7847100b1 0x14cc1378389080a 0x16601b839b0056 0x1e603c846904e1)))))) (q (q (q (q (q (w 0x21e3c885e90b55 0x21c1cd807900b1 0x17c447840598056 0x259c13b85a680f3) (w 0x1ea40d888ee81c7 0x15407180fb8f9e 0x1334263840b006e 0x14c413884750976)) (q (w 0x9bc043840d029a 0xe6c01584b50a66 0x14fa071c05908fe 0x180430385d30596) (w 0x103413880e3038b 0x2734299826f010e 0xe6c015805908fe 0x684567877a81c7))) (q (q (w 0x8ae4b381a1832a 0x12411581a10f51 0x71407183f50096 0x1334263803700aa) (w 0x11fc25d84b5139a 0x164206827108ea 0xac299826f010e 0x250c36240498736)) (q (w 0x174c30480fb0be2 0x1244f685370596 0x10344e6827108ea 0x164263847f099a) (w 0xac2998037010e 0xae02a839b04de 0x1e201bc5f10f05 0x7a429f40498e2a)))) (q (q (q (w 0x173c32740598b16 0x18942d98482810f 0x18fc07e848881c7 0xf207dc02b171e) (w 0xf62fa85f109aa 0x3f63c784d71bb9 0x196c668403d807a 0x7160f382d48343)) (q (w 0x2e6a0f3c1e905a9 0x213a115c649012a 0x210a11bc5f109c6 0x8dc3da803d036e) (w 0x138c5d68842807b 0xb1c11c423789aa 0x17e408483b884e3 0xa207ec0fd007a))) (q (q (w 0xf442680fd09aa 0x3f418d87d881fb 0x210c11b839281fb 0xf601e884d01fa) (w 0xf419140fd8a9e 0x9de0f48420846f 0xa4c2e4825706fd 0x213c11b844884af)) (q (w 0x216c3c740fd81fa 0x20fc11b884d01fa 0x4ec0ad403d807a 0x23d41e840fd80e2) (w 0x8de01d840b159a 0x3022149c1ed05a9 0xec328844b0862 0xc6626486348583))))) (q (q (q (q (w 0xc6e3fc803b1b89 0x1b52191c5010ff1 0x2114372436d92c6 0x6bc1ff855686f3) (w 0x1bf21c9c0030042 0x198423b85dd00ba 0xdf42468955111e 0x8430c8289052e)) (q (w 0x225c16f405d8006 0x21fc3a586cf0042 0x13742ab43b98006 0x113c4c743bd8366) (w 0x9c21684b307ce 0xcac1bc867911aa 0x233c35c817d066a 0x7cc16d8d3906fe))) (q (q (w 0x357411081d10dfa 0x8416c80d10446 0x1d042b786190792 0x1d2c35886db0e86) (w 0xc43f8749148a 0x1741dc81270246 0x8400183ff0aae 0x9c1de8776804f)) (q (w 0x1782013c0030042 0x25543bb866108ee 0xa2414b8295091a 0x17600180210c32) (w 0x5f60018021112d 0x1ae419a81f31b2d 0x1a8c34f83fd0382 0x19e433a88d502a2)))) (q (q (q (w 0x1a4031806106f2 0xdfc44780270dfa 0xe4c02e817d1b62 0x1d0436d86cf0d62) (w 0x3442b7887f0e96 0xf24010852505b2 0x1242013c0030c32 0x2e40f188031132)) (q (w 0xc9c1bc88d502a2 0x84292889706fe 0x17fc3a586db0e82 0x21bc372405d8006) (w 0x291a030c66115fa 0x195428889790b26 0x1844678d770b42 0xdfc4168327022e))) (q (q (w 0x1bf440688610db6 0xf5c013803d00ba 0x1d2c3678741125e 0x18601080030bfe) (w 0x16842cc865519c5 0x1841a9835d0936 0x1bf41d7880d10c2 0x1d2c3a086cf00ba)) (q (w 0xf401083d70bfe 0x1cac246405d804e 0xf5c2b185690dfa 0x148c31640618042) (w 0x288c01a802f0992 0x78c373880310c2 0xde446a815107fa 0x1cac467829b0eee))))))) (w 0xc01085250a62 0x358512 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,16979255381),(2,465560778405296640293640415946263891214352),(4,117658012811350),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,8486511172590022500448),(16,139102516093015),(17,10470162529),(18,631425893781113015585282998324),(19,626465669851507188926289207337),(20,138555177050236),(21,16174981321),(24,936830645841281160),(25,139649050722388),(26,562188511674550795752100531618090089635889),(27,138548129767440),(28,15503646772),(29,2040039),(30,1376296),(31,75263565078111625101058100),(32,101165338624009),(33,9408979020254428274903),(34,72543408318602903630782576),(35,104465954168995),(36,123159664599136),(42,14295834777),(44,132504305901620),(46,5132006767423546968253052641271856),(48,9335016338144791027785),(50,138548733771828),(51,99135754568056224505602065),(54,103374595103359882926415897),(55,38387564200849228427616278),(60,138553498476640),(66,117658213949526),(67,77682892875749930246586558),(75,1148541614467260563),(76,138548129792097),(78,7674768869354344947854),(81,5172564143275981133106339327909940),(82,62871669594184056575164548),(87,1017926779175133331),(88,4868332962466785702914012541493383),(89,6789117975588439728263),(90,1966243),(91,113260906135695),(93,9445881522747994726607),(96,51510100117918069358780894998945906716),(100,6789090951236795219984),(101,11806479219254102499369),(102,9408825870374541697174),(104,1491011),(105,11806479219254102401053),(106,138555177050165),(107,138554572144725),(108,132506654974153),(109,9335070434673411792948),(110,1013428127148482695),(111,136350046290040),(112,968358592548855860),(113,626470506366834265832272707636),(114,8892267487368790024334),(115,113949781466451338357882935),(116,42540468493656437207741907895025860660),(117,1148555357825917087),(118,1080987620258488521),(119,77078356138417978839679028),(120,25388475337673277540712452),(122,84122639949876),(124,86321663205428),(125,968391031362994228),(126,7932928698149116190855),(127,130302598029444),(128,86321931657268),(130,84122639835188),(132,117108257234996),(133,86321663090740),(135,117108525670452),(136,117107988668468),(137,5756068780064155664437),(138,1335320),(140,111225861386506744732450857),(142,5192928280498898702902747494318133),(143,2150098843603716468584700197396484),(146,711652309847171095),(148,139102516346977),(149,10920981455022487576612),(160,122060220391571),(166,122060220809351),(169,138555176222816),(170,126457260597391),(172,1139543212849635536),(174,522459663867091640850098307217),(179,4685981958111276490793),(182,968391031161692295),(183,712789),(184,7647099845561589291394584344657968),(186,548888),(187,1035942826683719814),(188,102265185853586),(191,7181353014),(193,9298127371192272715900),(195,1035950524204638342),(196,1040445876621942919),(201,633902377990552206066352316566),(204,631416521395993790661925150772),(207,76774980719650129266786446),(208,1148550411231813822),(212,4685968447862754172969),(214,1013428127752880263),(218,72241804080033096134967464),(221,136901614182452),(225,572010484828921894),(226,6936777507566152359988),(227,4464440867097980248089),(228,1139508573870653492),(229,77078356174462170498187452),(230,1135024216435089460),(231,2072739),(234,572023680109625399),(236,9482747966749674209333),(237,1148555358832025663),(238,95119098552372),(240,92919806599220),(241,11342749748),(243,846774598091571252),(244,11611185204),(245,64381166666242057993084980),(246,11074052148),(247,774711505958502453),(250,16711950505),(252,170431214968879),(253,10470228065),(254,16711950389),(261,10470162457),(262,126458065297510),(263,116556286443604),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981732978822),(269,1062973771168653364),(274,139104328728733),(275,633898146676437117014570901686),(276,72542338294853338922098740),(277,5172611198598000137694654288142388),(283,1121520016971981000),(284,139104328786126),(285,72845455315074671814230149),(287,9445881520549575532763),(289,6235706646177697013812),(290,123708883886237),(292,4685941425713019543593),(293,138549069291550),(294,102266259734690),(296,1144052860663316669),(297,138548666663009),(298,72845455396146612872118417),(299,111232981829720296198225965),(300,1139533865390080096),(302,131956026753228),(304,86871887806489),(305,633902378470248628319086174365),(308,828762946817654836),(309,131956496515229),(310,77380439947316950917095624),(311,14295834787),(312,77380661434356520602738898),(315,1121499673590603828),(320,1013428127954034847),(322,116558836178974),(323,71937838568131166416920721),(325,15237582624166085582921),(326,111225344837137533896089641),(327,13577375657532561621039),(329,846774596413726772),(332,1085469776657268881),(336,117111814070405),(341,532374972757682964120619630737),(342,77078356174462170967818414),(343,945851176566060885467527635054),(344,963871485595402292),(345,12282388532),(346,12550823988),(347,12013690932),(349,1139547611096883252),(350,123709488275657),(351,140754199715892),(352,5172640921855542077620071496843420),(354,120410952949910),(355,9445881522746920943823),(356,549710364621833915466157047953),(357,101715899752500),(358,14228414585),(359,846777896962129972),(360,846777896961998900),(361,828760198978109492),(362,846774597487591476),(363,846777896022474804),(370,138555175993397),(371,846777896961876020),(372,8322211925),(377,828748653367722036),(380,136905371680821),(381,101717107875892),(382,101717107744820),(383,136901614297140),(387,101716168220724),(388,9408771827179013193873),(389,136901614051380),(391,968387732828315801),(392,1116994424628510761),(393,132506654711860),(394,1153061709319610556),(395,954848891298807869),(396,139103322095729),(397,981897982155620454),(398,981889732597473426),(399,138551887863880),(400,9335137995815453892814),(401,74961702855361106359713912),(404,77380661420846272885686447),(406,138554573168781),(407,981897982155931678),(411,999917328669024391),(413,13208337187766832390185),(414,842263300809064500),(415,139100906020916),(416,15503483006),(417,103915459944500),(418,139100905906228),(419,139100905775156),(420,117661972242518),(421,851282595698409525),(422,9298194951023394496617),(424,139104932864184),(427,77380661380299578292846751),(428,1819512527802261548),(431,138549069316193),(433,1720444884026351671),(434,76472601839432464497975458),(438,176477455179807),(443,824242854515867700),(445,16912769145),(448,999917328669073543),(449,9372026984761090752713),(450,8892253978219175354504),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(456,77078356138428421582872628),(458,1121500773102043188),(462,9408956492909435781240),(465,1040449725516685447),(466,1148544363515273416),(468,954875284611965060),(470,1080990367828877417),(472,136350046027873),(473,1080950232232017972),(474,707149264137011284),(475,846763051743076492),(477,72543814246074809807569031),(483,15200626083974682902569),(485,9334624524976001572889),(486,1035945575865450695),(487,1013426478216618068),(488,1035941177416278150),(489,1035945575462789254),(492,9408879922918737567889),(493,131951865233433),(494,1080990361453142057),(495,4685909891718998056985),(496,8191322759755786788996),(497,8043730788922128744582),(498,138549069094965),(500,1139528367764086880),(501,8302016734450324480084),(505,72542965596745134601592964),(509,138003609215111),(511,139103321694292),(512,828757449729155124),(514,923326993851793540),(516,932334193106534532),(518,986377388634980484),(519,1085494518890553545),(520,136350046027801),(522,855785096552300596),(525,846777897297674292),(528,1121499673590530100),(529,851275997957562420),(530,77077876405949331800039536),(531,1121496923536261172),(532,959348643239198744),(533,846777894210412596),(535,1148557008301383839),(540,77078356133924276428005582),(541,77078245336349749439611014),(543,138552828133500),(545,1148518520964980788),(549,9445881515601102069975),(552,7822090597270244720668),(555,1121528813467394100),(556,900799097895395409),(557,72543408426712387317678132),(559,959382182505422900),(563,968391031027605556),(567,9445872477611964604468),(572,828760199582089268),(573,76169374120717993496444980),(577,1139514621251829812),(579,9371774752391269875764),(580,131951194325124),(582,1139542655241158743),(583,633902378470018916152197267508),(584,1139528367697231896),(585,77682782190751096734187673),(588,905309847033135237),(590,5571380628855558955049),(591,1153061707037786271),(592,122060220833990),(593,1720444884228038711),(594,77075810226505035684167732),(600,702645114753835061),(603,828762948495392820),(604,828760198239789108),(606,76775054655261157344133270),(607,207266465112086),(609,74959046177398833338679416),(610,1013428127148531847),(627,7785431311701242953865),(631,623991300413729154540505931863),(632,72542965475144645926355090),(637,828760197904244788),(639,1148557009174143191),(642,1135030815450923132),(656,7859141721853539688500),(659,140202431144086),(660,64987621964039613358063668),(662,1022420481855488052),(665,117111142899764),(666,89464975092337560468619289),(670,123155906691168),(673,139103321096220),(675,1022418281489924148),(676,833265997897203765),(677,8523382168584002486419),(678,963886878691368984),(680,9408879931166014693577),(683,1139528367697264668),(685,828762947891413044),(696,139098422173749),(697,37480722203628425615786028),(699,12987079847173117632585),(700,1139547059461750880),(701,623989487689469876103349305497),(702,1144052860663316666),(704,968361341596360756),(705,38387564205347329960124464),(706,77078356138423475189858356),(711,75565944255605904046809140),(714,1148557009375043636),(715,77078356138419625489850420),(719,1148557009375387855),(720,139652204839033),(721,8523364151436311257238),(722,130857387614409),(723,10604380185),(725,959382182840803380),(731,1139542110049198132),(732,64382089098034530724585524),(734,959348643239198748),(735,8523395679379462021252),(736,1121500773101920308),(737,8228216247906159075487),(739,616558521653239920082172387441),(742,1013428127752904905),(744,905324690439970868),(748,7859137223203191201844),(774,828762948361232436),(775,828760198508224564),(778,56826376422338053885018252),(779,689132665597231156),(781,959370085729984564),(782,69521167673658755832266900),(784,7748326147773932134452),(790,9335034403677772824780),(791,8486484173537817460935),(795,1017930077441392789),(796,123708883837061),(799,968391031362986036),(802,138552827101237),(804,631422264347052794260856381492),(823,1139527813914435608),(824,116558702518300),(825,828746453807570996),(826,1787965337157812228),(827,9408839379524156366998),(828,1823994134176776196),(829,7859209280796557885492),(831,959367337286344756),(832,572017629976780822),(833,572010484828921878),(834,8486457129394494054484),(835,34155733401264832295256072),(836,855785096552194183),(837,227057674412070),(838,21761550277852453192908804),(840,99136086636478846428848196),(841,1148544913740849359),(842,1139527813913870360),(843,2629943),(844,1153060608666992819),(845,9150598493085333971064),(846,101167352012950),(848,131957436235919),(850,7932987261437885997188),(853,76773578771593131449303092),(854,3481897),(855,126458065264742),(856,3547433),(857,138555109081141),(858,1148557008301646014),(859,846777346602336308),(861,824254949345116212),(863,100615582687284),(865,633901773896662832674883518516),(866,138546787024920),(868,9408807865323961442454),(869,557121078272726585324201902213),(870,855784545856962612),(871,3547447),(873,1720497661725778023),(875,824250001542791220),(876,123159530381408),(877,3547457),(878,8191286718314182787217),(879,140203907670151),(880,8301967182756440096913),(881,5608481308422950846488),(882,139103322095700),(884,1697914241036107814),(885,136354475507832),(886,131955623329845),(887,8301967165713808564359),(888,1139527267782991956),(889,119687567288493311217205314),(890,524942193997013566982808838279),(891,136353804877944),(892,900800198816596040),(893,954843394345042004),(894,1139537163924217958),(895,77075441242078467832651828),(896,103366375317556),(897,631407152995700067127346233396),(898,139103321096217),(899,124259109470341),(900,1040449724912705683),(901,1139547605123973144),(902,47153752236140336288874524),(903,1134987379439861884),(904,1143994578694602878),(905,122060220833927),(906,1139533865389334624),(907,7674561686727914750087),(908,3514721),(909,963850593599782998),(910,122060489285767),(911,123154966773785),(912,3449191),(913,4058752127205888040982),(914,761192458859479056),(915,4685981958661636284457),(916,119861063303365),(917,1139543212379766984),(918,7859051652060552429701),(919,819735405523927094),(920,2292184663154700393794777030926374),(922,55617007907890002828402740),(923,3481969),(924,1153054010859307215),(925,9408924972110023606472),(927,1035908187637710950),(934,684627416702812184),(935,1008886589873487968),(936,5192928284427612446227115225022516),(937,9334881253798960111668),(938,657604719426961424),(939,1139543208218533940),(947,1017926229218066568),(948,77380661434348270708318260),(949,136349911810145),(950,139103388934196),(951,116561654906933),(952,1139511871331786804),(953,9298280511165211934744),(954,116558836539476),(965,1153054010859307153),(968,124258303909940),(970,1148557009375518910),(971,4685981958109129048105),(977,959366782630936601),(978,8486331031906617188505),(984,1148557009911996468),(987,118211795386501),(989,1139547059461750812),(996,1139547059529613432),(997,15503507527),(1002,824251650810110004),(1007,1153061706769506511),(1008,711649014467035166),(1014,1148554809278128180),(1019,1148536116775346326),(1020,1117012568181407864),(1021,1121496922798080148),(1022,572023680109625406),(1023,1035946125218201747),(1024,1135044007576961048),(1027,77380587624862778054598776),(1028,131406069620886),(1029,1148557009174143198),(1030,170430141227039),(1031,9150301217023463555192),(1033,6936804515419081547828),(1034,69521167687169556727668870),(1035,72846562344937013403631668),(1037,1040455772696813703),(1038,140204713058492),(1039,123159530078233),(1040,1130504672546816052),(1041,9408979025202767323295),(1042,9371914347487110922366),(1043,950360687451996212),(1044,16711606324),(1046,1540287703248609302),(1047,227057674862647),(1048,1135030266031120540),(1049,127007083233413),(1050,968387732626989209),(1051,138555175993429),(1053,131955691208861),(1054,1080990367829262441),(1058,1148557008704381135),(1059,549710363957796167558068674705),(1060,572008833883758614),(1061,3800421132487614603289),(1064,1121519466880598112),(1065,9298280511169976664088),(1066,7822243730107432730708),(1067,1013428126947205273),(1068,16711360564),(1070,140204443902048),(1072,1139528367697281054),(1073,138552693170260),(1074,9335088446873300566118),(1075,9187325323304106098740),(1076,1148542163887808564),(1077,1148536116775346377),(1080,123155906297881),(1086,64077754457553457790771225),(1087,206716306792489),(1092,69521425950599287018160262),(1093,77075810226508334890238102),(1096,120410952949913),(1097,77380661434346623051677854),(1100,6936736970222039244852),(1101,1153061708313092311),(1102,954843394345042045),(1103,1148557009375469775),(1104,1396163716931960851),(1105,206716307038281),(1106,9372026980363044241609),(1107,1697913688528707625),(1108,1116972980930379896),(1109,136353670201372),(1110,532369834232725859626782916743),(1117,9408807866973765755030),(1133,1085480223628624008),(1147,4685981958111276752969),(1152,138555109081173),(1154,16643711061),(1157,716156463324733575),(1166,1148522920622260345),(1167,170427993604127),(1172,136349912072312),(1173,138548935098465),(1175,3383639),(1177,31133308234815862091358230),(1178,3383607),(1179,1720444883153903647),(1180,1720444884228038718),(1181,136353669906519),(1182,1153061708313116883),(1186,1148536116573626521),(1187,3383679),(1189,7822108621017824526366),(1190,69824827285535),(1191,139652204838965),(1192,1013428127551529110),(1197,136349912072317),(1198,1135039062661013700),(1200,17114833145),(1201,227054990057503),(1202,9408668240540568117398),(1203,138548666638360),(1204,139104396001476),(1206,1085494518957334694),(1207,1144031963700273247),(1212,1153061709319864508),(1213,999917328266420359),(1214,1148536115969646727),(1216,7261558255355645797758816974585919),(1217,689132662241525788),(1218,7379386762146062336052),(1220,1153060609002856636),(1221,9150274193224595308596),(1227,7933005284632488460420),(1229,59848580340445931772117127),(1231,112713432350856),(1232,105015844151461),(1233,8523395679382683246727),(1234,3800421132487614603286),(1236,1148522920622260386),(1237,140204713124024),(1239,4685981958111478079561),(1241,1153060609002537147),(1242,7674750845609181282439),(1243,3383655),(1245,136353669947512),(1247,1153061707440586911),(1248,1720444883154165815),(1251,101166009729078),(1252,16644735101),(1253,89464347903039054343880729),(1254,117112082866324),(1256,905307647808536721),(1259,314470926191642825358326612009),(1260,1121498015665127448),(1261,9187433413538822389784),(1262,138548666081304),(1264,170432825581606),(1266,69825297047590),(1267,85772108308504),(1269,423386198426705951),(1274,86871619936280),(1278,9335011881281052147736),(1279,1148550411634614491),(1280,132506655056079),(1281,628933990896997336276363714585),(1282,210560637919270),(1283,572008833883758630),(1287,1135043455338201220),(1288,227052842434582),(1295,139103389196489),(1297,139103389196452),(1298,4685981958108994789424),(1299,76774980719648479999344782),(1300,932341889620869256),(1303,116558433525784),(1304,8191210155471250104462),(1306,860283745827127432),(1307,594257162724064806676216750104),(1308,116558434115608),(1310,1153054011731607725),(1311,118210788794515),(1313,123159530176565),(1314,3514697),(1315,77380661375799826956148886),(1316,257515709381291302889053274120),(1317,1017933926738911410),(1325,99136086640987943144570948),(1327,557138005042184789482498416793),(1328,1148554806526181472),(1330,1157562001888608368),(1331,31435871731111196889522201),(1332,1148531716178305178),(1334,16980582641),(1339,138553498271797),(1341,9408924972110761820336),(1343,1396163716931960863),(1344,77078282337941328869294242),(1346,122060220833942),(1347,1144052860529279200),(1348,72846562295392469364818062),(1349,138550679355445),(1350,3837386676580274069545),(1351,7674638263315883761806),(1352,572010484828921881),(1357,1148548761762881695),(1361,6494042135699504857224),(1362,7674552683927042113669),(1363,138552693194805),(1364,16711606425),(1365,8892267488468435869832),(1366,7674534665130284777605),(1367,1148550411231821983),(1368,9408965504507206557855),(1369,138553499181212),(1371,1720444884228038750),(1372,8043748802220925706402),(1375,4685968447862754230310),(1377,118211795779732),(1378,136905372737720),(1379,9372026958370261237918),(1381,9335052418626105188514),(1384,7822131103828367581207),(1386,896317493198864519),(1388,1080990367828746281),(1391,71633024271780577488011302),(1394,1153045214095081631),(1396,569509848836932697064733999257),(1398,101165338640517),(1401,69824827088918),(1403,1035937873579024425),(1405,16913170553),(1407,8855473099851636269140),(1416,1148541614467727495),(1417,1153045214095057055),(1418,8523224525002509566087),(1419,1148557009912447198),(1420,8855256897381701705751),(1421,77380661380295180246335647),(1422,5030552625516973389041000359534712),(1423,8892344049661161619596),(1428,136349106503709),(1433,1139537157682937943),(1436,1080961229026295973),(1438,792725353370058887),(1439,954848893111279751),(1444,140203907670182),(1445,1080973869852729385),(1449,1085494517682479270),(1452,13208364209916567019561),(1453,1080995317645164735),(1455,4685936913317500477462),(1456,138548935098393),(1458,11437553330685045162015),(1460,572019281995685929),(1462,9150589481488032718968),(1463,1035913686403563617),(1466,1148557009375576286),(1467,9445881522747390484639),(1470,9298163434072474353694),(1472,515045625780947561594412564625),(1476,170427993546777),(1482,76170591758968490734878868),(1484,905324692453400711),(1485,8892262985418564313228),(1487,123155906297885),(1491,631418941572030871145016451222),(1496,8781690634858913194150),(1497,1117016416471720056),(1498,210022760964190),(1499,886432171444096440866301599782),(1500,122060219670551),(1509,170432825581590),(1515,8228216247351033626654),(1516,8228216240753963761694),(1517,17114800369),(1520,1148557009912176828),(1521,1148557009912316094),(1523,8855446076609772716231),(1535,114362699792517),(1537,116558836768798),(1538,138552693473310),(1542,8523395679379461947524),(1545,139104932995256),(1550,7933059319583089041543),(1551,936845489248256133),(1552,140202431144134),(1555,1076486768202145926),(1556,1144052860663316671),(1557,1157563659545428159),(1560,140204444491960),(1566,1013428127752511641),(1567,999917328870596761),(1569,1860043277261791305),(1570,7932928714642126086279),(1573,69521167673658758919274630),(1576,828749752879423623),(1579,101165338624135),(1581,7674638263315883761800),(1586,15839584420),(1587,6789108968389319204997),(1588,15839584452),(1589,6457112614357020278920),(1590,118211795796118),(1593,69520245219352135872135336),(1594,402924898390401051614844615763555439157284),(1596,227054990180374),(1597,1035925232349929606),(1603,136349911810073),(1606,137454457340082),(1607,16980582625),(1609,440756830163169145189180882972),(1616,1008926177124515936),(1620,9445881516150320652447),(1621,9445881505701805940886),(1622,118211594543254),(1624,1139547060267057183),(1627,1148544913740783817),(1628,117112082899092),(1631,9445881521099398504670),(1632,139104396001444),(1635,1148536116774953113),(1636,689133216293068933),(1637,707149264204210309),(1638,10604380257),(1644,10604445793),(1645,206716307120201),(1647,6789163011584847675537),(1648,981897982155882520),(1649,9445881514501254660255),(1652,1697904892972556313),(1657,1153045213557809297),(1658,1148544913002610895),(1663,17114800353),(1666,16712081633),(1667,136892821962776),(1668,210015244632119),(1669,77380661420845722727334094),(1671,1400681610680434729),(1672,8191322758109539254407),(1673,3800421130838347161622),(1674,1153061706366836926),(1678,1945624865596563518),(1679,13577312605488242302993),(1684,116010960257179),(1685,999917325045104775),(1690,1040455773166313607),(1692,139104396042404),(1694,1139543211977023664),(1696,9150598490336890331256),(1697,6862963503626974257287),(1700,13577312604388730732585),(1704,8892344050210917433480),(1705,1441214007326769193),(1707,101165338615944),(1710,89464975227449398050234376),(1716,936859236700463249),(1719,1697926885419704361),(1721,1540287703248461831),(1722,140754199961753),(1723,1860056472676524094),(1726,4686017987458655248425),(1728,1035941177416278183),(1731,631425591512845717163984273598),(1744,1387137825308483604),(1745,59847953106111429574983815),(1746,140203907670214),(1748,139104395755684),(1749,1013396785898700828),(1750,1035923583082487951),(1759,981897982156128310),(1760,111225861386504545709457449),(1764,101165338624023),(1767,1148522919883980959),(1779,860288145685758111),(1781,981897982155915292),(1786,999886538518151231),(1790,8264965591174996852832),(1793,9150409306713055330424),(1797,76171181955672715442585733),(1798,42372976196676532995588376372647837832),(1801,1121528813467394217),(1808,138553498271829),(1812,8818584112558756847766),(1816,1117016412847571064),(1817,132504910110884),(1819,139648178307169),(1820,9408956494009484279928),(1822,9187559513781452013664),(1825,83021651435551),(1827,631424986754742959875395149974),(1834,74962293160180313788874872),(1838,123155772080153),(1842,1153061709319626942),(1860,9372026980363782176934),(1867,38387195238940657974698025),(1870,1121496923200757896),(1871,1121496923200757908),(1879,136349106503777),(1886,139648446742553),(1887,139648446742625),(1888,126458870415385),(1890,109961632350233),(1894,126454307012705),(1895,109961632555080),(1899,1139534412997115929),(1901,100066027905078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601695 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac06280a70c2d 0xa6c3bb872519be 0x17d43ab8307119e 0x218408b84910992) (w 0xebc406882d19d2 0x841eb80350dfa 0x1741448741125e 0x1842ff874b0d9e)) (q (w 0x9e0018027007a 0xf201ac12116bd 0x1cc454405d9a6a 0x1e6a030c03d00fe) (w 0x8424840738be6 0x1e6203fc49712ce 0xe9c35240b98056 0x32e42668ce1195a))) (q (q (w 0x10a423e878d1586 0x27f20a8c07f0f3a 0x52c23e8cb9195a 0x54603f879d02a2) (w 0x43c26a81fb0f3d 0x17d401c415182a2 0x706380803c82fb 0x1424175893d0951)) (q (w 0x2d6a0f9c6591862 0x30c40f982eb1012 0x14ac06241f38076 0xbd42568053009a) (w 0x3414302814b158e 0x88617f82b315aa 0x2392111c5f1087d 0x21d214dc8d50006)))) (q (q (q (w 0x17dc10742db8be6 0x1ddc001877885d7 0x23645b488de8007 0x6f43ce432b8076) (w 0x235a19ac5fd0012 0xd2a19ac335191e 0x91c0e5825d09ca 0x39945f1849f047a)) (q (w 0x72e328803b055a 0xcd411ec34911c1 0x8d401e42ad89aa 0x78e0f1803c8697) (w 0xb4a1bcc5ed05a1 0x1e021c9c0f5056e 0x4ec45443b98ce6 0xde425543bd8262))) (q (q (w 0x13e09d8161009e 0xec21bcc5f700c9 0x2469580090a3a 0xf562848d2a8793) (w 0x241ea83c911dd 0x192462d86fe8793 0xb424443d59556 0xfca1f3cc5702ca)) (q (w 0x1dc01e43eb8ba2 0xfb60fb8a4880ef 0x4c601d81310ffd 0x21ca1f9c9af10f5) (w 0x8cc01e43fd80aa 0x137c26680128467 0x10a60ee86b68833 0x10b628d85151941))))) (q (q (q (q (w 0x231c26f80fb12f6 0x10c638a85f50be6 0x108a224c03b11b1 0xacc02382f103fe) (w 0x1f405e444d85f6 0x4bc13e87e1012a 0x113457482f10272 0x108c48e84a508bb)) (q (w 0xbf422182b30686 0x1d9417e82b305a2 0x1172234c1010886 0x11e413484231352) (w 0x40423487f110ce 0x110c17e870d0eca 0x45431582b305b2 0x2540168c6a88bb))) (q (q (w 0x109c23c874d0dfe 0xe5417886e3027e 0xdcc15982ff0b82 0x17cc270879a88d3) (w 0xdcc066830919c2 0x16ec150447f8f52 0x147c1504481850e 0xb5401680be8937)) (q (w 0x8ac33681851a2a 0x126c051818f0542 0x17cc04a879b0042 0x4fc3ce86e30e9a) (w 0x1ea423f8149028a 0x1d840fd837308d2 0x6ac0df845d19b2 0x4541598525036e)))) (q (q (q (w 0xa862f887a8831f 0x1e7c21786c50fda 0x11b404e445d831e 0x11a6231826a813b) (w 0x1e6c2f987ed0f51 0x1e240ce878709ae 0x11760c7879f08ba 0xd0c04d83b70c29)) (q (w 0x135c3cd42418482 0x77411a43b78be6 0x8d604482fd0546 0x67423fc6bf0fc1) (w 0x8d4252812f0faa 0x117408a82fd0886 0x78421388aa8967 0x2dc6a842438486))) (q (q (w 0x12243a784090552 0x19fc12140b78112 0x4bc25980b7020a 0x8d44d484a505e2) (w 0x110c0c781150566 0x2de22e87d505fa 0x3834177844d1155 0x20c44c815b084e)) (q (w 0xacc08281e10cfe 0x69c3f0423585fa 0x3d41bb42438eaa 0x110c11a8243025e) (w 0x6743b242358faa 0x45405b82350366 0x1b5a05bc45d0886 0xbf411ac6bb0f4a)))))) (q (q (q (q (q (w 0x4bc33987e08487 0x6743b282430272 0x117417e84430366 0x4bc23f42ef816e) (w 0x90e22182430272 0x21521dcc3b91151 0x4bc09c801909ae 0x19cc2908776884f)) (q (w 0xbf44c18165084e 0xbf43f683b90be6 0x90c0d3812f0272 0x11fe22e80b705de) (w 0x2ba41788aa318e5 0x254120807d1352 0x1f143bd874f0202 0xacc09c812f08fe))) (q (q (w 0x69c17e8443022a 0x117405b82ef0486 0xbf405b8235031e 0x2ac6d640b788ba) (w 0x14441b9819b0d9a 0xb6410587af1926 0x6bc0d1862b0566 0x202c125418f816e)) (q (w 0x143404e832e846b 0xe543f882350a06 0x31ec1b8827d04fe 0x2761598ba7042a) (w 0x135c11ac5f30fc9 0xbfc121c7f10483 0x2e9c2d3809d05ea 0x2dc0d182b3031e)))) (q (q (q (w 0x97c1d4853e813b 0xc406180751342 0x4c0c584630152 0x132c26d84d702f2) (w 0x26c1a18007001e 0x2e9c3eb89a906d6 0xe5412140318566 0x2e9c2d3809d0062)) (q (w 0x63c05b81a30566 0x100407c87e08063 0xbd42528703040a 0xbec36689650d3a) (w 0x68c159818f0062 0x13844634031816e 0xc244778ca10be6 0x1fa41b980cd072a))) (q (q (w 0x6e401887c50ef6 0x2dc0d781a3037a 0xacc176860e8063 0x9e46c340759bfa) (w 0xbc417f84810c92 0x71204ec3730566 0x126c04e86ff0846 0x23bc38a85f3118e)) (q (w 0xacc03a82f105fe 0x37f408583731032 0x1f143bd87e90292 0x7fc21486fe80eb) (w 0xbec226804705e2 0x2c72023c3730566 0x192404985f305fe 0x135c1ea83cf036a))))) (q (q (q (q (w 0x68423b8ce3048a 0xacc3aa84890cb6 0xa4a023c04706e6 0x614534409d8216) (w 0x276005809d0846 0x2a63c085f30eed 0x11c159809d0c71 0xc403a8145027e)) (q (w 0x6e40de81a3035e 0x300a023c0b7029e 0x1d40238dab09ae 0x6f40d181af0062) (w 0x1f3a023c0b70372 0x10bc3e887ed0be2 0xc403a80470f5e 0x6e40de81a3035e))) (q (q (w 0x17c43624031816e 0x1d601c8030808f 0x2760d7819d0f11 0x27604e82610f0d) (w 0x1fa405bc1a30f3d 0x6dc00c417999b2 0x6ac3d741858e9e 0x39743cf418f836e)) (q (w 0x40413441a183f6 0x6743f041b585fa 0x71608280f50032 0x1f840d9807d0ec9) (w 0x1f43b142438f5e 0x90c0ce81a70032 0x57c62b8165025e 0x42437a81c48033)))) (q (q (q (w 0x6617e82b30032 0xacc0e2c04d05e9 0x90e17e8019026a 0x9162f987c91201) (w 0x26142ff83af0dd1 0x23144c588c90d0a 0x368c4cd81f1048a 0x22ac0d980a9014e)) (q (w 0x90c0ad8e9d0212 0x2c545cc8a5f079a 0x45417e82b30dde 0x90e00c8135029e) (w 0x103422b85f30ff1 0x185c20284890812 0x53c08a810501ea 0x6409a824306ee))) (q (q (w 0x40409a83768033 0xbf424342438032 0x92e0da8018848b 0x97e3f881a70771) (w 0xacc22b84b90911 0x17cc213426185fa 0x2a40d3823484fb 0x97c13e807d0a42)) (q (w 0x92c09c812f04c2 0x90c00c817b05fa 0xbf400c810102ca 0x1d3c0d587e08033) (w 0x92e666853c8487 0x4e409782430ce6 0x90e00c82fd026a 0x9641bc425f86ee))))))) (q (q (q (q (q (q (w 0x17cc4774259918e 0x616628818484c3 0x6cc3bd825f01ea 0xbf43f481b50f8a) (w 0x6d635f82430032 0x3d40c781850045 0x1afc00c82fd0202 0xbf412181b5090e)) (q (w 0x1aac3e2402380ea 0x90c011819d0356 0x8e03a82fd0032 0x8c0c683b702f1) (w 0x138c11a41858346 0x6160c285f10fe6 0x62a0c6c07f0f39 0x62e04a842b0d96))) (q (q (w 0x135c2f983ff0445 0x90e3068de6836b 0x52434e825f882a 0x1dea0c2c185036a) (w 0x1e7a0dac761037a 0x11ba13ec1b9037e 0x22b436282a70cd6 0x17f4159874d0be2)) (q (w 0x9fc0de86d884ff 0x379c2dc84010136 0x160434e8415096e 0x5e403a82b30292) (w 0x8c0c2827d036a 0x6340de804884ff 0x6160c2802304fe 0x1d3c21089a11679)))) (q (q (q (w 0x42c07c84230136 0xbd425b8de706d2 0x20644778395090e 0x90c1ca427f8566) (w 0x9fc0de81150f52 0x6d40bc818500ea 0xbc213fc02304fa 0x379c211802d18d6)) (q (w 0x11e416882d3012a 0x454371874d005b 0xb2149c17b0566 0x6f440c8dfd0216) (w 0x9fc0a2813f0526 0xacc0bc827d036a 0x2c7c234402d8046 0x9fe0558095183e))) (q (q (w 0x9fc7018ac50911 0xbc409f814504e6 0x62a13fc2b306de 0x30a4639418b8216) (w 0xec70985ef0c5a 0xe2c2028409071a 0x62c701840d0912 0x52415985b90846)) (q (w 0x20aa0c5c13f028a 0x9fc0c580b5158a 0x1e340d187d68317 0x68c30387f084ff) (w 0x2bcc3ce4293830a 0x1eb416886e30296 0x45c0bd82930f12 0x62c13f84230566))))) (q (q (q (q (w 0x8c03a8185005a 0xb40c5829284ff 0x1e9a149c18500ea 0xb441938797158a) (w 0x1e840bd82b30dc6 0xbb601e83610076 0x1e9c41e859b13ad 0x1eb4223847708e6)) (q (w 0x312177c03d0f42 0x1e7427e82ef04ea 0x14402585c104fe 0x37c01d82ed0296) (w 0xa4c3c487ad06c2 0x8c0c2802d0316 0x62c06f81f500ea 0xb40c2802300ea))) (q (q (w 0x1b8c27d874c8097 0x69c3c48145027e 0x5ec01182b30ec2 0x183c3aa40518096) (w 0x6e42d38145027e 0x12e159804b00a2 0x1e041ca869d0485 0x12c0c281b90b4e)) (q (w 0x69c121878880a3 0x4543d48761072a 0x12c0c2802300a2 0x35dc353821c80a3) (w 0x2b143d38561052e 0x814210803d03a2 0xd4c37181f10846 0x121c3d082f5096e)))) (q (q (q (w 0x1ea43d6803b072a 0x8c03a82b3022a 0x12c016818502f6 0xa2c2cd83c6827f) (w 0x1fd43f587ef0fce 0x379c110883d0fc6 0x31404d844708e6 0x81401e8b39017a)) (q (w 0x1d4244804d00a6 0x108407c810b0076 0xbd425b8ac50846 0xacc1ca84870d3a) (w 0x144025802d00ea 0x97a016c13f0346 0x68c01687f11056 0xb60c2804b027e))) (q (q (w 0x27c06189a10835 0xc740ca850f1bd6 0x446f38145001e 0x292007c0a706d2) (w 0xacc0078407038a 0x3e0538145000e 0x1efc66d8d770e81 0x12e23b84730f9a)) (q (w 0x3c12d82670185 0x1f4c3e380a70096 0xd4c0d081af0416 0x2c5403a80111bce) (w 0xb404e81450566 0x2cfc23c400f8046 0xacc007818d0502 0x2740088de70342)))))) (q (q (q (q (q (w 0x1e5a007c023005a 0x1e1c3d087a70672 0xc9c13b404b8f5a 0x1f4c3e387cd0f2e) (w 0x198c014804b035e 0x8143028351007a 0x379c007892905ea 0x440d0807506a6)) (q (w 0x2740a282b3162a 0x51420a8023005a 0x3e011802d013a 0x12e3e180210ce1) (w 0x1f4402581490829 0x8c016809d0be2 0xa04338404d835e 0x12c2de847a80a3))) (q (q (w 0x6bc02680510ce2 0xb40d0809d0566 0x106a007c00f0046 0x17c4362848303d2) (w 0x52425b84151bce 0x2740078115031a 0x24a2007c023005a 0x8c016800f0c0e)) (q (w 0x3c17f895a801f 0x144025402d8046 0x6bc0d0802d0fa2 0x8c00782ff1252) (w 0x6341408072805b 0xbfc494802d0342 0xa82016c023001e 0x12e011800f05fe)))) (q (q (q (w 0x12c362815100e5 0x3c17f80230f52 0x13626e802c8097 0x12a2028c2cd1055) (w 0x254426d82c507c6 0x24a029c50b098a 0x31c5cd80a70c72 0x26c23b82a701ca)) (q (w 0x1604029850b108e 0x135c02880a90292 0x3c17d82ff0046 0x14602581b9005a) (w 0x26c1538b9b1765 0x28c411d40539bce 0x1a6c37080ad1c06 0x14c23b84db1766))) (q (q (w 0x135c11140538f02 0x12c0dc8053009a 0x14400782ff005a 0x1441bd882a80a3) (w 0x146026800f05fe 0x19940168cf304d5 0xbfc026805100ea 0xdc3c04051801e)) (q (w 0x3c17f804d00a2 0x239a01bc04b0372 0x136476859b0072 0x17c445b843111e1) (w 0x2b46fa405199b6 0x13941128631085a 0x1e447787150292 0x6e40da802d009a))))) (q (q (q (q (w 0x1443a089470046 0x23bc03a88f311da 0x12c0de803705fe 0x2ed4143404d801e) (w 0xb5419e84230532 0x14d44e581d103e2 0x1d2c3a086b1128e 0x43c01588b710fe)) (q (w 0x206417d803d0566 0xb436c82ff11de 0x23cc01181b9036a 0xbfc01b88ef00ea) (w 0x13402581bd001e 0x1441be87fc80a3 0xdc477807511e6 0x12c0de800f05fe))) (q (q (w 0x2e6c2728ca080a3 0x1344423809b054e 0x206417f88ef0e2a 0xb402884ed00f2) (w 0x23bc01181b9036a 0x6f400782ff006e 0x72016c04d0096 0xdc477802d0072)) (q (w 0xbfc17d804b037a 0x68c120401d801e 0x5e404e80df0096 0x8c00782ff003a) (w 0x762388158801f 0x972011c5f31165 0x220a016c5130a32 0x13446df40378be6)))) (q (q (q (w 0x138c378404b89ca 0x73c6828a0e809b 0x1d3a028c3870912 0xe1c08a8051037a) (w 0xe344b4848880a3 0x44a029c70f00a2 0x22ea03ac49509c6 0x11c40764093826e)) (q (w 0x2962de8450813f 0xe02054c659047d 0x1bf443240bd8a36 0x37e13e81b4818f) (w 0x1482072c03b0ffd 0x14642a840ed82ae 0x42e01d8d0a81f3 0x171a077c02b01dd))) (q (q (w 0xaf41364113860a 0x5162b0828c827f 0xd920a8c6550ed1 0x540cc415984de) (w 0x963d88024830b 0x8aa0c5c5650351 0x2d4131418d8016 0x38e31380e28333)) (q (w 0x222a000c1d70001 0x6d615982d9138e 0x18240e2c30d0079 0x75e151803c839f) (w 0xf20f4c2a50079 0xc0c01e41dd83ba 0x886154803c83eb 0xf2111c29f0079)))))))) (q (q (q (q (q (q (q (w 0x22401e422b853a 0x236046803c8113 0xf2047c08f0079 0x1ec01e40838106) (w 0x7860f0803c80f7 0xf211dc3010079 0x7fc01e423f85f6 0x806100803c83ff)) (q (w 0xf2101c2030079 0x81c01e42098412 0x77e0ef803c840f 0xf20f2c1e50079) (w 0xc1c01e4205840a 0x6ee0dd803c8483 0xf2117c22f0079 0x8c401e422d845a))) (q (q (w 0x84e10c8212807b 0x852108c2190421 0x8640f742158432 0x24610c809083df) (w 0x14a10cc2190a91 0x78c29d42318be2 0x97e2fb80528487 0x90c131c5f900a5)) (q (w 0x181a133c051071a 0x97c37d8ac30596 0x14ec132826703de 0xe3411888a90a6e) (w 0x9940f7426780a2 0x181a0f7c5370a76 0x53c08a4265838a 0x14c2fc81e284d7)))) (q (q (q (w 0x1422383d484db 0x9ec108426f8112 0x9d6133871a8423 0x227213bc1c51589) (w 0xe2c202827d8af6 0x454206861900a2 0x8c44548277029e 0xc2a13bc0530912)) (q (w 0x22a41c6805103de 0x9f20f7c2770462 0x12240f786090cc6 0xe2c029861900a2) (w 0x22a408a840d080a 0x154a08ac14f0462 0x12242d483410712 0x1e2a0f7c711071a))) (q (q (w 0xfe41f78091030e 0x14456284710376 0x198c01d8263022a 0x2a4438840518912) (w 0x4543a6848917b6 0x212c0dd86088123 0x1d3c33180510df2 0x4543a684890122)) (q (w 0x125c01d873f04c6 0x1cbc17f860280a3 0x9b2048c26300a2 0xbc41238421042a) (w 0x17bc615857d04a2 0x195c0e6838b081a 0x1cbc15982ff0122 0x122412f86fb00a2))))) (q (q (q (q (w 0xec0298619071a 0x181a028c2631152 0x14413a40918376 0x14e02985f100a3) (w 0x61e24b80270e29 0x7360f482230499 0x382a0f4c5fb11a1 0xc8a10ac1e5073e)) (q (w 0x142c3f242318a0e 0xe8429f4247918a 0x6e43c042518b12 0x58c09c805284bf) (w 0x1a2402941399aae 0x1dc029426d8272 0xccc46041398272 0x9de079805284eb))) (q (q (w 0x9da13ec08902c5 0x4f40b1815f188a 0x2ffc029427795da 0x14c41c184371036) (w 0x14a13fc3bf0b4a 0x1812099c133025a 0x12ac6c082f70c86 0xec09e8c3f060a)) (q (w 0x247c34b80ca8503 0x1b54065428786b6 0xb843f4893506b6 0x191a065c117026e) (w 0x147409b810b1012 0x126424280508217 0xa1c3f4894512fa 0x23b447881f70196)))) (q (q (q (w 0x2aa45ed865110f2 0xec473860110b2 0x4341f040cb91de 0x61aa8000821b) (w 0x7dc1ad8d0f14fd 0x7e4000812a8517 0x24d435682dd1142 0x60fb86bd0d82)) (q (w 0x2e7a0fcc47d04e1 0xcea138c7c5198e 0x8242ac428d936e 0x312c63642098786) (w 0x14c40f287068527 0x5b61e0816c83cb 0x100c65c84b107a1 0xd9c08d86808533))) (q (q (w 0x13b40f88bb68237 0x26dc4a38ab7055e 0xe6446d429d8b36 0xa8e384827e853f) (w 0x73a152c3a708cd 0x78416b42a78cba 0x2da40dd42a9820a 0x11f414942af8c0e)) (q (w 0xadc0f182d28527 0x5bc46342cd8482 0xd2c10b823285bb 0xbdc0ff824c842f) (w 0xae644589a90572 0x5a40b58d4300a1 0xb72028c1970336 0x390c3f4416b80aa)))))) (q (q (q (q (q (w 0x206408485d9048a 0x125c12c885d11e6 0x42424e815e84b3 0x96443c816f118e) (w 0x5ac45b82650616 0x92212cc03b11ce 0xec47383af0ace 0x74c1488c748493)) (q (w 0x17e412c41d3849e 0x172c22785728523 0x4662cd85670232 0x166c4db89811aed) (w 0x1ccc0e9811885bb 0x1fa409a82dd0d4e 0x23dc2c184fd09f2 0x35d432e88ed052e))) (q (q (w 0x21e4182829111e2 0x217447982590492 0x5ac45b8567075e 0x225401d88e704ca) (w 0x119411341199032 0x125c02441358a62 0xca2024c11911de 0x163418a8483082e)) (q (w 0x16a4104416b8c16 0x16bc3ef85de83a7 0x89e015834c8413 0x2d62124c20312d9) (w 0x99a12cc741136e 0x13240068013002e 0x2ee05d829189b2 0x205a16ec9891981)))) (q (q (q (w 0x14fa170c5870072 0x2c4444442ed83c6 0x28f454042ef8a12 0x14a17ac5a914f6) (w 0x3600b8013001a 0x143c006401789a6 0x77c29c42f7898e 0x20c13141df8b26)) (q (w 0x77420d426380ee 0x1aec0da848305f7 0x9a20dac241027a 0x4e207ac12f01ea) (w 0x4be15982410972 0x156a09cc1e105a5 0x52e11f82050296 0x78611f834505f5))) (q (q (w 0xb9c16880cf00a5 0xbc40ff8483040a 0xacc0f082b9123a 0x19b416d85f5047e) (w 0x235a067c0b50bfa 0x123c0e041ff8092 0xdcc0a481928383 0x2d40e041938a3a)) (q (w 0x17d457d81c1847e 0x5c2067c0cf05b6 0x114c305835306fa 0x7760ee8734840b) (w 0x185c6e781d70161 0x2240ad8e470202 0x234c30581bf0eee 0x1f02044c241016a))))) (q (q (q (q (w 0x6dc5238cab03ba 0x4dc04486190cda 0x2d431585fd17ae 0x17cc0d587e50482) (w 0x6fc00240898bea 0x233c2298089118a 0x29142f988b31192 0x17fc3a08749125e)) (q (w 0x1b640a780cf075a 0x2260de879a800b 0x129a002c0050be6 0x19342f283fb184e) (w 0x1436c40b18c96 0x224c19f881c800b 0x165c0b5800d0a26 0x9ac2cf81b50ca6))) (q (q (w 0x12e02587b8819f 0x3d611d80f5025d 0x32097c3850019 0x320dac6c9019a) (w 0x373c04341dd82d6 0xbb402c85e306ae 0x33a02cc51d0486 0x21e57d80050bea)) (q (w 0x6dc3bb826f0f81 0x258c52287e5037e 0x17fc3a08749125e 0x20442fa80f510ea) (w 0x21c462814f0ac6 0x17cc45988c9000a 0x1636c85f30112 0x3fa043c04300c9)))) (q (q (q (w 0xa2431480c3183e 0x10dc1bf84830416 0x13741a986a10506 0x182c21c86b509fe) (w 0xac2067c0b50caa 0x20c13340ff8482 0x9040808d2b02ca 0x17d42f880868417)) (q (w 0x33c57d4267800a 0x1e6c2ff874b0db6 0x17cc2fa83ad04ce 0x82c18b40cf800a) (w 0x21e2848097010e 0x17c404bc70511a5 0x17d406780870f36 0x21d2043c5f3000a))) (q (q (w 0x231432a80270382 0x22cc04385f515f6 0xa42043c0050be6 0x21c57d80cf913e) (w 0x17d407a4087800a 0x9c43141c190ea 0x31e20e0c1c1118a 0x21d457d842f15a2)) (q (w 0x1e6c4518ce90e82 0x21c46283af0382 0x142f988b31192 0x21e0f8822e800b) (w 0xc3c09b85270019 0x1394268800c8383 0xc24006420b8b3e 0x144c12e40cd819a))))))) (q (q (q (q (q (q (w 0x31411586fe845f 0x2344da80a70136 0x2c00880528457 0x80410b400b802a) (w 0x23c12087350466 0x56111834a8023 0x2bea111c1b70f81 0x3d4008426781de)) (q (w 0x20442fa800503c6 0x17cc46380890be6 0x23c12082f28023 0x61410a848884d7) (w 0xffc1158511014a 0x1ddc3f28473011a 0x5ec40881b90346 0x14008826b0f36))) (q (q (w 0x231a008c5f30bea 0x17cc00887c1036e 0x27c2648afa811b 0x8cc10b805b07ee) (w 0x17d4120808f03c6 0xfac0b1405b800a 0x3d402d808c814b 0x6bc3e0405b8bea)) (q (w 0x16c0d7879a811b 0x462f980110f82 0x17cc008881104cd 0x1eaa002c0050bea) (w 0x1e7a008c7f3034a 0x195405d405b83fe 0x3e44cf825c8177 0x3d61df808f1842)))) (q (q (q (w 0xbd4349846b0019 0x196c2848cbf0bc6 0x4b413140f993fe 0x188c16b41a582ca) (w 0x14c40f185390c6e 0x5ac44d800c8373 0x1d4210ac59f0ca6 0x1a4c31b8a23045e)) (q (w 0x6e629881e30372 0xbc2115c2b5059d 0x8fc10381e1123a 0x2bc0f741e18566) (w 0x20cc1248cb7049a 0x14c418981e301b2 0x772057c1d30c56 0x26fa0e9c65b113e))) (q (q (w 0x22cc3f284c9013e 0x12013c027101a 0x6e201cc5f50072 0x1407a85f50482) (w 0x231c0448afb0072 0x260c11440398be6 0x1b43cd40f58482 0x6dc0df877701ea)) (q (w 0x1d2c3a086cf125e 0x231c46788b319b6 0x163c126406d918a 0x145c24f8ab10c46) (w 0x14e43b6825d1b9e 0x14c40f18a1f196e 0x21d4305800b00da 0x1f9400285f503c2))))) (q (q (q (q (w 0x17cc46380390356 0x6743f2403995f6 0x14422831880db 0x2bec2f98039119e) (w 0x3d610a8afa8073 0x2bec002872b0071 0x1f941c88afa8373 0x2bc0dc41dd92c6)) (q (w 0x2c00285f50072 0x12b41d5828c800b 0x391a057c1170073 0x7220dccd5306a6) (w 0x7261e280930bda 0x93410e81d10679 0x320f0c1f104f6 0x134427286ff0392))) (q (q (w 0x76c39141c98202 0x17fc3a586cf05c6 0x2ec411241db83ee 0x876434824c840f) (w 0x18da0f3c34303cd 0xecc409422f8a5a 0x99e15a8a4a8493 0x2be2b280af03b5)) (q (w 0x21d40edc5f5001d 0x2024148426f8be6 0x514060427b89fe 0x72412788c903ee) (w 0x8141ba8dcf1aa6 0x139445980cd08a6 0x4dc0db87c10592 0x6fc3f28bd70eee)))) (q (q (q (w 0x1b6c36787370356 0x18ac2ff874b0e8e 0x9bc2b588cb0016 0x17d44698005119e) (w 0x231c04485f3118e 0x179c0f340c18be6 0x17c406040cd8c8e 0x7dc56f89788183)) (q (w 0x166414188c90906 0x13fc35a80bb052e 0x15ac00588d30caa 0x1413785f3119e) (w 0x3062f885f50182 0x1bca0a2caed04d9 0x310c3488d490826 0x7c346867508a6))) (q (q (w 0x35cc0958d5d1142 0x1ac4367829703ee 0x29143a0892f0e96 0x17fc3a387370e92) (w 0x644665401f8ad6 0x147c0c280a3022a 0x114c485804d02e2 0x6ac3f287770016)) (q (w 0x6dc3e08983052e 0x182c2b585ff037e 0x233c46385f511a6 0x132051c5f3000a) (w 0x232405188b307b2 0x6dc3f287c1003e 0x1ddc0ed88750356 0x223446588d3037e)))))) (q (q (q (q (q (w 0x3040a788c7118a 0x17c400285f3119e 0x7e2f988c70112 0x6600f85f50031) (w 0x231400c802710e9 0x1d2c36786550182 0x233c2b5801f0bfe 0x23200cc0050be6)) (q (w 0x234c00c879b09ba 0x662f885f3003e 0x7e5a486df0421 0x207410a85b10905) (w 0x1f940ce87c0804f 0x2bec3298b770416 0x1362f988750032 0x234c32985f502d5))) (q (q (w 0x17c42f980190016 0x13428c8513001a 0x2dd42cc8258809b 0x142ff801915f6) (w 0x2f5c1ad88a68113 0x17cc31585ff0112 0x17cc464804d000a 0x2261b98774809b)) (q (w 0x17cc43a85f50061 0xc540b9800c8063 0x373c58d82b5064a 0x17d42ca86c30906) (w 0x2c30586531952 0xc44b187e50032 0x13446285ff0e82 0x1f409740318be6)))) (q (q (q (w 0xc457d408d831a 0x2c2fa80ee8063 0x310c4598afb0032 0x17fc3a0803109da) (w 0x17cc464804d118a 0x2bec04487948063 0x21d400c8031118e 0x3d4462404d8be6)) (q (w 0xc42d485f30016 0x17d40ee85f50032 0x6400585ff0e82 0xc602680310be6) (w 0x2bec0e985030b09 0xc400c800b0bea 0x1b92026c5f310ea 0x231453f87e51636))) (q (q (w 0x7dc2fa8595019e 0x6432d80050016 0x17cc469874b0d9e 0x27fc2fa81d28113) (w 0x2c46980891192 0x17fc00c80310be6 0x2322018c5f1009a 0x14018856502fa)) (q (w 0x1e5457d404d8be6 0x232400c804d003e 0x17cc00280310aca 0x18940278528800b) (w 0x17d412080318212 0x13600285fd0cda 0x107412e82c7008d 0x53c23e85f508ce))))) (q (q (q (q (w 0x1360268005074a 0x2d426f802d1595 0x1402a804c809f 0x2260a38d10809b) (w 0x14051c4e30341 0x1342fe866d0183 0x3be0de8798819f 0x3d602681290009)) (q (w 0x10dc6e781d7151d 0x342c3258647015a 0x3d44b34129816a 0x1e207ac1bd009a) (w 0x68406f81290c16 0x1e7c5c487e90a3a 0x1d2c36780f510f2 0x33c1d6804d0bfe))) (q (q (w 0x122403d83f0809b 0x14cc41d8831132e 0x9741cb80b50c7e 0x1ee336844b0bea) (w 0x17f4026886b009e 0x8ec60e404d800a 0x64c0bc8005102a 0x1ea026c04d019e)) (q (w 0x134027886b0bfa 0x1334006404d800a 0x1ee26f859f009f 0x1342fa8005008e) (w 0x33e03d8004816b 0x162c30d8581069d 0x119454d85db00a6 0xe9400685af0112)))) (q (q (q (w 0xe3c03387830442 0x78c02c83a704a2 0x1b3c5228b890fe6 0x23042ff874b0e92) (w 0x1423e8227110a 0x2d402680cf0bea 0x33c03c40598be2 0x11a02cc04d00b2)) (q (w 0x128421e880b0bea 0x1423e804d05de 0x135c2f88b6080cf 0xbbc250843d1016) (w 0x19c002847d009a 0x1415e804c80cf 0x33d411c404d80ce 0x1740f7406788fa))) (q (q (w 0x1ca43088c8d056e 0x78c29886930a76 0x18ac02685f503ca 0x162026c00508fa) (w 0x14026802b0016 0xc4c101821c80b3 0x17d40058b490a62 0x14026847d00b2)) (q (w 0x9a433d84ae80b3 0x4e202ec00b08fa 0x1740a180530222 0x17d4159823f0296) (w 0x82202cc00500b2 0x16bc3238613039a 0x196c15e847d05de 0x2c07c405d8016))))))))) (q (q (q (q (q (q (q (q (w 0x14026805900ba 0x220405788f8809b 0x119c1d5838f14b6 0x1d042b780050942) (w 0x13443f8749148a 0x17d4362860b0182 0x19c3624059837a 0x1640de80050bea)) (q (w 0x1ec0de86c480b3 0x1662fa800500b2 0x3bc66384e3031d 0x3c00280591182) (w 0x53407d40598bea 0x17d4002847d00b2 0x138c13840598be2 0x1e402c80050146))) (q (q (w 0x1354023405980b2 0xeac561838f038e 0x11f42508b110cf6 0x1402680590bea) (w 0x135415e831f0016 0x452023c00500b2 0x137c006404d820e 0x1402385190a26)) (q (w 0x23c4032801080b3 0x11c28e850900b2 0x32e2008c5f10bea 0x32023c47d0212) (w 0x5243c4405988ca 0x19e2298dc080bb 0x14202ec13d00b9 0x2c04a809b1b9e)))) (q (q (q (w 0x1e842af879880a3 0x1ee5ed802c80f3 0x9da04dc51b0b85 0x84a057c13d060a) (w 0x299430040b584e6 0x137447340c18b8a 0x197c04d8178819f 0x2da405788788137)) (q (w 0x118c236800c815f 0x3be0fb828681bf 0x2fa07acb69041d 0x1fe207cc15502ee) (w 0x41e65684a90982 0x45627084cf0019 0x932094c2c50019 0x2c241412f8016))) (q (q (w 0x50e00584088273 0x30320a5c00b1571 0x2c324414d8016 0x5c6005873482d7) (w 0x920a8c00b02a1 0x2c2df40258016 0x5e6005854a82ef 0x139a0bec00b1b9d)) (q (w 0x2c15541858016 0x576005815c831b 0x38a0c7c00b08b5 0x2c4cb40e38016) (w 0x64e00583d48323 0x782086c00b0219 0x2c01341c98016 0x9e26a81e88017))))) (q (q (q (q (w 0x73623e8cad0471 0x245a0e9c29d0e65 0x9e37585f9004e 0x74e2cd81d30b95) (w 0x2542198da31151 0x67c0b48a35018a 0x2b436e8195144e 0x98a04ac1370a36)) (q (w 0x3160b1815f01e6 0x9c46884e30d65 0x12140ae40278bf6 0x319c45440f38c3a) (w 0x164c0be415d8166 0x5a62fc88fc82c7 0x138c51741d78076 0x76e0de81b70f0e))) (q (q (w 0x1d320eec1bd13ba 0x504389810d0f6e 0x14940d08cd90a3a 0x2f605e8142821b) (w 0xa620d0c65103f1 0x7320f0c00d09c2 0x34743678bcb022e 0x21e447388f306ba)) (q (w 0xec30381f5191e 0x7960d08c8f11da 0x7740f28c8f1485 0xb9401341e5804e) (w 0x7740f282e483d3 0x52443841e5804e 0x180404d80748293 0x2a140728293000e)))) (q (q (q (w 0x23cc5b488790292 0x11f401d88e711da 0x141c00b407589aa 0x77403a82e4802f) (w 0xb9203ac1e5004e 0x77403a879f09aa 0x17ec4644075804e 0x1c12072c03b0137)) (q (w 0x77403a8a430bf6 0x28bc01381dd05ca 0x684521407580ea 0x9c0ee807503d2) (w 0x18140f982188293 0xec28486590162 0x9c0f280750292 0x4f43fb828080eb))) (q (q (w 0x2aa443a40b188fa 0x1d413280268293 0x50c09d8cac83bb 0xec2718ecc8287) (w 0x7a601d816903cb 0x2a140e685f916f9 0x2da40d587f5026e 0x1b4c54241cd83d2)) (q (w 0x1f743998137128e 0x221c43d81ab00ce 0x2b640e68aa90076 0x2da44a740678076) (w 0x7a603380e5039b 0x7a40f7c5fb0291 0xd4c0a2406780ce 0xc1414e86d51aa6)))))) (q (q (q (q (q (w 0x1f1443c8331027a 0x239c47980af16d2 0xec56c813100ce 0x2b94589862e80cf) (w 0x135406a40af90ae 0x26e01d809b028b 0x30f401480ef0fe9 0x253c5b4847d09aa)) (q (w 0x1d40ee809b16d2 0x5140f74029804e 0x1d40ee80670052 0x138c3764029804e) (w 0x17e448981b70f9a 0x1354376406791da 0xa4033802701aa 0x13a408e8be08053))) (q (q (w 0x92a033c6510076 0x2c5c24486a1154a 0x89403d87df066e 0x42c0d0806709ca) (w 0xe94098860b0ca2 0x23c2033c2d90076 0xf9203dc7e901de 0x331c0eb807b198e)) (q (w 0x26e10688fc80f7 0x1a9c0dc82c30255 0x14742f280390daa 0x301456c8137128a) (w 0x1ec04d8a770356 0x1f72033c03b00ce 0x42c43c807b8356 0x26ac3058651060a)))) (q (q (q (w 0x7bc0588a8a8137 0x4fa033c0670136 0x35204dc6590a12 0x19e01d80670086) (w 0x2c603381a10dd9 0x244c0d584250fdd 0x2c603388ed0162 0x19c058809b0dd9)) (q (w 0x77401380750052 0x314457686f88053 0x19e0d584590fc6 0x19c45b81450edd) (w 0x21cc09e830503a6 0x2b6409888c316d2 0x22f414b803b1172 0x6e4328827480cf))) (q (q (w 0xe42f286d50216 0x1f8c5ec8137128a 0xec45c8ad90356 0x2aa4439862b117a) (w 0x10c07788c08073 0x22dc32c80af0fc6 0xe9455488730072 0xa445c88bd00ce)) (q (w 0x9c01d807503ba 0x52c21a84a08053 0x137c266823902b2 0x2a1c01481db1486) (w 0xe601381fd004e 0x29dc4b081bd13b9 0x1d32033c96119fe 0x19c01c40758282))))) (q (q (q (q (w 0xe643b34039804e 0x7042f48485030a 0x1540724067928a 0x2be02a81cc8137) (w 0x1f7418781b70095 0x19a455480af0356 0x21e2025c6010a4a 0x54c64788f316d2)) (q (w 0x1543768aa90096 0x12e132809b0bf2 0x19c02a81ab0509 0x19c24980cb0096) (w 0x18040258cff0ca2 0xa401c82650c0e 0x6f41724029804e 0x29b43b9403994da))) (q (q (w 0x782025c0390c0e 0x17463682c5195a 0x181c10c81ab0f12 0x34143cf803b08fa) (w 0xa40258039145e 0x29b45534039804e 0xe4015804b8bf2 0x24aa01cc0270052)) (q (w 0x40c20c805d8bf2 0xa4c65680131972 0x224409b803b08fa 0x6ac3f540138096) (w 0x4c53683e48097 0xe7c0c1401385f2 0x11d46b483f9031a 0x6dc3c187d10116)))) (q (q (q (w 0x4c53685f9037e 0xa401c8a6d05ca 0x6dc3dd4013804e 0xe607b804c8053) (w 0x4ba026c07d0985 0x65c3fc80ab02e6 0x2e02033c6dd0336 0x131c72a407d88ca)) (q (w 0xfb204dcaaf09a6 0x1e2a055c567075e 0x2be32d84d31c72 0x1f1c3e989af0f7d) (w 0x13bc48940b18f9a 0x1914013803b0bf2 0x32e1728e370026 0x2c40d88a3716dd))) (q (q (w 0x9c01d8013066a 0x3540d8879881ab 0xec00983350162 0x16a06ace37004e) (w 0x4c06a80e59cba 0x2c2065c0270196 0xec0098009036e 0x32c0048049004e)) (q (w 0x208c11c40b18026 0xa5c0fb87310b32 0xebc0d581c50f5e 0x1f343e387b90c0a) (w 0x7ec6ba81b70aae 0x4c19a80b10ca2 0x39476780270076 0x17602e80b18026))))))) (q (q (q (q (q (q (w 0x17401380b105c9 0x4c19a864480bb 0x1542b840b1804e 0x9c01d8013018e) (w 0x32e013803b11fa 0x1eaa06ac3fd0f25 0x1543d040ef80aa 0x42e02a87a681ef)) (q (w 0x1f0c17480550f81 0x6f42fc87870026 0x4c072805d036e 0x39606f89be80bb) (w 0x54a08ec0090f39 0x1494013812b991e 0x4aa02ec05d0bf2 0xcd4471412b8a4a))) (q (q (w 0x516271805c827f 0x9c0a281bd02a5 0x5ce0d280c482b3 0x1eac429810306be) (w 0x1740ac805b028a 0x2a320c1c013004e 0x3c433c8da106b2 0x2ac091800100c6)) (q (w 0x15840ba8297024e 0x262000c453075e 0xebc68988850226 0x2212031c03b11fa) (w 0x18c08b80010ff6 0xec47e82e902f6 0x63d581031212 0x4031c0ef1181)))) (q (q (q (w 0x60c0ac805b028a 0x4c013813f00ba 0x4fc174881f0003 0xa6a04cc013004e) (w 0xec063806f1356 0x4fc174814911a6 0x1be01381c50026 0x71403781170189)) (q (w 0xba4469849100ba 0x1be0138013027e 0x19440cc81630395 0x2da40d5829b0fca) (w 0x264248814900de 0x446980c7118e 0x4fc174805d0076 0x233a000c013004e))) (q (q (w 0x174000891309c6 0x4c013813f05d2 0x23fa000c0270256 0x5243cd405d9406) (w 0x26667f88e480df 0x180a000c5f90001 0xac46140c583ea 0x2c60b780b081df)) (q (w 0x131c17b87390019 0x29b401340f189a6 0x44e01382e50002 0x341445b4123837a) (w 0x198c07841278056 0x40e081817281e3 0x48c01381cf0d29 0x9c0e781b713ba))))) (q (q (q (q (w 0x40c495412b8246 0x197409187ab10a6 0x4ac2fc8001004e 0x17e460988d28207) (w 0x48c081879b038a 0x1e4a081c0270002 0x21ea062c1cf018a 0x23fc3f58aa9129a)) (q (w 0x1a0a095c03b0f42 0x4740e780c5024a 0x31601380130246 0x5163f9894d1109) (w 0x19744fa8aa90bf2 0x4c091811d018a 0x221a062c0270002 0x1eb43fa8aa913d6))) (q (q (w 0x9c09583af018a 0x48c08e810312de 0x48c33740c58026 0x40e091879b13ba) (w 0xec0b481e5004d 0x138c442412b804e 0x48c08e8e971db6 0xe474f41498026)) (q (w 0xc1432e878318a2 0x9c00081491aea 0x31409585f9037e 0x3a5c03740398206) (w 0x12a081c03b1192 0x27d2025c0270076 0x35d403d412b8246 0x1ee01380010cba)))) (q (q (q (w 0x47401388010289 0x1ec2fc80130246 0xe40258e970256 0x47406280270206) (w 0x201cc0130246 0xe42fc80270182 0xe6013800117b6 0x12e00084f301dd)) (q (w 0x48c05c82a700c5 0xe42fc80270002 0x1e6c0ec81ce80c7 0x9c00085c500c6) (w 0x12c08e40638246 0x1eaa025c0130246 0x9c000812314da 0xec06588b880f7))) (q (q (w 0x4c091811d004e 0xe44f280ee8173 0x2e4000806303ee 0x352025c0390096) (w 0x12c03d865d1aea 0x48c01380010072 0xe455488848073 0x17e4013807b0096)) (q (w 0xe6013800117b6 0x4c08e81c311a9 0x2324091806f03ee 0xe45ed80270076) (w 0x44c000802700c6 0x2432000c5f50162 0x4e2ba817f1a12 0x9e48d801111c5)))))) (q (q (q (q (q (w 0x87c0e381f10f95 0x34e463481d1071e 0x1ac4035856f0b0e 0x1fd201cc87f0e96) (w 0x23ca025c7e70022 0x14a031c8d70022 0x2804190406b835a 0x13e26f804e80df)) (q (w 0x1ee47e80cf0f8d 0x22ca044c08900a5 0xa6a058c8b505d2 0x4446140b9800a) (w 0x443e140c1916a 0x1446a40c58fa6 0x9fc24285cc8197 0xab447140cf914a))) (q (q (w 0xc3c09440d583fe 0xed40ad40ef826e 0x12f422085a48207 0xefc003813b029a) (w 0x44e1e28834800f 0x78c12085471981 0x35f43e341238002 0x138c0db8af70f72)) (q (w 0x32b2094c00100ca 0x13c23e8129104a 0x4ae000801100ca 0x48a09dc255144d) (w 0x154084806f0256 0x403284cd054a 0x42416681428247 0x4ae00082a508fa)))) (q (q (q (w 0x21e44798d7d11cd 0x154037812315ee 0x4ac00884cd09aa 0x1be0008065009e) (w 0xe8c1e28a3f00a5 0x4a40db80c48247 0x403284e3092e 0x239c2cd818a8253)) (q (w 0x4a443c88f311da 0x4ac26a805500de 0xa94032804f0246 0x1be000801108fa) (w 0x44037813d0489 0xaea008c0010212 0xc2c018406f8002 0x32b2018c001057e))) (q (q (w 0x13c0088031077a 0x4032847d054a 0xc62b78d7c8023 0xfa401084e30109) (w 0x86000801100ca 0x9040f187530ed5 0x13e13285790002 0x22e2042c06f0051)) (q (w 0x1df2094c8bd02ce 0x25343f581bf0452 0x427981291d2e 0x4f600088288253) (w 0x4f41fe83f31101 0xa401d830b0252 0x13c02a8109010a 0x86c407404f8002))))) (q (q (q (q (w 0xcc31282d6810b 0xa418582bf1356 0x24084848b009e 0x13540ff40298002) (w 0x19400880210052 0x413340118002 0x441294021825e 0x23c400885048053)) (q (w 0x2ee42a240298052 0x1d64367872105be 0x135405140338ebe 0x312008c0110052) (w 0x40074029835e 0x1960008090809f 0x3ec1e0816d07e9 0x1eda048c0010736))) (q (q (w 0xcfc4d940a38222 0x12d438e40c58002 0xa941c9800d00a6 0x1e7207dc2410256) (w 0x3ea07fc00101fe 0x4023800103c6 0x4407f82a101f7 0x56c030878081ff)) (q (w 0x17c44248117037e 0x412084f306ba 0x4408482410726 0x44150800103c6) (w 0x15c0b0406181fe 0x96c0298077045a 0x117c15a834f074e 0x209c16984d70726)))) (q (q (q (w 0x1864084824105ae 0x15e00081e30022 0x44030805b0542 0x452030c0ff092e) (w 0x6dc3e7847d195a 0x17c400082a5077a 0x17c400840ff8022 0x262f880088223)) (q (w 0x1ca207fc01101fe 0xe8c02981790246 0x4152846708fa 0x1e0409d87f08247) (w 0x55448881b3033a 0x159c39387cf0c5e 0x23ec26b84c7095a 0x22fc4778231077a))) (q (q (w 0x11c15281230be2 0x4402a862b05b2 0x18400880090002 0x40f5400981fe) (w 0x454714813481ff 0x408480ff02ba 0x40f6872c8247 0x199c16c81228253)) (q (w 0x4430c862b0a4a 0x48c2bb89108247 0x3a5c0db88fb0f9e 0x1fc43c081170e32) (w 0x6fc424875d117e 0x13cc1ae89c10be2 0x48e0088055129a 0xf4c54480ad1651)))))))) (q (q (q (q (q (q (w 0x6743f8869b0dde 0x6a42cc84d70f9e 0x131c006849711f6 0x289c2ea80848257) (w 0x1e04056807d04aa 0x1fc434d852f0366 0xc4c26b87cf033a 0xb64095807d8a62)) (q (w 0x118402a81110c56 0x12426984c7001a 0x23ea042c0010246 0x1184042856700fa) (w 0x131c006862b05b2 0x22fc091804909a6 0x1f600080550222 0x1a6c2978d411651))) (q (q (w 0x135c3e7819d0fe2 0x1864088807d0cca 0x134c26380110c56 0x18400481230092) (w 0x452004c0110542 0x424410817101d6 0x1fc43b580618002 0x7fc08889190356)) (q (w 0x78c07d80570482 0x16202bc0010012 0x14c0388193070a 0x5ac046813301fe) (w 0x16600084cf0212 0x3232038c3a71c15 0x14c31e8d29056e 0x4246648309032a)))) (q (q (q (w 0x42da8a9b015a 0xe741de84a880fb 0x47423e8047054a 0x6ac0ff40858002) (w 0x34c3e7408d892e 0x1e0405784d71222 0x24641ad836d034e 0x2aa046c011011a)) (q (w 0x1a622a8069052a 0x1a43c080590ed5 0x7b438340599232 0x3fc5ca40af8002) (w 0x1794057880f1152 0x7c39d843b0816 0x23ec2988da50dbe 0xb64008861900b2))) (q (q (w 0x1fc448c88bf0212 0x15424b81ff011a 0x2f9c6d1401f8002 0x84c38b84e100b3) (w 0x20ea057ccab00a2 0x3fc02980af0a3e 0x1e0402f8129101e 0xb642a080690156)) (q (w 0x1f3c30c866d0212 0x15445f8453036e 0xa5c008849703fe 0x3a2055c0011222) (w 0x100c28f85b5019a 0x1f3c05588fb022a 0x7fc00f866d036e 0x246408480110c32))))) (q (q (q (q (w 0x404687f1092e 0x55c0f68070803f 0x111432086e1101e 0x350411480ad137e) (w 0x15041e981b30f02 0x1a6c02a80110c32 0x135c37787cf0136 0x131c08484d30ff2)) (q (w 0xcb455640718002 0x26fc03e880f0436 0x6cc3c08d41015a 0x1bbc03888fb0a62) (w 0x1a6c3fc84d70f9e 0x7c26384d30136 0x21424b808d0fe2 0x186402b81111232))) (q (q (w 0x2600080090022 0x2600481110f51 0x2200fc0010145 0x15e08888ef037a) (w 0x15c26b8c870011 0x166441740098222 0x24007888280af 0x1e62004c0010222)) (q (w 0x4004807190b2 0x1e24389807480fb 0x2814319893709da 0x27643d0835d03ee) (w 0x401d860710b2 0x1f6048807c80eb 0x43d68669057d 0x14c0168712810b)))) (q (q (q (w 0xb60008131008e 0x341442c80750f3d 0x40048065003e 0x1e8439387a680eb) (w 0x1ac334408d8f26 0x23415f8131008e 0x1864315807507ba 0x11f400f803b0022)) (q (w 0x1f400480650122 0x21643d640478002 0x1d6000806b97b6 0x214016810d0f3d) (w 0x24400f80110c32 0xb6004804700ea 0x4c4023c1410139 0x135c00b871300a6))) (q (q (w 0x7c048802d046e 0xb600485fd023a 0x42c080bd0229 0x6bc0d187c50fd2) (w 0x14a03ac01f037a 0x135c00b8713008e 0x2440a78075046e 0x2200bc009003e)) (q (w 0x341446b401f80ca 0x235a023c009037a 0x11c19581bd0132 0xb400b8877003e) (w 0xc2c06440178012 0x7dc74b8b650f32 0x3724424402d8002 0x43c01687a10616)))))) (q (q (q (q (q (w 0x13cc0df835d0076 0x44e0875f0d9e 0x3b3474b8ece805b 0x16a016c03b005a) (w 0x11e24b802d1a0a 0x1faa03ac1270011 0x212c473894d01e2 0x11c1ef803b00ea)) (q (w 0x5c004801f0056 0x59c085404786ba 0x1d600484f3005a 0xe6c0c784c7013d) (w 0x6cc3bf407d8002 0x1f340ce87ef008a 0x234393830b09ae 0x1d402d807d15b2))) (q (q (w 0x5c24b80090076 0x1160008047003e 0x57c0b280ed0265 0x135c3e3819d0fd6) (w 0xb408481190616 0xec02280f70f42 0x400f80170012 0x22f403e88ec805b)) (q (w 0xb8c367875f1272 0xf7c090884b03ee 0x6bc26b87c6808b 0xec022807591ce) (w 0xb41ae83df0012 0xb600f8017008e 0x116000806b0011 0x17a44e6810f03f5)))) (q (q (q (w 0x1541cd818f12ba 0x11e00080110c32 0x24ca02ac00100e1 0x8a458c87ef09ea) (w 0x1a1a035c0010efe 0x7dc185806b0082 0x1060008069075e 0x28a405f80b500b1)) (q (w 0x147c2fe803b00a2 0x17c0948053015a 0x1d84092868701fe 0x10400687a70f5a) (w 0x7dc08784e1099e 0x45c03483af0a4a 0x1140238055134a 0x5c004801f005a))) (q (q (w 0x17c34340418002 0x424185816100d6 0x403483af03ee 0x269408b804113ce) (w 0x2400b804700aa 0x1060168045003e 0xa2c3c282290fe9 0x38f43e983390366)) (q (w 0x4241858c3109ae 0x11e00080090022 0xa2c3b080e50f11 0x135c3c383390366) (w 0x1e9c3d686590152 0x44020805b008e 0x7c00b84970012 0xf9a020c02d008a))))) (q (w 0x1f1c030815f025a 0x21740d587eb036e 0x1e8447f81090616 0x2401d80450082) (w 0x20c001005a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1139528367697166352),(2,17114497145),(3,628943363688165653936881213575),(4,2031829),(5,1148557009375387700),(6,14631420108),(7,1499188),(8,1745020),(9,210023767433302),(10,8892159402077714448424),(11,14295679062),(12,140203840405625),(14,1139543212849635529),(15,1744936),(16,1017933926738804908),(17,116561655308360),(18,9408979025201693409332),(19,1134976383652405334),(20,702630819223224345),(21,16174981321),(22,117110203211831),(24,4686017986906886168617),(25,948329173408185307327560663095),(26,4685936913317500477465),(27,136351656353846),(28,76473450461666862579392537),(29,2040039),(30,792724804889280552),(31,75263565078111625101058100),(32,117110202621976),(33,9408979020254428274903),(36,123155570753623),(37,711638018477965342),(38,9150274191577006022776),(39,183),(41,9798992004),(43,227065191194679),(46,628943060570866151695617171481),(49,1008875593884500054),(50,2039848),(51,5030587288745284311781628219367544),(54,116558836432925),(55,139104932995225),(57,116558434082840),(58,1035945019129462809),(59,84121834545192),(60,8486403077402335715352),(61,1035896090862026780),(62,131956496572617),(63,83571004596248),(65,84121834528808),(67,828759099465596967),(68,67103316034433346176172164),(71,110511187370024),(73,9408807866973765755033),(74,2832532236048576006098712456468677928913272952),(75,1013426472713093145),(82,72542965596745134601470004),(88,963886881912619080),(89,6789117975588439728263),(91,123155503644703),(92,1139528367697019001),(93,1148557008704381143),(96,900789202827526216),(98,140754468872379),(99,1139537163924963430),(100,6789090951236795219984),(101,116556689252436),(103,9372026980363715403977),(104,1491011),(106,963854441219096662),(107,138554572144725),(108,132506654974153),(109,9335070434673411792948),(110,1013428127148482695),(111,123709689569425),(112,968358592548855860),(113,9335137983170331779124),(115,113949781466451338357882935),(119,968386083560874137),(121,569517405213483991519762481297),(122,64077754453064151814561833),(124,69520614221766711202349190),(126,7932928698149116190855),(128,86321931657268),(129,55616380669045302323363924),(130,84122639835188),(131,74961333861926786275917944),(135,117108525670452),(137,1040449725315408025),(141,572017629506822169),(142,117655797940248),(143,2150098843603716468584700197396484),(147,1121528812661375048),(151,12483674284),(156,139100905914420),(159,136903559970902),(165,981902929958609095),(168,1148557008301187124),(169,138555176222816),(183,712789),(187,1040453574142976132),(190,140200551743647),(195,9334597489634342150199),(196,1040445876621942919),(197,4686017990757190131753),(199,8855396536463914467380),(200,968384434159108228),(207,76774980719650129266786446),(218,77076954019223093254529174),(221,136901613223976),(228,49185310210178036726575789556455833641),(234,572023680109625399),(239,139103388934184),(241,11073388584),(243,801735851965055028),(246,11074052148),(256,96218475716648),(257,127005338427432),(259,626470204209269931708352086173),(263,116556286443604),(267,69520023849405603923410984),(273,116558702321748),(274,139104328728733),(277,846779546632224820),(279,64080447983982726102556724),(281,828753601908244520),(282,116558836736030),(286,136353804877910),(288,101715093651496),(289,124257967702056),(291,8302039252440206442526),(292,72542485981398117366243380),(299,111232981829720296198225965),(303,136349106503705),(304,136354475016277),(306,16711360552),(309,905309847032332328),(317,1148557008301645974),(318,828746454143213608),(327,13577375657532561621039),(328,139103322169550),(333,1144053407936053374),(335,132504910110856),(337,9372026980363044200601),(340,6936804518167793008680),(342,139103322161238),(343,9187050567989352390708),(346,12550823988),(351,140754199715892),(352,5172640921855542077620071496843420),(354,120410952949910),(357,101715899752500),(360,846777896961998900),(362,846774597487591476),(363,846777896022474804),(365,116560447348790),(366,1153060609002537124),(368,9335137999664616996916),(372,8322211925),(373,116556622135398),(389,136901614051380),(392,1116994424628510761),(393,132506654711860),(397,981897982155620454),(419,139100905775156),(420,117661972242518),(421,828759099466383400),(424,139104932864184),(433,1720444884026351671),(457,828752501658509364),(468,954875284611965060),(470,1080990367828877417),(472,136350046027873),(473,1080950232232017972),(477,72543814246074809807569031),(478,9150553418602596302968),(484,77078171274625285733941334),(485,9334624524976001572889),(493,131951865233433),(519,1085494518890553545),(520,136350046027801),(543,138552828133500),(548,136903559790678),(567,9445872477611964604468),(582,1139542655241158743),(593,1720444884228038711),(607,207266465112086),(632,72542965475144645926355090),(662,1022420481855488052),(665,117111142899764),(673,139103321096220),(678,963886878691368984),(683,1139528367697264668),(704,968361341596360756),(720,139652204839033),(721,8523364151436311257238),(725,959382182840803380),(731,1139542110049198132),(779,689132665597231156),(784,7748326147773932134452),(790,9335034403677772824780),(795,1017930077441392789),(824,116558702518300),(827,9408839379524156366998),(835,34155733401264832295256072),(837,227057674412070),(844,1153060608666992819),(855,126458065264742),(856,3547433),(866,138546787024920),(871,3547447),(876,123159530381408),(877,3547457),(891,136353804877944),(900,1040449724912705683),(901,1139547605123973144),(911,123154966773785),(917,1139543212379766984),(923,3481969),(936,5192928284427612446227115225022516),(937,9334881253798960111668),(949,136349911810145),(952,1139511871331786804),(968,124258303909940),(977,959366782630936601),(996,1139547059529613432),(1027,77380587624862778054598776),(1035,72846562344937013403631668),(1051,138555175993429),(1061,3800421132487614603289),(1064,1121519466880598112),(1068,16711360564),(1086,64077754457553457790771225),(1087,206716306792489),(1154,16643711061),(1172,136349912072312),(1181,136353669906519),(1186,1148536116573626521),(1187,3383679),(1189,7822108621017824526366),(1190,69824827285535),(1198,1135039062661013700),(1214,1148536115969646727),(1217,689132662241525788),(1233,8523395679382683246727),(1234,3800421132487614603286),(1245,136353669947512),(1252,16644735101),(1253,89464347903039054343880729),(1254,117112082866324),(1256,905307647808536721),(1261,9187433413538822389784),(1264,170432825581606),(1283,572008833883758630),(1288,227052842434582),(1298,4685981958108994789424),(1308,116558434115608),(1315,77380661375799826956148886),(1328,1148554806526181472),(1331,31435871731111196889522201),(1334,16980582641),(1350,3837386676580274069545),(1369,138553499181212),(1375,4685968447862754230310),(1378,136905372737720),(1405,16913170553),(1407,8855473099851636269140),(1433,1139537157682937943),(1445,1080973869852729385),(1449,1085494517682479270),(1460,572019281995685929),(1462,9150589481488032718968),(1586,15839584420),(1603,136349911810073),(1607,16980582625),(1624,1139547060267057183),(1632,139104396001444),(1645,206716307120201),(1663,17114800353),(1666,16712081633),(1667,136892821962776),(1679,13577312605488242302993),(1692,139104396042404),(1694,1139543211977023664),(1700,13577312604388730732585),(1719,1697926885419704361),(1726,4686017987458655248425),(1748,139104395755684),(1797,76171181955672715442585733),(1808,138553498271829),(1816,1117016412847571064),(1817,132504910110884),(1860,9372026980363782176934),(1879,136349106503777),(1886,139648446742553),(1887,139648446742625),(1888,126458870415385),(1890,109961632350233),(1899,1139534412997115929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601695 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10442581bd024d 0x3b040048017003e 0xec015805d19fe 0x104016801f0012) (w 0x6f4020402b802e 0x2acc1d583ba805b 0x16ac533810f00a6 0x23b42f48561139a)) (q (w 0x63c03e853312ba 0x400886190736 0x22dc26b8ec48023 0x212c015802d0022) (w 0x4600f80170082 0x44020802d00e9 0x1e4a008c0090076 0x44000800910b2))) (q (q (w 0x243d181bd0013 0x26000800f0022 0x904007c0730f51 0x85a008c0010012) (w 0x4ba00bc0530106 0x11bc10081390456 0x403b834b0466 0x8cc1018138803f)) (q (w 0x14c00b80830552 0x7e0008393003e 0x1dac00485f30445 0x440f186c50ea6) (w 0x244e4402b8002 0x1b12015c02b005b 0x3a020c8d10bee 0x14a015c0090056)))) (q (q (q (w 0x1c243c880ef000e 0x1e000853101b2 0x2322022c00915f5 0xc646a88b30062) (w 0x2436280451375 0x4dc3f240478002 0x281c27684f7095a 0x15940fb8a8d0756)) (q (w 0x17cc46a88c906ba 0x1494003800900a3 0x1d0202ac00905b6 0xc443f82e100ae) (w 0x400488d51166 0x166004872a80af 0x15416d85f300ad 0x3840c840558012))) (q (q (w 0xe7c1de81070956 0x33047198da90bd2 0x12ec31040578002 0xfdc0c8814b090a) (w 0x40458475053e 0x7b416583bd1d5e 0x330202bc00100ae 0x4041a382d50bd6)) (q (w 0x3ca02dc76b0002 0x16c0f683bd0596 0x402c81bf0f02 0x11c02a80570ed6) (w 0x2c02040478056 0x40048047000a 0x140038050808f 0x2416d85250012))))) (q (q (q (q (w 0x142f98030800f 0x1c00480450e56 0x26ea003c00905b6 0x1c02040318012) (w 0x10600080090056 0x14c0df80fd0f01 0x4043a9877103da 0x1c020876b0002)) (q (w 0x2411e802b008e 0x13c2003c009001e 0x409b81010b02 0x141518050801f) (w 0x2401580730012 0x1060048349000e 0x6dc29882070f81 0x18c40f8859915fe))) (q (q (w 0x1d2c36785f313c2 0x2d2c2ff8741128e 0x104022835d0012 0x222023c02b000e) (w 0xb542f2851b03da 0x160434c8629044a 0x1460008101068e 0x3524025857f1d7e)) (q (w 0x245406084530356 0x1433580470f5a 0x17fc3a387370a4a 0x10402280091696) (w 0x241a4802b000e 0x1daa020c00905b6 0x1ea40d587f1001e 0x3e003804111c2)))) (q (q (q (w 0x19c04a86b10391 0x35245b6800d0e7a 0x1342bf85930b22 0x4042c0805109a2) (w 0x6fc3c081b70f9e 0x18ac3358911052e 0x1b1400081370a4a 0x1ea40d587f10bee)) (q (w 0x114c00488d10ada 0x2512023c0011222 0x4dc52381e70bda 0x408088e10a3a) (w 0x19b40db87cf0762 0x3e2025c7a90a4a 0x1e0404985a3009a 0xb540df80a10bda))) (q (q (w 0x340da81ed02fa 0x16041e484e500a6 0x4dc080834709a2 0x1fc43b5800111c2) (w 0x11c48c804b0356 0x1ea4470800f117e 0x1e01580070082 0x4e2006c2010465)) (q (w 0x5c2968077002a 0x78c1c98d391982 0x44007cafb0002 0x39c59940118012) (w 0x561ae85ff1ade 0x18b40db84d10aad 0x36450381f116a6 0x13cc00a85651666)))))) (q (q (q (q (q (w 0x125c2f8843f06ba 0x15bc00a402b8012 0x17c421f802b0162 0x2416d84970012) (w 0x5405c8afa802b 0x1c00484970022 0xba43a982228023 0x78c24b8009087e)) (q (w 0x562f880010482 0x10fc246856b03a9 0x13cc24b80090be2 0x4400a82db0b42) (w 0x1fc0048005000e 0x1c004893b000e 0x2c4704007837a 0x2446882e9122e))) (q (q (w 0x21643d3400b8002 0x1c00086c514da 0x5600088588023 0x440048a39000e) (w 0x8bc16b4011837a 0x1c132879a8057 0x45c08140418012 0x7dc34389a500be)) (q (w 0x2cc08e83af0082 0x1ddc3f280c9007e 0x6fc0d587c11306 0x83c3cd89db036e) (w 0x4400385fd0012 0xabc3d0403f8002 0x4004802a8083 0x442c870a8057)))) (q (q (q (w 0xec36288590082 0x20470540418002 0x14c1d981ed073e 0x18042c0866912fa) (w 0x17dc02040478002 0x4601f8011000e 0x40f181bb0055 0x446838006807f)) (q (w 0xba409f40078002 0x1e0de80068023 0x243cd8241001d 0x15946be400f8002) (w 0x24065800f0083 0x244ed8ac4801f 0x16b4170404b8002 0x1b1433080c5025e))) (q (q (w 0x17c400083130012 0x12c468800f1192 0x1c00488cf118e 0x12e00082d0801f) (w 0x412026c00105a9 0x415a40518002 0x156000834680a7 0x4e202bc00108dd)) (q (w 0x42db40598002 0x17600082be80b7 0x54202fc0010ea1 0x401240618002) (w 0x19e0008790804b 0x205a034c00101b5 0x4362406b8002 0x1d6000831280e3))))) (q (q (q (q (w 0xc2a03ec0010c2d 0x4071407f8002 0x20e00082428103 0x78a042c0010375) (w 0x412040898002 0x23600083928117 0x292048c00104d5 0x412440938002)) (q (w 0x23406e80168003 0x3204ac0890116 0xac00b805900ee 0x36044808b011a) (w 0x17cc330806f100d 0xba406a806f04c2 0x5e0388007001e 0x1e7c68285f30f51))) (q (q (w 0x5e0078007002e 0x244402cc07f06a1 0x5c47687a70be6 0x17dc0078071000e) (w 0xec130400f801e 0x16b4097401791ce 0x1ae004807500d6 0x319400f86230055)) (q (w 0x1b6200fc0890116 0x3882015c009000e 0x2400388c714da 0x1c476802b11de) (w 0xa44230808080df 0x1d6044866105ba 0x341403a8045122d 0x3414016404580de)))) (q (q (q (w 0x4ba016c04500de 0x7469e805704f2 0x38c200ec661018a 0x1060a78d050082) (w 0x76207801d11f9 0x234c46480391165 0x10400e85f30012 0x760a78d050622)) (q (w 0x161c33080c500d5 0x10400e88fb122e 0x1374014401d9a0a 0x2c48c4027804e) (w 0x341424b801d004e 0x1bc01685f10017 0x341400489bb001e 0x3c037802d0016))) (q (q (w 0x16841e582ac8017 0x2457d8009000a 0x76005800f00de 0x10fc26e81af0aad) (w 0x34144dd40278012 0x2c00e80270012 0x35a005c00f00de 0x233c03783db09ba)) (q (w 0x2e00780090016 0x21e44408d05006d 0x240058875000e 0x3e5b480168017) (w 0x1c015806511dd 0x231c007800a802f 0x3e00380170012 0x347c08b827d0eed))))))) (q (q (q (q (q (q (w 0x1d6c367873705be 0x2bfc45984a30ebe 0x17144648095075a 0xd74005808b001e) (w 0x5e004826511a2 0x5c00ec0cf003d 0x2c2e280090f36 0x17cc038800f0c56)) (q (w 0x25464787a8802f 0x7464787a9001a 0x1c400b8c8f0f52 0x3c315800b0b8a) (w 0x26ea00bc5f1001b 0x5c3d4800904ca 0xca006c00d00ca 0x46c2f984a3048e))) (q (q (w 0xd7424b859b0aba 0x3c00580090d5e 0x53c7184017801a 0x3c0328017001a) (w 0x5e03280170062 0x7609780530099 0x1a2a00fc0090045 0x8e2cc855503e2)) (q (w 0x95c25f8363023d 0x1b6c1ae828f0046 0x1cdc3a089470e96 0x1d044a380130e8e) (w 0x34400f856919b6 0x6c2bf800d092e 0x22429c841f0752 0x3c31580cf0012)))) (q (q (q (w 0x14c4041800b0b8a 0x8418d400d802e 0x154c2aa83c50406 0x80c00e40138a82) (w 0x9e401e401b80b6 0x77c009801b1d12 0x18dc032800d122e 0x14e420f83a9005e)) (q (w 0x18ac06780090112 0x20c00585c5001e 0x1944e480170a62 0x2bfc0c5400d8012) (w 0x17142f980139192 0x5e006800b0012 0x6e3d0805911f5 0x6c0068b690015))) (q (q (w 0x5e00b800f00e2 0x1c5b481af00f5 0x5e00b800d0016 0x1a200dc153122d) (w 0x142c0898177058a 0x150a00ec531026e 0x1c4007819d0be6 0x2400e8234803f)) (q (w 0x12a010c00f002e 0x6540cf80c30302 0x268c05381470bda 0x1714268800101be) (w 0x1ca000c50b0016 0x1c4004801f0042 0x7465887f0803f 0xec038801f0f52))))) (q (q (q (q (w 0x25a00ec00f002e 0x7400780090be6 0x154000825e803f 0x68c3f8814f0622) (w 0x3c01d800d0c56 0x53c00f801b1252 0x5c01d8007003a 0x2da417585f10003)) (q (w 0x2c000800d0012 0x19c4049806c8003 0x15340458091011e 0x231443e80091166) (w 0x2c2e285f30012 0x194468400d8002 0x443e440178012 0x2400085f7087e))) (q (q (w 0x21a006c00d002e 0x62403e40118512 0x6cc001847313a2 0x25344a584dd0ce2) (w 0x19c46283cb0f36 0x171421f80130a62 0x4006800b001e 0x17cc2f880091166)) (q (w 0x3e00480f48007 0x5bc009c44911c1 0x34001800f16d2 0xd22001c00b0002) (w 0x2bea006c0090002 0x1c004800d030e 0x400486f70006 0xd740088abe801b)))) (q (q (q (w 0x1e842cd800f944a 0x157c007401180f2 0x2142fe80130b36 0x5bc01a820e801f) (w 0xc9c00a8011001e 0xec2fe8085007e 0x2c0048089001a 0xe00183d70002)) (q (w 0xec21f8b69018d 0x2c0008003001a 0x17f407a40018012 0x2c001800d0bee) (w 0x2342000c0010012 0x18c47740038196 0x3e2fb8002801b 0x1447240118036))) (q (q (w 0x17cc001400591c2 0xef2009c0090002 0x195413d805f00a2 0x17dc03840178a12) (w 0x1ea40458017003b 0x3400480030112 0x4c48c88e1000e 0x2400740178002)) (q (w 0x400684dd0036 0x5c64380070026 0x2400189050026 0x32007c0650002) (w 0x72006c79f0092 0xc2e285410086 0x2c003800d0012 0x7200bc0011232)))))) (q (q (q (q (w 0x246400b88fb0176 0x3400480030026 0x400280070002 0x400189050012) (w 0x6447740038012 0x4c208400591e6 0x18400840038006 0x171400080051232)) (q (w 0xc00480070016 0x17dc53040038026 0x23cc00488c700fe 0x1600180070002) (w 0x1c7a006c007016e 0x17143008651008e 0x1e7c00088f30006 0x343f4800b000a))) (q (q (w 0x947104011800e 0x1fa428e81170cee 0xc00088f3001a 0x28440038009118e) (w 0x4445b89cb0d4e 0xec473856103ee 0xa5c002879f0006 0x16007800b000e)) (q (w 0x171400282c11c41 0x2446380030016 0x23cc00687e90a3a 0x20da002c0070002) (w 0x23543d6805d0cbe 0x1400080070012 0xc0028cff0006 0x1c26e88368017)))) (q (q (w 0x4001800911aa 0x2c0008ebd000a 0xc67f80048017 0x2442840058016) (w 0x2e0028003000e 0x2414d883711a9 0x140018001000e 0x6001800b19fe)) (q (w 0x2443a8015006d 0x2212001c0010f26 0x2443a85f71dae 0x1c00088790006) (w 0x9e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h108 h110 h114 h116 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z180,Z4061,Z180,Z180⟩,(R u85 Z1169 85),(R u121 Z2100 121),Z3331⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1428,Z2409,Z3712⟩,⟨Z702,Z1659,Z2767,Z3915⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1014 u28 28),(R u101 Z1938 101),(R u110 Z3198 110)⟩,⟨⟨Z290,Z4093,Z290,Z290⟩,Z1218,(R (R Z2195 u44 44) u59 59),Z3491⟩,⟨Z522,(R u85 Z1490 85),Z2429,Z3787⟩,⟨(R u16 Z782 16),(R u114 Z1755 114),Z2815,Z3933⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z3246⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,Z1288,(R u101 Z2317 101),Z3568⟩,⟨Z551,Z1536,Z2594,Z3858⟩,⟨(R u16 Z799 16),Z1800,Z2856,Z3950⟩⟩,⟨⟨⟨Z151,Z4043,Z151,Z151⟩,(R u85 Z1107 85),Z2045,Z3304⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u110 Z2373 110),Z3642⟩,⟨(R Z615 u108 108),(R u32 Z1563 32),Z2654,Z3895⟩,⟨Z923,(R Z1840 u44 44),(R Z2911 u116 116),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u101 Z1894 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z184,Z4079,Z184,Z184⟩,Z1182,Z2112,Z3339⟩,⟨⟨Z501,Z4158,Z501,Z501⟩,Z1435,Z2414,Z3721⟩,⟨(R u110 Z717 110),(R u101 (R u65 Z1698 65) 101),(R u114 Z2791 114),Z3919⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z1958,(R Z3206 u122 122)⟩,⟨⟨Z333,Z4098,Z333,Z333⟩,Z1227,(R (R Z2219 u108 108) u123 123),Z3509⟩,⟨Z533,(R u32 Z1501 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3793⟩,⟨(R u16 Z786 16),Z1760,Z2837,Z3937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),Z2017,(R Z3259 u123 123)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1325,(R u110 Z2358 110),Z3575⟩,⟨Z557,Z1546,(R (R Z2618 u49 49) u59 59),Z3863⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R Z2881 u64 64),Z3955⟩⟩,⟨⟨⟨Z160,Z4047,Z160,Z160⟩,(R u85 Z1111 85),Z2049,(R Z3314 u96 96)⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1372,(R u110 Z2377 110),Z3656⟩,⟨Z645,Z1591,Z2664,Z3899⟩,⟨(R u114 Z927 114),Z1845,(R u121 Z2942 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u37 Z1908 37),(R u121 Z3143 121)⟩,⟨⟨Z188,Z4083,Z188,Z188⟩,(R u32 Z1193 32),Z2152,Z3359⟩,⟨⟨Z505,Z4162,Z505,Z505⟩,(R Z1445 u96 96),Z2418,Z3737⟩,⟨Z762,Z1723,(R u114 Z2796 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4015,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1038 u116 116),Z1983,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z344,Z4102,Z344,Z344⟩,(R Z1234 u96 96),Z2276,Z3515⟩,⟨Z542,(R u32 Z1512 32),(R u121 (R u114 Z2516 114) 121),Z3825⟩,⟨(R u16 Z790 16),Z1774,Z2841,Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),Z2025,Z3291⟩,⟨⟨(R u65 Z437 65),Z4121,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1337 u122 122),(R u110 Z2365 110),Z3602⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1552 u96 96),Z2639,Z3875⟩,⟨Z883,Z1814,Z2893,Z3959⟩⟩,⟨⟨⟨Z172,Z4052,Z172,Z172⟩,(R u21 Z1144 21),Z2054,Z3318⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R Z1389 u123 123),Z2387,Z3663⟩,⟨Z657,Z1597,(R Z2668 u50 50),Z3904⟩,⟨Z936,(R Z1866 u108 108),(R u58 (R u57 Z2947 57) 58),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u101 Z1934 101),Z3158⟩,⟨⟨Z286,Z4089,Z286,Z286⟩,Z1201,Z2188,Z3428⟩,⟨⟨Z515,Z4166,Z515,Z515⟩,(R u85 Z1481 85),Z2425,Z3762⟩,⟨(R Z774 u80 80),(R u114 Z1750 114),Z2806,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1049 21),(R u101 Z1988 101),Z3239⟩,⟨⟨Z380,Z4107,Z380,Z380⟩,(R u121 Z1274 121),(R u110 (R u101 Z2310 101) 110),Z3524⟩,⟨Z546,(R u32 Z1516 32),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3830⟩,⟨(R u32 (R u16 Z794 16) 32),Z1796,Z2851,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z2031,Z3296⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R u110 Z2369 110),Z3618⟩,⟨Z605,(R u32 Z1558 32),(R (R Z2645 u116 116) u123 123),Z3883⟩,⟨(R Z906 u50 50),Z1822,(R Z2907 u116 116),Z3963⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,(R u85 Z1159 85),Z2058,Z3325⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,(R Z1393 u123 123),Z2394,Z3670⟩,⟨(R Z670 u69 69),(R Z1601 u96 96),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z954,(R (R Z1870 u108 108) u116 116),(R u58 (R u57 Z2953 57) 58),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R u101 Z1889 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z181,Z4062,Z181,Z181⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3333⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1429,Z2411,Z3715⟩,⟨(R u110 Z706 110),(R u37 (R u1 Z1666 1) 37),Z2768,Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1015 u28 28),(R u110 (R u101 Z1939 101) 110),Z3199⟩,⟨⟨Z293,Z4095,Z293,Z293⟩,Z1220,(R (R Z2196 u41 41) u59 59),Z3495⟩,⟨Z528,(R u85 Z1493 85),Z2432,Z3789⟩,⟨(R u32 (R u16 Z783 16) 32),Z1756,Z2829,Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z3247⟩,⟨⟨(R Z403 u80 80),Z4113,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u58 Z1306 58),(R u101 Z2320 101),Z3570⟩,⟨Z554,Z1543,Z2600,Z3860⟩,⟨Z830,Z1801,Z2858,Z3951⟩⟩,⟨⟨⟨Z157,Z4044,Z157,Z157⟩,(R u85 Z1108 85),Z2046,Z3307⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2374 110),Z3652⟩,⟨(R (R Z616 u80 80) u108 108),Z1566,Z2655,Z3896⟩,⟨(R u114 Z924 114),(R Z1842 u44 44),(R u121 Z2939 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u101 Z1895 101),(R u121 Z3132 121)⟩,⟨⟨Z185,Z4080,Z185,Z185⟩,(R u32 Z1187 32),Z2117,Z3341⟩,⟨⟨Z502,Z4159,Z502,Z502⟩,Z1436,Z2415,Z3722⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),(R u114 Z2792 114),Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R u37 Z1960 37),Z3211⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,(R Z1230 u96 96),(R (R Z2220 u108 108) u123 123),Z3510⟩,⟨Z534,(R u32 Z1503 32),Z2469,Z3816⟩,⟨(R u32 (R u16 Z787 16) 32),Z1765,Z2838,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),Z2019,(R Z3260 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1328,(R u110 Z2359 110),Z3577⟩,⟨Z558,(R Z1547 u96 96),(R Z2619 u59 59),Z3864⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R Z2884 u64 64),Z3956⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u85 Z1112 85),Z2051,(R Z3315 u96 96)⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,Z1373,(R u110 Z2379 110),Z3658⟩,⟨Z647,Z1592,Z2665,Z3900⟩,⟨(R u114 Z928 114),Z1848,(R u121 Z2943 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,(R u37 Z1911 37),(R u121 Z3144 121)⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,(R u32 Z1197 32),(R u110 Z2161 110),Z3408⟩,⟨⟨Z506,Z4163,Z506,Z506⟩,(R u21 Z1449 21),Z2420,Z3752⟩,⟨(R Z771 u80 80),Z1727,(R u114 Z2797 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u116 116),(R u101 Z1985 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z346,Z4103,Z346,Z346⟩,(R u121 Z1265 121),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3519⟩,⟨Z543,(R u32 Z1513 32),(R u114 Z2577 114),Z3826⟩,⟨(R u32 (R u16 Z791 16) 32),Z1782,Z2842,Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z2028,Z3292⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1338 u122 122),(R u110 Z2366 110),Z3613⟩,⟨Z593,Z1553,(R (R Z2641 u116 116) u123 123),Z3880⟩,⟨Z894,Z1815,Z2899,Z3960⟩⟩,⟨⟨⟨Z173,Z4053,Z173,Z173⟩,(R u85 Z1156 85),Z2055,Z3319⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,(R Z1390 u123 123),Z2388,Z3665⟩,⟨Z660,Z1598,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z941,(R Z1867 u116 116),(R u58 (R u57 Z2949 57) 58),Z3979⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R Z1010 u28 28),(R u101 Z1935 101),(R u110 Z3187 110)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,(R u32 Z1202 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3432⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,(R u85 Z1482 85),Z2426,Z3763⟩,⟨(R Z775 u80 80),(R u114 Z1752 114),Z2811,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3240⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,(R u121 Z1277 121),(R u110 (R u101 Z2311 101) 110),Z3525⟩,⟨Z547,Z1525,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3831⟩,⟨(R u16 Z795 16),Z1797,Z2852,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),Z2042,Z3298⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1358,(R u110 Z2370 110),Z3619⟩,⟨(R Z612 u80 80),(R u32 Z1559 32),(R Z2646 u123 123),Z3884⟩,⟨(R Z908 u50 50),Z1825,(R Z2908 u116 116),Z3964⟩⟩,⟨⟨⟨Z177,Z4058,Z177,Z177⟩,(R u85 Z1166 85),Z2061,Z3326⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,Z1422,Z2399,Z3680⟩,⟨Z671,(R Z1603 u96 96),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨Z956,(R u37 Z1878 37),(R u58 (R u57 Z2956 57) 58),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 Z1890 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z182,Z4063,Z182,Z182⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3335⟩,⟨⟨Z499,Z4156,Z499,Z499⟩,Z1430,Z2412,Z3716⟩,⟨(R u110 Z707 110),(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u110 (R u101 Z1940 101) 110),(R u110 Z3200 110)⟩,⟨⟨(R Z298 u69 69),Z4096,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2211,Z3506⟩,⟨Z531,Z1496,Z2435,Z3791⟩,⟨(R u16 Z784 16),(R u114 Z1757 114),Z2830,Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),Z2009,Z3252⟩,⟨⟨(R Z404 u80 80),Z4114,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2322 101),Z3572⟩,⟨Z555,Z1544,(R (R Z2615 u49 49) u59 59),Z3861⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2859,Z3952⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,(R u85 Z1109 85),Z2047,(R Z3312 u96 96)⟩,⟨⟨Z463,Z4132,Z463,Z463⟩,Z1369,(R u110 Z2375 110),Z3653⟩,⟨(R (R Z617 u80 80) u108 108),Z1571,Z2656,Z3897⟩,⟨(R u114 Z925 114),(R Z1843 u44 44),(R u121 Z2940 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1898 101),(R u121 Z3137 121)⟩,⟨⟨Z186,Z4081,Z186,Z186⟩,Z1189,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3351⟩,⟨⟨Z503,Z4160,Z503,Z503⟩,Z1440,Z2416,Z3724⟩,⟨Z724,(R u101 (R u65 Z1704 65) 101),Z2793,Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u37 Z1971 37),Z3231⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,(R Z1232 u96 96),(R (R Z2221 u108 108) u123 123),Z3512⟩,⟨Z539,(R u32 Z1504 32),(R u110 Z2475 110),Z3820⟩,⟨(R u16 Z788 16),Z1770,Z2839,Z3939⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2022,(R Z3262 u123 123)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4119,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1331,(R u110 Z2361 110),Z3578⟩,⟨Z562,(R Z1549 u96 96),(R (R Z2620 u49 49) u59 59),Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),Z1812,(R Z2885 u64 64),Z3957⟩⟩,⟨⟨⟨Z162,Z4049,Z162,Z162⟩,Z1128,Z2052,(R Z3316 u96 96)⟩,⟨⟨Z475,Z4137,Z475,Z475⟩,Z1375,Z2382,Z3660⟩,⟨Z648,Z1595,Z2666,Z3901⟩,⟨(R u114 Z929 114),Z1851,(R u121 Z2944 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u101 Z1932 101),(R u121 Z3150 121)⟩,⟨⟨Z284,Z4085,Z284,Z284⟩,(R u32 Z1199 32),(R (R Z2167 u108 108) u122 122),Z3412⟩,⟨⟨Z507,Z4164,Z507,Z507⟩,(R u21 Z1455 21),Z2421,Z3756⟩,⟨(R Z772 u80 80),(R Z1737 u50 50),(R u114 Z2798 114),Z3926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u116 116),(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4104,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1268 121),(R u110 (R u101 Z2304 101) 110),Z3521⟩,⟨Z544,(R u32 Z1514 32),(R u114 Z2586 114),Z3828⟩,⟨(R u16 Z792 16),Z1785,Z2849,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z2029,Z3293⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1339 u122 122),(R u110 Z2367 110),Z3614⟩,⟨Z594,(R u32 Z1554 32),(R (R Z2642 u116 116) u123 123),Z3881⟩,⟨Z895,Z1817,Z2900,Z3961⟩⟩,⟨⟨⟨Z174,Z4054,Z174,Z174⟩,(R u85 Z1157 85),Z2056,Z3321⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R Z1391 u123 123),Z2389,Z3666⟩,⟨(R Z666 u69 69),Z1599,(R u37 (R u21 Z2716 21) 37),Z3906⟩,⟨Z944,(R (R Z1868 u108 108) u116 116),(R u58 (R u57 Z2950 57) 58),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1011 u28 28),(R u110 (R u101 Z1936 101) 110),Z3188⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,Z1214,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3446⟩,⟨Z519,(R u85 Z1487 85),Z2427,Z3784⟩,⟨(R u32 (R u16 Z780 16) 32),Z1753,Z2813,Z3930⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z3241⟩,⟨⟨(R Z400 u80 80),Z4110,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1280 121),(R u101 Z2313 101),Z3563⟩,⟨Z548,Z1532,(R (R u114 Z2592 114) u122 122),Z3832⟩,⟨(R u32 (R u16 Z796 16) 32),Z1798,Z2853,Z3948⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u85 Z1105 85),Z2043,Z3301⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u110 Z2371 110),Z3620⟩,⟨(R (R Z613 u80 80) u108 108),(R u32 Z1560 32),Z2652,Z3885⟩,⟨Z920,Z1831,Z2909,Z3965⟩⟩,⟨⟨⟨Z178,Z4059,Z178,Z178⟩,(R u85 Z1167 85),(R u121 Z2093 121),Z3327⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1423,Z2401,Z3707⟩,⟨(R u16 Z674 16),(R u32 (R u16 Z1614 16) 32),(R u101 (R u85 Z2746 85) 101),Z3911⟩,⟨Z962,(R u37 Z1879 37),Z3052,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u101 Z1891 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z183,Z4064,Z183,Z183⟩,Z1180,(R u121 Z2109 121),Z3337⟩,⟨⟨Z500,Z4157,Z500,Z500⟩,Z1434,Z2413,Z3719⟩,⟨(R u110 Z715 110),(R u101 (R u65 Z1692 65) 101),(R u114 Z2790 114),Z3918⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R u101 Z1941 101),(R u110 Z3204 110)⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,Z1224,(R (R Z2217 u108 108) u123 123),Z3508⟩,⟨Z532,Z1500,(R u16 Z2444 16),Z3792⟩,⟨(R u32 (R u16 Z785 16) 32),(R u114 Z1758 114),Z2832,Z3936⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),Z2011,(R Z3258 u123 123)⟩,⟨⟨(R Z405 u80 80),Z4115,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1316,(R u110 Z2356 110),Z3574⟩,⟨Z556,Z1545,(R (R Z2616 u49 49) u59 59),Z3862⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R Z2880 u64 64),Z3954⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R u85 Z1110 85),Z2048,(R Z3313 u96 96)⟩,⟨⟨Z466,Z4134,Z466,Z466⟩,Z1370,(R u110 Z2376 110),Z3654⟩,⟨(R Z642 u5 5),Z1572,Z2657,Z3898⟩,⟨Z926,(R Z1844 u44 44),(R u121 Z2941 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121)⟩,⟨⟨Z187,Z4082,Z187,Z187⟩,(R u32 Z1191 32),(R u110 Z2148 110),Z3352⟩,⟨⟨Z504,Z4161,Z504,Z504⟩,(R Z1441 u96 96),Z2417,Z3735⟩,⟨Z761,Z1712,Z2794,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u116 116),(R u37 Z1972 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z343,Z4101,Z343,Z343⟩,(R Z1233 u96 96),(R Z2222 u123 123),Z3514⟩,⟨Z541,(R u32 Z1511 32),(R (R Z2486 u80 80) u108 108),Z3823⟩,⟨(R u32 (R u16 Z789 16) 32),Z1773,Z2840,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z2023,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1336 u122 122),(R u110 Z2362 110),Z3579⟩,⟨Z565,(R Z1550 u96 96),Z2636,Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,Z2887,Z3958⟩⟩,⟨⟨⟨Z163,Z4051,Z163,Z163⟩,Z1129,Z2053,Z3317⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,Z1384,Z2383,Z3661⟩,⟨Z656,Z1596,Z2667,Z3902⟩,⟨Z930,(R (R Z1865 u108 108) u116 116),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u110 (R u101 Z1933 101) 110),Z3155⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,(R u32 Z1200 32),Z2170,Z3424⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u85 Z1475 85),Z2424,Z3758⟩,⟨(R Z773 u80 80),Z1749,Z2803,Z3927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z352 u69 69),Z4105,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),(R u110 (R u101 Z2307 101) 110),Z3522⟩,⟨Z545,(R u32 Z1515 32),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3829⟩,⟨(R u32 (R u16 Z793 16) 32),Z1788,Z2850,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),Z2030,Z3295⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1340 u122 122),(R u110 Z2368 110),Z3616⟩,⟨Z599,(R u32 Z1557 32),(R (R Z2644 u116 116) u123 123),Z3882⟩,⟨Z897,Z1818,(R Z2906 u116 116),Z3962⟩⟩,⟨⟨⟨Z175,Z4055,Z175,Z175⟩,(R u85 Z1158 85),Z2057,Z3322⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R Z1392 u123 123),Z2392,Z3668⟩,⟨(R Z669 u69 69),(R Z1600 u96 96),(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨Z945,(R (R Z1869 u108 108) u116 116),(R u58 (R u57 Z2952 57) 58),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1013 u28 28),(R u101 Z1937 101),Z3193⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3471⟩,⟨Z520,(R u85 Z1488 85),Z2428,Z3786⟩,⟨(R u16 Z781 16),(R u114 Z1754 114),Z2814,Z3931⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z3245⟩,⟨⟨(R Z401 u80 80),Z4111,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1282,(R u101 Z2316 101),Z3564⟩,⟨Z550,Z1533,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3854⟩,⟨(R u32 (R u16 Z797 16) 32),Z1799,Z2855,Z3949⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u85 Z1106 85),Z2044,Z3302⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u110 Z2372 110),Z3632⟩,⟨(R (R Z614 u80 80) u108 108),(R u32 Z1562 32),Z2653,Z3886⟩,⟨(R u114 Z922 114),(R Z1839 u44 44),(R Z2910 u116 116),Z3967⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,(R u85 Z1168 85),(R u121 Z2096 121),Z3328⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,Z1424,Z2404,Z3708⟩,⟨(R u16 Z683 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2753,Z3914⟩,⟨Z967,(R u37 Z1882 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
