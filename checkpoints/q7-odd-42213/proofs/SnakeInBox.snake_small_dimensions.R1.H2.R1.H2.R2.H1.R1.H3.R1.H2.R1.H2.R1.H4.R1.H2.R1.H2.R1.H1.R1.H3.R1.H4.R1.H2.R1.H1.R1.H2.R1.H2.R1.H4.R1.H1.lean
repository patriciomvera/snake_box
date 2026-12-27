import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751841) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 131952670539816) (lf 35736342749201) (lf 35736342749201)) (lf 106115557073053) (lf 6510338135)) (node (node (lf 92919001391241) (lf 3227955) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 12027664488512300269574) (lf 9076870068535266394278)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (lf 4228243471) (lf 16040845519) (lf 7584211023)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 1761433) (lf 9224480056518695862450))) (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954589) (lf 12885450816) (lf 123705863954589) (lf 123705863954589)) (lf 12953575611) (lf 53332555735073)) (node (node (lf 918828892453707908) (lf 3506497) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104447402149) (lf 16108052592) (lf 128104447402149) (lf 128104447402149)) (lf 1908945) (lf 16712016103)) (node (node (lf 117110136316053) (lf 3506545) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446959) (lf 123709085556881) (lf 62129722499121)) (node (node (lf 51131384569883) (lf 123155772080156) (lf 51131384569883) (lf 51131384569883)) (lf 135252682358934) (lf 6376087579) (lf 16443547829))) (node (node (node (lf 2617319431) (lf 3522835) (lf 2617319431) (lf 2617319431)) (node (lf 8265006124671624741008) (lf 15033172035) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744817) (lf 1053968771944571074)) (node (node (lf 26939175837705) (lf 3211601) (lf 26939175837705) (lf 26939175837705)) (lf 1433773) (lf 1053962173398220994) (lf 909419)) (node (node (lf 10256524826167014998022) (lf 3359103) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 97318390276241) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 6936696433977169445004) (lf 125354929586206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107355) (lf 68725987057749) (lf 1024123))) (node (node (node (lf 22541666164743) (lf 3359007) (lf 22541666164743) (lf 22541666164743)) (node (lf 125905424130181) (lf 126458065109076) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 9003056068993060733092)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 14832738445) (lf 110016824868412175078228012)) (node (node (lf 1677910037) (lf 123154966773776) (lf 1677910037) (lf 1677910037)) (lf 11289668610479358230546) (lf 12618104422856248672326) (lf 679987)) (node (node (lf 87421577519247) (lf 876579) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311917) (lf 123709890928845) (lf 141304224653533)))) (node (node (node (node (lf 286739) (lf 141304224555201) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 12080144436) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 6376087639)) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419399) (lf 138553498501216) (lf 11745419399) (lf 11745419399)) (lf 13893165191) (lf 1908841)) (node (node (lf 46732801122309) (lf 3506535) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 1712209) (lf 7449731119)) (node (node (lf 87421711769747) (lf 15771828248) (lf 87421711769747) (lf 87421711769747)) (lf 1098977826827436180) (lf 2040021) (lf 8389566517))) (node (node (node (lf 10000343173) (lf 3326211) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954577) (lf 123158187999296) (lf 123705863954577) (lf 123705863954577)) (lf 106115691307167) (lf 12986944728738600452128)) (node (node (lf 87420906365063) (lf 3227973) (lf 87420906365063) (lf 87420906365063)) (node (lf 792726454291169416) (lf 16913358972) (lf 792726454291169416) (lf 792726454291169416)) (lf 647245) (lf 16175145189)) (node (node (lf 117110136283269) (lf 3506547) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446957) (lf 16174948497) (lf 13577312605488242360368)) (node (node (lf 85837127537679366701088780) (lf 15771861020) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362510377) (lf 14832853147) (lf 974935))) (node (node (node (lf 4764917767) (lf 3326231) (lf 4764917767) (lf 4764917767)) (node (lf 811043) (lf 1925187) (lf 811043) (lf 811043)) (lf 141300197728417) (lf 57731139018789)) (node (node (lf 7674566190327676371080) (lf 3473749) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 5436448781) (lf 1958123)) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (lf 132503030833297) (lf 12544308438262509879364) (lf 974965)) (node (node (lf 8117414155484147122316) (lf 16644292638) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227824150620029082) (lf 68725987057693) (lf 1007675))) (node (node (node (lf 9740061023700435124228) (lf 3309863) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 16644735060) (lf 125906229436549) (lf 125906229436549)) (lf 55531042021381) (lf 61029942616135)) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 6376005711) (lf 139104396091597)) (node (node (lf 1677893641) (lf 16644177936) (lf 1677893641) (lf 1677893641)) (lf 1532083) (lf 12618104422856248573974) (lf 2007267)) (node (node (lf 8191075032088930599054) (lf 16912449571) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810909) (lf 123709890863261) (lf 9445872513900345131196)))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 6376054815)) (node (node (lf 42333143965709) (lf 3326269) (lf 42333143965709) (lf 42333143965709)) (node (lf 1035923583082487942) (lf 16644866148) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023044231) (lf 62129454227497)) (node (node (lf 99516071190675) (lf 3211631) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 62128917192721) (lf 132507191861423)) (node (node (lf 120407060603027) (lf 86871887822876) (lf 120407060603027) (lf 120407060603027)) (lf 12819259543) (lf 1843353) (lf 16980582645))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893777) (lf 15772155968) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 17248821471)) (node (node (lf 96217938911367) (lf 3342663) (lf 96217938911367) (lf 96217938911367)) (lf 1044931881915957384) (lf 1679555) (lf 15638241449)) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 91882494582086001678942224) (lf 5839167571) (lf 141303419363505)) (node (node (lf 86322065875085) (lf 10603487262) (lf 86322065875085) (lf 86322065875085)) (lf 171528109326376) (lf 9224371956933029675162) (lf 2040055))) (node (node (node (lf 10134610055) (lf 3522841) (lf 10134610055) (lf 10134610055)) (node (lf 55528088969221) (lf 16107724912) (lf 55528088969221) (lf 55528088969221)) (lf 1153027620231053472) (lf 107598678058756990325784612)) (node (node (lf 7674638256168252833928) (lf 3408215) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 7315628109) (lf 68727060930661)) (node (node (lf 118208171532435) (lf 85771570872336) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607889) (lf 102762974726246480931749908) (lf 1007735)) (node (node (lf 34636831121431) (lf 12885426211) (lf 34636831121431) (lf 34636831121431)) (lf 68723839311931) (lf 68725718491165) (lf 2072701))) (node (node (node (lf 10268778631) (lf 3162411) (lf 10268778631) (lf 10268778631)) (node (lf 1026919682362613892) (lf 126458199326806) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 15369674949) (lf 108203214782563847118569510)) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 7449731143) (lf 139104127393965)) (node (node (lf 10268893333) (lf 10200834072) (lf 10268893333) (lf 10268893333)) (lf 3557187621) (lf 9076798001593970114710) (lf 2023651)) (node (node (lf 1318945) (lf 13087604776) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 139103053717661) (lf 9445872510601273245884)))) (node (node (node (node (lf 106662426886276) (lf 1157561459784024256) (lf 106662426886276) (lf 106662426886276)) (node (lf 53330676293649) (lf 15772057652) (lf 53330676293649) (lf 53330676293649)) (lf 4362592287) (lf 1008928926708973726)) (node (node (lf 112710479126669) (lf 3350935) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 131956831289446) (lf 3288670217) (lf 3288670217)) (lf 1630345) (lf 128108608659625)) (node (node (lf 86321931657349) (lf 3408241) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 14027448465) (lf 1974385)) (node (node (lf 981886983818403986) (lf 105563585773596) (lf 981886983818403986) (lf 981886983818403986)) (lf 16577454231) (lf 1794139) (lf 16980549861))) (node (node (node (lf 13221798021) (lf 3326221) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454617) (lf 14227767363) (lf 123708011454617) (lf 123708011454617)) (lf 4362592289) (lf 1859683)) (node (node (lf 927837191354310790) (lf 3260747) (lf 927837191354310790) (lf 927837191354310790)) (lf 483375) (lf 1794255) (lf 16712016041)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783057) (lf 5839151123) (lf 141303419314353)) (node (node (lf 121506840682637) (lf 13087522846) (lf 121506840682637) (lf 121506840682637)) (lf 4228341811) (lf 53332555816989) (lf 17249018101))) (node (node (node (lf 13356032135) (lf 3326235) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 16913031292) (lf 95119098552453) (lf 95119098552453)) (lf 680003) (lf 134705543946405)) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7315365933) (lf 14832738501) (lf 68727060930605)) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (lf 8855301943827497320592) (lf 14832803989) (lf 1007699)) (node (node (lf 86441664369572614550798350) (lf 14362001443) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738221977645) (lf 123709890977949) (lf 14020088513050138345532))) (node (node (node (lf 9731907717) (lf 3309867) (lf 9731907717) (lf 9731907717)) (node (lf 56627600613383) (lf 16644751446) (lf 56627600613383) (lf 56627600613383)) (lf 8412670172895966150788) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 3424613) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 16040730831) (lf 1957999)) (node (node (lf 10268876937) (lf 10201096216) (lf 10268876937) (lf 10268876937)) (lf 7852171285) (lf 14430150809) (lf 2056371)) (node (node (lf 53328528793629) (lf 125355600674856) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 1826911) (lf 1720442135247568958))))) (node (node (node (node (node (lf 155653) (lf 141304224751809) (lf 155653) (lf 155653)) (node (lf 53328528793617) (lf 16644374568) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472877) (lf 53332690001951)) (node (node (lf 10268844169) (lf 3391797) (lf 10268844169) (lf 10268844169)) (node (lf 11342766215) (lf 15772418144) (lf 11342766215) (lf 11342766215)) (lf 12027736546106338197510) (lf 9076843046387410583718)) (node (node (lf 29139004465157) (lf 3408231) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 14966972559) (lf 7584210991)) (node (node (lf 50029859676187) (lf 125354526933016) (lf 50029859676187) (lf 50029859676187)) (lf 846776247694688404) (lf 16711868569) (lf 2007157))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 13087801408) (lf 88521357598865) (lf 88521357598865)) (lf 106115691405471) (lf 1585320401457348688)) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 97318121824393) (lf 2031723) (lf 97318121824393) (lf 97318121824393)) (lf 1712265) (lf 136904835915945)) (node (node (lf 99516339626117) (lf 3539313) (lf 99516339626117) (lf 99516339626117)) (lf 62125695688721) (lf 132505178579089) (lf 13577312605488510992464)) (node (node (lf 33537319477269) (lf 125354795368476) (lf 33537319477269) (lf 33537319477269)) (lf 135251876954262) (lf 8255135771) (lf 16443416757))) (node (node (node (lf 4764803079) (lf 3178773) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (lf 141300197744801) (lf 1876069)) (node (node (lf 44533509398541) (lf 3375445) (lf 44533509398541) (lf 44533509398541)) (lf 1532077) (lf 5436448837) (lf 876643)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 8043744303020015894674) (lf 9445818464107209818288)) (node (node (lf 8117288054694580748428) (lf 126454441230366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845873339) (lf 53332555767837) (lf 8389615707))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413499013) (lf 14227955796) (lf 99517413499013) (lf 99517413499013)) (lf 1859779) (lf 9003074083391570215076)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 15906480269) (lf 139104396091621)) (node (node (lf 2214797335) (lf 126453501706256) (lf 2214797335) (lf 2214797335)) (lf 1482931) (lf 12617996332616565440534) (lf 111830139851395718072385586)) (node (node (lf 105014032031895) (lf 1925155) (lf 105014032031895) (lf 105014032031895)) (lf 68723839311901) (lf 139103322218709) (lf 141304224653501)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777241) (lf 13087703092) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 52232909938719)) (node (node (lf 1155085) (lf 3211577) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 15503909063) (lf 62129454243941)) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 62128917192783) (lf 110620845065368920025317422)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 9002857884217955877012) (lf 1745049) (lf 7852564565))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (lf 12819325087) (lf 1585320401457250336)) (node (node (lf 113809185431687) (lf 3211591) (lf 113809185431687) (lf 113809185431687)) (node (lf 1044931881915957412) (lf 16644964464) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 745551) (lf 132506789388457)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446953) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 85837127663781805736280084) (lf 131951865233436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362510361) (lf 14967070931) (lf 7986798679))) (node (node (node (lf 4765048839) (lf 3375385) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 1597547) (lf 1351717) (lf 1351717)) (lf 869299194305052832) (lf 59930162274341)) (node (node (lf 7674638247921714299016) (lf 3490133) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925307) (lf 6241755205) (lf 1925347)) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (lf 106114751733905) (lf 12544200348022960848916) (lf 1007733)) (node (node (lf 8117414157133615890572) (lf 138549069316126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 92918464454791) (lf 3326247) (lf 92918464454791) (lf 92918464454791)) (node (lf 810742502202318980) (lf 138552693194836) (lf 810742502202318980) (lf 810742502202318980)) (lf 11953868503918561476612) (lf 61029808365639)) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (lf 12684992653) (lf 7449747535) (lf 139104396091565)) (node (node (lf 10330320810210796666888) (lf 138548129792016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466515) (lf 14430134423) (lf 2007251)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570745373) (lf 139103322218653) (lf 9445872513900345000124)))) (node (node (node (node (lf 1204359) (lf 1157563659344281824) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 125356405981236) (lf 35736342700049) (lf 35736342700049)) (lf 1564735) (lf 123710025195679)) (node (node (lf 9887797121270329483268) (lf 3211583) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 1621357445551800360)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 12819226767) (lf 12396716465226540220432) (lf 131407143362735)) (node (node (lf 120409073885339) (lf 10469269532) (lf 120409073885339) (lf 120409073885339)) (lf 12013854871) (lf 16711950489) (lf 16712114405))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938193) (lf 131954281152576) (lf 123705863938193) (lf 123705863938193)) (lf 4362592317) (lf 17248821469)) (node (node (lf 113810124955783) (lf 3162443) (lf 113810124955783) (lf 113810124955783)) (lf 1044931881915941000) (lf 1794253) (lf 16712081641)) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 6107603027) (lf 141303419347153)) (node (node (lf 121508719730843) (lf 92369580261406) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 1810525) (lf 16577781975))) (node (node (node (lf 11208351879) (lf 3244315) (lf 11208351879) (lf 11208351879)) (node (lf 55528894341157) (lf 2031683) (lf 55528894341157) (lf 55528894341157)) (lf 1153027620096835744) (lf 130307497681061)) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 7315496973) (lf 62129722662989)) (node (node (lf 14429642899) (lf 86871082516496) (lf 14429642899) (lf 14429642899)) (lf 7084346957107568115856) (lf 12544308438262509764628) (lf 974931)) (node (node (lf 34636696870935) (lf 548899) (lf 34636696870935) (lf 34636696870935)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 14020088513050675347548))) (node (node (node (lf 11342520455) (lf 3195179) (lf 11342520455) (lf 11342520455)) (node (lf 1026919682631049348) (lf 14362173526) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14295801989) (lf 108203214782563297027211302)) (node (node (lf 29139004465171) (lf 3228003) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 5302181903) (lf 8855504637150434525356)) (node (node (lf 10805780631) (lf 92369177608216) (lf 10805780631) (lf 10805780631)) (lf 3557187605) (lf 15101255893) (lf 2023635)) (node (node (lf 18144022470681) (lf 116559507521576) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472891) (lf 139103053652125) (lf 1720442135784570974)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 131953475846196) (lf 88521357631641) (lf 88521357631641)) (lf 4228341791) (lf 1008928926440472734)) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 89464347790445215167578120) (lf 16644882534) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1712325) (lf 136905372803303)) (node (node (lf 99516339658901) (lf 3441009) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 123709085573265) (lf 62129856946257)) (node (node (lf 981886983952621714) (lf 13087506460) (lf 981886983952621714) (lf 981886983952621714)) (lf 16577257623) (lf 6241869907) (lf 16980549845))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (lf 11806208975238779502624) (lf 6913040483)) (node (node (lf 1187857) (lf 3293515) (lf 1187857) (lf 1187857)) (lf 876591) (lf 1925327) (lf 9150666052579048063144)) (node (node (lf 47830433718279) (lf 3473789) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607919) (lf 14698586323) (lf 141303419117745)) (node (node (lf 121508719763613) (lf 116558836432926) (lf 121508719763613) (lf 121508719763613)) (lf 4228341787) (lf 68725718605909) (lf 17249018089))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 811075) (lf 9003074085041039229124)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 15906480325) (lf 68726792429645)) (node (node (lf 7895918115861830975622) (lf 13087408144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 14295802005) (lf 1007667)) (node (node (lf 86441664369572614550765582) (lf 15033172003) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977629) (lf 139103053766869) (lf 114852565098911132447113276))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 92919001325701) (lf 92919001325701)) (node (lf 10846892702916925472774) (lf 138552827412566) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1630279) (lf 127008828350631)) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 14966972615) (lf 7584211047)) (node (node (lf 720660063086346376) (lf 13087473688) (lf 720660063086346376) (lf 720660063086346376)) (lf 93091568025196665124454420) (lf 1843415) (lf 1859795)) (node (node (lf 18144022437905) (lf 126455112319016) (lf 18144022437905) (lf 18144022437905)) (lf 106115557138605) (lf 53332690034775) (lf 1720439936224313406))))) (node (node (node (node (node (lf 155655) (lf 141304224686305) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 138549740404776) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 6510338127)) (node (node (lf 11342585993) (lf 3424565) (lf 11342585993) (lf 11342585993)) (node (lf 15503532199) (lf 131956428636256) (lf 15503532199) (lf 15503532199)) (lf 14430101703) (lf 9076870068535266164902)) (node (node (lf 46731190509573) (lf 3424615) (lf 46731190509573) (lf 46731190509573)) (lf 7449468943) (lf 16040714383) (lf 7449927759)) (node (node (lf 10404369013426366930962) (lf 126454038577176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1098981675319574692) (lf 1843413) (lf 8389566565))) (node (node (node (lf 4630814725) (lf 3260675) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 116561118134336) (lf 106113677910169) (lf 106113677910169)) (lf 12953575599) (lf 12986944728738600452128)) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (node (lf 128104984289447) (lf 2031851) (lf 128104984289447) (lf 128104984289447)) (lf 1908873) (lf 15638257833)) (node (node (lf 117108525670533) (lf 3359091) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 16175079633) (lf 13577312605488510992432)) (node (node (lf 51131384602653) (lf 126454307012636) (lf 51131384602653) (lf 51131384602653)) (lf 135252682260630) (lf 104576584825608357357961242) (lf 2023543))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 15302418532) (lf 319523) (lf 319523)) (lf 106115557105825) (lf 59930162520133)) (node (node (lf 97317584773261) (lf 3391829) (lf 97317584773261) (lf 97317584773261)) (lf 1925293) (lf 6241787981) (lf 1007723)) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (lf 106114751766673) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 15771877406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325083) (lf 68725987057741) (lf 8389615675))) (node (node (node (lf 22541666164741) (lf 3522847) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229502117) (lf 15772319828) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 9003074085041038983332)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 1677910025) (lf 9664552976) (lf 1677910025) (lf 1677910025)) (lf 12550840499) (lf 12618104422856248672278) (lf 2023669)) (node (node (lf 122608365592731) (lf 16107044899) (lf 122608365592731) (lf 122608365592731)) (lf 33538661785629) (lf 123709890928797) (lf 141304224522429)))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 1106053) (lf 1106053)) (node (lf 35736342732817) (lf 116560312827956) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 6376087583)) (node (node (lf 15944059559941) (lf 3326265) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338427527) (lf 15772450916) (lf 127005338427527) (lf 127005338427527)) (lf 15503777927) (lf 57731273498665)) (node (node (lf 83418980840616371454885892) (lf 3211625) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 53331750412305) (lf 132507192058063)) (node (node (lf 120407194837147) (lf 16644243480) (lf 120407194837147) (lf 120407194837147)) (lf 1098981675319459988) (lf 16711852185) (lf 7852564533))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 126456722931776) (lf 88521223381137) (lf 88521223381137)) (lf 12819226783) (lf 1585320401323032608)) (node (node (lf 96217938927759) (lf 3227975) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12175328519692063703106) (lf 16712016101)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695639569) (lf 8855446076609906966672) (lf 141303419363565)) (node (node (lf 85837127663781805736230924) (lf 16644276252) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3557105689) (lf 14967070875) (lf 16712130791))) (node (node (node (lf 10134560903) (lf 3408153) (lf 10134560903) (lf 10134560903)) (node (lf 29139809902597) (lf 1925315) (lf 29139809902597) (lf 29139809902597)) (lf 1153027620231151792) (lf 107598678076773038304280644)) (node (node (lf 7674638256168252850316) (lf 3539285) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128655344124076) (lf 7315497029) (lf 2056427)) (node (node (lf 14429659287) (lf 3539327) (lf 14429659287) (lf 14429659287)) (lf 132504104607913) (lf 12544308438262509879316) (lf 958563)) (node (node (lf 1302559) (lf 11274616867) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 51132995575837) (lf 16980598971))) (node (node (node (lf 9731907719) (lf 3375401) (lf 9731907719) (lf 9731907719)) (node (lf 1026919682631073957) (lf 123159664394326) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11953940561512599404548) (lf 108203214782563847118798918)) (node (node (lf 15944596496403) (lf 3490145) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 5436465167) (lf 139104127590605)) (node (node (lf 88520954929301) (lf 85772107743256) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 14967038151) (lf 2007219)) (node (node (lf 8191210140627843104910) (lf 105564391079976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 95507501207548606221221916) (lf 139103053717709) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597575) (lf 1157563659344150720) (lf 1597575) (lf 1597575)) (node (lf 53328528744465) (lf 126455917625396) (lf 53328528744465) (lf 53328528744465)) (lf 4362592315) (lf 123710025097375)) (node (node (lf 86321394720901) (lf 3244351) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663461) (lf 15435915366) (lf 26940786663461) (lf 26940786663461)) (lf 1630405) (lf 136904835916005)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 15101206735) (lf 1080995317913600174)) (node (node (lf 102815008776339) (lf 92369446043676) (lf 102815008776339) (lf 102815008776339)) (lf 12819161239) (lf 2039961) (lf 16712114389))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454621) (lf 16644571200) (lf 123708011454621) (lf 123708011454621)) (lf 35738356260897) (lf 15101304993)) (node (node (lf 113811198828687) (lf 3195211) (lf 113811198828687) (lf 113811198828687)) (lf 385069) (lf 1925325) (lf 136905372803241)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 5704933395) (lf 141303419347121)) (node (node (lf 88521223348365) (lf 98966650126366) (lf 88521223348365) (lf 88521223348365)) (lf 4228358203) (lf 53332555817045) (lf 2023655))) (node (node (node (lf 11208417415) (lf 3277083) (lf 11208417415) (lf 11208417415)) (node (lf 55528894275589) (lf 2031811) (lf 55528894275589) (lf 55528894275589)) (lf 565315) (lf 130307766132901)) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 15906513101) (lf 62129722662957)) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (lf 8855301943827497320616) (lf 14295916693) (lf 974899)) (node (node (lf 86441664234464075638292494) (lf 1597475) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 14020088513050675347516))) (node (node (node (lf 84122371432581) (lf 3244331) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 15772336214) (lf 1368103) (lf 1368103)) (lf 15369543813) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 7449731087) (lf 9298240007368015970476)) (node (node (lf 10268893321) (lf 98966247473176) (lf 10268893321) (lf 10268893321)) (lf 33538661834773) (lf 1761493) (lf 2023603)) (node (node (lf 18144022470673) (lf 117659019165736) (lf 18144022470673) (lf 18144022470673)) (lf 103916399665309) (lf 9298167940976811344076) (lf 1720442135784570942)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631633) (lf 16644472884) (lf 88521357631633) (lf 88521357631633)) (lf 4228243487) (lf 1843297)) (node (node (lf 918828891648401540) (lf 3408193) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 1908933) (lf 16175145191)) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 16174948557) (lf 62129856913489)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (lf 104465551376534) (lf 8255152219) (lf 16980549813))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 8264866511433774596240) (lf 14362001475) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 106993846205060452603936802)) (node (node (lf 44531361898505) (lf 3342667) (lf 44531361898505) (lf 44531361898505)) (lf 483363) (lf 1794243) (lf 1925227)) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849681) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 121506572181645) (lf 117658348077086) (lf 121506572181645) (lf 121506572181645)) (lf 8254873627) (lf 51133398294557) (lf 1153058410315284712))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 123159530176596) (lf 99517145063557) (lf 99517145063557)) (lf 1614019) (lf 9003074085041039229092)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 13758931085) (lf 68726792429613)) (node (node (lf 1253401) (lf 116557896908816) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 9003002017000365523092) (lf 811091)) (node (node (lf 88521357615255) (lf 15301640227) (lf 88521357615255) (lf 88521357615255)) (lf 68723839311925) (lf 121510733455517) (lf 141304224768237))) (node (node (node (lf 10268778629) (lf 3211569) (lf 10268778629) (lf 10268778629)) (node (lf 11745435815) (lf 125359358771296) (lf 11745435815) (lf 11745435815)) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 3506533) (lf 29138736029701) (lf 29138736029701)) (lf 3154436111) (lf 16040714439) (lf 62129856897103)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 16711950551) (lf 1859763)) (node (node (lf 35736342749209) (lf 11275165736) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 6510338139) (lf 14093861976347205419070))))) (node (node (node (node (node (lf 286727) (lf 141304224686273) (lf 286727) (lf 286727)) (node (lf 18143888220177) (lf 105565196386356) (lf 18143888220177) (lf 18143888220177)) (lf 103915996946589) (lf 6510338079)) (node (node (lf 11342651529) (lf 3506485) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774343) (lf 16644833376) (lf 127004935774343) (lf 127004935774343)) (lf 15503843527) (lf 9076870067985174806694)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 8781650092566125265038) (lf 7449927727)) (node (node (lf 10404369013426501148690) (lf 10201423896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1098981675319574676) (lf 16711950549) (lf 8389566549))) (node (node (node (lf 9463472261) (lf 3293443) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910161) (lf 117660629778496) (lf 106113677910161) (lf 106113677910161)) (lf 12953575583) (lf 1585320401457348640)) (node (node (lf 9961593105863934074886) (lf 3178821) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 128104984289445) (lf 16912449643) (lf 128104984289445) (lf 128104984289445)) (lf 1044949476048404616) (lf 136905372803301)) (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 15101206673) (lf 13577312605488510795824)) (node (node (lf 85835946946058649289785356) (lf 10469859356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1107989973884518550) (lf 14967087323) (lf 974951))) (node (node (node (lf 2617434119) (lf 3211543) (lf 2617434119) (lf 2617434119)) (node (lf 417827) (lf 15436636262) (lf 417827) (lf 417827)) (lf 141300197728433) (lf 59930430971973)) (node (node (lf 6493974569610265067656) (lf 3424597) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 7315529805) (lf 1941739)) (node (node (lf 87421443301511) (lf 3441023) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607917) (lf 51132995510293) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939724) (lf 131951999451166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16845889723) (lf 53332555702301) (lf 1007707))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 1892455)) (node (node (lf 14161240211) (lf 3408225) (lf 14161240211) (lf 14161240211)) (lf 11611185293) (lf 5436465223) (lf 132507057823917)) (node (node (lf 2214797333) (lf 15771762704) (lf 2214797333) (lf 2214797333)) (lf 12148170899) (lf 12618104419007622332438) (lf 2056437)) (node (node (lf 7010483411371519295630) (lf 2031651) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570810925) (lf 139103322218701) (lf 9445872513900345131228)))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 117659824472116) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401697964) (lf 6376054863)) (node (node (lf 24740957921293) (lf 3178813) (lf 24740957921293) (lf 24740957921293)) (node (lf 15503515783) (lf 131956697071716) (lf 15503515783) (lf 15503515783)) (lf 127008023109831) (lf 62129454243881)) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 12819259559) (lf 2040033) (lf 7852433461))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893785) (lf 12885778496) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299262110) (lf 15101321437)) (node (node (lf 113810124972175) (lf 3293511) (lf 113810124972175) (lf 113810124972175)) (node (lf 1044928033423917192) (lf 16913465468) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695949) (lf 136904835899561)) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62126769446929) (lf 1728595) (lf 132507192107217)) (node (node (lf 121506840682651) (lf 138548935098396) (lf 121506840682651) (lf 121506840682651)) (lf 4362412057) (lf 14698569883) (lf 16712130775))) (node (node (node (lf 11208302727) (lf 3424537) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 16107044931) (lf 55528894308389) (lf 55528894308389)) (lf 1153027620231151776) (lf 107598678076773038304280612)) (node (node (lf 7674638256168252850312) (lf 3359063) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 5167947789) (lf 1941613)) (node (node (lf 10671546515) (lf 83572547584016) (lf 10671546515) (lf 10671546515)) (lf 132503030800529) (lf 12544308434414017740820) (lf 958547)) (node (node (lf 18144022454295) (lf 12080021539) (lf 18144022454295) (lf 18144022454295)) (lf 35738222026781) (lf 68725718556701) (lf 1135045110511911098))) (node (node (node (lf 92919001325703) (lf 3522857) (lf 92919001325703) (lf 92919001325703)) (node (lf 1026915284316102788) (lf 125358687682646) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15369609413) (lf 108203214782563847118798886)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 6375989319) (lf 139104127590573)) (node (node (lf 84122774184073) (lf 86871619387416) (lf 84122774184073) (lf 84122774184073)) (lf 4094074931) (lf 14430036119) (lf 2056439)) (node (node (lf 8191210140627843072142) (lf 11274838056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187765) (lf 121510330736797) (lf 9335178535360133824700)))) (node (node (node (node (lf 1597587) (lf 1157563658807279808) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 12080472116) (lf 53330676293657) (lf 53330676293657)) (lf 4362592303) (lf 1008928926708973774)) (node (node (lf 95118293082253) (lf 3309887) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782921) (lf 15772467302) (lf 2751782921) (lf 2751782921)) (lf 1908935) (lf 15638257893)) (node (node (lf 117110136283283) (lf 3375473) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715618958) (lf 16174948559) (lf 1076488969238724782)) (node (node (lf 120409073901723) (lf 98966515908636) (lf 120409073901723) (lf 120409073901723)) (lf 16577454247) (lf 1117015867253227672) (lf 16712114357))) (node (node (node (lf 13221666949) (lf 3227913) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 138551351017536) (lf 106113677861009) (lf 106113677861009)) (lf 4362592305) (lf 9445746397716005126304)) (node (node (lf 927837190414786694) (lf 3244363) (lf 927837190414786694) (lf 927837190414786694)) (lf 385059) (lf 1695939) (lf 16175145129)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 6107619411) (lf 132507057660081)) (node (node (lf 121506840682645) (lf 105563719991326) (lf 121506840682645) (lf 121506840682645)) (lf 4094124059) (lf 68725987057755) (lf 2023639))) (node (node (node (lf 13355901063) (lf 3293467) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 16912449603) (lf 99517413531813) (lf 99517413531813)) (lf 581699) (lf 130307497435301)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (lf 3020201997) (lf 14027432077) (lf 68727060930637)) (node (node (lf 14429708439) (lf 98965710602256) (lf 14429708439) (lf 14429708439)) (lf 8855234388183685070992) (lf 14832804037) (lf 1007715)) (node (node (lf 86441664369572614550798358) (lf 14227767331) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 123709890978005) (lf 14020088513050675216444))) (node (node (node (lf 92918464454789) (lf 3260715) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 10805780629) (lf 105563317338136) (lf 10805780629) (lf 10805780629)) (lf 4094074901) (lf 16711868629) (lf 2056419)) (node (node (lf 35736342749213) (lf 123156577386536) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 8265136760400524181660) (lf 1720442135784439870)))) (node (node (node (node (lf 2483134469) (lf 3195139) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910173) (lf 138550545711156) (lf 106113677910173) (lf 106113677910173)) (lf 11732417495893935505438) (lf 53332690051153)) (node (node (lf 918828892453732493) (lf 3440961) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 92919941079177) (lf 16107044971) (lf 92919941079177) (lf 92919941079177)) (lf 1613961) (lf 132506789404841)) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622097) (lf 14027432081) (lf 62129856716849)) (node (node (lf 51129237069845) (lf 117658213859356) (lf 51129237069845) (lf 51129237069845)) (lf 135252682358950) (lf 6241869851) (lf 16443547861))) (node (node (node (lf 1006706695) (lf 3326223) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624773784) (lf 14362894422) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 141300197744829) (lf 15504023779)) (node (node (lf 44533509398543) (lf 3178833) (lf 44533509398543) (lf 44533509398543)) (lf 10994736881380318609442) (lf 1925339) (lf 893035)) (node (node (lf 47830836371463) (lf 3539325) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766697) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 121508719730829) (lf 123155906297886) (lf 121508719730829) (lf 121508719730829)) (lf 12819341499) (lf 53332555767885) (lf 2056315))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 13745036271623) (lf 13745036271623)) (node (lf 125906229469349) (lf 125358553464916) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 8707908163813707907236)) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 18143619768341) (lf 117657408552976) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 1761367) (lf 811059)) (node (node (lf 105014166282391) (lf 15435874339) (lf 105014166282391) (lf 105014166282391)) (lf 35738221912093) (lf 139103053766813) (lf 141304224768189))) (node (node (node (lf 11342520453) (lf 3309873) (lf 11342520453) (lf 11342520453)) (node (lf 96218610196615) (lf 126458870415456) (lf 96218610196615) (lf 96218610196615)) (lf 56630687883271) (lf 9076870068535266394310)) (node (node (lf 46730922074117) (lf 3539301) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 13893165199) (lf 62129856897071)) (node (node (lf 17044376608787) (lf 117657945423896) (lf 17044376608787) (lf 17044376608787)) (lf 103915996995733) (lf 2040023) (lf 1728691)) (node (node (lf 53328528793625) (lf 15771959336) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472885) (lf 53332690001999) (lf 141304224751857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac623e85ff0ac1 0xe761ce87750749 0xe96427892d11d1 0xe0e1c1876d0719) (w 0x2ace0918263080e 0xe0a55ac3630741 0x1fda55bc12304ba 0x14c42b24ab98f82)) (q (w 0xb9417381c09577 0x1f4c3ac8548957b 0x1d4c3ac87f6957f 0x1e3c1c38a1c9583) (w 0x1a942534ac38f06 0x23de49b88f6958b 0x1d4c2b14ac79232 0x137404e45638ad2))) (q (q (w 0x1fc43b387ec8ad3 0x1fc630185628fdb 0x233a564c3fd070d 0x24dc49a4acb9286) (w 0x1f4c567c8e7159b 0x1b6c2e28ad18c4e 0x137426c81c895a7 0x184032800a95ab)) (q (w 0x197c3b4866480c3 0x13842d384c08cbf 0x1a022d3c1c1038a 0x1fd2332c7750efa) (w 0xf040cd4ad78df6 0x212a56cc1c30396 0x1d842b24adb9596 0x250c4a04add8eaa)))) (q (q (q (w 0x1fdc570c93315bf 0x1f043d486110fae 0x2b963b2838695c7 0x1c8c3e98acd1231) (w 0x1fc609c87f09233 0x1fea573c7570ff9 0x2aba574c8351282 0x28a2575c7970f3a)) (q (w 0x28da576c8031002 0x2bbe5768a89101e 0x2abc51a88090fcd 0x10a41664af1950e) (w 0x18ec3364af38846 0x2bde2c48a0c95eb 0x16245124af9943a 0x29a257eca3515f7))) (q (q (w 0x2c062ca8aff8b16 0x2634581c58912f9 0x2a1a583cb01160b 0x2c2e2ca8b098b22) (w 0x2634586c58f1301 0x24dc42d4b0f9616 0x2ba444d485b91ce 0x2c464a188c295d3)) (q (w 0x8ac51a4b13919e 0x19b258aca871392 0x250c4724ae795ce 0x18ac58cc941162f) (w 0x20d449287629637 0x20d44a087f6924b 0x241c48f88d4963b 0x2c864a387fc963f))))) (q (q (q (q (w 0x239c591c9371189 0x260c356898c964b 0x2ca6371865a964f 0x233a595c6b10cb5) (w 0x2cb62b08b17962e 0x61a476c8ef11d9 0xe821dec5a3077a 0x1f043f945a38f6e)) (q (w 0x2cc649688c6965f 0x15460d6855110ba 0x18b242ec7590fe5 0x2cce462882d11ce) (w 0x152a59ac7c10fe9 0x2a341664b378a62 0x24ca59cc25704be 0x211c0a04b3b9286))) (q (q (w 0x2cf610d81e6908f 0x267259fc2570599 0xb325a0c9970242 0x165450e4b43867e) (w 0x2d1e1a68452968b 0x1f0451987ff146d 0x2d263fd87f70df6 0x24045a5c943122d)) (q (w 0x1e5c3c88a1e969b 0x28740908a68969f 0x2d4e37187ec96a3 0x2d563b687790fd1) (w 0x2d5e3c8879b14d1 0x22ea5acc74b0fed 0xafc256887911c6 0x1e743c88a1c96b7)))) (q (q (q (w 0x2d7e1b3838696bb 0x45c00c4b61822e 0x2d9620983a096c7 0x1e745b3c3ff0fd5) (w 0x152c3a7855296d3 0xafc415887a8a97 0x2dae141839c90f7 0xdac1d04b6d884e)) (q (w 0x102c3ce87ea96df 0x2dce3e682cc96e3 0x2d0408d811d1419 0x2dd63b683a29683) (w 0x21225bbc363070d 0xb7416648499056 0x220e49b888296f3 0x1fb25bdca550031))) (q (q (w 0x29e25bec5f30dd2 0x23225bfc5810b2a 0x19442a788fb123e 0x2e0e3da86849703) (w 0x102c1c34b85850a 0x2e2613e839c970f 0x1b4437d868b1231 0x2ccc2a94b8b8f82)) (q (w 0x2cce47788ca8aa7 0xaca5c6c5c1131d 0x1b3c3f64b8f869a 0x2e4e4a189009723) (w 0x1cf25cac7c70fed 0x1dfc1d14b978dc6 0x1d6c3fb4b998ee6 0x2e762ef84c09737)))))) (q (q (q (q (q (w 0x250243cc879057d 0x2e7e3fa8b4b9696 0x2e8635282870561 0x6462a081910b61) (w 0xaca2a0c3430565 0x11425d1c33f04ae 0xd0c3a34ba5869a 0x26e400c4ba78dd6)) (q (w 0x2ea62e481ac9373 0x1cfa5d5c7b70745 0x2eb635b82b305d2 0x2e1e1b1879d170d) (w 0x2ebe35b834d0561 0x2ec6117840508a5 0x2d8a5d9c92d1271 0x17243eb4b638252))) (q (q (w 0x2ede49c87d6976b 0x1f525dcc7c10fad 0xc1c2254bbb95c2 0x11c43304bbd861a) (w 0x2f063008560977f 0x234a5e1c20512dd 0x2f1e4a38bc5925a 0x24ac4104bc98ac2)) (q (w 0x2f3600588751797 0x196c33082e90de9 0xb8c17482b2979f 0x10241664bd18dea) (w 0x2f561d4897497a7 0xe1c5e9c3f717a5 0x2c5e588b697af 0x24d43eb4bcb895a)))) (q (q (q (w 0x2b3c3eb4bd9905a 0xe225eec62d17b7 0x98c1c44b3f967e 0x2f8649588b697bf) (w 0x2f025f1c3630711 0x20d44678be58f52 0x103414582cc97cf 0x10341664be987f2)) (q (w 0x17cc5ce43f987f2 0x1bc401b84e4973b 0x37426082cd0032 0x72c0e3818d0316) (w 0x642378cb9d07f2 0x25426080190f96 0x6465ce86f10132 0x18ac378cb190fed))) (q (q (w 0x20a25cec4190c0e 0xd9c07448299056 0x10ac17282cc9057 0xd8c55a8389070e) (w 0x48c089801897d7 0xda43c04bed870e 0x252c476862297df 0x2fce565893297e3)) (q (w 0x1fca5fac61d102d 0x251c31187d30e36 0x20d441788e51266 0x17042b088cf11a6) (w 0x1ea430087c10f0e 0x2fde2988803131e 0x2fd25fcc8ef11ad 0x122c4bf898b17ee))))) (q (q (q (q (w 0x2fd623d858912fa 0x25b44b7828b0321 0x7c41088205129e 0x188c31385090a22) (w 0x18044c4805908be 0x44c5af419192fe 0x2fee0898b8696bf 0xda41664bfd97aa)) (q (w 0x30060918b8697ff 0x25cc5fe801917aa 0x6442e1896d050a 0x1584467883511ca) (w 0x25dc5fa87a90c02 0x16422f898b17ee 0x122c4bf8531090e 0x64623d858912fa))) (q (q (w 0x189c3eb84351571 0x20bc4728933128e 0x158446788d3106a 0x1f043c385c1086b) (w 0x25dc4c787a90c02 0x14c40c8880d0ffe 0x25f423d848b12fe 0x1ea421a41918b12)) (q (w 0x17043c387c10a62 0x2f56245897e886b 0x1ffc4bb898f086a 0x16244be847b101a) (w 0x1f4a5fac1910bf2 0x2fa42d34bfd8f82 0x3ac0f8821112da 0x230c472854d0c4e)))) (q (q (q (w 0x16b42b088cf106a 0x187422f86170f52 0x64427d85f91312 0x25fc5fb89770a62) (w 0x25f45fa898b0916 0x25d22d3c47b0b12 0x169c40b45ad956a 0x122c4bf8bf70c3a)) (q (w 0x16244be8bf51316 0xd8c3c045a788f6 0x157c30b85ab0f96 0x2fa42b6897e97d3) (w 0x1e3c3c38975131e 0x6425f4c4fb0f06 0xea42d6456d8ada 0xa141c7839312e6))) (q (q (w 0x185c2d587cb0f02 0x1e4440189770ada 0x2fa42d385c1131e 0x18743d6819109f6) (w 0x6462c4897d0cf6 0x1e3c2e181070a99 0x13ee3d687bc871f 0x169e0c8856d8cee)) (q (w 0x15241ba86450ec5 0x1f043eb87d30a9a 0x1e4c4c789830b82 0x230c3c785a70f22) (w 0x249c46788351266 0x1ea42b088d1105a 0x25f4298847b0c02 0x1e5c3de45a78b12))))))) (q (q (q (q (q (q (w 0x1eb42d389750b57 0x113a0c8c1910cee 0x6445ea45a78842 0x16b659686268323) (w 0x1532596cb250c4d 0x2f6c3134bd58a62 0x2fa658b862697b7 0x2bca428c83310a1)) (q (w 0x87c22984510802 0x2fde288862a97eb 0x28341d6828513e5 0x1ef43cb87951807) (w 0x30160c886770f5a 0x18b2603c0fb132d 0x2cc449c4c098a12 0x1f5c3ac854c9817))) (q (q (w 0x20c449c88cb181b 0x20c64428887105e 0x221641188210015 0x1532418c7871061) (w 0x196a465c82f118e 0x1b445378c0f8f26 0x2c4c5e04c118d9e 0x304e29887a90a9a)) (q (w 0x305618683070899 0x1cf260bc3ad0321 0x1e4c3de4c198a12 0x305c24589f49837) (w 0x1e1c23d81011826 0x64460282850b82 0x1d1426a86f6982f 0x62c0f54c1d8e7e)))) (q (q (q (w 0x23940b38626983f 0x304c5e088cf106a 0x2f0629887a90c02 0x11ec3cb848b141e) (w 0x1f5a610c5c10f0e 0x304453b4c238796 0x180430389bc9823 0x305c61087bc984b)) (q (w 0x64433b87ad180a 0x245643d8914980b 0x1f4a60bc6cf0e81 0x2ffc1d04c27899a) (w 0x3ac2a54c298516 0x30b61b183849857 0x21ba617c3c70f01 0xa04166486f9066))) (q (q (w 0x1b444068a1a9863 0x1fd2619ca13140e 0x62c0e34c358826 0x20ce4198888986f) (w 0x1f4a444cbcd057d 0x9946164bcd8d9e 0x21d643a82be9873 0x30ee3e98c0b0a99)) (q (w 0x193261ec7590fa5 0x22dc2564c3f8eae 0x310e1f782cc9883 0xe0a622c3fd16ed) (w 0xb32623c6510496 0x2cfa624c40707ea 0x2cfe36687790786 0x2472625c7590fad))))) (q (q (q (q (w 0x3136475891d923e 0x16c2627c62d0e56 0x1e442b64c51831a 0x314e07d89aa8adb) (w 0xe1a62ac035070d 0x1ffc3de4c5785ca 0x1e4440187bc98b3 0x301e0808c0698b7)) (q (w 0x317641688c50a95 0x153a62fc6ef0cb9 0x82c4cc4c6188ca 0x206c0054c63842e) (w 0xa14502481b903a 0x31965a7881d875a 0x2fb2633c4270895 0x2f925f6c3631892))) (q (q (w 0x170c3134c698a62 0x31b6105862698d7 0xa2c5f689af0b86 0x207450f8aa90c02) (w 0x20745f388e4903b 0x64402c847b08be 0x31942458a7b0a62 0x180421a481d8322)) (q (w 0x2f9e09a8562886b 0x319609a84131569 0x1522637c28b17d9 0x112a638cc0f08ca) (w 0x14d40304c73844e 0x4d4410854d02d6 0x20bc55a8823118e 0x12b449c8427116e)))) (q (q (q (w 0x181c28787d3137a 0x18b460884e90bfa 0x82c07d84950c4e 0x31bc53b899f0f82) (w 0x289c507880d1842 0xa144fa83af075a 0x1eb422f884d11ce 0x1e1c33d867700b2)) (q (w 0x28f440e8c050b82 0x122c53a8a7313b2 0x125460840618322 0x289c40687c10fa6) (w 0x19ec33b89f5075e 0x17043c3848b0322 0x20b449a881d180a 0x17045e0828500c2))) (q (q (w 0x64423d881d0f0e 0x281c5f6899880c3 0x189c10b820b1462 0x180422f8bc10f1e) (w 0x2f94467883511ca 0x281a33dc47b0a62 0x28c44cc83ad18de 0x265240ec28513da)) (q (w 0xebc4ff89eb18de 0x2076142881d0756 0x289c410c3af13e9 0xa2c40e85c30cf6) (w 0x200c02c845f050a 0x1e4433b87ad0f7a 0x19ee496884e8cef 0x6240ec3690791)))))) (q (q (q (q (q (w 0x2f92411cbfb1802 0x182416c60117d2 0x1860c8848b0cee 0x19de245858914b5) (w 0x2f942b18c651581 0x20be30088cf1282 0x289414283af13e5 0x644030856d1006)) (q (w 0x22de1b18bd68adb 0x189a2b6c5890ad9 0x11dc33048c791ca 0x2f061d78afc926b) (w 0x231a5ebc6010c4d 0x267441a820b0b92 0x11ec22f8c6f105e 0x1e5c0c880590f5a))) (q (q (w 0x1624535860114ca 0x19da2b6c0610ada 0x184601856d00c2 0x6240e240618322) (w 0x15b604b80cc8323 0x19de2b18b170c55 0x27d2417c3490199 0x62407448358c02)) (q (w 0x27b25f6c115118f 0x23945eb4c03850a 0x1f625ebc20b0b92 0x162403047d98f82) (w 0x30162e1899480c3 0x304a030c59500c1 0x26ba608c78f0b86 0x41c6084c218b86)))) (q (q (q (w 0xfa40fc8bda9823 0x1b443e94c658f12 0x1c2c124891498df 0xdd427583030ec6) (w 0x1afc16c871b07aa 0x1f5c31187f31572 0x23944a389290fa6 0x250c49688ef1266)) (q (w 0x304c46788d311ae 0x1e243d4853118d2 0x235e30085c10f82 0x23be36c83e70fa9) (w 0x158205bc30f016d 0xfec62149158eb2 0x31de172841098eb 0x150a63cc719102d))) (q (q (w 0x2d2c3924c7b81ca 0x1c0c18e8c7d8fe6 0x184420c87f6863b 0x32060a483a098ff) (w 0x310a641cc0b0fad 0x9ba5efc38717be 0x114c0918c4385ba 0x8d41fe8387070a)) (q (w 0x2e7e5cf8724990b 0x994642cc850259 0xe1c616803501b6 0x321e1b18c75059a) (w 0x1b2c5268c7b0f01 0x321c63dc6cd097e 0x1084212857d0b0e 0x32261b187b1101e))))) (q (q (q (q (w 0x322e2b3875d0cd9 0x1144227833918e9 0x323e06d812c991b 0x1fa43bc82dd0709) (w 0x2b6c0b54c9185c6 0x66405a81ec95b7 0x17842eb862f0982 0xe416383fd0aba)) (q (w 0x2d8c1c48bdf070e 0x2eda0ccc0190456 0x320c2a641ed925a 0x1f042f0c5cf0baf) (w 0x2abc5dbc7870c5f 0x2f7e07d83cb07fe 0xd8c616803515c9 0x2b40674c838eca))) (q (q (w 0xff45ef89ac9927 0x29a42988c8317bf 0x1d943b980190332 0xe741cf814f02aa) (w 0xd8c52a8aa5084e 0x184446885648333 0x3ec2a688c5126e 0x2abc4d687870b9e)) (q (w 0x14c409c83ff07fa 0x325637d87f2918b 0x251c5578aab0f82 0x113c49688091022) (w 0x4b42b2823511a6 0x2b9464180db0c22 0x1eac1b1839d073e 0x16cc55c8af09907)))) (q (q (q (w 0x3ac548878b0a9a 0x30b41c382e904ca 0x2bc61b187650ede 0x321a64bc5cf0a99) (w 0x2ae45578aeb1012 0x230c4a38af10746 0x233c4698943125a 0x109416686110aca)) (q (w 0x231464184130842 0xa4c30e85450a62 0x1eac1b18aa502ba 0x28d40cc89c90272) (w 0x25a429380ca95e3 0x76c02e80670146 0x24b4425886302d6 0x28e46788d31286))) (q (q (w 0x2aac40885250e85 0x2d6a467c6f90df6 0x1c920c0c1810306 0x25043688943122e) (w 0x20443fd8aaf1556 0x2d2c3944c839012 0x29a264dc7f31933 0x327e5788c9d8b0a)) (q (w 0x163c1d68a1d1536 0x328e2bd8a789943 0x251a650c58f1942 0x2f1c3fe4ca5925a) (w 0x1f0453486f91576 0x1da457587a30d0e 0x16146434ca78f52 0x1be455286891906)))))))) (q (q (q (q (q (q (q (w 0x145429287149953 0x12bc40887148a2b 0x129c2c28479190e 0x29545528ca90a2a) (w 0x7ec05145159522 0x29a40658abb12d2 0x2aea0fdc5850942 0x7ec34240a38146)) (q (w 0x3402680510a2a 0x57407580db02b6 0x30b417382dd0f52 0x109c4e48611194e) (w 0x104c149857b14f2 0xb3463a83a3026a 0xe7c2108aa5084a 0x99451a83630f6a))) (q (q (w 0x18446538c2d070e 0x31d4166857b14f2 0x109c21084251392 0xe8c1cf81350826) (w 0x28d450e83630f6a 0xb0c1aa41fb954a 0x10ba28ac309085e 0x1a0a643c2c10586)) (q (w 0x329e3d686950c7e 0x56a654c4250599 0xe7a655c00f001a 0x2ecc47c4cad8eda) (w 0x32842c781fa9767 0x315461641fb875a 0x2dea650c36318ab 0x19d43a34caf82a6)))) (q (q (q (w 0x1d5c3e946758e86 0x32ce2c78ca29963 0x24b465ac9471571 0x32e655d8cb791a6) (w 0x1ea457587a314d2 0x202455c8aae9977 0x7c44968453128e 0x29a455d80a311a6)) (q (w 0xb9c16e80eb0b0a 0x184465d8c2d070e 0x272416681390f52 0xc34213842118ea) (w 0x28741b18aa50826 0x173c61d4cbd875a 0x1b443e08cbf81f6 0x204411a8aab135a))) (q (q (w 0xb74548844d0896 0x2b0c57587a104de 0x56c06d83870706 0x26b2561c15d1956) (w 0x1b441e4818b197e 0x1e841318a91059a 0x2a941c383830ece 0x1b4461d4cbf8f0e)) (q (w 0x26b43d085cf1522 0x3ac01a8123185a 0x2aac3c387c1197e 0x2dec4048811155e) (w 0x8ac0a7844f177a 0x2b0e02a83631586 0x32fe3c380fb0c5d 0x157c2988bdf1585))))) (q (q (q (q (w 0x2b0e1b183a1146a 0x1302660c293193a 0x64c064851b0a42 0xd5c16683c90362) (w 0x113c225881105ba 0x30b41c3812d046a 0x13c029828918ea 0x64e1b18013001a)) (q (w 0x2c4e55d8b130a99 0x4e430887870b9e 0x8d458a8aaf135a 0x30545de80eb1012) (w 0x14c451a861d070e 0x64c1488bdf1987 0x1ed42c28a690a62 0x33043b2876f0f4a))) (q (q (w 0x28d450e8363197a 0x5741498aa514aa 0x64e65981fb075a 0x7ee1ff8aa918e9) (w 0x1ef252ac1391395 0x10041664bdf8d42 0x21440b54cbd87e2 0x64e2c78192998b)) (q (w 0x19bc3ea8b3b1201 0x159a480c63b0da2 0x2402338c671163e 0x9bc1c249018f0a) (w 0x114a59dc2c306ca 0x2d8c1c34cc7846a 0x15c02c83a29993 0x36c01a8b7a9997)))) (q (q (q (w 0x33361b18387185a 0x72a27ec4fd0e29 0x184465d4ccf85ce 0x1c143838b5a9977) (w 0x334e2b78a7899a3 0x272463a8ccd1976 0x104c2138425026a 0x332c552839f0746)) (q (w 0x159a66ac58f06c6 0x272409c8611196e 0x2b0c2988413084e 0x1e8c6644cb78f52) (w 0x31d453c8cb714d2 0x117c23d828b0916 0x32de1b18ccb154a 0x16145348ac319a5))) (q (q (w 0x32dc1488425156a 0x163c1b18ccb0526 0x28a65bc19319aa 0x18440f982e705ba) (w 0x272416687a90272 0x104c213842114f2 0xa4455a8a690916 0x33344d680eb16c6)) (q (w 0x208c1c38c2d182a 0x2abc575880907fe 0xa4c6658cd5196e 0x163c552836308be) (w 0x2edc4d648238326 0xf2c1ff83fd155e 0x14c402c82911986 0x2a6c1b1829315e2)))))) (q (q (q (q (q (w 0x24b43e08b2095e3 0x19b43f48905155e 0x233c31d868d1906 0x99417482dd1522) (w 0x18441668c75185a 0x27242098421084a 0x163c5528199073a 0x330c5b18a68919f)) (q (w 0x3ec5784b21870e 0xff44d6858514d2 0x233c02c82911642 0xd8c22f847b0526) (w 0x163c53c858f1536 0x233c1cd8c9e919f 0x1ed43db8a9b14f2 0x208c3b2876f0f4a))) (q (q (w 0x28720c9c1930b1e 0xeb40c988238b1e 0x233e31f86808327 0x64c578c58f1469) (w 0x1c94496891a8327 0x240248dc66f120a 0x2c3a480c7c10df6 0x1bec3364b218c3a)) (q (w 0x114c2128cbc96c7 0x32f42d34c8388a2 0x320c1a3833b059a 0x327e3ab866c8b4f) (w 0x23e23edcc0b0fb5 0x2ecc32748f9925a 0x330e3598aa0996f 0x2502652cca51209)))) (q (q (q (w 0x1f0464d49419622 0x241e48f89069623 0xe84183814b0521 0x173c5714c9b873e) (w 0x64c5904cc987d2 0x334e36887d48327 0x335637c847b0d0d 0x335e53d86111395)) (q (w 0x31da47dc91f11f5 0x247e1c48387077e 0x2bcc63bc30708a1 0x2bca66cc3fb18ea) (w 0x336e2278453068a 0x2bcc19c80ad062d 0x336c1fd8c7519b2 0x33663bc8386862f))) (q (q (w 0x108421283470599 0xe7a66ec44f08a6 0x10841664cdf8516 0x338e0c583c899c3) (w 0xe0a672cbc71575 0x2ad2673c0290056 0x1fa2674c7b501b6 0x1fa45544ceb8dc6)) (q (w 0xb7416686cd0d8e 0x33b60fd8c2d08a6 0x33be53386fb14c1 0x2de2678c6fb0cdd) (w 0xe341b28b798612 0x33b21c6c453070e 0x109421087d11012 0x33ce016866099db))))) (q (q (q (q (w 0xe1267acc0b0fa5 0xe2267bc7690efa 0x114267cc7690efa 0x138c0504cfb8616) (w 0x20a6414800a99fb 0x113a67fc33b18e9 0x2bac40483ff19da 0xa3c1d14ced955e)) (q (w 0x11442128c749a03 0x2b8c4e44d0388a6 0x341e29380ce9a0b 0x33a684c0ad03dd) (w 0x1ea463f4d0b8152 0x343e1df842e9a1b 0x1f5a571c41915c5 0x9a41c44d118b9e))) (q (q (w 0xc441cf4d138f42 0x2ad418683a29a2b 0x2ba421d4d1786c6 0x345c1664ae98df6) (w 0x346e3b787cd1a33 0x337a68ec63b0cdd 0x1ed455a4d1f8f6a 0x2ad468b8d0e9a43)) (q (w 0x315e62b83889a1f 0x348e308841915d1 0x349613a84130739 0x1e1c5714d278ff6) (w 0x228a694c3e30b9e 0x104c1cf48a3914a 0xe7418781ee9a57 0xc1c1ce4d2d885a)))) (q (q (q (w 0x34c60ae8b209a5f 0x184463f8bc70ac9 0x34d63d487c11a67 0x343a69bc2dd06a9) (w 0xd8c1c38d1717d6 0x34ee17487ec9a73 0x36c09682cd0bc6 0x8d42108425006a)) (q (w 0x340c2268387070a 0xd8c404879d07fe 0x10941cd8cc08bc7 0x27244628c9c8737) (w 0x31d43d4839b0332 0x7b44274199954a 0x1e1c07d85cf02d6 0x15cc4e48a6903e6))) (q (q (w 0x1f040cc8a7902ae 0xf2c09a8aaf135a 0x2c842c783fd07fe 0x66657881930532) (w 0x7b61b18ac3073d 0x272414cc6111971 0x4d40f68413084e 0x2aaa0f6c7a9131a)) (q (w 0x8ec4088969065a 0xe6e18c844b089a 0x2abc14981ed1939 0xe6455283190bc6) (w 0x11320f6cca30736 0x7b43cb880f1912 0x64c18c82930332 0x31a0cccaf10b22))))))) (q (q (q (q (q (q (w 0x1e020f6c04f00a6 0x14c45db439981be 0x29e464e857381f6 0x2abc4d68d170f6e) (w 0xf2c1ff83fd18ea 0x33b22f1caa5131a 0x234c0f8892d196a 0x18443d48abb0146)) (q (w 0xe14173838701d6 0x32741b181391976 0x109c4e484130632 0xe6c2128421059a) (w 0x178c4c68ca3154a 0x64c0cc8af10b1e 0x2bcc22840a38b22 0xebc59041938456))) (q (q (w 0x3409640a38146 0x1541cf41998026 0x178e49689048737 0x213e20183f30599) (w 0x23163c78107192d 0x234e2128d2f08a1 0x241620984271a09 0x3322496c5311625)) (q (w 0x109c1ce4ac38f12 0x2c4e0838bb695e3 0x2ae2432c8a510c9 0xeb44c64b219776) (w 0x163c644ca1d1777 0x31fa051c0a30b22 0x2f844544c7f8f82 0x1b5c5f0c46d095a)))) (q (q (q (w 0x33fc66e4ca38da2 0xd1c2294cb59a06 0x1ddc3314cb987f6 0x1de436387e89977) (w 0xffc2278387071a 0x33063088ab8871b 0x332601882e704dd 0x2da019c0330ad1)) (q (w 0x1b343e740b780a6 0x1c5e36487168ad3 0x1902249c45f0925 0x11842a1464188c6) (w 0x11e622e84788a87 0x1bca38ac6c90e29 0x1b1c37a46f38d8e 0x1bde36386f68deb))) (q (q (w 0x2ad23e7c7971859 0x1e5c5f14ced8f62 0x33fe3d885aa97c7 0x2b2227ec6c909f9) (w 0x1afc3704ac98236 0x1b7e35f86de8dc3 0x9ea572c77515c9 0x91c1b0427b848a)) (q (w 0x11b622a846c86c3 0x120a240c4570901 0x1154235448388ae 0x1c2e360870a88d7) (w 0x2db231ec6c30c79 0x1cc5d046c382aa 0x2e863cf8bbe96db 0x32025dfc79918bd))))) (q (q (q (q (w 0x1e7c49a4c5f8f62 0x32063d38ad6926b 0x32b2558c7ab1561 0x1d945ba4cad8eca) (w 0x325e3c38c9696eb 0x324263fc7a918fd 0x1ea46604c918812 0x2eb61a18bac9983)) (q (w 0x2cfa614c7b51851 0x1b1c5e84b3f8ece 0x336e1138cda97a3 0x2b4a480c68b1201) (w 0x17246324ad38f0a 0x19c63d5867098cb 0x22da61dc7871875 0x1e9c57348b78f3a))) (q (q (w 0x340e3d58d2295cf 0x328a574c7a715d1 0x1b046684ca38d7e 0xc5e113831699a3) (w 0x2a5f5cd1717d5 0x207c0054827904e 0x2e412800a903f 0xafa06cc84101b1)) (q (w 0x21cc15f482590e2 0xafe43b82be9083 0x12b21b0c88106c1 0x22d425648719166) (w 0x21de45c84ac90e7 0x12b2440c8bb0959 0x236c2d244ad917a 0x169646e85a49167)))) (q (q (q (w 0x1d8a31ec8f30c79 0x24a43b148b5924e 0x21864a188608ec7 0x1692459c9431165) (w 0x24dc45a45a5926e 0x217e452885e916b 0x209206cc8a501b1 0x24bc4384825925e)) (q (w 0x207e498881e90e3 0x21ca420c9311081 0x24ac41b48739262 0x219e4958866906f) (w 0x22b2452c92b1151 0x24ac1b048a99256 0x18f6495863c86c3 0xafa005c9130015))) (q (q (w 0x244c43b42bf9226 0x20f6471883c90ef 0x22ba42bc8e310ad 0x238c41348ad91c6) (w 0x22064718880904f 0x216241fc899107d 0x226443548599132 0x224644c889090d7)) (q (w 0x223241cc8991071 0x293400c488d9132 0x12de25b80189133 0x62230c4610031) (w 0x275400c445d88ba 0x22e65258018915f 0x6222fc45f0031 0x12c400c446388c6)))))) (q (q (q (q (q (w 0x12f625e80188963 0x6245dc9f10031 0x28ec00c48bd948a 0x2376511801891b7) (w 0x62471ca590031 0x28fc00c48f394a2 0x249e52380189227 0x62494c97b0031)) (q (w 0x282c00c492b9486 0x24c64ad8018925f 0x130200cc99b0031 0x442604017802e) (w 0x5600a84c08023 0x18f2260c7971941 0x1e74648463d8492 0x250e614839c926f))) (q (q (w 0x2e72480c7a71201 0x1154651495b840a 0x266e3d38b4892f7 0x27560a5814511b9) (w 0xe2462b802b04dd 0x5400b8b7a93e3 0x2dea505caa50022 0x334a511c14b028a)) (q (w 0x1ed43414a3b8f0a 0x349c68e4a3f850a 0xc241ac4a438df6 0xabc16e8272948b) (w 0x291e14386a516da 0x292e12f83670711 0x1afc16984cd16b5 0x2852526c64f0ca2)))) (q (q (q (w 0xe22528ca1b0df6 0x2d261b18a5984ba 0xa0c2304b9d8f3a 0x5144974b999732) (w 0xa143404c298296 0x328647d864e9923 0x113c19c834519c1 0x10942284ca388a6)) (q (w 0x328c427833919a7 0xd9401a838499c3 0xc241668b3b9676 0xe34229844f126e) (w 0x348e453846a9a0b 0x349e1c18cc90395 0x23dc5668cb10c9d 0x14cc5e54cb18f0a))) (q (q (w 0x1d746234d2f8a6a 0x1e2c2a5854901d6 0x34f617486f2988f 0x311e59188f7188d) (w 0xe1469ec4df1a79 0x1dbc3ba87e90fd6 0x1fac1718b729a7f 0x1e746824b738fda)) (q (w 0xba41374d0587fe 0x1de41c28387006a 0xe1a6a0c7ed0fd6 0xb3259dc3651676) (w 0x112a6a1c3450672 0x17f45ca4d458826 0x142c28784ac972b 0x352608988da9a8f))))) (q (q (q (q (w 0x3a26a5c6d30e45 0x6241b3853f02a2 0x350c4b441518226 0x243c3704d4d954a) (w 0x2c6431346e19102 0x16d42fe8b951a9f 0x354e21383a09aa3 0x1edc1b18d5582ae)) (q (w 0x2a426acc9c91aaf 0x16d42a44d5b8d22 0x357e2fe86269abb 0x2b042a64d618b6a) (w 0x239c4728b2315be 0x1be43944d638c4e 0x359e3e687ea9acb 0x357a6b4c0af0199))) (q (q (w 0x8744cc4d5f8b72 0x1bec68e4d6b92b2 0x25403c80d09adb 0x342e0368d0a9adf) (w 0x2d8a6b8c7c9083d 0x14640684b638c76 0x35ce04a80790022 0x2a46bac097018d)) (q (w 0x35e620d87f69aef 0x90c124864f13b9 0x35f60ab89b69af7 0x18b26bfc6d10c99) (w 0x1f0451d4d818b82 0x36165358a5f1b07 0x114a447c88f07d9 0x17046584d879026)))) (q (q (q (w 0x1f143eb4d898da2 0x35bc6858b7a9b17 0x1e143688bfc9a17 0x32be0ac8cae97fb) (w 0x363617b82f90ff5 0x22fe2898871117d 0xd861dc836110e9 0xee6364831117a5)) (q (w 0x363e0ac815311c5 0x34726c8c3d11b15 0x26ba17ac2f905ea 0x2dda6c9c3ff07fa) (w 0x30b26cac79d07fe 0x17526cbc79d07fe 0x221447080f101da 0x1fca076cc4110ee))) (q (q (w 0x19326ccc6c50d82 0x1e8c5354d9b89a2 0x367e0c281d69b3b 0x129a6d0c48b0cfd) (w 0xe422e4da38a52 0x369e375826e9b4b 0x22f26d4c6070c4d 0x36ae0088017002a)) (q (w 0x2ad26cec79d1b39 0x104c3fb4dad8f6e 0x36c66b784789b5f 0x30d26d9cb3b0599) (w 0x243c36f4c358df2 0xf8444446df9102 0xc6c1928878921f 0x4400a89128637))))))))) (q (q (q (q (q (q (q (q (w 0x1132192ca75002e 0x109c2264db5884a 0x1fe43d3870a9b6f 0x8746854db98fee) (w 0x36ee1e58bb89a17 0x306637c86cf1831 0x244420a87c91b71 0x36ca6dcc87316b6)) (q (w 0x1d443fc4db397a6 0x1fee56f87f98ff6 0x27226dec7cd0fdd 0x32943fc4dbf82ae) (w 0xff40938b769b83 0x19326e2c7a31b87 0x1b6c26187d31766 0x104c22644c38f0a))) (q (q (w 0x1f045ed8d630796 0x145c28e8a0a9767 0x2df65be8a0a9b8f 0x37262b483c31675) (w 0x2ae26e5c7cd0fd1 0x181c4e54d4f9a9e 0x30b4260826e9b9b 0x1c3c3424dcf8f2e)) (q (w 0x1ebc34d856f0d0b 0x2f4c37587e88e1f 0x1f045ed4dd1859a 0x373a6eac6071ba7) (w 0x343e6768d0f190e 0x22026ebc0151b49 0x31026ecc6050bfa 0x358a6edc6050bfa)))) (q (q (q (w 0x35726eec5c301f6 0x1fec4724d5d8a66 0x377e49288c28ff7 0xc5c646831518e9) (w 0x189a18bc22719b6 0x17046b14de18b82 0x37962e486269bc7 0x379e1a3833b0599)) (q (w 0x114a6f4c1b70259 0x181c6ee4deb8462 0x49c09480189bdb 0x37c608b845e9bdf) (w 0x19026f7c1171bdd 0x2c942a646418d96 0x4b26fac6271be7 0x1e5c5f18c2d0816))) (q (q (w 0x37e647686269bef 0x193c68e82950e49 0xf2c5ed4dfb923a 0x242e428890a9bfb) (w 0x2c663138b190fe5 0x3326ffc6fb0f4e 0x337a700c33d015a 0x31241c34cdf885a)) (q (w 0x369c1c24e03824e 0x1dbc3ba87e918aa 0x381627c87149b4f 0x1202703c0fb192d) (w 0x2ccc2a444818096 0x119c55f4e0991fa 0x2b3459187850db6 0x33c01380cc957f))))) (q (q (q (q (w 0x383613e839e9c17 0x383e23480ff0a95 0x15a2708c60317b5 0x3942a14e13878e) (w 0x385e08d8b869c2b 0x386610585c915a1 0x33406780270141 0x31ae1088c6a804f)) (q (w 0x31f270dc11b070d 0x38763d386fb0f82 0xbc27081bd0141 0x6f606480cf05c2) (w 0x2e7e36887c1173d 0xe3270fc6111259 0x10bc1d0438d8f3a 0xd8c3b787cd1a2e))) (q (q (w 0x388e37187e69c43 0xfcc4278de719a5 0x252c3fc4e2599ba 0x34063da8d009c4f) (w 0x1592714c427089d 0x2c5c2b24e2b8eb2 0x1a844fd4e2d8c4e 0x181c3e08c649c5f)) (q (w 0x133e26781ac98cb 0x23141f4875917b5 0x189c4738b230f1e 0x19f41484e318b82) (w 0x389233ec0590622 0x104c6b14e25900e 0x38d637d87f89c67 0x2dda71bc4190c0e)))) (q (q (q (w 0x369c69f4e3981d6 0x2f6c3ac8e2c9b4f 0x38f667c86609c77 0x11b271fc509094d) (w 0x9ba720c81b114e 0x2802721c38918ae 0x25c0684e458a22 0x2e627f80b89c8f)) (q (w 0x1fba724cb23071d 0x1f245ad4e4b8dde 0x1fe43fb84f10e06 0x39365658adf0ac2) (w 0x27ca727c5951405 0x1e8c1c34e518a9a 0x1006200844a9ca7 0x114422681f11bf9))) (q (q (w 0x39561d083691bce 0x395e0568509019d 0x396633f80610d01 0x396e10286030c55) (w 0x1ef272ecacb0ac9 0x18fc6074e5f8d4e 0xc1c0634e618d2a 0x1ea455c4e63815a)) (q (w 0x5546d2855c9ccb 0x15944d9852f029e 0x4d43d487c11a1a 0x2f8c2bb8d1713ea) (w 0x17244ca81271c06 0x37844f986270b66 0x27fc46888e7128a 0x1e5c1b187b1042e)))))) (q (q (q (q (q (w 0x25cc50183ab13d6 0xc5468a452f9c9e 0x399e2c48a029a2b 0x38b43a787591c21) (w 0x30406389549c23 0x4c096891e8183 0x3ac6b14e69801a 0x104c7348c49070e)) (q (w 0x85c4ff8ced1a2e 0x17043c387d10f2e 0x27ac1b18e6713e6 0x280c21887b10756) (w 0x3302734ce4f12e6 0xe7c4d98e6b8826 0x56402a815513ea 0x27ac1b187b11cd2))) (q (q (w 0x239456f8a030756 0x85c73389f31bc2 0xe1a734ce4f12e6 0x27ac3cb83631b76) (w 0x14bc5668a030756 0x399c4f985c10f0e 0x1302736ce4f12e6 0x153445d87591846)) (q (w 0x27ac73680eb01b6 0x2b345918a030756 0x1e1c72789730a5e 0x39a473389f30b82) (w 0x265408988ba9cdb 0x1f5c1e583e30982 0x1e1c075854d0eb2 0xe1c624891e9cdf)))) (q (q (q (w 0x39b46768d171cde 0x399c4f985c11cd2 0x1f442978b23159a 0x10c41b187b113fe) (w 0x280c1d589eb0f2e 0x302297ce4f12e6 0xc4c184843b047e 0x1742188413085a)) (q (w 0x1eac55d408b8116 0x39a62bf89f48183 0xe7c14589fb0182 0x2b2c0b581ad0116) (w 0x2394451885110be 0x3ec313808b91e2 0x2e1c4ca82170c3a 0x2f4c68b81350796))) (q (q (w 0x27fc3cb8363070e 0x280c3d8852f140a 0x393c4b983ab13d6 0x39be2c489f29cdb) (w 0x39ba736ca031cda 0x2e1c4ca8e6d0b86 0x25cc50183ab13d6 0x39c62978a051c9e)) (q (w 0x39ce09481171175 0x345c31381350115 0x26541e58bd30b86 0x18744ff8c010982) (w 0xd8c50187b1042e 0x27cc075852f140a 0xeac4f58e711ce6 0x2d62045ce4f12e6))))) (q (q (q (q (w 0x15fc4fa8d630f52 0x170c31388e515be 0x44c67689950826 0x27cc04588bb01b6) (w 0x85c73880eb1ce6 0x25cc50183ab13d6 0xa3c653408b9c9e 0x358c3d38b589177)) (q (w 0x239456f8ced0826 0x3044fa4b598c4e 0x27ec5ac813502b2 0x1ec41b18ccb1176) (w 0x2d6631388e51596 0x14d420b84151111 0x1e2c167854d1ac6 0x2d644fc8dcf1c1e))) (q (q (w 0x273431388e71646 0xf410b89fd13de 0x15146fb838101d6 0x34501852f140a) (w 0xeac4f5808b0026 0x33b2444ce4f12e6 0xe6e1b187b10736 0x1a2c6408ca50cdd)) (q (w 0x27ec31d87a70df6 0x5541d18275051e 0x1fbc50087bf190e 0x373c6a082e90ffe) (w 0xd8c3d8843113f2 0x2d661cd84130f2e 0x252c4768e3f0c55 0x1b8c32b8a011c6e)))) (q (q (q (w 0x10ac3f789b30caa 0xe8c166804f078e 0x9941b18ccb1a2e 0x1a9c5cb4c8193fe) (w 0x142450086f90ffe 0x252c3158e370ff2 0x3045658bf911ca 0x5640aa89f51366)) (q (w 0x22ec4fd8c81026a 0xe0444485b316b2 0xd8c6658797042e 0x37dc1cd84130f62) (w 0x28141d589eb0a8a 0x393c4b98a030a5e 0x22e0458013001a 0x22c5c38c051cd9))) (q (q (w 0x393c4b983ab13d6 0x397a045c52f140a 0x1d6472e452f8ffe 0x1ea4315895b11ca) (w 0x2d6673389f29113 0x14243a1408b8116 0x1541484b978d9e 0xfc46a18bf4980b)) (q (w 0x1bc637886269903 0x26cc4a581ff1bf1 0x37de20984271572 0x1eb434a863f1cb1) (w 0x210444583b09bf3 0x273458c8ab90606 0x239456f808b13fa 0x2f6c56882d90c4e))))))) (q (q (q (q (q (q (w 0x15dc4f9488b8f82 0x2ddc0758c971c1f 0x222c3a987a913ea 0x189c4738b2307ae) (w 0x1e5c3e08bdb0796 0x394272eca0313d6 0x1d4c5bb8dc301d6 0x2ae41da888a9b87)) (q (w 0x1e5c72e89951b86 0x280c04589ed13d6 0x239456f88e71646 0x1f045ed83cb0c4e) (w 0x203409a8e549117 0x1c0427a8a0103aa 0x14cc266818516b6 0x27fc2a6854b0a6a))) (q (q (w 0x2c8c478886513de 0x21543d8862711ce 0x2f6c56882d9057e 0x39bc4e689fd0f82) (w 0xb644208893083e 0xc0c4e689fd15a2 0x189c4728adf1572 0x393c4b98b191bee)) (q (w 0x222c1f483d506ee 0x27b450187c117b6 0x383c4fa49ef8116 0x27bc3a987a90a9a) (w 0x280c5ed888b06ee 0x1f0431388e71646 0x222c3c38e6e9117 0x1ab43de488b9406)))) (q (q (q (w 0x1e4440189ef8f62 0x1eb434a87bc93fb 0x37de2988e6e9b87 0x4d43598a431401) (w 0x1a245018df70aca 0x27e47348a438f4e 0x22c4f68a0313fa 0x1e443d887bd1c5e)) (q (w 0x2b7c4458a051006 0x189c4728acb1726 0x222e501808b13da 0x11324fec7010fe5) (w 0x2b7c5214df79952 0x19b2521cacb1726 0x383e2b18b1f963e 0x3252717c7910f79))) (q (q (w 0x1ec43de4c958f4e 0x8c46a184529ca3 0x1acc72289549cab 0x18ac3f587cd1caa) (w 0x290c4ca88e5080a 0x27d44fc89fb0b86 0x15fc35686a113e6 0x1e443d887bd0b12)) (q (w 0x280c04589ed13fe 0x35fa4f9c88b0b66 0x39ba4fcc63b0f0a 0x27cc4fdca050b82) (w 0x27ea4f9c88b1406 0x27b444589f31006 0x1c8a445ca030116 0x27ce37d8c951696))))) (q (q (q (q (w 0x39a44fdc7a91259 0x28145ac85c10f0e 0x280c04589ed1006 0x25cc445816302ce) (w 0x320466d4a439c9e 0x255410589951486 0x222c0ff89b3042a 0x27b44ff8e4f12e6)) (q (w 0x3024253408b8116 0x280c2bf88349117 0x2e4c645408b8116 0x163c4fb49559596) (w 0xba468c408b8116 0x1fac3f6876f0f9a 0x4e470f49b3985a 0x2d2e2108b789487))) (q (q (w 0xa42045c08b1405 0x2d2c6164b59860e 0x302629287469697 0x3382640c1a103ad) (w 0x101c61c4c8b8476 0x33860918d1299b7 0x346631d868b0c9d 0x17ec6bfc5371c59)) (q (w 0xf145bc4e1f8b6e 0x18b2722c453089e 0xd9c6d24e4f8416 0x39562ae8383070e) (w 0x397607d85c30a95 0x31aa72fc6f91bf1 0x200c5b34c6b8c02 0x399e1018bf696cf)))) (q (q (q (w 0x39a630181f91c59 0x24923d9c7b31b41 0x292a6d0c8c30f82 0x39141c14a4b8f42) (w 0x39b620187e89c8b 0x39be111808102f5 0xe1a738c2050c4d 0x104c2284e738f2e)) (q (w 0x39de26d86f29ceb 0x1c8a73cc6e30cb9 0x2fda563c64d158e 0x2bcc2254e7b842a) (w 0x39fe0ff86269cfb 0x372a711c7991c45 0xbbc37a4dcb8dc6 0x3a0e31f86609d03))) (q (q (w 0x2d8a675c79919d5 0xbb437a4b638d16 0x3a1e16e8bbe9d0b 0x30ea744c32b0e51) (w 0x2c6c3fc4e8b8f82 0x148c04c80d09d1b 0x1d1c27c873e9d1f 0x3a4e30186269d23)) (q (w 0x3a56117811b0389 0x14ba74bc287055d 0xa14157452f8f26 0x3a6e2ca8a529d33) (w 0xe8a62cc79118b1 0x1e8c1c44e9d850a 0x1df41d14e9f8242 0x1a6c62c4ea1947e)))))) (q (q (q (q (q (w 0xd8c3d083889d47 0x3a9e24f817a9d4b 0xf22754c2e704d5 0x97c7524195832a) (w 0x3ab60c783c89d57 0xaba757c55b0cc1 0x3ace3528eb180fe 0x54008801711b5)) (q (w 0x47c46d4eb594ca 0xc2c38a4eb78222 0x97c1b283849d73 0x3af623e8c689d77) (w 0xe7a5a1c3331685 0x7e45964ebf8f6a 0x2fba760c5c3071e 0x1f045684bef8f6a))) (q (q (w 0x9aa761c7870b82 0x102c4cc4ec58072 0x3b2602e816a9d8f 0x2c62765c63f147d) (w 0x3b3e2e08ecd8f82 0x3b4610c820512a5 0x36f25e1c2171785 0x20a2769c2cd07f2)) (q (w 0x24a276ac0f70212 0x26240088015002e 0x14f408b882a9daf 0xbb41df82cc9057) (w 0xaa276cc7eb0fce 0x2ed276dc0350052 0x5ea5dac7c107d2 0x1a647654edd8106)))) (q (q (q (w 0x3b7e5fc8aba9d97 0x14c43d486010ec6 0x275a770c249048e 0x163c4ed8ee10b12) (w 0xba46fb4ee38f82 0x1fb46a082a70f9a 0x16ac6cb85590fd6 0x278c6ca880307fe)) (q (w 0x2f6a6fbc7b10f2e 0x264a772c5c907c6 0x17244c94ee79c06 0x23b43e78627080e) (w 0x2ae4166894b04ae 0x345c4d884130856 0x278c09a813919da 0x85c30087a90f62))) (q (q (w 0x3b8a774c3af0116 0x3aac771c9dd0f0a 0x17244eb8993024e 0x85c30086271bc2) (w 0x3bae77483af0116 0xe7c2e4827d1dcd 0x1d3c20984331772 0x2aec2b28ab913ae)) (q (w 0x23945668acb15be 0x278c7748eeb11ce 0x1ea43d8879706c6 0x3b9e1d7808b0c02) (w 0x9f44578bd30981 0x33b41cd839f029e 0x2b0468684131362 0x2b2c56f85650eb2))))) (q (q (q (q (w 0x1ea43d8836313c6 0xe1c06d88ae9dd3 0x9f45e98eeb8982 0x278c676839b073e) (w 0x3bb63d8879706c6 0x1b3c4f2871d1af5 0xe143f787ff04be 0x1e5c4f18bd31db2)) (q (w 0x68405f843a9ddf 0x75c05fc0a7030a 0x3bbc21689b103b6 0x236442a883f10ca) (w 0x13ac2b28877095a 0x2b045ca87bf0e96 0x2400387f70ff2 0x27844e982bd056e))) (q (q (w 0x3bb420987a906c6 0x18ac26288f51136 0x3ba447286270b66 0x20fc05f4ee98c02) (w 0x167c43b84ad10aa 0x18ac31384c509da 0xaf415b8009000e 0x76c0eb89e113a6)) (q (w 0x252c451886511da 0x1e3038205129a 0xac2004cedb1739 0x3ba205fc04d0d72) (w 0x1ef440089db000e 0x1e3d887970d72 0x5144ec897103fa 0x2405f88af02a6)))) (q (q (q (w 0x47c6894009826a 0xaf61d78970856f 0xebc4e9c59512e1 0x24774c9cd13c3) (w 0xc3418489d11362 0x1ec42128d17085a 0x1c59d40098826 0x104c21881fd085e)) (q (w 0x26c40a58971026a 0x22bc0ac89d902aa 0x1e5c1b1838701b6 0x278c0048bd30982) (w 0x2fc0db8d40800f 0x37dc5a58453025a 0xe5400389d11006 0xe1c06d88af0296))) (q (q (w 0x2f4c260879706c6 0xe62003c9e30012 0xb344578641078e 0x278c12b8283050a) (w 0xe663d8879706c6 0x26cc31a8ded13b5 0x7cc710880308a6 0x36cc16e8413039a)) (q (w 0x1ec400383a30732 0x25c40898993070a 0x45c4eb878b0222 0x2f4c1c384c1115e) (w 0x1e5c1b189e30012 0x109c3f489b113ba 0x25c41d789d11006 0xba44e688af0222)))))))) (q (q (q (q (q (q (q (w 0x1c1d183991b66 0xe1426083870f62 0x1e5c4f1800917a6 0x5dc6f441f386c6) (w 0x200c6fb84531366 0xd8c1c384c113c6 0x18044ec46358f2e 0x170c3c585831ac6)) (q (w 0x4844ed89d70422 0x104c4c982bd0b26 0x27444ee89cd01d6 0xb740f980130c6a) (w 0x1c1d183991b66 0xe1c26083850f62 0xd8c4f1800917a6 0x46c15e49b38f2e))) (q (q (w 0x4c31a89d11366 0x27346d982dd03e6 0x1ec400383a30732 0x2f4c1c283870982) (w 0xd8c3cb89e30012 0x10844f089d0800f 0x99412f82cd139a 0x245e98385000e)) (q (w 0x1e3cb836313c6 0x260038eed1dd1 0x3bb40f9c3af1399 0x274215ec9d1000e) (w 0xaf2004cd950012 0x22bc4b884c107fe 0xe6c00480db02e2 0x2fa003c00719da)))) (q (q (q (w 0x276a004c055054e 0xb7c76d40bf9dce 0x163c05f89d8854f 0x2fe00389e90afe) (w 0x4d40038ee313d1 0x27640ab89b0857b 0x1bec58c86010c0e 0x20344f287c10f4e)) (q (w 0x3ec3038bb28c6b 0x15dc4d889d70f0e 0x26ce2e4820b02ae 0x26cc4ec86ad0579) (w 0x82c2e4863519fe 0x1c4f480a313b6 0x277c18383fd1326 0x27444f18c750516))) (q (q (w 0xd8c02a8eeb017e 0x23b46f242bd8f2e 0x3994093894b1326 0x1f040ff8ee113ae) (w 0x203c64246358c22 0x276431a89db0b0e 0x22bc4ee81590f0a 0xe1c1c280db04ca)) (q (w 0x31d44d882cd0982 0x104c21284270842 0x278c14982bd073e 0x27a43d8879706c6) (w 0x274409a815d000e 0x2d2c15842bd817e 0xe6c02680550012 0xe1c1c280db115e))))) (q (q (q (q (w 0x1e5c1b189e30982 0x161e2128e0c8013 0xaf44e6800918ea 0xd8c4f180bf13a2) (w 0x15cc4ec40098f62 0x3b9c4e842bd8afa 0x345c00389e918ea 0x18d64f187b10012)) (q (w 0x18d44d9c57f13b1 0x45c4eb82bd13b6 0x247c4c983cb13d2 0x278c63a8ced1892) (w 0x2400387971a2e 0xaca15ec7b106c6 0xaf445780290d72 0x312448f83a30506))) (q (q (w 0x1c3cb8c7506c6 0xefc16682e505be 0x1ec40048d1719da 0x31d44e881f313c6) (w 0x243d88d1713c6 0xaf612f839883e7 0x6d606781b50195 0x275c2e4828f1bdd)) (q (w 0x32546f087d313be 0x23ec56f88ed1276 0x181c6bd88f511fa 0x276c368869103fe) (w 0x2734406880f13ca 0xe1c26083a3057a 0x1e143e084271362 0x1084166826513ba)))) (q (q (q (w 0x345c67680bf13a2 0xe144f187b10012 0x27a41b1879703e6 0x17044eb42bd800e) (w 0x27642be857713b6 0x2b7c49d8cc10fa6 0x104c6bd88f511f6 0x1e143e084271362)) (q (w 0x1084166826513ba 0x345c67680bf13a2 0xe144f187b10012 0x27a41b1879703e6) (w 0xaf467f8689000e 0x1b4435989e48733 0xb3413289dd0732 0xd8c1c28d170842))) (q (q (w 0x1ec467f800713d2 0x1e5c0048ced057a 0x2fc4e889e303e6 0x2962003c9e713a6) (w 0x2e72004c7a30252 0x21c15940bf823e 0xaf63b580e883e7 0xe6612e8029055d)) (q (w 0xaca31ac4251711 0xa2c46748af80ba 0x181c0fc8d62919f 0x21742b249b18b86) (w 0x179c37987e890bb 0x27661328bbe8bcf 0xf224eec225089d 0xc2c27e49e181ba)))))) (q (q (q (q (q (w 0x296608f838293c7 0x32525d9cdc10cdd 0x33c2642c7c10c02 0x1fca122c249048a) (w 0x2f52678c7c10c02 0xa043424db38b82 0x37061128e7c8d0b 0x37963d083ef1d75)) (q (w 0x37b60a5806f02f5 0x37de3cf84710ab9 0x38864eb858913cd 0xaca73ec1ff1d25) (w 0x9144ef4e9384b2 0xda41cf42458d42 0x3b861a582b093bf 0x2732771c59513cd))) (q (q (w 0x36842a64ee78752 0x91c2c789db0b82 0x40429887890492 0x3b8c4b88007139e) (w 0x1bca6d0c9e71c42 0x5ea710c4e305de 0x163c4ed4ee3810e 0xdec4438b33071e)) (q (w 0xf2c2028993020e 0x1e3c2988243048e 0x35ea121c007139e 0x273446486af11f6) (w 0x1e3c08083ad0a9a 0x264e3448007139e 0x274a4edc6010c45 0x1fa42d986cf1326)))) (q (q (q (w 0x1ef412185310fd6 0x912121c7910f62 0x91c3df88b51206 0x1c4e7878f0492) (w 0x1acc4f282430d12 0x1e4429887b10f7a 0x90e6d089e913ce 0x9163d886b90f79)) (q (w 0x273c12189d11dce 0x27a44f38791000e 0xeac4b842439b42 0x200c4e88007139e) (w 0x279c1218da113d2 0x1faa121c9e70b2a 0x1e6c72842478bd6 0x36844f4824313ae))) (q (q (w 0x9266d089e91006 0x27441d5858d12e1 0x275c00389cf0492 0x1ae44e642498486) (w 0x90c2c689d69327 0x25c41d689928487 0x92400389cf0486 0x90e19a8c92800f)) (q (w 0x1752124c7c71169 0x1ed44674971898a 0x264e1b48ce2919f 0x26cc3d4800713cd) (w 0x1d1c27c8716800f 0x1c4f344f98e7e 0x26ce6528c94800f 0x18f24bcce9b12f1))))) (q (q (q (q (w 0x138c740445b88b6 0x27360908eb68c7b 0x337a4e7c7ad1cb1 0x1e8466d49d18f6a) (w 0x275e3cc8dca93a7 0x3a524f2c79716cd 0x1e8475d49e787fa 0x1a1634f868493d3)) (q (w 0x2ed255fc5cb157d 0x345234b678f12 0x2ed63b28d3e948f 0x130a370c6bf0dc1) (w 0x1e8c70144c3898a 0x336e3b28da69927 0x395266fc79d1a81 0x20246454d3f8f46))) (q (q (w 0x25563d589549917 0x21726a0c79d1ba1 0x82c6ee485d8f52 0x222630088889af7) (w 0x4be097800f0265 0x4ce30c84b90c35 0x33c230cc7a716c5 0x1cc523461b8f52)) (q (w 0x2d8e3d88d0e948f 0x33c6501808512d1 0x343e501807316f5 0x136626c84dd038d) (w 0x2eca26ec2571b2d 0x4c6f44bb38f4e 0x16fc2564da1801a 0x1e343284da78b6a)))) (q (q (q (w 0x375a6e5c63b049e 0x33645b84dd1802e 0x1e6c2f881270816 0x375e71081ca8f37) (w 0x1d1a6eec0071c81 0x1ef26f4c6eb0692 0x1acc67f4e038ede 0x394272ac7ff1c83)) (q (w 0x149431b4e598d6a 0x3a0608f89d48c6f 0x1d843eb8c0b192d 0x2a6a605c7870eb6) (w 0x18042b24e958f56 0x36ae5468daa9d37 0x3ade37584090fd9 0x1592020c04104f5))) (q (q (w 0x17ec29b8ebb826e 0x11ac45388711036 0xa0c15748a7800e 0x11f45e54ee780de) (w 0x1c0608561026e 0x37c60948df09797 0x12566f884950ab9 0x377425685bb0a91)) (q (w 0x1522774c0071052 0x2b3459185cb184e 0x1f5c011890e984f 0x2b34591854d0a92) (w 0x210c085490f800e 0x27a085c0071036 0x27e2ab803b09c2 0x26422abc60114f1))))))) (q (q (q (q (q (q (w 0x254240dc953041e 0x206e40d81f90406 0x210e3b687651d39 0x5400880171261) (w 0x2c5c55d495392ce 0x27f24b3c5c10c46 0x1b824fec7590ea6 0xb4e391872905a6)) (q (w 0x1f5a58dcb1b1929 0x32643fc4eeb87c2 0x133436a8b5a9933 0x3bb600386510c9e) (w 0x3bbe3e386090fe5 0x21720f4c22903d1 0x1592778c1390c22 0x120a305c1390c16))) (q (q (w 0x146c00848b19162 0x1dec2ae4ef38a42 0x13143134ef58ed2 0x1c0c04ef78c56) (w 0x33460038cd08303 0x2a526c0071499 0x1c40f400b800e 0x34be0038d2e903f)) (q (w 0x2212414c0071051 0x1c4134885800e 0x21e60038878904f 0x21d243dc00710f5) (w 0x1c4124875800e 0x21060038840904b 0x36e215fc007057d 0x1c5ad4db9800e)))) (q (q (q (w 0xd86003836096b7 0x3b218dc0070635 0x1c72640ed800e 0x1e0038ed49c9b) (w 0x2e6a76ac5090e8d 0x15e453c47558eaa 0x16344bf4579931a 0x144a2bcc5790aee)) (q (w 0x21cc5ad88c1064e 0x3bdc38f84eb0a27 0xbe44bc86c10c56 0x21ec6d386289183) (w 0x1b04194871f0e02 0x43c5bd4b9b85f2 0x3bee14182b09df3 0x321c1394efd80de))) (q (q (w 0x2274460843a9dff 0x814443888311da 0x1fdc3e48b950ff2 0x258a443c4190c0e) (w 0x38dc14289850102 0xea404583ab065e 0x296c2c1897c9183 0x35c2bc8185071e)) (q (w 0x2b2c0ed81d917ca 0x239c47288651646 0x13c427a862b11e2 0x1fe4560870b0a1a) (w 0x181c3fb87c9172a 0x15e66d38d6281af 0x1c2e53587ff14cd 0x35c3828579160d))))) (q (q (q (q (w 0xacc15588c10662 0xeac4bc874b040a 0x21ec18c83a90116 0x2154420891110fa) (w 0x1fe436082f9057e 0x106430387f70f92 0xdec12582d10d72 0xeac1d4808b110e)) (q (w 0x181c3fb874b0eaa 0x1ae404540d78832 0x3962168c3a9057f 0x1e4472845798ffe) (w 0x23061d58b0690fb 0x24463c887ff1ca1 0x262a780c595131d 0x3c044888f038b2a))) (q (q (w 0x11b2782cab90756 0x2d6c01288a504a6 0x1c0477b854f1882 0x1b045608f050e06) (w 0x25e43e48b950ff2 0x2c8c3fb874b0756 0x10ec45088ed113a 0xdec06b88c10d72)) (q (w 0xeac1d4808b110e 0x1fdc3a58755040a 0x2a6a06bc4190c0e 0x2aaa236cae90d4a) (w 0x11b623688c18d6e 0x2a6c04082850551 0x23041978e3712d2 0xdec125846d0632)))) (q (q (q (w 0x26341d4808b110e 0x1fdc3a580d70756 0x106410286070eaa 0x263418c81f28103) (w 0x43c08c8b7a83e7 0x4f4012888488db 0x15942a78c410092 0x2dfc5838ef717ca)) (q (w 0x25e436086070e0a 0x288c1d148c1931a 0xa1474c866500f6 0x230454d4f058f6a) (w 0x2b2c59188ed1e0a 0x10ec44d889d1142 0x35c4c6808103e6 0x22c443837b0496))) (q (q (w 0x2b0410283ab0752 0x2e543fc86f90eaa 0x106430387f70e96 0x35e43b88e08103) (w 0x11441441f392e2 0x67c07981d703b2 0x1140ec40f38206 0x1c022c18503ae)) (q (w 0x3cc4b880f70207 0x12b4438885911be 0x189c3158ef709d6 0x23b444d88610d82) (w 0xc9c4b4419f9142 0x5ec442822d10ea 0x2dfc2b28135027e 0x3dc0848087135a)))))) (q (q (q (q (q (w 0xbe458380eb020e 0x2f144c6819f0876 0x1fe43608ac1040a 0x2043e48b951572) (w 0x181c3fb83ab12f2 0x4fc0eb48618832 0x3dc003818516fe 0x237c42a80f312e2)) (q (w 0x13ac4388877095a 0x2634313862b1dee 0x25e4430886311d2 0x1fe436082050756) (w 0x1fdc3e48b951572 0x3ce04084190c0e 0x3cc430c3a90115 0x218e413887881e7))) (q (q (w 0x13ac25688590205 0x2194472862b1dee 0x41c36088d91596 0x3bdc289410381ee) (w 0x24444c748878c56 0x2ae47818b7f1143 0x762460c4190c0e 0x21940c28327014e)) (q (w 0x23c441d885310ea 0x13c40248887110a 0x1ae44608be50aca 0x41c17c86c11582) (w 0x25e4081810901ee 0x1fe45ca87f70f92 0x40e20c8607040a 0x219442b8045104d)))) (q (q (q (w 0x2e6c19488f110f2 0x41c07b81090206 0x1f245ca86c1040a 0x1fe417c89790fee) (w 0x1592022c6070832 0x1145834103827e 0x25e4430819f0876 0x2ae43fc82050756)) (q (w 0x181c3fb87c9172a 0x11607980810832 0x25fa040c6650745 0xe8c2b785950756) (w 0xa143518b830cca 0x29c42c1898481e7 0x1e943fc86f901e6 0x1141d587a70f52))) (q (q (w 0x3ce43084190c0e 0x18fc14286990d01 0x3cc5bf898c830b 0x11602287a90756) (w 0x1c125835d06f5 0x31a423f82b310f6 0x18ac4bf80851a8e 0xca4197857f129e)) (q (w 0x16d4450898b0642 0x16244be878f0b82 0x251c5e288330c0e 0x10ec18c894b11da) (w 0x261c168897910c2 0x1144a688a30756 0x2c0a079c2050832 0x2144a7419f8b82))))) (q (w 0x67c450898b065e 0x3cc4c282850562 0xeac43082d10c4e 0x2534451843b0632) (w 0x1144a588ed0832 0x3ce2ca8607040a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(4,959366238378991749),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,515044718053547161499015979150),(25,108313439240333),(32,1324083581899038729),(34,14093749357216107241503),(48,1121523314164293729),(64,9076870068535265902742),(69,1376296),(79,4482939936853616213817596201468037),(81,1843241),(91,113260906021007),(92,896311993962717318),(95,1139510222869700741),(96,12618036868861838139414),(107,12876304794493026664514),(108,130869245464505973024653331),(118,168797668150216573936684183442075429158916),(121,9186915433609366511647),(129,103367511432038389123375111),(133,163423802254450952530827460612),(151,954862087519273109),(153,123160269340830),(168,968373436358566035),(192,2150128559605231334346751075393563),(194,1108016365720871081),(200,66497856775239681491239059),(201,77379886544978794094362783),(202,75564874335441879278280851),(204,954848893111279751),(218,62870636581021727692275848),(222,66800826099900788803485832),(244,68010268423848631332905102),(246,6494006103054195196039),(249,20605184100368234344513846969725632540),(253,869298644079460476),(289,62870599741582824055120008),(290,140754200461481),(291,77380587633871626576560285),(292,126034870648897925869617202),(317,1324083581899038726),(332,37783285686418458150166550),(339,6973648475517619445893),(347,1031423832416788613),(350,9039706321523815121043),(351,16712015912),(361,500916249433740747871160036878566971506754),(378,108203214755541699464142895),(395,9445786914167115210897),(397,14905446628855839596585),(398,302093037066762025235068084265),(402,981902380337037398),(432,32038858743756181790359570),(449,103366241058964),(454,9445872482560035258516),(455,12544222866021097578525),(460,8560104494653659848837),(461,136901949825159),(462,12752044182),(466,2892057),(476,1139542110049312935),(478,1270082716897075218),(508,1139539361270186141),(512,7121298993149721706653),(538,4612122915425703477313),(557,218259904036963),(558,108311694327940),(559,109411205955716),(560,116008275722372),(561,124804368744580),(565,1459212463857246212),(566,1116979029519540358),(572,1026937276964839556),(576,1468220762757849127),(577,1468229558850871302),(585,1035945575865442438),(586,73752592523266994566766726),(598,15053020595190753755202),(600,112709740839044),(603,113809252466820),(606,120406322233476),(608,136901815607429),(609,37783433336941040001228877),(615,703177750449056501326776868884),(620,7564052382712339865754),(622,1139516820744937641),(636,77380144848956866029813934),(637,1153058410180968679),(638,131957435981998),(649,152464114477142015958780054190553332850734),(650,8855301951524280008862),(663,1139547611433148645),(672,8892375573760652378248),(673,981902380739747986),(677,1531274456545656852),(680,19275672131039408277628379748389519372),(681,287231408959917638049996210196),(683,136353803935839),(689,1540282755446259734),(692,138555311210682),(694,62870636653085369849487502),(697,4612077878328240087065),(700,1139547611298930857),(707,1107991623152033961),(721,118210252128406),(722,126035018123768025208995866),(723,9445818461905300488349),(725,1153058410315186357),(726,292183169190877664491053039648),(747,309521886338902317915691253780),(752,309521886338870791067555569684),(753,3449191),(755,42540427933790804778689814218281549996),(773,103367511418527590241263641),(780,1612350795918647366),(781,1720443784515035223),(791,37783211890433314655543316),(794,106114617516182),(795,9445818456959444811936),(798,138554573168781),(800,15436906723),(815,1062977070777794724),(818,1071984270166614182),(824,272378244514514778272773226518),(826,77380144848956314797605031),(827,29319919505397767626555414),(829,3449113),(830,131404995559591),(834,9076883578782177681577),(865,106114214781063),(879,2271899778577775274351287710793772),(880,307042076661112988414421516332),(888,36876591366748432358686752),(889,1080994217999302828),(890,1135039063399170220),(891,1135037413527748780),(901,9482747966750479745108),(903,75264524642103917297320087),(906,131957436039342),(907,131407076245678),(938,210013029646387),(945,129359564235807841105625138),(973,1153060607123431581),(985,1071984270166999255),(999,136901815607460),(1004,1711436585126035516),(1005,103065538357668497993728060),(1014,1153060608667254972),(1016,12618009843414641926169),(1020,210014103650366),(1021,194071185047614),(1037,711654512695975969),(1038,1126004373065261210),(1039,1769950938648330244),(1040,963862685005914137),(1041,15100969012),(1042,1751958533056086060),(1043,1823994134176776196),(1044,1842008532686258180),(1045,959366236768223379),(1046,3579082729299630407712),(1047,72845455256526777146785932),(1048,11400650838089163833364),(1049,3547445),(1050,963862685744357416),(1051,3252489),(1052,3350797),(1054,3318031),(1055,3350799),(1056,1769972931565568044),(1057,134705677934742),(1059,14462382474972792766470),(1060,3350807),(1063,1139539361538744494),(1064,3547417),(1068,3350811),(1069,2892061),(1070,14094852763866106617878),(1071,3547421),(1072,11274821685),(1073,262463237744553761983627837444),(1074,3547423),(1075,3252519),(1077,3350823),(1079,3547433),(1080,14352044320389790793794),(1081,14499618272979467206722),(1082,1783483730447679532),(1083,14794766178158820032578),(1084,1819512527466643500),(1085,1842030525603495980),(1086,140754468937960),(1088,14942340130748496445506),(1089,3416373),(1090,1787965337157812228),(1092,29319661219447289413885974),(1093,871579912660238795510364471328),(1094,3350841),(1095,117268165960611931365933084),(1096,3350845),(1100,129202415255684),(1104,9187564043771103379480),(1105,3547457),(1106,3252549),(1107,31240913386210605412073547541271397148876555206660),(1108,3252551),(1110,3318087),(1111,1044931881915940873),(1112,1837524728295251974),(1113,124826092304153396034289690),(1114,126035018231867610875183154),(1115,1139539360733315220),(1116,80273342496875),(1117,1121523316177813639),(1118,1026900988382969956),(1119,277330608654923736974124138512),(1122,12544348966810663952413),(1123,63475173286816934754680979),(1125,15532680978203457241108),(1127,1071984270167023791),(1129,1153027619224289430),(1131,37782695435645196773670965),(1133,954843394345042004),(1134,864771401797632064),(1137,1134987379439861884),(1142,3514721),(1143,114852565098911132782338093),(1145,1080944183911415920),(1147,3416421),(1148,3449189),(1149,3481957),(1152,4612194981816908087334),(1154,614076597203564272095964356668),(1155,3481959),(1157,2941209),(1159,312047864918742110069964456201002068973286597073190918),(1161,963850593599782998),(1162,12618126954048994861126),(1164,2535603292889062664220725840937040),(1165,2393604140929220610521119093817382),(1166,3481969),(1167,623995531359238162279860240532),(1170,124826092412252981700476978),(1171,1035908187637710950),(1172,684627416702812184),(1173,1008886589873487968),(1174,292188911588520833979833827348),(1175,810728206269186100),(1176,657604719426961424),(1178,8560320698775009263749),(1179,1153060604975915181),(1184,3137877),(1185,1053969319149797526),(1193,981897982155816976),(1194,124825649627337670324174870),(1197,4501537032072843501599),(1203,309520676712115436784521445398),(1212,548888),(1213,37783101318059662709923844),(1225,9224227824150619873437),(1229,945863872685284066414375206974),(1240,35062427820014600987058196),(1241,1616859344019447902),(1244,711649014467035166),(1254,815235655193903188),(1255,9187550532977523703905),(1256,127005539819679),(1257,125906229502109),(1258,864775251229179968),(1259,9445872508951535780027),(1260,9335097462319832539309),(1261,1585320401323090000),(1262,9445602264933595340953),(1263,135252682432678),(1264,75564874335441879278198931),(1265,131957435982001),(1266,9335178538107838931125),(1267,8117436686676624883865),(1268,1031427681311695017),(1271,140754200461541),(1272,73752887527039391577047177),(1273,36876406948852789460844624),(1276,107599010140684363347304516),(1277,35062317171089103640510484),(1278,1720437186371412047),(1285,136354073264332),(1297,136349710737540),(1309,14020088513050473963580),(1311,1044962122311188649),(1313,292188911514711338583723286548),(1314,8855301951524280041616),(1315,1040456870329131143),(1317,1031423831812767891),(1318,3969690553638714945877731433676775144420655140),(1320,1080990366486618164),(1322,9297870650066298150935),(1324,846776246755074181),(1368,12618036870511105556559),(1369,99517413433477),(1370,135252682383510),(1371,846776247090651269),(1372,1720443785051881534),(1373,12618104422856248696854),(1374,6383316631413488566420),(1375,1878069770868924493),(1376,210013029818430),(1377,37782141979266043915526173),(1378,8523332619641111781512),(1379,2353039321721917269672125079879748),(1380,9002880402216092672153),(1381,3383639),(1382,3416445),(1383,3121505),(1384,309521886338974382107604516896),(1385,37783433323428041827393568),(1386,7564052382712138514580),(1387,14093861976347406819390),(1388,544759509646406076895413289100),(1389,12654610563498200170504),(1390,1540282755446104086),(1391,3383679),(1392,3137917),(1393,37783211921961261162004511),(1394,135802303979668),(1395,945894392933638166542572634174),(1396,279805582186631672750512930848),(1397,16443154556),(1398,1157564209166024768),(1399,1157562001754161216),(1400,106114013454486),(1401,1053948428495978655),(1402,108203214782563847118823494),(1403,136901277941812),(1404,12080283700),(1405,136902083248192),(1406,12885590080),(1407,16644251732),(1408,1253460),(1410,10201235480),(1411,688152),(1412,16644251744),(1413,1253472),(1414,136899398991896),(1415,786456),(1416,309520677302483314083717840944),(1417,4612068869479718101021),(1418,1116981224716894238),(1419,2892119),(1420,36876591425296876916408352),(1421,36876406926330942429200416),(1422,1860053724232925246),(1423,103669742959008987713650758),(1424,309521886412797393246775394364),(1425,3416405),(1426,2892117),(1427,128103306002456),(1428,76473561187228334476247236),(1429,9003074083391570215081),(1430,1535780805556273184),(1431,1720443785052012638),(1432,3449173),(1433,3514709),(1434,1720443785052012606),(1435,12544200349122673803284),(1436,6863004042621361627236),(1437,9003038032051945513128),(1438,57429843203460139597349006),(1439,9261116804849248575636),(1440,689132662241525788),(1441,1053948428160475305),(1442,12080848948),(1443,9445818439364976648352),(1444,1098977826223325317),(1445,73753108942018619788140721),(1446,3023207),(1447,136905640345652),(1448,1116976830227316788),(1449,9445872508951536042172),(1450,1153060608666992819),(1451,16980549716),(1452,1035925232349929606),(1453,262470492037476332793191841836),(1454,16980549684),(1455,1098981675319402643),(1456,1098995419684708499),(1457,75264044851098923214028950),(1458,135251876823103),(1459,1711436584387518493),(1460,9445872513898734166197),(1461,104464947265671),(1462,127005405552775),(1463,135252682129555),(1464,9445872513898734067869),(1465,633901773675270397285614624942),(1466,16443031702),(1467,134153036538004),(1468,1053947328648847525),(1469,136349240836228),(1470,633901773822875873974379053213),(1471,1253462),(1472,2353017036080758018233946767392788),(1473,1071984270166769830),(1474,1071984270166769833),(1475,139100368904340),(1476,104465350074518),(1477,37783212016545651845988432),(1478,9297843613625530097688),(1479,8892375584755768656008),(1480,1153060607593250925),(1481,3383655),(1482,1720439935351873598),(1483,9445818464103182475345),(1484,950352440175247492),(1486,1139510222869659781),(1487,309520677302483314084187455536),(1488,1044961022799683748),(1489,8560158544446727987336),(1490,9445818439365110866080),(1491,77380587593332631719485609),(1492,703187724824897537175839735820),(1493,118209446723734),(1494,9445818464102981640328),(1495,1085473624411127944),(1496,9445872482559699689625),(1497,33249297426094277888819238),(1498,77380587620358628872519861),(1499,4612068869479717904404),(1500,1711436585662906428),(1501,136349642825769),(1502,869298093920936096),(1503,9335097462319832473764),(1504,105558753746969),(1505,711652310518341665),(1506,3449175),(1507,3137879),(1508,14130737436900431904838),(1509,255925562459845447475708817036282975138932281755877380),(1510,14020592917858611003484),(1511,5111771407403575510474127448834244),(1512,76171182140357687318487176),(1513,1139539361270243502),(1514,12544308438262644121620),(1515,15200680120022244499481),(1516,15385147574505182036028),(1517,309521886338924840862301519904),(1518,309521886338924839761984585760),(1519,1153058410315284711),(1520,262473514794756239832709087236),(1521,136901345706132),(1522,1540284404713799750),(1523,1540314091997552710),(1524,1544788004811014176),(1525,74357940971349493784166548),(1526,64383048328718116948459667),(1527,9224471042172615540923),(1528,1724931989905834064),(1529,3121495),(1530,9445786914166779666589),(1531,12987016787982039646225),(1532,3514711),(1533,139100368904339),(1534,1711436585461653596),(1535,128654874362028),(1536,139100368904325),(1537,1040437078246555688),(1538,1035923583082487959),(1539,810733700538114069),(1540,9445818463007429894320),(1541,37782326446705681365180436),(1542,940937193163764738970586939412),(1543,9187541525778134745284),(1544,3579060210201176481821),(1545,35062427851553545898213396),(1546,1153027620096827559),(1547,8892402627796626964589),(1548,9445818460800285515857),(1549,1153058410315186405),(1550,5192920853161189796119410466226348),(1551,67102393593621030745907350),(1552,9297861642867715055701),(1553,14020376745076497219676),(1554,117658348167263),(1555,126035128930346450769559629),(1556,810732055700734004),(1557,1531305793096949828),(1558,134153036538020),(1559,74357940935336641831592114),(1560,8634116660276118233255),(1561,636376444237482486235549663284),(1562,1720506462113841270),(1563,66497856896837421320347788),(1564,1099004215777730733),(1565,37783433354950489835978772),(1566,14020088509751603462227),(1567,107598936367221066481573956),(1568,14610298737421724516418),(1569,1026918033095172228),(1570,1098984424098472084),(1571,1032498818955718821412696924228),(1572,1053946228801650845),(1573,14020088509750529646652),(1574,3023201),(1575,279807093712985204193264795680),(1576,75566055071195379098968221),(1577,8855139778500810186773),(1578,1098981675319574661),(1579,1098977826827509908),(1580,1139547611433148648),(1581,1139547611433074881),(1582,1878051627853185044),(1583,1121500772766572697),(1584,12544673243026466422804),(1585,864776896871931929),(1586,563003283292282909),(1587,869298093987987615),(1588,1540284404713824326),(1589,12986944724889839869981),(1590,12986944728738600034329),(1591,114852565098911132782731356),(1592,56497240725228058554211164224613949522),(1593,7121298999746992791697),(1594,1053948428361834670),(1595,9445602264932722991264),(1596,1157563657733275761),(1597,74357940975871238910394519),(1598,302093037066771034634017554480),(1599,1720443782971269151),(1600,5801001907481576369783034735730710),(1601,9445786914166779674781),(1602,14093875484396838723671),(1603,105565935476894),(1604,136351522684969),(1605,1139539363686260881),(1606,77379886400861957086511249),(1607,7822122132367738052740),(1608,9076870068535266394281),(1609,8634035592734449189021),(1610,1720442135448969310),(1611,12544348966810663755796),(1612,34156213156235533949059120),(1613,74357424264355398253084825),(1614,16644841556),(1615,108203399286036679835312198),(1616,128452648465125391567962148),(1617,9445786914167584981137),(1618,3137895),(1619,1121523316177813670),(1620,1053948428496093356),(1621,963857191877664901),(1622,16443228326),(1623,136353871487108),(1624,126035128867289459990429732),(1625,1843286),(1626,9445818461905300660384),(1627,115154464449364470646194212),(1628,9445818439364506919072),(1629,9261364533069014925476),(1630,1053948428361777309),(1631,4612068869479717904409),(1632,1720443782971244575),(1633,136904970150000),(1634,15975024496765919461384),(1635,9445746381770938777757),(1636,125355601207437),(1637,135253286338695),(1638,9150684042235256955014),(1639,66497856833789775383339156),(1640,33551491928950896100589612),(1641,1153027619291521184),(1642,9076838540034976899143),(1643,1135024764445753439),(1644,1130537659506532500),(1645,77380587620352029118341288),(1646,9445818461905300717728),(1647,77380587534779238151790760),(1648,1031423832416821381),(1649,75564874335441879278280861),(1650,14130737436900431929366),(1651,103366240837765),(1652,1040435979675148435),(1653,9445872513900143747260),(1654,136901949825174),(1655,1080990368634101844),(1656,136348636086288),(1657,73753035317191151377784965),(1658,12581242475301330321500),(1659,124807187701924),(1660,124806717800596),(1661,9445809432165856174240),(1662,1067447680156934276),(1663,140754200363189),(1664,127005539614855),(1665,279805581928377254618262143007),(1666,633901773306308479369782558880),(1667,8301827554674377605256),(1668,67102393539577835217404049),(1669,74961075454362628134158481),(1670,1720442133703827487),(1671,1116972981131706408),(1672,114852565098911130903347229),(1673,1031423832416747653),(1674,135255970693295),(1675,135252078354582),(1676,107598678099293235598630948),(1677,9335183033458511675542),(1678,108203214782563847118823462),(1679,127006345150639),(1680,127006345175190),(1681,1747442840008957956),(1682,10066845735),(1683,564567155771003225575670390932),(1684,4612077878328575647773),(1685,135251876954175),(1686,999895335282401430),(1687,262468981064678267941168398340),(1688,1843353),(1689,36876591321705837203021846),(1690,4612077876679308206102),(1691,8855301943827497287845),(1692,74357940971355542574514324),(1693,9445872497403912102053),(1694,1080994217999442085),(1695,66498779337639292866560134),(1696,633901773896662859063968047278),(1697,1053948428160475281),(1698,869298093987987519),(1699,123314603042287727034376258),(1700,64079746868077093224218708),(1701,111225344864159682825683021),(1702,1116998822943662096),(1703,37783285731459404239716384),(1704,4353868500592792944672),(1705,1107991623151902870),(1706,1108003718786597023),(1707,118210453479583),(1708,1117010918041362462),(1709,1117018059497611305),(1710,12544308441011691626564),(1711,1585320401255530525),(1712,1585320401255964704),(1713,287231409033736142290602426388),(1714,13577880060690558484528),(1715,9445872510600199241915),(1716,62871780364728738858016908),(1717,7084274891259944075280),(1718,108203214796074646000934950),(1719,7674638256169058181253),(1720,11732683208822041722910),(1721,579421832369791269522193391749),(1722,53199119357155448965939336),(1723,435807185773826451725500874887),(1724,14093861976346131390495),(1725,35062427860559644097486873),(1726,968379483134885918),(1727,292183169190877666690411528214),(1728,12987070831176964505632),(1729,1711436585461653564),(1730,114857251049340192068108348),(1731,623996742056093833370596147360),(1732,1032479775865302696979031826468),(1733,14020088509750529458235),(1734,1720439935150202927),(1735,1135025313731870844),(1736,14020088509750529499195),(1737,869298644079050780),(1738,139101174407316),(1739,139101174407332),(1740,210014640627806),(1741,881448370657337264750505599044),(1742,134702322122836),(1743,389329884951174371177438968872876080545810),(1744,8154415732221512163463),(1745,8892375587506359509128),(1746,108312969494662),(1747,123314344747336099095494722),(1748,1585320401322639391),(1749,1026940575633997924),(1750,118210252152982),(1751,1720480069204230238),(1752,4624914339080907636745215457599633),(1753,102763306875732796166021140),(1754,1153027620096835759),(1755,1153027620096835743),(1756,519970067997303138912428745599190470869036),(1757,1711471770639171676),(1758,9335151509363249086651),(1759,136353871487006),(1760,70729281737441757120159897),(1761,1153058410180960485),(1762,117110941851805),(1763,136355616866513),(1764,76171588000250308236583080),(1765,107598235332395619655786537),(1766,1134993975838253151),(1767,9187505472788638302376),(1768,8634058124478226407589),(1769,37783211944483109401493536),(1770,37783211944482007742152735),(1771,594282856124500891624589729940),(1772,14942340134597927993410),(1773,14610298741271156064322),(1774,30225949706249592599789572),(1775,103065427659189656555765810),(1776,12987070831177568526368),(1777,309520072249205628368878567444),(1778,1031430430090764457),(1779,1085496166010273969),(1780,77380587593332631719485585),(1781,9445602263833278390417),(1782,761196308224704647),(1783,959366236432547868),(1784,959376134184804486),(1785,13023923784178958221332),(1786,287231409033736142291944603668),(1787,1031445275242807444),(1788,1121527164602982497),(1789,38825129559574344707721234465485113576522139844649),(1790,467979118283264725948107030560),(1791,36876406926330942429298720),(1792,72845455265533977341075596),(1793,1153059510028239080),(1794,131957436063918),(1795,12544348966810663755801),(1796,13171497736768634634308),(1797,7674638256168252850309),(1798,1107989973884592297),(1799,2393596711475411674350242536931350),(1800,20771580998661322183949483926203129878),(1801,138555311210687),(1802,981902380739747991),(1803,139100368904345),(1804,309521886338974382107604000793),(1805,9002857884217955819673),(1806,37783101313563761341874224),(1807,37783285731457754636484630),(1808,131957302001805),(1809,9445872513900143747292),(1810,1139543212580937888),(1811,235302871089214),(1812,1153027620096704671),(1813,12618126954048994861078),(1814,292183169190877664491052728342),(1815,1153060609539883240),(1816,37782510954692559136620573),(1817,472928157434875828505397166100),(1818,1720437186975481918),(1819,14093821435703349223455),(1820,134153036537877),(1821,20771581045703950444968154482511970326),(1822,73753035317174659844440212),(1823,1044943978355556433),(1824,140754200436917),(1825,73752887527039391577047172),(1826,633896029395852145253445492884),(1827,62870636653085369849487496),(1828,15385021453372368527389),(1829,76473782561666368001245357),(1830,4605264515551255970321735744643434198921101356),(1831,12986944727638283100185),(1832,140754200461544),(1833,959370086871089300),(1834,139104932995253),(1835,53199193144132843315724369),(1836,1153058410181042345),(1837,12986944724889504325663),(1838,12544222866020157857817),(1839,1121523316177100897),(1840,1121526065091354820),(1841,52896666541324006669254792),(1842,1720443783441211454),(1843,12987016787982039638033),(1844,292183169117068167445876023318),(1845,1720480069405302815),(1846,77380587633871627314798765),(1847,6235715653377287422097),(1848,12986944728738600329247),(1849,1121499673456427156),(1850,1153027619291398207),(1851,1080994217999245484),(1852,76473561187228334476247204),(1853,12987016787982039588881),(1854,12986944727638752878617),(1855,12986944728738600050713),(1856,7084364959959796064320),(1857,9003056070092773687460),(1858,1135039063399170237),(1859,9335097462319832506541),(1860,111225344864159681416273961),(1861,4612172457770383720468),(1862,4058720597062372016160),(1863,72845344589573134576918664),(1864,9445818463007429746864),(1865,8560081978854747472005),(1866,136354877857879),(1867,8560329674634894049415),(1868,1044962118485704840),(1869,12618104424505516113942),(1870,1108012513872912534),(1871,959366238378950809),(1872,74357498235990272392872086),(1873,1139547611433148647),(1874,125906229428372),(1875,887297097791094932),(1876,810740302977540228),(1877,125906229469332),(1878,75564874335441879278264467),(1879,73753035317191154666340501),(1880,1044928033423917189),(1881,1040424433796546693),(1882,981901280825409620),(1883,9445872508950931742893),(1884,131957436039345),(1885,103367511432038389123325971),(1886,12618036870511105581135),(1887,127006345150630),(1888,29319919496391666742583325),(1889,4612172460519766794272),(1890,887308094182588581),(1891,9334917296341484306460),(1892,10330793692020162609172),(1893,127008962560169),(1894,37783285790007848797437984),(1895,37783285790007848797380640),(1896,711647912471830561),(1897,626471413061316077540284399773),(1898,9445818463007429492817),(1899,981897982155882520),(1900,633901773896676369865131942062),(1901,792726454291046533),(1902,720660063086346385),(1903,15827837891681710678038),(1904,8560158537849188262024),(1905,761196308224721044),(1906,309521886338924840860489351197),(1907,1044928033289609351),(1908,31058303747765227726485680817637741508883378126852),(1909,114852565098911131373150253),(1910,32519705027659348935003224510071125509804759826468),(1911,1720439936224288855),(1912,14094852763865636397081),(1913,8634089656273022886021),(1914,1022438075987951764),(1915,1585320401457225760),(1916,9150292209824074612868),(1917,1044931881915711623),(1918,1044931881915850887),(1919,68915856128044663374594180),(1920,138555176222744),(1921,136905304703000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc2a780070959 0x354463485311d7a 0x129c58384650f1e 0x25e42c08a790926) (w 0x2a6c3d3898d1546 0x2abc76989ac833f 0x170c12d86590cae 0x2c1c01c84790b82)) (q (w 0x16cc55284a70b16 0x2c020ecc98d010e 0x11ec2428a7918d2 0x9f40cf84af03b2) (w 0x21c15982b1050a 0x3bdc284898d1dfa 0x2c8c30386270c56 0x23b44a38bc5128a))) (q (q (w 0x218421d83191296 0x253445183ab01e6 0x67e1028419008a 0x2a6c55587211a31) (w 0x251447b86a50d6e 0x7663588a910f1a 0x2aac3d382751ad9 0x21c35b8a9b0552)) (q (w 0x76412586890d4a 0x251c2f186b11522 0x26340cf862b0632 0x10ec1d5886101e6) (w 0x25344a588a311da 0x8143038419008a 0x1de413e83a2808b 0x3ce3f78ed30ede)))) (q (q (q (w 0x1f341d1827d0599 0x1d020cfc76f0ef2 0x2eca0ecc2e905ba 0xb4631d86fb0d16) (w 0xc9e43a886704f5 0x358a1aec7910af1 0x16d46fa44858c02 0x18043fc45798bf6)) (q (w 0x4400a892a8cb3 0x42a390ca83002e 0x35402488b506ea 0x2aec01181a30c8a) (w 0x15243eb87d30ac2 0x2c8c5668bc50a9a 0x3b3c30d8945128e 0x1e2c29889790f82))) (q (q (w 0x12b20d1c7a90c02 0x12427383759052 0x188c011846701aa 0x15342a485611576) (w 0x252c5918bc511da 0x1e2c2988945128e 0x3b5a011c7a90c02 0x331a322c5f30bbe)) (q (w 0x1b8c3a347a5997a 0x1fb43e585f69077 0x1fc49448538fd2 0x215e3528b6d0562) (w 0x221e158802b0555 0x1a02460cc890115 0x237e3be87750d4a 0x23a617782ed0395))))) (q (q (q (q (w 0x211a133c2670cbd 0x354085481f903e 0xe8413e8bfe8217 0x3a72423c7b1073a) (w 0x4a42ae49118f6a 0x1df41e449718f46 0x4e42b24b038eee 0x273a5cdc7a90c22)) (q (w 0x2ffe36586c90d42 0x2ffc663c58f1505 0x2a841a689fe97ff 0x3a763da81849adb) (w 0x3242782cbff1549 0x324636586c90f6a 0x120e62088a90905 0x1fa2783c5951549))) (q (q (w 0x33443fa4f098f22 0x2b5e3e08ad69e17 0x1b1c238879f0cb5 0x1bec5cf4f0d8d96) (w 0x2a5c20983191e1f 0x1b347844f119e0a 0xeb450c4f098d8e 0x27fc32182c51b9e)) (q (w 0x2ae43068cd09e27 0xd347894f158fea 0x3c1c76b8f111542 0x1e9c25a84bb097e) (w 0x3c245548f05152e 0x10f6220843d154a 0x10f4345868d1ad9 0x27ba21ecf05152e)))) (q (q (q (w 0x10f454689ef8f26 0x113a21ec441154a 0x25140f88acd1846 0x1f04300861b1d9e) (w 0x308e3c38a750b82 0xe7a36cc6d916b5 0x200c7844d6d8522 0xe7c60283a09e0b)) (q (w 0x3c4e2c189889e23 0x1ec41cd83631ad9 0x2aa40fd8f089adb 0xb246b641fb8592) (w 0xe7a78bc667087a 0x30161b18ab5180a 0x387278bcf171549 0x2a8439086d10c02))) (q (q (w 0x12ec25a880d101e 0xeb476b4f19897e 0x12fc25d84b50b2a 0x27fc78b8a19154a) (w 0x163c2c485f69e2f 0x1f9c20284bf096a 0x2a943c888031e0a 0x3c1636386cd1552)) (q (w 0x15fc3908c2314c9 0x12ec25a858f0b12 0x2a9437d87a7097e 0x10f478b834d1542) (w 0x1644409443d9e0a 0x3c5c1a687d10b2a 0x2c62611c43d1e0a 0x1c842e08601042a)))))) (q (q (q (q (q (w 0x15fc4078a6514ea 0x1a2c5468aa51e1a 0x12fc25d84b50d12 0x3c6e3e086fb0f4e) (w 0x15dc31685c114c9 0x1804490832511da 0x144410a8b110e52 0x12ec25a880f0e42)) (q (w 0x3c6c37d87a7097e 0x308c76b8aa1154a 0xd344a98f05087a 0x12d418c8f170696) (w 0x2a5a21ec4bf0976 0x22c221ec43d17fe 0x11ec5f344bb9052 0x10f455248b1874e))) (q (q (w 0x1b343c887e6887b 0x3b1432d49218d8e 0x4640bd49538cba 0x2f9e051808a9623) (w 0xb1434e86a506a9 0x1cf2611c43d0592 0x273c541880b0a56 0x2a9436586c70d92)) (q (w 0xb24162835306aa 0x1a6c5524353887a 0xb24162835506a6 0x2ce432e42c5887a) (w 0x1b1c16582c9151a 0x308c64843538d96 0x28406442c5858a 0x2ce60a4839c86ab)))) (q (q (q (w 0xc9a611c73b094d 0xd8c1cf4f058daa 0xb5416c864e9e2f 0x7960f281c485ab) (w 0x226278dc30316b5 0x5542b58c7b0012 0xe7c1d180e5085e 0x28641b187970f02)) (q (w 0x1b342ca89890756 0x28c436582cb0592 0x2a943d88aa5087a 0xd8c63d83a28013) (w 0x712165c7b10f2e 0x28622b5c1c7005e 0x2aa244cc7970756 0x1a2c78749219242))) (q (q (w 0x173c6058dde9e1f 0x2622605c3e3192e 0xebc4c44ddf8756 0x28c478fc5951e3b) (w 0x26004843d13fe 0x2a92790c3e116b5 0x170449040098012 0x16ec3e949218b66)) (q (w 0xebc7894f238f86 0x1dd41c24f1393fe 0xa8c1484f258eca 0xa7432f42a3809e) (w 0x1bfc5ad4f27854a 0x37c2bf85428dff 0xd8c5f187810aaa 0x1b2c25f86cd0f62))))) (q (q (q (q (w 0x245528797053a 0x28c47838dde853b 0xa7450c8555887a 0x10f47898a30853b) (w 0x1b341b187810a86 0x28643cb87b10d96 0xa440098aa50aaa 0xb1400482c9053a)) (q (w 0x3c72004c545097e 0x2a940048a650b1a 0x10f4518829d13fe 0xa762c689888013) (w 0x29d2162c87d1551 0x30ec298843d8afe 0x40466387c11242 0x1e545468a650da2))) (q (q (w 0x33fc3de8a190f26 0x16544c482c50f62 0x1b24004873f1542 0x2c8c63842c58d8e) (w 0x186c0d18945151a 0x2a5c37d86c70a62 0x2a8436586c9139e 0x2a0c2e08787101a)) (q (w 0xb144018aa9101e 0x15542c68a648aab 0x15564c4858314ea 0x11f42628025114d) (w 0x27cc32687d308fe 0x1a2c31d8d190c32 0x3c3454687850da2 0x1f0452486bd14ca)))) (q (q (q (w 0x251456688f70f4e 0x186c4a38bc50bc6 0x2aea326c6010df6 0x2f143268ecf02c6) (w 0x1e9c300861b128e 0x2a5c2aa843d0df6 0x2a0c5508aa9139e 0x1b24407880d1006)) (q (w 0xd4a2aac2c50d96 0x4c209829105a2 0x31ec13a854319da 0x1b341b182cb0f02) (w 0x2a843c884bf0592 0x2a0c4e78a970ffe 0x1b2c36482c51002 0x2a0c2af86010f62))) (q (q (w 0xeac50c82c51002 0x16544c485551462 0x3c2a165c43d0b12 0x3bac21987a71aa2) (w 0x2afc56f8d911772 0x18b447388e5159a 0x170440b87410a12 0x1b1c364861d042e)) (q (w 0x2a5c3e080091492 0x28c41d789ff1922 0x29946638aa90f0a 0x27fc50c83530b12) (w 0x28c416283af0756 0x16544c482cb0aaa 0x26242aa8a311132 0x8bc4d442c58b2a))))))) (q (q (q (q (q (q (w 0xd4e1fe89a88597 0x178c68c82950cdd 0x25144a389ff11ee 0x1a2478c861b0d72) (w 0x1e9c31d8785058a 0x203455086fb0da2 0x2e4c47c8dfa8867 0x18ec49989391276)) (q (w 0x17042bb8a64887b 0x1ae44ff843d0fa6 0x1e14344843314ea 0x1b443d387c1058a) (w 0x2a5c4068aa10df6 0x15563d38ad68867 0x7c4105835308a5 0x330c16243538012))) (q (q (w 0x19361da8b5a8aef 0xa7235ec6b90589 0x101450c85f7075a 0x7ec3c88f090fce) (w 0x12fc25a86cd1552 0x1af45f389ff0d8e 0x1724165845283f7 0x10f451d87d30796)) (q (w 0x2600487850da2 0x2414ec6ad1519 0x1a243d386fb0f82 0x15dc5ff8a97058a) (w 0x1af45f38a8313fe 0x37144d4400983f6 0x2c6476785c914ca 0x271437d87c10c0e)))) (q (q (q (w 0xd4c6b687a7084e 0x244c483ad1432 0x27fc5f38a8303f6 0x2ffc54b82c90d7a) (w 0x10cc14e40098aee 0x2aa44078a83058a 0x265ff80091006 0x3c7c16286b913fd)) (q (w 0x2182004c0091462 0x1b4c5ad41fb8526 0x2f2464a429d8daa 0x17415842c58f4e) (w 0x181438287f28593 0xdac0a78bec8597 0x11a432843538a7a 0x27f42b0425184a2))) (q (q (w 0x4ec414443389ce 0xf543ea44b5826e 0x1f0464a44bf8f8a 0x17de2e48c6c8aef) (w 0x1af620b841510f1 0x2a92363c42708a1 0x14c461340098012 0x32543ab866e8d93)) (q (w 0x7e431546cb8df6 0x1b4e03d8b108d9b 0x1f1617d83030cdd 0x22f23f3c36b118d) (w 0x91a43ec1230226 0x152244cc8050816 0x2cba453c4671b36 0x231e307856109e2))))) (q (q (q (q (w 0x174e43b88e10ba5 0x33c27f80a90925 0x1b743ea44ff894e 0x2486233854891c3) (w 0x4b24c4c3ff1d8d 0x26a66ca8d97006a 0x1fbc4e2c7bf0fe5 0x87c11a89be93e7)) (q (w 0x28666ca8a9293ff 0x79a518c01d1bb9 0xa5468e4a498316 0x46c1fe8d26852b) (w 0x1b8c354874694cb 0xffc404845294eb 0x11f413b8b5a9507 0x2124001814084ef))) (q (q (w 0x132c4bc8da717c2 0x8bc53241418b6a 0x1b2c6928e349093 0x2a364148da694cb) (w 0x1a0a54bc0091a35 0x36bc1d04aa1851e 0x32a2552c76f0f7e 0x2aa600483a10842)) (q (w 0x2afe27384f10e45 0x12b256bc7c91af1 0x1fe43fb84f10f8e 0x2fb66ca89749793) (w 0x2ffe3e483b50fed 0x309e37186a90cbd 0x15342a784cb1bb9 0x1336266872a98db)))) (q (q (q (w 0x12b2638c0311d51 0x238a266cd47099a 0x1ddc32d4c7b8296 0x32a6377826a9923) (w 0x2bca166c0090599 0x244a14af38012 0x2fae0048bea9287 0x30725fac00917e9)) (q (w 0x241fc4c1d8012 0x31260048c4887f3 0x31d25e7c009179d 0x2465e4c758012) (w 0x22de00488b6997b 0x32d2641c0091905 0x245bc4cb58012 0x330e0048cdc96f3))) (q (q (w 0x213a0c9c0090325 0x245e9484f8012 0x331e0048d3897a7 0x42646c0091919) (w 0x2468240118012 0x328e0048ca299bb 0x350a5b9c00916e5 0x2400a4d058012)) (q (w 0x5e0048016802b 0x35ca68dc0091a81 0x246494d258012 0xc5e00483169927) (w 0x3892693c0091bcd 0x242d34d398012 0x35060048e448b4f 0x2d2a645c0091915)))))) (q (q (q (q (q (w 0x2476c4b4b8012 0x2d0e0048b429a87 0x3bca6b6c0091da5 0x246e04d738012) (w 0x36460048dd09af3 0x1e92423c009108d 0x2407947a58012 0x30c60048c3081e7)) (q (w 0x207a004c009033d 0xe0a0cfc97901aa 0x31144d04d9b98ea 0x37064088cb49b5f) (w 0x2b226e8c1550739 0x4fc0854ac98f42 0x2094447410b92f2 0x28cc10f89aa904b))) (q (q (w 0x89c10f8950911f 0xd343634d6b9ad6 0x3660bf80d89bbf 0x20441a68cb90325) (w 0x379e3d08e3c9973 0x27fc4d0822b1321 0x389613e8c749bf7 0x1aac12d86e70cb9)) (q (w 0x96c373865e9c8b 0x2d0c2254ea98d56 0x2d0a769caf31d8f 0x96c1594ed987e6) (w 0x1f342f34eeb9af2 0x24dc5a18b731bca 0xffc5418b470666 0x10845a145e78f3a)))) (q (q (q (w 0x334a541c453089e 0x2a0c1f9884f1686 0x334e13082ae968f 0x3bce4b781011369) (w 0x379e12f86b11bcd 0x129a71ec6b11c79 0x1a647414f07810a 0x26040808a109d07)) (q (w 0x3c2e31d86509e13 0x286a786c27f055d 0x25d2789c98b0202 0x3c66603896d020e) (w 0x3c7650981011305 0x3c7e28c84871589 0x3592794c6b71811 0x221c5c185090632))) (q (q (w 0x359614286a5158a 0x3cae1a786b70561 0x7841fc8335018d 0x3cb604a81c30396) (w 0x2daa797c0ad018d 0xd0c1664b6b8296 0x97c6164f31866e 0x95c5544f338f42)) (q (w 0xb3279ac38315ca 0x2a0a79bc42d0856 0x1b1a79cc235080a 0x62c7634ed99db2) (w 0x100619f84009d8f 0x338a79dc109033d 0x95c6164f3d8eda 0x2c6058805a9e7f))))) (q (q (q (q (w 0x3440e5833507f1 0x38f27a0c51f0132 0x13542534e3d84be 0x44c09189289e87) (w 0x1f0c2d24f4592da 0x149435b87449e8f 0x3661af80d89e93 0x1fba7a5c84f0899)) (q (w 0xaa27a6c6ef081a 0x10841664f4f809a 0x2a0c469884e9ea3 0x3d561b189109ea7) (w 0x1a94488877d147d 0x25dc5f6898e9eaf 0x12d427384ac97db 0x3fc3158d611dee))) (q (q (w 0x3d6622b860102be 0x3d6e51b8b871331 0x3d762af861d0b2d 0x3b4a7afc2851d7d) (w 0x95c7924ed38316 0x3d8e3be839e9ec3 0x112c19f8ed30389 0x179e40485e69ecb)) (q (w 0x2bc41e4827d0599 0xa0c6e84f6795e6 0x8ac76c8a829ed3 0x9d43654f6b9012) (w 0xffc66c8b689edb 0xf241664b698f3a 0x3dbe79b8b8899b3 0x3dce2048f7197a6)))) (q (q (q (w 0x5ac13e83370591 0x3dd679882b08593 0x26e279cc8091e71 0x9745548149028a) (w 0xd8c1c18ae504ae 0x1ac45a182b29eef 0x5ea6f2c25f1bca 0xb327bcc06f028e)) (q (w 0xcfc5794f7b8f9a 0x27764ee84531efb 0x28527a8c4251ea1 0x1d947064f7f9c6a) (w 0x2acc1c48c491e6e 0x3e061b1825d156e 0x3e0e0a781551255 0x3e165498b871345))) (q (q (w 0x3cdc1d18c491ec1 0x1c0c3fa4f619a5a 0x2a745e98f329f0f 0x10b45c44f899516) (w 0x2c8c31d88a69f17 0x13f40c24f8d91ee 0x3dd20c2c7b51d96 0x3d5c488849906d2)) (q (w 0x9ca7bac6b7050a 0x20442d34f8f812e 0x3cdc60f82cc9f23 0x109c4088ba4983f) (w 0x3b1e65e8ec6974b 0x72a7c9c7030e49 0x1e646484f9587f2 0x324671186ab0dc6)))))))) (q (q (q (q (q (q (q (w 0x3e5e44382730555 0x3b9c77e842b16f1 0x201c2264f9996d6 0x219c6204f9b869a) (w 0xccc65e4f9d84f6 0x3e865418c831f3f 0xfa43ed4fa3845e 0x2faa3edc8c50b9e)) (q (w 0x3cdc70648c58292 0x1e5c1c38c571892 0x2dea7d2c3630f62 0x2ad27d3c155029e) (w 0xe0c12b8ae51e6e 0x3e947d38d2d1892 0x1fc1544fa99f02 0x2af404d81c105be))) (q (q (w 0x1ec41cf8f3703c6 0x3eae0aa814f125e 0x17e41108fa91045 0x13f43404fad81d6) (w 0x3ec62c789c89f5f 0x3ece4d680fb1319 0x2c2c7d88fad0b1e 0x26827d6c6010c22)) (q (w 0x26fc4c08fa501f6 0x2c2c7d68a871422 0x3eb6308860101d6 0x3ed64da8b871395) (w 0x129a7dbcccb0d05 0x18f401d4fb988ca 0x3eee62687288c7b 0x2a6a7dec2211f51)))) (q (q (q (w 0x11a401088f71e16 0x4e408589451eaa 0x14c469a8d0d026a 0x1f040ce8eab1522) (w 0x860758b87155e 0x345c55a8c4903c9 0x315c7b78c488217 0x17a4085876515ca)) (q (w 0x3e9c30a86131416 0x3ec41108f811f7a 0xf44487410b86c6 0x2f6c38388e701aa) (w 0x14c47678de11c5a 0x11fc2e087c10f52 0x3b8c4c641e5886a 0x2a6c0f281f1042e))) (q (q (w 0x2a1c7c08fa71eaa 0x2abc010810b1392 0x294c7d680eb170e 0x2fc69a8aae8043) (w 0x4d40a48a231392 0x20a420c8bc8817f 0x1247c68adf033e 0x38b447388e50b5a)) (q (w 0x2a1c0f88c6b0b86 0x3d5454d85911dc6 0x3ec08280f5017e 0x2a4401089ad1f66) (w 0x1ea47d6853114a6 0x2a22010c0eb1d56 0x16542c7898f1cfa 0x2a4c3ab86510a8e))))) (q (q (q (q (w 0x104c73287f71f6a 0x3e94624827d073e 0x1ec475587a9170e 0x92c1b18797070e) (w 0x26820cfc0eb17c6 0x151e5dc85cf0b82 0x3c2e4d78c6b1511 0x3dbe4c88c6b137d)) (q (w 0x5144958c6b0031 0x3ec4c04fbd8296 0x1c7c21d4fbf9342 0x31ac5e18e5b1356) (w 0x1fe47b78fbd1f7e 0x9f41cf8413085a 0x151c785835d17a6 0x23944a5819f0b1e))) (q (q (w 0x2fe445188f7159a 0x2aec46c88d11596 0x331c12e83cb026a 0x1ec43cb8be3070e) (w 0x10c407583630042 0x208c010c7a91f5a 0x85c0a48974833f 0x4d469a8e2d136a)) (q (w 0x16544ba45478f52 0x28540f282170e3f 0xa1475041e59412 0x11ec2a381e50d46) (w 0x1ec429885c1086a 0x874796892e83cb 0x2b5c6cf4547829e 0xf42a389b50832)))) (q (q (q (w 0x255c0768859010a 0x35842d9850b1a8e 0x38b477b862b17ee 0x25d407880ff042e) (w 0x2194472894b0b2a 0x2aec46c8acb17f2 0x1ea40758531026a 0xd7450d819d1412)) (q (w 0xc5427e40ed943e 0x244446f839d0a8f 0x15826b0c2851eae 0x2fe44768abb1eb2) (w 0x29926cfc7a90a62 0x28546cf894b1212 0x3b45a289751ac2 0x79450f835d1436))) (q (q (w 0x1ea47d6819f1422 0x3c62076c021143a 0x2874076819f8b2a 0x39423040218042) (w 0x3dda076c6410f02 0x1b0c7d98b391c4a 0x28d44e48fa9084e 0x26da0f2c0eb162a)) (q (w 0x1e5c1c38fa507fa 0x3e0c5544b3986c6 0x2372750ca29137e 0x3cdc0a7839f1c4a) (w 0x25ba7acc36302aa 0x2faa7b7c99101f6 0x3a842c98f6f1eb2 0xe1c62b825d1672)))))) (q (q (q (q (q (w 0x7943d8879717c6 0x3ac2fc86010c22 0x3ab40ad41e586c6 0xe7c13e8283059a) (w 0x2fe44a58e650826 0x4d45118fa71576 0x2adc3b382571552 0xff45bb838315ca)) (q (w 0x2abc1b187a90abe 0x7e44e44ea19b2a 0x3ab609a81491c5a 0x2aa468b82571b35) (w 0x37f45724d9b86c6 0x3ab47718d9b03e2 0x3ecc2e78591150e 0x2abc3e08ea1135a))) (q (q (w 0x3ac2988a351b2a 0x1fda6cdc1e50f52 0x2aec2098bf91296 0x1f0409a839f1bfb) (w 0x312451b8cc704fa 0xe1c3d48b8707fa 0x7e46ea4ead86c6 0x26e447180190b86)) (q (w 0x52c0a28d951256 0x331a7b7c9d50292 0x3dde1b18c571552 0x2f8c12e85931edd) (w 0xd8c3cb83870796 0x2664712839e9edf 0x1f5c73285cf0826 0x38961e583630f82)))) (q (q (q (w 0x2fb407d8d931331 0x2b344a58f6f1c4a 0x4d455d88d117f2 0x1e5c1c38ead1eee) (w 0xd8c0f28d9b0f62 0x2a0a0f2c7a901d6 0x203c21384511f3e 0x184450889b513fe)) (q (w 0x203c7d04bed8c02 0xb644124d9b846a 0x1f4c1da83031c4b 0x170455c8b2f0fae) (w 0x2d3c7284f6f8f82 0x287c40186b91f3f 0x24f44a58f6f1f53 0x25d46cd8a111b3e))) (q (q (w 0x1ea40ce8bed0b2a 0x79450e819f140e 0x7962c38c74833f 0x2722010c021033d) (w 0x7c410d84850832 0x16445438ee30b82 0x2e1c5578531017e 0x67e09c8d34817f)) (q (w 0x2b4c20b84151e41 0x11f42bc848517b6 0x10d410b85c11536 0x3e9c5438f550c02) (w 0x67c4e4810b1f02 0x2abc3e080bf131a 0x14c47558b871522 0x3da205fca530042))))) (q (q (q (q (w 0x27241108fa71ec2 0xa0c1b185f90c22 0x167c26585d28217 0x75c2a787f909ea) (w 0x2194591894b03b6 0x2fe469a841903fa 0x2aec4e488d911a2 0x14c409a8fa7125a)) (q (w 0x3cfa790c7a914a6 0x3cfe2168f371892 0x241c4a58a651555 0x2abc46a8bf91132) (w 0x272409c819f1576 0x2a6c3b2876f1e7e 0x3c847aa83a3073a 0xd8c298861d0216))) (q (q (w 0x165c141819d0f52 0x44c091898d16f6 0x157c2a280bf0236 0x170c6f940bf8042) (w 0x18ba085c53118d6 0x2e741c18aaf0796 0x1f046054b9d84ba 0xe1c62b8f709817)) (q (w 0x18ec6058aeb155e 0xd8c7d38f551536 0x2e765ce8eab1522 0x293627a87571499) (w 0x76c6868ad70ff2 0x219447b894b0876 0xf2c12582f31146 0x16f446c88d117f2)))) (q (q (q (w 0x2aec1c3838917a6 0x4e45758aaf125a 0x272430884191a52 0x16444c68209173a) (w 0xd8c2988eab1522 0x42c54387a914a6 0x42c5844b9d935a 0x1f041f185e09817)) (q (w 0x19bc020816a8bc3 0x226c44f8b930cf6 0x248c0208cc48cf7 0x1af436a87251236) (w 0x1bec31d867b0876 0x106620888110ce 0x173423380910aa1 0x182430780408aa3))) (q (q (w 0x11f4020467b8f52 0x19ec4968e0f0b7a 0x1ac4548863b0aa2 0xcd455589690df6) (w 0x3b6c54d83191e62 0xbcc13e89d10732 0x31541e58bd307ee 0xd8c14981351f4e)) (q (w 0x263410487a914a6 0x17845578aeb1816 0x2e2466c40418a62 0x95c06e8f37152e) (w 0x3dcc62a8c2d025a 0x302c1b185450082 0x26b42f08aaf15d6 0xfc1ba40418a62))))))) (q (q (q (q (q (q (w 0x1fe400e817f09ea 0x5ac0eb81db0a9e 0x21444328b231296 0x16f446c88d117f2) (w 0x4e44968abb0b9a 0x1044e486110832 0x2e74605898d0412 0x14c43d480bf135a)) (q (w 0x26e2020ca530042 0x5140a58c7b1a6a 0x3e9412e8d17026a 0x385c70d8be31892) (w 0x1e5c3d883630236 0x85c2e08484817f 0x3ec44b789bf0aa3 0x293233dc5311a6a))) (q (q (w 0x343456b87f90b3e 0x252c21d81d703b6 0x2fe4451886511ee 0x2aec0fe88d911a2) (w 0x295c66b8fb5125a 0x104c33d898f1526 0x3124179827d073e 0xe1c7d2824b0796)) (q (w 0x157c7558b8717c6 0x2fc3cb87b106c6 0x56a440c7a90a62 0xe7c79f83091e9e) (w 0x1ec41b18c4904fa 0x227e1c0889b8f2e 0x25ba491c1130abe 0x259a526cf4502aa)))) (q (q (q (w 0x129c7c185090c02 0xe7c150829f0b1e 0x55479b8da508be 0xa8609a87a90f62) (w 0x104c2a8858f137d 0x2934150815b0736 0xd8c298855f1a6a 0x3dea526c257026a)) (q (w 0x11841cf878104fa 0x55479b846311c6 0x1c0c3808eec973b 0x2b5c3fc87570f8e) (w 0x2fe447b894b1a1a 0x18444c58abb11a2 0x263c4c1896f06ba 0x3262605c7a912f2))) (q (q (w 0x26fc28483190c02 0x1ae42c784a70562 0x271c5c086fb08ca 0x27044e1835d0c76) (w 0x29a4e1c5311396 0x174c41f8889017a 0x13d422a84cb095a 0x153c3fc859f060a)) (q (w 0x252c0b581d703b6 0x2fe442888651646 0x24b455d88d911a2 0x1ea4298861103fa) (w 0x12bc23c8f1e817b 0xac45c18a451d72 0x272c4e1835d0d46 0x1342098c0b017a))))) (q (q (q (q (w 0xf41cd82831996 0x95c5268b9d02b6 0x248c3e78f330496 0x4d444081130246) (w 0xd8c010855f0a8a 0x6743cb87b10862 0x2fe2988041017e 0x10bc5cc8463185d)) (q (w 0x3ddc79f81130246 0x33b468b83a30506 0x1ec42188363017e 0x227a05fc0410f2e) (w 0x10644d8459f8226 0x164c4dc80191256 0x9740a481450296 0x1ae467f483f97c6))) (q (q (w 0x1ec432087810fbe 0xd8c3cb83871d56 0xac424c8b829103 0x56c07288810d46) (w 0x11541ba48818abe 0x1fe400e817f09ea 0x5ac0eb81db0a9e 0x21444328b231296)) (q (w 0x16f446c88d117f2 0x2f44968abb0b9a 0x1a8c4e1861103fa 0xf4665804d0562) (w 0x2de46058d151102 0x247c1df867b17a6 0x14c420983951e6e 0x4d43d487b10862)))) (q (q (q (w 0xd8c62b83871d56 0x20fc5f1824b0f2e 0x5fe0108041017e 0x9f41428b3f01d9) (w 0x9740bf839b073e 0xd8c7558be3070e 0x3b602087970f62 0x5fe1ca82a71e6d)) (q (w 0x39642498c230565 0x38544d584b90d72 0x19044d187811202 0xa9e4d287b10abe) (w 0x18e44d586fb1235 0x198436783190e6a 0x1abc32f8cff0566 0x1ae42a0467b8f2e))) (q (q (w 0x24041e189ab0822 0x269433d89a3054e 0xd8c29885450bc2 0xf2c3d487970862) (w 0x15062c78a88854f 0xa9c33dc9af0216 0x9d413e828517a6 0xa401b817f073e)) (q (w 0x342608cab04ba 0x3b406d8171025a 0xd8c010855f0a8a 0x3b605f80410f62) (w 0x12dc08585930e41 0x44400c84bd0962 0x202c72c4019823e 0x15442c789a0854f)))))) (q (q (q (q (q (w 0x19ec29885e112da 0x37c54b87808bc3 0x3ccc09682570c82 0x17845e984c10f9e) (w 0x104c1418f770032 0x3d546768d170746 0xd8c010854501da 0x2fc02087970f62)) (q (w 0x15142ca812c8033 0x340a5812c8083 0x2f4c48f40bf81b6 0x170471640ed870e) (w 0x19ee3088ea08bc3 0x1d945758e6b073d 0x1074782483f86c6 0x2a6c71a86cb1a32))) (q (q (w 0x92c12b8f511d7e 0x2ebc555883f070a 0x23dc483894b15ae 0x2aec46888d517f2) (w 0xa0c02687a90c22 0x19ec0898b7b007a 0xa4c09a8fa71392 0x3ccc5488ab706c6)) (q (w 0xd8c79a467b87fa 0x220612b8f50907f 0xa0c1d1839d1e4a 0x19ec41f811316f6) (w 0xd8c51a83fd156e 0x2ce43088eac8cf7 0x28b244fc7970f62 0x1be467f8b831336)))) (q (q (q (w 0x2fe44a587f90d72 0x104c4db86111576 0xe6c141815500ae 0x24063d4813511ba) (w 0xe6c0ad82a11739 0xd8c2af89011ea2 0x1f3c12b87970f62 0x44c08d855f0b3e)) (q (w 0x220446e42a18246 0xe8c62482830f9e 0x48c1508ced1a2e 0x19ec3d8889f0226) (w 0x20fa150c01906c6 0xb345bd83c901c2 0x3d441cf827d0506 0x2b943b3825704ba))) (q (q (w 0x24f46dd8b770706 0x2abc2e78c971666 0x2a422cfc3631b2a 0x32e47998aab18de) (w 0x24f45438b151b76 0x325c4968b330c02 0x1ea455787c10b9e 0x47c65589a9039a)) (q (w 0x4d406d80bf16f6 0x26b42cf855f0a8a 0x2e2233dc531146a 0x20fe1fd8c751ea2) (w 0x230c4e48adf1981 0x2ad464b8413084e 0x2206298876515d6 0xa0c1e480dd16f5))))) (q (q (q (q (w 0x1dbc5c4839d059a 0x30b412b8aa91ea2 0x19ec41f888118aa 0x14c451a89ad0b3e) (w 0x163c514459f86c6 0x26dc308892d0b86 0x315c12e87a91eb2 0x1ec41b18be3070e)) (q (w 0x19ee4cc81350f2e 0x28a423d8c631115 0x239c35c858f0ace 0x325c4618b231596) (w 0x28b451b87ab0b9e 0xe7c13e828517a6 0x1304014803702fe 0x2fc4bb815b025a))) (q (q (w 0x266433d8e8101b6 0xd8c298855f0a8a 0x2fe09a859f0f62 0x315c63a8f511c19) (w 0x1e5c3d883631ce6 0x7961b181e48acf 0x36c0f284c10081 0x167c3d880bf0ace)) (q (w 0x2f4c3178a368083 0xb3205fc5310796 0x95c32080df185e 0x13043e78f3311ba) (w 0x1e5c4cc80ed017e 0xa0c68b8ced1eaa 0xd8c2cf87b10746 0x2aa412b87ce817f)))) (q (q (q (w 0x1ec402080bf03ca 0xd8c00c82a10b3e 0x1ae415540198042 0x24b2020c2e505be) (w 0x284430080bf8b82 0x76a150c7ab0b1e 0x2144432816b007e 0x184405e8abb11b2)) (q (w 0x3cdc3e889b503fa 0xefc2098431081e 0x77c7d5403f8f52 0xe542188c870acf) (w 0xfc38f459f8722 0x287409a819d0b3e 0x2fda2cfc0210032 0x255c317cabb162e))) (q (q (w 0x284419a8601042e 0x287435c858f110e 0x106405e467b8f52 0x4d401e8155136a) (w 0x19ee33d8a1a817b 0x16544ba80bd125e 0x103c16687d106ba 0x10c400c8a1d0042)) (q (w 0xda41b58135033a 0x1ec41cf8041081f 0x1062cf8019143a 0x284430085c113f5) (w 0xfe450f859f9046 0x64010804104fa 0x5fc0984041826a 0x25d20bfc0db0292))))))))) (q (q (q (q (q (q (q (q (w 0xc2401f8edb1852 0xefc0bf842f190e 0xfe09a84310a8a 0xaa476d816f0261) (w 0xe7c20782e505be 0x28743d88545007e 0x6402080db033a 0x1cd440b403f8042)) (q (w 0x28541508a1e8083 0xfc13e828507f2 0x8400c8135143a 0x34d42b389b4807f) (w 0x5be1c881350a62 0x81416a83290875 0x3a742e98b5b1426 0x1c0438187570b3a))) (q (q (w 0x2b5c26586f914a2 0x252c2a787f90fee 0x2fe44518b2311ee 0x27ec55d88d911a2) (w 0x1ea450485310c22 0x287450f835d1436 0x24bc04d81c082ff 0x53c79b81e303be)) (q (w 0x5bc0bf89b502aa 0x6450e80210826 0xfe01f8135033a 0x19ec35a8337110d) (w 0x1ae4758416f943a 0xb34150c25903bf 0x25d40b7c92f02de 0x34d44da814902aa)))) (q (q (q (w 0xdac09a8a1d0a62 0x2f40b742d586d2 0xda416a859512ea 0x8401f839f06d6) (w 0x67400c8a1d0f62 0x4d42cf403f826a 0x241c4a586ca817b 0x3040b7c8d517f2)) (q (w 0x200450d8a110c02 0x2d3c50f8e5106ba 0x4d435c87ab017a 0x9d41428a15143a) (w 0xfe00c8021007e 0x1654098803503bd 0x287401f854501b6 0x1b2c50d403f8032))) (q (q (w 0x287c483894b06ba 0x2aec2e088d517f2 0x163c508860113f6 0xa1450e8a150f56) (w 0x8409a803f04ea 0x86c6f6403f8032 0x91e4008246817b 0x38d44a58bf90181)) (q (w 0xfe41238a110c02 0xd744da8a1b085a 0x28542cf8a1f02fe 0x1de45ba819d0042) (w 0x6450e87b10746 0x5fe01f839d0826 0x28fc18a8f7509f9 0x1df41ce86a30cca))))) (q (q (q (q (w 0x2842123c7b10746 0x25d42a882d58b1e 0xe742098021017a 0x2f600c8a1d007e) (w 0x3cdc05e82a1125d 0xe743d883a306d6 0x2f600c8a1d007e 0x2f44da819f0e3d)) (q (w 0x2f600c8a1d0a62 0x2fdc2848f0712ad 0x85c232847b0c56 0x23b44ba854f0ac2) (w 0x1ae42ca8b23178a 0x38d44a289471296 0xa863d485310c02 0x350c09c842d1369))) (q (q (w 0x164c40085eb12ea 0xd7450d82a11422 0x3c3c50943918826 0xc6479886af1436) (w 0xa401a8edb055e 0x103c2ca8130881f 0x5fc1c88a1f017a 0x15143d48247142a)) (q (w 0xdac3bc8b750042 0x28743d883a306d2 0xfc1ce84130032 0x28442a8871e817b) (w 0x2d3c1d084130b1e 0x4c650e87b10eda 0x284410b86010bc1 0x14c42ca858f12ea)))) (q (q (q (w 0xa1450a87ab143a 0x105448788e682ff 0x15442e08de1082e 0x85c09b813b0c02) (w 0x16542c789751422 0x8429887c102fe 0x5fe00c8a1d1412 0x16fc42382cf16b5)) (q (w 0x15e42098417082a 0x85c30082a11c5a 0x11f440089751422 0x1ae43388e51168a) (w 0x28543d58a090a62 0x287c1ae8a511436 0xfc13a813102fe 0x2f41428a1d0042))) (q (q (w 0x6c41341318032 0xdac167892f0d7a 0xa8420983a1108e 0x25d450881370276) (w 0x286c09885950b1e 0x840bf8a1f06ba 0xfc50e87b11412 0x2f41428a150506)) (q (w 0x42c16a403f8032 0x2874010803f132e 0x24f47b7403f8032 0x15344618b3315be) (w 0x200c12240bd8b82 0x3ea20bfca1f0263 0x1ea45f68a11017a 0x281c298819d1b36)))))) (q (q (q (q (q (w 0x113461a873e817b 0x286c1e5834d0d6a 0x1b3c61986d10fae 0x2ccc61d8adf127a) (w 0x173c64b87c11186 0x281c3c98b4f1426 0x1abc3688a128543 0x203c1538e511436)) (q (w 0x29444068e5085ab 0xb54508861b0d72 0x1f044618c3b15be 0x5fc29885cf192e) (w 0x170c496417f943a 0x4d44078a110c02 0x1a8c14282471ca2 0x14c43d482a102fe))) (q (q (w 0x2f44cb8a07143a 0x8400c8a1d007e 0x343c06d839c8033 0xe6415582af0612) (w 0x97c75582930d62 0x2a447998bd304fa 0x3aac7c24021955e 0x97c44d8f32807f)) (q (w 0x5fe35184fa817b 0xa0c6248f3310f9 0x38b2150cd170746 0x29f430085c30422) (w 0x1e2c3a485311346 0x18046fe839a85ab 0x4d405e8a7d10fa 0x67401f81130abe)))) (q (q (q (w 0xd8c0ce803f0542 0x2f4c020403f8f62 0xdc13e82b31e4e 0x36c096839900fe) (w 0xb54755825f1e66 0x1062188545026a 0x180454786fb1765 0xa865498a7d06ba)) (q (w 0x2a2447286011639 0xa847998bd31e16 0xe8c2098f8904ea 0x1047aa8ced1a2e) (w 0x163c2ca8cff007e 0x1ec41b1874d0d72 0x1d2c3c3878b0042 0xfc4d440418e92))) (q (q (w 0x28ac50c80db02e2 0x28da01fc5451526 0x79413e82d597a6 0x5c405e812d0732) (w 0x1abc7558f3301b6 0x1ec42af8545007e 0x3ccc41f82d4807f 0x104c7c482750542)) (q (w 0x3d546768d170746 0x1d34020858f007e 0x1e2c01087b106c6 0xfe3a4874b0f0e) (w 0x32543f98e5f1429 0x2f612d8bbe8083 0xe8c1ce8f370efa 0x19bc09c8275136a))))) (q (q (q (q (w 0x165450a8a5112ea 0x2aec23d81351d96 0x251c5e285e30ac2 0x200450886010082) (w 0xd743578a1b1ca2 0x287450f8a130f62 0x1d343c3878b007e 0x643c187490e96)) (q (w 0x21479540198a62 0x50c0a38b7a807f 0xcbc67882b08543 0x282a16ac2930632) (w 0x25a21c8c51b0a42 0x814716440f8696 0xaf41c3451b8c06 0xaf61b381130312))) (q (q (w 0x9fe19b827f0561 0x15463e5861516f9 0x18da2b3c6151415 0x2bac44c88050aa2) (w 0x15461108aaf0816 0x26b22c9c7110e85 0x16762d985c316e2 0x239a2cfcd191535)) (q (w 0x13d40c045d39f1a 0x76c0eb87f90652 0x228c432894b0876 0x184455d88d917f2) (w 0x8544b4418183ee 0x1786067896889eb 0x2dea31bce391259 0x1ac6bb4671809e)))) (q (q (q (w 0x1af637d8c9e8cf7 0xb3238fc6ef0599 0x1a9474b4743977e 0x179e11c85e68e9b) (w 0x2f4c4f48cf70e85 0x1d0e15782b3060e 0x208e12f80870d62 0x11741668d0f1e19)) (q (w 0x19845df8367006e 0x27a41c18cf7070a 0xde358825f0526 0x31ba41fc2310895) (w 0x31241c14881987e 0x3824328488b8236 0x97c3a148998f16 0xa0419a82aa8e87))) (q (q (w 0x226e23388988503 0x215a3a6c0730e99 0x11e4562489f8616 0xc2c75c8e05095e) (w 0xa1c5b6848d1706 0x95c166428780e6 0x24061c3838306ca 0xd0433d490f9892)) (q (w 0x142c23e86769247 0x44c47149a98bfe 0x7fc71649b18246 0x2d7c143892a9373) (w 0x27924e1c40b156e 0x27963cb88031c06 0x2adc5af828711b9 0x279472a8999145a))))))) (q (q (q (q (q (q (w 0x15142d985c31312 0x1b624f4c6b90f2e 0x292c22e46d98dae 0x2d7c46e4a199c7a) (w 0x170c4f289891332 0x26e24f2c7970b66 0x1d5c77649b98c06 0x282c3888f48948b)) (q (w 0x1f2c3748f31059a 0x2e9c3f587ed0f9a 0x1ba640286b70a4a 0x25a22a8c5eb0aa1) (w 0x252c5734a4d8a22 0x158446a8bf9120e 0x1c1623e860f0e0a 0x2dea562c2351f41))) (q (q (w 0x3dcc4e44ae78506 0x1ba258bc1350272 0x2abc575840b0bd6 0x1b94237865e963b) (w 0x2cfe1908f929673 0x3eba5b8c3ab1315 0x2dd61428a3f13a2 0x383a123c285048d)) (q (w 0x2df63d4860f08fa 0x197a5ccc3ab0031 0x98423a82b30e6a 0x197a5cec6ab00fe) (w 0x2fb6358826108ea 0x18f613084750c7a 0x302e00c83ab161d 0x302a423cf37108d)))) (q (q (q (w 0x1dc43304c0b8c3a 0x10c440a4c238eca 0x1d445ed4c299816 0x2ee45f98aba8ea3) (w 0x2c2c5f9c5c10c02 0x232a617c78f07ba 0x2ee402489391e76 0x1e3c2988435008a)) (q (w 0x2c2c465c5c107ba 0x57400c87a9185e 0x232e4658bf2985f 0x26025f9c6031ce1) (w 0x302e6178c0b1732 0xeac1ee878f1195 0x302e60587a90032 0x117a617c30516b5))) (q (q (w 0x41c0854c339996 0x16546144c358f1e 0x30a45cc898e9853 0x5544714c0b9816) (w 0x78c0e24c29829e 0x1a6474c41e39eca 0x325e3808b5a987f 0x33043f98ad7083a)) (q (w 0x16ec566894b11de 0x24b44688bf90b96 0x4043c786111576 0x1a942cf4c9f8f82) (w 0xaa444388f90496 0x32f43ea827d1272 0x16cc0f183cb088e 0x1b443ed8c3b135a))))) (q (q (q (q (w 0x2aac3c7863d1522 0x71a2cfcfa700fe 0x18f619f84471da6 0x3b6c225827d1979) (w 0x1f54319863c8fab 0x3e9c2cf812f005e 0x20441b68545084e 0x2c543e0898d0202)) (q (w 0x2aac3d48c9f1392 0x294c51a898d1022 0x2c2c60580190a62 0x16ec5ad412f826a) (w 0x163c097459f8b96 0x32f413e8886825f 0xbc31e4633888e 0xbe31981e30896))) (q (q (w 0x30ec4d08dfb0b66 0x3e0c213878f0fb6 0x2fb453e41e3937e 0x3e0c0f186cf0da2) (w 0x1f0464f86b9137e 0x26044068a850f52 0x2a1c5208a291e12 0xdb42988135025e)) (q (w 0x4be5858c0b0032 0x79c1a58615016d 0x32f4763844b03d6 0x18ce1f48cbe83c7) (w 0x109c5788b8903c5 0x4e464f41e3846a 0x18f40f189c88c7b 0x2aac3d48633135a)))) (q (q (q (w 0x294c51a898d1022 0x302c2c780190a62 0x109c200884683c7 0x26844df8dfb0803) (w 0x2a143d486330c7a 0x29045148981101a 0x2c2c09781e3150e 0x4be60580190a62)) (q (w 0x302c0978aef155d 0x2ae41e58d44825f 0x2b344a581e38fae 0xd340f888d117f2) (w 0x18044098e2d1576 0x1e3c29887a90f82 0x2abc2e08a350c3a 0x2c2e1a58d6e8fab))) (q (q (w 0x288c65cc6a5110d 0x4d43ea4cbf850a 0x1f560978c0b0032 0x2ccc56f893d03c5) (w 0x3b8c075854d1186 0x26b20f1c7c10a62 0x78c0f8822f1c62 0x1e3c4098601069a)) (q (w 0x263455785c10c3a 0x302c51a812f0032 0x7c422541e38faa 0x1f5c6f084130796) (w 0x1f043008ab9069a 0x2b7c51a861d1026 0x24f459188e71186 0x1704080854d1666)))))) (q (q (q (q (q (w 0x78c3c78531155e 0x1ea40978c0b0032 0x1f562ca897683c7 0x1be428483430e81) (w 0x26dc30d8623108e 0x4d409c8adf11ce 0x24b44618b230d9e 0x1f54080854d1876)) (q (w 0x205c35a87c10c02 0x187400c878f0a62 0x302c51b85c103c6 0x20347814cc5825e) (w 0x1444585894e99af 0x259c78c81f10a12 0x24a4300892d1c5a 0x14c43618149029e))) (q (q (w 0x1f4a585c1350b82 0x252c3e0861b0e36 0x259c4688bf9159a 0x4d45858c251576) (w 0x17043c7836d0abe 0x1f0464a89849617 0x2fe44a58595048e 0x12ea66cc6011576)) (q (w 0x1c6c61d4d298e02 0x170429887c10c36 0x2c8c56f88e70c46 0x78a6a1c54d1186) (w 0x4247744d458b2a 0x2c8c364854d01ee 0x11f40d189450092 0x261437d8c95058a)))) (q (q (q (w 0x18046a282470f82 0x14c466b8b0b19b2 0x78c66280190f1e 0x1b2609785c112f2) (w 0x2c2e2e085311a85 0x1b263648d45131d 0x223c4d581350801 0x271c3008b67125a)) (q (w 0x17042a68b33127a 0x223e3c785310202 0x18b2585c6011615 0x223a66bc2150a22) (w 0x2c8c4738e7d1616 0x1e3c29885c10a9a 0xbc471488f8202 0x1b0c213814f043e))) (q (q (w 0x190c7c782b2805f 0x2f841a5823101a2 0x74284850b12d6 0x5ac3158bf700ba) (w 0xbc4e58cab03fe 0x23944d7854f0d72 0x16fc2da88511646 0x234456585b30b86)) (q (w 0x4d455d892d11b2 0x1e3c1b685310abe 0x2ab452b810102ba 0x2034364888f0c02) (w 0x302c00c81e3198a 0x87c200402f825e 0x241c4a58a648803 0x2cb266cc8d517f2))))) (q (q (q (q (w 0x2cb61c785c30416 0x272c66c81391575 0xbc1238401153a 0x180459689af155a) (w 0x2034364888f0a62 0x302c09781e3198a 0x11044ef402f8032 0x1ea4017412f9686)) (q (w 0x78e584898c805f 0xf743c787a91195 0x2abc51a81e30d93 0x232e51a8b990032) (w 0x1b1a4efcfa31359 0x31944ef46c7844a 0x1b1e4c686c71392 0x2c3a4efc1351259))) (q (q (w 0x2c4a605c34d0d8e 0x2b1454189ad0796 0x188a541c239155e 0x2a1a562c54d164a) (w 0x2a0e4c685311506 0x1444771813512cd 0xd2c4d68969045e 0x2c2c36380eb020e)) (q (w 0x26343c787a90c02 0x646058aab1506 0x1b1e4658aaf005e 0x1f4c31186f9172d) (w 0x259e3e086010c36 0x2c8c4738b33127a 0x4042a688c315be 0x2a0e54385c10a62)))) (q (q (q (w 0x1f6c4d682351bbd 0x14c43c786cf0f82 0x252c73a87fc9627 0x4e43088abb17f2) (w 0x26b411a8b131392 0x14c43d487c10fb6 0x1be4367834d0f1e 0x1adc1a68f491812)) (q (w 0xd343c78aaf1506 0x6436388cb005e 0x18cc7d089ac8ffb 0xbc11580190a62) (w 0x232e36388cb155e 0x4e452987a9193d 0x3a62541caaf1556 0x2a0c4e44b138496))) (q (q (w 0x1ff400c86c71196 0x232c5858a869197 0x1b1c08087fd1556 0x1b1e55780190f1e) (w 0x16cc4fd47fd8b1e 0x1abc3c98e509197 0x2c961d58a369507 0x1f5400c86c9161d)) (q (w 0x306431146c98d8e 0x1f04300861b1876 0x28ca5cbc5c10a62 0x1ae43e08b9718de) (w 0x230c56f8a831456 0x2ccc49e8b2311ce 0x14c451485c10a9a 0x1e3c36481011732)))))))) (q (q (q (q (q (q (w 0x1ff4363802f0032 0x263c2ca86c68d93 0x28dc1d586c9172f 0x259a364c0190d92) (w 0x17040d14967869a 0x273c5ccc6f90347 0x16544c2817f0ed2 0x1bec0d14c0b8d72)) (q (w 0x30742518bac8347 0xd345cc8c9f8e8a 0x1b2458786b90c86 0x262a5ccc6c7005e) (w 0x302c2ca8b990346 0x68e363802f161e 0xa1451f84990561 0xd340bf87691733))) (q (q (w 0x242c0b54c0b8d6a 0x17413a81391a3a 0xacc15581f113fe 0xbb417489a11986) (w 0x1d1c36786f70fb6 0x1f0438b84af0a2e 0x404321878f0a62 0x29fc3d586f9069a)) (q (w 0x1ec4728876d1a2a 0xd3435a8c9f1816 0x1b24017858f0c86 0x242e00c81a30d8e) (w 0x18f44d08dfb1f41 0x290429887a90c66 0xbc485858f150a 0x640d186c70d92)))) (q (q (q (w 0x1b2401789668c7b 0x2c8c47388c315be 0x17042a68b33127a 0x14c40d181010c7a) (w 0x223a485c0190f1e 0x1b24447c4310f52 0x640d1863d0d8e 0x92c1bd41a39216)) (q (w 0x242e2ca89828c7b 0x68c363802f1506 0x366c31989a293ff 0xbc5418a7d0a62) (w 0x27fc0d186c70d92 0x259c44741a38032 0x2c8c47388c315be 0x17042a68b33127a))) (q (q (w 0x68c3c785310202 0x1b24017801913fe 0x18ce5cb81a38d8e 0x272c48481391dbd) (w 0x113413a84271a3a 0x1bdc17482ed0556 0x2a7425785170e8e 0x2e6437c8d150e2e)) (q (w 0x223e321834d193e 0x272c4b581390c5d 0x3e8410f81f10462 0x223c5568b2d135e) (w 0x1ec472887690eda 0x1ae430087a90a62 0x1ff45448a831526 0x1b2401780190c66))))) (q (q (q (q (w 0xdd2017c1a30d8e 0x1a1a0d1c47f08fa 0x39244d643758efa 0x61418a839c8c67) (w 0x3bb2363c2851d3a 0x1c0438186a51626 0x1fe454d87570f8e 0x252c71a8d0d15ae)) (q (w 0x294c4688bf911ee 0x1b2620c86110f52 0x1b4c0878f9916f5 0x1ff60a4821b1dc6) (w 0x1fe427683051b71 0x2fe4432894b03b6 0x146c55d84c511b2 0x354430085311112))) (q (q (w 0xc163d48419040a 0x2dec5b58eff1dcd 0x1ff477186d3021e 0x63c56a847889db) (w 0x2dec39d8f31094e 0x1adc0438ee70566 0x33442df889a831f 0x321c1ce82751766)) (q (w 0x18ec321824b04e6 0x16b42df8cd08e77 0x63c13a847b1766 0x14c42a2873b055e) (w 0x1804321808714a6 0x18ec3d48d510d6e 0x12b42e98626831f 0x63c00d88291b4e)))) (q (q (q (w 0x3dd454d870502ee 0x3544300878f0a62 0xf2c3d48419040a 0x13b409e813f079a) (w 0x1141ec8305026a 0x294c38c87fd1392 0x30d44d688190d6e 0x190c2c88431150e)) (q (w 0x18ca0c7c01906da 0x19bc15289030ffa 0x213c31d86fb0896 0x2bc45c48a9b04ea) (w 0x52411284271ac2 0x2aac54387a90a62 0x11fc17d8f9c854b 0x38d43658b7d1dde))) (q (q (w 0x18ec37d8f8d0c32 0x643c782930a62 0x252c46a890711a2 0x174e3d48abb17f2) (w 0x1ed4142812f197d 0x294c09a85d31536 0xbc4038aab0c02 0x15342348a8c8c67)) (q (w 0x25141258b231702 0x104c2208e350552 0x2ac409e8b6b0506 0x33642e98b7b0206) (w 0x2a6c075810f0c76 0x18cc6b086d31dc6 0x272476089ad045e 0x643c78531054a)))))) (q (q (w 0x18043d4808714a6 0x201c5558591150e 0x63e017818f146a 0x288a152c5110e51) (w 0x2a6a319c819173a 0x98461f82af1eda 0x18cc4038aab1446 0x23545fc89071296)) (w 0x1ea404381351576 0x164454386010d62 0x15246e38fb88e77 0x447c5b30bbe)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089819494550180372486),(4,1139548705978130582),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,6235476935654773530676),(16,1116992224732610660),(17,7768425352015874300990411751727170),(19,515044718053547161499015979150),(23,9297920179767735935061),(25,108313439240333),(27,76473708774690071015497897),(31,132502493905041),(32,63475687685751986353216215080694956084),(34,436884902009806879),(48,1121523314164293729),(64,9076870068535265902742),(69,1376296),(79,4482939936853616213817596201468037),(81,1843241),(88,59848285179034901876375687),(91,113260906021007),(92,896311993962717318),(94,9335097462319832473769),(95,2535593389368158013299027756630036),(96,12618036868861838139414),(107,12876304794493026664514),(108,1072080858955935917306779172883),(118,604172774658078561908974387348),(121,5132053815797784654259658146685078),(129,103367511432038389123375111),(133,35062427829034446907219988),(151,9482734445509794406566),(152,1139547611298537641),(153,123160269340830),(160,144296340892049234050952912644575064154118),(168,968373436358566035),(183,103669742972519786595729446),(191,1153058410180960425),(192,88308405958355408118454231236537530938718981519024150),(194,1080990919531282601),(199,5213193337480725907414173184876629),(200,66497856775239681491239059),(201,9445746381770133438623),(202,75564874335441879278280851),(204,954848893111279751),(207,4612077876679308206105),(209,2150190460839210870385628521054212),(218,62870636581021727692275848),(222,66800826099900788803485832),(236,8892402627796626940069),(239,1121489227089215621),(241,16643784728),(242,1107991623890280617),(244,68010268423848631332905102),(246,6494006103054195196039),(249,20605184100368234344513846969725632540),(253,4362510377),(289,62870599741582824055120008),(290,140754200461481),(291,136904701190294),(292,126034870648897925869617202),(296,881448370657337264749968433157),(307,8707908163811694452869),(315,144296839210555928168030771995941166981159),(317,1324083581899038726),(319,8892375574860163776647),(320,8560329677933764706449),(323,594281345077942879772140953732),(330,7261394825205866787613916289900581),(332,37783285686418458150166550),(334,2292182188181463838263381710028846),(336,1116980129031184516),(337,1035925232752582793),(338,111225344864159682556985361),(339,1121530463808921769),(347,1031423832416788613),(350,6936791010669057196179),(351,16712015912),(354,36876406926329292692013126),(356,5679671446245557931197953103544340),(357,14093861976346735681615),(358,12483674284),(360,4169428086951623770150),(361,500916249433740747871160036878566971506754),(362,74961960866556814138286129),(378,108203214755541699464142895),(386,18611342116593474191902394610652274710),(395,1153027619626934417),(397,14905446628855839596585),(398,302093037066762025235068084265),(402,981902380337037398),(403,32038674249289998237229062),(425,117108659953811),(426,4219246329085289787507094672441476),(430,139104932995241),(432,32038858743756181790359570),(442,9076870067983295602854),(449,103366241058964),(454,9445872482560035258516),(455,12544222866021097578525),(456,1117016417277452433),(460,8560104494653659848837),(461,136901949825159),(462,12752044182),(466,2892057),(476,1139542110049312935),(478,1270082716897075218),(508,139100905914525),(512,9187347836354843353238),(519,1116998822339616784),(537,945889557525548140653600972879),(538,4612122915425703477313),(542,63306876910826094671536316229660483625),(557,218259904036963),(558,108311694327940),(559,109411205955716),(560,116008275722372),(561,124804368744580),(565,1459212463857246212),(566,1116979029519540358),(572,1026937276964839556),(576,1468220762757849127),(577,262474119257666047147430658054),(578,287231408959926647997627367444),(585,1035945575865442438),(586,73752592523266994566766726),(598,15053020595190753755202),(600,112709740839044),(602,15089828501747556081668),(603,113809252466820),(605,30830486412040401280090116),(606,120406322233476),(607,14020088509751603191861),(608,136901815607429),(609,37783433336941040001228877),(614,555401969594952438438998576675246869856304),(615,703177750449056501326776868884),(620,7564052382712339865754),(622,1139516820744937641),(630,41210773952919132242620345029307342998),(634,1116971878934913049),(636,77380144848956866029813934),(637,1153058410180968679),(638,131957435981998),(639,38552277361872608387087029389998825608),(649,152464114477142015958780054190553332850734),(650,8855301951524280008862),(653,292183169117068167448157741078),(663,1139547611433148645),(672,138555176222816),(673,981902380739747986),(675,131957435982015),(677,1531274456545656852),(680,626472622171562579068424790140),(681,287231408959917638049996210196),(682,1720443784716410942),(683,136353803935839),(689,1540282755446259734),(691,9150598493086273863839),(692,138555311210682),(693,8117414157133615939717),(694,62870636653085369849487502),(697,4612077878328240087065),(699,1720443784716410974),(700,287231408923033159851550441492),(707,1107991623152033961),(713,77380144848943670346776751),(718,633901773896694355118328094805),(719,2535563671855448907461402672087084),(721,118210252128406),(722,126035018123768025208995866),(723,1153054008711315613),(725,1153058410315186357),(726,292183169190877664491053039648),(745,230049657534187803886760945699979436507158),(747,309521886338902317915691253780),(752,74961075454363176883257360),(753,3449191),(755,9335065917328211648665),(763,12987070831177568067609),(773,103367511418527590241263641),(780,1612350795918647366),(781,1720443784515035223),(791,2393604136999695111368416709230609),(793,636376142043119265946946183319),(794,106114617516182),(795,40545267412615382450660122544891928598),(798,93093376058321316285399060),(800,15436906723),(802,9335047910074916995096),(806,2150158270771006118244577354039340),(812,1720435537305329726),(815,1062977070777794724),(818,1071984270166614182),(824,1116984526607818884),(826,77380144848956314797605031),(827,29319919505397767626555414),(829,435807186105872349752217182343),(830,131404995559591),(834,9076883578782177681577),(862,108203399286038329102753862),(865,106114214781063),(867,1080990919531241622),(868,3824915389738687545627820973430857856568533023),(869,945894393228826604668931784742),(870,12986944728737794744349),(873,6235720159176139391109),(876,2535581007852476998544656895000622),(879,2271899778577775274351287710793772),(880,307042076661112988414421516332),(884,626472622282315125298069733545),(888,36876591366748432358686752),(889,1080994217999302828),(890,1135039063399170220),(891,1135037413527748780),(895,18777597050402363529304283675741339692),(898,35667149065317488119111742),(901,9482747966750479745108),(903,75264524642103917297320087),(906,131957436039342),(907,131407076245678),(911,1139541013222080686),(912,1008926177124515936),(925,42706581428307623014062245013223039061),(929,9335097462316812542088),(934,127004935749767),(936,309520979644560129890420490272),(938,210013029646387),(945,129359564235807841105625138),(973,1153060607123431581),(978,9445746381770133455005),(985,1071984270166999255),(994,108203214755541699262930991),(999,136901815607460),(1002,136902083084312),(1004,1711436585126035516),(1005,309521886338974375509729124381),(1011,7748348669620493910163),(1014,1153060608667254972),(1016,12618009843414641926169),(1020,210014103650366),(1021,194071185047614),(1022,9150629988592891699353),(1037,711654512695975969),(1038,1126004373065261210),(1039,19948382936384840604368900),(1040,963862685005914137),(1041,1139536611954204825),(1042,262462633392378466706752110620),(1043,1823994134176776196),(1044,1842008532686258180),(1045,959366236768223379),(1046,3579082729299630407712),(1047,72845455256526777146785932),(1048,11400650838089163833364),(1049,3547445),(1050,963862685744357416),(1051,3252489),(1052,3350797),(1053,77380587593332633129058480),(1054,3318031),(1055,7121298999746992775313),(1056,1769972931565568044),(1057,134705677934742),(1059,1121490876557942934),(1060,68916889154720540321357977),(1063,139101174472878),(1064,3547417),(1065,5192923329947888899567644306800796),(1067,69821960097858387293913112),(1068,3350811),(1069,2892061),(1070,14094852763866106617878),(1071,3547421),(1072,11274821685),(1073,262463237744553761983627837444),(1074,3547423),(1075,3252519),(1077,3350823),(1079,3547433),(1080,14352044320389790793794),(1081,14499618272979467206722),(1082,1783483730447679532),(1083,14794766178158820032578),(1084,1819512527466643500),(1085,1842030525603495980),(1086,8412530535465772695652),(1088,63145550647122476797166260155119796292),(1089,3416373),(1090,1787965337157812228),(1091,1044931881915957381),(1092,29319661219447289413885974),(1093,815247201072816281),(1094,3350841),(1095,3791471090716486428303947839611081481849053266),(1096,3350845),(1100,257522057164280582913217036324),(1103,591805160701616141641656188952),(1104,9187564043771103379480),(1105,3547457),(1106,3252549),(1107,7221379653189394876021174654615629),(1108,3252551),(1110,3318087),(1111,1044931881915940873),(1112,846825343151766330858523050071),(1113,124826092304153396034289690),(1114,126035018231867610875183154),(1115,139100369043604),(1116,80273342496875),(1117,1121523316177813639),(1118,1026900988382969956),(1119,277330608654923736974124138512),(1120,136351522816152),(1122,9076897062090651672724),(1123,115465033909158333964238927),(1125,66797431601719561951559700),(1127,1071984270167023791),(1129,1153027619224289430),(1131,37782695435645196773670965),(1133,954843394345042004),(1134,864771401797632064),(1135,1071983716921057446),(1136,114852565098911131977089069),(1137,1134987379439861884),(1140,8744747577974843482260),(1142,3514721),(1143,114852565098911132782338093),(1145,1080944183911415920),(1147,3416421),(1148,3449189),(1149,3481957),(1152,9002857884217687482516),(1154,614076597203564272095964356668),(1155,3481959),(1157,136904499298328),(1159,9002826355171669549204),(1160,127005539770518),(1161,963850593599782998),(1162,12618126954048994861126),(1164,2535603292889062664220725840937040),(1165,2393604140929220610521119093817382),(1166,3481969),(1167,623995531359238162279860240532),(1168,102762974766782726070222925),(1169,52292277418492987725455495),(1170,124826092412252981700476978),(1171,1035908187637710950),(1172,684627416702812184),(1173,1008886589873487968),(1174,292188911588520833979833827348),(1175,810728206269186100),(1176,657604719426961424),(1178,8560320698775009263749),(1179,1153060604975915181),(1184,3137877),(1185,127006345101462),(1193,604186074354943536044875022504),(1194,124825649627337670324174870),(1197,4501537032072843501599),(1208,8117526774614708363397),(1212,548888),(1213,37783101318059662709923844),(1220,1139514621720789020),(1225,9224227824150619873437),(1229,945863872685284066414375206974),(1236,34155954870289456265691158),(1240,9297974251003831173244),(1241,1616859344019447902),(1244,292183169117068167445875990550),(1249,2821376423085784627917347176419367233369907296),(1250,1720513054284562526),(1254,815235655193903188),(1255,9187550532977523703905),(1256,127005539819679),(1257,125906229502109),(1258,864775251229179968),(1259,9445872508951535780027),(1260,9335097462319832539309),(1261,1585320401323090000),(1262,77378373745318368485040281),(1263,373893559455931488629152194580),(1264,75564874335441879278198931),(1265,131957435982001),(1266,42041886261148160812594410907813716032),(1267,8117436686676624883865),(1268,42041886251244641789448345879468220480),(1271,17181909221),(1272,73752887527039391577047177),(1273,7748506940007999354957399547822174),(1276,107599010140684363347304516),(1277,35062317171089103640510484),(1278,1720437186371412047),(1285,136354073264332),(1292,73752924420522589851533444),(1297,136349710737540),(1304,30225949706249592599814150),(1309,14020088513050473963580),(1311,1044962122311188649),(1313,292188911514711338583723286548),(1314,32519783084352095310304041002267783739944772943908),(1315,1040456870329131143),(1316,57430876234641815261855886),(1317,1031423831812767891),(1318,1116971880009179217),(1320,1080990366486618164),(1322,9297870650066298150935),(1324,846776246755074181),(1330,945894394409440748332349448286),(1338,9445872508951535943856),(1345,140754200338601),(1355,1139548706582134934),(1360,9076843046387410583687),(1362,14094442973687169597534),(1364,1107991623152009366),(1368,12618036870511105556559),(1369,99517413433477),(1370,135252682383510),(1371,846776247090651269),(1372,1720443785051881534),(1373,12618104422856248696854),(1374,6383316631413488566420),(1375,13577312604388730724423),(1376,210013029818430),(1377,37782141979266043915526173),(1378,287231409033736142291944996884),(1379,2353039321721917269672125079879748),(1380,8449478080004806123673),(1381,3383639),(1382,3416445),(1383,3121505),(1384,309521886338974382107604516896),(1385,37783433323428041827393568),(1387,1720439935150284831),(1388,544759509646406076895413289100),(1389,12654610563498200170504),(1390,1540282755446104086),(1391,3383679),(1392,3137917),(1393,37783211921961261162004511),(1394,135802303979668),(1395,1116985627528806532),(1396,279805582186631672750512930848),(1397,16443154556),(1398,1157564209166024768),(1399,1157562001754161216),(1400,106114013454486),(1401,106115691282591),(1402,108203214782563847118823494),(1403,136901277941812),(1404,12080283700),(1405,136902083248192),(1406,12885590080),(1407,16644251732),(1408,1253460),(1409,1022421581635739802),(1410,10201235480),(1411,688152),(1412,16644251744),(1413,37783212016542352371523604),(1414,136899398991896),(1415,786456),(1416,5903665252851260653701),(1418,1116981224716894238),(1419,626472620252903030417124433943),(1420,36876591425296876916408352),(1421,36876406926330942429200416),(1422,74962293160159970139021436),(1423,103669742959008987713650758),(1424,309521886412797393246775394364),(1425,3416405),(1426,1135012667535564825),(1427,128103306002456),(1428,76473561187228334476247236),(1429,9003074083391570215081),(1430,29319919496391666742566937),(1431,1720443785052012638),(1432,3449173),(1433,3514709),(1434,1720443785052012606),(1435,12544200349122673803284),(1436,1085495068914720932),(1437,9003038032051945513128),(1438,57429843203460139597349006),(1439,13577312604388730609711),(1440,689132662241525788),(1441,106115355779241),(1442,12080848948),(1443,1153060605781156000),(1444,1098977826223325317),(1445,9002880407714322096305),(1446,3023207),(1447,136905640345652),(1448,1116976830227316788),(1449,9445872508951536042172),(1450,1153060608666992819),(1451,16980549716),(1452,1035925232349929606),(1453,262470492037476332793191841836),(1454,16980549684),(1455,1098981675319402643),(1456,1098995419684708499),(1457,75264044851098923214028950),(1458,135251876823103),(1459,1711436584387518493),(1460,9445872497404247711892),(1461,104464947290247),(1462,127005405552775),(1463,135252682129555),(1464,1080947480969355317),(1465,77380587606836832189685934),(1466,609139043437913678972766724255),(1467,134153036538004),(1468,105015844151461),(1469,136349240836228),(1470,33249297426094277419196438),(1471,1253462),(1472,2353017036080758018233946767392788),(1473,1071984270166769830),(1474,1071984270166769833),(1475,139100368904340),(1476,104465350074518),(1477,37783212016545651845988432),(1478,9297843613625530097688),(1479,8892375584755768656008),(1480,1153060607593250925),(1481,3383655),(1482,1720439935351873598),(1484,1044962122311008425),(1485,1540278906819698713),(1487,309520677302483314084187455536),(1488,1044961022799683748),(1489,8560158544446727987336),(1490,8892344059558377029791),(1491,77380587593332631719485609),(1492,703187724824897537175839735820),(1493,118209446723734),(1494,9445818464102981640328),(1495,1085473624411127944),(1496,9445872482559699689625),(1497,33249297426094277888819238),(1498,77380587620358628872519861),(1499,4612068869479717904404),(1500,1711436585662906428),(1501,136349642825769),(1502,869298093920936096),(1503,9335097462319832473764),(1504,105558753746969),(1505,711652310518341665),(1506,3449175),(1507,3137879),(1508,8276168940147118375255839714328638),(1509,255925562459845447475708817036282975138932281755877380),(1510,14020592917858611003484),(1511,623995533130310267332200071364),(1512,76171182140357687318487176),(1513,139100905971886),(1514,12544308438262644121620),(1515,15200680120022244499481),(1516,15385147574505182036028),(1517,309521886338924840862301519904),(1518,309521886338924839761984585760),(1519,1153058410315284711),(1520,262473514794756239832709087236),(1521,136901345706132),(1522,1540284404713799750),(1523,1843368),(1524,1544788004811014176),(1525,9076897062090651648148),(1526,129757741392005),(1527,9224471042172615540923),(1528,1724931989905834064),(1529,12986944727638753157151),(1530,1153027619291390109),(1531,12987016787982039646225),(1532,3514711),(1533,139100368904339),(1534,1711436585461653596),(1535,1720439935150301243),(1536,139100368904325),(1537,1040437078246555688),(1538,9076834016645147377832),(1539,810733700538114069),(1540,9445818463007429894320),(1542,940937193163764738970586939412),(1543,9187541525778134745284),(1544,3579060210201176481821),(1545,35062427851553545898213396),(1546,1153027620096827559),(1547,8892402627796626964589),(1548,9445818460800285515857),(1549,1153058410315186405),(1550,633901471333153050184327233708),(1551,67101803230256677629698198),(1552,9297861642867715055701),(1553,1112516666678870180),(1554,117658348167263),(1555,1139543212245418148),(1556,1134994527406293116),(1557,1531305793096949828),(1558,134153036538020),(1559,2251609936497372893390938084573199),(1560,1040433780048076967),(1561,1107994921686679684),(1562,3579060210200840937501),(1563,66497856896837421320347788),(1564,1099004215777730733),(1565,37783433354950489835978772),(1566,14020088509751603462227),(1568,14610298737421724516418),(1569,1026918033095172228),(1570,1098984424098472084),(1571,1032498818955718821412696924228),(1572,103915996954781),(1573,14020088509750529646652),(1574,3023201),(1575,279807093712985204193264795680),(1576,75566055071195379098968221),(1577,8855139778500810186773),(1578,1098981675319574661),(1579,1098977826827509908),(1580,1139547611433148648),(1581,1139547611433074881),(1582,1878051627853185044),(1583,1121500772766572697),(1584,12544673243026466422804),(1585,864776896871931929),(1586,563003283292282909),(1587,869298093987987615),(1588,1540284404713824326),(1589,12986944724889839869981),(1590,56494542827986648748487120452948377604),(1591,114852565098911132782731356),(1592,98967322140813),(1593,7121298999746992791697),(1594,106115557138606),(1595,9445602264932722991264),(1596,1157563657733275761),(1597,9297848146915528573052),(1598,302093037066771034634017554480),(1599,1720443782971269151),(1600,5801001907481576369783034735730710),(1601,1153027619291398301),(1602,14093875484396838723671),(1603,105565935476894),(1604,136351522684969),(1605,139103321989265),(1606,9445602264933125587089),(1607,7822122132367738052740),(1608,77380587593330983257538729),(1609,959366238379032733),(1610,1720442135448969310),(1611,2292187139941215088357867306467372),(1612,34156213156235533949059120),(1613,74357424264355398253084825),(1614,16644841556),(1616,128452648465125391567962148),(1617,1153027620096704657),(1618,3137895),(1619,1121523316177813670),(1620,76473302878739515617616004),(1621,963857191877664901),(1622,16443228326),(1623,136353871487108),(1624,126035128867289459990429732),(1625,1843286),(1626,1153054008711487648),(1627,115154464449364470646194212),(1628,1040428282288586885),(1629,9261364533069014925476),(1630,106115557081245),(1632,1720443782971244575),(1633,1153054008711544992),(1635,9076897068139441995924),(1636,125355601207437),(1637,135253286338695),(1638,9150684042235256955014),(1639,66497856833789775383339156),(1640,33551491928950896100589612),(1641,8560320667435773526149),(1642,9076838540034976899143),(1643,12987016787981905371153),(1644,103670923586663450013392990),(1645,77380587620352029118341288),(1646,77380587534764394274947232),(1647,77380587534779238151790760),(1648,1031423832416821381),(1649,75564874335441879278280861),(1650,14130737436900431929366),(1651,103366240837765),(1652,1040435979675148435),(1653,9445872513900143747260),(1654,136901949825174),(1655,1080990368634101844),(1656,136348636086288),(1657,73753035317191151377784965),(1658,12581242475301330321500),(1659,124807187701924),(1660,124806717800596),(1661,9445809432165856174240),(1662,1067447680156934276),(1663,140754200363189),(1664,127005539614855),(1665,279805581928377254618262143007),(1666,106115355779217),(1667,8301827554674377605256),(1668,67102393539577835217404049),(1669,74961075454362628134158481),(1670,1720442133703827487),(1671,1116972981131706408),(1672,114852565098911130903347229),(1673,1031423832416747653),(1674,135255970693295),(1675,135252078354582),(1676,107598678099293235598630948),(1677,77380587633869974691815598),(1678,108203214782563847118823462),(1679,127006345150639),(1680,127006345175190),(1681,1747442840008957956),(1682,65893984233300869403254917),(1683,132504104681649),(1684,279808000333445830982183731204),(1685,135251876954175),(1686,999895335282401430),(1687,262468981064678267941168398340),(1688,1843353),(1689,36876591321705837203021846),(1690,4612077876679308206102),(1691,8855301943827497287845),(1692,139104395731104),(1693,9445872497403912102053),(1694,1080994217999442085),(1695,66498779337639292866560134),(1696,77378373745324965554774164),(1699,123314603042287727034376258),(1700,64079746868077093224218708),(1701,111225344864159682825683021),(1702,1116998822943662096),(1703,37783285731459404239716384),(1704,4353868500592792944672),(1705,1107991623151902870),(1706,1108003718786597023),(1707,118210453479583),(1708,1117010918041362462),(1709,1117018059497611305),(1710,12544308441011691626564),(1711,1585320401255530525),(1712,131956898865302),(1713,287231409033736142290602426388),(1714,7464498722291024517483742903541864),(1715,9445872510600199241915),(1716,62871780364728738858016908),(1717,725166955476254736),(1718,76473561164703735578198173),(1719,7674638256169058181253),(1720,11732683208822041722910),(1721,1013429776952729733),(1722,53199119357155448965939336),(1724,7121289985950399848601),(1725,35062427860559644097486873),(1726,968379483134885918),(1727,292183169190877666690411528214),(1728,12987070831176964505632),(1729,1711436585461653564),(1730,114857251049340192068108348),(1731,623996742056093833370596147360),(1732,1032479775865302696979031826468),(1733,14020088509750529458235),(1734,1720439935150202927),(1735,1135025313731870844),(1736,981897982156251301),(1737,869298644079050780),(1738,139101174407316),(1739,139101174407332),(1740,210014640627806),(1742,134702322122836),(1743,1062184593820167800035664404501),(1744,8154415732221512163463),(1745,8892375587506359509128),(1747,123314344747336099095494722),(1748,1585320401322639391),(1749,1026940575633997924),(1750,118210252152982),(1751,73752740007131645353918492),(1752,4624914339080907636745215457599633),(1753,102763306875732796166021140),(1754,1153027620096835759),(1755,1153027620096835743),(1757,1711471770639171676),(1758,9335151509363249086651),(1759,136353871487006),(1760,1085491218207908000),(1761,1153058410180960485),(1762,117110941851805),(1763,136355616866513),(1764,76171588000250308236583080),(1765,107598235332395619655786537),(1766,1134993975838253151),(1767,9187505472788638302376),(1768,104464746012807),(1769,37783211944483109401493536),(1770,37783211944482007742152735),(1771,594282856124500891624589729940),(1772,14942340134597927993410),(1773,14610298741271156064322),(1774,30225949706249592599789572),(1776,12987070831177568526368),(1777,309520072249205628368878567444),(1778,1031430429688012936),(1779,1031432078955454612),(1780,77380587593332631719485585),(1781,9445602263833278390417),(1783,959366236432547868),(1784,959376134184804486),(1786,287231409033736142291944603668),(1787,1031445275242807444),(1788,1121527164602982497),(1789,869283245211238428),(1791,36876406926330942429298720),(1792,72845455265533977341075596),(1794,131957436063918),(1795,12544348966810663755801),(1797,7674638256168252850309),(1799,2393596711475411674350242536931350),(1800,20771580998661322183949483926203129878),(1801,138555311210687),(1802,981902380739747991),(1803,139100368904345),(1804,309521886338974382107604000793),(1806,37783101313563761341874224),(1807,37783285731457754636484630),(1808,131957302001805),(1809,9445872513900143747292),(1810,269902967459890680502558244892),(1811,235302871089214),(1812,1153027620096704671),(1813,12618126954048994861078),(1814,292183169190877664491052728342),(1815,1153060609539883240),(1817,472928157434875828505397166100),(1818,1720437186975481918),(1819,14093821435703349223455),(1821,20771581045703950444968154482511970326),(1823,1044943978355556433),(1824,140754200436917),(1825,73752887527039391577047172),(1826,9003096601389706879145),(1827,62870636653085369849487496),(1829,76473782561666368001245357),(1830,4605264515551255970321735744643434198921101356),(1831,12986944727638283100185),(1832,140754200461544),(1833,959370086871089300),(1834,139104932995253),(1835,53199193144132843315724369),(1836,1153058410181042345),(1837,12986944724889504325663),(1838,12544222866020157857817),(1839,1121523316177100897),(1840,1121526065091354820),(1841,52896666541324006669254792),(1842,1720443783441211454),(1843,12987016787982039638033),(1844,292183169117068167445876023318),(1846,77380587633871627314798765),(1847,6235715653377287422097),(1849,1121499673456427156),(1851,1080994217999245484),(1852,76473561187228334476247204),(1853,12987016787982039588881),(1854,12986944727638752878617),(1855,12986944728738600050713),(1857,9003051565391419875492),(1858,1135039063399170237),(1859,9335097462319832506541),(1860,111225344864159681416273961),(1861,4612172457770383720468),(1862,4058720597062372016160),(1863,72845344589573134576918664),(1864,9445818463007429746864),(1865,8560081978854747472005),(1866,136354877857879),(1868,1044962118485704840),(1869,12618104424505516113942),(1870,130857387729065),(1871,959366238378950809),(1873,1139547611433148647),(1874,125906229428372),(1875,887297097791094932),(1876,1085493417432424617),(1879,73753035317191154666340501),(1881,1040424433796546693),(1882,981901280825409620),(1883,9445872508950931742893),(1884,131957436039345),(1885,103367511432038389123325971),(1886,12618036870511105581135),(1887,127006345150630),(1888,29319919496391666742583325),(1889,4612172460519766794272),(1890,887308094182588581),(1891,477902285560816614956411887771),(1892,10330793692020162609172),(1893,127008962560169),(1894,37783285790007848797437984),(1895,37783285790007848797380640),(1896,711647912471830561),(1897,477901681024119831346986328219),(1898,9445818463007429492817),(1899,981897982155882520),(1900,77380587377136207488352415),(1902,720660063086346385),(1904,8560158537849188262024),(1905,761196308224721044),(1906,309521886338924840860489351197),(1908,31058303747765227726485680817637741508883378126852),(1909,4706086062922787807425692389548168),(1910,32519705027659348935003224510071125509804759826468),(1911,1720439936224288855),(1912,14094852763865636397081),(1913,6641539518845151330325),(1914,1022438075987951764),(1915,1585320401457225760),(1916,9150292209824074612868),(1917,1044931881915711623),(1918,1044931881915850887),(1920,138555176222744),(1921,136905304703000),(1924,8264952076524132671509),(1927,37783285803521946683949104),(1928,9076834016644946051240),(1929,8855247886883912065045),(1930,519972228317374268109969721055068817817631),(1931,135252682383526),(1932,810733705034899477),(1933,2251609936497372893390938420232236),(1934,8412526029114077519893),(1935,8523328114940160647304),(1937,14020088509751603454037),(1938,135802303979684),(1940,9445818463006959730857),(1942,344402312521997222101737868195732145635461),(1943,53199193144132843315757192),(1944,132503634845865),(1945,125906699329705),(1947,12819202207),(1948,1139534413736255645),(1949,25691629156803867679301638),(1950,75566903486297736943493277),(1951,9002871395016233967773),(1952,5131994385304842159988531197517960),(1953,8744801638765108428936),(1954,6678405983748827086872),(1955,126035128804232467466305562),(1957,9445872482560639369390),(1958,76473782561666368001122461),(1960,12953575596),(1961,9445872482559229952150),(1962,127005741097110),(1963,127006881947798),(1965,7084364957209204359196),(1966,1117009266021769303),(1967,127006345150633),(1969,135255165485222),(1971,5071080302594163100262791006863510),(1972,104464947339399),(1973,1139534413736255647),(1977,9334903781143751155862),(1979,1108019660899664020),(1980,6235720160275651002503),(1982,869299743322611871),(1983,115460902086181054220582964),(1985,1008893737839919200),(1987,14093861976347406483503),(1989,96218610131094),(1990,1032477055450162667136184107085),(1992,1085491218207735965),(1994,76472675441732034132869260),(1995,70126110063690805182537894),(1997,9335137974922853712041),(1999,1153058409374777396),(2000,1153027618821636253),(2001,1153027618821611673),(2003,136350113390724),(2007,609139043437913678974176051366),(2009,1116978479696093205),(2011,74357498236005666159640711),(2012,1044949476047913029),(2013,13023910283276955811888),(2015,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc07987770179 0x2c8c44740f38f32 0x189c416847b11ce 0x1141e580f30b66) (w 0x14c43fe89c9040a 0x180435880870f1e 0x2a1c61a89ad0dc6 0x164451a8819111f)) (q (w 0x110477e489b9522 0x1b4c77c496796d6 0x29924ffc22f1dc6 0xe3c4618b9315be) (w 0x2a6c4b389ff135a 0x18043d485311ac2 0x226c4038aab150e 0x2a4435885910e76))) (q (q (w 0x63e0178019031e 0x35bc19a80951f29 0x14242888969045a 0x16cc56588e51cb6) (w 0x180c298851b1576 0x63c4c6451b8232 0x1cee05780ce831f 0x38d425682491289)) (q (w 0xb32124c63b0e0a 0x2a1a382c341066a 0x226e51a88090c02 0x640c7802f0756) (w 0x2b561d58a34951b 0x63c0178a871012 0xeac0c74b138032 0x8540b54b978032)))) (q (q (q (w 0xac25cec05d19e2 0xa143528c0b825e 0x294c2e98a9b0f6a 0x2e7451a88071556) (w 0x1ea455d88d910a2 0x2c4c546802f172e 0xa4c0c780190202 0x3b1c004881c973b)) (q (w 0x112c5c4833f1686 0x272461fc427043e 0x10145ce81350272 0x26b40178b97146a) (w 0x2a340c78b13165a 0x319a5cbc5310032 0x7fc4b489c90696 0x2f825cec1f1042a))) (q (q (w 0x5ac315801d0a16 0x23942a78b9d193f 0x234456588511646 0x2aec2df85b511b2) (w 0x10143d489fb1556 0x1e3c1d58a35100e 0x2cb44d6810114a6 0x101461f4cbf8a62)) (q (w 0x4e44e483ab146a 0x26b45cb8cbf026a 0x63c5468b13165a 0x63e01780190a62) (w 0x78a546c5911319 0xf641824b138c02 0x1ec02286c9060b 0x3b8c0a48a231392))))) (q (q (q (q (w 0x1ee00c8a530f1e 0x1444182c3050089 0x86c31589691392 0x26b452981f1045a) (w 0x2aec56588e5186a 0x3364555422d8f52 0x13b452386b71536 0x43c08c8a2316f6)) (q (w 0x30d44d6822d00f6 0x641b687a91576 0x272203dc4310c86 0x27744b48aab1cce) (w 0x2ec4202834b069a 0x23941c789ad045e 0x2aec4688acb1646 0x1ec51a85310f52))) (q (q (w 0x26340c7802f0032 0x11203dcb0f1626 0x86c4e486c986ee 0x25125cbcc35135a) (w 0x14c471a82491f1a 0x30fe2f98f408493 0x4d40758b971dc5 0x13b2662c019172f)) (q (w 0x10c4321836d0d6e 0x350e00c8c35135a 0x21ac3678b3f04f5 0x15342d98da70fda) (w 0x25241fc8b23123a 0x38d41688313128a 0x125c2098ab100b6 0x13b45b5828319b2)))) (q (q (q (w 0xbc3c782930a62 0x1ea4218818f14a6 0x1bc5238a9b007a 0x1b4c771810f16f6) (w 0x641b68c35135a 0x16e6a18aab0c86 0x9d431d8cd11765 0x1db442183a31536)) (q (w 0x10ba276ca530eca 0x1f3400483a10582 0x13b43f5876f0ef2 0xf346b185b30b7e) (w 0x11420c83cb07b2 0x7c410d85791392 0x30d44d68cc500b6 0xbc00c878f0a62))) (q (q (w 0x262188135031e 0x68c37e8b1f1561 0x14c42df85b51b4e 0x3b8c11789ac80b7) (w 0x2a6a276c0eb020e 0xa143d486f91a3a 0x2ebc35b874504ea 0x14242888aab069a)) (q (w 0x2e4c4738625010e 0x170c4b488c31646 0x26b40f88237071e 0x1b4e2988fa31ea6) (w 0x210e1128ed913b9 0x4d400486d31469 0x645898b0f00f6 0x264c6818f005e)))))) (q (q (q (q (q (w 0x2ba203dc4191c69 0x69464046d3865e 0x252635887fc834b 0xb346a382f310f5) (w 0x1f3455586ef12b6 0x1fac5a987ed0f7e 0x12124adc79914a6 0x256c2d98e2d172e)) (q (w 0x35441e583d9079a 0x272410280450832 0x1ea461a89ad1292 0xbc00c878f0a62) (w 0x78c0048a91031e 0x39324a4c98d1626 0x27765ca86230a1e 0x1444555834d1075))) (q (q (w 0x239c31285090d62 0x27244b48b230c06 0x89411b838f0b86 0x3e8c5a389ad03e2) (w 0x252451a883b8a62 0x26340048a9103c6 0x260c7802f0032 0x37d20f1cc351359)) (q (w 0xeac00449498b66 0x11147944ae98032 0x1b3c36a87ed1556 0x94c1bd875f0c9e) (w 0x106c20e81a110f2 0x12b405281db03aa 0x17c0318829104e 0x20cc06c88f702d6)))) (q (q (q (w 0x2364468885110ca 0x27ec55d85cd0b7a 0x294c3c785310f52 0x3ce44d680190202) (w 0x2d1c0f88c8b12d2 0x18440048139031e 0x2ba451a8f6b1392 0x18c6ee40a5805e)) (q (w 0x2c8c0b5854f00be 0x2364468885101b2 0x1ea44fd8abb0b9a 0x4e4080878f0a62) (w 0x294c00c80a500bf 0x25a479c89ad0012 0x63c5a381f11916 0x28d47b589c90c22))) (q (q (w 0x1844465802f15d2 0x1e3c7b589c90272 0x640048101005e 0x2965438ae9146a) (w 0x1bac06ccf510899 0x1ea4317418f869a 0x15140ae8f5c8343 0x2600480a504a7)) (q (w 0x2602052c0850565 0x64222c5950756 0xbc40087d115de 0x1d7e300862f8012) (w 0xe7c2438eb911bd 0x96401c8f371aca 0x215c494807f1d66 0x91c1428a47029e))))) (q (q (q (q (w 0x190c2e98595130a 0xbc3ff801906da 0x2aec46a891d12f2 0x243d887a90ebe) (w 0x237e10c8bf690af 0x2994737824712c5 0x252c46a89070292 0x53c44f4aef97f2)) (q (w 0x91c1428e9d030a 0x9d46698928913f 0x33643658155029e 0x1abc042889f130a) (w 0x215c5778f1d129e 0x243ff801906da 0x235448380eb005e 0x1d7c55d8bf91296))) (q (q (w 0x16544b748578f52 0x1ffc7818857113f 0x3c0c46f8009005e 0x243ff8377008a) (w 0x239400c862f005e 0x1ea43af8abb1596 0xbc00488030faa 0x1654123898490af)) (q (w 0x2fe4483894b0d96 0x124023856111aa 0x14c478186c91e76 0x18bc01780090ffe) (w 0x4d400c87a90ebe 0x2440187d510ae 0x1ffc7814047805e 0x30ba42bc02f0012)))) (q (q (q (w 0xf640ed87f90a16 0x11420c888915ae 0x2612577c7a9040a 0x77c74c82750d96) (w 0x24a403b8f2d006a 0x1ae410e8155029e 0x358466c89849627 0x25b44b7894f1626)) (q (w 0x235448387a90b2a 0x237c5778bf91296 0xbc00487ff10ae 0x16fc2e185b312f2) (w 0x2194317892d0b6a 0x252c56588e511b2 0x1ea43af8abb17f2 0x1f5402380190f1e))) (q (q (w 0x215e01780091006 0x21ec23486e1167d 0x18ac6a3850b1052 0x230c47289170a9e) (w 0xf641e685bf1c9a 0x4fc09e85791ac6 0x14c410280450832 0xbc3e880190f1e)) (q (w 0x1b863d4875f0c5e 0x237a43dc5950011 0xcbe288832f1f76 0x24a43228189038d) (w 0xacc06882590a32 0x21404b83410cf6 0x1bec197894f043a 0x211c35c8985081a))))))) (q (q (q (q (q (q (w 0x21ec4b6896f048e 0x30d43af8009005e 0x3c0c37080190c5e 0x25e401780090ffe) (w 0x1f5442b8135008e 0x62601780091006 0xa0233dc6ef01e5 0xfe404a8e6104e6)) (q (w 0x7140e187e3081a 0x87461f8ed7031a 0x21478f86450d72 0x641d581888387) (w 0x91c5328a2c8503 0x2e4c56f8abb026a 0x3cb2322c7a91596 0x53c74c88dd006a))) (q (q (w 0x1b860428d6102aa 0x174c169875716f9 0x1b8451686fb192a 0x8540ff8959136e) (w 0x2664510862b03e2 0x245c47286b9165a 0x15342da85bf0b66 0x1ffc51986451186)) (q (w 0x62408080091006 0x18bc00c878f0a62 0x1d7c55d8bf91296 0xbc3e882810f52) (w 0x1f342158ce285a7 0xfe416686651956 0xd0419a8eb904e6 0x121c6b08e990562)))) (q (q (q (w 0x174c2538a2d00c2 0x327c4ac805d0c86 0x1424310851102d6 0x5741b6855f05a6) (w 0x1ae459689991442 0x153c23288e51096 0x230c2a685b50b7e 0xa043ff8a330c8a)) (q (w 0x2401788030ebe 0x1e3c29881890202 0x28aa030c62f0032 0x2f2c20684690cf6) (w 0x26dc516884719b2 0x4d409d8139048e 0x16cc2df85b500c2 0x1914461854f0a9a))) (q (q (w 0x266451081010f1e 0x1ae43d48531165a 0x1d7c0c487ff1466 0xbc40180190c5e) (w 0x2a12030c0090502 0xa061ae81898b1e 0x24169c7910489 0x2f22017c061005e)) (q (w 0x313431540238046 0x18416945d38e46 0x18f61e5863c8c5f 0x8ac2298f7d089d) (w 0x113c1848b728c8b 0x1b86599838e8cf7 0x13ee4c286a109f5 0x1e443de86a11309))))) (q (q (q (q (w 0x1f1c0d1475f8f62 0x23447c688b510af 0x1ea42988abb1c1e 0x215c58c487b8c76) (w 0x92444c81d108ce 0x11fc79d80071b4e 0x4d466c8be51d7a 0x1e3c4bc853110f6)) (q (w 0x180407b81090f52 0x93c1b986fb0c76 0x9263598b271316 0x8d42f5867b1905) (w 0x3c6420282491e12 0x1ec43c887bd06da 0x4d453242498ebe 0x2b2c5c98adf0aca))) (q (q (w 0x10145c843738f52 0xe3c2d9896d1a32 0xdcc46188f50a9a 0x1acc593898b049e) (w 0x1ef43c785310c02 0x17ae3af87b10f22 0x9242f580a31301 0x124694424992e6)) (q (w 0x18bc2ca82488bd7 0x19ee3bc8aa48493 0x68c3e381831165 0x9243ea475f827a) (w 0x11440f886248493 0x1ab43598d3c90af 0x2b943bc85ab0fd2 0xffc5b483831ce6)))) (q (q (q (w 0x2d123f4c79112ea 0x3bbc0d1487b9b2a 0x21ec3f4489997ca 0x25223f4c24901d6) (w 0x1e2c66e8cdf03e2 0x2c3c59386ad0c02 0xffc3c885310f7a 0x114a4a4c9750f62)) (q (w 0x5dc1ff844f1696 0x25243c8887b168a 0x1f54124862f0fd2 0x92440187d48493) (w 0x252c4e287ea8493 0x2aec4fd8bf90b66 0x1e445ef47e98f52 0xeb4045487b9006))) (q (q (w 0x2716124862f1293 0x242477781a30c31 0x1ea46cf80f11296 0x36c1d14a658c02) (w 0x4b4577c291154b 0x337c0db8da10582 0x365466e8dcf0982 0x2c4e40183ff06c6)) (q (w 0x4d409d8cd91795 0x16d44cb84050fd2 0x944532854d0b86 0xdcc46188f5114e) (w 0x284c50d878b0c76 0x28544f58a0914a2 0x1ef435986ad1626 0x1514300887b138a)))))) (q (q (q (q (q (w 0x57431787910a62 0x1fa63d488030492 0x1a842c785ab1421 0x21ec3568b1290f7) (w 0x200c3c887bd1422 0x15143f4894917ce 0x1ec4124815d0c5e 0xe7c60a8f108fd3)) (q (w 0x200c35685aa90f7 0x11943568c0e963f 0x19ec4a28b230a9e 0x1ea429887770fba) (w 0x397c516467b8c02 0x2fe44a58c950fe6 0x2c9e3d486011576 0x16cc2e1898919bd))) (q (q (w 0x229c1288a650a9a 0x1bec1b988c311ea 0x28ac31d878b0c02 0x28a435086ad145a) (w 0x1e442988be70f7a 0x288431789ed0492 0x27145038e551466 0x2c9c515462f8fd2)) (q (w 0x2372532c74b0f16 0x28b44cc828f17f6 0x28ac3c582d11af6 0x9d43e784c104ca) (w 0x2cfe2098f3717a6 0x2d2e07580fb1eb5 0x1f2445d8eed1455 0x28b438087030eae)))) (q (q (q (w 0x104c4cd87f90fee 0x23741258ccb0736 0x26245fd8c010f9e 0x24b42e185b51332) (w 0xd8c72a8a331442 0x1fa44e28a071696 0x252c46888f70492 0x18043d48abb17f2)) (q (w 0x29943178aed0fa2 0x27145038e551466 0x26263178aed0fd2 0x2ad41d18b3f136d) (w 0x262409a81391a2e 0x18bc576860106c6 0x27145038e551466 0x9263d887e90492))) (q (q (w 0x28bc40182d31291 0x16544c3462f8492 0x18be124862f0fd3 0x2c7c35c86a11625) (w 0x15143178a170b2a 0x28bc40187910f7a 0x2e0a124c7b10492 0x1a2462d462f8e1a)) (q (w 0x1a2471749898492 0x26243ea49c58492 0x6141858b9894cb 0x72c0ee81c89627) (w 0x237475980350062 0x31415841dd829e 0x7140e4895900ba 0x36c0708bf702d6))))) (q (q (q (q (w 0x7744db815b03fe 0x1d52062c13502ba 0x3120eec35b1a56 0x1924523837b0796) (w 0x3161b686890c86 0x28ac31f8b131bf1 0x252c2a781dd018a 0x21444198b2311ca)) (q (w 0x23445658bf90b66 0x4d455d89fb11b2 0x25241498c03048e 0x1ffc5968a331332) (w 0x14c42af8a2d138a 0x1ea44c482490d12 0x2994080878f0c02 0x7764a087f8818b))) (q (q (w 0x53c159826111b9 0x1bbc39388470632 0x18f432f46498d9e 0x2147b486490fde) (w 0x7fc3108959136e 0x119464f8413042a 0x23944a5854f1336 0x21444198b23123a)) (q (w 0x16fc2da875b0f7e 0x23545658bf90b66 0x27ec59388d911a2 0x1a243c885311576) (w 0x1e3c30087a91442 0x1a3c4f686fb0202 0x1ffc519868b1456 0x3d3442346218492)))) (q (q (q (w 0x37d433d89b70b66 0x188409a81630272 0x1a3c34589ed1456 0x1ffc5968a331332) (w 0x1e3c08080c5138a 0x262412487910a62 0x90a062c60114ca 0x14244ac890f010a)) (q (w 0x335c07581f118c6 0x27a44fd8e2d0c46 0x1e4429886430f16 0x2b2c4728e551466) (w 0x90e30087a91576 0x2ad43e68e1517dd 0x1c5479b82cd0972 0x1e4431f8df904ca))) (q (q (w 0xd8c4e88bd30f9e 0x27a44dc89b68c43 0x1ea429886430486 0x1a444f68f55026a) (w 0x28b472a8a330492 0x26e426089e48487 0x26dc5e988bb0272 0x37e43108d1509fa)) (q (w 0x28b41b182431456 0x1a24298855f0a8a 0x39543d48a650492 0x90e4c480c5140e) (w 0x198432f87e319ed 0x16ac12f8743093e 0x1a3c34589ed1456 0x281c72a8a330486)))))))) (q (q (q (q (q (q (q (w 0x9243448791018a 0x2bb43de40c59312 0x9243448791018a 0x90e172826a818b) (w 0x312310ce55140d 0x200c72840c58f62 0x92434480c5145e 0x1c343a240c58f22)) (q (w 0x1f345058dc71a4e 0x11bc7628e6d0f96 0x1e64371865b0cba 0x72a124c6970c7e) (w 0x198432d80310fc2 0x19261128e288c7b 0x16cc59189211c99 0x18ac3f688e711ca))) (q (q (w 0x144416782e31aa2 0x25a42098f510406 0x34e4651844f1556 0x1e2c298822f1762) (w 0x19244e487a90c02 0x272476089ac8cf7 0x14c4324867b0e1b 0x170c4ef47e18c02)) (q (w 0x24864d68943020e 0x262620184051ea2 0x1e2c54d87a90fc2 0x3144c689790c02) (w 0x266e1478b7a8fc3 0x47c088816d0746 0x337466d8d9506c6 0x243f08a1d07fe)))) (q (q (q (w 0x190c0628a9b131a 0x277e2e189ac938b 0x27144f2c0a3150d 0x271606280091406) (w 0x113c4f4ce871ea1 0x3b044d6822f1762 0x1e3c4c486491392 0x1ea431f898d0a62)) (q (w 0x271454886970c02 0xe324c4c0c51536 0x214a1c6c22f0236 0x27b63cc865b08de) (w 0xadc503ca231551 0x27b437783630f6a 0x262450e83ff071a 0x18fc4c685450d2e))) (q (q (w 0x31454d89c51522 0x27a422949898c3a 0x33ec46749c5889e 0x2714201884f1ea2) (w 0x26244f249c58c7e 0x262606280091406 0xdac5bd807d1621 0x1ed41ce83a1051e)) (q (w 0x142c3818b5a93cb 0x2b5c5ca87f908ce 0x23944a585490c46 0x23445658bf91646) (w 0x1c0c3808a4493d3 0x27b656b87f90fee 0x41c2e1820f1be9 0x279416189ad1a9a))))) (q (q (q (q (w 0x109c0a4844b1286 0x9b401d4a218f1e 0x11944b48345012a 0xdb471685490406) (w 0x14c476089ad0f1e 0xee55d88d11646 0x254136ce6712d1 0x239401d85b30396)) (q (w 0x2aec03e81191596 0x112c4f281351446 0x272476089ad0f52 0x8a01dc5311442) (w 0x1c25d84a90956 0x27b2011c7a90212 0x232456f88fb172a 0x3dc01144a99186))) (q (q (w 0x27a42a6810317ca 0x8e3c787a90a62 0x25c08c827105e1 0x1b3c19689691dba) (w 0x1c042858abf1932 0x2f942b28483026a 0x27b44a38bc50206 0x16d472688f5122e)) (q (w 0xb3c25480230b7e 0xec20984411ea2 0x28844e48ec1135a 0x1ea45438a9b0a62) (w 0x93c321878f06da 0x1c32011c0091406 0x248201dc22f044a 0x2a1c21f8403080a)))) (q (q (q (w 0x18f2081c78f1012 0x9c63cc84750232 0x2c8c56f88e713b9 0x1ea429885491186) (w 0x1f2c087819a887f 0x16cc3f781cb038e 0x196c1738465087e 0x108416786ef177e)) (q (w 0x288c4f284131ea2 0x1a5c76089ad04e2 0x2a444e487990c7e 0xec08180231442) (w 0x26344bc85310f1e 0x201c555889b1536 0x26243d48809150e 0x3542f54023818a))) (q (q (w 0x11a45f285650e52 0x311c565891d0a9a 0x239c47288eb1646 0x1e2c3d485310c46) (w 0x170c42489ac8207 0x1444081419b8b66 0x12ae18c8d4d0207 0xa84285c07102f5)) (q (w 0x46c5af8ab316f6 0x40e19681028bd7 0x3ac12584a90a99 0x319c4e48d951b2e) (w 0x1ea4298844b0826 0x190c0cd83ff0f16 0x25a411b8009150e 0x2cec0cd84ab0206)))))) (q (q (q (q (q (w 0x2a1c0048a030c86 0xa34058410387fe 0xb34150848d00e2 0x17ac138836516f6) (w 0x18fc1ff8ac916be 0xc1c5c140b18d2e 0x1ca413286f906ae 0x11ec367891d0cba)) (q (w 0x188c4168c4f11d6 0x18fc05d8511041e 0x12bc1aa40bb8632 0x2a40f7861709ee) (w 0xe1c06e82a116f6 0xd941e4819718aa 0x353404183450f9a 0x2c44d680bb12d2))) (q (q (w 0x2a1c4038aab0abe 0x110434b83ff1012 0x2ee09a8d208163 0x272470b89ad1cd2) (w 0x202454384410162 0x2c61ff844b0f52 0x2c40f880bb1c59 0x202454385311ea2)) (q (w 0x18fc34b89d90f52 0x123414686828163 0x1dd41b28b7b059a 0x2b241178b5f04e2) (w 0x276405885c3135a 0x40c548863f0d2e 0x8c5ae8a1d07fe 0x2a6c4c6800912f2)))) (q (q (q (w 0x2a1c4038aab1136 0x8e06289891012 0x10cc38e8eef0905 0x1982058c6230a1e) (w 0x92205dc65b1952 0x26343f08a911076 0x40e062836d1536 0xec3488b471405)) (q (w 0x14c4062898d0c02 0x65c4e28a90832f 0x14c40818aab0076 0x2a6c4c680230d12) (w 0x2c2081c601018a 0x1245658adf11ce 0x304449688c31646 0x1e3c2988107071e))) (q (q (w 0x302a058c6010f52 0x280c04387b5050a 0x2aac54d86890d22 0x1e6405d4197900e) (w 0x2c62e180b08177 0x16fc2da8e4d1185 0xb3c075843f0a9e 0x104c7a884651d4e)) (q (w 0x288c6b089e50176 0x2c44d6840504e2 0x2aac0cb8a910c7e 0x180408188070076) (w 0x8c34489790a62 0x1e3c1b68a9b131a 0x2a1a058c7a9018a 0x8e45a3810397ce))))) (q (q (q (q (w 0x26340588a871012 0x8e454340b1818a 0x66e0bb8d94832f 0x2712124c98d196a) (w 0x3d446ca8d2102da 0x3d520b6c63f13b2 0x280c31b828d826a 0x5b45488d5b0f16)) (q (w 0xffc34486010b86 0x5b63d4838d135a 0x5b454385e70205 0x5b64c682491556) (w 0x1982124c07116f5 0x34821aac47504d2 0xd544ec8f511446 0x2aac6ad8a9b0c7e))) (q (q (w 0x2dea1c6c689100e 0x47c0888433850e 0xe3450188231b2a 0x1a242a2816d100e) (w 0x28745ae8a9b0046 0x8e062898d0162 0x2c67a8836b1d7d 0x349c2378e911b21)) (q (w 0x5b632e865b0f96 0xac21c6c7991cf1 0x1ddc0b6443f9686 0x1b8c3cc8ceb13ae) (w 0x12a60758d9482db 0x3a0a255c1491a41 0x35822f3c47504c2 0x239c31145eb826a)))) (q (q (q (w 0x31455180228c6f 0x18f6551867a8047 0x119c324875f1391 0x2e0446189fb08d2) (w 0x41c1c78c110b86 0x2c3c300863d135a 0x26344bc8531049e 0x1e2c55180091406)) (q (w 0x66c66e463d8c76 0x18f433dca1d0337 0x2a445518009131a 0x18f4548470d82da) (w 0x1aa433d870d0d52 0x2a8c004898d0e1a 0xc6415289688c7b 0xdcc2298ca3122e))) (q (q (w 0x2c2437d85310076 0x2724308863d1556 0xd5a152c98d0c92 0x113c1ce8237182a) (w 0x66c1328f51089a 0x36546cb811f1446 0x2431e82a5143a 0x2a420cdc98d1546)) (q (w 0x1a3c3468aab02da 0x63c76a42378d12 0xe3c59188e70c4a 0x210c4e486030a62) (w 0x26b42e1845303e2 0x3d42152c34d1762 0x11341528a1d1746 0x26340438b0f069a))))))) (q (q (q (q (q (q (w 0x2d1c41d8196854b 0x1a2c5488823143a 0x8dc50182a51556 0x2634011819b0d12) (w 0x38fc3944197818a 0x2f9418c82a308f6 0xe7466c844b177a 0x1eac3338149084e)) (q (w 0x66e1b989170df6 0x34747778ad704ed 0x23545fc89071296 0x18ec3d58abb1c1e) (w 0x1f1c0e785a484ef 0x16c25689450c4e 0x336441488991d7a 0x9dc09a813f027a))) (q (q (w 0x119436a819b1392 0x372c12888a70c9e 0x1aec548863b049e 0x280c37d87ab0cce) (w 0xec3c78aa30012 0xdcc47a88e51186 0x153a02dc5311556 0x11fc79d854d0282)) (q (w 0x336475e8be50aca 0x2a8c3d589c90292 0xdcc461878f131a 0x1dc47b141418a62) (w 0x38d413882750826 0x241c4a58a230d96 0x73e46a8bf919b2 0x5ec25380eb18c1)))) (q (q (q (w 0x2ef439482a30a12 0x946225839d0632 0x11943f787770175 0x4642a6854f0b66) (w 0x3d44377879901d6 0x11ec09a82511dba 0x199c0e78be50aca 0x1bec4048a870f56)) (q (w 0x245c4618aa30012 0x14c44038aab06e6 0x152400384cc8177 0x2df42d9831913f6) (w 0x104c3ab81cb0896 0x1fcc08c809504f2 0x288c3658e351dde 0x2fe466c89071296))) (q (q (w 0x1bec3d58abb11aa 0x1e3c55180091406 0xe3c4d689170076 0x1e29883731186) (w 0xe7418c82750535 0x391c7a841198896 0x93408c81cf8882 0x153c63685bf1462)) (q (w 0x3b7407584a10a9a 0x1c09a813f027a 0x399c4b480830176 0x26b402d86430282) (w 0x21b446188e5071e 0xdb43c7803b06e6 0x2a1c4c689790a62 0x2a8c0048a031012))))) (q (q (q (q (w 0x1b2a003c8071556 0x1fba02dcb9315be 0x2a454b8655037a 0x27244b482650336) (w 0x7e410785091522 0x1c43c5846503e2 0x153459b86270c46 0x23945118b7b0b86)) (q (w 0x47c08889ad1186 0x365c70b837301d6 0x1c5ae8a1d1b2a 0x201c555898d0a62) (w 0x9b2003c809150e 0x1ff422589c90696 0xe3c71a89ad0826 0x2fe459188e51296))) (q (q (w 0x2a1c01d88d11596 0x103c775403b8a62 0x3b046fa89c9041e 0x13b44ff89ad0b86) (w 0x259c01d8565026a 0x21c4118a1d0f1e 0x1a3c3458a031522 0x2aac54380070d12)) (q (w 0x65c40388091136 0x1eac0628531131a 0x52446940078046 0x3b04081403b844a) (w 0x14c401d89c90c22 0x213c5518009131a 0xffc50e8405135a 0x215a038c0c5000e)))) (q (q (q (w 0x2c8c18a850911ce 0x170c1c7873f0e8e 0x349c58786e30c02 0x1a3c3468aab1522) (w 0x10fa05dc6890a62 0x280c043810384fa 0x1c4344898d0176 0x26b442783f30046)) (q (w 0x1c1ff8a1d080a 0x20c72b4023818a 0x83c47389690c46 0xe3c4e48df51646) (w 0x11245438ec10b86 0x8c404889b088e 0x287442781070f1e 0x314298898d135a))) (q (q (w 0x1e00383ff080a 0x233a011c103109d 0x3ebc34140718616 0x1c0ae8bba8177) (w 0x108421f4103818a 0x56c071805d1d7e 0x21445238d6102d6 0x1fb446c8643031e)) (q (w 0x25a44658abb00be 0x8ec09c8611135a 0x7c458a82350c8a 0x94c5a38285150e) (w 0x294c0ae855f0f52 0x4043c7836d018a 0x40c50186a5000e 0x2722081c0c51536)))))) (q (q (q (q (q (w 0x4e44e4413f884e 0x16cc49b89fb1b6e 0x2a4466f826f0f16 0x15466641419b2e) (w 0x9947a88aa91d7e 0x1ed43008c550282 0x2f9c54383631b2e 0x2d7454d80070952)) (q (w 0xa4c0628103143a 0x13747a88ebe80ab 0x1545018363050a 0x31454d8103143a) (w 0x1541ff8c8880ab 0x40e003815d018a 0x10fc44380b11a1d 0x280c3528c311686))) (q (q (w 0x15420183f30206 0x322202ac0c51536 0x31400380b182ba 0x151440485968207) (w 0x157c062800702ba 0x1aa40b6405580aa 0x23942ce862682db 0x21ec1b981f10ede)) (q (w 0x9945558f51089e 0x180462a814102da 0x12a454383631b2e 0x199c003853117ce) (w 0x1e7406282370526 0x13747a841418206 0x2aac1a6844d032f 0x66e01b8a910d16)))) (q (q (q (w 0x1fb4345818f1555 0x26b44b488cb00be 0x3ce464581390c22 0x2d1c5438b1503e2) (w 0x1c3c7810104a6 0x314551800914a6 0x2d740cd8a1c80bf 0x504501800900be)) (q (w 0x272202fc0c51546 0xa5c7d3816b03fe 0x1eac060816f19b2 0x14c434783731096) (w 0x35ac21381188283 0x189c5fb89c90b86 0x4d40b281630272 0x92c43688e50282))) (q (q (w 0xd8c6cb837318aa 0x1a3c08184a90f3a 0x2aac44d80070a62 0x3144048a87100e) (w 0xb341b48f668207 0x1f743778b891da6 0x2724079821f084e 0x26b409a81390b66)) (q (w 0x2cb45ce8cbf1bea 0xdc50e878f0202 0x1a243458a910f32 0x2a1c0818a030012) (w 0x201c404889b1556 0x2a8c003853100be 0x29d201bc055018a 0xffc058405f8a4a))))) (q (q (q (q (w 0x2c60628037000e 0x184402e8adb0181 0x7c458a82b1026a 0x2d1c7a8827d1712) (w 0x245a1868904a6 0x15455180b11406 0x301c42783f30806 0xdc1ff8007080a)) (q (w 0x2cb45434055818a 0x287402a88091136 0xdc20283ff135a 0x1e00380c50a62) (w 0x349a01bc27d1f2d 0x121c317405593ae 0x3140038a348163 0xb32062c3af000f))) (q (q (w 0x1ed404040f38dd6 0x40e03e82488103 0x1cf208cc9930599 0xb743a341418e22) (w 0x303c4a9865d0936 0x8244d041658d4e 0x1f2c2ef87ee8337 0x1b3c3df8c7c837b)) (q (w 0x250a11bc7ed0fd6 0x1c0c64b423b9e6e 0x9363e6871e8493 0x1fbc3778f370231) (w 0x94636787268233 0x1be437d8df91309 0x9b6430800684a7 0x37d4138c74b1631)))) (q (q (q (w 0x9e65a2897484ef 0x9b44f58007075e 0x1fac12687ec84db 0x1bf437f424d87f2) (w 0x147c04c84e48547 0xa96376846f0be6 0x39e07385af0a85 0x2ce215bc363056d)) (q (w 0x1a7405843578d52 0xe3e3d48eee8163 0xd52207c0851e3d 0x201402f43558f42) (w 0x112622c8d2e80bf 0x3c3a22cc5370c15 0x25e440f44878f4e 0x128622b84ba8937))) (q (q (w 0xb2a254c78911dd 0x8d47c842cb8f4e 0x13363c28c6e8977 0x399a26ec1011e75) (w 0x1e6412644e58c0e 0x13b61028888849b 0x2f8224ac7a30929 0x115c241459d88aa)) (q (w 0x16be3c487da8907 0x2e622efc7a11431 0x1afc36c45f38d4a 0xa7635f829c8c17) (w 0x63a0d1c4570345 0x1e9c0b7418f900e 0x16e3d3805a82df 0x383a151c6c10545))))))))) (q (q (q (q (q (q (q (q (w 0x156404f44578f56 0x15e629b8578813f 0x336221ec68f0879 0x1e4c0b246258f4e) (w 0x4663cc811882cb 0x3932317c7b516e9 0x1124774463d8f52 0x127413f86f28893)) (q (w 0xd9416684db093e 0x34fc00682e904de 0x1fbc3bf855d0cae 0x1e742f883870ef2) (w 0x127620581270706 0x26e2322c21d1245 0xfe408c46558272 0x18be352862e8233))) (q (q (w 0x3a8a224c7870891 0x1acc62c46578f5a 0xe8c0aa8c868cf7 0x373c7a2828f0736) (w 0x42c4b6840b170e 0x1ec421889830f16 0x1e2c08546c186c6 0x1b062ca86c08d97)) (q (w 0x1f345f780df096d 0x22dc1dc82cd0982 0x13f438a88bb194e 0x18fc6fc89d91a2a) (w 0x1e4406286c10d2a 0x195c1b187b1000e 0x1b060628b0e8773 0x26121dcc26d0772)))) (q (q (q (w 0x1eec25346d98b2a 0x11940368ccb046e 0x253c2848f450b66 0x102c5c3854d0a9e) (w 0x230c48b832f1d12 0xdcc19586fb12da 0x1e2c346898b0216 0x1e4429889830cf6)) (q (w 0x18041b187b10f52 0x8de36c8595000e 0x2ac79b85150369 0x3d1476b839b00da) (w 0x2e1c4e982a5037a 0x25b436785090816 0x253c63587251d12 0xdcc19788e5122e))) (q (q (w 0x262c347832b04a6 0x180421887910a62 0x16543d8852f000e 0x2ae06282370db2) (w 0x2bba062c58f14fd 0x373c09682c10026 0xd8c3d884c1070e 0xee405586c0836b)) (q (w 0x1b2c4d240ab84da 0x22a0deca7f1516 0x1f3407940ab8156 0x3ce1fc87eb0fda) (w 0x25942a780851f71 0x1424288847b1646 0x2a7c58d82c5128a 0x14c43628a951b32))))) (q (q (q (q (w 0x3ae211bc6010f52 0xda433282cd0e26 0x221c12c8f371d7e 0xa146b08f831d66) (w 0x1f3405e82cc854b 0x1a05ec1190eee 0x200472843b98756 0xda469543f98f22)) (q (w 0xcd438e82cd0ff2 0x252c158862b0682 0x2b2c5fc808511ca 0x4d40d08abb12ae) (w 0x18043d482851ac2 0x68650d8a170032 0x24bc0efc26103bd 0x9f44238f69029e))) (q (q (w 0x145605e82c1085a 0x1ea471b813919c9 0x14544cb452f8c02 0x16cc29785c3136a) (w 0x294434582771426 0x1ec450d81a1142a 0x180410b801906ba 0x14c41dc8a11142e)) (q (w 0x1c35c83f90f52 0x53c0ef89288cf7 0x10b413e88471ed2 0x253a0efc0bd0582) (w 0x239401a88df0386 0x24a45658eb30072 0x4d40a781551576 0x1ea400382851ac2)))) (q (q (q (w 0xd742ca898b0c02 0x153421c81dc8073 0x16cc0ef41c384ee 0x1bec34589830386) (w 0x1ea42988039130a 0xd744c58e510c02 0x1e442ca8987005e 0x2f1463441c3800e)) (q (w 0x129c3fc847b128e 0x253c284871d010a 0x153c46f8e5b08ca 0x16fc31e88c311ca) (w 0x10642bc8df507b2 0x70c4b78bc3008a 0x261c4b6898b005e 0x1e3c4bc85310b2a))) (q (q (w 0xd740038c350c02 0x2c3c13c867b0d72 0x56a0e1c0ab0cf6 0x30045fd8f3f050e) (w 0x102c79981dd9ac2 0x4d471685c31356 0xd8c1428d61073e 0x157c2a287ad0cae)) (q (w 0x20b20efc7910a62 0x385213cc2770cd2 0x35b43c086f30966 0x2de418485b30f9a) (w 0x1e2c15883a31bea 0x10e603982830736 0x23cc12b8a8f0c82 0x102c5fd8c2d1e66)))))) (q (q (q (q (q (w 0x14c42af85451802 0x19a61b187b10f22 0x19a44d585c304f1 0x77c54f8a990032) (w 0x18043d4836d0a62 0x1c7400c41df86ba 0x252c3158d990ff2 0x2aec5658bf911ca)) (q (w 0x35841cf81350826 0x1ea41b68363050a 0xd743d682798c02 0x2a2c21c89268cd3) (w 0x1ec4298855f0a8a 0x95c5fd8c0106c6 0x3ccc3208791185a 0x55442344398816))) (q (q (w 0x6233dc9c110fa 0x19ec3c5868b046e 0x3ccc12b84390a5e 0x1e442058b87185a) (w 0x1c10b860106da 0x9dc2e189a2846f 0x14c40de86fb0d16 0x197a21cc6010f52)) (q (w 0x1d0c12f87e3093e 0x170c4d3452f9e66 0x10e437d801904ee 0x394411b852f037a) (w 0x1ea41b687910a62 0x19a400382170c02 0x85c1ae815d03be 0xbcc0c041bd800e)))) (q (q (q (w 0x36c43280ed034a 0x27ec0ad88d90b9a 0x184420c82871576 0x32ac4d08135073e) (w 0x270c1238285137e 0x1e2c34580c5054a 0xa0400c852f14fa 0x2a041ae87b106c6)) (q (w 0x1ea40de8a41048a 0x1e442af854502ba 0x1ae41fc836d0862 0x7741cf40c5800e) (w 0x42c4c2896d050a 0x14bc4c1878b0d16 0xd8c728898b0032 0x1f4445089870f62))) (q (q (w 0xdb43c8855f0a8a 0x1ae40628b0f0b2a 0x2ae05581c3000e 0x21045fc84171c4d) (w 0x243437c860118d2 0x28fc349868108f6 0xa4c5518667050a 0x159a062c7190d12)) (q (w 0xee44c641818c26 0x78a0d2c0ab143a 0x1a2450e8a870ffa 0x2ac551800715d2) (w 0x6942c881a504da 0x31433c8080837b 0x1a243da82851eae 0x2f9423481a2818b))))) (q (q (q (q (w 0x251c5918bc50a9e 0x2a6c66887f9128a 0xc1409a813d018a 0x2a8c5748a530e32) (w 0xf341ec85790832 0x8146fa85bf008a 0x3163c786110a62 0x11b409a822d1bad)) (q (w 0x1fb454d8a471ac2 0x31455588190d16 0x37d44d683cb0b66 0x2a1c1028c35008a) (w 0x10c450e878f0a62 0x1844551800715d2 0x2ac32181bd1392 0x6942c8826d034a))) (q (q (w 0x2064319888e818b 0xf341ec85b312b6 0x1146a88d630796 0x10c45518a87040a) (w 0x106430887a90f1e 0x314548826d034a 0x287400381bd1392 0x16440d240c58156)) (q (w 0xebc4c640c5818a 0x2aac3548b28827b 0x34843b88a9b0df6 0x1fdc2328413156a) (w 0x4d45918adf166e 0x38b447388e51522 0x31ac3a5878b04ee 0x26b408585c30422)))) (q (q (q (w 0x3143ce85311c2e 0x1c05586010f52 0x15142af8a870b2e 0x1f442a841a58156) (w 0x70e5f381a4837b 0x315468d89e10259 0x2c5c54b8b8916ee 0x26341b1879d026a)) (q (w 0x21441648bd283bf 0x15942d988d90dd2 0x1e740558531125a 0x27220f1c6b7018a) (w 0x78c09c81df1e6e 0x70c35b8b1d174e 0x1ea406285450fa2 0x1e2c0d28525100a))) (q (q (w 0x26b20efc0ab131a 0x7f410489c9037a 0x221c7d341e3931a 0x2f4c7b9827d066e) (w 0x3741e48d1a846f 0x33340968a971712 0x3da411b8b7718aa 0x70c35b8ba71e6e)) (q (w 0x77c30889c9037a 0x1e74003854503c6 0x201406280ab06c6 0x6942c881a50a4a) (w 0xb343bb89d8837b 0xc2c5e989d719d6 0x17c37186a90e7a 0x2ac29281bd1522))))))) (q (q (q (q (q (q (w 0x17e0d28805018a 0x6f638086fb0941 0x1fe41e783df0491 0x16f4451894b0876) (w 0x24b446c8bf90b9a 0x33da0efc5310aca 0x18bc7d38bd304ba 0x77c30889c913a2)) (q (w 0x104c0ee89ad0412 0x17ac14282d51d7e 0x1a243458a9b1eaa 0x15142af81c315d2) (w 0x1e740038a531546 0x2aac06283630f52 0x190c055898d00be 0xebc501405f8f16))) (q (q (w 0x3cdc6848c1e8387 0x1f440108be683bb 0x2ac02f81a5018a 0x10ca010c1a50b22) (w 0x1e742058ab716be 0x3ec1d7899480bf 0x2ae0758b87000e 0x1ea430085c31c59)) (q (w 0x2e1c29880ab12da 0x85c4b640ab81d6 0x3efc05580c58422 0x1ec45c38cc7026a) (w 0x1c218879101d6 0x2ae2ca802104da 0x696003813d1405 0x106456b831b0875)))) (q (q (q (w 0x2b7c024849b104e 0x23944168e2d1146 0x8442e183cb11e2 0xe1c08280f518d6) (w 0x14c470b8363135a 0x294c551802101d6 0x1e740ae80070c02 0x2a1c3d481a504da)) (q (w 0x34ca055c0ab1406 0x2f9c05540f58272 0x28520d2c2d30157 0x68450b80190d16) (w 0x26120efc101042e 0x261c02380390d16 0x3c6405587b103be 0x843ff8f13000e))) (q (q (w 0x8478e8f09034a 0x2aa023c0ab0d72 0xb3c43a41a59506 0x4ec20b8847110a) (w 0x38b43e48e35026a 0x6842d98041142a 0x367c3d885151296 0x1ffc78987a90c02)) (q (w 0x3c45048a17034a 0x14c407f8101042e 0x1abc00380211e32 0x11fc24d40418156) (w 0x18042988be50182 0xac41b4870481ff 0x143c31141a5873e 0x19cc05e81a30b66))))) (q (q (q (q (w 0x2140d2827504fa 0xe3c4a787570826 0x252c46f87f31c6a 0x2b2c5fc890711ca) (w 0x261412980ff11aa 0x39441ae80391e26 0x4243d486010f62 0x1044c3897501ee)) (q (w 0x1c0108f190f22 0x11c05586af039a 0x25d201cc0211e12 0xe477980070d92) (w 0x3dfa020c0211e12 0x10640d08f131296 0x2f0c3d8835d1b3e 0xe47798603000e))) (q (q (w 0x2ac00c86891e12 0x840208101142e 0x1063448e508073 0x2ac0808a170032) (w 0x8401c88010f22 0x261c020802e808f 0x2ac01c8801008e 0x314a017c5950f22)) (q (w 0xe6075898b170e 0x38d413c808512c5 0x252c5e182b111be 0x104c216830911ca) (w 0x15941cf8acb17f2 0x3efc09a827d0c02 0xd8c5c38cc717a6 0x1e4429887b116ee)))) (q (q (q (w 0x1ea4218802101d6 0xe4055802f000e 0xbc35c802106ba 0x1cc22e402f8156) (w 0x379c525874308ea 0x163c2ca802e8073 0x1063fe89c8805f 0x2a1c0808b971319)) (q (w 0x11c1828040808f 0x1a240038a530e32 0x2a1c55180ab0012 0x4044c68107135a) (w 0x1060178021143a 0x1ff4511851b1391 0x11c300822d1dc6 0x26340208aab0f52))) (q (q (w 0x28740838101135a 0x1a24003802101d6 0x2a1c55180ab0012 0x2e1c7d94041805e) (w 0x11e017802101d6 0x2f4c798827d0561 0x21c3ce8b7707ee 0x1a2401080eb008e)) (q (w 0xbc55180ab0012 0xe402f40478082 0x18041468e2c80bf 0x170c10885310f52) (w 0x3fe5e98900817b 0x2a6c02f80bd1359 0x2aac01c8a910d16 0x3ac2a28041008e)))))) (q (q (q (q (q (w 0x2434480070042 0xbc5438aa30156 0x1c0808a8c800f 0x260178a1d0042) (w 0x2401080eb170d 0x242c88fb28013 0x1e0178021000e 0x263b8877d0741)) (q (w 0x1be41d384130ff1 0x4d43418b830efa 0x2b7c5f2856508f6 0x8630087b51596) (w 0xb32017c79d01fd 0xe63ce8bd31ace 0x25d2020c3150309 0x11e430808b075e))) (q (q (w 0x18fc3ff86e302c9 0x2ae7dd862a80bf 0x22c00383ad15f1 0x25dc40184fa817b) (w 0x1c5ab8667017a 0x3c6a023c8c1008e 0x4940e540bd89e2 0x35cc06440ff812a)) (q (w 0x7ba083c18d03c2 0x2e82057c615015e 0x282a0b2c63f0d2e 0xb320c2c5db0bda) (w 0x1be442e41a18612 0x23945c18acb15be 0x180433b862b08f6 0x77e0038afc834b)))) (q (q (q (w 0x1c0ef83ab15f1 0x786401817e83bf 0x3e9c1b48b431971 0x1ed42138af1073e) (w 0x63c3a341e3850a 0x33c4770418f869a 0x63c555851112d2 0xa1414981a50a12)) (q (w 0x63e0038b5703c2 0xfcc11e8085087d 0xa145a3818f080a 0x2d5c0f081e3150e) (w 0x1444678418f800e 0x4bc55581a50562 0x1ed4149818f100e 0x2d5c0f08a87050a))) (q (q (w 0x4e40ff86a5000e 0x78454381e31392 0x29a42c2800716ae 0x77c0038b5703c2) (w 0x19944584047808e 0x1fcc20986f91706 0x180401087591582 0x8656f8acb0f6a)) (q (w 0x63e231845f147d 0x63c79b82591d31 0x3a720efc155029e 0xb9416640418082) (w 0x254110810683c7 0xf4c1f28878820f 0x34343088e2a8443 0x1a1c3be8ebe845b))))) (q (q (q (q (w 0x2b0423d86f90826 0x2b7c2b2856310ba 0x2c1211bc7b51596 0x642023c007008e) (w 0x20f40534191822a 0x926042873a814f 0x17c43e5853b18a1 0x9b614e872484a7)) (q (w 0x9de30485370ac9 0x2b043fc8cd50ac1 0xa0605480c884f3 0xe7a143c36d1181) (w 0x25da146c7730efe 0x164a14ec94910c2 0xa961f9884f1a4e 0x4aa164c8f50c9d))) (q (q (w 0x3adc01c412b81b6 0xc162e3862c85ab 0x25c2185c3ff19bd 0xbac013431b88e6) (w 0xffc4a94027819a 0x388c5a987770806 0xcf416642eb8dc6 0x38d46b88c94867b)) (q (w 0x32543ac83728773 0xf261478ebe86e7 0xc121e6c1211189 0x35c2ea43058a1e) (w 0xf363da83cc81af 0x18ac31385b91a8d 0xf4e37d838e879f 0x129a1ecc41d0ff1)))) (q (q (q (w 0x1d0a1efc6b108e2 0x2b7c1b943e58d62 0xffc0cb8f9a86e7 0xfde3588ba0832f) (w 0xe9a1fccaf30895 0x11fc2b1443382aa 0x14e475d44398276 0x4ec23f895488d3)) (q (w 0x11ce210881c88db 0xe224dc34b18e5 0x10ca250cbd31a76 0x1ed478b4433851e) (w 0x201c51a44fb850a 0xebc51a45158ffe 0x10641e689c88a37 0x84410c8950879b))) (q (q (w 0x14be2098ebe8a4b 0x344a2a7ccbd0899 0x15fc55145518252 0x15e60ab84008acf) (w 0x3b0a2b3c56714e5 0xfa45ed45938da2 0x173610585c90b2f 0x153e13e834d0a9d)) (q (w 0x1756544880b1559 0x31da2edc7671e79 0x1641d345eb861a 0x1bac20187ec80b3) (w 0x28340038a0e8807 0x16142c78a688bdb 0x1c2c78a788c5f 0x3ad2317c57b0c5e)))))))) (q (q (q (q (w 0x342319c325000e 0x193a332c5290692 0x251c47b85e3052a 0x15dc37d8e1d128a) (w 0xa5636887850c76 0x6522d1c4270b45 0x24d20cac7cd07e6 0x1042334c26919f2)) (q (w 0x22fa0d9c1b30782 0x3a218fc31f0642 0x3a629f836b02a6 0xe1a208c50f1a95) (w 0xdb41e583e31682 0x19ce4068cb48a7f 0xa2c4a183150101 0xf7402246798582))) (q (q (w 0x8d465e844e808b 0x1a1e06d815a8cf7 0x25f2349c3af1449 0x3a62360cb010756) (w 0x8ac5d246c58d46 0xb60168bd08457 0x25fa364c6b5171d 0x1a9c60d46cb9042)) (q (w 0x13be2778b5a8d4f 0x155214ac68d0529 0x120433646e995be 0x1d5c65044818cde) (w 0x1bce2c488da8cdb 0x1a0c33f83110e29 0xd8c63a8e728623 0x12dc2bf8a0a8dfb)))) (q (q (q (w 0x114a37fc4bd0962 0x3cca380c44f16f2 0x1e4c5e7470383ca 0x19b446446ad8d5a) (w 0x2dea336c54d1876 0x1ab45bd47058b12 0x117423187191b56 0x12f437f87050c66)) (q (w 0x3a2a386c4b70962 0x1c8449485c10202 0x1b445bd858f0b2a 0x236c19285310e1a) (w 0x1bfc382863311c6 0x1c3625b84b1097a 0xc4238ec3ab11b9 0x22f434589270f5a))) (q (q (w 0x236c31980190d5a 0x118c38c86b90b12 0xc9422f845d1172 0x12c425b84bd0dfe) (w 0x37bc2ae43258e1a 0x1c7e3d185b30b92 0x1e02192c32516f5 0x1ab43d883631b92)) (w 0x117423187191416 0x12c425b84bd08c2 0x1f44192870d125e 0x64b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16979255381),(4,15235268758),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,6235476935654773530676),(16,124830151204883444827693143),(17,76473118249174140947079304),(19,515044718533180521813973803150),(22,623994324093810174514926264453),(23,1139510223205376148),(25,108313439240333),(27,70126110063690805383889065),(28,9445872497403442348204),(29,1153027619224281241),(31,132502493905041),(32,1080990919531421865),(34,563003284097769503),(35,1139537711398584407),(42,77380587593330981445533873),(44,9076694405056497369223),(45,15237519568823500128294),(47,76473745654668521815572648),(48,9482387620504831451221),(56,1044962122512343215),(61,14093821435703147896863),(64,1071984270166507670),(69,1376296),(79,547233879010451197975512285317),(81,1843241),(82,1044931881915941009),(83,14942214005765513011206),(85,279807698175895012607363776544),(87,68009715161141307633746065),(88,132506654990502),(91,113260906021007),(92,896311993962717318),(93,74357793388417197140197542),(94,2251609936497299083896645445173292),(95,2535593389368158013299027756630036),(96,12618036868861838139414),(98,702645111263600673),(107,2515281262251981731506388558430236),(108,1153027620096835756),(115,117661972979867),(116,118207835963539),(118,604172774658078561908974387348),(121,77380587606848379209236637),(122,36876591321705837203021849),(127,66498779238544706290983045),(129,136349710696585),(131,557121078272726585324201902213),(133,35062427829034446907219988),(140,76473782494107422701117597),(149,6641530511650326749316),(151,9482734445509794406566),(152,1139547611298537641),(153,123160269340830),(158,136349642924073),(159,136352395419678),(160,77380144848956864553672879),(168,968373436358566035),(178,127008962683044),(182,9445872508951535820988),(183,12654975398504162902054),(191,1153058410180960425),(192,1117016417612955807),(194,1139547059999383758),(196,136905304703072),(199,8560329674633686073476),(200,66498779238544706425299091),(201,9445746381770133438623),(202,76471679389624492671361171),(203,1139543209829376169),(204,954848893111279751),(205,8264843959344669401113),(207,4612077876679308206105),(208,105015844151468),(209,262474421489161483201370275844),(210,574473999819255121857583775766),(217,9298154414233064145051),(218,41377170846270132216973661696968327320),(222,4169464099250867585028),(225,136350716665881),(231,636364051456608909967416762504),(236,8892402627796626940069),(238,67101729389236637372956817),(239,70126220793690994177663112),(240,9335174031760170688681),(241,103916332499109),(242,1107991623890280617),(244,68010268423848631332905102),(246,6494006103054195196039),(249,20605184100368234344513846969725632540),(253,4362510377),(272,14905446626656480772125),(277,1085491218207809695),(278,115465033877616092665602070),(283,124830114018634931739746326),(285,127005137035414),(289,851279296895164548),(290,140754200461481),(291,136904701190294),(292,62871780364733686727565457),(294,9445872502353861918877),(296,13577871053491706396720),(297,9335052420825128099997),(307,8707908163811694452869),(310,500914421684384458613345004665379018375214),(312,35667628712194100322598944),(315,1540295949854367766),(316,63477573991950504935607600905890488382),(317,1324083581899038726),(319,8892375574860163776647),(320,62870046294216368882516103),(323,136350717378613),(326,14161526950),(330,37783285803521946684211241),(332,37783285686418458150166550),(334,105564391800885),(336,1116980129031184516),(337,279808000370424893023302664236),(338,633901773564598933446817489085),(339,1121530463808921769),(347,125906229338245),(350,6936791010669057196179),(351,16712015912),(354,36876406926329292692013126),(356,124523639551377846750167076),(357,1720442134777831503),(358,12483674284),(360,4169428086951623770150),(361,140754468937897),(362,9445872508950931742894),(373,5192923329948073403046525343899816),(378,108203214755541699464142895),(386,12987016787980898795549),(389,77380587534779238487335080),(392,74357793388417197140459718),(395,1153027619626934417),(397,990909030104211589),(398,302093037066762025235068084265),(399,2150158271677774314969489882882095),(402,9002668707191995736177),(403,32038674249289998237229062),(407,34156213156237184156049425),(414,1085469776657350801),(425,117108659953811),(426,1044961022799421573),(427,132506520756388),(430,139104932995241),(432,32038858743756181790359570),(441,15237519568823500128343),(442,9076870067983295602854),(449,103366241058964),(454,9335137996365948010660),(455,210014103625815),(456,1117016417277452433),(460,8560104494653659848837),(461,136901949825159),(462,12752044182),(466,2892057),(476,945882303786117976143639724062),(478,1270082716897075218),(484,127006345150599),(486,614092012483900237020135956543),(487,8276094662233603991441753449431069),(489,1720437186975457367),(492,1720435537103675423),(495,8449568166842102784136),(498,1139536611954204808),(507,1031448573777354916),(508,7121289985950399856799),(512,9187347836354843353238),(513,9445872508950931841197),(519,1040445326530781329),(520,111225344864159682825822285),(537,9076838520244573298823),(538,4612122915425703477313),(540,12618036868861837647879),(542,7727890247903576009709022910128169),(543,8560158547195238596744),(546,1121519458960547893),(548,462804790350093481308189430282135533568004),(555,272378244514564324466885181462),(556,12618104421206980812825),(557,218259904036963),(558,108311694327940),(559,109411205955716),(560,116008275722372),(561,124804368744580),(564,12618104422856248205331),(565,1459212463857246212),(566,124825649627337670323806215),(569,1126006022332702874),(572,1026937276964839556),(576,7261909810680282510471119617310798),(577,32040297760945562395926534),(578,287231408959926647997627367444),(579,4612194981816908103728),(585,1035945575865442438),(586,8117526774614909689990),(589,7121298999746523029649),(590,139102516584605),(592,9445872497403442348197),(596,14020088513050473570349),(597,1040435979675230361),(598,15053020595190753755202),(600,112709740839044),(602,15089828501747556081668),(603,113809252466820),(605,132506252222621),(606,120406322233476),(607,14020088509751603191861),(608,136901815607429),(609,37783433336941040001228877),(614,14020088513050473963612),(615,703177750449056501326776868884),(620,7564052382712339865754),(622,3136185199805092503558),(626,1585329197751197713),(630,3579060207452061687830),(631,2150170653798176453410861072367660),(634,1116971878934913049),(636,77380144848956866029813934),(637,127006345175209),(638,131957435981998),(639,38552277361872608387087029389998825608),(645,720660063086346375),(649,152464114477142015958780054190553332850734),(650,141304224686144),(653,136352327082009),(658,702640713217089569),(663,127005539745855),(671,604169449632333145829630550077),(672,138555176222816),(673,981902380739747986),(675,131957435982015),(677,1531274456545656852),(679,77380144655278988214984861),(680,1031441424804364421),(681,287231408959917638049996210196),(682,1720443784716410942),(683,136353803935839),(689,1540282755446259734),(691,876630),(692,138555311210682),(693,8117414157133615939717),(694,62870636653085369849487502),(697,4612077878328240087065),(699,1720443784716410974),(700,9187446928741456142493),(707,1107991623152033961),(713,37783101282034715055530016),(715,2535603292888472296343973581291549),(718,32040223973969267557703684),(719,2535563671855448907461402672087084),(721,968380034703417494),(722,126035018123768025208995866),(723,1153054008711315613),(725,1153058410315186357),(726,292183169190877664491053039648),(727,37783433354946641343717405),(742,309521886338924840859684020249),(745,279807698323500492044639010848),(746,9482761497890326970464),(747,309521886338902317915691253780),(749,9039760383413524357277),(751,8449424030210194456708),(752,74961075454363176883257360),(753,3449191),(755,1099005318040723589),(757,1153027619224346784),(758,1139528367697461300),(761,127008761053353),(763,12987070831177568067609),(773,309519165997544756919495245870),(780,1612350795918647366),(781,1720443784515035223),(784,9335174030108284944436),(786,12655142036638245118046),(791,2072801),(793,9335034403677772824780),(794,106114617516182),(795,1873550777609060432),(798,562165247648998981496703378317034425663532),(800,15436906723),(802,6383334645262242160775),(804,1153027620096696473),(806,2150158270771006118244577354039340),(810,35666890761360860283920409),(811,139104932995303),(812,1720435537305329726),(815,1062977070777794724),(818,8892109854234201129096),(820,8560320691626036068485),(822,20771540461079818391499963724577669140),(824,1116984526607818884),(825,1121528811319894176),(826,77380144848956314797605031),(827,29319919505397767626555414),(828,127558852403350),(829,9445746381771072979101),(830,131404995559591),(834,9076883578782177681577),(835,7895918115861831000198),(841,954868679756292121),(851,1153058410315260133),(862,108203399286038329102753862),(864,116553870221365),(865,106114214781063),(866,1121523312151003272),(867,1080990919531241622),(868,9187564022331767816328),(869,963862689435271233),(870,12986944728737794744349),(873,279805582186631672750512799761),(876,136904633532440),(879,2271899778577775274351287710793772),(880,15827743311141397766173),(884,1860055373164896318),(888,36876591366748432358686752),(889,1121476580557750356),(890,1135039063399170220),(891,1135037413527748780),(894,1121502422235463828),(895,118207298977924),(896,9445602263833949544608),(897,1108011415368016041),(898,117107787350148),(901,9482747966750479745108),(902,657599221734449205),(903,75264524642103917297320087),(906,131957436039342),(907,131407076245678),(910,7084207323526201778201),(911,527425932573040667241065750621),(934,127004935749767),(936,309520979644560129890420490272),(938,210013029646387),(945,129359564235807841105625138),(973,1153060607123431581),(978,9445746381770133455005),(985,1071984270166999255),(994,108203214755541699262930991),(999,136901815607460),(1002,136902083084312),(1004,1711436585126035516),(1011,7748348669620493910163),(1012,16710983704),(1016,12618009843414641926169),(1020,210014103650366),(1021,194071185047614),(1037,711654512695975969),(1042,262462633392378466706752110620),(1043,1823994134176776196),(1044,1842008532686258180),(1045,959366236768223379),(1046,3579082729299630407712),(1047,72845455256526777146785932),(1048,11400650838089163833364),(1049,3547445),(1050,963862685744357416),(1051,3252489),(1052,3350797),(1055,7121298999746992775313),(1056,1769972931565568044),(1063,139101174472878),(1064,3547417),(1065,5192923329947888899567644306800796),(1068,3350811),(1069,2892061),(1070,14094852763866106617878),(1071,3547421),(1072,11274821685),(1073,262463237744553761983627837444),(1074,3547423),(1075,3252519),(1077,3350823),(1079,3547433),(1080,14352044320389790793794),(1081,14499618272979467206722),(1082,1783483730447679532),(1083,14794766178158820032578),(1085,633899657538392573543294845096),(1088,63145550647122476797166260155119796292),(1089,3416373),(1090,1787965337157812228),(1091,1044931881915957381),(1093,815247201072816281),(1094,3350841),(1096,3350845),(1103,136899801104408),(1105,3547457),(1106,3252549),(1108,3252551),(1110,3318087),(1111,1044931881915940873),(1113,124826092304153396034289690),(1114,126035018231867610875183154),(1119,277330608654923736974124138512),(1123,115465033909158333964238927),(1131,37782695435645196773670965),(1133,954843394345042004),(1134,864771401797632064),(1136,114852565098911131977089069),(1137,1134987379439861884),(1140,8744747577974843482260),(1142,3514721),(1145,1080944183911415920),(1147,3416421),(1148,3449189),(1149,3481957),(1154,614076597203564272095964356668),(1155,3481959),(1157,136904499298328),(1159,9002826355171669549204),(1160,127005539770518),(1161,963850593599782998),(1162,12618126954048994861126),(1164,2535603292889062664220725840937040),(1165,2393604140929220610521119093817382),(1166,3481969),(1167,623995531359238162279860240532),(1170,124826092412252981700476978),(1172,684627416702812184),(1173,1008886589873487968),(1174,292188911588520833979833827348),(1175,810728206269186100),(1176,657604719426961424),(1178,8560320698775009263749),(1184,3137877),(1188,11274723353),(1193,604186074354943536044875022504),(1212,548888),(1213,37783101318059662709923844),(1229,1117019712389267588),(1236,34155954870289456265691158),(1240,9297974251003831173244),(1241,1616859344019447902),(1254,815235655193903188),(1255,9187550532977523703905),(1256,127005539819679),(1257,125906229502109),(1258,864775251229179968),(1261,1585320401323090000),(1263,1116978476005171285),(1265,131957435982001),(1267,8117436686676624883865),(1271,17181909221),(1272,73752887527039391577047177),(1273,7748506940007999354957399547822174),(1276,107599010140684363347304516),(1277,35062317171089103640510484),(1278,1720437186371412047),(1283,74962477483483870092533892),(1285,136354073264332),(1297,136349710737540),(1309,14020088513050473963580),(1311,1044962122311188649),(1313,292188911514711338583723286548),(1316,57430876234641815261855886),(1317,1031423831812767891),(1318,1116971880009179217),(1322,9297870650066298150935),(1324,846776246755074181),(1345,140754200338601),(1350,16644841496),(1355,1139548706582134934),(1360,9076843046387410583687),(1362,1107983376009306259),(1364,1107991623152009366),(1368,12618036870511105556559),(1369,99517413433477),(1370,135252682383510),(1371,846776247090651269),(1372,1720443785051881534),(1373,12618104422856248696854),(1374,6383316631413488566420),(1376,210013029818430),(1377,37782141979266043915526173),(1378,287231409033736142291944996884),(1379,2353039321721917269672125079879748),(1380,8449478080004806123673),(1381,3383639),(1382,3416445),(1383,3121505),(1384,309521886338974382107604516896),(1385,37783433323428041827393568),(1386,136352327180313),(1387,1720439935150284831),(1388,544759509646406076895413289100),(1390,1540282755446104086),(1391,3383679),(1392,3137917),(1393,37783211921961261162004511),(1394,135802303979668),(1395,1116985627528806532),(1397,16443154556),(1400,106114013454486),(1401,106115691282591),(1402,108203214782563847118823494),(1403,136901277941812),(1404,12080283700),(1405,136902083248192),(1406,12885590080),(1407,16644251732),(1408,1253460),(1409,1022421581635739802),(1411,688152),(1412,16644251744),(1413,37783212016542352371523604),(1414,136899398991896),(1415,786456),(1418,1116981224716894238),(1420,36876591425296876916408352),(1421,36876406926330942429200416),(1424,309521886412797393246775394364),(1425,3416405),(1426,1135012667535564825),(1429,9003074083391570215081),(1431,1720443785052012638),(1432,3449173),(1433,3514709),(1434,1720443785052012606),(1437,9003038032051945513128),(1438,57429843203460139597349006),(1441,106115355779241),(1444,1098977826223325317),(1446,3023207),(1447,136905640345652),(1448,1116976830227316788),(1449,9445872508951536042172),(1450,1153060608666992819),(1451,16980549716),(1452,1035925232349929606),(1453,262470492037476332793191841836),(1454,16980549684),(1455,1098981675319402643),(1456,1098995419684708499),(1457,75264044851098923214028950),(1458,135251876823103),(1459,1711436584387518493),(1462,127005405552775),(1463,135252682129555),(1464,1080947480969355317),(1467,134153036538004),(1468,105015844151461),(1469,136349240836228),(1471,1253462),(1474,1071984270166769833),(1477,37783212016545651845988432),(1478,9297843613625530097688),(1481,3383655),(1485,1540278906819698713),(1487,309520677302483314084187455536),(1488,1044961022799683748),(1492,703187724824897537175839735820),(1493,118209446723734),(1494,9445818464102981640328),(1495,1085473624411127944),(1498,77380587620358628872519861),(1499,4612068869479717904404),(1500,1711436585662906428),(1501,136349642825769),(1504,105558753746969),(1505,711652310518341665),(1506,3449175),(1507,3137879),(1510,14020592917858611003484),(1511,623995533130310267332200071364),(1512,76171182140357687318487176),(1513,139100905971886),(1514,12544308438262644121620),(1515,15200680120022244499481),(1516,15385147574505182036028),(1517,309521886338924840862301519904),(1518,309521886338924839761984585760),(1521,136901345706132),(1523,1843368),(1524,1544788004811014176),(1525,9076897062090651648148),(1526,129757741392005),(1528,1724931989905834064),(1529,12986944727638753157151),(1530,1153027619291390109),(1532,3514711),(1533,139100368904339),(1534,1711436585461653596),(1535,1720439935150301243),(1536,139100368904325),(1538,9076834016645147377832),(1540,9445818463007429894320),(1542,940937193163764738970586939412),(1545,35062427851553545898213396),(1547,8892402627796626964589),(1548,9445818460800285515857),(1550,633901471333153050184327233708),(1551,67101803230256677629698198),(1552,9297861642867715055701),(1553,1112516666678870180),(1554,117658348167263),(1555,1139543212245418148),(1556,1134994527406293116),(1557,1531305793096949828),(1558,134153036538020),(1561,1107994921686679684),(1563,66497856896837421320347788),(1564,1099004215777730733),(1565,37783433354950489835978772),(1566,14020088509751603462227),(1568,14610298737421724516418),(1569,1026918033095172228),(1570,1098984424098472084),(1572,103915996954781),(1573,14020088509750529646652),(1578,1098981675319574661),(1579,1098977826827509908),(1581,1139547611433074881),(1582,1878051627853185044),(1583,1121500772766572697),(1585,864776896871931929),(1586,563003283292282909),(1587,869298093987987615),(1588,1540284404713824326),(1592,98967322140813),(1594,106115557138606),(1596,1157563657733275761),(1597,9297848146915528573052),(1599,1720443782971269151),(1601,1153027619291398301),(1602,14093875484396838723671),(1603,105565935476894),(1606,9445602264933125587089),(1607,7822122132367738052740),(1608,77380587593330983257538729),(1609,959366238379032733),(1610,1720442135448969310),(1613,74357424264355398253084825),(1614,16644841556),(1617,1153027620096704657),(1618,3137895),(1621,963857191877664901),(1622,16443228326),(1623,136353871487108),(1624,126035128867289459990429732),(1625,1843286),(1626,1153054008711487648),(1627,115154464449364470646194212),(1629,9261364533069014925476),(1630,106115557081245),(1632,1720443782971244575),(1633,1153054008711544992),(1635,9076897068139441995924),(1636,125355601207437),(1638,9150684042235256955014),(1639,66497856833789775383339156),(1640,33551491928950896100589612),(1643,12987016787981905371153),(1647,77380587534779238151790760),(1648,1031423832416821381),(1649,75564874335441879278280861),(1651,103366240837765),(1652,1040435979675148435),(1654,136901949825174),(1655,1080990368634101844),(1656,136348636086288),(1657,73753035317191151377784965),(1658,12581242475301330321500),(1659,124807187701924),(1660,124806717800596),(1662,1067447680156934276),(1663,140754200363189),(1664,127005539614855),(1665,279805581928377254618262143007),(1666,106115355779217),(1667,8301827554674377605256),(1669,74961075454362628134158481),(1671,1116972981131706408),(1672,114852565098911130903347229),(1673,1031423832416747653),(1674,135255970693295),(1675,135252078354582),(1676,107598678099293235598630948),(1678,108203214782563847118823462),(1679,127006345150639),(1680,127006345175190),(1681,1747442840008957956),(1682,65893984233300869403254917),(1683,132504104681649),(1686,999895335282401430),(1688,1843353),(1690,4612077876679308206102),(1691,8855301943827497287845),(1692,139104395731104),(1696,77378373745324965554774164),(1699,123314603042287727034376258),(1700,64079746868077093224218708),(1702,1116998822943662096),(1703,37783285731459404239716384),(1705,1107991623151902870),(1706,1108003718786597023),(1707,118210453479583),(1708,1117010918041362462),(1709,1117018059497611305),(1710,12544308441011691626564),(1711,1585320401255530525),(1713,287231409033736142290602426388),(1716,62871780364728738858016908),(1719,7674638256169058181253),(1722,53199119357155448965939336),(1724,7121289985950399848601),(1725,35062427860559644097486873),(1726,968379483134885918),(1727,292183169190877666690411528214),(1728,12987070831176964505632),(1729,1711436585461653564),(1730,114857251049340192068108348),(1731,623996742056093833370596147360),(1732,1032479775865302696979031826468),(1733,14020088509750529458235),(1734,1720439935150202927),(1735,1135025313731870844),(1737,869298644079050780),(1738,139101174407316),(1739,139101174407332),(1742,134702322122836),(1743,1062184593820167800035664404501),(1745,8892375587506359509128),(1748,1585320401322639391),(1750,118210252152982),(1751,73752740007131645353918492),(1752,4624914339080907636745215457599633),(1753,102763306875732796166021140),(1754,1153027620096835759),(1755,1153027620096835743),(1757,1711471770639171676),(1758,9335151509363249086651),(1759,136353871487006),(1760,1085491218207908000),(1761,1153058410180960485),(1762,117110941851805),(1763,136355616866513),(1766,1134993975838253151),(1767,9187505472788638302376),(1768,104464746012807),(1769,37783211944483109401493536),(1770,37783211944482007742152735),(1772,14942340134597927993410),(1773,14610298741271156064322),(1776,12987070831177568526368),(1777,309520072249205628368878567444),(1778,1031430429688012936),(1780,77380587593332631719485585),(1781,9445602263833278390417),(1783,959366236432547868),(1784,959376134184804486),(1786,287231409033736142291944603668),(1787,1031445275242807444),(1789,869283245211238428),(1791,36876406926330942429298720),(1792,72845455265533977341075596),(1794,131957436063918),(1795,12544348966810663755801),(1797,7674638256168252850309),(1800,20771580998661322183949483926203129878),(1801,138555311210687),(1802,981902380739747991),(1803,139100368904345),(1804,309521886338974382107604000793),(1806,37783101313563761341874224),(1807,37783285731457754636484630),(1808,131957302001805),(1810,269902967459890680502558244892),(1814,292183169190877664491052728342),(1817,472928157434875828505397166100),(1818,1720437186975481918),(1819,14093821435703349223455),(1821,20771581045703950444968154482511970326),(1824,140754200436917),(1825,73752887527039391577047172),(1826,9003096601389706879145),(1829,76473782561666368001245357),(1831,12986944727638283100185),(1832,140754200461544),(1833,959370086871089300),(1836,1153058410181042345),(1838,12544222866020157857817),(1841,52896666541324006669254792),(1842,1720443783441211454),(1843,12987016787982039638033),(1849,1121499673456427156),(1851,1080994217999245484),(1853,12987016787982039588881),(1854,12986944727638752878617),(1855,12986944728738600050713),(1858,1135039063399170237),(1862,4058720597062372016160),(1863,72845344589573134576918664),(1865,8560081978854747472005),(1866,136354877857879),(1869,12618104424505516113942),(1870,130857387729065),(1871,959366238378950809),(1874,125906229428372),(1876,1085493417432424617),(1879,73753035317191154666340501),(1881,1040424433796546693),(1884,131957436039345),(1887,127006345150630),(1889,4612172460519766794272),(1892,10330793692020162609172),(1893,127008962560169),(1894,37783285790007848797437984),(1895,37783285790007848797380640),(1896,711647912471830561),(1902,720660063086346385),(1905,761196308224721044),(1906,309521886338924840860489351197),(1912,14094852763865636397081),(1914,1022438075987951764),(1915,1585320401457225760),(1917,1044931881915711623),(1920,138555176222744),(1921,136905304703000),(1924,8264952076524132671509),(1928,9076834016644946051240),(1930,519972228317374268109969721055068817817631),(1932,810733705034899477),(1937,14020088509751603454037),(1938,135802303979684),(1943,53199193144132843315757192),(1945,125906699329705),(1947,12819202207),(1953,8744801638765108428936),(1954,6678405983748827086872),(1955,126035128804232467466305562),(1957,9445872482560639369390),(1960,12953575596),(1962,127005741097110),(1967,127006345150633),(1972,104464947339399),(1979,1108019660899664020),(1980,6235720160275651002503),(1985,1008893737839919200),(1987,14093861976347406483503),(1989,96218610131094),(1999,1153058409374777396),(2000,1153027618821636253),(2003,136350113390724),(2009,1116978479696093205),(2011,74357498236005666159640711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c31985891415 0x12dc25e86ff064a 0x1e5c5bd43258962 0xc96386892f064a) (w 0x23a433182e5199d 0x1c3614182a88d5b 0x1354135802b094d 0x1c865e7865b05d2)) (q (w 0xa02394c1211ca5 0x1d842eb473b80da 0x1e1c418837b0eb6 0xbe01788168baf) (w 0xb0416e82e909f1 0x1cfe40686a68e7b 0xce465e47438f62 0x1d863ad8a3a8ebf))) (q (q (w 0x1eee55483690599 0x1f2e2f785dd0021 0x1f6e06d80e10381 0x20cc49d876106f5) (w 0x1e2468c88ff11f6 0xd3415547618da2 0x1f863008dd28fbb 0xb323f5c595008d)) (q (w 0x1f1c64a47ed862a 0x22ac45488731bb6 0x15142bf85ec8fe7 0x2022f6caf9143e) (w 0x2062b7867909fa 0x1d1c3a282ed0fd9 0x136c01644fd877e 0xb6130865d0cc2)))) (q (q (q (w 0x136e300878713f5 0x14c426d81671c59 0x1ea42f68af90b82 0x163c508859512ea) (w 0x14c46fa4167943a 0x2bdc2b7c5c10f0e 0x17b40b3816302c2 0x163c508859512ea)) (q (w 0x15fc5074163943a 0x58e50e816302cf 0x28440b1860102cd 0x35520b1ca1d0b1e) (w 0x1fcc24041678f62 0x1fb65c98adf0cf3 0x328a3f9c7931b85 0x1523afcc830ebe))) (q (q (w 0x126a02ac33b109e 0x10643fc47fd884e 0x201c02a47f98c0e 0x89c056802680ab) (w 0xe4c2b840278672 0x54c1d143938efe 0x15722b8c7b706d6 0x1e7c238853d022a)) (q (w 0x170429886548eff 0x1c8e5a68722900b 0x112a404c6071cfd 0x32f40e2481d997a) (w 0x341465e8c36838b 0x1e242cb481f8672 0x6822cbc7c10b92 0x8947714821878a))))) (q (q (q (q (w 0x1ec65286189047 0xa402688da80f7 0xb7c0d0483181b6 0x20ee15481a1877e) (w 0xa14351839917c5 0x147c39d439984ba 0x34142118a488a3f 0x3e44cf473b843a)) (q (w 0x844772483d92fe 0x7600e846a9087 0x11ae3da848d1541 0x99432e82ed0709) (w 0x21261df8b76908f 0x37c42480e51a41 0x33a45bb48498f42 0x21243c083c3078e))) (q (q (w 0x1e841b1863f0f6a 0xa2c42382cc8787 0xf0c3d083630c7e 0xf1c1b18aa4878f) (w 0xbb41c548478f6a 0x21263d082650cba 0x211c4248d150599 0x1ed41e183c70d02)) (q (w 0x1a0a1e1c3630c7e 0xf0c3da8c331336 0xf1e31f836306aa 0x19fc147835508bd) (w 0xf0c31f87b50d02 0x1ed41478fb68cff 0xf1a423c3630c7e 0xc4432d872d19fe)))) (q (q (q (w 0x211c22f84b708ba 0xf0c3d0863f0f6a 0xf0e31f83550cfe 0xf1e330893508b9) (w 0x9a433fc32511e5 0x2a821e3c7a1078e 0xf0a248c7b50922 0x184c0f443c38d2e)) (q (w 0x12e438a41e9831a 0x1ed421945698ad2 0x3d4463a8c388867 0x564680472d8f42) (w 0x44c091867e908f 0x25f4003897e9093 0x258410089be90af 0x29a40038a7890e7))) (q (q (w 0x14cc2dd8f4690f3 0x22261b48b7890fb 0x185a447c3b51c49 0xc92259c4af0966) (w 0x1e84134838706ce 0xc0c59746178706 0x1e440f048999cca 0x226e3d18b6083c3)) (q (w 0x3de2057c229015d 0x4a43344229844a 0x12fe3c484be8cd3 0x168a450c7b11aa5) (w 0x108c0ca45a382ae 0x108e212872c832b 0x5b2396c7871e45 0x68427e416d900e)))))) (q (q (q (q (q (w 0x223e35f888e89fb 0xda0eec21d03b9 0x201c15240378582 0xa9640382ea843b) (w 0x3d2175c231103d 0x1ea411640f58f52 0x7ce26281f2845b 0x17321e6c7a30799)) (q (w 0xaec18f45cd8f12 0x6d63cb81b48577 0x8da010c7a90041 0xaec28942378f52) (w 0xc7e3c3866c8577 0x144e4c78101143d 0x11ac22f80e31d7d 0x3b2c36382850082))) (q (q (w 0x179c33f40e38c7e 0x3d447af445f86d6 0x9261a782488cdb 0x28fc3428769121d) (w 0x4433f46858f6a 0x1ad440685aa8d8f 0x57c5e285648b57 0x1bec64a8b19128e)) (q (w 0xe7a40fc6010f52 0x11d433048a79ea2 0x147a455c6971153 0x3bd4330451f8132) (w 0x11de3cf826108ee 0x1df41b48e450599 0x2961a580a49163 0x15da448c8910959)))) (q (q (q (w 0x22844e548b795be 0x32ac0ef8f5e9173 0x4d409c88b883bf 0x6342ec85b09173) (w 0x17664068e588b63 0x104c20c8c5f1395 0x22f603f8e929177 0x29ea460c7a91575)) (q (w 0x29ea462c0c10afe 0x15fc450898f14aa 0x2a7446281350b2a 0x1db43ca8a6b0be6) (w 0x23162ec834d0ed2 0x25ac209834b107d 0x26bc73d8e35197a 0x2fe42e188e51296))) (q (q (w 0x22e406089fb1596 0x2a2430087b10b0e 0x1cc21f48c98b1e 0xda401688e30506) (w 0x1e3c464877d06d6 0x263c2898a7b143e 0x15fc3c9870314d6 0x1a2c54985890b2a)) (q (w 0xb63448aad0f62 0x1df41b48b430be5 0x85428881a48e07 0x214043896b131e) (w 0x10fc4438d8f14f6 0x2444210833f026a 0xa143818f5f0cda 0x1a24556802d153a))))) (q (q (q (q (w 0x9ca016c58f1512 0xd343ee88870e7a 0x5ac39e88ae8fbb 0x169c2a781f11ea2) (w 0x23642e18851135e 0x2a2430088c5125a 0x29ac28987830b1e 0x29ec45c87ab0f2a)) (q (w 0x2a742ca898f0afe 0xd343b485f30fba 0x1cfc2d585d90eda 0x1a24016880d0f62) (w 0x144e04b8664805b 0xaca2d5c58f155d 0x2744624473f84c2 0x1e5661488a08f07))) (q (q (w 0x12e438985f50389 0x1d2c37841c5895e 0x26bc08582110beb 0x16ac54480eb0236) (w 0x25aa389c11b1842 0x26bc47282311cf6 0x38b455d85c31596 0xeb42f683631172)) (q (w 0x2814557853103e2 0x2ab430087a9146e 0x73a457c5ab1512 0x2ddc424839b00da) (w 0x14244d78d930ebe 0x14c4716862b0b86 0x2aec56588e5155e 0x1e520e7c5ab1512)))) (q (q (q (w 0x7fc6c989cb0982 0x39ec4b581cf0416 0x22e455d8acb11ca 0x2abc2f68b4f06c6) (w 0x2a2455686010f52 0x281445783ad0b56 0x165455741cf946e 0x22be2138c5e8f2b)) (q (w 0x73c462c795131d 0x1e541d6898e839f 0x39042f648c9940a 0x28dc0e7880d1192) (w 0xebc4c741cf955e 0x73c5578a050b2a 0x23260168aae839f 0x2aba030c02d00c1))) (q (q (w 0x32f235cc1cf0d72 0xd2c15884530bd6 0x39ec4b580850462 0x170c56589af11ca) (w 0x1ae43c7892d1576 0x1ea40e788c50202 0x17ae2d58a890c02 0x17ac122876d1171)) (q (w 0x18446281cf155e 0x2abc0e78aad154e 0x2312030c8c5164a 0x1745d642458756) (w 0x7c47a886f902d6 0x241c2d3854f1a3a 0x236446a89af10a2 0x2a244968abb0b86))))))) (q (q (q (q (q (q (w 0x22e4549802d0f1e 0xdb43b687dd04ea 0x17cc54e87ab0e86 0x20341a685d90ed2) (w 0x28dc08086b900c2 0x16ac55781cf048a 0x16ac5448601118a 0xb44648018805b)) (q (w 0x2aba030caa7039e 0xb400c86891f3e 0x18440b8aa7039e 0x5e466342458b56) (w 0xaec21d417582ea 0x3d4451850d0f92 0x16d42df84ed0832 0x230471689cb11b2))) (q (q (w 0x2ddc09a8c290796 0x1c642988a571eee 0x85c12286010f52 0x1fc5448a37131e) (w 0x1ec40ba808512d6 0x2a9c2d585ed00c2 0x73c557802d169e 0x42c20985f481eb)) (q (w 0x36c4d78ab50b86 0x238c07a80eb0226 0x263c10b807f00e6 0x18451b87b102ea) (w 0x73c2f686010f52 0x2a24557802d169e 0x17d424240f58b56 0x26ba085c6010f52)))) (q (q (q (w 0xa0c08585c31362 0x2a2455a83a30826 0xd8c3d881cf0b56 0x3ac557802d0bda) (w 0xcc12081c68217 0x129c01f8c49078a 0xa0c13f8c87085e 0x30a461985090736)) (q (w 0x2394091862b11c6 0x16cc2e18acb135e 0x4d406d8e2d1576 0x18043d485310216) (w 0xd8c3d880f5048a 0x18451b82170bda 0x1a242d5815d1512 0x2abc0168aa70032))) (q (q (w 0x13ac15d4019839e 0x10643fc8ad70876 0x16fc451894b09da 0x23645fc89cb0b6a) (w 0xf2c4608c291c5a 0x3ddc5bb8b49026a 0x14c452b82170032 0x1ea438c8061146e)) (q (w 0x16ac54482450c02 0x2d3c55385ed0f62 0x660e78aaf005a 0x3ddc5a4814518f5) (w 0x644c788bb0e26 0x18451b87b106c6 0x73c2f686010f52 0x2a24557802d169e))))) (q (q (q (q (w 0x138406640198b56 0x11bc7a1865a805b 0xfe1b18baa8067 0x1863a787491d35) (w 0x18b207acc250c4d 0x348a085c5110406 0x85c6c0417590e2 0x73e3d488c682f3)) (q (w 0x3c42122cbff1049 0xd2419e427f9a2a 0x81430386f08577 0x964759433d8832) (w 0xf1604b882e8693 0x392a217c76d1161 0x172472744858f32 0x196c26f8bce89d7))) (q (q (w 0x188c26387d28a1b 0x14f46fb45ab8b8a 0x18d421783a08b6b 0x16fe03f873e885f) (w 0x262a177c2ef19f9 0x2822f5c9ab01f6 0x2cec69340a189ae 0xd341ff879d00aa)) (q (w 0x135e5a98cde80ab 0x353a2f6c7490be9 0x31d40b145f5984a 0x1ae61ff81628c47) (w 0xe0a389c6fb0155 0x10a45798c7504ca 0x33dc75783828853 0x170c535473f8f46)))) (q (q (q (w 0x1dac3b98cc68f3b 0x32f41758f2e8ed7 0x2c8c38d863685d7 0x18de2e0854d1876) (w 0x10614280411d7d 0x3a7a35ec6bd1929 0x5dc7bb471b86c6 0x203465a879702e6)) (q (w 0x50c33f41778f62 0x3ac62285ea8287 0x1c00c85c109b6 0x17ae5428a7714ce) (w 0x4d409c88a1138d 0x262c2f5ca770bd6 0x163c2bf85890ce6 0x19ce2ca83630f2e))) (q (q (w 0x1fe653d801914d5 0x262a339c67302c5 0x2d9c4d5482f9292 0x2ccc49e89491f42) (w 0x6429885c10a9a 0x299c3c78101000e 0x262c2bf858914ee 0x17042a64871950a)) (q (w 0x19cc2ca882e9163 0x29dc2bc89c6905f 0x29da2bcc6010c0e 0x4042b788b98afe) (w 0x29da45dc58914ce 0x100409a815713f6 0x15e445d81ff138e 0x162453381010b82)))))) (q (q (q (q (q (w 0x10064018aad0f12 0xfa42e487e11171 0x20bc20089ab0416 0x21c44018aad0f12) (w 0x16544c5858f150a 0xc340f144018ce6 0x13f42518baf0d92 0xd342288453077e)) (q (w 0x2c820f1c6b3101a 0x78c4a4430d8f82 0x20be20086730af3 0x165441787431305) (w 0xf2c2eb48718802 0x17042d38cc31e32 0x15142bf88570ff2 0x25cc438824f160e))) (q (q (w 0xdb42ca882f03c6 0x78e200880d0ce6 0x10040f185791619 0x26ea0f1c5950ce6) (w 0x100609a81391142 0x1b222bcc6010add 0x236439e88511d92 0x18442a780c11ea2)) (q (w 0x29fc6fd89a10272 0x1f740f881010af2 0x169e3a1880d06da 0x1fc40b580fd0345) (w 0x21445e280d300ba 0x25344a388db0d92 0x3d4466088bd0e7a 0x387c56989bb0826)))) (q (q (q (w 0x1004300821f0a9e 0x298c52e8a61133a 0x7c43d485a714be 0x1f042c4834d0b1e) (w 0x39643b687dd0506 0x1d0c406836d0d66 0x153c20985f481a7 0x267c2e087a7043e)) (q (w 0x34c52d8a6d14e2 0x15fc2c4858f03e2 0x20341b686b30fba 0x2eb437b40d38e86) (w 0x153e28e84a30e5e 0x113405284270479 0x12bc37b82ed0e7a 0x13e42a787450e2e))) (q (q (w 0x20342c780d3033a 0xdb41a680370fa2 0x17ca01bc6b30e86 0x396401b80d38ed2) (w 0x1fe201bc80d069a 0x78c2ca803706ba 0xde4a4857f0b12 0xf54181804910c5)) (q (w 0x3dc08486f107ce 0x1f043f08ecf1c5a 0x18042bc87a9105a 0xbb62e085310f1e) (w 0x2c3c4bf88570032 0x25e42c4897d0afe 0x7c42ca8037130e 0x1d64378403783c6))))) (q (q (q (q (w 0x390227cc6011c5a 0xde01b8163101a 0x163c2bf85890bd5 0xdc4c5879706c6) (w 0x15e4556454f8b2a 0x169e0f88101000e 0x78c2d3858914cd 0x58c2ca80371316)) (q (w 0x22e401b81890a9e 0x184c2d84189806e 0x208c114814283c7 0x19fa0a1c38304ba) (w 0x624555422986d6 0x1e404a82ea8a9f 0x7ac28181e685d7 0x5640a9867e83d7))) (q (q (w 0x169e13e8cac8a07 0xe722d8c1450cfd 0x2f9a2ebc04f009a 0x12fc5ad422b8456) (w 0x17ae6e28162897f 0x201c0cb83ff09ad 0x98e1318a58832f 0x135e2e085c91339)) (q (w 0x17d64208893083d 0x1c52309cadf0c35 0x184c4614673901a 0x21840b146c99b66) (w 0x1cc42f946f78786 0x1cbe31f8a830e2f 0x218239ecb0112f9 0x18fc34a89cf0e5e)))) (q (q (q (w 0x1fca3eec3c302c6 0x1f74218861d102e 0x208e37a89528fbb 0x1e4c37b85e701c5) (w 0x19f404040e38d2a 0x38c1ae805e8103 0x36ca071c3c30fba 0x2bec2f3c7890202)) (q (w 0x19f630d89451646 0x25dc51b857f144e 0x1d0c397859500be 0x273c37c83c302c6) (w 0x17e07186950c7e 0x574023867d146d 0x273c37c83c302c6 0x205a33ec6950c7e))) (q (q (w 0x25dc58087f3000e 0x58a33ec61d0cfa 0x289a37bc3c31292 0x38c02f867d0afe) (w 0x19f6381804081c7 0x261c4bf881b05d9 0x127c0e280cf160e 0x228422184410b2a)) (q (w 0x385407380df0742 0x15a43c0857f0a86 0x14144118bcf0586 0x19cc70284af0972) (w 0xf0c0b187ad1a2a 0x273c33e85890c3a 0x200c78089790c7e 0x37e3c986950fe6)))))))) (q (q (q (q (q (q (q (w 0x11d4455847b0e41 0x11ac4bf892911ae 0x58c31f86670b2a 0x1e4c34a8f010786) (w 0xdac3f988030cfa 0x14041c940e781be 0x39c04086830622 0x162437b80df0e7a)) (q (w 0x273c02f80e30cfa 0x17e34a863f0f5a 0xf0c0b18949161d 0x37e0038a6c8103) (w 0x117a02fc05f0101 0x3a74397804108d6 0x1e4c31f869500be 0x1a044f185f28083))) (q (q (w 0xa1435187ad147e 0x1d340a7846280bf 0xa141a482dd190e 0x103a040c77d1ebe) (w 0x3cdc1ac8cab08f2 0x12bc142812f0102 0x1df468a8f5f0e2a 0x19b401782728103)) (q (w 0x38e3fd8626805f 0x39e612881b09ae 0x29b44df8ac31341 0x58c3fc80e714ba) (w 0x95c0f084430fb6 0xbc64382e705ca 0x214231814f01b6 0x221c15582b116da)))) (q (q (q (w 0xa1437c8d150102 0x163c2ca87ad0b12 0x104c2bf82471ca2 0x1a8c02f877d1ebe) (w 0xb74184802e8103 0x63c36282b101b6 0x2e14246849903be 0x17c3be8f5f0102)) (q (w 0x16542c7857f048e 0xbe14286a31ca2 0x32b451f85470d01 0x1a8c3d6802f0ed2) (w 0x158a017c041050a 0x644192405f97d2 0x57c61d408181fe 0x39e2e087c11d86))) (q (q (w 0x58a07fc02f17cd 0x554680412f96c6 0x31242608b5f0cfe 0x57e1b1879713a2) (w 0xf2c1ff8dd51189 0x6466248386831f 0x28ca0e2c4251a3d 0x2804781854f075e)) (q (w 0x71463a41e1805e 0x6f2172c3630982 0x31a430d8abb0092 0x3dc08486010f52) (w 0x362418f88d1128a 0x109c6e841bd8b82 0x230c31b86128623 0x14c43c785e70202))))) (q (q (q (q (w 0x242c18fc7c10c02 0x29bc52f80071526 0x14c40de43498b12 0x252439e41bd8da2) (w 0x6f61278691037a 0xdb40de87eb0ff1 0x7842bf83490b12 0x25fa0dec041005e)) (q (w 0x15fc01785951292 0x6f6017808b037a 0x30ec5fe875d196d 0x1fe43e086d10b82) (w 0x92c3508cff1006 0x390c63a80eb0f9e 0xd8c3cb82e5038a 0x29bc52d878b0d22))) (q (q (w 0xd262ca897e849f 0x93c5138359875e 0x205c3508cfe849f 0x1a4a207c85707ff) (w 0x1a8467f8817000e 0x16241278595081e 0x1e1c585440f8116 0x36142e4824488bf)) (q (w 0x2fe45668cb11296 0x297c3688a6311a2 0x36142d5864c848b 0x23b449d8ac113fa) (w 0x23d447e88fb15be 0x15943ae85370c9e 0x1ea43e0831d048a 0x1a443c286d10c02)))) (q (q (q (w 0x297c5318a390802 0x200c3fc845f0e7a 0xb3c12586a119fe 0x31d40758dcf0f9e) (w 0x10c417281c51c86 0x1e5c2c4824f081e 0x6f40b1808b06c6 0x3fc01780410afe)) (q (w 0x10c41ff41bd83c2 0x18f416442458fa2 0x11ac30884130c72 0x57c42489bf0736) (w 0x173c2dd85cb1342 0x162452e85311876 0x1f3c167824b0d42 0x1bf463a80eb1b9e))) (q (q (w 0x1f041228a29038a 0x2a0452087850da2 0xd8c4fb8a7d0d22 0x162452e415f94da) (w 0x93e5448007048b 0x26020afca6d02be 0x15fc0af42c9875e 0x16544a4898082bf)) (q (w 0xbc0f0815f02c6 0xbe0de80ff0082 0x1c640fd80371451 0xd3406940ff805e) (w 0x27dc2228a290bb2 0x1a02069c02f01fe 0x30ca07fc2850e2e 0x6845c28b7701b6)))))) (q (q (q (q (q (w 0x3d5427d83630e62 0x251c5e2856282bf 0x1a1463f861108f6 0x36c0a9891f14da) (w 0x57c158804d08c6 0x3e0c09a89bf01fe 0xa1427d83991eaa 0x195c38c85d506c6)) (q (w 0x203451487ad0f2e 0xb2207fc69b19fe 0xd8c0208e4302e2 0x33fc4068a290f2e) (w 0x58c07f89f70d36 0xb220afc02f01a6 0x2b8c4df4171823e 0x160c25585cf14da))) (q (q (w 0x247c1d789811602 0x1e144068a291342 0x1c6434d8cff0baa 0xf2c07f89f70cae) (w 0x2c020dec79706c6 0x29b40ad8d350a62 0xa2c4e8870f137e 0x13040b881bd1892)) (q (w 0x4d40af800f001a 0x29f44068a2906c6 0x1a6c67f85d50082 0x3fc4fb86570e32) (w 0x57e01780d302c6 0x5c449581110591 0x1e5c3d68cc71a02 0x27dc0af8a2906c6)))) (q (q (q (w 0x58c67f880d01fe 0x34e017869b01a6 0x297a07fcbd911a1 0x34a0afc7870f0a) (w 0x77c13940d38b1e 0x122c24c83430d8a 0x1db434185f31222 0xa140bf85950ed2)) (q (w 0x1a6c67f80410f5a 0x136c5134171805e 0x5fe2e083ab0202 0xeac08086c9144d) (w 0x1c640c4829c837b 0x1a6c0b88cff02c6 0x39a0b8c595005e 0x5fc0de8ac51832))) (q (q (w 0x1e242e081010a62 0x3402073c6010abe 0x1a6c23581550efa 0x34c3d48805136e) (w 0x15fc51387ff146e 0x77e0178171101a 0x36ca0f0c15d0539 0x104c0758e651282)) (q (w 0x7840b18ab5198e 0xd8c3c141e18c02 0x23740b18c630982 0x4d40a7817f1c5a) (w 0x20144db85310b82 0x289c3ff8a3701a6 0x5fe0178171101a 0x1ee40bf824703c1))))) (q (q (q (q (w 0x1e143d68a2503be 0x1ffc51b80411456 0x289c3d480d30c02 0xbc0b8880d0afe) (w 0x5c440687d50b12 0x38b452d417f805e 0x210c3a4874f0f0e 0x27d20efc5c90422)) (q (w 0x5541d789130732 0x1804612897f029e 0x5fc069813503be 0x1ffc2c487f90f82) (w 0x25fa0efc02f02e2 0x7863008835075e 0x78442187490de1 0x77c1238ab50826))) (q (q (w 0x34c3d682110b92 0x16243fc87c102fe 0x77e01781710ffe 0x7ee4ce81231a91) (w 0x3ac7a282171bc6 0x331c68081e10826 0x20340698247156a 0x1eb40ef836302fe)) (q (w 0x15fc3fc815f0b2a 0x162401781710ffe 0x48c4cf41e18082 0x3ac06d84db1226) (w 0x3782123c5c1026a 0x23b44e88c251786 0x1f844cf428b927a 0x2ee41458c49018a)))) (q (q (q (w 0x17041b183870796 0x30945e18e328517 0x3ac12381550792 0x91e1b185c10516) (w 0xe6c68f81fb0321 0x5aa0c8c99d06c6 0x21140008043021a 0x158c27388770906)) (q (w 0x251c4258bc508d2 0xe547328021034a 0x2b4c70f81910826 0x297c30087a9042e) (w 0x296c39e8a631472 0x57c0f08135048e 0x16543fc87c103be 0x199c1b6857f0b12))) (q (q (w 0x1ffc069869b0082 0x860bf802f02e2 0x1594021c04909b9 0x1ea429884350a9a) (w 0x25fa022c5c1008a 0x1804022410d96fe 0x24e45658b310692 0x17041d587d71266)) (q (w 0x1f040af83dd0d82 0x34c020857f0ff2 0x5fc01781710ffe 0x1ee42c4802102c6) (w 0x1e1c6d9402182e2 0xe2a017c0070032 0x2202020c367022e 0x1b443c288f7159a))))))) (q (q (q (q (q (q (w 0x34e25484be808b 0xc2a06fc0df14b9 0x39cc0b141719006 0x6463e0833c82ff) (w 0x6962e780fb1875 0x11820efc3e30ae5 0xf8c4cf41e18022 0x543634247944e)) (q (w 0x540f0428b802e 0x17ec2dc8d7e83c3 0xb262bf87f8853b 0x1624172c57f14b5) (w 0xb262c482c88617 0x37aa18ec5c9133d 0x2b846c143498696 0xa8a1ffc5770733))) (q (q (w 0xa8e392872b098a 0x2464499850f0fd9 0x1bec368868b099a 0x10063e0863b0f4e) (w 0x171430f87230cf1 0x1e9c2bb82cb0802 0x1b443e0868b0c76 0x14c440f845e8803)) (q (w 0x1002207c7c10b82 0x17042a444018df6 0xb8c13344458a62 0xaee15d8e0a84cf) (w 0x15da1fec3fd02c5 0xfec1c2448397e2 0x1a2c4fc448b84ca 0x10045708bfc8933)))) (q (q (q (w 0x1d6458c44018f0a 0x12ae38f81628953 0x2d6a25fcc5502c5 0xa3c1ba44dd90fa) (w 0xdd63da848d0866 0x58a219c6f9182d 0x46c0b14127824e 0x139e67681628237)) (q (w 0x58a0c8c7a70321 0x16dc5ed436786ce 0x2b845b344fb8f86 0x13040b145438aee) (w 0x151e3b38cba8983 0x3032201c8070805 0x15263c388cd127e 0x173c2a4885f0359))) (q (q (w 0x101e20381628ac7 0x58a12bc25702c5 0xe240b14385870a 0x15a655981628713) (w 0x58a2d5cab502c5 0xfbc0b14387870e 0xfee1fd816287df 0x58a090c12102c5)) (q (w 0xe0c0b1438b8716 0x16de55b81628707 0x58a091c12302c5 0x4440b141138226) (w 0x45e08b81628223 0x58a08fc11f02c5 0x1e5c0b141298252 0x17663d181628bab))))) (q (q (q (q (w 0x58a2f9c7a102c5 0xd8c0b1425d84ba 0xdf61be816286c7 0x58a1bfc37f02c5) (w 0xfd40b1436586ca 0x97e12f816287eb 0x58a132c26502c5 0xdb4135426984d2)) (q (w 0x9ce1b6827284d7 0x58a1c0c38102c5 0x10240b1440b8816 0x184e57581628813) (w 0x58a30fcc2d02c5 0x2fac0b146378f9e 0x18f660081628c73 0x58a326cc4902c5))) (q (q (w 0x33fc0b1464f97c6 0x19b667381628caf 0x58a339cc5702c5 0x331c0b1467997a6) (w 0x1a1666681628cfb 0x58a348cd1702c5 0x32340b146939a26 0x1a6e67b81628d2b)) (q (w 0x58a350ccf902c5 0x5440b146a39ab2 0x1b065da816282a3 0x58a362ca4b02c5) (w 0x36740b146c793e2 0x1bde6d681628d93 0x58a37ecd9502c5 0x2ddc0b147039b2e)))) (q (q (q (w 0x1c566ab81628e1f 0x58a38bcc9302c5 0xc5c0b1471f9bde 0xe6e1cd8162862f) (w 0x58a390c9d302c5 0x33840b147239a82 0x1cae4e681628e4b 0x58a397c9e702c5)) (q (w 0x3a940b147319056 0x1d3657281628e93 0x58a24ac49502c5 0x37c40b147678f36) (w 0x1e0e60281628edb 0x58a3cbcf2502c5 0x2a5c0b142b7856e 0x1e8670b81628f37))) (q (q (w 0x3c223d1cf7702c5 0x34840b147ad86da 0x7960f281628f73 0x58a3e1cac902c5) (w 0x3d140b147cf9bca 0x3b607681628fb7 0x58a15ec2bd02c5 0x37040b147dd9e66)) (q (w 0x1fb66d781628fd7 0x58a3f9c88b02c5 0x2d7c0b145df8bbe 0x127624e81628ff7) (w 0x58a0dac1b502c5 0xd540b147ff97f6 0x1ca6394816286ab 0x58a023c36d008d)))))) (q (q (q (q (q (w 0xf940b140398072 0x1286250816287cb 0x58a16ac2d502c5 0x14fc0b143cd879a) (w 0x19a633481628a7f 0x90a095c36d0255 0x390c0b1424386da 0x208e44d8162903f)) (q (w 0x58a1b6c36d18e1 0xf1c0b144238846 0x20ae4248162878f 0x58a30bc61702c5) (w 0xf0c0b145518aa2 0xfe01f81628787 0x58a417cb4902c5 0x50c0b1471b8e36))) (q (q (w 0x1dae3b581628287 0x58a214c42902c5 0x1040b1473f8e7e 0x98e13181628083) (w 0x58a18dc31b02c5 0x1540b141fb83f6 0x65e0cb816280ab 0x58a0bbc17702c5)) (q (w 0x5c40b1418f831e 0x58e245816282e3 0x122e534802114c1 0x120631d86fb0901) (w 0x20d60aa814f1225 0x21062ee85ef0515 0x2116245800714e1 0x167c5ad84670089)))) (q (q (q (w 0x1163688acd0e5a 0x8cc183830f019d 0x9c31142338c9a 0x167e3508660804f) (w 0x178628485110bc1 0x19863a787591085 0x4d47d3822d1391 0x3c52116cadf1596)) (q (w 0x153c51946a18f82 0x6600380188e5b 0x212616683690741 0x21863b287750711) (w 0x218e3c383e91a21 0x1c3c4d681f9031d 0x5741b185f30f86 0x8e611c87ea831f))) (q (q (w 0x35d23f5c1f91b51 0x21c616189691a9a 0x11bc37286a90cb5 0x1b96018809c88df) (w 0x21de358825f0cbd 0x10021ccc3990aa9 0xd9c1c3487d8b82 0x16fc095842e9103)) (q (w 0x3aa4354858b1ea2 0x1f82217c34d08e2 0x36dc4e448878416 0x5ac1d78139146a) (w 0x19c31688f110a2 0x280c53c820b131a 0x26b44c68a8712d2 0x14f429d81e09117))))) (q (q (q (q (w 0x13c02683a683c3 0x15c02c43a7894e 0x1b9c132865e80af 0x2c642198ad080b3) (w 0x15c1d344338f82 0x3cdc6128ab880af 0x13f439f43a78826 0x161402b8f51102a)) (q (w 0x11c461187d100b2 0x1aa45d0877d0b12 0x3e9c5f989c880af 0x6cc49e873111da) (w 0x45c1e58ef50fb2 0x12ac3e88b7b0082 0x3e9c34340418ef6 0x108c2d587490cd2))) (q (q (w 0x1df408b83888367 0x14ec3348b7a8a77 0x2e842c4879f00ae 0x1f2c04f40578d52) (w 0x3ac3a4409f8636 0x4d42d5431b82d6 0x2b7c73284130636 0x18ac47888e510a2)) (q (w 0x2c1c03382150c02 0x2bf2033c70d1406 0x27c03381b30082 0x145c251873712d2) (w 0x1b3c02b85090a52 0x308c5d0865f0ef6 0x2a1c2c5879f0a8a 0x15d42c48a790b0a)))) (q (q (q (w 0x10623886a900b2 0x1c3c03083cb1c75 0x3bd42d48731026a 0x1e7c2558b7b022e) (w 0x3a54020826908e2 0x147428b81e11b8e 0x85431588e51596 0x2c1c284852912d2)) (q (w 0x161454386010a8a 0x16241e1857514f2 0x1e0c14488a680af 0xe9c02b8bc106c6) (w 0x180431588e515be 0x3a5423886a900b2 0x14242ba8a790786 0x25a42c28a87042a))) (q (q (w 0x10412f8a030a52 0x1dc42a28b070b12 0x26b42e4888a80af 0x2a1c07581270702) (w 0x1f641e5870e80c3 0x16cc31688e7159a 0x1cdc39980611bee 0x85402b865b0d9e)) (q (w 0x147428b896903c2 0x162c3cf85090a52 0x16145438545160e 0x11c435485750b12) (w 0x2c1a02bc04104be 0x97c5018545075e 0x19c2030c5890082 0xf2c1ce84a71046))))))))) (q (q (q (q (q (q (q (q (w 0x20b43ec813508f6 0x239c3a78acd1c5a 0x1f0430085f715a2 0x108c4d685c90416) (w 0x1b3c0308a350bd6 0x1aa4238879f0cb6 0x16145438545160e 0xf0c74a804104d2)) (q (w 0x15c2c4857514f2 0x9fc19d874080c3 0xd8c1e184230f06 0x1843b886531782) (w 0x1aa42a28b0700ae 0x1624020825f1406 0x37dc1c087ee8083 0x50433c40578f3e))) (q (q (w 0x61428b83870fca 0x1df43bd80570ab2 0x1b8c613865b0eee 0x11c43cf8041155e) (w 0x2b52020c5890d52 0x87456a405782da 0x1b8c0c2851700ae 0x1042c48545160e)) (q (w 0x29e44438a8680af 0xf2c55787890b66 0xcec388874080c3 0x85c3f04067997a) (w 0x19c0a0cafd013f 0x17742f78dc71416 0x1aa43298061135a 0x16145438545160e)))) (q (q (q (w 0x1e242d9857514f2 0x1042c48057155e 0x50458340618796 0x19e1e58aaf0f12) (w 0x7fc4b48d691391 0x32f419d87e1042a 0x6ec0df8dc71416 0x5b61e585b30bba)) (q (w 0x5b60b688871359 0x1e7c030846f00ce 0x16145438545160e 0x1e242d9857514f2) (w 0x1042c48057155e 0x5b454340618796 0x5041e58aaf0b66 0x2c1c1e5806106ae))) (q (q (w 0x29e42c28a870a8a 0x2abc3c485b30aea 0x186020858900ae 0x19e3c483dd013d) (w 0x25a44e4835107f1 0x2b440f8821503fe 0x19c51a87c10c02 0x11c432f86cf0dce)) (q (w 0x2a1c2a28b070d52 0x16cc2ba8a790b0a 0x162402b8aaf0f12 0x9aa030c0610082) (w 0x272412483511a4a 0x7c410a81ff12d2 0xa1a033ca0b1b8e 0x1e240338433069a))))) (q (q (q (q (w 0x18043e085cd135a 0x3344b440679b8e 0x10cc28281f1042a 0x19c16e81d905ce) (w 0x17742f78dc71416 0x1f0430085cd135a 0x162c3c485b30f52 0x2a1c2a28b070d52)) (q (w 0x1042ba8a790b0a 0x1842c48057155e 0x16242a28b0715aa 0x2b5458340578082) (w 0x1042c480618a8a 0xa944038c9080cf 0x3362e487e0813f 0xa4c5bd8d0f1df5))) (q (q (w 0x26b40b6c77f0283 0xd343e086010b9a 0x2a1c2a28b0704c2 0x1042ba8a790b0a) (w 0x15c033809f155e 0x16243cf84710d52 0x1042c4858b050e 0x1042c58286813f)) (q (w 0x1dfc57341858b12 0x3d44217839f0b7e 0x1df461180410b12 0x1b9c02b8ba11dea) (w 0x1aa4238809f0cbe 0x1060338185069a 0x85c02bc585150d 0x19e2c5898d146a)))) (q (q (q (w 0x27e5658adf10b9 0x634579815503cd 0x147c036828b10e2 0x19c0f880410152) (w 0x7fc4e4821512d2 0x263402b820b135a 0xbac04041858b16 0x55439d40818cfe)) (q (w 0x2a40c285191a16 0x7c40208aab0102 0x272410a896900ce 0x15c10589ad03fe) (w 0x17aa040c58b131a 0x2c0c33181c106da 0x2bcc37a83f10316 0x342c1a28d050696))) (q (q (w 0x15642f785f10a32 0x11c43cf80811082 0x25a403381f10082 0x26b40ff89c9042a) (w 0x162c4c680570416 0x272410589ad06a6 0x162c4c6805703fe 0x20614385ea80cf)) (q (w 0x38ea0c2c58b010a 0x5ac2ef837906ee 0x23c431f88511d2a 0x42c5e786030272) (w 0x2242ba84a514f2 0x1e7c0078013022a 0x19c2c5898d08e2 0x2abc2d9896900ba)))))) (q (q (q (q (q (w 0x2a1c0208aab0be2 0xddc1c3400f8bca 0x19543a78e3b0796 0x180c3be863f1d2a) (w 0x1ac4040410b8272 0x21440b5810b179e 0x29e409c8e7d11e2 0x2634238879f0aea)) (q (w 0x2abc2d980670b16 0x179454380410be2 0x4945dd8d0e8103 0x2040c6c1270217) (w 0x12bc02e858b001e 0x3c3bf818c801f 0x2e820d9c58b030a 0x2b6425286ad0dca))) (q (q (w 0x3c3bf81b31dea 0x12bc0c284710f3e 0x42a007c9c90972 0x1804746410b822a) (w 0x2a1c37c84130a22 0x2aac2c2850703de 0x2a6c34787128367 0x144421383750377)) (q (w 0x17e430a8501150e 0x134687832d0366 0x4c00680b30912 0xcb40dd40b39556) (w 0x1fc0158a0302ca 0x104555851100ce 0x5941a98b7a82cb 0x15d453c89690c02)))) (q (q (q (w 0x1040598585150e 0x3c0c2896900ce 0x3e251857514f2 0x72c039824307f9) (w 0x196c01584e316f6 0x3bd425281e11742 0x1dfc238879f1bee 0x634020800f1082)) (q (w 0x10400788410efe 0x3a141c3400f8b16 0x104238879f10ee 0x17bc2f880b38386) (w 0x162c4c6877f06ce 0x5960308127146a 0x17c45e7877d0165 0x104238879f0bde))) (q (q (w 0x49c51a858b131a 0x343a059c4a500c2 0x2cc77a8355075e 0x263423884a502ca) (w 0x1840938a350b16 0x1dfc2f7808080c3 0xa1c039807f16f6 0x17ac4e4805d0b16)) (q (w 0x42c030800f043e 0x3e2c580610bd6 0x335c33f85b30b69 0x22c678807300fe) (w 0x104555858b131a 0xce4056802c80c3 0xb61138623004e 0x28d4040c4230739))))) (q (q (q (q (w 0xebc5dd804d009e 0x162c4c68d0f16f6 0x1fc14386688167 0xe94030410b8b16) (w 0x19c09a812b02d6 0x42c2c28a8700ba 0x3c4d680f9094a 0x1862c5898d075a)) (q (w 0x109c14f800907ed 0xe9473d412b95e2 0x272409c860302d6 0xeb467880610256) (w 0x263456a80f9050e 0x26b402e80670b16 0x2a1c2ba8a79001e 0x1860208aab0b0a))) (q (q (w 0x272409c86031c21 0x1bf40168e95155e 0x16cc1d78a350786 0x1b146fb8a030112) (w 0x18441181170796 0x42c05980130a7a 0x12942518a79150e 0x263400785750b0a)) (q (w 0x3842007c0670b16 0x1bf41e58aaf0b92 0x180c09c8363070e 0x5bc2348828805b) (w 0x5ac1e7829700ca 0x1bec04f884b11ca 0x3ac08b8b7b007a 0x3a5409c8603005a)))) (q (q (q (w 0x17ac4d68aa314a6 0x1bda016ca9b0d1e 0xc6414d40618a06 0x1ae43818c670496) (w 0x25a45578065044e 0x39ec2fb83cf1052 0x21b4472843908d2 0x9d430083730c4a)) (q (w 0xb44e48fa70102 0x294c3cf8be7150e 0x15442f589ad1546 0x280c54d868f06c6) (w 0x18453c83c31d2a 0x2aac1b184230aa2 0x19c2c5898d0082 0x1432016c00f0f9e))) (q (q (w 0x19654d863f0d2e 0x30cc611825f0385 0x4c006849706c6 0x26340168a3508e2) (w 0x125c1e340898b16 0x1db424a8ef50a7a 0x22602084710112 0xb451a86b10385)) (q (w 0x2f42059c58b131a 0x11c443b83e509aa 0x146c501410b8082 0x11c405984a70216) (w 0xb4007858b131a 0x162c09e40898112 0xb4085ca350167 0xf9426f8bd0805b))))))) (q (q (q (q (q (q (w 0xb450186b110ee 0x3c02084710112 0x180437d8ecc805b 0x15d453c40898f4e) (w 0x16cc03280890257 0x10455584710f3e 0x196557805700ce 0x1e243e0860115a1)) (q (w 0x11dc1434165955e 0x26b43bf867f024a 0x1b3c24681650b92 0x1a5c5e7865b0066) (w 0x19c238879f0c7e 0xb45578041001e 0x15c032857514f2 0xa1c01640338b16))) (q (q (w 0x124c1ef41258b16 0x1045e884af09aa 0x3e9c00441658d62 0x1b0c0b28b2b17da) (w 0x11c43cf8ad5084e 0xb4007858b131a 0x2609280330aea 0x171436b8c3d0ca9)) (q (w 0x399c41b8068824b 0x21444728c4102d6 0x38b446c8acb0b8a 0x1429c80ef08d2) (w 0x4e470f86030006 0x3bdc5678124800b 0x22dc47240ef8c06 0x2a6c0208aab155e)))) (q (q (q (w 0x244e486030066 0x4962ba8a7900ae 0x25a44d6834b02d9 0x6c0928e670bee) (w 0x180c0208aab155e 0x29e402b80091392 0x1ac456a80650aea 0x162c4c6802d050e)) (q (w 0x2fb43bf867e824b 0xf42e48165135a 0x3c0d1888500be 0xeb400282870c06) (w 0xb43c480ef1882 0x2a6c4d48aa314a6 0x244e481391c3e 0x15c0208aab155e))) (q (q (w 0xcc74a858b131a 0x19c032857514f2 0xd2c0a04005824a 0x19dc56a851112d2) (w 0x1d6458d40098036 0x18ac4728acb0aca 0x2423d83df0a12 0x2aac02b800f00ce)) (q (w 0x11c74a8a9b0082 0x1dfc2c5898d005a 0x2635880050be2 0x3e2c36188190499) (w 0x2409a81391392 0x18742c5898d0082 0x17c43bf8b7b00ae 0xb4143801b000a))))) (q (q (q (q (w 0x1ff451a40098b16 0x8a019c3cb07b6 0x96c166402387e6 0x2d0c21f82b304fa) (w 0x189c42d81aa807b 0x1d6c3a5837a80cb 0x2b7c0d38c95003e 0x23c4472883310be)) (q (w 0x32c14180b8803f 0x126c1ef80b98562 0x18ac4b485090696 0x1fbc177801f1cf6) (w 0x6c3cf80650b66 0x5f421082c701fa 0x8c01e87cd08e6 0x244d682870d62))) (q (q (w 0x19c02b80471536 0x3c00280411556 0x162c4c6802d15aa 0xf7c17780b8803f) (w 0x14243f780330696 0x39ec31585b312d2 0xb4033879f0c4e 0x2aac02b858b131a)) (q (w 0xb1c01189ad0082 0x3c358803d0f9a 0x65433f4033800a 0x1961b484211ed2) (w 0xc0403180a70441 0x7540eb89a902d6 0x219403289c90272 0x7c01988f110a2)))) (q (q (q (w 0xf43e6847302fa 0xa1c3588ad50046 0x19c5518009135a 0x3f4000801b001e) (w 0x2a6c0208aab00ae 0x2634002802d008e 0x4ac02b86010b16 0x180437d885c8003)) (q (w 0x502004cacb15be 0x25a4052834b04c2 0x1bec04f88e51cf6 0x1f3423980e10c02) (w 0xa1c3588023007a 0x2aac02b800f15aa 0x29e40238a9b0082 0x2634002802d0aea))) (q (q (w 0xb200fc1350b16 0xce2c5898d15aa 0x11cc3b980dd1bed 0x96c3dd81410f9a) (w 0xd2c011803d0b7e 0xa1c35880a50c6a 0x189c73d85b312d2 0xb400780670c02)) (q (w 0x29e42c5898d000a 0x10455580570aea 0x8e01988e5003e 0x7bc14580b50231) (w 0x104c3768253043e 0x19644f989c90f7e 0x180437d8ef1192a 0x2aac3cf85f1080a)))))) (q (q (q (q (q (w 0x6a201ecadf1596 0x310439385c709a6 0x3634558885f123a 0x1d641de88f111d6) (w 0x32541e783b91a8e 0x215430086fb071e 0x209c0058885112e 0x4ec09b8139096a)) (q (w 0x242188aa314a6 0x19c01e89ad01f2 0x10455580570002 0xb40238e951536) (w 0x29e42c5898d000a 0x2b7c565801f0aea 0x26340168ad50046 0x126c296400b8b16))) (q (q (w 0x1a3c2538a0309ee 0xbcc3e2884f0d12 0x104c2b0841f08f6 0x19643ab87590f92) (w 0x4cc37d8ef1192a 0x2aac53c861d0966 0x2b7c5c98acb0bf2 0x221444a80330862)) (q (w 0x11c4565843908d2 0x15c000800f14a6 0x11c74a8a9b0082 0x162c4c68005005a) (w 0x2c2fc857514f2 0x1ac41a584fe8003 0x11c456a8287044e 0x140168047001e)))) (q (q (q (w 0x18ac2848e7b12d2 0x162c4c6800111ca 0x19c0208aab14f2 0x15d400581330bf2) (w 0x2b5a000c0570c3a 0x12c193400b8c0e 0x7e0ef8018801f 0x112011cc2b0715)) (q (w 0xc84194802d87a2 0x26cc30c4033928a 0x1162af8b7e807b 0x2dea02bce21038d) (w 0x1d9432687fb097e 0x3da41b185ab1f16 0x20bc2d3864c80cb 0x1947d381230b6e))) (q (q (w 0x1dc0358b7a80cb 0xc6419580c70116 0x1ae41d839e80cf 0x22a04fc27505a1) (w 0x1e744d740a58fba 0x277c24540a789ae 0x18b205ac6670042 0x2cf205cc511041e)) (q (w 0x2de10d81eb016e 0x32e4ae800712bd 0xb740da81b71905 0x1bf4381803504de) (w 0x5c440186b90042 0x108c401887a806b 0xd8c01087b10d72 0x3be1ae808a81bb))))) (q (q (q (q (w 0xdc513411986b2 0x37208cc7190232 0x3765bf897f1292 0x3742c489490069) (w 0x37d201acb7f12fe 0x2dfc36540dd8952 0xb4c01ac035144e 0x139c2608834824b)) (q (w 0x4ae2098419137a 0x139c33f814f0d0d 0x22b424041338736 0xbf4279827b10d2) (w 0x178c1d1813503b6 0x251c13a804b10ca 0x38dc03d82d1129a 0x4cc79b89bd184a))) (q (q (w 0x1c3c53782570d16 0x1f741b186370982 0x29dc3d382930f62 0x25fc10b802114e2) (w 0x2004536812b16fe 0x289c3c88119006a 0x31a025c1251006 0x257c02680cf0142)) (q (w 0x68418986d302b6 0x309411f80e50826 0x1a4441a8781073e 0xdf432087b104fa) (w 0x85c0108a7104be 0x29b45bf897f144e 0x1a1a03dc25d0796 0x1a440358f37009a)))) (q (q (q (w 0xdfc3d8827d0266 0x284014806a8143 0x193c1bf87b104fa 0x102433c840b00f6) (w 0x200c400804b0fbe 0x29dc5bf8791024a 0x289a025c0350232 0x1e44098406b8756)) (q (w 0x25fc025806b006a 0xacc045403596fe 0x1ae1fe83828097 0xe1a030c42300c1) (w 0x22a03dc7690efa 0xcec22940a184be 0x46c03540e59022 0x4441b3838880d7))) (q (q (w 0x4961fd82628233 0x114c227836516f1 0x1ae117806b0f86 0x1e52088c1111101) (w 0x111400c412b8dfa 0x13c418184dc8263 0x239c16c841b03a6 0x16b43f08ad31392)) (q (w 0x3b0c3788b191c5a 0x2a8c0f882251bc2 0x14c43c385c114a6 0x4de30087c10f52) (w 0xaec25982a103dd 0xff45bf855f004e 0x204c31180ad07de 0x9e35c82250d2a)))))))) (q (q (q (q (q (q (w 0x2bfc09dc7870fc1 0x17241e58b7f041e 0x1ae455783fd135a 0x9c29488128283) (w 0x2bcc0a089690d2a 0x89430e86b907f6 0x5061508edc804f 0x504075802f16a1)) (q (w 0x104c3fb89451646 0x35e422587c1024a 0x8944038351155e 0x49618b8b7f0c02) (w 0x494409858b10f1 0x1ea42af861d062e 0x142a092c02716fe 0x8946334141828e))) (q (q (w 0x35e20a3c3831886 0xe0c12b8143069a 0x1ce439a865a8287 0x19fc22e8d79089e) (w 0x5042f982650852 0x50c03d8225028e 0x310c63341418706 0x8940a081110be6)) (q (w 0x5ea088c1430706 0x894088866d0292 0x297430189ba8223 0x18040fc85928283) (w 0x27244d68a691522 0x1ca42f98a871556 0x2dfc1b1870f02fe 0xd2404e41438256)))) (q (q (q (w 0x7040188cc909c2 0x1c0439182c30e5e 0x1ae117838300d6 0x50c03585951025) (w 0x1ae08885910dfa 0x2a4204ec5d90f45 0x4de5438a69026e 0x12443a81051109)) (q (w 0xb6418183b5111e 0x20b471680d50d7e 0x15e47618ecf0276 0x1262e085311a9e) (w 0x3b742948d6f1445 0x80c4d6896906a2 0x29a4612804903f2 0x17cc54389c9026e))) (q (q (w 0x10c41b1870f0e52 0x1ea42af815d12f2 0x1ac2ca811116fe 0x12603582390256) (w 0x26fc4d081f512c1 0x9c543406b9036 0x4160008a90804f 0x29f414a80371509)) (q (w 0x1844045892b056e 0xe6c4df81e5028a 0x2a1c45787b109ce 0x3d440e28a7f0f56) (w 0x1e541fd8b7f0c46 0xde1b180490d72 0x5cc063806b0fc1 0x229c64d8cc9061e))))) (q (q (q (q (w 0x1ec432784e70d8e 0x135c1e585d5115e 0x7141fd8f5107fa 0x1e543c383630c46) (w 0xdc5bf80490d72 0x27240fc87e080d7 0x1e1c1e5817b0292 0x26b45bf86b90f2a)) (q (w 0x1f409b804907fa 0xdc26b8b7f00d6 0x1241fe86b90f2a 0x1d942ea8a0680d7) (w 0x1241fd806b103e 0x9c4e4406b86c6 0x1e5401b84d7031e 0x9e02483fd0d72))) (q (q (w 0x139c1cd81770b61 0x1e1c03582b7004e 0xfec7a886b90f2a 0x20bc51140278092) (w 0x161c31a87650f62 0x574311873d004e 0x34c42c583630092 0x25a409289c8804f)) (q (w 0x1e542bc820f03f2 0x2a1c43c89ad16a2 0x46c0758b7f0abe 0x16442ca80270242) (w 0xde037808a804f 0x3752024c2af0115 0x82c5ee406b8f0e 0x84538406f8b92)))) (q (q (q (w 0x26fc0fe898080fb 0x8144c840c79786 0x66c4c041118422 0xf8c5db4125818a) (w 0x19ca09bc5310257 0x13c79b83a30eca 0x297209dc3630bae 0x15042c68d350a62)) (q (w 0x8144d08a870f42 0x27220a1c59103ee 0x52409a81430b2a 0x3b44439414396fe) (w 0x258410689a0828f 0x218434887f30a4a 0x47c0bd80750056 0x1d60a1859103e2))) (q (q (w 0x1dac09d87e71255 0x1e8a08fc11b02f6 0x2a1c0adc5d50f62 0x5b62c8814302cb) (w 0x37c53681370f29 0x160c543416f94ba 0x5b4075812102de 0x7c44df811f1342)) (q (w 0x1d40a185910862 0x46c2ca89ac823f 0x8444d6416d8422 0x50c08f816d02b6) (w 0x4ec3f3893082df 0x1dac0b78edd028e 0x47c10c816d02f6 0x50c2c8843103e2)))))) (q (q (q (q (w 0x46c0b2407580ea 0x1d40fb82051342 0xa0203ac5910286 0x79c00a81b10a42) (w 0x78c1cb804f015e 0x47e05487730ede 0x25433681070381 0x4ee0278280820f)) (q (w 0x50e4a7821712c1 0x51e10982191301 0x24ac31b8b7903d9 0x48c089864d012e) (w 0xe8c3488f370856 0x2a1c3d884e702b6 0x310c31b416586c6 0x1c8404b864503da))) (q (q (w 0x3cdc09187db0c9a 0x139c0ad83a30d22 0x59410b898d0f62 0x31c0ce81f106c6) (w 0x59603a81470286 0x19340158e63073d 0xe1c1c480951e6e 0x17543d8816d8ce6)) (q (w 0xd8c4c687db1252 0x48c0b6416f833a 0x2a1c7c185d50f62 0x5540a7816f042e) (w 0x31c0a3814302ca 0x31e03a81f106c6 0x59605685271c15 0xc1c0b2858f1f4d)))) (q (q (q (w 0x25436380c882db 0xe4403281230d26 0x1dbc3d881e31f4e 0x5b41cf8cad051a) (w 0x2561b1842d015a 0x3c42064c123020d 0xa9c3c086331c26 0x118c01085d50f62)) (q (w 0x19fc23084b1096e 0x19340648fa7097a 0x5540ab83630e2e 0x263204ac095029e) (w 0x2542c789c903fa 0x256063807503e2 0x1f6c494882f17cd 0x8044b78155029e))) (w 0x1d44c6894f0baa 0x32604a80c7033a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644874453),(2,138555109974229),(3,16979255381),(4,15237519568273341603862),(5,1720439935351611423),(7,32039153918680209994088487),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,8322211925),(14,1459212463857246217),(15,391859901187727385),(16,2040039),(17,6896623436806820511134950149881908),(19,12953264180),(22,38091780373336809698458905916082491790810849591340),(23,1531277205459083284),(25,4270762865479570434237802202949266403081297969),(26,139104932773974),(27,84121834545192),(28,9445872497402972569652),(29,1153027619224281241),(30,4501514517374651056198),(31,118208641286196),(32,16175112405),(33,3136266277243238670357),(34,1761433),(35,1139537709519003701),(36,1044926384022028328),(37,1044931881580167208),(42,1139543209829343284),(43,594282856124500891624589729946),(44,8892375604548789968948),(45,15237519568823500128294),(47,29319919527919614054105110),(48,8855468597905705697332),(50,9150440837408542138420),(51,5030433766649328198130347169816625),(53,37782510945685360351641631),(55,309521886338924833163572387865),(56,1044962122512343215),(58,84117002027041),(61,124807187431476),(62,136903559790678),(64,1031430428681224244),(68,37783101291041914176069664),(69,1376296),(74,5792957762407487668257),(78,1108002616389042228),(79,6161721484008510701630),(80,125905154768936),(81,1843241),(82,125906698272808),(83,1135023664799686749),(85,279807698175895012607363776544),(87,8301967182756440096913),(88,132506654990502),(89,136353736564777),(90,1040448072624906333),(91,470467693448185180483509993616),(92,12987016787981905403921),(93,74357793388417197140197542),(94,2251609936497299083896645445173292),(95,2535593389368158013299027756630036),(96,12618036868861838139414),(98,702645111263600673),(99,1008892632556273697),(100,5792957718426149986328),(101,1139528367697166352),(102,37783211944479258963083293),(105,4237311749177297981555786200275051154778791982),(107,2515281262251981731506388558430236),(108,1153027620096835756),(110,2393611568569050449391102418223124),(111,1139533865390080096),(113,4058720597063177322528),(114,8892344059559652221088),(115,42540184500293999265374862395813830681),(116,118207835963539),(118,604172774658065048909860995124),(119,139104932995112),(121,77380587606848379209236637),(122,12987471685079710531616),(127,12655029451596168396860),(129,136349710696585),(130,16644743268),(133,136353737605161),(134,14362001432),(136,711654509541597217),(137,86321663205428),(139,117107988783156),(140,1098968479300739124),(141,86321931657268),(143,41044478325540435222623791155497803911),(144,117108257234996),(145,86321663090740),(146,1008892088639037473),(147,117108525670452),(148,117107988668468),(149,4612068869480053448724),(151,75264044851091775717294132),(152,12544308441011423191108),(153,616566683009358485700018733108),(155,4612077878328575631380),(157,62870304553144697360580743),(158,136349642924073),(159,136352395419678),(160,8265096195010676318292),(161,8264825971334438985744),(163,1008889883777048593),(168,968361341596360756),(173,136899265200180),(175,125358553669749),(177,9003042538399747907636),(178,68008571395454743230947461),(179,1121514517668708511),(186,262470492258846274375257702404),(188,106390084249001693230407705),(191,1121499673254854708),(192,1117016417612955807),(196,16711688304),(200,4612149942521495560223),(201,9445746381770133438623),(203,1139543211641413684),(204,954848893111279751),(207,4612077876679308206105),(208,12819341489),(209,262474421489161483201370275844),(210,37783433354946641343520793),(222,4340911061939755059781826393841689),(226,127006546477231),(231,14094852772111974023247),(238,8191129075284660371601),(241,9224385467181551575197),(244,68010157743385838343037070),(249,2515281262251981731508037960089628),(253,7822090597270244720668),(276,131953408917636),(277,132506252222623),(278,15238127580613664497729),(281,557135888794662531743066685492),(283,15238051027663786270742),(285,127005137035414),(290,136904230830164),(291,7896071240446439505981),(295,1121519460839850071),(296,13577871053491706396720),(299,95119098552372),(302,92919806599220),(307,8560320682279919001733),(308,125905155432500),(310,500914421684384458613345004665379018375214),(312,35667628712194100322598944),(313,1026915284114505781),(315,1540295949854367766),(316,63477573991950504935607600905890488382),(317,1324083581899038726),(320,62870046294216368882516103),(330,37783285803521946684211241),(332,37783285686418458150166550),(334,35666890756857257301090326),(337,500914421643819640010615308132436888911916),(339,1121530463808921769),(347,125904350126132),(350,6936691930377273630772),(351,16712015912),(354,36876406926329292692013126),(356,16913473660),(357,1720442134777831503),(358,12483674284),(360,4169428086951623770150),(362,9445872508950931685428),(370,136903425441876),(374,309517049934625066598818816032),(378,108203214755541699464142895),(386,12987016787980898795549),(389,16710811732),(390,37783285817035493875367996),(392,106114013454471),(398,7895909093815544946774),(399,37783101264014818383667225),(402,80273342496881),(407,34156213156237184156049425),(414,4501537032073648807967),(425,117108659953811),(432,32038858743756181790359570),(433,1466420),(434,12550823988),(441,15237519568823500128343),(449,103365100077108),(450,1098981675118133300),(451,1098981675118002228),(452,1098976176620339252),(454,9335137996365948010660),(456,1117016417277452433),(457,9076798001593164652711),(460,4612194981816908103740),(461,136901949448244),(462,12752044182),(481,15504023604),(482,72845455256526777952116878),(484,127006345150599),(486,74961924171219900276662324),(487,8276094662233603991441753449431069),(489,1720437186975457367),(492,1720435537103675423),(506,103916399468596),(509,106115557072948),(510,106115556941876),(511,4612194981816908365884),(512,2535581006945672002919285763260482),(513,1139543211641413805),(515,103915459944500),(516,139100905906228),(519,37783101291041913840508953),(520,111225344864159682825822285),(529,125907034955828),(538,4612122915425703477313),(540,12618036868861837647879),(542,7727890247903576009709022910128169),(548,462804790350093481308189430282135533568004),(555,272378244514564324466885181462),(556,12618104421206980812825),(557,218259904036963),(559,4612194978517433884692),(564,12618104422856248205331),(565,127558852821127),(566,124825649627337670323806215),(572,1026937276964839556),(577,37783101291041914310328400),(578,9335178527112722612397),(579,4612194981816908103728),(581,14227914836),(584,1044962122311327879),(588,13134644792563942072388),(590,139102516387892),(592,9445872497402972512308),(597,527425932572828993108897931316),(598,15053020595190753755202),(600,112709740839044),(602,15089828501747556081668),(603,113809252466820),(605,132506252222621),(606,120406322233476),(607,1098981675117879348),(608,136901815214132),(609,37783433336941040001228877),(614,14020088513050473963612),(615,703177750449056501326776868884),(619,954848891298914397),(620,7564052382712339865754),(621,37782510945686461540909076),(626,1585329197751197713),(627,136901949571124),(629,12987070831176628543513),(630,3579060207452061687830),(631,2150170653798176453410861072367660),(634,1116971878934913049),(636,35666890761360858941751318),(637,37783211944483109334384672),(638,9445818460806795747517),(639,38552277361872608387087029389998825608),(641,131955824976004),(649,8892109854235006476424),(650,141304224686144),(653,136352327082009),(663,127005539745855),(671,604168542015505107841442095156),(672,138555176222816),(673,37783101291041914310008861),(675,1130533264211607716),(676,15938549880221713530900),(677,1531274456545656852),(679,16107708528),(681,287231408959917638049996210196),(682,1720443784716410942),(683,136353803935839),(689,37782068079683264107937804),(691,876630),(692,95118292983860),(693,8117414157133615939717),(694,62870636653085369849487502),(695,37782510954693660795731988),(696,14429765779),(697,4612077878328240087065),(699,1720443784716410974),(700,4612122915425703165972),(715,4612122919271846379549),(718,32040223973969267557703684),(719,73753035317174658703458356),(721,118210453455007),(722,126035018123768025208995866),(725,135252682129460),(727,37783433354946641343717405),(745,279807698323500492044639010848),(746,16712114228),(747,12751806599),(748,16443416628),(749,9039760383413524357277),(752,614071458125209349542170599505),(753,3449191),(755,102763306790158905553362969),(757,117110941655092),(758,4316975014095111045152),(761,16443547700),(762,32038895686787773401235486),(773,309519165997544756919495245870),(777,16442687540),(779,8449455543861774262324),(781,1720443784515035223),(783,134153036398644),(784,9335174030108284944436),(785,106115557081140),(791,2072801),(793,9335034403677772824780),(795,136901815468084),(796,9076897049995419746356),(798,139098758094900),(802,6383334645262242160775),(804,1153027620096696473),(806,103915527053364),(807,136900204724276),(811,140754200363060),(815,1062977070777794724),(816,4612122919273859915805),(818,8892109854234201129096),(825,1098976177224319028),(826,77380144848956314797605031),(828,139100905914420),(829,9445746381771072979101),(830,9076897068137361604660),(831,131951194325124),(834,9150684042233243549748),(835,7895918115861831000198),(840,135251675496500),(841,1031422181135917108),(845,124807187562548),(848,63473172392115171305366972980250640415),(849,1117010918040305694),(851,1153058410315260133),(860,139101174472756),(862,945894393228826604668931784774),(864,77380587620358628872519732),(868,134698496589876),(870,12986944728737794744349),(876,136904633532440),(879,2271899778577775274351287710793772),(880,15827743311141397766173),(884,1860055373164896318),(888,36876591366748432358686752),(889,1121476580557750356),(890,1135039063399170220),(891,118210251898932),(894,139101174136884),(895,118207298977924),(897,139101174267956),(898,117107787350148),(901,9482747966750479745108),(903,134153036267572),(906,118210453299252),(907,959364588843016244),(909,117108995465268),(910,7084207323526201778201),(911,959348643239198748),(912,125905692500020),(914,1031422181739896884),(916,959370086669557812),(917,689132665597231156),(918,16107044928),(920,959351393092788276),(926,14227767320),(929,136905372770497),(932,125905088446516),(934,135802303709236),(936,309520979644560129890420490272),(938,210013029646387),(943,1153027618217631889),(944,309519165776233357734404456468),(945,129359564235807841105625138),(947,1153060607123234868),(949,950365084558983220),(971,135802303840308),(973,1139548705977974836),(977,1108019658819272756),(978,9445746381770133455005),(982,8264825944947502260245),(985,1071984270166999255),(988,127006344921140),(989,1107991622883573910),(994,108203214755541699262930991),(1002,136902083084312),(1004,1711436585126035516),(1005,5608481308422950846488),(1008,37783211944482009554321440),(1011,7748348669620493910163),(1012,16710983704),(1013,1585320401322631197),(1014,73752740007113499922038812),(1016,12618009843414641926169),(1020,138552828133500),(1021,1098981673708707892),(1023,139098758209588),(1026,37783285731455555479003161),(1028,1585320401322631193),(1038,7121298993149788815517),(1040,105015240130715),(1041,117110606028852),(1042,262462633392378466706752110620),(1045,1080950232232017972),(1048,954846144130785364),(1049,3547445),(1050,963857741566214230),(1051,3252489),(1052,3350797),(1054,7895909108658213396501),(1055,7121298999746992775313),(1057,37783433390982036237852701),(1058,1139537163924963430),(1059,127008022872199),(1060,1107989973616132246),(1063,139101174472878),(1064,3547417),(1065,5192923329947888899567644306800796),(1067,1139528367697231896),(1068,3350811),(1071,3547421),(1073,14020088513048594522141),(1074,3547423),(1075,3252519),(1077,3350823),(1079,3547433),(1084,139104865665236),(1086,2535581006945672002919285360599106),(1089,3416373),(1092,105015374389413),(1094,3350841),(1096,11695713173775615361090),(1100,14093875487145013731375),(1103,136899801104408),(1104,1121502422034014358),(1105,3547457),(1106,3252549),(1107,1107991623152009382),(1108,9003056068993060470917),(1112,102763306875732796031778836),(1113,124826092304153396034289690),(1114,126035018231867610875183154),(1119,277330608654923736974124138512),(1134,864771401797632064),(1136,114852565098911131977089069),(1137,1134987379439861884),(1142,3514721),(1148,3449189),(1154,614076597203564272095964356668),(1161,963850593599782998),(1162,12618126954048994861126),(1165,2393604140929220610521119093817382),(1166,3481969),(1170,124826092412252981700476978),(1172,684627416702812184),(1173,1008886589873487968),(1212,548888),(1213,37783101318059662709923844),(1256,127005539819679),(1258,864775251229179968),(1261,1585320401323090000),(1271,17181909221),(1285,136354073264332),(1297,136349710737540),(1313,292188911514711338583723286548),(1318,1116971880009179217),(1350,16644841496),(1364,1107991623152009366),(1368,12618036870511105556559),(1373,12618104422856248696854),(1374,6383316631413488566420),(1379,2353039321721917269672125079879748),(1381,3383639),(1382,3416445),(1384,309521886338974382107604516896),(1385,37783433323428041827393568),(1386,136352327180313),(1390,1540282755446104086),(1391,3383679),(1401,106115691282591),(1402,108203214782563847118823494),(1405,136902083248192),(1408,1253460),(1411,688152),(1412,16644251744),(1418,1116981224716894238),(1420,36876591425296876916408352),(1421,36876406926330942429200416),(1425,3416405),(1431,1720443785052012638),(1432,3449173),(1433,3514709),(1434,1720443785052012606),(1450,1153060608666992819),(1451,16980549716),(1452,1035925232349929606),(1453,262470492037476332793191841836),(1454,16980549684),(1458,135251876823103),(1459,1711436584387518493),(1463,135252682129555),(1464,1080947480969355317),(1469,136349240836228),(1471,1253462),(1477,37783212016545651845988432),(1478,9297843613625530097688),(1481,3383655),(1485,1540278906819698713),(1487,309520677302483314084187455536),(1492,703187724824897537175839735820),(1500,1711436585662906428),(1501,136349642825769),(1506,3449175),(1507,3137879),(1510,14020592917858611003484),(1514,12544308438262644121620),(1515,15200680120022244499481),(1517,309521886338924840862301519904),(1518,309521886338924839761984585760),(1523,1843368),(1530,1153027619291390109),(1532,3514711),(1534,1711436585461653596),(1540,9445818463007429894320),(1545,35062427851553545898213396),(1547,8892402627796626964589),(1550,633901471333153050184327233708),(1551,67101803230256677629698198),(1554,117658348167263),(1561,1107994921686679684),(1565,37783433354950489835978772),(1568,14610298737421724516418),(1569,1026918033095172228),(1573,14020088509750529646652),(1581,1139547611433074881),(1582,1878051627853185044),(1585,864776896871931929),(1586,563003283292282909),(1587,869298093987987615),(1588,1540284404713824326),(1596,1157563657733275761),(1601,1153027619291398301),(1602,14093875484396838723671),(1607,7822122132367738052740),(1610,1720442135448969310),(1614,16644841556),(1622,16443228326),(1623,136353871487108),(1625,1843286),(1630,106115557081245),(1636,125355601207437),(1640,33551491928950896100589612),(1643,12987016787981905371153),(1649,75564874335441879278280861),(1655,1080990368634101844),(1656,136348636086288),(1657,73753035317191151377784965),(1658,12581242475301330321500),(1664,127005539614855),(1665,279805581928377254618262143007),(1667,8301827554674377605256),(1669,74961075454362628134158481),(1671,1116972981131706408),(1674,135255970693295),(1676,107598678099293235598630948),(1679,127006345150639),(1683,132504104681649),(1686,999895335282401430),(1691,8855301943827497287845),(1692,139104395731104),(1699,123314603042287727034376258),(1703,37783285731459404239716384),(1709,1117018059497611305),(1710,12544308441011691626564),(1711,1585320401255530525),(1713,287231409033736142290602426388),(1725,35062427860559644097486873),(1726,968379483134885918),(1731,623996742056093833370596147360),(1733,14020088509750529458235),(1743,1062184593820167800035664404501),(1745,8892375587506359509128),(1752,4624914339080907636745215457599633),(1754,1153027620096835759),(1755,1153027620096835743),(1757,1711471770639171676),(1758,9335151509363249086651),(1759,136353871487006),(1763,136355616866513),(1766,1134993975838253151),(1768,104464746012807),(1770,37783211944482007742152735),(1772,14942340134597927993410),(1776,12987070831177568526368),(1780,77380587593332631719485585),(1786,287231409033736142291944603668),(1791,36876406926330942429298720),(1792,72845455265533977341075596),(1795,12544348966810663755801),(1804,309521886338974382107604000793),(1806,37783101313563761341874224),(1807,37783285731457754636484630),(1814,292183169190877664491052728342),(1818,1720437186975481918),(1821,20771581045703950444968154482511970326),(1832,140754200461544),(1838,12544222866020157857817),(1842,1720443783441211454),(1851,1080994217999245484),(1853,12987016787982039588881),(1862,4058720597062372016160),(1863,72845344589573134576918664),(1866,136354877857879),(1884,131957436039345),(1887,127006345150630),(1889,4612172460519766794272),(1895,37783285790007848797380640),(1915,1585320401457225760),(1921,136905304703000),(1947,12819202207),(1957,9445872482560639369390),(1960,12953575596),(1985,1008893737839919200),(1987,14093861976347406483503),(2003,136350113390724),(2009,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e109858f12d1 0x25606380950192 0x2f9a064c107018d 0x56c1d187db0506) (w 0x324083c98d0f62 0x31c0ce807506c6 0xd8c08340c9812a 0x254063819d00ea)) (q (w 0xa0c69b8d06820f 0x10c433f804f00a6 0x18dc089812303e2 0x332409d404f8c9a) (w 0xa9c3538291025e 0x18dc027852b1016 0x56c1d186910c9a 0xd8c01085d50f62))) (q (q (w 0x25406381f10862 0x264140404f8192 0x3cdc0ee85d70302 0x14e29580a9078a) (w 0x78c70080991415 0x1943b787730522 0x16ac3dc839d015e 0x2dea04cc0530a56)) (q (w 0x3cdc3268569057a 0x14c04c80af885a 0x1f9c0b28b7a80a7 0x1943b9829116b2) (w 0x2bc2d587b9073a 0x1d32032c0531056 0xe742eb811f0466 0x184c1c240998b56)))) (q (q (q (w 0x22c621868d173e 0x19142b68a9100ce 0x3cdc3268721012e 0xe4404c8413085a) (w 0x2a6c0f487a70df6 0x4c0068d010152 0x27240298aab00ca 0x32408381fd009e)) (q (w 0x7c41b180c7012a 0x26b4104898c801b 0x1d400681250b1e 0x4e2a387ee801b) (w 0x22a027c59516f5 0x1bfc31940538d6e 0x12c425b88e30e0a 0x1c7c0fd4065897a))) (q (q (w 0x1d60ab883480cf 0x6204ac1470285 0x1dd41c94099886a 0x2be0a787e68153) (w 0x62063c5e70031 0x9c3b540c98af2 0x47e2f98162820f 0x62092c5730031)) (q (w 0x1e9c14a412f9bc2 0x50e118875e8277 0x620a3c56f0031 0x1ea444c415b89b6) (w 0x596402801882c7 0x620b6c363114d 0x1e1c458416f863e 0x5ce2e487ea82e3))))) (q (q (q (q (w 0xf320bbc5f30b3d 0xf7429f417d8042 0x61635f86de8303 0x367a0bac45502e9) (w 0x1e240de418d8c02 0x6561768018831f 0x1af20cdc7a909f1 0x14c437041a78f4e)) (q (w 0x643e08863127a 0x6c635a808a8353 0x22a0d9c33f0115 0xd0c04541b58682) (w 0x6f612c808a8377 0x22a0dfc2570115 0xd2c04541c18666 0x71e1a6808a8387))) (q (q (w 0x22a0e9c6af0115 0x1a6404541d58d56 0x76e358808a83b3 0x22a0eec69f0115) (w 0xd3c04541df8d4a 0x78e19b808a83c3 0x22a0f2c3350115 0x21c0454085810a)) (q (w 0x1de03b808a810f 0x22a039c0730115 0x9f404541e784ba 0x7ae142808a83d3) (w 0x22a0f6c25b0115 0x1fc04541ef84c2 0x7d6141808a80ff 0x22a0fbc2ab0115)))) (q (q (q (w 0xac404541fb8552 0x22e156808a83fb 0x9ba100c2930521 0xa4c35d42098526) (w 0x83e3d386a0841b 0x7f2109c4230b55 0x7ac341421d838e 0x14c0428da28443)) (q (w 0x8ce7a8881c844b 0x88211cc3630e51 0x62438e42218f6a 0x2dec0278929064a) (w 0x9260f48cbc8487 0x55c213839d0896 0x3ac1e583868497 0x17541b180c90fc2))) (q (q (w 0x1942e087870486 0xc940c488dd042e 0x13c494858f1256 0x244a027cb7b0de6) (w 0x15c4027c04f0dfe 0x21c0fe402b8056 0x936043804880cb 0x12475f81bd1ea1)) (q (w 0x95e0fa804e84a7 0xb3212cc0210db1 0x69a12dc1bb03c6 0x27220d3c94b1212) (w 0x7ec7d383191a06 0x9760fa85d7073a 0x8ca12fc36b009d 0x7ec06881e9012e)))))) (q (q (q (q (q (w 0x1df413c42338386 0x4d41ce83a30826 0x2b2c3da81eb046e 0x7bc0fb426195be) (w 0x7d40ac839c84c7 0x9ae0f3871a84cb 0x1d82137c1e10095 0x94a13cc37106de)) (q (w 0x70413982cd06d2 0x7ac0fe80490366 0x22240fe425383be 0x13a13ec39d0746) (w 0x1d220a2c14b028a 0x1654543414b8142 0xa060e082cc84ff 0xa0e0f581dd03f9))) (q (q (w 0x2a1c0cf85310489 0x16aa122c27f1302 0x79c0df8f831e6e 0x45c09b8a5c850b) (w 0x7d4326804f1342 0xd8c7c183a30d22 0xa1432780eb0c6e 0xebc3d88245137e)) (q (w 0x9fc4c08a870756 0x4de09b89a0850f 0xa1c094812314ba 0x26fc142864f01d6) (w 0x2a1c3d883af048a 0x91613f89810756 0x914544858901bd 0x122122c55f150e)))) (q (q (q (w 0x9f60fa807304fa 0xa161cf81a103ed 0x2cd203bc07704dd 0x13ba137c4170e0e) (w 0x1fd457a8b2f0f8a 0x1f043d3863b19a2 0x188c0f4816c850f 0x7d410e428987f6)) (q (w 0x13a145c07300a6 0x460088015002e 0x75437381bb0e8d 0x5e0d982cc802b) (w 0x7b404b81b505e1 0xb8c174804a836b 0xa360df861e8377 0xa460fa8159007d))) (q (q (w 0xa365ae84090519 0x6d2140c1b30501 0x1df401141b58dde 0x17cc32f865d08ca) (w 0x2b3462581708047 0x7ea0b8c5c11646 0xa561ca82938342 0xa5e4e581ff131d)) (q (w 0x7f214fc1c3107d 0x70c042829f0492 0x11440e0867a8493 0x9fc4c042a1846a) (w 0xa9e1b28384854b 0x802154c82b0c2d 0xff415442ab8582 0xab601389828553))))) (q (q (q (q (w 0x28aa157c3d51b15 0x7bc02542ad855a 0x90a158c07f03b6 0x26da121c50316de) (w 0x446088899903f2 0xa7c06882e71ea1 0x992119c1c30466 0x87c12542b3884e)) (q (w 0x7b60f6804a8577 0x2da15ec1e9109d 0xf645ad40b78316 0xc0c2fa42c399a2) (w 0xb4e2c0898c858f 0x41216cc3ab0afe 0x29a2082ca9b0d16 0xb8e55785c10aea))) (q (q (w 0xbae3c981d30f79 0x6d2176cf371091 0x7bc45441b5881a 0x22a177c79303a6) (w 0x13c03881ef19e6 0x76431f84910176 0x1c60f587b70f32 0x22e51485c1146d)) (q (w 0xbf655685c114cd 0x27a180cb8d12f9 0x70c12481fd0826 0x3c0d3409f810a) (w 0x7046da400f80b6 0x1c40f5857080b7 0xb34427848480e3 0xe743bc836903d2)))) (q (q (q (w 0xc0e21381570b46 0xc64009891d04a1 0xac423a81ef11d6 0x25a4121851109ca) (w 0x1e64202824904ca 0x1bec18189c90f6e 0x76c55580711536 0x3a340da8a4c8027)) (q (w 0x1bec00984131ea2 0x272454d860703fe 0x28d42d9830300e2 0x170c4d6898d05b2) (w 0x2a1c555857514d2 0x15c3f740138afe 0x15e3e6818b0bb6 0x92c02b8d2d002d))) (q (q (w 0x272410f842702ae 0x5e20285f90c0e 0x25a467882310465 0xa02038c5090a22) (w 0x87c213824b00ae 0x1fc6874057880a 0x6d60f582530ae2 0x1f2436a82f7001d)) (q (w 0x2ac74688e511da 0x1bec3158b1b0ba6 0x2a6c038800f8d16 0x2a445558aa3036a) (w 0x15c4e481ff00e3 0x26342d98013002e 0x29a42e189ad080a 0x15fc51a8a870aea))))))) (q (q (q (q (q (q (w 0x4e2bf8bbb05b2 0x100c20281c701b1 0x16cc00985151776 0x15d453485c3135a) (w 0xb642bf8a35150e 0x4c1718a868027 0x3ae413140138afe 0x15c4340848f009e)) (q (w 0x18fc0f582210922 0x15ec00940178f6e 0x5e0ec80168027 0x15e64181b31ea1) (w 0x6d2009c0450025 0x1fc0254045802e 0x6cc0de84970157 0xda40f480a9059a))) (q (q (w 0x109c2d1839d0486 0x181c4e481570566 0x1e9c37d80dd0bf2 0x3e41058aab0026) (w 0x1e3c4c68a870f6e 0x2a6c4d6857514d2 0x7041764045808a 0x1edc15d81570366)) (q (w 0x2b7c64a8a9a8153 0x37d447280170eb2 0x4c303880900e2 0x7fc080878f1556) (w 0x15d453480a91392 0x114543898d080a 0x1f043038dfe80e3 0x7fc55580131536)))) (q (q (q (w 0x2b4206cc0a91392 0x1f043038a910da2 0x1e240098aab002e 0x2a44e480d903fe) (w 0x26340228071155e 0xaf42264017950e 0x55c2138045873a 0x7a47a88f4a80e3)) (q (w 0x14a4042821d1bd2 0x36611e81c700a6 0x10c428a8d3900e2 0x14c0554071838e) (w 0x7a402782cd037a 0x168c1ce836b06d2 0x71c0ab82b3084e 0x2ac63289c88157))) (q (q (w 0x26b45438071155e 0x7d41d14071802e 0x6f4657804f0157 0x6bc5aa82f101d2) (w 0x100c37581b70372 0x1edc69c844d1ea2 0x71c21884050a2a 0x42074c071002e)) (q (w 0xbc2008c5ef0bba 0x1eec027809b037a 0xe741d081e906d6 0x1d0204dc7b704ca) (w 0xb0c37c85991b8e 0x2a6c3d382cb1632 0x2a8c54881b515a6 0xf9c1ea81c714a6))))) (q (q (q (q (w 0x1e2456886cf1baa 0x14c30380130f82 0x358c209809a835f 0x1041588a69195e) (w 0x239456f81c7035e 0x1f0456886cf1012 0x1e246ea83cb0c0e 0x4c05489c903fe)) (q (w 0x1e240098dd506ee 0x2abc05489c903fe 0x263400b807101d2 0x2eec4c68ad5150e) (w 0x197c13386f48027 0x11d40f781db0562 0x16042bd8012802f 0x1c60ed81ec8027))) (q (q (w 0x26e1ad8b650ea9 0x87c0d98af3089d 0x7fc06e40a997ea 0x15c15040e98c0e) (w 0x15fc0094057846a 0x2aa415583a28027 0x13442658ac6835f 0x2ac206bc0d703e6)) (q (w 0xf40d3875917f2 0x213a0dac60108fa 0x89c2f0844b015a 0x2b63178a87084e) (w 0x7403482550ca1 0x4e422b816b08fe 0x229400780ad1392 0x310410580f9106e)))) (q (q (q (w 0x645518a5301ae 0x212c0da863b0f1a 0x1bec48b841111ea 0x239473d89690386) (w 0x18bc543860106e6 0x760098a79155e 0x2f1414f8459027d 0xf4c4d68947080a)) (q (w 0x25a4678801d0b72 0x1ea41b988e51cf6 0x180443c80011522 0x29e4557862f150e) (w 0x2a6c0828bbb0026 0x2634557804710f2 0x7651a801314f2 0x94c4728e7b19e1))) (q (q (w 0x430087a904c2 0x4c53c816f14d2 0x11b413d866e80d3 0x219c06989331726) (w 0xbec37440d39882 0xc8c151891b122e 0x1f0406982b9056a 0x35e2dd85cb0df6)) (q (w 0xb347d3818b0ad5 0x32f422581b3183e 0xac47d3413f884e 0x272409f81c11a5a) (w 0xb120c5c5f90c22 0x2b1a0dcc47d0c1e 0xf20dec4cb098a 0x7663e0847d0c1e)))))) (q (q (q (q (q (w 0x1a1c0708abd03ed 0xe8c2138f510882 0x343c1b580731d7e 0x15c3da825300fe) (w 0x8d40ef801303d6 0x7a4318813e83db 0x4d44e48427073a 0x251c5e280c11736)) (q (w 0x8d402b818b0aee 0x14c42e78a87135a 0x29e40028a6902de 0x15e3e885b30026) (w 0x38744a385e305e9 0x1f04300861b01a6 0x18ec34586d10df6 0x327454340c183b2))) (q (q (w 0x25143e28f86827f 0x9e445a80d31206 0x30409f81010a62 0x1f043d48aa314a6) (w 0x4c53c81d9131a 0x1b44345863b037a 0x22d2060c7890df6 0xf4c1ff894506de)) (q (w 0x18ec06086090b36 0x29e43d480571522 0x26343e087890026 0x347c158822880af) (w 0x11ac05d84250382 0x1ed40f581df0c7e 0x26b42e78c9c8183 0x1a454380c103da)))) (q (q (q (w 0x28d44c680571536 0x15da00ecaab003a 0x14c43088b9b178e 0xeac5dd801c80af) (w 0x70c056401d931a 0x276c4b48cf11392 0xdcc4728cd71012 0x18bc54386011776)) (q (w 0x41400e898d146a 0x2abc0238a9b10f2 0x2b6555801314f2 0x69c01e8bf91229) (w 0x26341d580ac807b 0x116c1b78924815b 0x1a454340c19882 0x24141cf406983da))) (q (q (w 0x94c03f8d0f06d6 0x4c53c81eb0f6a 0x2eec3e880050f12 0x1a6034898c81a7) (w 0x34c1f489ad1776 0x1f5a069c7d1000a 0x2b7c49e81cf0182 0x1b444618b331596)) (q (w 0x4042988c3b0a9a 0x2a8c52980d314d2 0x4c53c87a9131a 0x1f045558789003a) (w 0x6b2060ca9b015a 0x33c407c8091040e 0x26340348253135a 0x1b5c3e9893f10be))))) (q (q (q (q (w 0x743e087891556 0x2eec05687d1000a 0x140348aaa8123 0x26b45dd80ad0fa2) (w 0x30454d809107d2 0x30ea034c0ad146a 0x1a453481010a62 0x4c53c80c10dae)) (q (w 0x1f04555801d131a 0x8ea034ca35015a 0x4d44e485f5059e 0x116473281630776) (w 0x2b2c56f88b304ee 0x18243e08aa31266 0x2460098a790a6e 0x116473281630be9))) (q (q (w 0x3063048acb15be 0x1ea44c680910fad 0x1f043c4801314f2 0x2a4404884cc81a7) (w 0x2a6c3e087d1000a 0x153406088c28123 0xf9c0488a690202 0x1a429b80d307aa)) (q (w 0x1ea44c68aa31536 0x1e2400e801314f2 0x5d2034caab015a 0x126468c84c3004a) (w 0x2a44368863b1716 0x2a8c2a28005020a 0x9633387c10fa2 0x94534810117a9)))) (q (q (q (w 0x2cc447c85770c1e 0x29e4499893915be 0x3e9a012c7890026 0x17a40d98c1f002e) (w 0x2eec2fc818b0896 0x15dc305841305e6 0x2b2c56f81cf0aaa 0x2a1c4e48b151186)) (q (w 0x5bc29880570a9a 0x144d68a690202 0x1f4c54883cb07d2 0x945fe82af0fae) (w 0x1e243e8898d14a6 0x2b40348a350f82 0x2aac0098a79003a 0x29a4080854c802f))) (q (q (w 0x2b345fe8a91000a 0x14dc1e989451646 0x29e44c68069002e 0x1e243e8801d0026) (w 0x26341d58aab015a 0x5e1158a86800b 0x760e385150089 0x112a012c21f1039)) (q (w 0x1fc10e404586a2 0x213c7d3806983d2 0x14c51a8427003a 0x740668aae803b) (w 0x4c53c844d0796 0x1e3451a81c7084e 0x764d680411522 0x2abc048c6010b2d)))))))) (q (q (q (q (q (q (q (w 0x26b4105801d100e 0x29e44c68a35000a 0x1a4027401d8026 0x109c00e8353004a) (w 0x1414581c700a6 0x6a44d6401d946a 0x1a60098a6914f2 0x1a410f8dbb0895)) (q (w 0x17040638b33127a 0x74534878f0032 0x26340098a79038e 0x2eec51a8427000a) (w 0x5e51a8005002e 0x10142f8805b01e5 0x34e200ecb570a2a 0x21e428a801d01b2))) (q (q (w 0x28d453c8aaf0032 0x2c1f382c2803b 0x11f43c48a5306f6 0x180c77b81a304aa) (w 0x3f40098a791546 0x11642348ef70346 0x2b7c47887f115ba 0x212c42888831596)) (q (w 0x7fc09c8aa3109a 0x2a6c4e48603131a 0x187400e8a791d2a 0x2a440098005002e) (w 0x7fc2cb89ac80b7 0x29e44e48603131a 0x4c00b861d003a 0xb9c3324069800a)))) (q (q (q (w 0x12c4b482730462 0x3f40b5805d00c6 0x1a456981a30036 0x116423485650eb2) (w 0x7fc09c8aa30fe2 0x14c4e48603131a 0x29e474a8a9b038e 0x5c30e801d146a)) (q (w 0x10402d8a910026 0xf9c470405b800a 0x1f0430d800b19a2 0x252c70f8ef70f12) (w 0x2b2c5fc8acd11ca 0x104548805b11a2 0x26340ff813914a6 0x3a5454d89c90c06))) (q (q (w 0x5c30e801d14f2 0x2fa005c013000a 0x1e240058a690202 0x4e40028e95003a) (w 0x2724301898d0c3a 0x2e0098a79002e 0x3d4407082e70391 0xe8c08a8011197a)) (q (w 0x29a44d681c51d7e 0x343c0ca8c6506d6 0xa0c05881f700fe 0x11c55787b503d6) (w 0x294c02981c70016 0x29e451a80051546 0x27244c681ff0026 0x16ba005cbbb002e))))) (q (q (q (q (w 0x2abc3e08c9d0a62 0x1b3c0098a790c5e 0x71c40880531812 0x28d400284bb135a) (w 0xeac5dd800b150e 0x7846854005931a 0x162c002400b8a52 0x4c55788790023)) (q (w 0x2a40e08cbc802f 0x3fc55d401d97ea 0x18043e08b010b82 0x29e400287890f52) (w 0x1d4471d40418026 0x1060208016808f 0xee324803b1979 0x2c0202dcce30599))) (q (q (w 0x4c2ab405d8b82 0x31a40e8804280c7 0x445348195005e 0x2b2c56f8b311cca) (w 0x1743eb89331272 0x180400b87890f82 0x4c53c8aa314a6 0x112a008c041000a)) (q (w 0x1061a880971ea2 0x112c1a880b71a4d 0x8bc2138149073a 0x1874409803a8087) (w 0x26b43e88005146a 0xee008801707d2 0x29a42d9811d0395 0x252c476812f0c52)))) (q (q (q (w 0x14441018e6505c2 0x113c4b484131ea2 0x18744098d870286 0x4c53c8aab0796) (w 0x1f4401d89c900c6 0x5c1f489ad045e 0xee0028a350022 0x14a41a8804101a1)) (q (w 0x65410189690106 0x10c4e4858b14d2 0x4c53c8aa314a6 0x26b4117803b0796) (w 0x28d4008801707d2 0x6545804011800a 0x2a8c5298219002f 0x140098a790022))) (q (q (w 0x26b4087800a8077 0x6422f81a91556 0x88c0bd80eb1602 0x29e40a4803b12d2) (w 0x2e00280870026 0x2c4e48205002d 0x4c53c8aa314a6 0x441d48011000a)) (q (w 0x28a2002c0051612 0xb5c1bd400b848a 0x61c001835f0126 0xc146a388591072) (w 0x1e2410584eb0172 0x168430385c907d2 0x6ac2bb85550776 0x217c56f88ed1752)))))) (q (q (q (q (q (w 0x24fc499893d1066 0x29cc51e8a7716ce 0x25fc105802114e2 0x29ec2e483e916fe) (w 0x20f40028013006a 0x29aa001c01316fe 0xafc2c48a2518b6 0x641d680118f62)) (q (w 0x6458383ab000a 0x18042a140178006 0x82c10882590e5a 0x5c04880028077) (w 0x1400180170076 0x5e2ca896c8007 0x25b42c4816f1339 0xc4cf89ab0b2a))) (q (q (w 0x2972001c0050026 0x93c1f48589024a 0xc1528a6d1342 0x12001c0050026) (w 0xe001803b8b1e 0x29ea020c5890009 0x640084035806a 0x460098005006a)) (q (w 0x50c4728e7b0195 0x1a3c401860106e6 0x1cf4021c021108a 0x1045358a5d144a) (w 0xd400c80030022 0xeac3968013000a 0xd400c8b008023 0x29ac42b80050026)))) (q (q (q (w 0x1400980350032 0x4601d80410022 0x34b401281b305d9 0x13a012c427043e) (w 0xbaa02ec07f00e6 0x5bc53040638f62 0x74c40b8e5080d3 0x6c4bd407f8f26)) (q (w 0x2b3401287d300ea 0x239c2fc86050bfa 0x144466b80dd0aa6 0x109c124895f042a) (w 0x1f0437d80e9137a 0xafc3d885c10f4e 0x29c400887890006 0x10452d81010042))) (q (q (w 0x289c1d680050026 0x1a2041c01314da 0x1c452f40698042 0x214124809f1ea2) (w 0x23b473d895d0386 0x1f043008c951296 0x1a415f8a2500e3 0x104001800502de)) (q (w 0x1a61d680830022 0x70422381b300b5 0xbbc15887770efa 0x1a2c06b401d803a) (w 0x7453e86d10c76 0x17e430780251f06 0x1ec43d58a811482 0x26fc213824912c2))))) (q (q (q (q (w 0xafc0108a7f00ae 0x228413e825e80b7 0x159425a81350036 0x251c23e8bc5095a) (w 0x16ec02d8577058a 0x1eac5408a410b96 0x1f043d882bf0a62 0x8453f8057137e)) (q (w 0x17e47c180248037 0x2b7c53e8577003a 0x153461d88c30da2 0x15c4df84270036) (w 0x8453f87890f82 0x1ec4298815d0f5a 0x1a452e8a29075a 0x4400180050106))) (q (q (w 0x2ff422440038082 0x143c23f8b23159a 0x42424182c5128a 0x18040dc861b01ee) (w 0x14c43e086fb08be 0x1cf43f482590b82 0x25e4009810d0082 0x4615280050022)) (q (w 0x1cf2001c3ab0006 0xc008401b8082 0x12008c72d0007 0x445b8801d8b2a) (w 0x289a001c03b0006 0x4c38c80118312 0x961d580050006 0xc38c818915f5)))) (q (q (q (w 0x1c640c4403b800a 0x28a2020c0050006 0x6400181b101ce 0x1401d8041004a) (w 0x26a020c0050b1e 0x19ac56f89250f62 0x18040c788c3026a 0x1ea42a6815b1826)) (q (w 0x22c5148a2d0f82 0x404020880b101a 0x1e3c00380190a62 0x1401080130076) (w 0xeb41d580250006 0xee31780de804b 0x6a020c5fb09f5 0x202c031401b804a))) (q (q (w 0x2cc4232813080b7 0x11ec04a8939044a 0x170404c81951772 0x261c3c78979054a) (w 0x1c640c4897707ba 0x6c00c80050006 0x163c0098025021a 0x6244bb83a9000a)) (q (w 0x9400280030e32 0x28c1524003803a 0x12443be8846800b 0x71c10e81f70056) (w 0x83a009c1eb03ba 0xdac554401b8826 0xf6200ec7b702a6 0x54c02740258c0e))))))) (q (q (q (q (q (q (w 0x18e2e884ce8057 0x4843db814d0139 0x181c36640698006 0x1c0c13480608107) (w 0xc1e140878006 0x108c26081328117 0xc35c87430dfa 0x24e34d865c8123)) (q (w 0x7dc02481a10bad 0x1624000409583ea 0x25e6de82cc8003 0x17cc16f81bb0125) (w 0x24e00180a10096 0x8a04dc87f0661 0x1e1c5918acd179a 0x9c406e40238006))) (q (q (w 0xfd4153409d8df6 0xd843b1409f8006 0x6341f0866b082e 0x2646a78ecf01e2) (w 0x1f0430080c90fc2 0xc29882170f0e 0x127c41581768133 0x2a600180a100e6)) (q (w 0x24c02483070599 0x17cc04f80a90096 0xd2024c0030142 0x1e402740938032) (w 0xc203407980da 0x2b600183888153 0x16aa058c0030ad1 0xc1c340b78006)))) (q (q (q (w 0x3060018382817f 0x45a063c003024d 0xc09440cb8006 0x34600183ec819b) (w 0x1752069c0030761 0xc5ae40d78006 0x37600185d881b3 0xd8a06fc0030be5)) (q (w 0xc1b240e18006 0x3a600183f481cf 0x187a078c0030d71 0xc31b40f38006) (w 0x3e600184e681ef 0x18f207ec0030c71 0xc32640ff8006 0x416001864e8203))) (q (q (w 0x188a084c0030981 0xc32b410f8006 0x45e0018672822b 0x1a1208ec0030cf1) (w 0xc34841278006 0x4c600186928253 0x1a8a09fc0030d35 0xc0a8414d8006)) (q (w 0x54e00186c082a3 0x1bda0b1c0030d91 0xc37e416b8006 0x5d6001870282df) (w 0xd820bbc0030e1d 0xc38b418b8006 0x63e001839a831b 0x1c820cac003097d))))) (q (q (q (q (w 0xc0bf41a38006 0x69e001872482ff 0x1d320d4c0030e61 0xc3b341ad8006) (w 0x6e600186208367 0xada0ddc0030f2d 0xc3cd41bd8006 0x71600187a28387)) (q (w 0x3b20e4c0030fb5 0xc3f640ed8006 0x73e00188248397 0x1ffa0e8c0030ff5) (w 0xc01c41ed8006 0x7be00184a08073 0x5f20f9c00305a9 0xc24e417d8006))) (q (q (w 0x81600184aa8407 0x108a103c0031045 0xc33e42118006 0x5b6001816c8433) (w 0x41a01fc003007d 0xc03341078006 0x156001805480cf 0x17aa0cbc003032d)) (q (w 0xc089421d8006 0x886001872a8227 0x1c5208fc003023d 0xc08d42238006) (w 0x48600181208237 0x20aa112c00307f9 0xc09142278006 0x20600180808247)))) (q (q (q (w 0x28202cc00300b1 0xc01340a18006 0x84e0018212804f 0x1ea099c0030265) (w 0xc0f3407b8006 0x36001800c83cf 0x4620dfc003037d 0xc05241198006)) (q (w 0x52e001814a814b 0x8e2030c00300c1 0xc14642298006 0x8c60018290845f) (w 0x9aa119c0030511 0xc15642398006 0xe00182a88477 0x1f045668dbb0045))) (q (q (w 0x48c02740238f0e 0x5fe075817e8247 0x16f429981830b49 0x21e20c1c7c70c1a) (w 0x29e2121c7f90126 0x75404a407d80fa 0x299c4be8221048b 0x52c05280a10002)) (q (w 0x9260f482848443 0x7541c6811d0ee2 0x3840008a6714d6 0x472125c0a50142) (w 0x2aac55781d50492 0x15fc05280a101c2 0x412582430f6e 0x6f408c804e8493)))))) (q (q (q (q (q (w 0x263408cc0a101be 0x462125c57f0462 0x2844c68aab048a 0x4ac0e44245814a) (w 0x9140e980950232 0x884125810d0a62 0x52c07580a50142 0x55c17641c98492)) (q (w 0x42bf8a688443 0x38b409a80f8848b 0x18046a786610826 0x29a402d8a5d09ae) (w 0x6741228a5b0f56 0x29840ea809500ce 0x284045800114ce 0x92400680a50296))) (q (q (w 0x272400a8220848b 0x1f442188191102a 0x2840ea828503d2 0x2a6c3db80e1014a) (w 0x13ac2848a870116 0x26b42e0817111ce 0x52c07583cb150e 0x92412287870392)) (q (w 0x75414281e90202 0x2943db80e10142 0x1fc55540158afe 0x9243e88431002a) (w 0x83c0478968802b 0x32bc4e480770832 0xecc1df83a102ae 0x11940318059059a)))) (q (q (q (w 0x251442f8b310a96 0x8c2b185491272 0x52c07583cb1772 0x2a6c5298787001a) (w 0x4044d685cf0116 0x2840ea828503d2 0x2aac05287b701c2 0x91412480150afa)) (q (w 0x29e40648a86802b 0x8e006814b01d6 0x22fc72e808d0b39 0x158c49c84c91662) (w 0x267c5dc84e90bfa 0x2f745ed8567147a 0xf2c32180c90b82 0x340a580eb014a))) (q (q (w 0x5412287870392 0x29b202cc2490f82 0x52c0758059026e 0x1ec414281e90202) (w 0x92412280150046 0x2940ea80e10142 0x131c16d81848047 0x24f44d587d90ac6)) (q (w 0x2ccc02485ff02f2 0x1040e9814711ce 0x29dc17e8171005e 0x8c5428a4f1556) (w 0x2941e580010c86 0x1f44006814b01d6 0x92412287870392 0x44c0274023802a))))) (q (q (q (q (w 0xbe0a580e1034e 0xbc020c12b1359 0x2aac29881d5012a 0x3ac05280a114f2) (w 0x91400a82490296 0x14c409589aa8093 0x16c04a8a77044e 0x54011804903a6)) (q (w 0x2940508249048a 0x7da00ac14b01d6 0x8e0e3810f03d2 0x45338a2503aa) (w 0x12600a80a50142 0x35f428484fd0741 0x1f046ea881517ba 0x1e1c3e883cb01c2))) (q (q (w 0x26642e78a3303aa 0x28a463180490492 0x1edc1198977005e 0x541188119014a) (w 0x32202cc57b0afe 0x289c514897718c6 0x25408c802f0046 0x3ac05280a103aa)) (q (w 0x16402480150296 0x28d2024c0150e5a 0x2840ea805b0046 0x8e0248015014a) (w 0x28cc11987b11555 0x5605280150046 0xa140f4811d102d 0x29a4011c1d3022a)))) (q (q (q (w 0x29405080e10002 0x1edc21880150e32 0x32bc01482948093 0x4740f48129073e) (w 0x29405080e1155e 0x36fa014c7b70296 0x10ec02cc3a10832 0x33c402583190342)) (q (w 0x227447381db0172 0x2a1c4d685c302e2 0x28407080290f0e 0x52c07580a50796) (w 0xbc3db800d002a 0x38401180490462 0x5438c80a50142 0xa52011c7b70862))) (q (q (w 0x7a4094839f1062 0x29405080e10002 0x453440498296 0x16e011857d0097) (w 0x155402cc41300b1 0x3845dc893315be 0x2a6c4d685cf0f6e 0x15f402d80290f0e)) (q (w 0x22c118802f0046 0x8e00a80a50796 0x47402487b114d1 0x29a2014c001014a) (w 0x10c400a871900fe 0x12a014c0010052 0x90a014c0290b1e 0x12601480230002))))))))) (q (q (q (q (q (q (q (q (w 0xdc0fa829304b9 0xf2c05081bd0232 0x2a6c0068015014a 0xde0118a790116) (w 0x404113842d04b9 0x15c4d689c9034e 0x52c05080e1003e 0x5438c80a50796)) (q (w 0x2a6c0248029001a 0x26340118a790116 0x31e400a401f806e 0x45402487d10862) (w 0x7c2c7801f03a6 0x8cc2bf8a34802b 0x7e00a80a50f6e 0x7a40fd88310101))) (q (q (w 0x4512810f0382 0x540a580a50142 0xa62078a868047 0x29e44c681251359) (w 0xf2c51a8027044a 0x8c00f8015014a 0x25dc0928998806f 0x2545138119005e)) (q (w 0xdc3d881d30466 0xf2c00a801f0046 0x1cf200ac0a1014a 0x400a801f875e) (w 0x542c0813c8047 0xde08d8218805f 0x3cdc10081a30331 0x28c00a40498252)))) (q (q (q (w 0x18e2f68d6280b7 0x2fa017c57f005d 0x3f203bc0eb0796 0x37c07c83a30092) (w 0x5404580e10002 0xebc08640498f62 0x2f6a017c02f002a 0x180406485c100ee)) (q (w 0x643e080e101be 0x3ac08d804080ef 0x2062e0809880ff 0x1da020cfb30081) (w 0x222046c0190f0e 0x52047c0190b82 0xbc011808d000a 0x1600a83af001a))) (q (q (w 0x14011c0271469 0x8c4c6402f931a 0x2abc053806a8047 0x49c0d383cb01e2) (w 0x7fc05b8159195e 0x272454382110f6e 0x406f8a3514f2 0x12c017800501c2)) (q (w 0x2014543404b80b6 0x453489c90486 0x12c74a855f005e 0x12e00a80a30116) (w 0x4512822314b5 0x53453c405b800a 0x12c0e68005146a 0x2560028a3480d7))))) (q (q (q (q (w 0x26b44b482250089 0x2340f8820b042a 0x12c017822b150e 0x29a404a821100d6) (w 0x28c01440458002 0x2a6c00a80451556 0xbc2af82430116 0xa6035800114d2)) (q (w 0x14513802f8afe 0x6f44ea8036808b 0x59403b89770222 0x37c353880b1452) (w 0x28b43d580290f62 0x11400c87870116 0x144db8001144a 0x28cc02b87d4806f))) (q (q (w 0x28b401489b7006e 0x289402280190116 0xa201bc001000a 0x69c027404b8b2a) (w 0x1246318155029e 0x28a403b804b12ee 0x1ec407086a71016 0x11400c87870052)) (q (w 0xdc0008005144a 0xa440b89ee806f 0x145128045000e 0x5405180370002) (w 0x143a1854e800b 0x417240078052 0x15fc08640378052 0x1e9c04e40458052)))) (q (q (q (w 0x373454e80eb014e 0x21c0988541052e 0x384000803500c2 0x1c00180270116) (w 0x14108818f0e86 0x3752001c0370052 0x1263e881ff014e 0x1bec61281ff1d9d)) (q (w 0xbc5388a6d0f4e 0xc01b80450116 0x15fc4de4003800e 0x5405180290006) (w 0x19bc3ae854c8007 0x24cc49c8b931662 0x267c07585cf0fae 0x1bec3c387c10796))) (q (q (w 0x69c09887a70d1e 0x29c41218a770212 0xc0b3805b00ea 0x1d0c00a808b0002) (w 0x8441cf82750426 0x38401487b1000a 0x7fc0538b188007 0x26ec6778a5d0282)) (q (w 0x1ea43a1808b0e7a 0x404887f90f82 0x9c3438177044a 0x8440c780030abe) (w 0x37c01487b10426 0x1245424007800a 0xf2c3a189c71e06 0x63c3438177044a)))))) (q (q (q (q (q (w 0x37c3d882130422 0x2443fc80070f0e 0x157c0028029004e 0x222017c0010006) (w 0x26044b6830103f2 0x5dc1128259113e 0x84c108818f0d0e 0x1fe401780df0f62)) (q (w 0x1401480270122 0xde00080030abe 0x4940e5840f1349 0x22c003802f006e) (w 0xf2c00080910ff2 0x9c3438177044a 0x8440c780030abe 0x37c01487b10426))) (q (q (w 0x1e00a80a3000a 0x299c54282fd02b5 0x24409a87430002 0x3ac01380030abe) (w 0x1c0a7804f0262 0x8440c787b10426 0xbe01480e1000a 0x1cf44c0830102b5)) (q (w 0x157c04881350002 0x4c407580270006 0x84c003814f009e 0x14108818f0f62) (w 0x2f5a01bc02901c2 0x298452e899d0012 0x13c0d381350116 0x1ec41098007029e)))) (q (q (q (w 0xbc0708211031e 0xa401380910ff2 0xdc000855f000a 0x117c4d040098006) (w 0xbc01b8009024a 0x157c01380910ff2 0xf2c0d380010006 0x13c09880eb0212)) (q (w 0x1ec41098007029e 0x3840028211031e 0x203c0c940018052 0xc1c08f80070002) (w 0x3843d8839f0402 0x8440c780150116 0x13a000c029000a 0xe06e8207032a))) (q (q (w 0x13a002c1950411 0x2b2003c0cb019a 0x374066800983ce 0x13c0658218802b) (w 0xebc1188015195e 0x29a406e8069131a 0xa014c0e10f6e 0xe740f481f5023a)) (q (w 0xbe070822f1e6e 0xa651a802914f1 0x40738005013d 0x13c0588f36800b) (w 0x3840ab81510742 0x13a01bc2310f6e 0x1eca022c1ed01fe 0x2a6c03d8aab03ba))))) (q (q (q (q (w 0x1be407583cb0da2 0x18c5ed8ec30322 0x181c3e085c101c6 0x1144e48aaf0832) (w 0x2a443c5800d006e 0x16201bc0010462 0x26a024c7b701c2 0x10ec1378dd90186)) (q (w 0x2f7444e89450992 0x1f041f181710ac6 0x2a6c55787a710fa 0x3cdc0f582cf045e) (w 0x27240ab83a1007e 0x170c0248d7b0c0e 0xebc01b89ad1f66 0x343c582d302ba))) (q (q (w 0x28d45298a91150e 0xa407087b70ace 0x302014ca790002 0x8cc001403783ce) (w 0x12607087b70462 0xde02780cd006d 0x6545548045191d 0x1edc118816f045e)) (q (w 0x12e078802701c2 0x6fc0f3801d009d 0x81c01b401d8462 0x3ac09a81c4806f) (w 0x239c3238c5c809f 0x48a02cc62715a2 0x33d472e405b8226 0x17243c284670db6)))) (q (q (q (w 0xa1c0098a9a80c3 0x2e4c56f83d71556 0x1b4402c89ad0306 0x239c4728dd50dba) (w 0x170476180eb00b6 0x29a40608ad31bc2 0x740ff86070466 0x5343db82310092)) (q (w 0x9c4c68aa314a6 0x2abc54887850f82 0x2242009c001150e 0x73c06880250e12) (w 0x18c0b081d6803b 0x181c0ff841b076e 0x192c0b4829a80d3 0x18c17c82ff0c8e))) (q (q (w 0x7420e80251aba 0x2c8c56f8069039e 0x239c472886f10ca 0x37846ea86dd11e2) (w 0x87453485c11d86 0x2a8c5298431033a 0x7fc3038ad30f0a 0x1f045488027131a)) (q (w 0x6c54d401d8002 0x294c0ac8847016e 0x1eca00dc7b701c2 0x49c37c869d0ed2) (w 0xa1c0b58ecf1536 0x381c02c84130ea6 0x29a47d98d7b0306 0x2b7c555801b0006))))))) (q (q (q (q (q (q (w 0xf5c3688b231726 0x239c47283cb07d6 0x17240b98dd515a2 0x181c569801d135a) (w 0x4c0a680e103fe 0x294c55787c10f0a 0x29e45438a911546 0x40148027131a)) (q (w 0x364024804a8027 0x6e014801314f2 0x5bc69c81b7032d 0x741688aaa803b) (w 0x2a4402288471536 0x9d43db80b70826 0x3840ca8caf007e 0x7600080d901e2))) (q (q (w 0x214c0d785230ce9 0x65c11e85590332 0x1edc01388071a72 0xba416e816f0446) (w 0x3c407081950412 0x401f817501b2 0x29a405a8062804b 0xb4454d88470006)) (q (w 0x9d400e80251556 0x32bc05b803f0826 0x7fc303819501d6 0x53407087b702de) (w 0x4c06c80f10036 0x2a445438a79131a 0x4e0008029004e 0x4140e281e70055)))) (q (q (q (w 0x1ebc06b823100b6 0x36c200ec0130037 0x2fa012c4ff1d1e 0x104c1e5818f00b6) (w 0x1f0406b86f117b6 0x3cdc07c402981c2 0x3dc08481bf00ea 0x7a4216839e8057)) (q (w 0x6444de802b0202 0x1ec42c48a5b0b82 0x289c01a807d01c2 0x4a00ec013003a) (w 0x7d4003402b8afe 0x5403a80fd0746 0x105421d403f81c2 0x14d442c81870186))) (q (q (w 0x12b42b181ab117e 0x296c03080fb1c0e 0x37546af80f5007e 0x23b416587b100de) (w 0x228c42f8adf1662 0x24fc4998939127a 0x91c3c285c91772 0x25fc4cf80c50f82)) (q (w 0x2dfc03e8a6f14e6 0xac5138a3d006a 0x4c06b8719003a 0x21f4185401d8002) (w 0x29bc5398a77007f 0x6c51e803500fa 0x1724200401b8002 0x29bc539899f14ee))))) (q (q (q (q (w 0x15fc51e803500fa 0x4009801d0036 0x6c2bf8a6c8037 0x6e00981890026) (w 0x1f451e803f0069 0x6c0008a7314de 0x6e009802b14da 0x2dfc4bf83af0021)) (q (w 0x46015801b0026 0x10f410e831d17f9 0x21f436886fb14b6 0x1e9c1d78a270022) (w 0x29cc536897f0f0a 0xd45bf807d14de 0x4c00d802b147a 0x2c044c640118002))) (q (q (w 0x192009c0110032 0x6e0f481e300a6 0x95a00ec1e70499 0x3b41e0839d0352) (w 0x51400d82cd031a 0x48411c8229022e 0x22d200dc0e101ba 0x239c38386dd0316)) (q (w 0x3b0c6a78e2d01aa 0x1704064812f1d9e 0x18ec00d8a690a62 0x2a8c3e086010f52) (w 0x345488785131a 0x288a00dc001146a 0x1ed40ee83a3003a 0x38400d8a9b03d6)))) (q (q (q (w 0x440098aab131a 0x7a4216839c8027 0x760fa8dd08037 0x1fbc039873503f9) (w 0x14c08e81f3006e 0x1cc3f180368057 0xc540fe87410e8a 0xe74029802b03c6)) (q (w 0x8bc0e1855f10f2 0x7d408e8036806b 0x16cc01a403f83d2 0x4e4276819b0a12) (w 0xbc1ce89c90826 0x21e401f8a35042e 0xaa017c0110abe 0x1572015c2cd0f9a))) (q (q (w 0x174003853d093e 0xac0f181fd00e6 0x239431385b300a6 0x85c300802f045a) (w 0x38400a822f146a 0x442af8879007e 0x640b18aab155e 0x812003c0110026)) (q (w 0x34540398773093e 0x1f440298c1d03fa 0x7a407080dd022e 0xf2c3f0800103c6) (w 0x374063818d017e 0x2a6a00ac0e10022 0x378404c88e504c2 0x26b400a8a690b82)))))) (q (q (q (q (q (w 0x28d43c282171086 0x20545518a911556 0x4c00387d10f82 0x400886010f52) (w 0x299a009c589000f 0x24c00987f901de 0x5600380110abe 0x210c0068029002d)) (q (w 0x57c30087a90f82 0x1f54000873d0b82 0x96c68a8c16802f 0xf2c0748101061a) (w 0x90426c402981c2 0x7f423c81e11042 0x7d413e8155094e 0x19c02e8c33031e))) (q (q (w 0x3cc05f81d1037e 0x18ac28480290212 0x1ea4732894b11da 0x57c06b80110c02) (w 0x26743d880e10362 0x40405f40298002 0x63c1cf805b03d2 0x35c4ce80290826)) (q (w 0x38b2014c7b101c2 0x14c42e080c9009e 0xa4015c6010f52 0x180442182170f62) (w 0x5740af87c101ae 0xa60008011002e 0x78429480850049 0x7c4631821512b2)))) (q (q (q (w 0x1ec40b2802b136e 0x6c400b8029144a 0x8400887a90abe 0x3c0a012c00101ae) (w 0x2a645198a670102 0x540098025153e 0x443d480070042 0x29a4009c10b000f)) (q (w 0x40a00ac0110032 0x524083817b015e 0x210c4e489ad0436 0x14c42e0807f067a) (w 0x18043d48a69131a 0x40af87c10022 0x540098a35075e 0x562c48013800e))) (q (q (w 0x299c38586b30229 0xaa012c55f0126 0xebc39e87b1001a 0x35c0038011004a) (w 0x3802012c0150026 0x45c08082090062 0x38406b8105017e 0x144c79b40298002)) (q (w 0x44c02d8079031e 0x8544ac85290052 0x1ec401581f118c6 0x28dc00b8165136e) (w 0x9451981b9144a 0x1c00980d7002a 0x66a003c0110f52 0x11344e484130272))))) (q (q (q (q (w 0x1546db81f10b66 0x3c44038d39032e 0x9c4c68aab155e 0x2f2009c011000e) (w 0x2c6402f83b507d6 0xa740238ad31a9e 0x18043d4820b0b92 0x263200ac7850f82)) (q (w 0xfac1634017804e 0x2c646a78139076a 0x82c2e480150fc2 0x2a443c2821d135a) (w 0x1f0400b8a531546 0x10c430087a90026 0x4e0008011000e 0x26b47d9820b028d))) (q (q (w 0xd1c2ed8004802b 0x87c63381c71a4e 0x27242138015044a 0x5c5558a6902ca) (w 0x4430087a90026 0x1c0c48007004e 0x4400c8b06800b 0x4e0008a90800f)) (q (w 0x9ec4a38bc50871 0x9b200ac2d11c6a 0xbcc00a8415086e 0x189c43585b30072) (w 0x239448b83cf1abe 0x1a2c37d8373036a 0x56117800d0c02 0xc241898cf1019d)))) (q (q (q (w 0x25a42d985090072 0x39ec313862b047e 0x98475f88e51e6e 0x2a8c4d680151536) (w 0x6cc01f822f14a6 0x1ea4003815d155e 0x1438c88190c02 0x28d4006801301c2)) (q (w 0x29a451a80b30022 0x2a6a003c0110032 0xf2c1ff830d0a5e 0x63406381e9017e) (w 0x28d442180e1135a 0x1ea400987850da2 0x1f0400280110c02 0xc3200ac0dd000e))) (q (q (w 0x2a6c070817d0302 0x3742a28a35131a 0x4c3c2813b0da2 0x5428d86010f52) (w 0x5600380050022 0x28d4534800d1d85 0x1c00a80130da2 0x1e00280110c02)) (q (w 0x5634587a90079 0x25a012c589000d 0x7940fe4029823a 0x16cc73b802903d2) (w 0x23940428627094e 0xdcc284847b12ba 0x340078015065e 0x35c30082bf045e)))))))) (q (q (q (q (q (w 0x33bc5318a250ff2 0x297c34587190042 0x1400380930916 0x401280110abe) (w 0x157c0498a25003e 0x7e01280070022 0x1c06b82bf1ca1 0x1c6400f87d1102e)) (q (w 0x345154029800a 0x4300813b011e 0x36010873d0db2 0xebc515813b1459) (w 0x9400f8029001a 0x4430080070042 0x351a003c001000a 0xa7400780d3111a))) (q (q (w 0x272475f81391536 0xfc11783111ea2 0x2a8c4d6820b01c2 0x3c4101803714a6) (w 0x1ea44c68013155e 0x10c400280110c02 0x5b2006c007004e 0x200c0a9803f045e)) (q (w 0x3400082c901e2 0x3600380050e32 0x1424036855b094d 0x239473d862b12d2) (w 0x541b9820d08f6 0x356c38c86010cce 0x110c2f0400f8002 0x23942d9808303de)))) (q (q (q (w 0x14411b819b1392 0x104c2138135009a 0x18041e48d01051e 0x2a6a00ac17501c2) (w 0xb0416e8015001e 0xc4d682090416 0x3c40ba816f032a 0x4c070821d155e)) (q (w 0x9c0028011131a 0x400680dd000e 0x38644d640038b12 0x4c3c286d1043a) (w 0x140088601002e 0x162400187c1000e 0x4b406d81ae8007 0x3840b781090332))) (q (q (w 0x54c62d82bf0086 0x3c453480211006 0x157c00c87f912fa 0x9c00287190022) (w 0x360008003000e 0x2b7c4c68c8504b1 0x8ec1808bfd1266 0x43e880270862)) (q (w 0x3b0c0a184f4801f 0x1b4470c8a69135a 0x1c6430088130026 0x3c0af87c10fa2) (w 0x140038003001a 0x2a2a009c0010022 0x560008a5f081e 0x103c4ce82bf00e1))))) (q (q (q (q (w 0x57c00a86d11c32 0x4c01086010f82 0x1c001800d001e 0x5e0008011000a) (w 0x117c11980eb02ed 0x35c00b848b0f62 0x1c001800d0026 0x5fa00bc011000a)) (q (w 0x269422f80e1044a 0x386400b813b0916 0x4c01080150da2 0x343e0815f001e) (w 0x180400280070006 0x2a1a001c0010022 0x2a002c0030b12 0x2a1a003c0110006))) (q (q (w 0x2e00381890006 0x72c08484270265 0x1c02b8225137e 0x2a1c01080d714fe) (w 0x1c6436881a51342 0x6429887c10016 0xa9413f800514ba 0x442af800314fa)) (q (w 0x6c408a40038002 0xc2c78a90800b 0x3943d240078002 0x71c4088235044a) (w 0x1640580048017 0xa006ccb30005 0x79c7d3400f8b0a 0x16c0d680c1016e)))) (q (w 0x32b40044011803a 0x40400d81e91f4e 0x38400e801100b6 0x3e9c055805a8013) (w 0x2a405881bb0182 0x460048f37037e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,224),(2,136905372737576),(3,100),(4,1116997171864117288),(5,1085491218207711272),(6,86),(7,213),(8,1116990574794350632),(12,8322211925),(17,16643522584),(19,1581209),(22,38091780373336809698458905916082491790810849591340),(25,4270762865479570434237802202949266403081297969),(29,139102583947360),(32,74959156884873874753863745),(43,37783101291036416147709977),(81,1843241),(93,74357793388417197140197542),(112,179),(159,15235252388),(207,4612077876679308206105),(210,37783433354946641343520793),(236,4612194981816908308559),(239,15638257704),(243,11074052136),(245,15503515688),(277,132506252222623),(322,74357498046828092725690408),(332,37783285686418458150166550),(460,4612194981816908103740),(511,4612194981816908365884),(579,4612194981816908103728),(682,1720443784716410942),(1020,138552828133500),(1256,127005539819679),(1313,292188911514711338583723286548),(1350,16644841496),(1610,1720442135448969310),(1806,37783101313563761341874224),(1947,12819202207),(2003,136350113390724),(2009,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2695797 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x4e4c685910005 0x1040cf80111391 0x57453480190a62 0x28c006800f0026) (w 0x28c00280e10006 0x173c52140118006 0x8c53489c91f66 0x2c1158785135a)) (q (w 0xec51a87f9004e 0x157c003861d001e 0xc051800d0f52 0xc05180050022) (w 0x163c00140059556 0x29a2002c005000f 0x2e0068019001e 0x325470e80330045))) (q (q (w 0x2a8c308805707fe 0x76436887c114a6 0x2a44345800b001a 0xb2008c001000a) (w 0x28d416789450642 0x3cdc2aa8399090e 0x26b40048413084e 0x444e48a8d034a)) (q (w 0x2a8c00181d90d16 0x2c36887c114a6 0x29a42988a91000a 0x6000800d001e) (w 0x2c00687a90531 0xe8c09a800f14d2 0x3840f5839f0826 0x260008a9b0f6a)))) (q (w 0x2ec0f38285027d 0x244e489d11f4e 0x1ed40f581df0746 0x1438c80011536) (w 0x1c00180a301c2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h60 h63 h64 h81 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z4030,Z785,Z785⟩,Z1540,(R u63 Z2388 63)⟩,⟨⟨Z184,Z3557,Z184,Z184⟩,⟨Z969,Z4135,Z969,Z969⟩,(R Z1787 u36 36),Z2642⟩,⟨⟨Z475,Z3784,Z475,Z475⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u63 Z2814 63)⟩,⟨⟨Z621,Z3931,Z621,Z621⟩,Z1331,(R u108 (R u100 Z2258 100) 108),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,Z4065,Z807,Z807⟩,(R u91 Z1580 91),Z2450⟩,⟨⟨(R Z298 u69 69),Z3618,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1019,Z4155,Z1019,Z1019⟩,(R u108 (R u100 Z1861 100) 108),(R u100 Z2681 100)⟩,⟨⟨Z501,Z3831,Z501,Z501⟩,Z1191,Z2052,Z2875⟩,⟨⟨Z681,Z3952,Z681,Z681⟩,(R (R u91 Z1390 91) u92 92),(R u37 Z2291 37),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3410,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z828,Z4085,Z828,Z828⟩,Z1641,(R Z2537 u81 81)⟩,⟨⟨Z365,Z3690,Z365,Z365⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z533 u27 27),Z3880,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1220,(R u121 Z2109 121),Z2908⟩,⟨⟨Z718,Z3973,Z718,Z718⟩,(R u85 Z1481 85),Z2341,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z149,Z3460,Z149,Z149⟩,⟨Z925,Z4117,Z925,Z925⟩,(R u101 (R u65 Z1703 65) 101),Z2591⟩,⟨⟨(R u65 Z443 65),Z3746,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z2778⟩,⟨⟨(R u28 Z568 28),Z3909,(R u28 Z568 28),(R u28 Z568 28)⟩,(R Z1256 u27 27),(R Z2191 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z761,Z4005,Z761,Z761⟩,Z1515,Z2366,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,Z4036,Z789,Z789⟩,Z1544,(R u63 Z2394 63)⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨(R u91 Z979 91),Z4139,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u100 Z1798 100),Z2647⟩,⟨⟨Z479,Z3791,Z479,Z479⟩,(R u85 Z1157 85),Z2011,(R u63 Z2826 63)⟩,⟨⟨Z645,Z3935,Z645,Z645⟩,(R Z1338 u92 92),(R u108 (R u100 Z2263 100) 108),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z812,Z4070,Z812,Z812⟩,Z1587,(R Z2459 u64 64)⟩,⟨⟨Z331,Z3635,Z331,Z331⟩,⟨(R Z1036 u92 92),Z4159,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1873 37),(R u100 Z2685 100)⟩,⟨⟨Z505,Z3840,Z505,Z505⟩,Z1197,(R u100 Z2056 100),(R Z2884 u64 64)⟩,⟨⟨Z693,Z3956,Z693,Z693⟩,(R u28 Z1405 28),(R u101 Z2311 101),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4092,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1648,Z2557⟩,⟨⟨Z401,Z3712,Z401,Z401⟩,(R u85 Z1068 85),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u91 Z544 91),Z3884,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1224,(R Z2138 u44 44),(R u57 Z2914 57)⟩,⟨⟨Z722,(R Z3978 u60 60),Z722,Z722⟩,Z1496,Z2345,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3505,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z929,(R Z4121 u60 60),Z929,Z929⟩,Z1732,Z2600⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2793⟩,⟨⟨(R u28 Z579 28),(R Z3915 u60 60),(R u28 Z579 28),(R u28 Z579 28)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2195 u44 44),(R u121 Z2932 121)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,Z1519,Z2370,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z793,Z4041,Z793,Z793⟩,Z1550,(R u63 Z2401 63)⟩,⟨⟨Z262,Z3604,Z262,Z262⟩,⟨(R Z985 u81 81),(R Z4145 u60 60),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1811,Z2660⟩,⟨⟨Z488,Z3820,Z488,Z488⟩,(R u85 Z1168 85),Z2031,Z2842⟩,⟨⟨Z651,Z3940,Z651,Z651⟩,(R u91 Z1379 91),(R u108 (R u100 Z2267 100) 108),(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z817,Z4074,Z817,Z817⟩,Z1606,(R u108 Z2467 108)⟩,⟨⟨Z343,Z3651,Z343,Z343⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R u100 Z2689 100)⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,Z1205,(R u57 Z2067 57),Z2894⟩,⟨⟨Z702,Z3961,Z702,Z702⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2325,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z899,Z4096,Z899,Z899⟩,(R Z1657 u92 92),Z2565⟩,⟨⟨Z405,Z3718,Z405,Z405⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z2764⟩,⟨⟨Z551,Z3896,Z551,Z551⟩,Z1228,Z2142,(R u57 Z2919 57)⟩,⟨⟨Z730,Z3987,Z730,Z730⟩,Z1504,Z2349,Z3158⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3517,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z933 u81 81),Z4126,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u100 Z1752 100),Z2619⟩,⟨⟨Z463,Z3764,Z463,Z463⟩,Z1128,(R u37 Z1970 37),Z2799⟩,⟨⟨(R u108 Z595 108),Z3920,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u28 Z1290 28),Z2222,(R u121 Z2936 121)⟩,⟨⟨Z777,Z4021,Z777,Z777⟩,Z1529,Z2374,Z3210⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3315 u127 127),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z797,Z4045,Z797,Z797⟩,(R u63 Z1563 63),(R Z2431 u127 127)⟩,⟨⟨Z288,Z3613,Z288,Z288⟩,⟨(R u28 Z1006 28),Z4150,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u108 (R u100 Z1853 100) 108),Z2677⟩,⟨⟨Z496,Z3827,Z496,Z496⟩,Z1182,(R u100 Z2044 100),Z2859⟩,⟨⟨(R Z669 u69 69),Z3946,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1386 91),Z2276,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z822,Z4081,Z822,Z822⟩,(R u28 Z1612 28),Z2488⟩,⟨⟨(R Z352 u69 69),Z3666,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u100 Z2693 100)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,Z1216,(R u57 Z2080 57),Z2903⟩,⟨⟨Z712,Z3968,Z712,Z712⟩,(R u21 Z1458 21),Z2333,(R u108 Z3090 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4100,Z921,Z921⟩,(R u37 (R u1 Z1677 1) 37),Z2587⟩,⟨⟨Z429,Z3724,Z429,Z429⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2768⟩,⟨⟨(R u91 Z558 91),Z3903,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1232,(R u108 Z2156 108),(R u57 Z2924 57)⟩,⟨⟨Z748,Z3997,Z748,Z748⟩,Z1511,Z2359,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3524,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z946,(R Z4130 u60 60),Z946,Z946⟩,Z1763,Z2632⟩,⟨⟨Z471,Z3778,Z471,Z471⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2806⟩,⟨⟨(R u108 Z606 108),Z3926,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u28 Z1304 28),(R u108 Z2253 108),(R u121 Z2941 121)⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1536,Z2382,(R (R u63 Z3235 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3303,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,(R Z4031 u60 60),Z786,Z786⟩,Z1541,Z2389⟩,⟨⟨(R u100 Z185 100),Z3564,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u91 Z970 91),Z4136,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1788 u36 36),Z2644⟩,⟨⟨Z476,Z3786,Z476,Z476⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u63 Z2815 63)⟩,⟨⟨Z622,Z3932,Z622,Z622⟩,(R Z1335 u92 92),(R u108 Z2259 108),Z2946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,Z4066,Z808,Z808⟩,Z1582,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨Z1021,(R Z4156 u60 60),Z1021,Z1021⟩,(R u108 (R u100 Z1862 100) 108),Z2682⟩,⟨⟨Z502,Z3832,Z502,Z502⟩,Z1192,Z2053,(R Z2880 u64 64)⟩,⟨⟨Z683,Z3953,Z683,Z683⟩,(R (R u91 Z1391 91) u92 92),(R u37 Z2296 37),(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4086,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1642,Z2541⟩,⟨⟨Z369,Z3707,Z369,Z369⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,Z1221,Z2112,Z2909⟩,⟨⟨Z719,Z3974,Z719,Z719⟩,(R u85 Z1482 85),Z2342,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z152,Z3463,Z152,Z152⟩,⟨Z926,Z4118,Z926,Z926⟩,(R u101 (R u65 Z1704 65) 101),Z2592⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2790⟩,⟨⟨(R u28 Z571 28),Z3911,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2192 u44 44),(R u57 Z2929 57)⟩,⟨⟨Z762,Z4006,Z762,Z762⟩,Z1516,Z2367,Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z790,Z4037,Z790,Z790⟩,Z1545,Z2395⟩,⟨⟨Z247,Z3582,Z247,Z247⟩,⟨(R u91 Z980 91),Z4141,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u100 Z1799 100),Z2648⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,(R u85 Z1159 85),Z2019,Z2829⟩,⟨⟨Z647,Z3936,Z647,Z647⟩,Z1339,(R u108 (R u100 Z2264 100) 108),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z813,Z4071,Z813,Z813⟩,(R u91 Z1591 91),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z333,Z3644,Z333,Z333⟩,⟨(R Z1037 u92 92),(R Z4162 u60 60),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1879 37),Z2686⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,Z1200,Z2057,(R Z2885 u64 64)⟩,⟨⟨Z694,Z3957,Z694,Z694⟩,(R u28 Z1406 28),(R u101 Z2313 101),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z4093,Z883,Z883⟩,(R Z1653 u92 92),Z2560⟩,⟨⟨Z402,Z3713,Z402,Z402⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u91 Z546 91),Z3885,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1225,(R Z2139 u44 44),(R u57 Z2915 57)⟩,⟨⟨Z723,Z3979,Z723,Z723⟩,Z1500,Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z173,Z3506,Z173,Z173⟩,⟨(R Z930 u81 81),Z4122,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1734 u36 36),Z2606⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2794⟩,⟨⟨(R Z587 u44 44),Z3916,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u121 (R u91 Z1277 91) 121),(R u108 Z2200 108),(R u121 Z2933 121)⟩,⟨⟨Z773,Z4017,Z773,Z773⟩,Z1520,Z2371,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3311 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,Z4042,Z794,Z794⟩,Z1553,Z2412⟩,⟨⟨(R Z270 u5 5),Z3608,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z989,Z4146,Z989,Z989⟩,Z1817,(R (R Z2672 u36 36) u60 60)⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,(R u85 Z1169 85),(R Z2034 u36 36),Z2851⟩,⟨⟨Z654,Z3941,Z654,Z654⟩,(R u91 Z1381 91),(R u108 Z2268 108),(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z818,Z4075,Z818,Z818⟩,(R u28 Z1607 28),(R u108 Z2473 108)⟩,⟨⟨Z344,Z3661,Z344,Z344⟩,(R Z1041 u92 92),(R u101 Z1891 101),(R u100 Z2690 100)⟩,⟨⟨Z511,Z3873,Z511,Z511⟩,Z1213,(R u57 Z2070 57),Z2899⟩,⟨⟨Z707,Z3963,Z707,Z707⟩,Z1447,Z2329,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z901,(R Z4097 u60 60),Z901,Z901⟩,(R Z1658 u92 92),Z2574⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,(R u21 Z1080 21),(R u37 Z1915 37),Z2765⟩,⟨⟨(R u91 Z554 91),Z3897,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1229,(R Z2143 u44 44),(R u57 Z2921 57)⟩,⟨⟨Z736,Z3989,Z736,Z736⟩,Z1506,Z2353,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3519,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z934 u81 81),Z4127,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u100 Z1753 100),Z2620⟩,⟨⟨Z465,Z3769,Z465,Z465⟩,Z1129,(R u37 Z1971 37),Z2802⟩,⟨⟨(R u108 Z598 108),Z3922,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u28 Z1291 28),(R u108 Z2250 108),(R u121 Z2937 121)⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,Z1530,Z2375,(R (R u63 Z3232 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z804,Z4046,Z804,Z804⟩,(R u63 Z1569 63),(R Z2433 u127 127)⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨Z1012,(R Z4151 u60 60),Z1012,Z1012⟩,(R u108 (R u100 Z1855 100) 108),Z2678⟩,⟨⟨Z497,Z3828,Z497,Z497⟩,Z1187,Z2046,Z2862⟩,⟨⟨(R Z670 u69 69),Z3948,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1387 91),(R u37 Z2281 37),(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z87,Z3385,Z87,Z87⟩,⟨Z823,Z4082,Z823,Z823⟩,(R Z1630 u64 64),(R u57 Z2490 57)⟩,⟨⟨Z353,Z3668,Z353,Z353⟩,(R u21 Z1052 21),(R u101 Z1896 101),Z2695⟩,⟨⟨Z521,Z3877,Z521,Z521⟩,Z1217,(R u121 Z2096 121),Z2905⟩,⟨⟨Z713,Z3970,Z713,Z713⟩,(R u21 Z1461 21),Z2335,(R u108 Z3095 108)⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,⟨Z922,Z4114,Z922,Z922⟩,(R u37 (R u1 Z1678 1) 37),Z2588⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1086 21),(R u101 Z1937 101),Z2770⟩,⟨⟨Z560,Z3905,Z560,Z560⟩,Z1235,(R u108 Z2158 108),(R u57 Z2925 57)⟩,⟨⟨Z749,Z3999,Z749,Z749⟩,Z1512,Z2361,Z3183⟩⟩,⟨⟨⟨Z181,Z3525,Z181,Z181⟩,⟨(R Z957 u27 27),Z4131,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1765,Z2636⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u63 Z2811 63)⟩,⟨⟨(R Z612 u92 92),Z3927,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1313,(R u108 (R u100 Z2254 100) 108),(R u121 Z2942 121)⟩,⟨⟨Z782,Z4027,Z782,Z782⟩,Z1537,Z2383,(R (R u63 Z3236 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,Z4032,Z787,Z787⟩,Z1542,(R u63 Z2390 63)⟩,⟨⟨(R u100 Z186 100),Z3566,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u91 Z971 91),Z4137,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u100 Z1796 100),Z2645⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,(R u21 Z1145 21),(R u101 Z2000 101),(R u63 Z2823 63)⟩,⟨⟨(R Z643 u5 5),Z3933,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1336 u92 92),(R u108 (R u100 Z2260 100) 108),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,Z4068,Z809,Z809⟩,(R u91 Z1584 91),(R Z2457 u44 44)⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,⟨Z1022,(R Z4157 u60 60),Z1022,Z1022⟩,(R u108 (R u100 Z1864 100) 108),(R u100 Z2683 100)⟩,⟨⟨Z503,Z3833,Z503,Z503⟩,Z1193,(R u100 Z2054 100),(R Z2881 u64 64)⟩,⟨⟨Z687,Z3954,Z687,Z687⟩,(R (R u91 Z1392 91) u92 92),Z2299,Z2999⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4088,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1646,Z2547⟩,⟨⟨Z393,Z3708,Z393,Z393⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1222,Z2117,Z2910⟩,⟨⟨Z720,Z3976,Z720,Z720⟩,(R u85 Z1487 85),Z2343,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z155,Z3467,Z155,Z155⟩,⟨Z927,Z4119,Z927,Z927⟩,Z1712,Z2593⟩,⟨⟨(R u65 Z447 65),Z3758,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1107 85),Z1957,Z2791⟩,⟨⟨(R u28 Z573 28),Z3912,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u121 Z1268 121),(R Z2193 u44 44),(R u121 Z2930 121)⟩,⟨⟨Z766,Z4009,Z766,Z766⟩,Z1517,Z2368,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,Z4039,Z791,Z791⟩,Z1546,(R u63 Z2398 63)⟩,⟨⟨Z258,Z3587,Z258,Z258⟩,⟨Z981,Z4143,Z981,Z981⟩,(R u100 Z1801 100),Z2651⟩,⟨⟨Z484,Z3794,Z484,Z484⟩,(R u85 Z1166 85),Z2020,Z2838⟩,⟨⟨Z648,(R Z3937 u60 60),Z648,Z648⟩,(R Z1340 u92 92),(R u108 Z2265 108),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3331,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z814,Z4072,Z814,Z814⟩,(R u91 Z1596 91),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1038,Z4163,Z1038,Z1038⟩,(R u37 (R Z1888 u5 5) 37),(R u100 Z2687 100)⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,Z1201,Z2061,Z2887⟩,⟨⟨Z697,(R Z3958 u60 60),Z697,Z697⟩,(R u28 Z1408 28),(R u101 Z2317 101),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z897,Z4094,Z897,Z897⟩,(R Z1654 u92 92),Z2562⟩,⟨⟨Z403,Z3715,Z403,Z403⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u91 Z548 91),Z3886,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1226,(R Z2140 u44 44),(R u57 Z2916 57)⟩,⟨⟨Z724,Z3981,Z724,Z724⟩,Z1501,Z2347,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3508,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z931 u81 81),Z4124,(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1735 u36 36),Z2615⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,(R u85 Z1111 85),(R u37 Z1962 37),Z2796⟩,⟨⟨Z592,Z3918,Z592,Z592⟩,Z1288,(R u108 Z2201 108),(R u121 Z2934 121)⟩,⟨⟨Z774,Z4019,Z774,Z774⟩,Z1521,Z2372,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3313 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,Z4043,Z795,Z795⟩,(R u63 Z1557 63),Z2417⟩,⟨⟨Z284,Z3609,Z284,Z284⟩,⟨Z990,Z4148,Z990,Z990⟩,(R u108 (R u100 Z1846 100) 108),Z2675⟩,⟨⟨Z492,Z3825,Z492,Z492⟩,(R u85 Z1170 85),(R u100 Z2042 100),(R Z2856 u127 127)⟩,⟨⟨Z656,Z3943,Z656,Z656⟩,(R u91 Z1384 91),(R u108 (R u100 Z2269 100) 108),(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z819,(R Z4076 u60 60),Z819,Z819⟩,Z1609,(R u108 Z2474 108)⟩,⟨⟨Z346,Z3663,Z346,Z346⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z2691⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,Z1214,(R u57 Z2074 57),Z2900⟩,⟨⟨Z708,Z3964,Z708,Z708⟩,(R u21 Z1449 21),Z2330,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3446,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z903,(R Z4098 u60 60),Z903,Z903⟩,(R u37 (R u1 Z1666 1) 37),Z2580⟩,⟨⟨(R u1 Z408 1),Z3721,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2766⟩,⟨⟨(R u91 Z555 91),Z3900,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1230,(R u108 Z2147 108),(R u57 Z2922 57)⟩,⟨⟨Z746,Z3990,Z746,Z746⟩,Z1507,Z2354,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z178,Z3521,Z178,Z178⟩,⟨Z936,Z4128,Z936,Z936⟩,(R u100 Z1754 100),Z2627⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z2803⟩,⟨⟨(R u108 Z600 108),Z3923,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1294,(R u108 (R u100 Z2251 100) 108),(R u121 Z2938 121)⟩,⟨⟨Z779,Z4024,Z779,Z779⟩,Z1532,Z2376,(R (R u63 Z3233 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,(R Z4047 u60 60),Z805,Z805⟩,(R u63 Z1573 63),Z2435⟩,⟨⟨(R Z296 u69 69),Z3615,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1016,Z4152,Z1016,Z1016⟩,(R u108 (R u100 Z1858 100) 108),(R u100 Z2679 100)⟩,⟨⟨Z498,Z3829,Z498,Z498⟩,Z1189,(R u100 Z2049 100),Z2865⟩,⟨⟨Z671,Z3950,Z671,Z671⟩,(R (R u91 Z1388 91) u92 92),(R u37 Z2284 37),(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z825,Z4083,Z825,Z825⟩,Z1634,Z2511⟩,⟨⟨Z360,Z3670,Z360,Z360⟩,(R u21 Z1053 21),(R u101 Z1898 101),Z2700⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,Z1218,(R u121 Z2100 121),Z2906⟩,⟨⟨Z715,Z3971,Z715,Z715⟩,(R u21 Z1467 21),Z2336,(R Z3100 u92 92)⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨Z923,Z4115,Z923,Z923⟩,(R u101 (R u65 Z1692 65) 101),Z2589⟩,⟨⟨(R u65 Z437 65),Z3735,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2771⟩,⟨⟨Z565,Z3907,Z565,Z565⟩,(R u57 Z1242 57),Z2168,(R u57 Z2926 57)⟩,⟨⟨Z751,Z4001,Z751,Z751⟩,Z1513,Z2362,Z3186⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3546,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u91 Z967 91),Z4133,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1782,Z2639⟩,⟨⟨Z473,Z3782,Z473,Z473⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2812⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,Z1319,(R u108 Z2255 108),(R u121 Z2943 121)⟩,⟨⟨Z783,Z4028,Z783,Z783⟩,Z1538,(R u63 Z2385 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z788,Z4035,Z788,Z788⟩,Z1543,(R u63 Z2392 63)⟩,⟨⟨(R u100 Z187 100),Z3569,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z972,(R Z4138 u60 60),Z972,Z972⟩,(R u100 Z1797 100),Z2646⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,(R u85 Z1156 85),Z2009,(R u63 Z2824 63)⟩,⟨⟨(R Z644 u5 5),Z3934,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1337 u92 92),(R u108 Z2261 108),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z4069,Z811,Z811⟩,(R u91 Z1585 91),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z323 u5 5),Z3632,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1028,Z4158,Z1028,Z1028⟩,(R u100 Z1867 100),Z2684⟩,⟨⟨Z504,Z3835,Z504,Z504⟩,Z1196,(R u100 Z2055 100),(R Z2883 u64 64)⟩,⟨⟨Z692,Z3955,Z692,Z692⟩,(R u91 Z1393 91),(R u101 Z2304 101),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3424,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4090,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1647,Z2553⟩,⟨⟨Z400,Z3710,Z400,Z400⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z543,Z3883,Z543,Z543⟩,Z1223,Z2135,Z2911⟩,⟨⟨Z721,Z3977,Z721,Z721⟩,(R u85 Z1488 85),Z2344,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,⟨Z928,Z4120,Z928,Z928⟩,Z1729,Z2594⟩,⟨⟨(R u65 Z450 65),Z3759,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2792⟩,⟨⟨(R u28 Z577 28),Z3913,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u121 Z1271 121),(R Z2194 u44 44),(R u121 Z2931 121)⟩,⟨⟨Z771,(R Z4011 u60 60),Z771,Z771⟩,Z1518,Z2369,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,Z4040,Z792,Z792⟩,Z1548,(R u63 Z2399 63)⟩,⟨⟨Z261,Z3598,Z261,Z261⟩,⟨(R u91 Z982 91),Z4144,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1808,Z2654⟩,⟨⟨Z486,Z3816,Z486,Z486⟩,(R u85 Z1167 85),Z2025,Z2839⟩,⟨⟨Z650,Z3938,Z650,Z650⟩,(R u91 Z1378 91),(R u108 (R u100 Z2266 100) 108),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z815,Z4073,Z815,Z815⟩,(R Z1603 u127 127),(R u108 Z2462 108)⟩,⟨⟨Z335,Z3649,Z335,Z335⟩,⟨(R Z1039 u92 92),(R Z4165 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1889 101),Z2688⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,Z1202,Z2064,Z2888⟩,⟨⟨Z701,Z3959,Z701,Z701⟩,(R u28 Z1411 28),(R u101 Z2320 101),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,Z4095,Z898,Z898⟩,(R Z1655 u92 92),Z2563⟩,⟨⟨Z404,Z3716,Z404,Z404⟩,Z1076,(R u37 Z1912 37),Z2753⟩,⟨⟨(R u91 Z550 91),Z3895,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1227,(R Z2141 u44 44),(R u57 Z2917 57)⟩,⟨⟨Z725,Z3983,Z725,Z725⟩,Z1503,Z2348,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z175,Z3515,Z175,Z175⟩,⟨(R Z932 u81 81),Z4125,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u100 Z1750 100),Z2616⟩,⟨⟨Z462,Z3763,Z462,Z462⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z2797⟩,⟨⟨Z593,Z3919,Z593,Z593⟩,(R u28 Z1289 28),(R u108 Z2205 108),(R u121 Z2935 121)⟩,⟨⟨Z775,Z4020,Z775,Z775⟩,Z1527,Z2373,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3314 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z4044,Z796,Z796⟩,(R u63 Z1562 63),(R Z2429 u127 127)⟩,⟨⟨Z287,Z3611,Z287,Z287⟩,⟨(R u28 Z997 28),Z4149,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u108 (R u100 Z1852 100) 108),(R u100 Z2676 100)⟩,⟨⟨Z495,Z3826,Z495,Z495⟩,Z1180,(R u100 Z2043 100),(R Z2858 u127 127)⟩,⟨⟨Z660,Z3944,Z660,Z660⟩,(R u91 Z1385 91),(R u108 Z2272 108),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z820,Z4077,Z820,Z820⟩,(R u28 Z1611 28),Z2485⟩,⟨⟨(R Z349 u69 69),Z3665,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1049 21),(R u101 Z1894 101),(R u100 Z2692 100)⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,Z1215,(R u57 Z2076 57),Z2901⟩,⟨⟨Z710,Z3966,Z710,Z710⟩,(R u21 Z1455 21),Z2332,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4099,Z920,Z920⟩,(R u37 (R u1 Z1672 1) 37),Z2586⟩,⟨⟨(R u1 Z417 1),Z3722,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1082 21),(R u101 Z1935 101),Z2767⟩,⟨⟨(R u91 Z557 91),Z3901,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1231,(R u108 Z2154 108),(R u57 Z2923 57)⟩,⟨⟨Z747,Z3995,Z747,Z747⟩,Z1510,Z2356,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z179,Z3522,Z179,Z179⟩,⟨Z943,Z4129,Z943,Z943⟩,Z1758,Z2630⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2804⟩,⟨⟨(R u108 Z604 108),Z3925,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u28 Z1300 28),(R u108 Z2252 108),(R u121 Z2939 121)⟩,⟨⟨Z780,Z4025,Z780,Z780⟩,Z1533,Z2377,(R (R u63 Z3234 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,Z4048,Z806,Z806⟩,(R Z1574 u27 27),Z2437⟩,⟨⟨(R Z297 u69 69),Z3616,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1018,Z4154,Z1018,Z1018⟩,(R u108 (R u100 Z1859 100) 108),Z2680⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,Z1190,(R u100 Z2050 100),Z2869⟩,⟨⟨Z678,Z3951,Z678,Z678⟩,(R (R u91 Z1389 91) u92 92),(R u37 Z2285 37),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z826,Z4084,Z826,Z826⟩,Z1636,(R u121 Z2516 121)⟩,⟨⟨Z363,Z3689,Z363,Z363⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z530,Z3879,Z530,Z530⟩,Z1219,(R u121 Z2106 121),Z2907⟩,⟨⟨Z717,Z3972,Z717,Z717⟩,(R u85 Z1475 85),Z2340,Z3105⟩⟩,⟨⟨⟨Z146,Z3458,Z146,Z146⟩,⟨Z924,Z4116,Z924,Z924⟩,(R u101 (R u65 Z1698 65) 101),Z2590⟩,⟨⟨(R u65 Z441 65),Z3742,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2776⟩,⟨⟨Z566,Z3908,Z566,Z566⟩,(R u57 Z1245 57),Z2170,(R u57 Z2927 57)⟩,⟨⟨Z756,Z4003,Z756,Z756⟩,Z1514,Z2365,Z3188⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3550,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z968,Z4134,Z968,Z968⟩,Z1785,Z2641⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2813⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,Z1320,(R u108 (R u100 Z2257 100) 108),(R u121 Z2944 121)⟩,⟨⟨Z784,Z4029,Z784,Z784⟩,Z1539,Z2387,Z3301⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
