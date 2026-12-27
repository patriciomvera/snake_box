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
private def s1882774 : Store4 := (node (node (node (node (node (lf 155653) (lf 1108016365787996358) (lf 123155772080156) (lf 155653)) (node (lf 86441664369572614550798350) (lf 2056439) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8120606745) (lf 3326211) (lf 8120606745) (lf 8120606745)) (node (lf 1744981) (lf 3318163) (lf 1744981) (lf 1744981))) (node (node (lf 82208726765350394861289480) (lf 16175145189) (lf 1753174) (lf 82208726765350394861289480)) (node (lf 106113677893785) (lf 2023543) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 3326235) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101239449) (lf 3359091) (lf 15101239449) (lf 15101239449))) (node (node (lf 46732801122309) (lf 1957999) (lf 125356405981236) (lf 46732801122309)) (node (lf 127555161366664) (lf 1024123) (lf 127555161366664) (lf 127555161366664)) (node (lf 1613893) (lf 3178813) (lf 1613893) (lf 1613893)) (node (lf 68725718556701) (lf 3506557) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 14429708439) (lf 9445818464107210014928) (lf 126458870415456) (lf 14429708439)) (node (lf 1482805) (lf 1720442135247568958) (lf 1482805) (lf 1482805)) (node (lf 7315497029) (lf 3260747) (lf 7315497029) (lf 7315497029)) (node (lf 194620404039779) (lf 98966247473176) (lf 194620404039779) (lf 194620404039779)))) (node (node (node (lf 2483200005) (lf 66528037642343) (lf 138548935098396) (lf 2483200005)) (node (lf 53328528793617) (lf 8389566565) (lf 53328528793617) (lf 53328528793617)) (node (lf 8120508441) (lf 3383707) (lf 8120508441) (lf 8120508441)) (node (lf 12544308434414017740820) (lf 3490145) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 1543675923) (lf 15638241449) (lf 1966192) (lf 1543675923)) (node (lf 8264866511433774596240) (lf 974935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592303) (lf 3244321) (lf 4362592303) (lf 4362592303)) (node (lf 1843353) (lf 3408249) (lf 1843353) (lf 1843353))) (node (node (lf 117110136316053) (lf 7449927759) (lf 138550545711156) (lf 117110136316053)) (node (lf 4228259887) (lf 1007675) (lf 4228259887) (lf 4228259887)) (node (lf 15369674949) (lf 3350935) (lf 15369674949) (lf 15369674949)) (node (lf 6510338135) (lf 3441023) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268893333) (lf 9445818464106941382832) (lf 131956697071716) (lf 10268893333)) (node (lf 16376103093) (lf 141304224751809) (lf 16376103093) (lf 16376103093)) (node (lf 15906480269) (lf 3375445) (lf 15906480269) (lf 15906480269)) (node (lf 107598678076773038304280612) (lf 123155503644696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)))) (node (node (node (lf 4764917767) (lf 66528037642281) (lf 117658348077086) (lf 4764917767)) (node (lf 53330676293661) (lf 16980582645) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 3178773) (lf 1548349) (lf 1548349)) (node (lf 12618104422856248672278) (lf 3375461) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 29139004465171) (lf 16712016041) (lf 117659019165736) (lf 29139004465171)) (node (lf 1384489) (lf 2040055) (lf 1384489) (lf 1384489)) (node (lf 11732417495893935505438) (lf 3195179) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810525) (lf 3506553) (lf 1810525) (lf 1810525))) (node (node (lf 47830433718291) (lf 1974385) (lf 136352327729216) (lf 47830433718291)) (node (lf 1450033) (lf 14020088513050675347516) (lf 1450033) (lf 1450033)) (node (lf 1468229558850871302) (lf 3522881) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 6376054863) (lf 85771570872336) (lf 6376054863) (lf 6376054863))) (node (node (lf 1286173) (lf 1007735) (lf 1286173) (lf 1286173)) (node (lf 2015422) (lf 1157563659344150720) (lf 2015422) (lf 2015422)) (node (lf 5302181903) (lf 3359063) (lf 5302181903) (lf 5302181903)) (node (lf 134155989721284) (lf 136349643374616) (lf 134155989721284) (lf 134155989721284)))) (node (node (node (lf 13691486349) (lf 132506789404841) (lf 1376296) (lf 13691486349)) (node (lf 106113677910173) (lf 16980549813) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570745373) (lf 3326231) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711950551) (lf 3285391) (lf 16711950551) (lf 16711950551))) (node (node (lf 46732801155093) (lf 68727060930605) (lf 105565196386356) (lf 46732801155093)) (node (lf 15570698409) (lf 2039929) (lf 15570698409) (lf 15570698409)) (node (lf 35738356260897) (lf 3309875) (lf 35738356260897) (lf 35738356260897)) (node (lf 68725987057749) (lf 3375485) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 47830836371463) (lf 13577312605488510992432) (lf 125358687682646) (lf 47830836371463)) (node (lf 62126769446929) (lf 9335178535360133824700) (lf 62126769446929) (lf 62126769446929)) (node (lf 1613961) (lf 3227975) (lf 1613961) (lf 1613961)) (node (lf 1585320401457348640) (lf 125353990062096) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1302559) (lf 1007699) (lf 1302559) (lf 1302559)) (node (lf 4362510361) (lf 3227907) (lf 4362510361) (lf 4362510361)) (node (lf 12396716465226540220432) (lf 3539287) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 108203214782563847118798918) (lf 92369446043676) (lf 108203214782563847118798918) (lf 108203214782563847118798918))))) (node (node (node (node (lf 141838207991812) (lf 1908841) (lf 125354795368476) (lf 141838207991812)) (node (lf 1318945) (lf 8389599349) (lf 1318945) (lf 1318945)) (node (lf 4362412057) (lf 3350935) (lf 4362412057) (lf 4362412057)) (node (lf 12544308438262509879364) (lf 3375457) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 82209907429028706310520840) (lf 132506789388457) (lf 1835104) (lf 82209907429028706310520840)) (node (lf 123705863938201) (lf 991351) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971869) (lf 3359007) (lf 139100905971869) (lf 139100905971869)) (node (lf 2040021) (lf 3391859) (lf 2040021) (lf 2040021))) (node (node (lf 83417800140907063963435012) (lf 7584211047) (lf 126455917625396) (lf 83417800140907063963435012)) (node (lf 163831125229612) (lf 8389615707) (lf 163831125229612) (lf 163831125229612)) (node (lf 55531042086981) (lf 3211583) (lf 55531042086981) (lf 55531042086981)) (node (lf 105181121531399715726917660) (lf 3359103) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 117658348617879) (lf 9445818464107210014896) (lf 136354475212896) (lf 117658348617879)) (node (lf 33538661834773) (lf 1720439936224313406) (lf 33538661834773) (lf 33538661834773)) (node (lf 7315628109) (lf 3293515) (lf 7315628109) (lf 7315628109)) (node (lf 1876069) (lf 105563317338136) (lf 1876069) (lf 1876069)))) (node (node (node (lf 4630683653) (lf 66527500754985) (lf 1294366) (lf 4630683653)) (node (lf 53330676293663) (lf 8389566549) (lf 53330676293663) (lf 53330676293663)) (node (lf 1405158271601672216) (lf 3244303) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 12544308438262509764628) (lf 3514795) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 3422740499) (lf 16712081641) (lf 2031736) (lf 3422740499)) (node (lf 55528088969221) (lf 7986798679) (lf 55528088969221) (lf 55528088969221)) (node (lf 4362592287) (lf 3227943) (lf 4362592287) (lf 4362592287)) (node (lf 2039961) (lf 3424633) (lf 2039961) (lf 2039961))) (node (node (lf 117110136348821) (lf 7449927727) (lf 123158187999296) (lf 117110136348821)) (node (lf 7449485359) (lf 2072701) (lf 7449485359) (lf 7449485359)) (node (lf 1630279) (lf 3375425) (lf 1630279) (lf 1630279)) (node (lf 53332690001951) (lf 3506559) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10268876937) (lf 974965) (lf 138553766936676) (lf 10268876937)) (node (lf 134153036538004) (lf 141304224686273) (lf 134153036538004) (lf 134153036538004)) (node (lf 5436465223) (lf 3391829) (lf 5436465223) (lf 5436465223)) (node (lf 107598678058756990325784612) (lf 125354526933016) (lf 107598678058756990325784612) (lf 107598678058756990325784612)))) (node (node (node (lf 10268844169) (lf 132506789404901) (lf 123155906297886) (lf 10268844169)) (node (lf 53330676293657) (lf 16712114405) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 3211543) (lf 68723570860061) (lf 68723570860061)) (node (lf 12618104419007622332438) (lf 3391845) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 46732801122323) (lf 1941613) (lf 125355600674856) (lf 46732801122323)) (node (lf 3288670247) (lf 16577781975) (lf 3288670247) (lf 3288670247)) (node (lf 12953575583) (lf 3244331) (lf 12953575583) (lf 12953575583)) (node (lf 53332555817045) (lf 3539321) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 47830836387863) (lf 62129856946257) (lf 138551351017536) (lf 47830836387863)) (node (lf 26941055115281) (lf 14020088513050675216444) (lf 26941055115281) (lf 26941055115281)) (node (lf 15503909063) (lf 3547567) (lf 15503909063) (lf 15503909063)) (node (lf 6376054815) (lf 86871082516496) (lf 6376054815) (lf 6376054815))) (node (node (lf 33537051025429) (lf 974931) (lf 33537051025429) (lf 33537051025429)) (node (lf 16510337174) (lf 3162371) (lf 16510337174) (lf 16510337174)) (node (lf 16040714439) (lf 3408215) (lf 16040714439) (lf 16040714439)) (node (lf 134156258156740) (lf 138548666662936) (lf 134156258156740) (lf 134156258156740)))) (node (node (node (lf 9961593105863934074886) (lf 16712016103) (lf 1474612) (lf 9961593105863934074886)) (node (lf 123705863954585) (lf 16443547861) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 3244315) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2040023) (lf 3342703) (lf 2040023) (lf 2040023))) (node (node (lf 29139004465157) (lf 139104396091621) (lf 116560312827956) (lf 29139004465157)) (node (lf 127555161366664) (lf 1693419988264583272) (lf 127555161366664) (lf 127555161366664)) (node (lf 11806208975238779502624) (lf 3391797) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332555767837) (lf 3391869) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 10256524826167014998022) (lf 13577312605488242360368) (lf 126458199326806) (lf 10256524826167014998022)) (node (lf 132504104607913) (lf 8255299647) (lf 132504104607913) (lf 132504104607913)) (node (lf 181425459019852) (lf 3162443) (lf 181425459019852) (lf 181425459019852)) (node (lf 12986944728738600452128) (lf 126453501706256) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 34636831121431) (lf 1007667) (lf 34636831121431) (lf 34636831121431)) (node (lf 8120705077) (lf 3252619) (lf 8120705077) (lf 8120705077)) (node (lf 16174948497) (lf 3391835) (lf 16174948497) (lf 16174948497)) (node (lf 108203214782563847118798886) (lf 98966515908636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))))) (node (node (node (node (lf 1409359877) (lf 62129454243941) (lf 126454307012636) (lf 1409359877)) (node (lf 53328528793629) (lf 8121131109) (lf 53328528793629) (lf 53328528793629)) (node (lf 8120705065) (lf 3449251) (lf 8120705065) (lf 8120705065)) (node (lf 12544200348022960848916) (lf 3408225) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 7674638256168252850312) (lf 16712016101) (lf 1867876) (lf 7674638256168252850312)) (node (lf 123708011454621) (lf 8121147479) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 3440927) (lf 1564735) (lf 1564735)) (node (lf 1745049) (lf 3252619) (lf 1745049) (lf 1745049))) (node (node (lf 99516339658901) (lf 7584211023) (lf 131953475846196) (lf 99516339658901)) (node (lf 4094009381) (lf 8389615675) (lf 4094009381) (lf 4094009381)) (node (lf 55531042021381) (lf 3244351) (lf 55531042021381) (lf 55531042021381)) (node (lf 105181121517887267174711324) (lf 3383707) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 1253401) (lf 8892402629997261095088) (lf 138553498501216) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 141304224751857) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15906513101) (lf 3342667) (lf 15906513101) (lf 15906513101)) (node (lf 59930162520133) (lf 116558433779736) (lf 59930162520133) (lf 59930162520133)))) (node (node (node (lf 4630814725) (lf 66528037642341) (lf 92369580261406) (lf 4630814725)) (node (lf 53328528777241) (lf 7852564565) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228358203) (lf 3326223) (lf 4228358203) (lf 4228358203)) (node (lf 1761367) (lf 3539297) (lf 1761367) (lf 1761367))) (node (node (lf 1220629) (lf 136905372803241) (lf 2064508) (lf 1220629)) (node (lf 55528894341157) (lf 16712130791) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 3522857) (lf 4228341791) (lf 4228341791)) (node (lf 1117015867253227672) (lf 3449251) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 116558702772373) (lf 13503521126143398363182) (lf 125357211287616) (lf 116558702772373)) (node (lf 7449468967) (lf 68727732019293) (lf 7449468967) (lf 7449468967)) (node (lf 56630687948871) (lf 3408193) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338079) (lf 3539327) (lf 6510338079) (lf 6510338079))) (node (node (lf 720660063086346376) (lf 1007733) (lf 138553901154406) (lf 720660063086346376)) (node (lf 16376045716) (lf 141303956250817) (lf 16376045716) (lf 16376045716)) (node (lf 7449747535) (lf 3424597) (lf 7449747535) (lf 7449747535)) (node (lf 134156258181349) (lf 126454038577176) (lf 134156258181349) (lf 134156258181349)))) (node (node (node (lf 11342585993) (lf 15638257893) (lf 125354929586206) (lf 11342585993)) (node (lf 87045020344130017658339344) (lf 16712114357) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311925) (lf 3227927) (lf 68723839311925) (lf 68723839311925)) (node (lf 14430036119) (lf 3359079) (lf 14430036119) (lf 14430036119))) (node (node (lf 46731190542357) (lf 68727060930661) (lf 126455112319016) (lf 46731190542357)) (node (lf 89464347790445215167578120) (lf 2023655) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12886466718) (lf 3309867) (lf 12886466718) (lf 12886466718)) (node (lf 68725718605909) (lf 3187075) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 47830433718279) (lf 62129856913489) (lf 126458065109076) (lf 47830433718279)) (node (lf 35737416605713) (lf 141304224653501) (lf 35737416605713) (lf 35737416605713)) (node (lf 13356277897) (lf 3227973) (lf 13356277897) (lf 13356277897)) (node (lf 1843297) (lf 92368640737296) (lf 1843297) (lf 1843297))) (node (node (lf 51129237069845) (lf 974899) (lf 51129237069845) (lf 51129237069845)) (node (lf 2015382) (lf 3187075) (lf 2015382) (lf 2015382)) (node (lf 16040714383) (lf 3424599) (lf 16040714383) (lf 16040714383)) (node (lf 61029808365639) (lf 86871887822876) (lf 61029808365639) (lf 61029808365639)))) (node (node (node (lf 13825720463) (lf 136904835915945) (lf 1572928) (lf 13825720463)) (node (lf 123708011454623) (lf 16443547829) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138589) (lf 3277083) (lf 106115557138589) (lf 106115557138589)) (node (lf 1761433) (lf 3457393) (lf 1761433) (lf 1761433))) (node (node (lf 46731190509573) (lf 138554573168844) (lf 117659824472116) (lf 46731190509573)) (node (lf 15570641032) (lf 1153058410315284712) (lf 15570641032) (lf 15570641032)) (node (lf 869299194305052832) (lf 3506485) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 68725987057693) (lf 3416479) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10671562903) (lf 141303419363565) (lf 136353804124246) (lf 10671562903)) (node (lf 132504104607889) (lf 1720442135784570974) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241787981) (lf 3195211) (lf 6241787981) (lf 6241787981)) (node (lf 1585320401457250336) (lf 136349106503696) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 34636696838159) (lf 111830139851395718072385586) (lf 34636696838159) (lf 34636696838159)) (node (lf 3557105689) (lf 3293443) (lf 3557105689) (lf 3557105689)) (node (lf 5839167571) (lf 3178845) (lf 5839167571) (lf 5839167571)) (node (lf 135255904026855) (lf 105563585773596) (lf 135255904026855) (lf 135255904026855))))) (node (node (node (node (lf 1409392645) (lf 66527500755045) (lf 136349911810076) (lf 1409392645)) (node (lf 53328528793625) (lf 8121131093) (lf 53328528793625) (lf 53328528793625)) (node (lf 8120705049) (lf 3547567) (lf 8120705049) (lf 8120705049)) (node (lf 12544308438262509879316) (lf 3440993) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 7674638256168252833928) (lf 136904835899561) (lf 1884262) (lf 7674638256168252833928)) (node (lf 106113677861009) (lf 974951) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 3522847) (lf 4362592315) (lf 4362592315)) (node (lf 2040033) (lf 3375481) (lf 2040033) (lf 2040033))) (node (node (lf 117108525703317) (lf 7584210991) (lf 136351522422836) (lf 117108525703317)) (node (lf 7315365933) (lf 1007707) (lf 7315365933) (lf 7315365933)) (node (lf 1459221259950268420) (lf 3309887) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 6510338139) (lf 3408255) (lf 6510338139) (lf 6510338139))) (node (node (lf 18143619768341) (lf 9445818464107209818288) (lf 126459138850916) (lf 18143619768341)) (node (lf 12617949332) (lf 141304224751841) (lf 12617949332) (lf 12617949332)) (node (lf 15906480325) (lf 3211601) (lf 15906480325) (lf 15906480325)) (node (lf 107598678076773038304280644) (lf 117657945423896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)))) (node (node (node (lf 1543626759) (lf 66527500738601) (lf 98966650126366) (lf 1543626759)) (node (lf 53328528777233) (lf 7852433461) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228341811) (lf 3522833) (lf 4228341811) (lf 4228341811)) (node (lf 12618104422856248672326) (lf 3309923) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 46730922074131) (lf 16175145129) (lf 98967321215016) (lf 46730922074131)) (node (lf 1324083581899038726) (lf 16712130775) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 4228243487) (lf 3162411) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 3473785) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1237015) (lf 16108085454) (lf 131954281152576) (lf 1237015)) (node (lf 7449600047) (lf 14020088513050675347548) (lf 7449600047) (lf 7449600047)) (node (lf 56630687883271) (lf 3506497) (lf 56630687883271) (lf 56630687883271)) (node (lf 6376087639) (lf 83572547584016) (lf 6376087639) (lf 6376087639))) (node (node (lf 10404369013426366930962) (lf 958547) (lf 138555109113976) (lf 10404369013426366930962)) (node (lf 1556630) (lf 1157563659344281824) (lf 1556630) (lf 1556630)) (node (lf 7449731143) (lf 3490133) (lf 7449731143) (lf 7449731143)) (node (lf 129757943210180) (lf 131951596797976) (lf 129757943210180) (lf 129757943210180)))) (node (node (node (lf 11342651529) (lf 128108608659625) (lf 126454441230366) (lf 11342651529)) (node (lf 88521357631641) (lf 16980549861) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810909) (lf 3293463) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843415) (lf 3506535) (lf 1843415) (lf 1843415))) (node (node (lf 46730922074117) (lf 68727060930637) (lf 131952670539816) (lf 46730922074117)) (node (lf 11812544648) (lf 2023639) (lf 11812544648) (lf 11812544648)) (node (lf 1581121) (lf 3326251) (lf 1581121) (lf 1581121)) (node (lf 53332555767885) (lf 3219847) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 47830836371475) (lf 62129856716849) (lf 136353669906516) (lf 47830836371475)) (node (lf 62126769446957) (lf 9445872513900345000124) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630345) (lf 3211591) (lf 1630345) (lf 1630345)) (node (lf 1585320401457348688) (lf 98965710602256) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 33537319477269) (lf 1007715) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362510377) (lf 3195139) (lf 4362510377) (lf 4362510377)) (node (lf 1712209) (lf 3490135) (lf 1712209) (lf 1712209)) (node (lf 61029808136231) (lf 1277980) (lf 61029808136231) (lf 61029808136231)))) (node (node (node (lf 44533509398543) (lf 15638257833) (lf 1736788) (lf 44533509398543)) (node (lf 88521223381137) (lf 16443416757) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472885) (lf 3293467) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711868569) (lf 3482023) (lf 16711868569) (lf 16711868569))) (node (node (lf 46732801187861) (lf 138554371768524) (lf 123157382692916) (lf 46732801187861)) (node (lf 127555161366664) (lf 2056315) (lf 127555161366664) (lf 127555161366664)) (node (lf 1153027620231151776) (lf 3227961) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68725718556749) (lf 3441021) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 14429659287) (lf 132507192107185) (lf 125359358771296) (lf 14429659287)) (node (lf 1378133375302656018) (lf 1720442135784439870) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 6241755205) (lf 3244363) (lf 6241755205) (lf 6241755205)) (node (lf 6913040483) (lf 1245208) (lf 6913040483) (lf 6913040483))) (node (node (lf 86441664369572614550798358) (lf 2023669) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120606761) (lf 3318163) (lf 8120606761) (lf 8120606761)) (node (lf 6107603027) (lf 3277149) (lf 6107603027) (lf 6107603027)) (node (lf 135255501365446) (lf 116558702215196) (lf 135255501365446) (lf 135255501365446))))))
set_option maxRecDepth 65536 in
private def p1882774 : Prog := (q (q (q (q (q (q (q (q (q (w 0x642238c2c105bd 0x9e416f447382fa 0xef41c9427384e6 0x11d608e80ea8727) (w 0xeea23bc3c506e1 0x11e61c283bb877a 0xf0a23dc1d9059e 0x69422b447d878a)) (q (w 0x68c1f244578356 0x118a22bc45707e2 0xfa2231c1ab0352 0x11fe23183f1034e) (w 0x12061e183c5074d 0x120e1b883c506d1 0xf0c242c3c50705 0xc241d0827c8787))) (q (q (w 0x121e1de836a8743 0x12141b84489870a 0x7fa245c18f090b 0xe220a9c1530566) (w 0xb0416e42b38716 0x12361d6836c8713 0x117a247c1a90895 0xc4c02d4491840e)) (q (w 0xfec02483fe8627 0xbfe17f83168927 0x56c19a838106c5 0x9bc0c543178186) (w 0xc0c19b4185830a 0xe9418a418b8186 0x114023843a84df 0xc0c18c40478926)))) (q (q (q (w 0xc661de833a862b 0xcde0ce81ab08b9 0xcee1f7820d07d5 0x3aa100c2b50401) (w 0xe2c1b7443b8246 0x28c04b841286df 0x28e1d683aa812f 0xe52249c4870751)) (q (w 0xb1c16f4395878a 0x125e13d82de892b 0x126605e822f0851 0xaea19ac3350185) (w 0xadc07a449b8926 0x10ee14c843a893b 0xb4a24fc3ad077d 0x5240f844a18582))) (q (q (w 0x12960e4818e8947 0xbe21d6c3ad06e9 0x56c001835f074a 0x11e623c82d2894f) (w 0x1292254c3a506bd 0xf0c16f44a58552 0xc0618183008957 0xdda181c4770771)) (q (w 0xafc16f43778716 0x4e4238438b824a 0xee41e481d905a6 0xdd418483050706) (w 0x5f4154818f06e2 0x4e60dc828b0582 0xaf2184c2c1059d 0x122c0ec4371852a))))) (q (q (q (q (w 0xee623c81d886eb 0x61423cc48d077d 0x7c41198141059e 0xa0a0c28b03da) (w 0x61a0c2c2fb05f2 0x98217cc30506da 0x59411f426182ee 0x10420b2c26304d2)) (q (w 0xe6a11fc1c9039a 0x58416742638316 0x9a6183832c82c3 0x61a17dc3330185) (w 0x3ca182c2cf08f2 0xd7c0ad43078266 0xcce1cf839c865b 0xaf21afc2e50579))) (q (q (w 0xa1b6c29105d2 0x4f2179c2f505e6 0x6ec0ec42f58266 0x4e60e481388737) (w 0xee21cec1c90861 0x8d4167439f810a 0x936131824c8823 0x59e0f8816703d9)) (q (w 0x98e0e9812b05bd 0x666099819900c5 0x61a23cc24305b9 0x664078448b8382) (w 0x120c0c3419981ea 0x86c15e448388e6 0x6661588198891b 0xc5a0b9c173049d)))) (q (q (q (w 0x11fa124c2490496 0x90c0fc424f83aa 0x966121825883f3 0xb4224ec05f0939) (w 0x127c1d544ad846a 0xa0c16082bb05a6 0x127e23b83a68757 0x12be15181c10755)) (q (w 0x642240c4810575 0x127e0be82bb093e 0x1206151848108e1 0x124e15d8493030d) (w 0x12c622a817d08b5 0xfd41de836b0915 0x120415d81d30752 0xdae152828702fa))) (q (q (w 0x127e14382a5093d 0xa00cc1690031 0x83c23441698602 0xaa413143018422) (w 0x11a60ef81fa84c7 0x122a259c2b501e5 0x126e143817d0936 0xb8c25ac12501dd)) (q (w 0x12e608880e6896f 0xd4224dc2a50935 0x754247435186a6 0x12f6032824e8977) (w 0x12fe141817d0915 0x80c10781410849 0x12420f849b0382 0x12ba0a0c0ed005a)))))) (q (q (q (q (q (w 0xa7c212841f041e 0xfdc1608141053a 0x44408f811d085a 0xdaa0a0c49d0842) (w 0x107c092820f00ba 0x3d4078842d084a 0xa7414f802d008a 0x3a4073827f0532)) (q (w 0x12f424e84210282 0x6642154141883a 0x10740a083df0212 0x414081824e8283) (w 0xa0c24041418282 0xa3c01f848a8333 0xdae0be8482849f 0xc9a077c13301dd))) (q (q (w 0x424223432786a6 0x3f41f8444787c2 0x69c223c44701fe 0xd520a0c1410352) (w 0x12060a3815b0952 0x3b2241c29501d1 0xac41b8448b852a 0x11d6022847486e3)) (q (w 0xb7a14dc29b0945 0xa8c1d544a38546 0xc1614583048757 0xa17ec2fd0005) (w 0xcbc061400385ee 0x30e19880c285ef 0x56a06fc33901bd 0xd740ad432f86b6)))) (q (q (q (w 0xce61b0815a8663 0x56a1adc36302b5 0xdec0d7415b86ca 0x7861c781e0835f) (w 0xc8a13ec3a304f9 0xef40d74323878a 0x9f61de827c835f 0xbda187c353061d)) (q (w 0xed419742f7876a 0xe1db8002865f 0xcc2061c3b70185 0xe941954331876e) (w 0xcfe1d2833e8657 0xd621a9c3a506a9 0xe6419c4355874a 0xc7e1c0831e8673))) (q (q (w 0xd6a17ec38105f9 0xd2418643598702 0xc861a48320861b 0x7fa144c2890959) (w 0x90c25b4349856a 0x1114121844286b7 0xd86092813c86bb 0xc1a1b1c1c70929)) (q (w 0x60a030c2b700c2 0x71c0ec42b78366 0x9cc0c341c78366 0xe141c1848708fa) (w 0x7941d0430783b2 0x7e60ef81f886cb 0x46a096c12d05bd 0x32c171411b8682))))) (q (q (q (q (w 0x47420440c98192 0x47c0754341823e 0x47c074437b8532 0x128a1c7c2990703) (w 0x79a093c1270592 0x77c1d0416382c6 0xe6608f842c83cf 0x9821d1c12505bd)) (q (w 0xb82130c2410466 0x3aa138c2e304e2 0x12e14f811d0096 0x734170c2c10771) (w 0xade0bf82b685c7 0x39a1d2c1b903b1 0x47407443b5823a 0x12240c343b787ee))) (q (q (w 0xb721e2c1d9077b 0x10ea1e1c1d90786 0x2441cd443b808a 0x124e0be84928913) (w 0x12160ec84850321 0x10de219820d086d 0x93c08b82790771 0x7641c28487051e)) (q (w 0x90c13841178372 0x9e609581cd049f 0x11ca24ac29f01d5 0x5dc13342ab8556) (w 0x12ac0ec41778466 0x9940bd80a884cf 0xa9c23c40a9827a 0x128e15882bc88f3)))) (q (q (q (w 0x10321b5c2a906d5 0x1861ce81cd00c2 0x12121cec1c90911 0x2020e5c1cb010a) (w 0x8ec0f644898106 0x7e610281f88953 0x3b21afc29106bd 0x3b2255c049053e)) (q (w 0xad407844ad853a 0x6e4160847a896f 0xb041e144bd8516 0x1040b444c18372) (w 0x4c03644c38066 0x131610b83488027 0x131e16081c905b9 0xaf2264c01700d9))) (q (q (w 0x712265c2b10462 0xab40fe41c582ba 0x124e1528492899b 0x1062267c29901d1) (w 0xa9c0fc44d1820a 0x131e15484c683f3 0x119a249c2870925 0x56a269c20b041e)) (q (w 0xd7a26ac1b3036e 0x8b4251435f845a 0x129e0a684a689af 0xaae155818f00a2) (w 0x121c0df81610305 0xc4402141618776 0x23c1fa404385e6 0x2241e8408f87a6))))))) (q (q (q (q (q (q (w 0xb72047c08f010a 0x762179c2c7039e 0x125a0aec1dd02ba 0x3540bc427584ea) (w 0xc46198831706ce 0x7740ae825702da 0x13540ed43d38196 0x35c12b82450316)) (q (w 0xf4c09d418b8196 0xcf418c82b3069a 0xb241b182710116 0x76e09581cd05be) (w 0x3dc12bc0b90831 0x3dc20c823101a2 0x3dc11884188633 0xf4e17284d6867b))) (q (q (w 0x125e07c80fb08ad 0xb9614882e50945 0xfba26bc1ab07e5 0x135c17284d98356) (w 0x51a26bc47101f2 0xc5c0068353015a 0x9140ae8189065a 0x9c413984d7048e)) (q (w 0xb7c13682c906c6 0xd3c159834d090e 0xc6424b82310276 0x3dc20c81db01ca) (w 0xb7c13682750116 0x3ec215812b039a 0x2040078168801b 0xec03a803100fe)))) (q (q (q (w 0x1fc00780808063 0xee261800f80de 0xdf401881c50066 0x5b40ad832f0642) (w 0xc8c0ec81dd02ba 0x1d61a782b30696 0x27c17d80d507b9 0x13c02c806d030a)) (q (w 0x5c20383370322 0xb401f80330082 0x1d409d80cb08ae 0x22c1d680fb07e2) (w 0xd8c238827104e6 0xb7c07c800d0592 0x1fa036c12b039a 0x130c037833700b2))) (q (q (w 0xc7401881c50066 0xcbc19c815b06fa 0x7640ee815d02da 0xc941c380fb07e2) (w 0x9c404580f900da 0xb7c164836308e2 0xc6006812b039a 0xc402cc0f70831)) (q (w 0x56c190803a8063 0xe0c0ee815d02da 0xfc1bc8477064e 0x574188403b8066) (w 0xb941f9406d83ba 0x1fc15c833680ff 0x4ac0e6847109b2 0x35400d8080813f))))) (q (q (q (q (w 0xc6c17d832700de 0x1b40c2838d0616 0x12940c8816f0022 0x32c1398231013e) (w 0xec0208033007e 0x9c41b182df0592 0xee09581cd0116 0xc9c18f800f05f9)) (q (w 0x62c06b838d066a 0xfc01980410076 0xb7c16483630116 0x73409582710196) (w 0x3c15c8456801f 0x3e402c80750276 0xd8c23882710116 0x4ac0e682df0592))) (q (q (w 0xf9a006c031001a 0x3d40ca81ab01f2 0xfb2007c21d0402 0x904007845b033e) (w 0xa9c15482a104e2 0x4ac0e6800d01f2 0x85c0fe400f80b2 0x3c19b83f08063)) (q (w 0x3415182a901f2 0xf3c00a80c0801b 0x6e403f83ef01b2 0xcf40ec81a307ca) (w 0x4ec06880f900b2 0xacc09583cd06a2 0x734045800d0796 0x5c05b400f8356)))) (q (q (q (w 0x16400783f101a2 0xd4409d80fb01f2 0x22c095800d079a 0x3e14883d2801b) (w 0x10a00ac1c9060d 0xa4008827d01c6 0x11cc005807703ca 0x60c16982cf031e)) (q (w 0x121c1dd83ad030e 0x130426383c70792 0x724146817d0582 0x111c20c40338552) (w 0xe00183128077 0x3d201fc0290085 0xd540a84059856a 0x8e418b4075865a))) (q (q (w 0x1fe0a0841880ef 0x22e06280c703d1 0x7aa04fc05d0269 0x7aa055c0ab028a) (w 0x1540b440ad8012 0x5f40b0405180a2 0x11e413b81fa816f 0x5bc12d40c18486)) (q (w 0x4401f40c582d6 0x5a40a78192807f 0x58c0c140cb80a2 0xdfc0e140d58286) (w 0x53417982350672 0xa940fc824304b2 0xccc1d3847d072a 0x6cc19640d7875e)))))) (q (q (q (q (q (w 0x63c0ae81d902d6 0x3660be82a503ba 0x106206fc10f01bd 0xafc16e40e38212) (w 0x3de16282d081cb 0x26604c80a50825 0x66408680cf0261 0x56a052c3ab0712)) (q (w 0x73c0e882c1016e 0xac0f38150826b 0x56c196816906aa 0x11f41c482c102de) (w 0x1141da41438022 0x50e0da8142828f 0x536229843b07f9 0x120418a800100b5))) (q (q (w 0x60d9815f09aa 0x6e41f0838f07e5 0x58e0a3840882c3 0xf420b6c341099e) (w 0x11920c5c0a1014e 0x51c20081c1071e 0x93a0c9c0e307d2 0x5341f14195896a)) (q (w 0x5340b68160829b 0x13520b0c1bb0372 0x103c0b7805702d2 0x44092813304e2) (w 0xd6c062807482db 0x4fc06882eb088a 0x484050816d027a 0xec21c844907f6)))) (q (q (q (w 0x63c0a2801102c2 0x11dc23e83330312 0xe9c1d7804f090e 0xae415d849f0752) (w 0x38c0be82a5050e 0x6ec0dc81b70366 0x124c0a084d10846 0x6340c081ac818b)) (q (w 0x5b60a3840282c3 0x10220cfc299076d 0x5b40cf829d08ea 0x6e40dd82b902c2) (w 0x6e406280e3029a 0x50426884230376 0xb5c1c5813e82c3 0xafc1d180f2827f))) (q (q (w 0x2cc060416d8502 0x3d415a844304b2 0xa5c0b682d90466 0xccc09f82eb088a) (w 0xebc027839508fa 0x28415d849f074e 0x11041fd82970242 0x58401d84390892)) (q (w 0xae40d881b90376 0x134421182a5050e 0xee24980c50282 0x50426881930895) (w 0x3ac13f80f28167 0x444092804f0183 0x11941d58199093e 0x504268844b06f6))))) (q (q (q (q (w 0x38401d802d0166 0x316164812c8167 0xb7c0b782c702b5 0x3fc21f40f384e2) (w 0xa059c0b30282 0xa41cd803d010a 0x4fe0a68438825b 0xd620a6c37b07c1)) (q (w 0x9d416e80df02de 0x1ec0ee40df84f6 0xb7a0b0c0f302d6 0x13520b6c2c9021a) (w 0x13520b0c1b702c2 0xb7402d816f062a 0x31600882c9018a 0x4c404a80c90045))) (q (q (w 0xbfc13783470652 0x5ac0b8805b03ba 0x4426a816101e6 0xf5a011c0c5036e) (w 0x2560a6801306f6 0x3ce224816307e5 0x32606480cd0169 0x6e00d84890129)) (q (w 0x34c0a881f70169 0x9c406483350036 0x5340c580948037 0xcd40698020812b) (w 0x6c097807b00fa 0x13c1ac833106ae 0x5ac0ee401b8022 0x3cc04a801b0112)))) (q (q (q (w 0xc8418a806f00b6 0x4fc0628023061a 0x60c15b81b70372 0x1400580070012) (w 0x4b401680290086 0x4426880ff0076 0x11dc23e82b3031e 0x9a4193830f090e)) (q (w 0xea41d383b1009e 0x2cc15d849f0766 0x38c0be82a5050e 0x6fc0da832c800b) (w 0x63c005803e800f 0xe9c24384770306 0xa1c15d849f0752 0xfd2004c17d054a))) (q (q (w 0x724002401b8136 0xa002c1410846 0x2c400240218052 0x8e14e8474800b) (w 0x46a01dc2cd06c9 0x6a4232403f85ee 0x100404e83f48087 0x6c200407b8132)) (q (w 0x18c07a401b812e 0x1f614e80e880c7 0x22010c0410041 0x5f40c381d90122) (w 0x20c2644009850e 0xec401682b303b2 0xa9414382bb0926 0x22020c49f009e)))))))) (q (q (q (q (q (q (q (w 0xacc1d4848701f6 0xa9414382bb0762 0x25616181ae8013 0x10201ac035097d) (w 0x1420c40978372 0x1440b5815a8133 0xdc0ee81c702ba 0x6b2028c1c900ce)) (q (w 0x60415c818d03aa 0x26e09984b680cf 0x32c1da83f5080a 0xe9c23b817d026a) (w 0xd401b802f005a 0xaec1d4848707be 0x10740e982a5050e 0x35c25b8426806b))) (q (q (w 0x109406880db0852 0x102c03e813305ea 0xea405b8099023a 0xa1c16082a50576) (w 0x61c1fb81d300f6 0xaec1d4848702fa 0x126c0338287054a 0xd620d841d006a)) (q (w 0x10b2033c39901cd 0x107401a807b871e 0x1c05240358836 0xf7c01b8185068a) (w 0x5bc24f80110052 0x63c160847d05ba 0xa1c15d83a708ee 0xf7a003c17d054a)))) (q (q (q (w 0x1e24f800700a6 0xd4003802d00cd 0xe840fa81e0800f 0x5b407b810f0076) (w 0xde160847d05ba 0x37c1d081f500e9 0x44143813100ae 0x5bc1ac8347019e)) (q (w 0x11dc0c7847d05ba 0xd6401b817d054a 0x6240c782dd02de 0x121c1dd847708fa) (w 0xea41d381bf036a 0x66415d8493093e 0xa94143817d0582 0x107401a800700f6))) (q (q (w 0x12bc1fb40078836 0xd60738111023a 0xfda01bc02d00ce 0xdc24d8035008a) (w 0x123a01ac00700f6 0x106c00380350392 0x4fc0dd8040806f 0x12ec032844b012e)) (q (w 0xdc0038099006a 0x41c1ef40078836 0x3b201bc007006b 0x6a4211403b8532) (w 0xdc029c1c90083 0x15e0d4845e806f 0xc01e801b0991 0x5f40c78011009e))))) (q (q (q (q (w 0xa1c15d83a708ee 0x127c0148065054a 0x6e25680568007 0x56c0b4800b0159) (w 0x9c40b7801b01aa 0x98c0958277058e 0xea41c984870006 0x63c008809908fa)) (q (w 0xaec1d3847702fa 0x127c01482a5050e 0x4ea001c007006e 0x20400f800b8972) (w 0x9e4095806f02f2 0x1d402d832106ce 0x5ac13784d50662 0x132404181dd01b2))) (q (q (w 0xe7400481b70366 0xc9c1a880290006 0x49c1d882b30766 0x63c008804f08fa) (w 0xaec1d3847702fa 0xdc24f82a5050e 0xe04c8065000e 0x10a004c2870285)) (q (w 0x6c0a280090076 0x11dc0be82a5031e 0x22c09d400982be 0x9c4125824900da) (w 0x2bc234401b83be 0x6a00fc12905b6 0x77c13e801f049e 0xe4c02d80010056)))) (q (q (q (w 0x2a000c1b302be 0x4ac138824b00da 0xcac03a800104f2 0x77406c816b04de) (w 0x240d984c90106 0xc249818902be 0x121c1d98351000a 0xec415983950752)) (q (w 0x44027847d024e 0xe9c23b817d031e 0x127c15282870576 0x2640328007006e) (w 0x1041ce83f68003 0xec41598001008a 0xa9414380070576 0xc2000c007006a))) (q (q (w 0xe15a84c502e6 0x404000c0010835 0x4041ef400787be 0x600080530013) (w 0x1262005c059084d 0x654005401b802e 0xe9c027847d0036 0xa9414382bb093e)) (q (w 0x1420c80070002 0x106c245842a8003 0x1e0b981fc800b 0x2e000802d0009) (w 0xacc2398051031d 0x6e154817d06ee 0x33c00fc0c7007d 0xae000842a8053)))))) (q (q (q (q (q (w 0x5f41ce81bb0779 0x1602280048063 0x5604981b90029 0x5401bc1a70845) (w 0xf7c0788125085a 0x2c24182b10246 0x16000802b000a 0x3b4078809f0099)) (q (w 0xa5415881370302 0xac407a80050056 0xedc20e40058056 0x1c401582950017) (w 0x1a40264005800a 0xac14a818101da 0x1401582b101ea 0x48c21640058836))) (q (q (w 0x244242401580fa 0x100c22f81c90376 0xee146826b02fa 0x12b201ec0150849) (w 0x604027803b009a 0x69c0d5803d01ea 0xa2c146842b0562 0xe3c226403b8002)) (q (w 0x54026403d88d6 0x60401e84ad00d2 0x10ac158803b01ea 0x106c000828b051a) (w 0x88c0f64005800a 0x8dc03b40158476 0xf603d841c8077 0x11fa01fc0f90009)))) (q (q (q (w 0x754002800101f2 0x10409b82f08083 0x128418184728087 0x118c026c1b90392) (w 0x11fa028c28f022a 0x15e03280538002 0x441df802105f1 0x5f409c800d0942)) (q (w 0x360dc8115051e 0x4154805100ae 0x132008c065000a 0xfc1f4400d801a) (w 0x32008c0110082 0x1407c8115051e 0x10a008c0110552 0xfc1f940218356))) (q (q (w 0xaa008c0110042 0x1062118021834e 0x11c4021c11106c1 0xeec1e5804d85a6) (w 0x36c041837306ee 0x724177848508e6 0xa3c0be82a90582 0x11bc0dc845103aa)) (q (w 0x40088005009e 0xf0402640518082 0x61c1b4836f08fa 0xb040be84c9005a) (w 0x28408b8406809b 0x72406d804d0106 0x6e40ea828f05de 0x10400283f108de))))) (q (q (q (q (w 0x144000801108a2 0x444041813c809b 0x36c16983a5024a 0xbbc16081c908e2) (w 0xda423e845103aa 0xdbc1e08487070a 0x11bc0dc8039030e 0x14026828f02fa)) (q (w 0xaa402080010022 0x1460d583e2809b 0xf7a008c0110839 0x94c18240578356) (w 0x6e40be82c1098e 0x121c23e838503ae 0x13202dc18706d2 0x16a033c3df0356))) (q (q (w 0x10a40e481b902fa 0x65202dc039051e 0x10b2034c3770796 0x44176806700b6) (w 0x460028041009a 0x45414782a90019 0x75c1208176801b 0xb040e484c7059e)) (q (w 0x89c14984a2809b 0x4006847e80cf 0x360158051000a 0x131c182826103ad) (w 0x6e40be82c10392 0x144208844e80a3 0x19c22682310582 0x121c1c2836908fa)))) (q (q (q (w 0x6e40c3836f0782 0xe401f817d0896 0x44002828f001a 0xaa006c0210056) (w 0x3e400683f30356 0x36002800d08a6 0xca010c0db0099 0x13612080338372)) (q (w 0x8c40d583ed099a 0xce121803280a3 0x78c06d804d02c9 0x4400680530462) (w 0xcc1f7404d8056 0x14c02881ab009a 0x55c05f40338056 0x36c05c404d8692))) (q (q (w 0x82029c22d00a3 0xda423e800d0022 0xdbc1e08487070a 0xe402081b9030e) (w 0x14147817d0066 0xcc02d8040801b 0x1092006c00d000a 0x34015801100ce)) (q (w 0x53c253400d885a 0x3e402b802a8023 0xba420e4021800a 0x360158021001a) (w 0x3600682910995 0x65200ac0150851 0x11dc23e8191009e 0x39416b40218552))))))) (q (q (q (q (q (q (w 0xdac1bb81b10796 0x1232019c2a908e6 0x1062020c2e90522 0x15c006805b81fa) (w 0xbcc00881f880cf 0x6c01783cb072e 0xe02008c1c90552 0x1a4155401b8522)) (q (w 0x484019804f00aa 0x61c0dd81b307f6 0xe4406a80ab0022 0xa340ef802106d2) (w 0x10bc1ae8441088a 0x8ac112801b0886 0x7240208067057a 0x15c006829102fa))) (q (q (w 0x10fa008c2a905d2 0x4402d807f0036 0x10741588057001a 0x34101836c801b) (w 0x2c402d400d883a 0x36158800c8023 0x34215401b8056 0x8614b84a8801b)) (q (w 0x1092015c0ff0831 0x80c20c820f0042 0xbe18084368043 0x2f2019c02b0019) (w 0xcc020c0170406 0x2f2019c01b07be 0x8400d4055802e 0x8442174021801a)))) (q (q (q (w 0xbc14b80e9088a 0xcc006801b0042 0x8408f841a8043 0x1541ef40218066) (w 0x6c1018021005f 0x80c01784188037 0x86000820b0002 0x3c2003c00703fd)) (q (w 0x40420d402f8266 0x6c00684cf0067 0x16c08f803280b7 0x3620e800d0036) (w 0x84c0f6401b8206 0xf1413683c280b7 0x1a6151838880cf 0x152036c2830611))) (q (q (w 0x87c0264055843e 0x5614b8014809b 0xc2037c1230905 0x6c02b4075851a) (w 0x119c03a84048037 0x6c20c407588c2 0x1de07c800c8037 0x20614882e70945)) (q (w 0x1de02b80770835 0x12045c00f0851 0xf2c0ee827104aa 0x11cc23b83770706) (w 0x164078804f024a 0xab40e482a901c2 0x19c0dd84028123 0x5f403a8243040a))))) (q (q (q (q (w 0x7ba033c1c90552 0x1f405e82d502b2 0x1f4033800480fb 0x38414884a300de) (w 0x22c048800d0126 0x204211800d0126 0x6c03b80570462 0xb4076401b8856)) (q (w 0x106a037c29100cf 0xe600d80570072 0x10ac01c806f0035 0x103410784148037) (w 0x10cc10384348073 0x1344006406f89a6 0x124423040778036 0x2060a581fe80fb))) (q (q (w 0x6c00680fb0835 0xa5c11d805a8117 0xfac10383ec80b7 0x9c412081fc8123) (w 0x7240c883770796 0x410182a502fa 0x49402c804f0036 0x16621182b501e2)) (q (w 0x10ec03a82070805 0xa1c01881070122 0x6c000807d001a 0x164045829900ce) (w 0x561288077002a 0x6a400d80350019 0x41c19d4015802a 0x6c0008015001a)))) (q (q (q (w 0x402080768063 0x1092018c0310036 0xa01ac429041a 0xe03b8031002a) (w 0xfb2018c01707dd 0x41c0188209002e 0x1dc101800d017a 0xc00d80150002)) (q (w 0x3610a829a8007 0x106a00ac02f00c5 0x6941ef401781d2 0xbe14282ba8037) (w 0xc620d81010035 0x41c01882cb0079 0x40c20c401b8036 0x404158842a8063))) (q (q (w 0xf61ef80150836 0x16600d8003083d 0x127421040638842 0x1174107845880cf) (w 0x54c21040758862 0x3c404f80f480ef 0x1f61ef842b0562 0x22e07d84ab0835)) (q (w 0x104048c001083d 0xf7c20e84d10116 0x1061ef806700fa 0x107a03ec2210535) (w 0x12742108021034a 0x8602b842b07be 0x106c08f8299002d 0x7b40b3823c80af)))))) (q (q (q (q (q (w 0x25e24e83de8117 0x86c04cc2ad000d 0x107204ec021084e 0x41c080809f80ae) (w 0x16421080970143 0x24403b40a58856 0x38a006c215001a 0x94414e808b0452)) (q (w 0x10ac019842b014a 0x84420c4033884a 0x842138055001a 0x10ac212803307be) (w 0x107c0008066801b 0x154015841b0956 0xae1ef8021084e 0x10ac006820d020e))) (q (q (w 0x107c14f800a8067 0xeec03681b9037a 0x106c151802f0752 0x83411a802b0202) (w 0x10ac052842d001a 0xa4c045400b8066 0x66c210400d844a 0xae14d841f0006)) (q (w 0xaa017c1a3083d 0x38401e402b844a 0x107c01f841d000a 0x1940cd81a30842) (w 0x160058251013a 0x109a006c02b0019 0x3421282050132 0x94400580050406)))) (q (q (q (w 0x10aa005c037000b 0x104005800d8142 0xae070809f026e 0xce101808b0069) (w 0xde00281970845 0x1094119814903e5 0xeec088828905a2 0x10b414182bb0752)) (q (w 0xa8c128829f0066 0xb04005842b0056 0xca01ec02b085a 0x5a01ac035053a) (w 0x420f829f007a 0x10ac015803501c2 0x108200bc2510016 0x10200bc017006e))) (q (q (w 0x1a015c3df028e 0x824019842704fe 0x2c21582510406 0x4040d083de800f) (w 0x108c0038001083e 0x16400b841b000a 0x1082000c00b0856 0x106c0808001012e)) (q (w 0x6005842b002e 0x1072002c0ff0855 0x12424a400781f2 0x5e10782ba8017) (w 0xf12019c1c905c1 0xd60dc828b02fa 0x1a200ec1750039 0xeec23e82cf0052))))) (q (q (q (q (w 0xeac1d483a7021a 0xa8c16082bb0332 0x29c06e80268053 0x24c0468028804f) (w 0xaec1d882b303b2 0x108a01bc2a30506 0x108420e842d0272 0x16c214403d883e)) (q (w 0x20401e803f8002 0x2142604049856a 0xa8c20f842303a6 0x102c210842b076e) (w 0x12614e804900f6 0xad416580810079 0x10b201ec0490136 0x7f201ec03d007e))) (q (q (w 0x1fc01e403f856a 0x97c0aa83710176 0x7fc0f881ed04ba 0xfc12080010852) (w 0x10a201ec29d056a 0x10a201fc00100fa 0xfc01e40018002 0x25201ec21502a6)) (q (w 0x7a01fc17f036a 0x144000401f821a 0x14602f84208093 0xea00bc285002d) (w 0x7c0868073007e 0x91c1338033070a 0x6e401a83a5048a 0xb0415484bd0982)))) (q (q (q (w 0xc00d84548077 0x4440de839e8037 0xfe025800b080a 0x5bc063810d0499) (w 0x11ec1718267019e 0x724154803b0982 0x4a01dc1b90582 0x22420283db008a)) (q (w 0x1562308083010a 0x15401d84b106e9 0xa0c01f84550372 0x63400d846d0582) (w 0x724154813701c2 0xf422d401b88c2 0x3fc1058075087a 0x30201dc2b90162))) (q (q (w 0x66c00a403f823a 0xd200ac1ab0562 0x8bc02440358392 0x156000807f0093) (w 0x2a202cc17d0395 0x4c420c807901b6 0x30c10183430212 0x8cc09280cf006e)) (q (w 0x90408881190226 0xf0c1dc847b04ce 0xa0c03282a3026e 0x16e04680710582) (w 0x17e024810900c1 0x16e02a800100b6 0x7a02fc05f0001 0xf0c23d8267019e))))))))) (q (q (q (q (q (w 0x7e160808705c6 0xe4105803d082d 0xde20d840d006e 0xf620d829d076d) (w 0xa0c01e806f0051 0xdc09984b7026e 0x16c02f801f0092 0xa0c1518001026e)) (q (w 0x6f408483f8803f 0x12c20f4029803e 0x7c0dc841b0052 0x7e21680010092) (w 0x4c401d820b0035 0xaec19f83430216 0x12cc05182fb0186 0x4341c380cf018e))) (q (q (w 0xf0c23d83b9024a 0x106c09b826703b2 0x6e16082830546 0x6f402383b507fd) (w 0xf52014c41b0372 0x28c04483d9002e 0xb7c0cc83c90072 0x23c011803f024a)) (q (w 0xb0415184c90026 0xeaa009c083047e 0x99200bc1990086 0x6400b8203003a) (w 0x3740bd8027004a 0x4c022806b011e 0x694014801b0106 0x106c1ef819d047e)))) (q (q (q (w 0x4e02a800101de 0x102c1fb81b900b1 0x1740278051083e 0xa8c08e81a5002f) (w 0x2c15180168033 0xf7c00980190056 0x108c20d801f085a 0x132005c05700aa)) (q (w 0x3ac20d401381b6 0x6614a841a802f 0x5a001c0030859 0x842134017805a) (w 0x6ac005842a8037 0x3e007842a803b 0x4e00d80130081 0x5a002c0050831))) (q (q (w 0xc420e40178222 0x284216401f8082 0xabc1af40218082 0x10b400080210856) (w 0x18c0074021803e 0x10b4000801f0042 0x36029800c801f 0x740d580130009)) (q (w 0x15a002c00100ca 0x3420c40118022 0x400283df0022 0xa002c42d001e) (w 0x36c20c4003806a 0x3e10c8418801b 0x3fc082801d0839 0x404005841c8023))))) (q (q (w 0x95a005c3df020e 0x34032801b001e 0x400880650082 0x40d5842a8003) (w 0x1a004c0090003 0x10ac00083df002a 0x5c01940078012 0xa2c00380190006)) (q (w 0x107404980050372 0xf7c0d38423002a 0xe215802f0002 0xc210819b0855) (w 0xc000800a8007 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1882774 : (runProg 5 (evenMask 217) (s1882774,get4 s1882774 0) p1882774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h63 h64 h81 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1882774 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2645 u83 83),Z3952,(R u1 Z5 1)⟩,⟨Z748,(R u121 Z2935 121),Z748,Z748⟩,⟨(R u28 Z1410 28),Z3327,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2117,Z3756,Z2117,Z2117⟩⟩,⟨⟨Z374,(R u100 Z2685 100),(R u81 Z3998 81),Z374⟩,⟨Z815,Z2999,Z815,Z815⟩,⟨Z1542,Z3449,Z1542,Z1542⟩,⟨(R u108 Z2262 108),Z3833,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨Z479,Z2806,Z4042,Z479⟩,⟨(R (R Z1041 u82 82) u92 92),(R u63 (R u57 Z3106 57) 63),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨Z1712,Z3598,Z1712,Z1712⟩,⟨Z2348,Z3878,Z2348,Z2348⟩⟩,⟨⟨(R u91 Z557 91),Z2906,Z4134,(R u91 Z557 91)⟩,⟨Z1288,(R (R u63 Z3235 63) u64 64),Z1288,Z1288⟩,⟨(R u37 Z1911 37),Z3666,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u53 53),Z3923,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2652,Z3959,(R u1 Z43 1)⟩,⟨Z786,(R u57 Z2951 57),Z786,Z786⟩,⟨(R u28 Z1414 28),Z3341,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2141 u44 44),Z3762,(R Z2141 u44 44),(R Z2141 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z2689 100),(R u81 Z4010 81),(R u1 Z408 1)⟩,⟨Z825,(R u63 (R u57 Z3011 57) 63),Z825,Z825⟩,⟨(R u63 Z1562 63),Z3471,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u108 (R u100 Z2267 100) 108),Z3859,(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩⟩,⟨⟨Z501,(R u63 Z2823 63),Z4048,Z501⟩,⟨(R u21 Z1131 21),(R u63 (R u57 Z3118 57) 63),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u100 Z1752 100),Z3613,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2388 63),Z3883,(R u63 Z2388 63),(R u63 Z2388 63)⟩⟩,⟨⟨(R u108 Z595 108),Z2910,Z4144,(R u108 Z595 108)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z3303,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R u101 Z1941 101),Z3707,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2563,Z3931,Z2563,Z2563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2665,Z3971,(R u1 Z103 1)⟩,⟨Z793,(R u121 Z2973 121),Z793,Z793⟩,⟨Z1500,Z3412,Z1500,Z1500⟩,⟨(R Z2193 u44 44),Z3775,(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩,⟨⟨Z465,(R u100 Z2693 100),Z4024,Z465⟩,⟨Z989,(R u121 (R u91 Z3029 91) 121),Z989,Z989⟩,⟨(R Z1574 u27 27),Z3519,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2329,Z3863,Z2329,Z2329⟩⟩,⟨⟨Z516,Z2859,Z4076,Z516⟩,⟨Z1182,(R Z3180 u64 64),Z1182,Z1182⟩,⟨(R (R Z1788 u33 33) u36 36),Z3619,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u63 Z2399 63),Z3896,(R u63 Z2399 63),(R u63 Z2399 63)⟩⟩,⟨⟨Z671,(R u57 Z2919 57),Z671,Z671⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R Z3313 u127 127),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩,⟨(R u37 Z1971 37),Z3716,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2591 u82 82) u113 113),Z3937,(R (R Z2591 u82 82) u113 113),(R (R Z2591 u82 82) u113 113)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2680,(R u81 Z3982 81),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z806,(R u121 Z2979 121),Z806,Z806⟩,⟨Z1520,Z3430,Z1520,Z1520⟩,⟨(R u108 Z2255 108),Z3823,(R u108 Z2255 108),(R u108 Z2255 108)⟩⟩,⟨⟨Z475,Z2768,Z4035,Z475⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z3052,(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1609,Z3560,Z1609,Z1609⟩,⟨Z2341,Z3873,Z2341,Z2341⟩⟩,⟨⟨Z530,(R Z2881 u64 64),Z4125,Z530⟩,⟨Z1202,Z3209,Z1202,Z1202⟩,⟨(R u108 (R u100 Z1859 100) 108),Z3645,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2458 u44 44) u64 64),Z3910,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z724,(R u57 Z2924 57),Z724,Z724⟩,⟨(R u28 Z1406 28),Z3321,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2034 u36 36),Z3724,(R Z2034 u36 36),(R Z2034 u36 36)⟩,⟨Z2615,Z3943,Z2615,Z2615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2647,Z3953,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z777,(R u57 Z2947 57),Z777,Z777⟩,⟨(R u28 Z1411 28),Z3328,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2138 u44 44),Z3758,(R Z2138 u44 44),(R Z2138 u44 44)⟩⟩,⟨⟨Z376,Z2686,(R u81 Z4000 81),Z376⟩,⟨Z816,(R u63 (R u57 Z3000 57) 63),Z816,Z816⟩,⟨Z1545,Z3460,Z1545,Z1545⟩,⟨(R u108 (R u100 Z2263 100) 108),Z3835,(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩⟩,⟨⟨Z480,(R u63 Z2811 63),Z4043,Z480⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z3111 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1729,Z3608,Z1729,Z1729⟩,⟨Z2353,Z3880,Z2353,Z2353⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2907,Z4138,(R (R Z560 u67 67) u73 73)⟩,⟨Z1294,(R (R u63 Z3236 63) u64 64),Z1294,Z1294⟩,⟨(R u37 Z1913 37),Z3668,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2541,Z3925,Z2541,Z2541⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2656,(R u81 Z3962 81),(R u1 Z44 1)⟩,⟨Z787,(R u57 Z2952 57),Z787,Z787⟩,⟨(R u28 (R Z1415 u27 27) 28),Z3385,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R Z2143 u44 44),Z3763,(R Z2143 u44 44),(R Z2143 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R u100 Z2690 100),(R u81 Z4012 81),(R u1 Z420 1)⟩,⟨Z899,(R u57 Z3013 57),Z899,Z899⟩,⟨(R u63 Z1563 63),Z3501,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u108 (R u100 Z2269 100) 108),Z3860,(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩⟩,⟨⟨Z504,(R u63 Z2824 63),Z4070,Z504⟩,⟨(R u21 Z1133 21),Z3158,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1765,Z3614,Z1765,Z1765⟩,⟨Z2389,Z3885,Z2389,Z2389⟩⟩,⟨⟨(R u108 Z606 108),(R u57 Z2914 57),Z4146,(R u108 Z606 108)⟩,⟨(R (R Z1337 u89 89) u92 92),Z3305,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u37 Z1959 37),Z3708,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2565,Z3932,Z2565,Z2565⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z2674,Z3972,(R u100 Z185 100)⟩,⟨Z796,(R u121 Z2974 121),Z796,Z796⟩,⟨Z1510,Z3424,Z1510,Z1510⟩,⟨(R Z2194 u44 44),Z3776,(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩,⟨⟨Z469,Z2753,Z4026,Z469⟩,⟨(R u28 Z994 28),(R u121 Z3039 121),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u91 Z1585 91),Z3521,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2330,Z3864,Z2330,Z2330⟩⟩,⟨⟨Z519,Z2862,Z4077,Z519⟩,⟨Z1194,(R Z3181 u64 64),Z1194,Z1194⟩,⟨(R u100 Z1799 100),Z3620,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2401 63),Z3897,(R u63 Z2401 63),(R u63 Z2401 63)⟩⟩,⟨⟨Z677,(R u57 Z2921 57),Z677,Z677⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z3317,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨(R u101 Z1996 101),Z3718,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2592 u82 82) u113 113),Z3938,(R (R Z2592 u82 82) u113 113),(R (R Z2592 u82 82) u113 113)⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),(R u100 Z2681 100),(R u81 Z3984 81),(R Z323 u5 5)⟩,⟨Z810,(R u121 Z2980 121),Z810,Z810⟩,⟨Z1521,Z3445,Z1521,Z1521⟩,⟨(R u108 (R u100 Z2257 100) 108),Z3825,(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩⟩,⟨⟨Z476,Z2790,Z4039,Z476⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z3073 u44 44) u64 64),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1630 u64 64),Z3564,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2342,Z3874,Z2342,Z2342⟩⟩,⟨⟨(R Z533 u27 27),(R Z2884 u64 64),Z4126,(R Z533 u27 27)⟩,⟨Z1226,(R u63 Z3226 63),Z1226,Z1226⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3661,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R Z2459 u64 64),Z3911,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z730,(R u57 Z2925 57),Z730,Z730⟩,⟨(R u28 Z1407 28),Z3322,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u100 Z2056 100),Z3735,(R u100 Z2056 100),(R u100 Z2056 100)⟩,⟨Z2616,Z3944,Z2616,Z2616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2648,Z3954,(R u1 Z37 1)⟩,⟨Z781,(R u57 Z2948 57),Z781,Z781⟩,⟨(R u28 Z1412 28),Z3333,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2139 u44 44),Z3759,(R Z2139 u44 44),(R Z2139 u44 44)⟩⟩,⟨⟨Z404,(R u100 Z2687 100),(R u81 Z4002 81),Z404⟩,⟨Z819,(R u57 Z3002 57),Z819,Z819⟩,⟨Z1553,Z3463,Z1553,Z1553⟩,⟨(R u108 (R u100 Z2264 100) 108),Z3854,(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩⟩,⟨⟨Z497,(R u63 Z2814 63),Z4046,Z497⟩,⟨(R u21 Z1081 21),(R u57 Z3112 57),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1732,Z3609,Z1732,Z1732⟩,⟨Z2354,Z3881,Z2354,Z2354⟩⟩,⟨⟨Z565,Z2908,Z4139,Z565⟩,⟨Z1313,Z3301,Z1313,Z1313⟩,⟨(R u101 Z1934 101),Z3670,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2547,Z3929,Z2547,Z2547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2658,Z3963,(R u1 Z45 1)⟩,⟨Z790,(R u57 Z2954 57),Z790,Z790⟩,⟨(R u21 Z1449 21),Z3390,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2170,Z3764,Z2170,Z2170⟩⟩,⟨⟨Z459,Z2691,(R u81 Z4014 81),Z459⟩,⟨Z901,(R u121 Z3027 121),Z901,Z901⟩,⟨(R u63 Z1569 63),Z3515,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u108 Z2272 108),Z3861,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z2829 u53 53),Z4071,(R (R Z507 u66 66) u73 73)⟩,⟨(R u21 Z1142 21),Z3166,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1782,Z3615,Z1782,Z1782⟩,⟨(R u63 Z2392 63),Z3886,(R u63 Z2392 63),(R u63 Z2392 63)⟩⟩,⟨⟨(R Z612 u92 92),(R u57 Z2915 57),Z4152,(R Z612 u92 92)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z3308,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u37 Z1961 37),Z3710,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2589 u82 82) u113 113),Z3933,(R (R Z2589 u82 82) u113 113),(R (R Z2589 u82 82) u113 113)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R u100 Z2676 100),Z3973,(R u100 Z186 100)⟩,⟨Z798,(R u121 Z2976 121),Z798,Z798⟩,⟨Z1513,Z3425,Z1513,Z1513⟩,⟨(R u108 Z2205 108),Z3784,(R u108 Z2205 108),(R u108 Z2205 108)⟩⟩,⟨⟨Z472,Z2764,Z4027,Z472⟩,⟨Z1012,(R u121 (R u91 Z3040 91) 121),Z1012,Z1012⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z3524,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2335,Z3866,Z2335,Z2335⟩⟩,⟨⟨Z521,Z2865,Z4117,Z521⟩,⟨Z1196,Z3199,Z1196,Z1196⟩,⟨(R u100 Z1848 100),Z3635,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2435,Z3900,Z2435,Z2435⟩⟩,⟨⟨Z678,(R u57 Z2922 57),Z678,Z678⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z3318,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩,⟨(R u101 Z2000 101),Z3719,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2606,Z3940,Z2606,Z2606⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z2682,(R u81 Z3988 81),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨Z813,(R u121 Z2981 121),Z813,Z813⟩,⟨Z1538,Z3446,Z1538,Z1538⟩,⟨(R u108 (R u100 Z2258 100) 108),Z3829,(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩⟩,⟨⟨Z477,(R (R Z2803 u86 86) u117 117),Z4040,Z477⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R Z3100 u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R Z1653 u92 92),Z3569,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2345,Z3875,Z2345,Z2345⟩⟩,⟨⟨(R u91 Z544 91),Z2887,Z4130,(R u91 Z544 91)⟩,⟨Z1228,(R (R u63 Z3232 63) u64 64),Z1228,Z1228⟩,⟨(R u37 Z1907 37),Z3663,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R (R Z2460 u44 44) u64 64),Z3915,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z741,(R u57 Z2929 57),Z741,Z741⟩,⟨(R u28 Z1408 28),Z3325,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u57 Z2067 57),Z3742,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2642 u83 83) u113 113),Z3946,(R (R Z2642 u83 83) u113 113),(R (R Z2642 u83 83) u113 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2649,Z3958,(R u1 Z40 1)⟩,⟨Z784,(R u57 Z2949 57),Z784,Z784⟩,⟨(R u28 Z1413 28),Z3339,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2140 u44 44),Z3760,(R Z2140 u44 44),(R Z2140 u44 44)⟩⟩,⟨⟨Z405,Z2688,(R u81 Z4004 81),Z405⟩,⟨Z820,(R u63 (R u57 Z3010 57) 63),Z820,Z820⟩,⟨(R u63 Z1557 63),Z3467,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u108 (R u100 Z2266 100) 108),Z3858,(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩⟩,⟨⟨Z498,(R u63 Z2815 63),Z4047,Z498⟩,⟨(R u21 Z1085 21),(R u63 (R u57 Z3117 57) 63),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3611,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u63 Z2385 63),Z3882,(R u63 Z2385 63),(R u63 Z2385 63)⟩⟩,⟨⟨Z566,Z2909,Z4141,Z566⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z3302,(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R u101 Z1937 101),Z3690,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2562,Z3930,Z2562,Z2562⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2662,Z3964,(R u1 Z99 1)⟩,⟨Z792,(R u57 Z2956 57),Z792,Z792⟩,⟨(R u21 Z1458 21),Z3399,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R Z2191 u44 44),Z3773,(R Z2191 u44 44),(R Z2191 u44 44)⟩⟩,⟨⟨Z463,(R u100 Z2692 100),Z4017,Z463⟩,⟨(R (R Z957 u17 17) u27 27),(R u121 Z3028 121),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u63 Z1573 63),Z3517,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2299,Z3862,Z2299,Z2299⟩⟩,⟨⟨Z512,(R (R (R Z2856 u87 87) u117 117) u127 127),Z4075,Z512⟩,⟨(R u21 Z1144 21),(R Z3179 u64 64),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1785,Z3618,Z1785,Z1785⟩,⟨(R u63 Z2394 63),Z3895,(R u63 Z2394 63),(R u63 Z2394 63)⟩⟩,⟨⟨(R Z643 u5 5),(R u57 Z2917 57),Z4165,(R Z643 u5 5)⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R Z3311 u127 127),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩,⟨(R u37 Z1970 37),Z3713,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2590 u82 82) u113 113),Z3936,(R (R Z2590 u82 82) u113 113),(R (R Z2590 u82 82) u113 113)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2677,Z3974,(R u100 Z187 100)⟩,⟨Z804,(R u121 Z2977 121),Z804,Z804⟩,⟨Z1519,Z3428,Z1519,Z1519⟩,⟨(R u108 (R u100 Z2254 100) 108),Z3791,(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩⟩,⟨⟨Z474,Z2767,Z4030,Z474⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u121 (R u91 Z3041 91) 121),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1606,Z3525,Z1606,Z1606⟩,⟨Z2340,Z3868,Z2340,Z2340⟩⟩,⟨⟨Z525,Z2869,Z4121,Z525⟩,⟨Z1197,Z3207,Z1197,Z1197⟩,⟨(R u108 (R u100 Z1853 100) 108),Z3644,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2456 u44 44) u64 64),Z3901,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z683,(R u57 Z2923 57),Z683,Z683⟩,⟨(R u28 Z1405 28),Z3319,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2011,Z3722,Z2011,Z2011⟩,⟨Z2613,(R u81 Z3942 81),Z2613,Z2613⟩⟩⟩,⟨⟨⟨Z363,(R u100 Z2683 100),(R u81 Z3996 81),Z363⟩,⟨Z814,(R u121 Z2982 121),Z814,Z814⟩,⟨Z1539,Z3447,Z1539,Z1539⟩,⟨(R u108 Z2259 108),Z3830,(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩,⟨⟨Z478,(R (R Z2804 u86 86) u117 117),Z4041,Z478⟩,⟨(R (R Z1040 u83 83) u92 92),Z3105,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R Z1655 u92 92),Z3583,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2346,Z3876,Z2346,Z2346⟩⟩,⟨⟨(R u91 Z548 91),Z2889,Z4133,(R u91 Z548 91)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R u63 Z3234 63) u64 64),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u37 Z1910 37),Z3665,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u57 Z2490 57),(R u81 Z3921 81),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z747,(R u121 Z2930 121),Z747,Z747⟩,⟨(R u28 Z1409 28),Z3326,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2070 57),Z3746,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2644 u83 83) u113 113),Z3950,(R (R Z2644 u83 83) u113 113),(R (R Z2644 u83 83) u113 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1882774 ok1882774)
